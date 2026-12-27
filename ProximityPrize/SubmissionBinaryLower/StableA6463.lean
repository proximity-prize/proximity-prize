import ProximityPrize.SubmissionBinaryLower.TMoveShape69
import ProximityPrize.SubmissionBinaryLower.TLongBroad69
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Strong53
import ProximityPrize.SubmissionBinaryLower.FarkasCore
open ProximityPrize.SubmissionBinaryLower.JCells73
set_option linter.all false
set_option Elab.async false
private theorem jLb {a b:ℤ} (u:a<b→False):b≤a:=Int.not_lt.mp u
section ProofsH16PassF267
set_option linter.all false
set_option Elab.async false
section EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem payF267:Rules53 .f 16 ⟨612512162,306256251,-289697742,100000200,137592151,-237591751,-43396982,0,30859061,50,0,100000000,-89713613,20,9570495,0,1714389⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -16 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.cz,un,ut,ezr,erz,kz,t0,l0,y0]
  ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.cz,un,ut,ezr,erz,t0,y0]
  ·have tf:4*(k-r+w)≤ -16:=by omega
   rcases splitGap53 h.q.hp (by decide) (1) with D|D
   ·linarith only[h.q.hv.1,ez,kwz,tf,D]
   ·rcases splitMultiple53 hb0 (by decide) (-2) with F|F
    ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,un,ut,uk,ez,kz,kwz,y0,F]
    ·rcases h.vCases with J|⟨J,s,b9,b6,c0,a8⟩
     ·rcases h.zeros60 with ⟨U,a3⟩|⟨U,a3⟩|⟨U,a3,a9,b2⟩|⟨U,a3,a9,b2⟩|⟨U,a3,a9,b2⟩|⟨U,a3,a9,b2⟩|⟨U,a3,a9,b2⟩;linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,uk,y0,D,F,J,U];rcases splitGap53 (remAeps73 a) (by decide) (0) with B|B;linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,ut,ay,y0,D,F,J,a3,B];rcases step53 w (0) with a6|a6;linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,kwz,y0,D,F,J,a6];linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pole.1,ut,tf,y0,a6];linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,ut,tf,y0,J,a3,a9];linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,ut,tf,y0,J,a3,a9];linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,ut,tf,y0,J,a3,a9];linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,ut,tf,y0,J,a3,a9];linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,ut,tf,y0,J,a3,a9]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv J
      linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,kz,kwz,y0,D,J,a8,ve]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨K,Q⟩|⟨K,Q⟩;rcases more (by omega) with D|D;linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,un,ut,av,cm,hg,K,Q,D];linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,cm,hg,K,Q,D];linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,cm,gr,her,K,Q]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with O|O
  ·specialize eqn O
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨I,N⟩|⟨I,N,V,o⟩|⟨I,N,V,o⟩|⟨I,N,V⟩
   ·rcases nu with D|D;linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,un,ut,hg,hk,hL,I,N,D];linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,hg,hk,hL,I,N,D]
   ·rcases nu with D|D;linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,un,ut,hg,hk,I,N,o,D];linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,hg,hk,I,N,o,D]
   ·rcases h.vCases with D|⟨D,j,a0,a5,b3,a7⟩
    ·rcases nu with F|F;linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,un,ut,hg,hk,I,N,o,F];rcases splitGap53 h.q.hp (by decide) (3) with J|J;linarith only[h.q.hc,h.q.he.2,h.bi,h.so,h.cz,un,ut,hg,hk,I,N,o,D,F,J];linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,hk,O,N,o,D,J]
    ·have vr:=hv D
     rcases nu with F|F;linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,hg,hs,I,N,o,D,j,a7,F];rcases splitGap53 h.q.hp (by decide) (3) with J|J;linarith only[h.q.he.2,h.q.hv.2,hg,I,D,F,J];rcases step53 w (4) with U|U;linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pole.1,ie,hk,O,N,o,D,a7,J,U];linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,hk,O,N,o,D,a7,U]
   ·rcases h.vCases with D|⟨D,j,a0,a5,b3,a7⟩
    ·rcases step53 w (0) with F|F;linarith only[h.q.hc,h.q.hi,h.q.hr,h.bi,h.cz,re,un,ut,hk,O,I,V,D,F];rcases step53 k (0) with J|J;linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.bi,h.so,h.cz,re,un,ut,O,I,V,F,J];linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,hk,O,I,V,D,F,J]
    ·have vr:=hv D
     rcases splitGap53 h.q.hp (by decide) (0) with F|F;linarith only[h.q.he.2,vr,F];linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,hk,O,I,V,D,a7,F]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with D|D
   ·linarith only[h.q.he.2,h.q.hi,h.q.ha,h.bi,h.so,h.cz,un,ut,av,ue,cm,hs,lmu,O,y,D]
   ·rcases h.bucket hg with F|⟨F,S⟩|⟨F,S⟩|⟨F,S⟩
    ·linarith only[O,F]
    ·rcases h.vCases with J|⟨J,s,b9,b6,c0,a8⟩
     ·rcases nearDiv53 nuq with U|⟨U,a3⟩;linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,hk,lmu,O,y,D,S,J,U];linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,ue,hk,O,y,S,J,U,a3]
     ·have vr:=hv J
      rcases nearDiv53 nuq with U|⟨U,a3⟩;linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,hk,lmu,O,y,D,S,J,a8,U];linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,hk,O,y,S,J,a8,vr,U,a3]
    ·rcases h.vCases with J|⟨J,s,b9,b6,c0,a8⟩
     ·rcases nearDiv53 nuq with U|⟨U,a3⟩;linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,hk,lmu,y,D,F,S,J,U];rcases step53 w (0) with B|B;linarith only[h.q.hi,h.q.hr,h.bi,h.cz,re,un,ut,hk,y,F,S,J,U,a3,B];rcases step53 k (0) with a6|a6;linarith only[h.q.he.2,h.q.hv.1,h.bi,h.so,h.cz,re,un,ut,y,F,S,U,a3,B,a6];linarith only[h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,hk,y,F,S,J,U,a3,B,a6]
     ·have vr:=hv J
      rcases nearDiv53 nuq with U|⟨U,a3⟩;linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,hk,lmu,y,D,F,S,J,a8,U];rcases splitGap53 h.q.hp (by decide) (0) with B|B;linarith only[h.q.he.2,vr,B];linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,hk,y,F,S,J,a8,U,a3,B]
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,ue,cm,hk,rv,lmu,y,D,S]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with O|⟨O,a4⟩|⟨O,a4⟩|⟨O,a4⟩
  ·specialize one O
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨I,N,V,o⟩|⟨I,N,V⟩|⟨I,N,V⟩|⟨I,N⟩|⟨I,N,V,o⟩|⟨I,N,V⟩|⟨I,N,V,_⟩|⟨I,N⟩
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,I]
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,I]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.so,h.cz,un,ut,hg,la,hw,high.eq,I,N,V]
   ·rcases step53 r (14) with D|D;linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.cz,un,ut,hg,la,high.eq,I,N,D];rcases h.vCases with F|⟨F,S,l,a1,b4,b7⟩;linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,O,I,N,D,F];linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,hg,high.eq,I,N,F,S,b7]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.cz,un,ut,hg,la,high.eq,I,N,o]
   ·rcases step53 r (11) with D|D;linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.cz,un,ut,av,hg,la,high.eq,I,V,D];rcases h.vCases with F|⟨F,S,l,a1,b4,b7⟩;rcases splitGap53 h.q.hp (by decide) (5) with J|J;linarith only[h.q.he.2,D,J];linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,O,I,V,F,J];rcases step53 r (12) with J|J;linarith only[hg,high.eq,I,S,a1,J];linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,high.eq,O,I,V,F,S,b7,J]
   ·rcases h.vCases with D|⟨D,j,a0,a5,b3,a7⟩;rcases h.mains60 high with ⟨F,S⟩|⟨F,S,l,a1⟩|⟨F,S,l,a1⟩|⟨F,S,l,a1,b4⟩|⟨F,S,l,a1,b4⟩;linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,av,lm,high.eq,O,I,N,V,D,F];rcases step53 k (13) with J|J;linarith only[h.q.hc,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,lm,high.eq,O,I,N,V,D,l,J];linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,hg,high.eq,I,N,V,D,J];rcases step53 k (13) with J|J;linarith only[h.q.he.2,lm,high.eq,O,I,D,S,J];linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,hg,high.eq,I,N,V,D,J];linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,ut,lm,high.eq,O,I,N,V,D,S];linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,ut,lm,high.eq,O,I,N,V,D,S];linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,high.eq,high.w2,O,I,N,V,D,j,a7]
   ·rcases se O I with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,av,lm,high.eq,high.w2,O,I,y7]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,av,lm,high.eq,high.w2,O,N,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,av,lm,la,high.eq,high.w2,O,a4,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,av,lm,la,high.eq,high.w2,O,a4,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,av,lm,la,high.eq,high.w2,O,a4,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end EarlierProof

namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 4400000
set_option maxRecDepth 7000
set_option linter.unusedVariables false

theorem passF267 {x:ℕ→ℚ} {z back joint cr xr sr:ℚ}
 (gate:StableGuard63 x z) (b:Plain53 x z) (ri:wall1RowI x) (le:lossE x)
 (band:Band53 16 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (fee:Fee53 .f ((x 18-x 19)/2) (x 15-2*x 19) (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) sr)
 (prices:∀ d:Line53,Eligible53 .f 16 d → 0≤d.total 16 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr)
 (hy:31000≤x 15-2*x 19) (cap:joint≤x 15-2*x 19):Tight71 x z:=by
 unfold wall1RowI qDegree uDegree yDegree at ri
 unfold lossE at le
 have mn:=band.mn
 norm_num at mn
 simp only[Fee53] at fee
 have row:=prices ⟨612512162,306256251,-289697742,100000200,137592151,-237591751,-43396982,0,30859061,50,0,100000000,-89713613,20,9570495,0,1714389⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact payF267⟩
 norm_num[Line53.total,Line53.offset] at row
 rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with sig|sig
 ·rw[max_eq_left sig] at fee
  exfalso
  rcases (band.pair1671 rfl).1 with hy73|⟨j73,_⟩
  ·linarith only[fee,cap,row,gate.short41b,gate.cross13,b.hz,b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.r0,band.cc,hy73]
  ·have paySB73F16x209n0A:=prices ⟨940608,940608,-1002496,316548,419452,-736000,-154556,0,99486,531392,0,102304,-283386,0,29394,0,5527⟩ ⟨by decide,by decide,by decide,SB73F16x209n0A⟩
   norm_num[Line53.total,Line53.offset] at paySB73F16x209n0A
   linarith only[fee,hy,gate.short41b,b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.r0,band.cc,paySB73F16x209n0A,j73]
 ·rw[max_eq_right sig] at fee
  exfalso
  linarith only[b.hz,b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,gate.short41b,gate.cross13,band.cap,band.cc,fee,hy,row,sig]
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
end ProofsH16PassF267

section ProofsStableA6463
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
private def Yb:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 775119238 WN) (.mul 287542544 QI)) (.mul (-459250669) QJ)) (.mul 218250967 QH)) (.mul 159723995 WD)) (.mul (-377974362) QF)) (.mul (-69291427) WO)) (.mul 14229108 QcG)) (.mul 36960874 QS)) Zf6) (.mul 21716055 QP)) (.mul 11130582 QK)) (.mul 14631780 QT)) (.mul 3542137 Q0)) Qn
private def YJ:FQ.R:=.eq QpY QNB
private def Ya:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 775119238 WN) (.mul 287542544 QI)) (.mul (-459250669) QJ)) (.mul 218250967 QH)) (.mul 159723995 WD)) (.mul (-377974362) QF)) (.mul (-69291427) WO)) (.mul 14229108 QcG)) (.mul 36960874 QS)) QgU) Zf6) (.mul (-141549677) Wk)) (.mul 21716055 QP)) (.mul 11130582 QK)) (.mul 14631780 QT)) (.mul 3542137 Q0)) Qn
private def YF:FQ.R:=.le (.add Qao QQ) QIp
private def Yv:FQ.R:=.le (.mul 4 (.sub (.sub XJd Q9) QW)) WI
private def Yo:FQ.R:=.le Qao QCF
private def Yh:FQ.R:=.eq Q9 (.sub (.add Qao QQ) QW)
private def Yl:FQ.R:=.ge (.mul 2 ZVZ) ZwV
private def Yc:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add Xf9 (.mul 40303022 QH)) (.mul 37277047 WD)) (.mul (-30923129) QF)) (.mul (-8115182) WO)) (.mul 23612206 Q8)) (.mul 20000000500 QQ)) (.mul 11347079 Q4)) (.mul 1754476 QS)) (.mul 1891175 QP)) Qn
private def Yq:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add Xf9 (.mul 40303022 QH)) (.mul 37277047 WD)) (.mul (-30923129) QF)) (.mul (-8115182) WO)) (.mul 23612206 Q4)) (.mul 20000000500 Q8)) (.mul 11347079 QS)) (.mul 1754476 QP)) (.mul 1891175 QK)) Qn
private def Yt:FQ.R:=.le XH5 QP
private def Ye:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add Xf9 (.mul 40303022 QH)) (.mul 37277047 WD)) (.mul (-30923129) QF)) (.mul (-8115182) WO)) (.mul 23612206 Q8)) QgU) (.mul 20000000500 QQ)) (.mul (-35357946) QK)) (.mul 11347079 Q4)) (.mul 1754476 QS)) (.mul 1891175 QP)) Qn
private def Yi:FQ.R:=.le (.sub QK Qa1) Q8
private def Yd:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add Xf9 (.mul 40303022 QH)) (.mul 37277047 WD)) (.mul (-30923129) QF)) (.mul (-8115182) WO)) (.mul 23612206 Q4)) QgU) (.mul 20000000500 Q8)) (.mul (-35357946) QT)) (.mul 11347079 QS)) (.mul 1754476 QP)) (.mul 1891175 QK)) Qn
private def Yp:FQ.R:=.le XMP Q4
private def Yu:FQ.R:=.le XIc QIp
private def Ym:FQ.R:=.le (.mul 4 (.sub (.sub XJc Q9) QW)) Q0
private def Yw:FQ.R:=.le ZfT QP
private def Yx:FQ.R:=.le QD8 QK
private def Yy:FQ.R:=.le QD8 QP
private def Yr:FQ.R:=.le Wyb QP
private def Yz:FQ.R:=.le (.add Q6Y VC) QK
private def YA:FQ.R:=.le XMP QS
private def Yj:FQ.R:=.le (.add Q6Y X9) QP
private def YB:FQ.R:=.le QT (.sub QcU Qa1)
private def YC:FQ.R:=.eq Q8 QK
private def Ys:FQ.R:=.le ZL Qut
private def YD:FQ.R:=.le QPS Q8
private def YE:FQ.R:=.le X9 QwT
private def Yk:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add Xge (.mul 61425261 QH)) (.mul 61425411 WD)) (.mul (-49899751) QF)) (.mul (-11504097) WO)) (.mul 37419610 Q8)) (.mul 20000000500 QQ)) (.mul 17961421 Q4)) (.mul 3382006 QS)) (.mul 2993565 QP)) Qn
private def YG:FQ.R:=.eq WRg QNB
private def YH:FQ.R:=.le Qid ZUR
private def Yf:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add Xge (.mul 61425261 QH)) (.mul 61425411 WD)) (.mul (-49899751) QF)) (.mul (-11504097) WO)) (.mul 37419610 Q8)) QgU) (.mul 20000000500 QQ)) (.mul (-58431447) QK)) (.mul 17961421 Q4)) (.mul 3382006 QS)) (.mul 2993565 QP)) Qn
private def Yg:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add Xge (.mul 61425261 QH)) (.mul 61425411 WD)) (.mul (-49899751) QF)) (.mul (-11504097) WO)) (.mul 37419610 Q4)) QgU) (.mul 20000000500 Q8)) (.mul (-58431447) QT)) (.mul 17961421 QS)) (.mul 3382006 QP)) (.mul 2993565 QK)) Qn
private def YI:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add Xge (.mul 61425261 QH)) (.mul 61425411 WD)) (.mul (-49899751) QF)) (.mul (-11504097) WO)) (.mul 37419610 QS)) QgU) Xip) (.mul (-58431447) Q0)) (.mul 17961421 QP)) (.mul 3382006 QK)) (.mul 2993565 QT)) Qn
private abbrev YW:List FQ.C:=[⟨[QNf,QJl],[1,1]⟩,⟨[Zh,Vi],[1,1]⟩]
private theorem YU:FQ.allOk 1 YW=true:=by decide +kernel
private abbrev YX:List FQ.C:=[⟨[QJI,QLo,Qmn],[1,1,1]⟩,⟨[QbV,Vi,Qgx],[1,1,1]⟩]
private theorem YT:FQ.allOk 2 YX=true:=by decide +kernel
private abbrev Y2:List FQ.C:=[⟨[Xo,Qb,Qr,QZw,Qa3],[3,2,1,1,2]⟩]
private theorem Ja:FQ.allOk 4 Y2=true:=by decide +kernel
private abbrev Y3:List FQ.C:=[⟨[Qj,Qk,WaQ,Qdx,Qb2,Zh],[4,1,1,1,2,3]⟩,⟨[YG,Vco,YH,Qmn,WwG],[1,4,4,(-4),4]⟩]
private theorem YV:FQ.allOk 5 Y3=true:=by decide +kernel
private abbrev Y4:List FQ.C:=[⟨[Qk,QvV,QLb,YJ,Xfj],[4,4,4,1,4]⟩,⟨[Xo,Qk,Xe,Qw,Qtx,QlY,Wbk],[5,3,3,3,4,1,6]⟩,⟨[Qk,Zei,ZeJ,Qgw,Zdh,We,ZeG],[6,1,6,6,(-7),5,11]⟩,⟨[Xo,Qa,Qdm,Qax,Vd,Qll],[2,1,1,(-3),1,1]⟩,⟨[Qew,Qdm,Qax,Vd,Qk9],[1,1,(-5),1,1]⟩]
private theorem YQ:FQ.allOk 6 Y4=true:=by decide +kernel
private abbrev Y5:List FQ.C:=[⟨[Xo,Xe,QdO,Qhj,Qdm,Qax,Vd,Qqn],[3,1,2,(-1),1,(-5),(-1),3]⟩]
private theorem Jb:FQ.allOk 7 Y5=true:=by decide +kernel
private abbrev Y6:List FQ.C:=[⟨[Qj,Qp,Qo,Qk,Qb8,Qsn,Qf9,QiQ,Zc3],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[Qj,Qp,Qo,Qk,Qb8,Qsn,Qf9,QiQ,Zc4],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[Qd4,QEL,Qtp,QJn,WwC,WP,QhH,QJL],[14,4,12,8,(-3),6,6,12]⟩,⟨[Qj,Qp,Qo,Qk,Qb8,Qsn,QiQ,XEb,WqE],[14,6,6,2,2,12,(-6),1,10]⟩]
private theorem YS:FQ.allOk 8 Y6=true:=by decide +kernel
private abbrev Y7:List FQ.C:=[⟨[Yc,Qg,Qj,Qp,Qw,Qb,Qf,Qe,QC,Qz,Wr,Qd,Ql,QgD],[6,Wmv,193226310,95617537,184322003,WCW,Waq,Wja,98053179,ZPs,(XN9),WgG,Q0C,WIi]⟩,⟨[Yc,Qg,Qj,Qp,Qw,Qf,Qe,Qc,Qgc,QC,Wr,Qd,Ql,Qlm],[2,WoA,1012412344,338153082,258323750,QVk,Wtu,W9J,Znz,61846258,(-183769656),Wuq,Wuz,WCW]⟩,⟨[Yc,Qg,Qa,Qb,Qe,Qc,Q6,Qgc,Wr,Qd,Ql,Qdc,Qr,Qg3],[2,WoA,700,QVk,Wtu,W9J,61846258,Znz,16230364,Wuq,Wuz,Waq,XVc,3522528]⟩,⟨[Yc,Qg,Qb,Qe,Qc,Qgc,QC,Qu,Wr,Qd,Ql,Qdc,Qr,Qdx],[2,WoA,QVk,Wtu,W9J,Znz,30922779,30923479,(-14693115),Wuq,Wuz,65912929,94817339,Zrp]⟩,⟨[Yc,Qg,Qj,Qp,Qw,Qb,Qf,QC,Qz,Wr,Qd,VM,QCo,QgD],[6,Wmv,193226310,95617537,184322003,WCW,Waq,98053179,ZPs,(XN9),WgG,Wja,Q0C,WIi]⟩,⟨[Yc,Qg,Qj,Qp,Qw,Qf,Qc,Qgc,QC,Wr,Qd,VM,QCo,Qlm],[2,WoA,1012412344,338153082,258323750,QVk,W9J,Znz,61846258,(-183769656),Wuq,Wtu,Wuz,WCW]⟩,⟨[Yc,Qg,Qa,Qb,Qc,Q6,Qgc,Wr,Qd,VM,QCo,Qdc,Qr,Qg3],[2,WoA,700,QVk,W9J,61846258,Znz,16230364,Wuq,Wtu,Wuz,Waq,XVc,3522528]⟩,⟨[Yc,Qg,Qb,Qc,Qgc,QC,Qu,Wr,Qd,VM,QCo,Qdc,Qr,Qdx],[2,WoA,QVk,W9J,Znz,30922779,30923479,(-14693115),Wuq,Wtu,Wuz,65912929,94817339,Zrp]⟩,⟨[Yc,Qg,ZG,Qo,Qj,Qp,Qw,Qb,Qe,Qi,Qgc,Qu,QZ,QZy],[2,WoA,Wuq,34990150,102921448,96835708,Zrp,QVk,Wtu,Vly,ZJN,Waq,(-20151511),Wuz]⟩,⟨[Yc,Qg,ZG,Qo,Qj,Qp,Qw,Qb,Qi,Qgc,Qu,QZ,VM,QCo],[2,WoA,Wuq,34990150,102921448,96835708,Zrp,QVk,Vly,ZJN,Waq,(-20151511),Wtu,Wuz]⟩,⟨[Yc,Qg,ZG,Qo,Qj,Qp,Qb,Qe,Qi,Qgc,Qz,Qu,QeP,QCo],[2,WoA,Wuq,93313880,219568908,96835708,QVk,Wtu,80058325730,ZJN,Zrp,Waq,20151511,Wuz]⟩,⟨[Yc,Qg,ZG,Qo,Qb,Qf,Qe,Qt,WK,QC,QbX,QZy,QdV,QgD],[24,566692944,42107424,1119758160,2141472148,258528092,272329896,313432140,386452620,903500404,(-15940931),45388200,958412852,480000012000]⟩,⟨[Yc,Qg,ZG,Qo,Qj,Qf,Qe,Qc,Qgc,QC,QbX,QZy,QdV,Qlm],[2,WoA,Wuq,596476832,1012412344,QVk,Wtu,W9J,Znz,399999340,(-45942414),Wuz,258323750,WCW]⟩,⟨[Yc,Qg,ZG,Qo,Qa,Qb,Qe,Qc,Qgc,QZy,QdV,Qdc,Qr,XN],[2,WoA,Wuq,12707836,700,QVk,Wtu,W9J,Znz,Wuz,74554094,80606044,XVc,16230364]⟩,⟨[Yc,Qg,ZG,Qb,Qf,Qe,Qc,Qgc,QC,QbX,QZy,Qdc,Qr,Qad],[4,94448824,7017904,338153082,61846958,45388316,Vly,Zrp,123692516,37277047,7564700,186626360,4093804,178494418]⟩,⟨[Yc,Qg,ZG,Qp,Qb,Qe,Qc,WY,QbX,QZy,QdV,QY,QD,VU],[2,WoA,Wuq,96835708,QVk,Wtu,ZJN,Waq,4057591,Wuz,Zrp,(-102921448),Zrp,3522528]⟩,⟨[Yc,Qg,ZG,Qj,Qp,Qb,Qf,Qi,Qgc,QC,WQ,QbX,VM,QCo],[12,283346472,21053712,580125436,559879080,1006327304,193672816,479650069620,240000006000,371077548,Z9t,111831141,136164948,22694100]⟩,⟨[Yc,Qg,ZG,Qj,Qp,Qb,Qf,Qe,Qi,Qgc,QC,WQ,Qh2,Yt],[12,283346472,21053712,580125436,559879080,1006327304,193672816,136164948,479650069620,240000006000,371077548,Z9t,111831141,22694100]⟩,⟨[Yk,Qg,Qo,Qa,XQ,Qb,Qf,Qe,Qi,Qgc,Qz,WY,Qd,Ql],[5,187098050,57627701,476658032,599,726264548,57519287,89807105,200364651342,XOC,307126456,192085335,16910030,14967825]⟩,⟨[Yk,Qg,Qo,Qa,XQ,Qb,Qf,Qi,Qgc,Qz,WY,Qd,VM,QCo],[5,187098050,57627701,476658032,599,726264548,57519287,200364651342,XOC,307126456,192085335,16910030,89807105,14967825]⟩,⟨[Yk,Qg,ZG,Qo,Qa,Qw,Qb,Qe,Qi,Qgc,Qz,Qu,QZ,QZy],[4,QXE,QXy,291801288,335310996,2396,Wvy,QYN,VgP,QYR,199682860,WKN,(XOj),QXt]⟩,⟨[Yk,Qg,ZG,Qo,Qa,Qw,Qb,Qi,Qgc,Qz,Qu,QZ,VM,QCo],[4,QXE,QXy,291801288,335310996,2396,Wvy,VgP,QYR,199682860,WKN,(XOj),QYN,QXt]⟩,⟨[Yk,Qg,ZG,Qo,Qa,Qw,Qb,Qe,Qi,Qgc,Qz,Qu,QeP,QCo],[4,QXE,QXy,291801288,335310996,2396,Wvy,QYN,VgP,QYR,199682860,WKN,61425261,QXt]⟩,⟨[Yk,Qg,ZG,Qo,Qa,Qb,Qf,Qe,Qi,Qgc,WQ,QZy,QdV,Qr],[1,WLJ,WLw,11525660,95331846,ZZk,Z4e,WJr,39950079686,WcY,12805689,WKS,61425411,148461002]⟩,⟨[Yk,Qg,ZG,Qa,Qb,Qe,Qc,QbX,QZy,QM,QY,QcA,QD,VU],[4,QXE,QXy,627028428,Wvy,QYN,QYR,61425411,QXt,445386600,982800584,245701344,199685256,199599004]⟩,⟨[Yk,Qg,ZG,Qh,Qa,Qb,Qe,Qi,Qgc,QbX,QZy,V6,QlF,Qr],[4,QXE,QXy,199599004,627028428,Wvy,QYN,159800318744,QYR,61425411,QXt,WKN,491402688,491397896]⟩,⟨[Yk,Qg,ZG,Qo,Qa,Qb,Qe,Qi,Qgc,Qt,QbX,QZy,V6,Xev],[4,QXE,QXy,291803684,627028428,Wvy,QYN,160783119328,QYR,982800584,(XOj),QXt,WKN,491402688]⟩,⟨[Yk,Qg,ZG,Qa,Qb,Qi,Qgc,Qt,QC,WY,WQ,QbX,VM,QCo],[4,QXE,QXy,335224744,Wvy,160000085460,QYR,199766716,199599004,WKN,199685256,61425411,QYN,QXt]⟩,⟨[Yk,Qg,ZG,Qa,Qb,Qe,Qi,Qgc,Qt,QC,WY,WQ,Qh2,Yt],[4,QXE,QXy,335224744,Wvy,QYN,160000085460,QYR,199766716,199599004,WKN,199685256,61425411,QXt]⟩]
private theorem YN:FQ.allOk 13 Y7=true:=by decide +kernel
private abbrev Y8:List FQ.C:=[⟨[Yq,Qe,Qa,Qb,Qd,Qg,Wr,Ql,Qv,Qfh,QY,Vn,QD,VU,QaB],[1,Z32,350,100000010,11347079,WcY,(-88721226),1754476,1891175,Z8U,93793538,Z8U,Znz,30923129,XRa]⟩,⟨[Yq,Qe,Qj,Qp,Qb,Qf,Qd,Qg,Qs,QC,Wr,Ql,Qv,Qix,QjH],[6,Wmv,18255120,8131942,WCW,Waq,Wja,WSS,ZPs,185538774,495469880,WgG,Q0C,Z9t,271807598]⟩,⟨[Yq,Qe,Qa,Qb,Qg,Wr,Ql,Wu,Qco,Qfh,QY,Vn,QD,VU,QaB],[1,Z32,350,100000010,WcY,(-88721226),1754476,11347079,1891175,Z8U,93793538,Z8U,Znz,30923129,XRa]⟩,⟨[Yq,Qe,Qj,Qp,Qb,Qf,Qg,Qs,QC,Wr,Ql,Wu,Qco,Qix,QjH],[6,Wmv,18255120,8131942,WCW,Waq,WSS,ZPs,185538774,495469880,WgG,Wja,Q0C,Z9t,271807598]⟩,⟨[Yq,Qe,QG,Qj,Qp,Qb,Qf,Qd,Qg,Qs,QC,QbX,WF,Qix,QjH],[6,Wmv,WgG,18255120,8131942,WCW,Waq,Wja,WSS,ZPs,185538774,123867470,Q0C,Z9t,271807598]⟩,⟨[Ye,ZG,Qh,Qj,Qp,Z1,Qb,Qf,Qe,Qi,Qgc,Yi,X2,Yt,Qzc],[1,1754476,30923079,16246909,77579719,24072658,91884828,8115182,11347079,W9J,WcY,Z32,62808354,1891175,37277047]⟩,⟨[Ye,ZG,Qh,Qj,Qp,Qb,Qf,Qe,Qi,Qgc,Yi,X2,Qfe,QCo,Qzc],[6,WgG,XU6,290062718,Xyi,WCW,Waq,Wja,ZGe,WIi,Wmv,473140756,12036329,Q0C,271807598]⟩,⟨[Ye,Qp,Qb,Qf,Qe,Qi,Qgc,Yi,Qq,XY,QxC,Qbs,Vh,Qd,QCo],[2,57263664,169749564,24165416,Wtu,Vly,ZJN,WoA,9321588,6085040,23491480,65082706,(-5026283),Wuq,Wuz]⟩,⟨[Ye,ZG,Qh,Qa,Qb,Qe,Qi,Qgc,Qt,Yi,QxC,Qbs,ZJ,QeD,QCo],[2,Wuq,27013908,700,QVk,Wtu,80129265346,ZJN,XVc,WoA,23491480,34832250,Waq,20151511,Wuz]⟩,⟨[Ye,Qg,Qb,Qf,Qe,Q6,Qi,Qgc,Qy,QbR,Qey,Yr,QnY,Qr,Qdc],[1,Z32,99999835,175,11347079,30923079,W9J,WcY,6353968,35357946,1754476,1891175,1761039,93792838,46656640]⟩,⟨[Ye,Qg,Qh,Qp,Qb,Qf,Qe,Qc,Qy,QbR,Qey,Yr,QY,QD,QaB],[3,70836618,92769237,96835358,251581826,Z8U,ZIK,WYG,(-24072658),106073838,ZLM,ZMj,(-9127560),ZPs,QXz]⟩,⟨[Ye,Qg,Qh,Qj,Qb,Qf,Qe,Qi,Qgc,Qq,Qy,QbR,Qey,Yr,Qyf],[2,WoA,217005596,277892638,122419951,77580069,Wtu,Vly,ZJN,XTn,74554094,70715892,Wuq,Wuz,QXz]⟩,⟨[Ye,Qg,ZG,Qh,Qj,Qp,Qb,Qf,Qe,Qi,Qgc,QbR,Qcv,ZE,QfZ],[6,Wmv,WgG,XU6,18255120,193670716,WCW,Waq,Wja,ZGe,WIi,212147676,(-12036329),Q0C,271807598]⟩,⟨[Yf,ZG,Qh,Qa,Z1,Qb,Qf,Qe,Qi,Qgc,Qt,Yi,X2,Yt,Qzc],[1,WLw,ZLl,33906435,38417067,145252670,11504097,WJr,40149763444,WcY,199683758,WLJ,101838985,WKS,61425411]⟩,⟨[Yf,ZG,Qh,Qa,Qb,Qf,Qe,Qi,Qgc,Qt,Yi,X2,Qfe,QCo,Qzc],[4,QXy,199598804,135625740,529787924,97239144,QYN,160394162752,QYR,593844008,QXE,509801452,12805689,QXt,296924400]⟩,⟨[Yf,Qa,Qb,Qf,Qe,Qi,Qgc,Qt,Yi,Qq,QxC,Qbs,Vh,Qd,QCo],[4,445828388,529787924,97239144,QYN,160380884504,QYR,580565760,QXE,13278248,84047348,212877052,(Zhp),QXy,QXt]⟩,⟨[Yf,ZG,Qh,Qa,Qb,Qe,Qi,Qgc,Qt,Yi,QxC,Qbs,ZJ,QeD,QCo],[4,QXy,83960896,627028428,Wvy,QYN,160783119328,QYR,982800584,QXE,84047348,115637908,WKN,61425261,QXt]⟩,⟨[Yf,Qg,Qa,Qw,XQ,Qb,Qe,Qi,Qgc,Wm,Qy,QbR,Qey,Yr,Qr],[1,WLJ,33928048,12176506,12154893,156756767,WJr,39999979387,WcY,ZLl,(Zhp),58431447,WLw,WKS,245700146]⟩,⟨[Yf,Qg,Qa,Qb,Qf,Qe,Qc,Qq,Qy,QbR,Qey,Yr,QY,QD,VZ],[1,WLJ,132468934,ZZk,Z4e,WJr,WcY,24331399,(Zhp),58431447,WLw,WKS,124129603,49921314,74231100]⟩,⟨[Yf,Qg,ZG,Qo,Qa,Qb,Qf,Qe,Qi,Qgc,QbR,Qcv,ZE,QfG,Qr],[4,QXE,QXy,97325596,432550140,529787924,97239144,QYN,159800318744,QYR,233725788,(Zhp),QXt,296924400,593844008]⟩,⟨[Yf,Qg,ZG,Qh,Qa,Qb,Qe,Qi,Qgc,Qt,QA,QbN,QbR,XU,QCo],[4,QXE,QXy,168921412,335310996,Wvy,QYN,159923023520,QYR,122704776,215023952,15338696,295080572,61425261,QXt]⟩,⟨[Yf,Qg,ZG,Qh,Qa,Qb,Qe,Qi,Qgc,Qt,QA,QbN,QbR,QCo,Qcw],[4,QXE,QXy,168921412,335310996,Wvy,QYN,159923023520,QYR,122704776,215023952,15338696,295080572,QXt,61425261]⟩]
private theorem YL:FQ.allOk 14 Y8=true:=by decide +kernel
private abbrev Y9:List FQ.C:=[⟨[Yd,QG,Qh,Qj,Qp,Qc,Qb,Qf,Qd,Qi,Qs,Yp,XH,V9,XdY,Yu],[5,8772380,154615395,287020198,251994796,QXz,374001777,XRa,56735395,199854195675,XOC,118061030,213078898,Xns,9455875,QXz]⟩,⟨[Yd,QG,Qh,Qj,Qp,Qc,Qb,Qf,Qd,Qi,Qs,Yp,XH,QBh,Qco,Yu],[5,8772380,154615395,287020198,251994796,QXz,374001777,XRa,56735395,199854195675,XOC,118061030,213078898,Xns,9455875,QXz]⟩,⟨[Ye,Qg,Qh,Qj,Qp,Qb,Qf,Qe,Qi,Qgc,X2,Qy,Qd,WFR,ZE,Qpi],[6,Wmv,XU6,290062718,Xyi,WCW,Waq,Wja,ZGe,WIi,331467520,(XN9),WgG,QXz,Q0C,QXz]⟩,⟨[Ye,Qg,Qh,Qj,Qp,Qb,Qf,Qe,Qi,Qgc,X2,Qy,WFS,QaM,Yw,Qpi],[6,Wmv,XU6,290062718,Xyi,WCW,Waq,Wja,ZGe,WIi,331467520,(XN9),QXz,WgG,Q0C,QXz]⟩,⟨[Ye,Qg,Qh,Qj,Qp,Qb,Qf,Qe,Qi,Qgc,X2,Qy,WFT,QaM,Yy,Qpi],[6,Wmv,XU6,290062718,Xyi,WCW,Waq,Wja,ZGe,WIi,331467520,(XN9),QXz,WgG,Q0C,QXz]⟩,⟨[Ye,Qh,Qj,Qp,Qb,Qf,Qe,Qi,Qgc,Yi,Qy,YA,Qbf,Yj,Qpi,YB],[6,XU6,290062718,Xyi,WCW,Waq,Wja,ZGe,WIi,Wmv,(XN9),WgG,62409384,Q0C,QXz,102682843]⟩,⟨[Ye,Qh,Qj,Qb,Qf,Qe,Q6,Qi,Qgc,Qq,Qy,Qbf,Yj,QiI,QEZ,YC],[3,53700796,9127560,251581826,Z8U,ZIK,QXz,WSS,WYG,96835358,(-24072658),31204692,ZMj,ZLM,Q0C,(-70836618)]⟩,⟨[Ye,Qb,Qf,Qe,Q6,Qi,Qgc,Qy,Yj,QiI,QEZ,QY7,Ys,QnY,Qr,Qdc],[3,299999505,525,ZIK,92769237,WSS,WYG,19061904,ZMj,ZLM,Q0C,(-7592486),Z32,5283117,281378514,139969920]⟩,⟨[Ye,Qh,Qp,Qb,Qf,Qe,Qc,Qy,Yj,QiI,QEZ,QY7,Ys,QY,QD,QaB],[3,92769237,96835358,251581826,Z8U,ZIK,WYG,(-24072658),ZMj,ZLM,Q0C,(-7592486),Z32,(-9127560),ZPs,QXz]⟩,⟨[Ye,Qh,Qj,Qb,Qf,Qe,Qi,Qgc,Qq,Qy,Yj,QiI,QEZ,QY7,Ys,Qyf],[6,651016788,833677914,367259853,232740207,Wja,ZGe,WIi,Xyi,223662282,Q0C,WgG,22694100,(-15184972),WoA,407711397]⟩,⟨[Ye,Qh,Qj,Qb,Qf,Qe,Q6,Qi,Qgc,Yi,Qq,Qy,Yj,QiI,QEZ,YD],[3,53700796,9127560,251581826,Z8U,ZIK,QXz,WSS,WYG,39631926,96835358,(-24072658),ZMj,ZLM,Q0C,31204692]⟩,⟨[Yd,Qe,Qj,Qp,Qf,Qd,Qi,Qs,XH,Qq,W5,XS,Qa2,Vh,Ql,Qco],[3,70836618,743647266,305282622,41676280,ZIK,WSS,WYG,152249912,36392638,129161875,238097978,(-129161875),55191811,ZLM,ZMj]⟩,⟨[Yd,Qe,QG,Qh,Qj,Qp,Qc,Qb,Qd,Qi,Qs,XH,W5,Qa2,Qeb,Qk2],[5,118061030,8772380,28617122,287020198,251994796,9905526,248003504,56735395,199854195675,XOC,95017868,XRa,(-135903799),Xns,9455875]⟩,⟨[Yd,Qe,Qh,Qj,Qp,Qc,Qb,Qd,Qi,Qs,XH,W5,Qa2,Qf6,Ql,QCs],[5,118061030,28617122,287020198,251994796,9905526,248003504,56735395,199854195675,XOC,95017868,XRa,(-135903799),Xns,8772380,9455875]⟩,⟨[Yd,Qe,Qh,Qj,Qp,Qb,Qd,Zk,QjG,Qa2,QA,Zx,Ze,Ql,Qco,X7],[6,Wmv,88702066,77688276,348830854,600000060,Wja,Zrp,Waq,232185494,Zrp,289173032,(-60454533),WgG,Q0C,WIi]⟩,⟨[Yd,Qe,Qb,Qd,Qg,Qs,Qq,Qa2,QA,Zx,Ze,Ql,Qco,QaW,QaD,QiA],[22,519468532,2200000220,249635738,439679230485,320780515,962583276,444088948,177022592,1666052708,(-221666621),38598472,41605850,51304756,392784192,908627386]⟩,⟨[Yd,Qe,Qh,Qp,Qb,Qd,Qg,Qs,QjG,Qa2,QA,Zx,Ze,Ql,Qco,Zt],[6,Wmv,574656452,5420020,600000060,Wja,WSS,ZPs,38512678,115538034,174971190,289173032,(-60454533),WgG,Q0C,142543552]⟩,⟨[Yd,Qe,Qj,Qp,Qb,Qd,Qg,Qs,Qq,QjG,Qa2,Zx,Ze,Ql,Qco,Qh4],[6,Wmv,77688276,437532920,600000060,Wja,WSS,ZPs,202916584,213483868,465480414,289173032,(-60454533),WgG,Q0C,174971190]⟩,⟨[Yd,Qe,QG,Qh,Qj,Qp,Qb,Qd,Qi,Qs,QjG,Qa2,QA,Zx,XU,Qco],[6,Wmv,WgG,147025796,427630656,290507124,600000060,Wja,ZGe,WIi,38512678,115538034,174971190,289173032,60454533,Q0C]⟩,⟨[Yd,Qe,QG,Qh,Qj,Qp,Qb,Qd,Qi,Qs,QjG,Qa2,QA,Zx,Qco,Qcw],[6,Wmv,WgG,147025796,427630656,290507124,600000060,Wja,ZGe,WIi,38512678,115538034,174971190,289173032,Q0C,60454533]⟩,⟨[Yd,QG,Qh,Qj,Qp,Qc,Qb,Qd,Qi,Qs,QjG,W5,Qa2,WjR,QzZ,WF],[3,ZLM,19694345,119206611,158769093,13515531,179090964,ZIK,WSS,WYG,Xns,60454533,(-36108987),(-87462190),(-70836618),ZMj]⟩,⟨[Yd,QG,Qh,Qj,Qp,Qc,Qb,Qd,Qi,Qs,QjG,W5,Qa2,QK3,YE,WF],[3,ZLM,19694345,119206611,158769093,13515531,179090964,ZIK,WSS,WYG,Xns,60454533,(-36108987),(-63849984),Z32,ZMj]⟩,⟨[Yd,QG,Qh,Qj,Qp,Qc,Qb,Qd,Qi,Qs,QjG,W5,Qa2,Q2J,QLs,WF],[3,ZLM,19694345,119206611,158769093,13515531,179090964,ZIK,WSS,WYG,Xns,60454533,(-36108987),16625572,70836618,ZMj]⟩,⟨[Yg,QG,Qh,Qa,Qb,Qf,Qd,Qi,Qs,Qt,Zk,Yp,XH,V9,XdY,Yu],[4,QXy,199598804,313780380,470403044,156624024,QYN,160512932512,QYR,178149848,178154640,QXE,272261932,Xqa,QXt,178154640]⟩,⟨[Yg,QG,Qh,Qa,Qb,Qf,Qd,Qi,Qs,Qt,Zk,Yp,XH,QBh,Qco,Yu],[4,QXy,199598804,313780380,470403044,156624024,QYN,160512932512,QYR,178149848,178154640,QXE,272261932,Xqa,QXt,178154640]⟩,⟨[Yf,Qg,Qh,Qa,Qb,Qf,Qe,Qi,Qgc,Qt,X2,Qy,Qd,WFR,ZE,Qpi],[1,WLJ,ZLl,33906435,ZZk,Z4e,WJr,40098540688,WcY,148461002,90030753,(Zhp),WLw,Xwq,WKS,Xwq]⟩,⟨[Yf,Qg,Qh,Qa,Qb,Qf,Qe,Qi,Qgc,Qt,X2,Qy,WFS,QaM,Yw,Qpi],[1,WLJ,ZLl,33906435,ZZk,Z4e,WJr,40098540688,WcY,148461002,90030753,(Zhp),Xwq,WLw,WKS,Xwq]⟩,⟨[Yf,Qg,Qh,Qa,Qb,Qf,Qe,Qi,Qgc,Qt,X2,Qy,WFT,QaM,Yy,Qpi],[1,WLJ,ZLl,33906435,ZZk,Z4e,WJr,40098540688,WcY,148461002,90030753,(Zhp),Xwq,WLw,WKS,Xwq]⟩,⟨[Yf,Qh,Qa,Qb,Qf,Qe,Qi,Qgc,Qt,Yi,Qy,YA,Qbf,Yj,Qpi,YB],[1,ZLl,33906435,ZZk,Z4e,WJr,40098540688,WcY,148461002,WLJ,(Zhp),WLw,16464707,WKS,Xwq,27746414]⟩,⟨[Yf,Qh,Qa,Qb,Qf,Qe,Q6,Qi,Qgc,Qy,Ww,Qbf,Yj,QiI,QEZ,YC],[1,49899102,108137535,ZZk,Z4e,WJr,599,39950079686,WcY,(Zhp),74230501,16464707,WKS,WLw,5987130,(-37419610)]⟩,⟨[Yf,Qa,Qw,XQ,Qb,Qe,Qi,Qgc,Wm,Qy,Yj,QiI,QEZ,QY7,Ys,Qr],[3,101784144,36529518,36464679,Xyo,53884263,119999938161,WYG,149699103,(-38417067),8980695,10146018,17961390,(-11974511),WLJ,737100438]⟩,⟨[Yf,Qa,Qb,Qf,Qe,Qc,Qq,Qy,Yj,QiI,QEZ,QY7,Ys,QY,QD,VZ],[3,397406802,397340943,72929358,53884263,WYG,72994197,(-38417067),8980695,10146018,17961390,(-11974511),WLJ,372388809,149763942,222693300]⟩]
private theorem YM:FQ.allOk 15 Y9=true:=by decide +kernel
private abbrev YY:List FQ.C:=[⟨[Yf,Qh,Qa,Qb,Qf,Qe,Q6,Qi,Qgc,Yi,Qy,Ww,Yj,QiI,QEZ,YD],[1,49899102,108137535,ZZk,Z4e,WJr,599,39950079686,WcY,20954903,(Zhp),74230501,WKS,WLw,5987130,16464707]⟩,⟨[Yg,Qe,QG,Qh,Qa,Qb,Qd,Qi,Qs,Qt,Zk,XH,W5,Qa2,Qeb,Qk2],[4,QXE,QXy,42974780,313780380,313779020,QYN,VgP,QYR,334773872,21530616,122583492,156624024,(-178154640),Xqa,QXt]⟩,⟨[Yg,Qe,Qh,Qa,Qb,Qd,Qi,Qs,Qt,Zk,XH,W5,Qa2,Qf6,Ql,QCs],[4,QXE,42974780,313780380,313779020,QYN,VgP,QYR,334773872,21530616,122583492,156624024,(-178154640),Xqa,QXy,QXt]⟩,⟨[Yg,Qe,QG,Qh,Qa,Qb,Qd,Qi,Qs,Zk,XH,W5,Qa2,Qcv,Wc,Qj0],[12,449035320,40584072,798472084,606567268,606563188,215537052,480599053392,240000006000,399365720,1372072092,637259008,(-1036624728),134353721,35922780,836934680]⟩,⟨[Yg,Qe,QG,Qa,Qb,Qd,Qg,Qq,Qa2,Zx,Qcv,Wc,QfG,QY,Vn,QD],[4,QXE,QXy,1210549744,Wvy,QYN,QYR,583521316,WKN,817160652,(XOj),QXt,783120120,399279268,WKN,199685256]⟩,⟨[Yg,Qe,Qh,Qa,Qc,Qb,Qd,Qi,Qs,QjG,Qa2,Zx,Ze,Ql,Qco,Qr],[4,QXE,69078784,235468368,99842628,Wvy,QYN,159800318744,QYR,130520020,WKN,295080572,(XOj),QXy,QXt,982800584]⟩,⟨[Yg,Qe,Qa,Qb,Qd,Qg,Qq,Qa2,Zx,Ze,Ql,Qco,QY,Vn,QD,Vg],[4,QXE,1210549744,Wvy,QYN,QYR,583521316,WKN,817160652,(XOj),QXy,QXt,399279268,WKN,199685256,783120120]⟩,⟨[Yg,QG,Qh,Qa,Qb,Qd,Qi,Qs,Qt,Zk,W5,Qa2,QA,WjR,QzZ,WF],[2,6764012,38374141,162519107,190663012,35922842,80043553062,ZJN,127984517,5136391,61425261,(-66561652),28144585,(-91099630),(-74839220),5987130]⟩,⟨[Yg,QG,Qh,Qa,Qb,Qd,Qi,Qs,Qt,Zk,W5,Qa2,QA,QK3,YE,WF],[6,20292036,115122423,487557321,571989036,107768526,240130659186,WIi,383953551,15409173,184275783,(-199684956),84433755,(-198459670),74839220,17961390]⟩,⟨[Yg,QG,Qh,Qa,Qb,Qd,Qi,Qs,Qt,Zk,W5,Qa2,QA,Q2J,QLs,WF],[2,6764012,38374141,162519107,190663012,35922842,80043553062,ZJN,127984517,5136391,61425261,(-66561652),28144585,16260410,74839220,5987130]⟩]
private theorem YR:FQ.allOk 15 YY=true:=by decide +kernel
private abbrev YZ:List FQ.C:=[⟨[Yb,Qd,Qj,Qk,Qb,Qf,Ql,Qi,Qm,QE,Qz,Qu,Wr,Qv,QB,QR],[1,WLF,296699255,450,487576844,300,Xsa,418892384,XqC,XoD,90432868,287541494,(-218250367),Xmk,XoN,3542137]⟩,⟨[Yb,Qd,Qj,Qk,Qb,Qf,Qi,Qm,QE,Qz,Qu,Wr,Qv,QB,XE,W4],[1,WLF,296699255,450,487576844,300,418892384,XqC,XoD,90432868,287541494,(-218250367),Xmk,XoN,Xsa,3542137]⟩,⟨[Yb,Qd,Q7,Wv,Qj,Qw,Qb,Ql,Q6,Qi,Qm,Wm,QE,Qu,QZ,Xh],[4,Q32,Q41,Q5l,463336476,2400,WUs,Q5D,361727272,952107192,ZNM,600,Wd8,Wl8,(-218250967),Q3Z]⟩,⟨[Yb,Qd,Q7,Wv,Qj,Qw,Qb,Q6,Qi,Qm,Wm,QE,Qu,QZ,XE,W4],[4,Q32,Q41,Q5l,463336476,2400,WUs,361727272,952107192,ZNM,600,Wd8,Wl8,(-218250967),Q5D,Q3Z]⟩,⟨[Yb,Qd,Q7,Wv,Qa,Qj,Qw,Qb,Ql,Q6,Qi,Qm,QE,Qu,QeP,W4],[4,Q32,Q41,Q5l,600,463336476,2400,WUs,Q5D,361727872,952106592,ZNM,Wd8,Wl8,218250967,Q3Z]⟩,⟨[Yb,Qd,Q7,Qa,Qb,Qf,Ql,Zk,WK,QX,QC,QcE,QbX,Qba,Xh,QdV,W8],[96,3548243904,1068535872,26311406616,41121700076,5685662548,2084741280,719684364,9254462172,1365994368,20625729668,646310004,(-81576391),1404650880,340045152,15659809084,17132036736]⟩,⟨[Yb,Qd,Q7,Qa,Z1,Qb,Ql,Qe,Qm,QE,QbX,Qba,Xh,QdV,Qr,WfJ],[4,Q32,Q41,600,Wl8,WUs,Q5D,Zap,W7t,Wd8,69291427,Q5l,Q3Z,Zko,1837002676,1150167176]⟩,⟨[Yb,Qd,Q7,Qa,Qb,Ql,Qe,Qm,QX,QC,QbX,Qba,Xh,Qfh,QdY,Qr,We1],[4,Q32,Q41,2662067624,WUs,Q5D,Zap,W7t,Wl8,Zko,(-505793361),Q5l,Q3Z,Wl8,1093253144,325105228,2662069424]⟩,⟨[Yb,Qd,Q7,Qa,Qb,Ql,Qe,QE,WY,QbX,Qba,Xh,QdV,QY,QD,VU],[4,Q32,Q41,600,WUs,Q5D,ZNM,Wd8,Wl8,69291427,Q5l,Q3Z,361730272,(-463336476),475563136,1150167176]⟩,⟨[Yb,Qd,Q7,Qa,Qb,Ql,Qe,Qm,WQ,QbX,Qba,Xh,QdV,Qby,XN,Qr],[4,Q32,Q41,1150167776,WUs,Q5D,Zap,W7t,2400,(-218250367),Q5l,Q3Z,Zko,Wd8,Wl8,1837002676]⟩,⟨[Yb,Qd,Q7,Qj,Qb,Qf,Ql,Qe,Qm,QC,QbX,Qba,Xh,Qby,Qad,Qb2],[4,Q32,Q41,4999030020,619272964,1331033812,Q5D,Zap,W7t,Zko,Z0R,Q5l,Q3Z,Wd8,1692764084,1150167776]⟩,⟨[Yb,Qd,Q7,Qk,Qb,Qf,Ql,Qe,Qm,QC,QbX,Qba,Xh,Qby,Qad,Qe0],[4,Q32,Q41,2499515010,4368545479,81276307,Q5D,Zap,W7t,Zko,Z0R,Q5l,Q3Z,Wd8,443006579,1349347234]⟩,⟨[Yb,Qd,Q7,Qh,Qa,Qb,Qf,Ql,Qe,Qm,QX,QC,QbX,Qba,Xh,Qix,QjH],[12,Z8g,ZZo,3397696892,2401999692,4757667184,1093253144,Z4G,1428159888,713344704,Z1q,1137995452,1109157623,Z1L,Z7Y,4869135808,2519942552]⟩,⟨[Yb,Qd,Q7,Wv,Qa,Qb,Qf,Zk,WK,QX,QC,QcE,QbX,XE,W4,QdV,W8],[96,3548243904,1068535872,1404650880,26311406616,41121700076,5685662548,719684364,9254462172,1365994368,20625729668,646310004,(-81576391),2084741280,340045152,15659809084,17132036736]⟩,⟨[Yb,Qd,Q7,Wv,Qa,Z1,Qb,Qe,Qm,QE,QbX,XE,W4,QdV,Qr,WfJ],[4,Q32,Q41,Q5l,600,Wl8,WUs,Zap,W7t,Wd8,69291427,Q5D,Q3Z,Zko,1837002676,1150167176]⟩,⟨[Yb,Qd,Q7,Wv,Qa,Qb,Qe,Qm,QX,QC,QbX,XE,W4,Qfh,QdY,Qr,We1],[4,Q32,Q41,Q5l,2662067624,WUs,Zap,W7t,Wl8,Zko,(-505793361),Q5D,Q3Z,Wl8,1093253144,325105228,2662069424]⟩,⟨[Yb,Qd,Q7,Wv,Qa,Qb,Qe,QE,WY,QbX,XE,W4,QdV,QY,QD,VU],[4,Q32,Q41,Q5l,600,WUs,ZNM,Wd8,Wl8,69291427,Q5D,Q3Z,361730272,(-463336476),475563136,1150167176]⟩,⟨[Yb,Qd,Q7,Wv,Qa,Qb,Qe,Qm,WQ,QbX,XE,W4,QdV,Qby,XN,Qr],[4,Q32,Q41,Q5l,1150167776,WUs,Zap,W7t,2400,(-218250367),Q5D,Q3Z,Zko,Wd8,Wl8,1837002676]⟩,⟨[Yb,Qd,Q7,Wv,Qj,Qb,Qf,Qe,Qm,QC,QbX,XE,W4,Qby,Qad,Qb2],[4,Q32,Q41,Q5l,4999030020,619272964,1331033812,Zap,W7t,Zko,Z0R,Q5D,Q3Z,Wd8,1692764084,1150167776]⟩,⟨[Yb,Qd,Q7,Wv,Qk,Qb,Qf,Qe,Qm,QC,QbX,XE,W4,Qby,Qad,Qe0],[4,Q32,Q41,Q5l,2499515010,4368545479,81276307,Zap,W7t,Zko,Z0R,Q5D,Q3Z,Wd8,443006579,1349347234]⟩,⟨[Yb,Qd,Q7,Wv,Qh,Qa,Qb,Qf,Qe,Qm,QX,QC,QbX,XE,W4,Qix,QjH],[12,Z8g,ZZo,Z1L,3397696892,2401999692,4757667184,1093253144,1428159888,713344704,Z1q,1137995452,1109157623,Z4G,Z7Y,4869135808,2519942552]⟩,⟨[Yb,Qd,Q7,Wv,Qh,Qj,Qb,Qf,Ql,Qi,Qm,QE,QC,WQ,Qh2,Q56],[12,Z8g,ZZo,Z1L,3450503328,174859292,4700750752,Wl8,Z4G,2856319776,2141504592,Z1q,1085189016,Z3y,479171985,Z7Y]⟩,⟨[Yd,Qe,Qh,Qj,Qp,Qc,Qb,Qf,Qd,Qi,Qs,XH,Qy,Ql,QPG,Wc,Ym],[20,472244120,618461580,1148080792,1007979184,Z9t,1496007108,503993092,226941580,799416782700,400000010000,380071472,201925744,35089520,QXz,37823500,QXz]⟩,⟨[Yd,Qe,Qh,Qj,Qp,Qc,Qb,Qf,Qd,Qi,Qs,XH,Qy,QPH,QeU,Qk2,Ym],[20,472244120,618461580,1148080792,1007979184,Z9t,1496007108,503993092,226941580,799416782700,400000010000,380071472,201925744,QXz,35089520,37823500,QXz]⟩,⟨[Yd,Qe,Qh,Qj,Qp,Qc,Qb,Qf,Qd,Qi,Qs,XH,Qy,QPI,QeU,Yx,Ym],[20,472244120,618461580,1148080792,1007979184,Z9t,1496007108,503993092,226941580,799416782700,400000010000,380071472,201925744,QXz,35089520,37823500,QXz]⟩,⟨[Yd,Qh,Qj,Qp,Qc,Qb,Qf,Qd,Q6,Qi,Qs,Yp,Qy,Wxt,QkD,Yz,Ym],[1,22533986,47337128,47043322,22147304,76478174,23521836,11347079,8389093,W9J,WcY,Z32,6740650,1754476,32548868,1891175,5536826]⟩,⟨[Yg,Qe,Qh,Qa,Qb,Qf,Qd,Qi,Qs,Qt,Zk,XH,Qy,Ql,QPG,Wc,Ym],[1,WLJ,ZLl,78445095,117600761,39156006,WJr,40128233128,WcY,44537462,44538660,30645873,Xqa,WLw,11134665,WKS,11134665]⟩,⟨[Yg,Qe,Qh,Qa,Qb,Qf,Qd,Qi,Qs,Qt,Zk,XH,Qy,QPH,QeU,Qk2,Ym],[1,WLJ,ZLl,78445095,117600761,39156006,WJr,40128233128,WcY,44537462,44538660,30645873,Xqa,11134665,WLw,WKS,11134665]⟩,⟨[Yg,Qe,Qh,Qa,Qb,Qf,Qd,Qi,Qs,Qt,Zk,XH,Qy,QPI,QeU,Yx,Ym],[1,WLJ,ZLl,78445095,117600761,39156006,WJr,40128233128,WcY,44537462,44538660,30645873,Xqa,11134665,WLw,WKS,11134665]⟩,⟨[Yg,Qh,Qa,Qb,Qf,Qd,Qi,Qs,Qt,Zk,Yp,Qy,Ww,Wxt,QkD,Yz,Ym],[3,149699103,249459517,359864399,110405902,53884263,120299953992,WYG,112426038,112429632,112258830,36536021,35310580,10146018,161823753,8980695,28107408]⟩,⟨[YI,Qd,Qj,Qf,Ql,Qi,Qm,QE,WX,Qgr,Qq,W5,XS,Qgk,Vh,Qv,W1],[4,QXE,499084372,75944060,QYN,159800318744,QYR,43906,43906,317445032,75942700,275541504,487153850,(-275585410),114317521,QXy,QXt]⟩]
private theorem YK:FQ.allOk 16 YZ=true:=by decide +kernel
private abbrev Y0:List FQ.C:=[⟨[Ya,Q7,Wv,Qh,Qp,Z1,Qb,Qf,Ql,Qi,Qm,Qt,QE,WFL,QdU,Q56,Qox],[1,Xmk,XoN,377974312,90432418,79668113,418285267,69291427,Xsa,329679191,XqC,91652543,XoD,WLF,214859187,3542137,Z0R]⟩,⟨[Ya,Q7,Wv,Qh,Qj,Qc,Qk,Qb,Qf,Ql,Qi,Qm,QE,WFL,QdU,V9,Q56,YF],[20,222611640,292635600,7559486240,1463264316,Z3y,426712032,7516176488,2662069424,434321100,4760532960,3569174320,284582160,739217480,2378944724,239779877,70842740,Z3y]⟩,⟨[Ya,Q7,Wv,Qh,Qj,Qp,Qb,Qf,Ql,Qi,Qm,QE,WFL,QdU,Qfe,W4,Qox],[12,ZZo,Z1L,4535691744,174859292,1085189016,4700750752,Wl8,Z4G,2856319776,2141504592,Z1q,Z8g,3215655148,79668113,Z7Y,Z3y]⟩,⟨[Ya,Q7,Wv,Qh,Qj,Qc,Qk,Qb,Qf,Ql,Qi,Qm,QE,WFL,QdU,QBh,W4,YF],[20,222611640,292635600,7559486240,1463264316,Z3y,426712032,7516176488,2662069424,434321100,4760532960,3569174320,284582160,739217480,2378944724,239779877,70842740,Z3y]⟩,⟨[Ya,Wv,Qh,Qa,Qb,Qf,Ql,Qi,Qm,Qt,QE,WFL,QoA,Qbs,Vh,Qv,W4],[12,Z1L,3555396988,1150171376,4700750752,Wl8,Z4G,3766649500,2141504592,910329724,Z1q,Z8g,1255065636,980294756,(ZzV),ZZo,Z7Y]⟩,⟨[Ya,Q7,Wv,Qh,Qa,Qb,Ql,Qi,Qm,Qt,QE,WFL,XY,QoA,ZJ,QeD,W4],[4,Q41,Q5l,1455272308,980295356,1893681836,Q5D,2562609508,ZNM,1610502916,Wd8,Q32,56624940,418355212,923669816,189938497,Q3Z]⟩,⟨[Ya,Qd,Qa,Qw,Qb,Ql,Q6,Qi,Qm,QE,Qy,Qh9,QnJ,Qm8,Wa0,Qr,XN],[1,WLF,287542544,650,487576694,Xsa,377974312,238026648,XqC,XoD,(-218250967),141549677,Xmk,XoN,3542137,459250669,Znv]⟩,⟨[Ya,Qd,Qh,Qf,Ql,Q6,Qi,Qm,QE,Qy,Qh9,QnJ,Qm8,Wa0,Qr,WP,XM],[3,XPM,575082838,Znv,WYS,558840098,Zsq,WYg,WXm,(ZzV),424649031,WWp,WXq,WSu,XWU,ZYk,1462730532]⟩,⟨[Ya,Qd,Qh,Qa,Ql,Qi,Qm,QE,Qy,Qh9,QnJ,Qm8,Wa0,Qr,Qad,WP,Qe0],[1,WLF,377974312,775119238,Xsa,238026648,XqC,XoD,Z0R,141549677,Xmk,XoN,3542137,459250669,90432568,487576694,377974962]⟩,⟨[Ya,Qd,Qb,Ql,Q6,Qi,Qm,QE,Qq,Qy,Qh9,QnJ,Qm8,Wa0,Qr,Qa3,QnY],[1,WLF,775119888,Xsa,377974962,238026648,XqC,XoD,650,(-218250967),141549677,Xmk,XoN,3542137,459250019,287543194,Znv]⟩,⟨[Ya,Qd,Qh,Qj,Qp,Qb,Qf,Ql,Qi,Qm,QE,Qy,Qh9,QnJ,Qm8,Wa0,Qyf],[1,WLF,377974312,387131673,90432418,298589213,188987481,Xsa,238026648,XqC,XoD,Z0R,141549677,Xmk,XoN,3542137,WtY]⟩,⟨[Ya,Qd,Qh,Qa,Qb,Qf,Ql,Qe,QE,Qy,Qh9,QnJ,Qm8,Wa0,QY,QD,VZ],[3,XPM,575082838,287542844,ZYk,Znv,WYS,WYg,WXm,(ZzV),424649031,WWp,WXq,WSu,XWU,356672352,558840098]⟩,⟨[Ya,Qd,Wv,Qh,Qj,Qf,Ql,Qi,Qm,QE,QdU,Qq,W5,XS,Yh,Vh,Qv,W4],[4,Q32,Q5l,1950303576,4090593708,408948744,Q5D,952106592,ZNM,Wd8,975159324,1209085344,770679016,1618034688,(-770679016),371562913,Q41,Q3Z]⟩,⟨[Ya,Qd,Q7,Wv,Qh,Qj,Qk,Qb,Qf,Ql,Qi,Qm,QE,QdU,W5,Yh,Qeb,Qdr],[20,739217480,222611640,292635600,5324125848,1463264316,426712032,5280816096,426709032,434321100,4760532960,3569174320,284582160,1639727244,Z3y,(-2235360392),239779877,70842740]⟩,⟨[Ya,Qd,Qh,Qj,Qk,Qb,Qf,Ql,Qi,Qm,QE,QdU,W5,Yh,Qf6,Qv,Qba,Wkj],[20,739217480,5324125848,1463264316,426712032,5280816096,426709032,434321100,4760532960,3569174320,284582160,1639727244,Z3y,(-2235360392),239779877,222611640,292635600,70842740]⟩,⟨[Ya,Qd,Q7,Qh,Qj,Qk,Qb,Ql,Qi,Qm,QE,QdU,W5,Yh,Qcv,QB,Vz,ZSV],[4,Q32,Q41,1007930632,178863788,142236944,1084610488,Q5D,952106592,ZNM,Wd8,441734524,503966616,(-503966616),33732341,Q5l,Q3Z,142236344]⟩,⟨[Ya,Qd,Q7,Qh,Qj,Qb,Qf,Ql,Qi,Qm,QE,Qq,Qh9,Qcv,QB,Vz,XET],[4,Q32,Q41,1873626920,1548526692,1194356852,755949924,Q5D,952106592,ZNM,Wd8,361729672,566198708,Z0R,Q5l,Q3Z,1117680196]⟩,⟨[Ya,Qd,Wv,Qh,Qp,Qb,Ql,Zk,QE,Yl,Yh,QA,Qh9,Ze,Qv,W4,Qr,W8],[12,Z8g,Z1L,3271689304,475561336,5850920328,Z4G,475563136,Z1q,1264002440,3316444184,134064544,3275474732,(-654752901),ZZo,Z7Y,4023625380,2141504592]⟩,⟨[Ya,Qd,Wv,Qc,Qb,Ql,Qe,Qm,QE,Yl,Yh,Qh9,Ze,Qv,W4,Qr,QaD,QiA],[28,1034904472,409689840,4200,13652147432,608049540,3332373072,1664470976,398415024,1150174176,5750852680,10864399612,(-1527756769),311656296,99179836,10558684380,2300334352,4832437856]⟩,⟨[Ya,Qd,Wv,Qh,Qa,Qc,Ql,Qe,Qm,QE,Yh,Qh9,Ze,Qv,W4,Qr,WP,QaA],[4,Q32,Q5l,1511897248,3100476952,180865136,Q5D,Zap,W7t,Wd8,(-180865136),204468436,114507711,Q41,Q3Z,1837002676,WUs,1331034712]⟩,⟨[Ya,Qd,Wv,Qh,Qp,Qb,Ql,Qe,Qm,QX,Yl,Yh,Qh9,Ze,Qv,W4,Qr,Qh4],[12,Z8g,Z1L,1064622920,2682627720,5850920328,Z4G,1428159888,713344704,Z1q,2044379416,4877198136,3275474732,(-654752901),ZZo,Z7Y,2828380308,1426689408]⟩,⟨[Ya,Qd,Wv,Qh,Qa,Qb,Ql,Qe,QE,Yh,QA,Qh9,Ze,Qv,W4,QY,Vn,QD],[12,Z8g,Z1L,4535691744,788441104,5850920328,Z4G,2141504592,Z1q,788439304,2662069424,3275474732,(-654752901),ZZo,Z7Y,(-5137269668),788439304,1426689408]⟩,⟨[Ya,Qd,Q7,Wv,Qh,Qa,Qb,Ql,Qi,Qm,QE,QX,Yl,Yh,QA,Qh9,XU,W4],[24,887060976,267133968,351162720,7787066071,292564791,11701840656,521185320,5712639552,4283009184,48937401,292561191,1284317417,4145513442,2755504014,6550949464,1309505802,85011288]⟩,⟨[Ya,Qd,Q7,Wv,Qh,Qa,Qb,Ql,Qi,Qm,QE,QX,Yl,Yh,QA,Qh9,W4,Qcw],[24,887060976,267133968,351162720,7787066071,292564791,11701840656,521185320,5712639552,4283009184,48937401,292561191,1284317417,4145513442,2755504014,6550949464,85011288,1309505802]⟩,⟨[Ya,Q7,Wv,Qh,Qk,Qb,Qf,Ql,Qi,Qm,QE,Yl,W5,Yh,QA,WeN,Qkq,Xh],[24,267133968,351162720,6333619526,292564791,7048943430,292561191,521185320,5712639552,4283009184,341498592,411313549,2326450413,(-1092509766),136492410,(-1320142456),(-887060976),85011288]⟩,⟨[Ya,Q7,Wv,Qh,Qk,Qb,Qf,Ql,Qi,Qm,QE,Yl,W5,Yh,QA,QPd,Yo,Xh],[24,267133968,351162720,6333619526,292564791,7048943430,292561191,521185320,5712639552,4283009184,341498592,411313549,2326450413,(-1092509766),136492410,(-1024455464),295686992,85011288]⟩,⟨[Ya,Q7,Wv,Qh,Qk,Qb,Qf,Ql,Qi,Qm,QE,Yl,W5,Yh,QA,W1l,Qey,Xh],[24,267133968,351162720,6333619526,292564791,7048943430,292561191,521185320,5712639552,4283009184,341498592,411313549,2326450413,(-1092509766),136492410,433081480,887060976,85011288]⟩]
private theorem YO:FQ.allOk 17 Y0=true:=by decide +kernel
private abbrev Y1:List FQ.C:=[⟨[Ya,Qd,Qh,Qj,Qc,Qk,Qb,Qf,Ql,Qi,Qm,QE,QdU,Qy,Qv,Qba,Qvi,Vz,Yv],[10,369608740,3779743120,731632158,1117680196,213356016,3758088244,1331034712,217160550,2380266480,1784587160,142291080,819863622,479559754,111305820,146317800,WtY,35421370,WtY]⟩,⟨[Ya,Qd,Qh,Qj,Qb,Qf,Ql,Qi,Qm,QE,QdU,Qq,Qy,Qv,Qba,Qvi,Vz,Qjc],[3,XPM,1405220190,43714823,ZYk,Znv,WYS,Zsq,WYg,WXm,693031165,271297254,(ZzV),WWp,WXq,WtY,WSu,WtY]⟩,⟨[Ya,Qd,Qh,Qj,Qc,Qk,Qb,Qf,Ql,Qi,Qm,QE,QdU,Qy,Qvj,Qbf,QB,Qdr,Yv],[10,369608740,3779743120,731632158,1117680196,213356016,3758088244,1331034712,217160550,2380266480,1784587160,142291080,819863622,479559754,WtY,111305820,146317800,35421370,WtY]⟩,⟨[Ya,Qd,Qh,Qj,Qb,Qf,Ql,Qi,Qm,QE,QdU,Qq,Qy,Qvj,Qbf,QB,Qdr,Qjc],[3,XPM,1405220190,43714823,ZYk,Znv,WYS,Zsq,WYg,WXm,693031165,271297254,(ZzV),WtY,WWp,WXq,WSu,WtY]⟩,⟨[Ya,Qd,Qh,Qj,Qc,Qk,Qb,Qf,Ql,Qi,Qm,QE,QdU,Qy,Qsu,Qbf,XH,Wxo,Yv],[10,369608740,3779743120,731632158,1117680196,213356016,3758088244,1331034712,217160550,2380266480,1784587160,142291080,819863622,479559754,WtY,111305820,146317800,35421370,WtY]⟩,⟨[Ya,Qd,Qh,Qj,Qb,Qf,Ql,Qi,Qm,QE,QdU,Qq,Qy,Qsu,Qbf,XH,Wxo,Qjc],[3,XPM,1405220190,43714823,ZYk,Znv,WYS,Zsq,WYg,WXm,693031165,271297254,(ZzV),WtY,WWp,WXq,WSu,WtY]⟩,⟨[Ya,Qh,Qj,Qc,Qk,Qb,Qf,Ql,Qi,Qm,QE,WFL,Qy,Qv,Qkj,Qyu,QUk,WpV,Yv],[10,3779743120,731632158,1117680196,213356016,3758088244,1331034712,217160550,2380266480,1784587160,142291080,369608740,479559754,49046311,62259509,146317800,1189472362,35421370,WtY]⟩,⟨[Ya,Qh,Qj,Qb,Qf,Ql,Qi,Qm,QE,WFL,Qq,Qy,Qkj,Qyu,QUk,WpV,Qjc,Vcv],[3,1405220190,43714823,ZYk,Znv,WYS,Zsq,WYg,WXm,XPM,271297254,(ZzV),WWp,WXq,80393223,WSu,WtY,180880141]⟩,⟨[Ya,Qh,Qa,Qb,Qf,Ql,Q6,Qi,Qm,QE,Qy,Ww,Qyu,QUk,WpV,QCt,Quh,Qkq],[6,1377748107,575085688,2350375376,575084788,130296330,890097765,1428159888,1070752296,85374648,(-159336226),XWU,87790680,160786446,21252822,66783492,130296324,(-221765244)]⟩,⟨[Ya,Qa,Qw,Qb,Ql,Q6,Qi,Qm,QE,Qy,Qyu,WpV,QCt,Quh,QPd,Yo,Qr,XN],[3,862627632,1950,1462730082,WYS,1133922936,Zsq,WYg,WXm,(-654752901),WXq,WSu,WWp,65148162,(XN5),WLF,1377752007,862627182]⟩,⟨[Ya,Qh,Qf,Ql,Q6,Qi,Qm,QE,Qy,Qyu,WpV,QCt,Quh,QPd,Yo,Qr,WP,XM],[3,575082838,Znv,WYS,558840098,Zsq,WYg,WXm,(ZzV),WXq,WSu,WWp,65148162,(XN5),WLF,XWU,ZYk,1462730532]⟩,⟨[Ya,Qh,Qa,Ql,Qi,Qm,QE,Qy,Qyu,WpV,QCt,Quh,QPd,Yo,Qr,Qad,WP,Qe0],[3,1133922936,2325357714,WYS,Zsq,WYg,WXm,479171985,WXq,WSu,WWp,65148162,(XN5),WLF,1377752007,271297704,1462730082,1133924886]⟩,⟨[Ya,Qb,Ql,Q6,Qi,Qm,QE,Qq,Qy,Qyu,WpV,QCt,Quh,QPd,Yo,Qr,Qa3,QnY],[3,2325359664,WYS,1133924886,Zsq,WYg,WXm,1950,(-654752901),WXq,WSu,WWp,65148162,(XN5),WLF,1377750057,862629582,862627182]⟩,⟨[Ya,Qh,Qj,Qp,Qb,Qf,Ql,Qi,Qm,QE,Qy,Qyu,WpV,QCt,Quh,QPd,Yo,Qyf],[3,1133922936,1161395019,271297254,895767639,566962443,WYS,Zsq,WYg,WXm,479171985,WXq,WSu,WWp,65148162,(XN5),WLF,838260147]⟩,⟨[Ya,Qh,Qa,Qb,Qf,Ql,Qe,QE,Qy,Qyu,WpV,QCt,Quh,QPd,Yo,QY,QD,VZ],[3,575082838,287542844,ZYk,Znv,WYS,WYg,WXm,(ZzV),WXq,WSu,WWp,65148162,(XN5),WLF,XWU,356672352,558840098]⟩,⟨[Ya,Qh,Qk,Qb,Qf,Ql,Q6,Qi,Qm,QE,WFL,Qy,Ww,Qyu,WpV,QCt,Quh,Qey],[6,1377748107,575085688,2925461064,575084788,130296330,890097765,1428159888,1070752296,85374648,60978798,(-159336226),XWU,87790680,21252822,66783492,130296324,160786446]⟩]
private theorem YP:FQ.allOk 18 Y1=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem stableA64_0_63:Rules53 .a 64 ⟨775119238,287542544,-459250669,218250967,159723995,-377974362,-69291427,14229108,36960874,50,0,150000500,-141549677,21716055,11130582,14631780,3542137⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have c8:=h.q.hc
  have c9:=h.bi
  have d0:=h.q.hL
  have d1:=h.pay.pole.1
  have d2:=h.q.hi
  have d3:=h.so
  have d4:=h.cz
  have d5:=h.q.hX
  have d6:=h.q.he.2
  have d7:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨K,Q,W,a2⟩|⟨K,Q,W,a2,b1⟩|⟨K,Q⟩|⟨K,Q,W⟩|⟨K,Q⟩|⟨K,Q,W⟩|⟨K,Q,W⟩|⟨K,Q⟩
  ·exact jnp16 YK 0 c8 d7 h.b0 c9 d3 d4 un ut yn ezr erz K Q W a2
  ·exact jnp16 YK 1 c8 d7 h.b0 c9 d3 un ut yn ezr erz K Q W a2 b1
  ·exact jnp16 YK 2 c8 d0 d5 d7 h.q.hr c9 d4 re un ut ue yn erz K Q
  ·exact jnp16 YK 3 c8 d0 d5 d7 h.q.hr c9 re un ut ue yn erz K Q W
  ·exact jnp16 YK 4 c8 d0 d5 d2 d7 h.q.hr c9 d4 re un ut yn erz K Q
  ·rcases splitGap53 h.q.hp (by decide) (7) with D|D
   ·exact jLb fun A=>FQ.f6 YQ 0 d7 ez kwz K D
   ·rcases h.zeros60 with ⟨F,S⟩|⟨F,S⟩|⟨F,S,l,a1⟩|⟨F,S,l,a1⟩|⟨F,S,l,a1⟩|⟨F,S,l,a1⟩|⟨F,S,l,a1⟩
    ·exact jnp16 YK 5 c8 d0 d2 c9 d3 d4 av uk ay ez az K Q W D F
    ·rcases splitGap53 (remAeps73 a) (by decide) (0) with J|J
     ·rcases h.vCases with U|⟨U,a3,a9,b2,c1,b5⟩
      ·rcases step53 r (16) with B|B;exact jnp16 YK 6 c8 d0 d2 h.q.hK c9 d4 d1 ut yn K Q W D U B;exact jnp16 YK 7 c8 d0 d2 c9 d4 d1 ut ay ez K Q W S J U B
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv U
       exact jnp16 YK 8 c8 d0 d2 c9 d4 d1 yn kz K Q W D U b5 ve
     ·rcases step53 w (0) with U|U
      ·rcases h.vCases with B|⟨B,c2,c5,c6,c7,c3⟩
       ·exact jnp16 YK 9 c8 d0 d2 c9 d4 d1 ut kwz K Q W D J U B
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv B
        exact jLb fun A=>FQ.f2 YT 0 ya J c2
      ·rcases step53 k (0) with B|B;exact jnp16 YK 10 c8 d0 d7 c9 d3 d4 d1 ut ez K Q W J U B;exact jnp16 YK 11 c8 d0 h.b0 c9 d3 d4 d1 ut ez K Q W J U B
    ·exact jnp16 YK 12 c8 d0 d6 d2 c9 d3 d4 d1 ut ay ez K Q W S l
    ·exact jnp16 YK 12 c8 d0 d6 d2 c9 d3 d4 d1 ut ay ez K Q W S l
    ·exact jnp16 YK 12 c8 d0 d6 d2 c9 d3 d4 d1 ut ay ez K Q W S l
    ·exact jnp16 YK 12 c8 d0 d6 d2 c9 d3 d4 d1 ut ay ez K Q W S l
    ·exact jnp16 YK 12 c8 d0 d6 d2 c9 d3 d4 d1 ut ay ez K Q W S l
  ·rcases splitGap53 h.q.hp (by decide) (7) with D|D
   ·exact jLb fun A=>FQ.f6 YQ 0 d7 ez kwz K D
   ·rcases h.zeros60 with ⟨F,S⟩|⟨F,S⟩|⟨F,S,l,a1⟩|⟨F,S,l,a1⟩|⟨F,S,l,a1⟩|⟨F,S,l,a1⟩|⟨F,S,l,a1⟩
    ·exact jnp16 YK 13 c8 d0 d5 d2 c9 d3 av uk ay ez az K Q W D F
    ·rcases splitGap53 (remAeps73 a) (by decide) (0) with J|J
     ·rcases h.vCases with U|⟨U,a3,a9,b2,c1,b5⟩
      ·rcases step53 r (16) with B|B;exact jnp16 YK 14 c8 d0 d5 d2 h.q.hK c9 d1 ut yn K Q W D U B;exact jnp16 YK 15 c8 d0 d5 d2 c9 d1 ut ay ez K Q W S J U B
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv U
       exact jnp16 YK 16 c8 d0 d5 d2 c9 d1 yn kz K Q W D U b5 ve
     ·rcases step53 w (0) with U|U
      ·rcases h.vCases with B|⟨B,c2,c5,c6,c7,c3⟩
       ·exact jnp16 YK 17 c8 d0 d5 d2 c9 d1 ut kwz K Q W D J U B
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv B
        exact jLb fun A=>FQ.f2 YT 0 ya J c2
      ·rcases step53 k (0) with B|B;exact jnp16 YK 18 c8 d0 d5 d7 c9 d3 d1 ut ez K Q W J U B;exact jnp16 YK 19 c8 d0 d5 h.b0 c9 d3 d1 ut ez K Q W J U B
    ·exact jnp16 YK 20 c8 d0 d5 d6 d2 c9 d3 d1 ut ay ez K Q W S l
    ·exact jnp16 YK 20 c8 d0 d5 d6 d2 c9 d3 d1 ut ay ez K Q W S l
    ·exact jnp16 YK 20 c8 d0 d5 d6 d2 c9 d3 d1 ut ay ez K Q W S l
    ·exact jnp16 YK 20 c8 d0 d5 d6 d2 c9 d3 d1 ut ay ez K Q W S l
    ·exact jnp16 YK 20 c8 d0 d5 d6 d2 c9 d3 d1 ut ay ez K Q W S l
  ·exact jnp16 YK 21 c8 d0 d5 d6 d7 c9 d3 d4 un ut yn ez kwz K Q
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have c9:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨K,Q⟩|⟨K,Q,W⟩|⟨K,Q,W⟩|⟨K,Q⟩;rcases hf with D|D;exact jnp17 YO 0 h.q.hL h.q.hX c9 h.q.hv.2 h.q.hK h.bi h.so h.cz un ut uv yn cm hg Q D;exact jnp17 YO 1 h.q.hL h.q.hX c9 h.q.hv.1 h.q.ha h.b0 h.bi h.so h.cz un ut yn cm hg K Q D;rcases hf with D|D;exact jnp17 YO 2 h.q.hL h.q.hX c9 h.q.hv.1 h.q.hv.2 h.bi h.so h.cz un ut yn cm hg K W D;exact jnp17 YO 3 h.q.hL h.q.hX c9 h.q.hv.1 h.q.ha h.b0 h.bi h.so h.cz un ut yn cm hg Q W D;exact jnp17 YO 4 h.q.hX c9 h.q.hi h.bi h.so h.cz un ut uv yn cm gr her K Q W;exact jnp17 YO 5 h.q.hL h.q.hX c9 h.q.hi h.bi h.cz un ut uv yn cm ef gr hw K Q
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have c8:=h.cz
  have c9:=h.q.he.2
  have d0:=h.bi
  have d1:=h.so
  have d2:=h.q.hc
  have d3:=h.q.hv.1
  have d5:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with O|O
  ·specialize eqn O
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨I,N⟩|⟨I,N,V,o⟩|⟨I,N,V,o⟩|⟨I,N,V⟩
   ·rcases nu with D|D;exact jnp18 YP 0 d2 c9 d3 h.q.ha h.b0 d0 d1 c8 un ut yn hg hk hL hX I N D;exact jnp18 YP 1 d2 c9 d3 d0 d1 c8 un ut yn hg ie hk hL hX I N D
   ·rcases nu with D|D;exact jnp18 YP 2 d2 c9 d3 h.q.ha h.b0 d0 d1 c8 un ut yn hg hk I N V o D;exact jnp18 YP 3 d2 c9 d3 d0 d1 c8 un ut yn hg ie hk I N V o D
   ·rcases nu with D|D;exact jnp18 YP 4 d2 c9 d3 h.q.ha h.b0 d0 d1 c8 un ut yn hg hk I N V o D;exact jnp18 YP 5 d2 c9 d3 d0 d1 c8 un ut yn hg ie hk I N V o D
   ·rcases h.vCases with D|⟨D,j,a0,a5,b3,a7⟩
    ·rcases step53 w (0) with F|F;exact jnp17 YO 6 d2 d5 h.q.hr d0 c8 re un ut yn hk O I N V D F;rcases step53 b (0) with J|J;rcases step53 k (0) with U|U;rcases step53 i (0) with B|B;exact jLb fun A=>FQ.f5 YV 0 d3 h.b0 d1 F U B;exact jnp17 YO 7 d2 c9 d1 c8 re un ut yn hk O I N V D J B;exact jnp17 YO 8 d2 c9 d5 c8 un ut yn hk O I N V D F J U;rcases step53 w (1) with U|U;exact jnp17 YO 9 d2 d0 c8 re un ut yn ie hk O I N V D J U;exact jnp17 YO 10 d2 c9 d3 h.q.hv.2 d0 d1 c8 un ut yn hk O I N V U
    ·have vr:=hv D
     rcases splitGap53 h.q.hp (by decide) (0) with F|F;exact jLb fun A=>FQ.f2 YT 1 c9 vr F;exact jnp17 YO 11 d2 c9 d5 d0 d1 c8 h.pay.pole.1 yn hk O I N V D a7 F
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with D|D
   ·exact jnp18 YP 6 c9 d3 h.q.ha h.b0 d0 d1 c8 un ut yn cm hk hL lmu xmu O y D
   ·rcases nearDiv53 nuq with F|⟨F,S⟩
    ·exact jnp18 YP 7 c9 d3 d0 d1 c8 un ut yn cm ie hk lmu xmu O y D F
    ·rcases h.bucket hg with J|⟨J,s⟩|⟨J,s⟩|⟨J,s⟩
     ·exact jLb fun A=>FQ.f1 YU 0 O J
     ·exact jnp18 YP 8 c9 d5 d0 d1 c8 re un ut yn hk rv xmu O y F S s
     ·rcases h.vCases with U|⟨U,a3,a9,b2,c1,b5⟩
      ·rcases step53 w (0) with B|B;exact jnp18 YP 9 d5 h.q.hr d0 c8 re un ut yn hk xmu y F S J s U B;rcases step53 b (0) with a6|a6;rcases step53 k (0) with b8|b8;rcases step53 i (0) with c4|c4;exact jLb fun A=>FQ.f5 YV 0 d3 h.b0 d1 B b8 c4;exact jnp18 YP 10 c9 d1 c8 re un ut yn hk xmu y F S J s U a6 c4;exact jnp18 YP 11 c9 d5 c8 un ut yn hk xmu y F S J s U B a6 b8;rcases step53 w (1) with b8|b8;exact jnp18 YP 12 d0 c8 re un ut yn ie hk xmu y F S J s U a6 b8;exact jnp18 YP 13 c9 d3 h.q.hv.2 d0 d1 c8 un ut yn hk xmu y F S J s b8
      ·have vr:=hv U
       rcases splitGap53 h.q.hp (by decide) (0) with B|B;exact jLb fun A=>FQ.f2 YT 1 c9 vr B;exact jnp18 YP 14 c9 d5 d0 d1 c8 h.pay.pole.1 yn hk xmu y F S J s U b5 B
     ·exact jnp18 YP 15 c9 h.b0 d0 d1 c8 re un ut yn cm hk rv xmu y F S s
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have c8:=h.q.he.2
  have c9:=h.cz
  have d0:=h.bi
  have d1:=h.q.hc
  have d2:=h.q.hX
  have d4:=h.q.hv.1
  have d6:=h.q.hL
  have d7:=h.q.hv.2
  have d9:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with O|⟨O,a4⟩|⟨O,a4⟩|⟨O,a4⟩
  ·specialize one O
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨I,N,V,o⟩|⟨I,N,V⟩|⟨I,N,V⟩|⟨I,N⟩|⟨I,N,V,o⟩|⟨I,N,V⟩|⟨I,N,V,_⟩|⟨I,N⟩
   ·exact jLb fun A=>FQ.f8 YS 0 d4 d7 h.q.ha h.b0 h.so hg hw high.eq I
   ·exact jLb fun A=>FQ.f8 YS 1 d4 d7 h.q.ha h.b0 h.so hg hw high.eq I
   ·exact jnp17 YO 12 d1 d2 c8 d4 h.so c9 un ut yn hg ie la hw high.eq I N V
   ·exact jnp17 YO 13 d1 d6 d2 c8 d4 h.b0 d0 h.so c9 un ut yn hg la high.eq I N
   ·exact jnp17 YO 14 d1 c8 d4 h.b0 d0 h.so c9 un ut yn hg la high.eq I N V o
   ·rcases step53 w (83) with D|D;exact jnp17 YO 15 d1 d6 c8 d4 h.b0 d0 c9 un ut yn hg la high.eq I N V D;exact jnp17 YO 16 d1 d6 c8 d4 d0 h.so c9 un ut yn ie O I N V D
   ·rcases h.vCases with D|⟨D,j,a0,a5,b3,a7⟩;rcases h.mains60 high with ⟨F,S⟩|⟨F,S,l,a1⟩|⟨F,S,l,a1⟩|⟨F,S,l,a1,b4⟩|⟨F,S,l,a1,b4⟩;exact jnp17 YO 17 d1 d2 c8 d7 d0 c9 av yn lm high.eq high.w2 O I N V D F;rcases splitGap53 h.q.hp (by decide) (20) with J|J;exact jLb fun A=>FQ.f6 YQ 1 c8 d4 d7 h.q.ha hg lm J;exact jnp17 YO 18 d1 d2 h.q.ha d0 c9 d9 ut yn lm high.eq O I N V D l J;rcases step53 b (0) with J|J;rcases step53 k (53) with U|U;exact jLb fun A=>FQ.f8 YS 2 c8 lm high.eq O I D S U;exact jnp17 YO 19 d1 d2 c8 h.q.hi h.q.ha c9 d9 ut yn high.eq O I N V D J U;exact jLb fun A=>FQ.f4 Ja 0 c8 d0 D S J;exact jnp17 YO 20 d1 d2 c8 d7 d0 c9 d9 ut ay lm high.eq O I N V D S;exact jnp17 YO 20 d1 d2 c8 d7 d0 c9 d9 ut ay lm high.eq O I N V D S;exact jnp17 YO 21 d1 d2 c8 h.q.hi d0 c9 d9 yn high.eq high.w2 O I N V D j a7
   ·rcases se O I with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact jnp17 YO 22 d1 d6 d2 c8 h.q.hi d0 c9 un ut yn ay lm high.eq high.w2 O I N
    ·exact jnp17 YO 23 d1 d6 d2 c8 h.q.hi d0 c9 un ut yn ay lm high.eq high.w2 O N ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact jnp17 YO 24 d6 d2 c8 h.b0 d0 h.so c9 un ut yn lm la high.eq high.w2 O a4 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact jnp17 YO 25 d6 d2 c8 h.b0 d0 h.so c9 un ut yn lm la high.eq high.w2 O a4 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact jnp17 YO 26 d6 d2 c8 h.b0 d0 h.so c9 un ut yn lm la high.eq high.w2 O a4 y
theorem stableA64_1_63:Rules53 .a 64 ⟨100000360,350,-93793538,40303022,37277047,-30923129,-8115182,0,23612206,50,0,20000000500,-35357946,11347079,1754476,0,1891175⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have c8:=h.q.hc
  have c9:=h.bi
  have d0:=h.pay.pole.1
  have d1:=h.q.hv.1
  have d2:=h.q.hv.2
  have d3:=h.so
  have d4:=h.cz
  have d5:=h.q.hL
  have d7:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨K,Q,W,a2⟩|⟨K,Q,W,a2,b1⟩|⟨K,Q⟩|⟨K,Q,W⟩|⟨K,Q⟩|⟨K,Q,W⟩|⟨K,Q,W⟩|⟨K,Q⟩
  ·rcases h.zeros60 with ⟨D,j⟩|⟨D,j⟩|⟨D,j,a0,a5⟩|⟨D,j,a0,a5⟩|⟨D,j,a0,a5⟩|⟨D,j,a0,a5⟩|⟨D,j,a0,a5⟩
   ·exact jnp13 YN 0 c8 d1 d2 h.q.hr c9 d3 d4 ez ezr K Q a2 D
   ·rcases step53 k (-1) with F|F
    ·exact jnp13 YN 1 c8 d1 d2 h.q.hr d3 d4 d0 ut ez K Q a2 F
    ·rcases h.vCases with J|⟨J,s,b9,b6,c0,a8⟩
     ·rcases step53 r (0) with U|U;exact jnp13 YN 2 c8 h.q.hi c9 d4 d0 re ut K Q a2 F J U;exact jnp13 YN 3 c8 c9 d4 d0 ut ez erz K Q a2 F J U
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv J
      exact jnp14 YL 0 c8 h.q.hi c9 d4 d0 K Q a2 j J s a8 ve vr
   ·exact jnp14 YL 1 c8 d1 d2 c9 d3 d4 d0 ut ez K Q a2 j a0
   ·exact jnp14 YL 1 c8 d1 d2 c9 d3 d4 d0 ut ez K Q a2 j a0
   ·exact jnp14 YL 1 c8 d1 d2 c9 d3 d4 d0 ut ez K Q a2 j a0
   ·exact jnp14 YL 1 c8 d1 d2 c9 d3 d4 d0 ut ez K Q a2 j a0
   ·exact jnp14 YL 1 c8 d1 d2 c9 d3 d4 d0 ut ez K Q a2 j a0
  ·rcases h.zeros60 with ⟨D,j⟩|⟨D,j⟩|⟨D,j,a0,a5⟩|⟨D,j,a0,a5⟩|⟨D,j,a0,a5⟩|⟨D,j,a0,a5⟩|⟨D,j,a0,a5⟩
   ·exact jnp13 YN 4 c8 d1 d2 h.q.hr c9 d3 ez ezr K Q a2 b1 D
   ·rcases step53 k (-1) with F|F
    ·exact jnp13 YN 5 c8 d1 d2 h.q.hr d3 d0 ut ez K Q a2 b1 F
    ·rcases h.vCases with J|⟨J,s,b9,b6,c0,a8⟩
     ·rcases step53 r (0) with U|U;exact jnp13 YN 6 c8 h.q.hi c9 d0 re ut K Q a2 b1 F J U;exact jnp13 YN 7 c8 c9 d0 ut ez erz K Q a2 b1 F J U
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv J
      exact jnp14 YL 2 c8 h.q.hi c9 d0 K Q a2 b1 j J s a8 ve vr
   ·exact jnp14 YL 3 c8 d1 d2 c9 d3 d0 ut ez K Q a2 b1 j a0
   ·exact jnp14 YL 3 c8 d1 d2 c9 d3 d0 ut ez K Q a2 b1 j a0
   ·exact jnp14 YL 3 c8 d1 d2 c9 d3 d0 ut ez K Q a2 b1 j a0
   ·exact jnp14 YL 3 c8 d1 d2 c9 d3 d0 ut ez K Q a2 b1 j a0
   ·exact jnp14 YL 3 c8 d1 d2 c9 d3 d0 ut ez K Q a2 b1 j a0
  ·exact jnp13 YN 8 c8 d5 d7 d1 d2 h.q.hr c9 d4 un ut erz K Q
  ·exact jnp13 YN 9 c8 d5 d7 d1 d2 h.q.hr c9 un ut erz K Q W
  ·exact jnp13 YN 10 c8 d5 d7 d1 d2 c9 d4 un ut ezr erz K Q
  ·rcases splitGap53 h.q.hp (by decide) (7) with D|D
   ·exact jLb fun A=>FQ.f6 YQ 0 d1 ez kwz K D
   ·rcases h.zeros60 with ⟨F,S⟩|⟨F,S⟩|⟨F,S,l,a1⟩|⟨F,S,l,a1⟩|⟨F,S,l,a1⟩|⟨F,S,l,a1⟩|⟨F,S,l,a1⟩
    ·exact jnp13 YN 11 c8 d5 d7 c9 d3 d4 uv uk ez K W D F
    ·rcases step53 k (-1) with J|J
     ·exact jnp13 YN 12 c8 d5 d7 d1 d3 d4 d0 ut ez K W D J
     ·rcases h.vCases with U|⟨U,a3,a9,b2,c1,b5⟩
      ·rcases step53 w (0) with B|B;exact jnp13 YN 13 c8 d5 d7 h.q.hi c9 d4 d0 ut W D J U B;exact jnp13 YN 14 c8 d5 c9 d3 d4 d0 ut ez K W J U B
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv U
       exact jnp13 YN 15 c8 d5 d2 c9 d4 d0 kz K W D U b5 ve
    ·exact jnp14 YL 4 c8 d5 d1 d2 c9 d3 d4 d0 ut ez K W S l
    ·exact jnp14 YL 4 c8 d5 d1 d2 c9 d3 d4 d0 ut ez K W S l
    ·exact jnp14 YL 4 c8 d5 d1 d2 c9 d3 d4 d0 ut ez K W S l
    ·exact jnp14 YL 4 c8 d5 d1 d2 c9 d3 d4 d0 ut ez K W S l
    ·exact jnp14 YL 4 c8 d5 d1 d2 c9 d3 d4 d0 ut ez K W S l
  ·exact jnp13 YN 16 c8 d5 d1 d2 c9 d3 un ut ez kwz K Q W
  ·exact jnp13 YN 17 c8 d5 d1 d2 c9 d3 d4 un ut ez kwz K Q
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d1:=h.q.he.2
  have d2:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨K,Q⟩|⟨K,Q,W⟩|⟨K,Q,W⟩|⟨K,Q⟩;rcases hf with D|D;exact jnp14 YL 5 h.q.hL d1 h.q.hv.1 d2 h.q.hK h.bi h.so h.cz un ut cm hg Q D;exact jnp15 YM 0 h.q.hL d1 h.q.hv.1 d2 h.q.ha h.bi h.so h.cz un ut cm hg K Q D;rcases hf with D|D;exact jnp14 YL 6 h.q.hL d1 h.q.hv.1 d2 h.bi h.so h.cz un ut cm hg K W D;exact jnp15 YM 1 h.q.hL d1 h.q.hv.1 d2 h.q.ha h.bi h.so h.cz un ut cm hg Q W D;exact jnp14 YL 7 d2 h.bi h.so h.cz un ut cm ie ef gr her K Q W;exact jnp14 YL 8 h.q.hL d1 h.q.hi h.bi h.cz un ut uv cm gr her hw K Q
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have c8:=h.bi
  have c9:=h.so
  have d0:=h.cz
  have d1:=h.q.he.2
  have d2:=h.q.hv.1
  have d3:=h.q.hv.2
  have d4:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with O|O
  ·specialize eqn O
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨I,N⟩|⟨I,N,V,o⟩|⟨I,N,V,o⟩|⟨I,N,V⟩
   ·rcases nu with D|D;exact jnp16 YK 22 d4 d1 d2 d3 h.q.ha c8 c9 d0 un ut hg hk hL I N D;exact jnp15 YM 2 d4 d1 d2 d3 c8 c9 d0 un ut hg hk hL I N D
   ·rcases nu with D|D;exact jnp16 YK 23 d4 d1 d2 d3 h.q.ha c8 c9 d0 un ut hg hk I N o D;exact jnp15 YM 3 d4 d1 d2 d3 c8 c9 d0 un ut hg hk I N o D
   ·rcases nu with D|D;exact jnp16 YK 24 d4 d1 d2 d3 h.q.ha c8 c9 d0 un ut hg hk I N o D;exact jnp15 YM 4 d4 d1 d2 d3 c8 c9 d0 un ut hg hk I N o D
   ·rcases step53 w (1) with D|D
    ·rcases h.vCases with F|⟨F,S,l,a1,b4,b7⟩
     ·rcases step53 k (-1) with J|J;exact jLb fun A=>FQ.f6 YQ 2 d2 h.q.hs re ie hk D J;exact jnp14 YL 9 d4 c8 c9 d0 re un ut hk O I V D F J
     ·have vr:=hv F
      exact jnp14 YL 10 d4 d1 d3 c8 c9 d0 h.pay.pole.1 hk O I V F b7 vr
    ·exact jnp14 YL 11 d4 d1 d2 c8 c9 d0 un ut ie hk O I V D
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with D|D
   ·exact jnp16 YK 25 d1 d2 d3 h.q.ha c8 c9 d0 re un ut cm hk lmu O y D
   ·rcases nearDiv53 nuq with F|⟨F,S⟩
    ·exact jnp15 YM 5 d1 d2 d3 c8 c9 d0 un ut cm hk lmu O y D F
    ·rcases h.bucket hg with J|⟨J,s⟩|⟨J,s⟩|⟨J,s⟩
     ·exact jLb fun A=>FQ.f1 YU 0 O J
     ·exact jnp15 YM 6 d1 d2 c8 c9 d0 re un ut ie hk O y F S s
     ·rcases step53 w (1) with U|U
      ·rcases h.vCases with B|⟨B,c2,c5,c6,c7,c3⟩
       ·rcases step53 k (-1) with a6|a6;exact jLb fun A=>FQ.f6 YQ 2 d2 h.q.hs re ie hk U a6;exact jnp15 YM 7 c8 c9 d0 re un ut hk y F S J s U B a6
       ·have vr:=hv B
        exact jnp15 YM 8 d1 d3 c8 c9 d0 h.pay.pole.1 hk y F S J s B c3 vr
      ·exact jnp15 YM 9 d1 d2 c8 c9 d0 un ut ie hk y F S J s U
     ·exact jnp15 YM 10 d1 d2 c8 c9 d0 re un ut cm ie hk y F S s
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have c8:=h.q.hv.2
  have c9:=h.q.hv.1
  have d0:=h.cz
  have d1:=h.bi
  have d2:=h.q.hc
  have d3:=h.q.he.2
  have d4:=h.q.ha
  have d5:=h.q.hL
  have d7:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with O|⟨O,a4⟩|⟨O,a4⟩|⟨O,a4⟩
  ·specialize one O
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨I,N,V,o⟩|⟨I,N,V⟩|⟨I,N,V⟩|⟨I,N⟩|⟨I,N,V,o⟩|⟨I,N,V⟩|⟨I,N,V,_⟩|⟨I,N⟩
   ·exact jLb fun A=>FQ.f8 YS 0 c9 c8 d4 h.b0 h.so hg hw high.eq I
   ·exact jLb fun A=>FQ.f8 YS 1 c9 c8 d4 h.b0 h.so hg hw high.eq I
   ·exact jnp15 YM 11 d2 c9 c8 h.so d0 un ut hg ie la hw high.eq I N V
   ·exact jnp15 YM 12 d2 d5 d3 c9 c8 d4 d1 d0 un ut hg la high.eq I N
   ·exact jnp15 YM 13 d2 d3 c9 c8 d4 d1 d0 un ut hg la high.eq I N o
   ·rcases step53 r (44) with D|D;exact jLb fun A=>FQ.f8 YS 3 c9 c8 d4 h.b0 h.so hg high.eq I D;exact jnp14 YL 12 d2 d5 d3 c9 c8 d1 h.so d0 un ut O I V D
   ·rcases h.mains60 high with ⟨D,j⟩|⟨D,j,a0,a5⟩|⟨D,j,a0,a5⟩|⟨D,j,a0,a5,b3⟩|⟨D,j,a0,a5,b3⟩;exact jnp15 YM 14 d2 d3 c9 c8 d1 d0 av lm high.eq high.w2 O I N V D;rcases splitGap53 h.q.hp (by decide) (20) with F|F;exact jLb fun A=>FQ.f6 YQ 1 d3 c9 c8 d4 hg lm F;exact jnp15 YM 15 d2 d1 d0 d7 ut ie high.eq high.w2 O I N V j a0 F;exact jnp15 YM 16 d2 d3 c8 d1 d0 d7 ut lm high.eq high.w2 O I N V j;exact jnp15 YM 17 d2 c9 c8 d1 d0 d7 ut ie lm high.eq O I N V j;exact jnp15 YM 17 d2 c9 c8 d1 d0 d7 ut ie lm high.eq O I N V j
   ·rcases se O I with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact jnp15 YM 18 d2 d5 d3 c9 c8 d1 d0 un ut lm high.eq high.w2 O I N
    ·exact jnp15 YM 19 d2 d5 d3 c9 c8 d1 d0 un ut lm high.eq high.w2 O N ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact jnp15 YM 20 d5 d3 c9 c8 d4 d1 d0 un ut lm la high.eq O a4 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact jnp15 YM 21 d5 d3 c9 c8 d4 d1 d0 un ut lm la high.eq O a4 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact jnp15 YM 22 d5 d3 c9 c8 d4 d1 d0 un ut lm la high.eq O a4 y
theorem stableA64_2_63:Rules53 .a 64 ⟨313513874,156757107,-245700146,61425261,61425411,-49899751,-11504097,0,37419610,50,0,20000000500,-58431447,17961421,3382006,0,2993565⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have c8:=h.q.hc
  have c9:=h.q.hi
  have d1:=h.q.hL
  have d3:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨K,Q,W,a2⟩|⟨K,Q,W,a2,b1⟩|⟨K,Q⟩|⟨K,Q,W⟩|⟨K,Q⟩|⟨K,Q,W⟩|⟨K,Q,W⟩|⟨K,Q⟩
  ·exact jnp13 YN 18 c8 d3 c9 h.q.hs h.bi h.so h.cz un ut ezr kz Q a2
  ·exact jnp13 YN 19 c8 d3 c9 h.q.hs h.bi h.so un ut ezr kz Q a2 b1
  ·exact jnp13 YN 20 c8 d1 d3 c9 h.q.hr h.bi h.cz un ut ezr erz K Q
  ·exact jnp13 YN 21 c8 d1 d3 c9 h.q.hr h.bi un ut ezr erz K Q W
  ·exact jnp13 YN 22 c8 d1 d3 c9 h.q.hr h.bi h.cz un ut ezr erz K Q
  ·rcases h.neg hz with D|⟨D,j⟩
   ·rcases splitGap53 h.q.hp (by decide) (7) with F|F
    ·exact jLb fun A=>FQ.f6 YQ 0 h.q.hv.1 ez kwz K F
    ·rcases h.vCases with J|⟨J,s,b9,b6,c0,a8⟩
     ·exact jnp13 YN 23 c8 d1 d3 c9 h.bi h.so h.cz un ut kwz W F J
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv J
      exact jnp13 YN 24 c8 d1 c9 h.bi h.cz h.pay.pole.1 K W D J b6 a8 ve
   ·rcases splitGap53 h.q.hp (by decide) (8) with F|F
    ·rcases h.vCases with J|⟨J,s,b9,b6,c0,a8⟩
     ·exact jnp13 YN 25 c8 d1 h.q.he.2 c9 h.bi h.cz un ut K W D j J
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv J
      exact jLb fun A=>FQ.f5 YV 1 K j F J ve
    ·exact jnp13 YN 26 c8 d1 d3 c9 h.bi h.cz un ut uv K W D F
  ·exact jnp13 YN 27 c8 d1 c9 h.bi un ut uv ez kz kwz K Q W
  ·exact jnp13 YN 28 c8 d1 c9 h.bi h.cz un ut uv ez kz kwz K Q
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d2:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨K,Q⟩|⟨K,Q,W⟩|⟨K,Q,W⟩|⟨K,Q⟩;rcases hf with D|D;exact jnp14 YL 13 h.q.hL d2 h.q.hi h.q.hK h.bi h.so h.cz un ut uv cm hg Q D;exact jnp15 YM 23 h.q.hL d2 h.q.hi h.bi h.so h.cz un ut uv av cm hg K Q D;rcases hf with D|D;exact jnp14 YL 14 h.q.hL d2 h.q.hi h.bi h.so h.cz un ut uv cm hg K W D;exact jnp15 YM 24 h.q.hL d2 h.q.hi h.bi h.so h.cz un ut uv av cm hg Q W D;exact jnp14 YL 15 h.q.hi h.bi h.so h.cz un ut uv cm ie gr her K Q W;exact jnp14 YL 16 h.q.hL d2 h.q.hi h.bi h.cz un ut uv cm gr her hw K Q
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have c8:=h.q.hi
  have c9:=h.bi
  have d0:=h.cz
  have d1:=h.q.he.2
  have d2:=h.so
  have d3:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with O|O
  ·specialize eqn O
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨I,N⟩|⟨I,N,V,o⟩|⟨I,N,V,o⟩|⟨I,N,V⟩
   ·rcases nu with D|D;exact jnp16 YK 26 d3 d1 c8 c9 d2 d0 un ut uv av hg hk hL I N D;exact jnp15 YM 25 d3 d1 c8 c9 d2 d0 un ut uv hg hk hL I N D
   ·rcases nu with D|D;exact jnp16 YK 27 d3 d1 c8 c9 d2 d0 un ut uv av hg hk I N o D;exact jnp15 YM 26 d3 d1 c8 c9 d2 d0 un ut uv hg hk I N o D
   ·rcases nu with D|D;exact jnp16 YK 28 d3 d1 c8 c9 d2 d0 un ut uv av hg hk I N o D;exact jnp15 YM 27 d3 d1 c8 c9 d2 d0 un ut uv hg hk I N o D
   ·rcases h.vCases with D|⟨D,j,a0,a5,b3,a7⟩
    ·exact jnp14 YL 17 d3 c8 h.q.hr h.q.hs c9 d0 un ut ue hk O I V D
    ·have vr:=hv D
     rcases splitGap53 h.q.hp (by decide) (0) with F|F;exact jLb fun A=>FQ.f2 YT 1 d1 vr F;exact jnp14 YL 18 d3 c8 c9 d2 d0 h.pay.pole.1 ie hk O I V D a7 F
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with D|D
   ·exact jnp16 YK 29 d1 c8 c9 d2 d0 un ut uv av cm hk rv lmu O y D
   ·rcases nearDiv53 nuq with F|⟨F,S⟩
    ·exact jnp15 YM 28 d1 c8 c9 d2 d0 un ut uv cm hk lmu O y D F
    ·rcases h.bucket hg with J|⟨J,s⟩|⟨J,s⟩|⟨J,s⟩
     ·exact jLb fun A=>FQ.f1 YU 0 O J
     ·exact jnp15 YM 29 d1 c8 c9 d2 d0 re un ut hk rv O y F S s
     ·rcases h.vCases with U|⟨U,a3,a9,b2,c1,b5⟩
      ·exact jnp15 YM 30 c8 h.q.hr h.q.hs c9 d0 un ut ue hk y F S J s U
      ·have vr:=hv U
       rcases splitGap53 h.q.hp (by decide) (0) with B|B;exact jLb fun A=>FQ.f2 YT 1 d1 vr B;exact jnp15 YM 31 c8 c9 d2 d0 h.pay.pole.1 ie hk y F S J s U b5 B
     ·exact jnp15 YR 0 d1 c8 c9 d2 d0 re un ut cm hk rv y F S s
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have c8:=h.cz
  have c9:=h.q.hi
  have d0:=h.bi
  have d1:=h.q.he.2
  have d2:=h.q.hc
  have d3:=h.q.hL
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with O|⟨O,a4⟩|⟨O,a4⟩|⟨O,a4⟩
  ·specialize one O
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨I,N,V,o⟩|⟨I,N,V⟩|⟨I,N,V⟩|⟨I,N⟩|⟨I,N,V,o⟩|⟨I,N,V⟩|⟨I,N,V,_⟩|⟨I,N⟩
   ·exact jLb fun A=>FQ.f8 YS 0 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq I
   ·exact jLb fun A=>FQ.f8 YS 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq I
   ·exact jnp16 YK 30 d2 h.q.hv.1 h.so c8 un ut yn ya hg ie la hw high.eq I N V
   ·exact jnp15 YR 1 d2 d3 d1 c9 d0 c8 un ut uv av hg la high.eq I N
   ·exact jnp15 YR 2 d2 d1 c9 d0 c8 un ut uv av hg la high.eq I N o
   ·rcases splitGap53 h.q.hp (by decide) (22) with D|D;exact jnp15 YR 3 d2 d3 d1 c9 d0 c8 un ut av hg la high.eq I V D;rcases h.vCases with F|⟨F,S,l,a1,b4,b7⟩;exact jnp14 YL 19 d2 d3 h.q.he.1 c9 d0 h.so c8 un ut O I V D F;exact jnp15 YR 4 d2 d3 c9 d0 c8 h.pay.pole.1 ie high.eq O I V D F S b7
   ·rcases h.vCases with D|⟨D,j,a0,a5,b3,a7⟩;exact jnp15 YR 5 d2 d1 c9 h.q.ha d0 c8 un ut lm high.eq O I N V D;rcases h.mains60 high with ⟨F,S⟩|⟨F,S,l,a1⟩|⟨F,S,l,a1⟩|⟨F,S,l,a1,b4⟩|⟨F,S,l,a1,b4⟩;exact jLb fun A=>FQ.f1 YU 1 b3 F;rcases splitGap53 h.q.hp (by decide) (21) with J|J;exact jLb fun A=>FQ.f7 Jb 0 d1 h.q.hv.2 hg high.eq high.w2 D j J;exact jnp15 YR 6 d2 c9 d0 c8 h.pay.pole.1 ie high.eq O I N V D j a7 J;exact jLb fun A=>FQ.f6 YQ 3 d1 c9 high.w2 D j l;exact jLb fun A=>FQ.f6 YQ 4 ie high.w2 D j S;exact jLb fun A=>FQ.f6 YQ 4 ie high.w2 D j S
   ·rcases se O I with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact jnp14 YL 20 d2 d3 d1 c9 d0 c8 un ut uv high.w2 high.w5 O I N
    ·exact jnp14 YL 21 d2 d3 d1 c9 d0 c8 un ut uv high.w2 high.w5 O N ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact jnp15 YR 7 d3 d1 c9 d0 c8 un ut uv av la high.eq high.w2 O a4 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact jnp15 YR 8 d3 d1 c9 d0 c8 un ut uv av la high.eq high.w2 O a4 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact jnp15 YR 9 d3 d1 c9 d0 c8 un ut uv av la high.eq high.w2 O a4 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsStableA6463
