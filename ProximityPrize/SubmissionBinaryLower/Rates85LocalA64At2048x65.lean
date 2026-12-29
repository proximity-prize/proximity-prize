import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Rates85TMoveShape69
set_option Elab.async false
set_option linter.all false
noncomputable section
open ProximityPrize.SubmissionBinaryLower.uiD
section ProofsLocalA64At2048x65


section UnitLocalA64At2048x65
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uBWl {P:ℤ} (hp0:2048≤P):Rules53 .a P ⟨1864460724,1748271510,-1641936221,493870932,862838681,-1356702593,0,0,447693488,10,24683277,364648723,-804163387,2883519037,46960473,21971481,36694337⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:2048≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨I,K,W,b4⟩|⟨I,K,W,b4,c2⟩|⟨I,K⟩|⟨I,K,W⟩|⟨I,K⟩|⟨I,K,W⟩|⟨I,K,W⟩|⟨I,K⟩
  ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,kz,I,K,W,b4]
  ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,un,ue,hmin,ezr,erz,kz,I,K,W,b4,c2]
  ·rcases h.ucJ with ⟨D,B⟩|⟨D,B⟩|⟨D,B,a1,j⟩|⟨D,B,a1,j⟩|⟨D,B,a1,j⟩|⟨D,B,a1,j⟩|⟨D,B,a1,j⟩;linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.floor,av,hmin,ez,ezr,erz,I,K,B];linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,ut,rb,hmin,ez,ezr,I,K,B];linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,ut,hmin,ezr,erz,hz.hw,I,K,j];linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,hmin,ezr,erz,I,K,j];linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,ue,hmin,ezr,erz,I,K,a1,j];rcases h.noGPay with F|⟨F,a0⟩|F;linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,hmin,az,hz.hw,I,F];linarith only[D,F];obtain N|N:=step53 k 579;linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,hmin,ez,ezr,I,K,j,N];obtain U|U:=h.byH74 128;linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,un,ez,ezr,I,K,j,F,N,U];obtain V|V:=step53 k 584;obtain l|l:=step53 p 8209;obtain o|o:=step53 e 0;linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,uv,ezr,I,K,j,U,V,o];linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,I,K,D,j,U,V,l,o];obtain o|o:=h.byH74 129;obtain a5|a5:=step53 k 583;linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,I,K,j,U,a5];linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,un,ezr,K,l,o,a5];linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,I,K,j,V,o];obtain l|l:=ubV hwke (by decide) 258;linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,un,ezr,I,K,j,F,V,l];obtain o|o:=ubV h4 (by decide) 129;linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,un,uv,ez,I,K,j,F,V,l,o];obtain a5|a5:=step53 k 588;linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,I,K,j,o,a5];obtain b8|b8:=h.byH74 130;linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,un,ez,ezr,I,K,j,F,a5,b8];obtain c1|c1:=step53 k 593;linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,I,K,j,b8,c1];obtain c5|c5:=ubV hwke (by decide) 262;linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,un,ezr,I,K,j,F,c1,c5];obtain c7|c7:=ubV h4 (by decide) 131;linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,un,uv,ez,I,K,j,F,c1,c5,c7];linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,I,K,j,F,c7];linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,hmin,ez,ezr,erz,I,K,j]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.pay.pole.1,ut,rb,hmin,ez,ezr,erz,I,K,W]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,ut,rb,hmin,ezr,erz,I,K]
  ·obtain D|D:=ubV hwke (by decide) (-1)
   ·linarith only[h.q.hv.1,ez,kwz,D]
   ·rcases h.neg hz with F|⟨F,a0⟩
    ·rcases h.vCases with N|⟨N,s,b2,a7,b9,b6⟩
     ·rcases h.uCases with U|⟨U,a2,a4,a6,c6⟩;rcases h.ucJ with ⟨V,a9⟩|⟨V,a9⟩|⟨V,a9,b1,b7⟩|⟨V,a9,b1,b7⟩|⟨V,a9,b1,b7⟩|⟨V,a9,b1,b7⟩|⟨V,a9,b1,b7⟩;linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,hmin,I,K,W,D,N,U,V];obtain l|l:=ubS (ubj a) (by decide) 0;obtain o|o:=step53 e 0;linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hmin,I,K,W,D,F,U,o];linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ay,hmin,I,K,W,D,N,U,a9,l,o];obtain o|o:=step53 w 0;linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,hmin,I,K,W,D,N,U,o];linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hmin,ez,I,K,W,U,o];linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,h.pay.floor,hmin,I,K,W,N,U,a9,b1];linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,hmin,I,K,W,N,U,a9,b1,b7];linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,h.pay.floor,hmin,I,K,W,N,U,a9,b1];linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,hmin,I,K,W,N,U,a9,b1,b7];linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,hmin,I,K,W,N,U,a9,b1,b7];rcases h.fix with V|⟨V,a9,b1⟩;linarith only[a2,V];linarith only[h.q.hc,h.q.hL,h.q.he.2,h.bi,h.cz,h.pay.pos,uk,hmin,ez,I,K,W,F,N,U,a4,b1]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv N
      linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,hmin,I,K,W,F,N,a7,b6,ve]
    ·rcases h.vCases with N|⟨N,s,b2,a7,b9,b6⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,um,ut,hmin,kwz,I,K,W,D,F,N]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv N
      linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,hmin,I,K,W,F,a0,N,b6,ve]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,uk,hmin,ez,kwz,I,K,W]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uk,hmin,ez,kz,kwz,I,K]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:2048≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨I,K⟩|⟨I,K,W⟩|⟨I,K,W⟩|⟨I,K⟩;rcases hf with D|D;linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ut,uk,hmin,hg,ie,K,D];linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,hg,I,K,D];rcases hf with D|D;linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hmin,hg,ie,I,W,D];linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,hg,K,W,D];linarith only[h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,hmin,ie,gr,her,I,K,W];linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.floor,ut,uv,av,cm,hmin,ie,gr,her,hw,I,K]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:2048≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain Q|Q:=h.step hg
  ·specialize eqn Q
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨J,O⟩|⟨J,O,S,a3⟩|⟨J,O,S,a3⟩|⟨J,O,S⟩
   ·rcases nu with D|D;linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,hg,hk,lmu,xmu,J,O,D];linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hmin,hg,hk,lmu,xmu,J,O,D]
   ·rcases nu with D|D;linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,hg,hs,J,O,S,a3,D];linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hmin,hg,hk,hs,J,O,S,a3,D]
   ·rcases nu with D|D;linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,hg,hk,lmu,xmu,J,a3,D];linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hmin,hg,hk,hs,lmu,xmu,J,a3,D]
   ·rcases h.vCases with D|⟨D,B,a1,j,c0,c9⟩
    ·obtain F|F:=step53 w 0;linarith only[h.q.hc,h.q.hi,h.q.hr,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,ue,hmin,hk,Q,J,O,S,D,F];linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,re,ut,ue,hmin,hs,Q,J,O,S,F]
    ·have vr:=hv D
     obtain F|F:=h.byR74 0;linarith only[h.q.he.2,vr,F];linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hmin,hk,Q,J,O,S,D,c9,F]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with D|D
   ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,ue,cm,hmin,hs,lmu,xmu,Q,y,D]
   ·rcases uca nuq with F|⟨F,a0⟩
    ·linarith only[h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.pos,ut,uv,cm,hmin,hk,hs,lmu,xmu,Q,y,D,F]
    ·rcases h.bucket hg with N|⟨N,s⟩|⟨N,s⟩|⟨N,s⟩
     ·linarith only[hmin,Q,N]
     ·linarith only[h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ut,ue,hmin,hk,hs,rv,xmu,Q,y,F,a0,s]
     ·rcases h.vCases with U|⟨U,a2,a4,a6,c6,d0⟩
      ·obtain V|V:=step53 w 0;linarith only[h.q.hi,h.bi,h.cz,h.pay.pos,re,ut,ur,ue,cm,hmin,hk,xmu,y,F,a0,N,U,V];linarith only[h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,re,ut,ue,cm,hmin,hs,xmu,y,F,a0,N,V]
      ·have vr:=hv U
       obtain V|V:=h.byR74 0;linarith only[h.q.he.2,vr,V];linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,cm,hmin,hk,xmu,y,F,a0,N,U,d0,V]
     ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,ue,cm,hmin,hk,rv,xmu,y,F,a0,s]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:2048≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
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
  rcases h.bucket hg with Q|⟨Q,a8⟩|⟨Q,a8⟩|⟨Q,a8⟩
  ·specialize one Q
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨J,O,S,a3⟩|⟨J,O,S⟩|⟨J,O,S⟩|⟨J,O⟩|⟨J,O,S,a3⟩|⟨J,O,S⟩|⟨J,O,S,_⟩|⟨J,O⟩
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hmin,hg,hw,high.eq,J]
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hmin,hg,hw,high.eq,J]
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hmin,hg,la,hw,high.eq,J,O,S]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hmin,hg,la,high.eq,J,O]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hmin,hg,la,high.eq,J,O,S,a3]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hmin,hg,la,high.eq,J,O,S]
   ·rcases h.ubv high with ⟨D,B⟩|⟨D,B,a1,j⟩|⟨D,B,a1,j⟩|⟨D,B,a1,j,c0⟩|⟨D,B,a1,j,c0⟩;linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.floor,uv,av,hmin,lm,high.eq,high.w2,Q,J,O,S,B];linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.cz,ut,hmin,high.eq,high.w2,Q,J,O,S,D,a1,j];rcases h.vCases with F|⟨F,a0,b5,b3,c4,c3⟩;obtain N|N:=step53 r 1365;linarith only[h.q.he.2,h.q.ha,hmin,hg,lm,B,F,N];obtain U|U:=ubV hkpe (by decide) 427;linarith only[h.q.hi,h.q.ha,lm,high.eq,high.w2,Q,J,B,N,U];obtain V|V:=ubV hgap (by decide) 342;linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.eq,Q,J,O,S,D,j,F,U,V];obtain l|l:=ubV hwke (by decide) 2226;obtain o|o:=ubV htri (by decide) (-1);linarith only[h.q.he.2,h.q.ha,lm,B,F,o];linarith only[h.q.he.2,high.eq,Q,J,V,l,o];obtain o|o:=ubV hgre (by decide) 1;obtain a5|a5:=h.byH74 128;linarith only[high.eq,Q,J,V,l,a5];obtain b8|b8:=ubV hgap (by decide) 344;linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.eq,Q,J,O,S,D,j,F,a5,b8];obtain c1|c1:=ubV hkpe (by decide) 431;linarith only[h.q.ha,lm,high.eq,Q,J,B,F,o,b8,c1];obtain c5|c5:=ubV hgap (by decide) 345;linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.eq,Q,J,O,S,D,j,F,c1,c5];obtain c7|c7:=ubV hwke (by decide) 2246;linarith only[high.eq,Q,J,o,c5,c7];obtain d7|d7:=h.byH74 129;linarith only[high.eq,Q,J,c5,c7,d7];obtain d2|d2:=step53 k 1733;linarith only[h.q.he.2,lm,high.eq,Q,J,B,F,d7,d2];obtain d8|d8:=ubV hwke (by decide) 2253;linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,ut,hg,high.eq,J,O,S,D,j,F,d2,d8];obtain d3|d3:=ubV h4 (by decide) 780;linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,ut,high.eq,Q,J,O,S,D,j,F,d2,d8,d3];obtain d9|d9:=ubV hkpe (by decide) 434;linarith only[h.q.hi,h.q.ha,lm,high.eq,high.w2,Q,J,B,d3,d9];obtain e0|e0:=h.byR74 694;linarith only[h.q.he.2,hg,high.eq,J,d3,d9,e0];obtain e1|e1:=ubV hwke (by decide) 2259;linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.eq,Q,J,O,S,D,j,F,e0,e1];obtain e2|e2:=ubV hkpe (by decide) 435;linarith only[h.q.hi,h.q.ha,lm,high.eq,Q,J,B,F,e1,e2];obtain e3|e3:=ubV hgap (by decide) 348;linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.eq,Q,J,O,S,D,j,F,e2,e3];obtain e4|e4:=ubV hkpe (by decide) 436;linarith only[h.q.ha,lm,high.eq,Q,J,B,F,o,e3,e4];obtain e5|e5:=ubV hgap (by decide) 349;linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.eq,Q,J,O,S,D,j,F,e4,e5];linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.eq,Q,J,O,S,D,j,F,o,e5];linarith only[h.q.he.2,h.q.ha,lm,high.eq,high.w2,B,o];linarith only[h.q.he.2,h.q.hi,high.w2,a1,F,a0];linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,hmin,ie,lm,high.eq,Q,J,O,S,D,B,j];linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,hmin,ie,lm,high.eq,Q,J,O,S,D,B,j]
   ·rcases se Q J with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,hmin,lm,high.eq,high.w2,Q,J,O]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,hmin,lm,high.eq,high.w2,Q,O,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hmin,lm,la,high.eq,high.w2,Q,a8,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,cm,hmin,lm,la,high.eq,high.w2,Q,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hmin,lm,la,high.eq,high.w2,Q,a8,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end UnitLocalA64At2048x65
end ProofsLocalA64At2048x65
