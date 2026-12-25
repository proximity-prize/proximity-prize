import ProximityPrize.SubmissionBinaryLower.SiteMargin67
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem cLocalG256At2048x65_0 {P:ℤ} (hp0:2048≤P):Rules53 .g P ⟨1754427460,1784968743,-1676653154,395895491,989382385,-1385270856,-277695790,0,43507908,10,25202700,191940585,-534878196,10000,53532710,37494505,23141316⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,z0x0,z0x1,z0x2,z0x3]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,hmin,az,hz.hw,z0x0,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.floor,av,hmin,ezr,erz,z0x0,z0x1,d0x1]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,av,hmin,ezr,erz,z0x0,z0x1,d0x0,d1x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.limit,h.pay.pole.1,un,hmin,ez,ezr,z0x0,z0x1,d0x0,d1x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.cz,h.limit,ut,hmin,erz,z0x0,z0x1,d1x0,d1x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.limit,h.pay.pole.1,un,hmin,ezr,erz,z0x0,z0x1,d1x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.ha,h.b0,h.cz,re,ut,ue,hmin,erz,z0x0,z0x1,d1x0,d1x2,d1x3]
    ·rcases step53 k (579) with d2x0|d2x0
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.limit,h.pay.pole.1,un,hmin,ez,ezr,z0x0,z0x1,d1x3,d2x0]
     ·rcases splitMultiple53 h.hd (by decide) (128) with d3x0|d3x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pole.1,un,ez,ezr,z0x0,z0x1,d0x0,d1x3,d2x0,d3x0]
      ·rcases step53 k (584) with d4x0|d4x0
       ·rcases step53 p (8209) with d5x0|d5x0
        ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.b0,h.cz,h.limit,re,ut,ez,z0x0,z0x1,d1x0,d1x3,d3x0,d4x0,d5x0,d6x0]
         ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d6x0
          linarith only[h.q.he.1,h.q.hv.2,z0x0,d1x3,d3x0,d4x0,d5x0,d6x0,d6x1,vr]
        ·rcases splitMultiple53 h.hd (by decide) (129) with d6x0|d6x0
         ·rcases step53 k (583) with d7x0|d7x0
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,z0x1,d1x3,d3x0,d7x0]
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pole.1,un,ez,ezr,z0x0,z0x1,d5x0,d6x0,d7x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,z0x1,d1x3,d4x0,d6x0]
       ·rcases splitMultiple53 hwke (by decide) (258) with d5x0|d5x0
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pole.1,un,ezr,z0x0,z0x1,d0x0,d1x3,d4x0,d5x0]
        ·rcases splitMultiple53 h4 (by decide) (129) with d6x0|d6x0
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.b0,h.cz,h.pay.pole.1,un,uv,ez,z0x0,z0x1,d0x0,d1x3,d4x0,d5x0,d6x0]
         ·rcases step53 k (588) with d7x0|d7x0
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,z0x1,d1x3,d6x0,d7x0]
          ·rcases splitMultiple53 h.hd (by decide) (130) with d8x0|d8x0
           ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pole.1,un,ez,ezr,z0x0,z0x1,d0x0,d1x3,d7x0,d8x0]
           ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,z0x1,d0x0,d1x3,d8x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.limit,h.pay.pole.1,un,hmin,ez,ezr,erz,z0x0,z0x1,d1x3]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.cz,h.pay.floor,um,rb,hmin,ezr,erz,az,z0x0,z0x1]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.b0,h.cz,h.pay.floor,um,rb,hmin,ez,ezr,erz,az,hz.hw,z0x0,z0x1]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,ut,uk,hmin,ez,kz,kwz,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.q.hK,h.b0,h.cz,h.pay.pos,h.pay.floor,ut,uv,av,hmin,hg,z0x1,d0x0]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,cm,hmin,hg,z0x0,z0x1,d0x0]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,hmin,hg,z0x0,z0x1,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,hg,z0x0,z0x1,d0x0]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,hmin,gr,her,z0x0,z0x2]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.cz,h.pay.pole.1,h.pay.floor,uv,av,cm,hmin,gr,her,hw,z0x0,z0x2]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.cz,h.pay.pole.1,h.pay.floor,uv,av,cm,hmin,gr,her,hw,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,hg,hs,hX,lmu,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,un,ut,uv,hmin,hg,hs,lmu,xmu,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,hg,hs,xmu,wax0,wax1,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,un,ut,uv,hmin,hg,hk,wax0,wax1,wax2,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,hg,hs,wax0,wax1,wax2,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,un,ut,uv,hmin,hg,hs,lmu,xmu,wax0,wax3,d0x0]
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases step53 w (0) with d1x0|d1x0
     ·linarith only[h.q.hc,h.q.hi,h.b0,h.cz,h.pay.pos,re,ut,uk,ue,hmin,hk,g0x0,wax0,wax1,wax2,d0x0,d1x0]
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases step53 i (0) with d3x0|d3x0
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hmin,hs,g0x0,wax0,wax1,wax2,d1x0,d2x0,d3x0]
       ·linarith only[h.q.hc,h.q.he.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,re,hmin,hs,g0x0,wax0,wax1,wax2,d0x0,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,uk,ur,hmin,hk,g0x0,wax0,wax1,wax2,d0x0,d2x0,d2x1]
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·linarith only[h.q.he.2,vr,d1x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hmin,hs,g0x0,wax0,wax1,wax2,d0x0,d0x5,d1x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hmin,hs,hX,lmu,xmu,g0x0,y,d0x0]
   ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,ue,cm,hmin,hk,rv,lmu,xmu,g0x0,y,d0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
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
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hmin,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hmin,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hmin,hg,la,hw,high.eq,wax0,wax1,wax2]
   ·rcases splitMultiple53 hgre (by decide) (-716) with d0x0|d0x0
    ·rcases splitMultiple53 hkpe (by decide) (282) with d1x0|d1x0
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hmin,hg,la,high.eq,wax0,wax1,d0x0,d1x0]
     ·rcases splitMultiple53 htri (by decide) (718) with d2x0|d2x0
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d1x0,d2x0]
      ·rcases splitMultiple53 h.hd (by decide) (128) with d3x0|d3x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,g0x0,wax0,wax1,d2x0,d3x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,la,high.eq,wax0,wax1,d3x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hmin,hg,la,high.eq,wax0,wax1,d0x0]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hmin,hg,la,high.eq,wax0,wax1,wax2,wax3]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hmin,hg,la,high.eq,wax0,wax1,wax2]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.b0,h.cz,h.pay.floor,uv,av,hmin,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x1]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.cz,ut,hmin,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x0,d0x2,d0x3]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 r (1365) with d2x0|d2x0
      ·linarith only[h.q.he.2,h.q.ha,hmin,hg,lm,d0x1,d1x0,d2x0]
      ·rcases splitMultiple53 hkpe (by decide) (427) with d3x0|d3x0
       ·linarith only[h.q.hi,h.q.ha,lm,high.eq,high.w2,g0x0,wax0,d0x1,d2x0,d3x0]
       ·rcases splitMultiple53 hgap (by decide) (342) with d4x0|d4x0
        ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x3,d1x0,d3x0,d4x0]
        ·rcases splitMultiple53 hwke (by decide) (2226) with d5x0|d5x0
         ·rcases splitMultiple53 htri (by decide) (-1) with d6x0|d6x0
          ·linarith only[h.q.he.2,h.q.ha,lm,d0x1,d1x0,d6x0]
          ·linarith only[h.q.he.2,high.eq,g0x0,wax0,d4x0,d5x0,d6x0]
         ·rcases splitMultiple53 hgre (by decide) (1) with d6x0|d6x0
          ·rcases splitMultiple53 h.hd (by decide) (128) with d7x0|d7x0
           ·linarith only[high.eq,g0x0,wax0,d4x0,d5x0,d7x0]
           ·rcases splitMultiple53 hgap (by decide) (344) with d8x0|d8x0
            ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x3,d1x0,d7x0,d8x0]
            ·rcases splitMultiple53 hkpe (by decide) (431) with d9x0|d9x0
             ·linarith only[h.q.ha,lm,high.eq,g0x0,wax0,d0x1,d1x0,d6x0,d8x0,d9x0]
             ·rcases splitMultiple53 hgap (by decide) (345) with d10x0|d10x0
              ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x3,d1x0,d9x0,d10x0]
              ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x3,d1x0,d6x0,d10x0]
          ·linarith only[h.q.he.2,h.q.ha,lm,high.eq,high.w2,d0x1,d6x0]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,d0x2,d1x0,d1x1]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.cz,ut,hmin,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3]
    ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.b0,h.cz,ut,hmin,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.b0,h.cz,h.pay.floor,uv,av,hmin,lm,high.eq,high.w2,g0x0,wax0,y7,d0x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.cz,ut,hmin,high.eq,high.w2,g0x0,wax0,y7,d0x0,d0x2,d0x3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,ut,uv,hmin,high.eq,high.w2,high.w5,g0x0,wax0,y7,d0x0,d0x3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.b0,h.cz,ut,hmin,ie,lm,high.eq,g0x0,wax0,y7,d0x0,d0x1,d0x3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.cz,ut,hmin,ie,lm,high.eq,g0x0,wax0,y7,d0x0,d0x1,d0x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.cz,h.pay.floor,ut,av,hmin,lm,high.eq,high.w2,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hmin,la,high.eq,g0x0,g0x1,y,d0x0]
   ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hmin,la,high.eq,g0x0,g0x1,y,d0x0,d0x1]
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.b0,h.cz,h.pay.floor,uv,av,hmin,lm,high.eq,high.w2,g0x0,g0x1,y,d0x0,d1x1]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.cz,ut,hmin,high.eq,high.w2,g0x0,g0x1,y,d0x0,d1x0,d1x2,d1x3]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases splitMultiple53 hgre (by decide) (1) with d3x0|d3x0
      ·rcases step53 k (2901) with d4x0|d4x0
       ·linarith only[h.q.he.2,hmin,lm,high.eq,g0x0,d0x0,d1x1,d2x0,d4x0]
       ·rcases splitMultiple53 hwke (by decide) (4181) with d5x0|d5x0
        ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,ut,hmin,high.eq,g0x0,g0x1,y,d1x0,d1x3,d2x0,d3x0,d4x0,d5x0]
        ·rcases splitMultiple53 h.hd (by decide) (128) with d6x0|d6x0
         ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,ut,high.eq,high.w5,g0x0,g0x1,y,d1x0,d1x3,d2x0,d4x0,d5x0,d6x0]
         ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,ut,lm,high.eq,g0x0,g0x1,y,d0x0,d1x0,d1x3,d2x0,d3x0,d6x0]
      ·linarith only[h.q.he.2,h.q.ha,lm,high.eq,high.w2,d1x1,d3x0]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,d1x2,d2x0,d2x1]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.cz,ut,hmin,ie,lm,high.eq,g0x0,g0x1,y,d0x0,d1x0,d1x1,d1x3]
    ·linarith only[h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.b0,h.cz,ut,hmin,ie,lm,high.eq,g0x0,g0x1,y,d0x0,d1x0,d1x1,d1x3]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,cm,hmin,la,high.eq,g0x0,y,d0x0]
   ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,cm,hmin,la,high.eq,g0x0,y,d0x0,d0x1,d0x2]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.cz,h.pay.floor,ut,av,cm,hmin,lm,high.eq,high.w2,g0x0,y,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hmin,lm,la,high.eq,high.w2,g0x0,g0x1,y]
theorem cLocalG256At2048x65_1:MixRules62 .psi 2048 ⟨1771353450,1855393781,-1743325238,381148608,1058989629,-1440122238,-279789945,0,30901059,1144552644,26200349,39213121,-568803875,3449999826,56109577,0,8312594⟩ 45009703:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases mix with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[lev,h.q.hc,h.q.hi,h.q.hv.1,h.q.hs,h.b0,h.cz,h.pay.pos,h.pay.pole.1,re,ezr,erz,z0x0,z0x1,z0x3,d0x3]
   ·linarith only[lev,h.q.hc,h.q.hi,h.q.hv.1,h.q.hs,h.b0,h.pay.pos,h.pay.pole.1,re,ezr,erz,z0x0,z0x1,z0x3,d0x3,d0x4]
   ·linarith only[lev,z0x0,d0x0]
   ·linarith only[lev,z0x0,d0x0]
   ·linarith only[lev,z0x0,d0x0]
   ·linarith only[lev,z0x0,d0x0]
   ·linarith only[lev,z0x0,d0x0]
   ·linarith only[lev,z0x0,d0x0]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[lev,h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,d0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[lev,d0x0,d1x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.floor,un,ezr,erz,az,hz.hw,z0x0,z0x1,d1x1,d2x1]
     ·linarith only[lev,h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.b0,h.pay.floor,un,ezr,erz,az,hz.hw,z0x0,z0x1,d1x1,d2x1,d2x2]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·linarith only[lev,d1x0,d2x0]
     ·rcases mix with ⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·linarith only[lev,z0x0,d3x0]
      ·linarith only[lev,z0x0,d3x0]
      ·linarith only[lev,h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.b0,h.cz,un,ezr,erz,az,hz.hw,z0x0,z0x1,d0x0,d2x1,d3x1]
      ·linarith only[lev,h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.b0,un,ezr,erz,az,hz.hw,z0x0,z0x1,d0x0,d2x1,d3x1,d3x2]
      ·linarith only[lev,z0x0,d3x0]
      ·linarith only[lev,z0x0,d3x0]
      ·linarith only[lev,z0x0,d3x0]
      ·linarith only[lev,z0x0,d3x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,z0x1,d0x0,d1x1,d2x1]
     ·linarith only[lev,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,z0x1,d0x0,d1x1,d2x1,d2x2]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.b0,h.cz,h.limit,ut,ezr,erz,hz.hw,z0x0,z0x1,d1x0,d1x3,d2x1]
     ·linarith only[lev,h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.b0,h.limit,ut,ezr,erz,hz.hw,z0x0,z0x1,d1x0,d1x3,d2x1,d2x2]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d1x3,d2x1]
     ·linarith only[lev,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.limit,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d1x3,d2x1,d2x2]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,h.q.hc,h.q.hL,h.q.hv.1,h.q.ha,h.b0,h.cz,re,ut,ue,erz,z0x0,z0x1,d1x0,d1x2,d1x3,d2x1]
     ·linarith only[lev,h.q.hc,h.q.hL,h.q.hv.1,h.q.ha,h.b0,re,ut,ue,erz,z0x0,z0x1,d1x0,d1x2,d1x3,d2x1,d2x2]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[lev,d1x0,d3x0]
      ·linarith only[lev,d1x1,d3x0]
      ·linarith only[lev,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d2x1,d3x0]
      ·linarith only[lev,h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.cz,h.limit,re,ut,erz,z0x0,z0x1,d1x0,d2x1,d3x1]
      ·linarith only[lev,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.cz,ut,erz,z0x0,z0x1,d1x0,d1x3,d2x1,d3x0]
      ·linarith only[lev,h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.cz,h.limit,re,ut,erz,z0x0,z0x1,d1x0,d2x1,d3x0]
      ·linarith only[lev,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d2x1,d3x0]
     ·linarith only[lev,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,z0x1,d0x0,d1x3,d2x1,d2x2]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,z0x0,z0x1,d1x3,d2x1]
     ·linarith only[lev,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.limit,h.pay.pole.1,un,ez,ezr,erz,z0x0,z0x1,d1x3,d2x1,d2x2]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[lev,h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,d0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[lev,d0x0,d1x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.floor,un,ezr,erz,az,hz.hw,z0x0,z0x1,d1x1,d2x1]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·linarith only[lev,d1x0,d2x0]
     ·rcases mix with ⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·linarith only[lev,z0x0,d3x0]
      ·linarith only[lev,z0x0,d3x0]
      ·linarith only[lev,z0x0,d3x0]
      ·linarith only[lev,z0x0,d3x0]
      ·linarith only[lev,h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.b0,h.cz,un,ezr,erz,az,hz.hw,z0x0,z0x1,d0x0,d2x1,d3x1]
      ·linarith only[lev,z0x0,d3x0]
      ·linarith only[lev,z0x0,d3x0]
      ·linarith only[lev,z0x0,d3x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,z0x1,d0x0,d1x1,d2x1]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.b0,h.cz,h.limit,ut,ezr,erz,hz.hw,z0x0,z0x1,d1x0,d1x3,d2x1]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d1x3,d2x1]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,h.q.hc,h.q.hL,h.q.hv.1,h.q.ha,h.b0,h.cz,re,ut,ue,erz,z0x0,z0x1,d1x0,d1x2,d1x3,d2x1]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,z0x1,d0x0,d1x3,d2x1]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,z0x0,z0x1,d1x3,d2x1]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[lev,h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,d0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[lev,d0x0,d1x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.q.ha,h.b0,h.cz,h.pay.floor,av,ur,erz,z0x0,z0x1,d1x1,d2x1]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·linarith only[lev,d1x0,d2x0]
     ·rcases mix with ⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·linarith only[lev,z0x0,d3x0]
      ·linarith only[lev,z0x0,d3x0]
      ·linarith only[lev,z0x0,d3x0]
      ·linarith only[lev,z0x0,d3x0]
      ·linarith only[lev,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.q.ha,h.b0,h.cz,av,ur,erz,z0x0,z0x1,d0x0,d2x1,d3x1]
      ·linarith only[lev,z0x0,d3x0]
      ·linarith only[lev,z0x0,d3x0]
      ·linarith only[lev,z0x0,d3x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,z0x1,d0x0,d1x1,d2x1]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.b0,h.cz,h.limit,ut,ezr,erz,hz.hw,z0x0,z0x1,d1x0,d1x3,d2x1]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d1x3,d2x1]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,h.q.hc,h.q.hL,h.q.hv.1,h.q.ha,h.b0,h.cz,re,ut,ue,erz,z0x0,z0x1,d1x0,d1x2,d1x3,d2x1]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,z0x1,d0x0,d1x3,d2x1]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,z0x0,z0x1,d1x3,d2x1]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
  ·rcases mix with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[lev,z0x0,d0x0]
   ·linarith only[lev,z0x0,d0x0]
   ·linarith only[lev,z0x0,d0x0]
   ·linarith only[lev,z0x0,d0x0]
   ·linarith only[lev,z0x0,d0x0]
   ·linarith only[lev,h.q.hc,h.q.hL,h.q.hi,h.b0,h.cz,h.pay.pos,ut,uv,uk,ez,kz,kwz,z0x0,z0x1,d0x2]
   ·linarith only[lev,h.q.hc,h.q.hL,h.q.hi,h.b0,h.pay.pos,ut,uv,uk,ez,kz,kwz,z0x0,z0x1,d0x1,d0x2]
   ·linarith only[lev,h.q.hc,h.q.hL,h.q.hi,h.b0,h.cz,h.pay.pos,ut,uv,uk,ez,kz,kwz,z0x1,d0x0,d0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  have up67:0≤0*(k+i)+500000*G:=by linarith only[h.q.hK,hg,lev]
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[up67,lev,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.q.hK,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,cm,hg,z0x1,d0x0,d1x1]
    ·linarith only[up67,lev,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,cm,hg,z0x1,d0x0,d1x0,d1x2]
    ·linarith only[up67,lev,z0x0,d1x0]
    ·linarith only[up67,lev,z0x0,d1x0]
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[up67,lev,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,z0x0,z0x1,d0x0,d1x1]
    ·linarith only[up67,lev,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,z0x0,z0x1,d0x0,d1x2]
    ·linarith only[up67,lev,z0x0,d1x0]
    ·linarith only[up67,lev,z0x0,d1x0]
  ·rcases hf with d0x0|d0x0
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·rcases costs53 mix hp with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[up67,lev,z0x0,d2x0]
     ·linarith only[up67,lev,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,cm,hg,z0x0,z0x1,d0x0,d2x2]
     ·linarith only[up67,lev,z0x0,d2x0]
     ·linarith only[up67,lev,z0x0,d2x0]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·linarith only[up67,lev,d1x0,d2x0]
     ·rcases costs53 mix hp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·linarith only[up67,lev,z0x0,d3x0]
      ·linarith only[up67,lev,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,z0x0,z0x1,d0x0,d1x0,d2x1,d3x2]
      ·linarith only[up67,lev,z0x0,d3x0]
      ·linarith only[up67,lev,z0x0,d3x0]
     ·rcases costs53 mix hp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·linarith only[up67,lev,z0x0,d3x0]
      ·linarith only[up67,lev,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,z0x0,z0x1,d0x0,d2x0,d2x1,d3x2]
      ·linarith only[up67,lev,z0x0,d3x0]
      ·linarith only[up67,lev,z0x0,d3x0]
     ·rcases costs53 mix hp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·linarith only[up67,lev,z0x0,d3x0]
      ·linarith only[up67,lev,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,z0x0,z0x1,d0x0,d2x0,d2x1,d3x2]
      ·linarith only[up67,lev,z0x0,d3x0]
      ·linarith only[up67,lev,z0x0,d3x0]
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·rcases costs53 mix hp with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[up67,lev,z0x0,d2x0]
     ·linarith only[up67,lev,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,z0x0,z0x1,d0x0,d2x2]
     ·linarith only[up67,lev,z0x0,d2x0]
     ·linarith only[up67,lev,z0x0,d2x0]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·linarith only[up67,lev,d1x0,d2x0]
     ·rcases costs53 mix hp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·linarith only[up67,lev,z0x0,d3x0]
      ·linarith only[up67,lev,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,z0x0,z0x1,d0x0,d1x0,d2x1,d3x2]
      ·linarith only[up67,lev,z0x0,d3x0]
      ·linarith only[up67,lev,z0x0,d3x0]
     ·rcases costs53 mix hp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·linarith only[up67,lev,z0x0,d3x0]
      ·linarith only[up67,lev,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,z0x0,z0x1,d0x0,d2x0,d2x1,d3x2]
      ·linarith only[up67,lev,z0x0,d3x0]
      ·linarith only[up67,lev,z0x0,d3x0]
     ·rcases costs53 mix hp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·linarith only[up67,lev,z0x0,d3x0]
      ·linarith only[up67,lev,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,z0x0,z0x1,d0x0,d2x0,d2x1,d3x2]
      ·linarith only[up67,lev,z0x0,d3x0]
      ·linarith only[up67,lev,z0x0,d3x0]
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[up67,lev,z0x0,d0x0]
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[up67,lev,z0x0,d1x0]
    ·linarith only[up67,lev,z0x0,d1x1]
    ·linarith only[up67,lev,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,ie,ef,gr,her,z0x0,z0x2,d0x1,d1x2]
    ·linarith only[up67,lev,d0x0,d1x0]
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[up67,lev,d0x0,d1x0]
    ·linarith only[up67,lev,d0x0,d1x1]
    ·linarith only[up67,lev,d0x0,d1x0]
    ·linarith only[up67,lev,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.cz,h.pay.pole.1,h.pay.floor,uv,av,cm,gr,her,hw,z0x2,d0x0,d1x1]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[up67,lev,z0x0,d0x0]
   ·linarith only[up67,lev,z0x0,d0x1]
   ·linarith only[up67,lev,z0x0,d0x0]
   ·linarith only[up67,lev,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.cz,h.pay.pole.1,h.pay.floor,uv,av,cm,gr,her,hw,z0x0,z0x2,d0x1]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[up67,lev,z0x0,d0x0]
   ·linarith only[up67,lev,z0x0,d0x1]
   ·linarith only[up67,lev,z0x0,d0x0]
   ·linarith only[up67,lev,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.cz,h.pay.pole.1,h.pay.floor,uv,av,cm,gr,her,hw,z0x0,z0x1,d0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  have up67:0≤0*(k+i)+500000*G:=by linarith only[h.q.hK,hg,lev]
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn2 g0x0
   simp only[TSpec62,psiSpec] at eqn2
   specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,hL,wax1,d0x0,d2x0,d2x1]
      ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax1,d1x0,d2x1,d2x3]
      ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax1,d1x0,d2x1,d2x3]
      ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax1,d1x0,d2x0,d2x2]
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,hg,hs,hL,wax0,wax1,d1x0,d2x1]
      ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,hg,hs,wax0,wax1,d1x0,d2x1,d2x3]
      ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,hg,hs,wax0,wax1,d1x0,d2x1,d2x3]
      ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,hg,hs,wax0,wax1,d1x0,d2x0,d2x2]
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,hg,hs,hL,wax1,d0x0,d3x0,d3x1]
       ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax1,d2x0,d3x1,d3x3]
       ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax1,d2x0,d3x1,d3x3]
       ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax1,d2x0,d3x0,d3x2]
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,hg,hs,hL,wax1,d0x0,d3x0,d3x1]
       ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,hg,hs,wax0,wax1,d2x0,d3x1,d3x3]
       ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,hg,hs,wax0,wax1,d2x0,d3x1,d3x3]
       ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,hg,hs,wax0,wax1,d2x0,d3x0,d3x2]
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[up67,lev,hg,d1x1,d3x0]
       ·linarith only[up67,lev,hg,d1x1,d3x0]
       ·linarith only[up67,lev,hg,d1x1,d3x0]
       ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax1,d1x0,d2x0,d3x2]
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[up67,lev,hg,d1x1,d3x0]
       ·linarith only[up67,lev,hg,d1x1,d3x0]
       ·linarith only[up67,lev,hg,d1x1,d3x0]
       ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,hg,hs,wax0,wax1,d1x0,d2x0,d3x2]
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax1,wax3,d0x0,d2x0,d2x1]
      ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax1,wax3,d0x0,d2x0,d2x3]
      ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax1,wax3,d1x0,d2x3]
      ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax3,d1x0,d2x0,d2x2]
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax1,wax3,d0x0,d2x0,d2x1]
      ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,hg,hs,wax0,wax1,wax3,d1x0,d2x3]
      ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,hg,hs,wax0,wax1,wax3,d1x0,d2x3]
      ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,hg,hs,wax0,wax3,d1x0,d2x0,d2x2]
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,hg,hs,wax1,wax3,d0x0,d3x0,d3x1]
       ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,hg,hs,wax1,wax3,d0x0,d3x0,d3x3]
       ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax1,wax3,d2x0,d3x3]
       ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax3,d2x0,d3x0,d3x2]
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,hg,hs,wax1,wax3,d0x0,d3x0,d3x1]
       ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,hg,hs,wax1,wax3,d0x0,d3x0,d3x3]
       ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,hg,hs,wax0,wax1,wax3,d2x0,d3x3]
       ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,hg,hs,wax0,wax3,d2x0,d3x0,d3x2]
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[up67,lev,hg,d1x1,d3x0]
       ·linarith only[up67,lev,hg,d1x1,d3x0]
       ·linarith only[up67,lev,hg,d1x1,d3x0]
       ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax3,d1x0,d2x0,d3x2]
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[up67,lev,hg,d1x1,d3x0]
       ·linarith only[up67,lev,hg,d1x1,d3x0]
       ·linarith only[up67,lev,hg,d1x1,d3x0]
       ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,hg,hs,wax0,wax3,d1x0,d2x0,d3x2]
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax1,wax3,d0x0,d2x0,d2x1]
      ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax1,wax3,d0x0,d2x0,d2x3]
      ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax1,wax3,d0x0,d2x0,d2x3]
      ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax3,d1x0,d2x0,d2x2]
     ·rcases nearDiv53 nuq2 with d2x0|⟨d2x0,d2x1⟩
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax1,wax3,d0x0,d3x0,d3x1]
       ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax1,wax3,d0x0,d3x0,d3x3]
       ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax1,wax3,d0x0,d2x0,d3x3]
       ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax3,d0x0,d2x0,d3x0,d3x2]
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[up67,lev,hg,d2x1,d3x0]
       ·linarith only[up67,lev,hg,d2x1,d3x0]
       ·linarith only[up67,lev,hg,d2x1,d3x0]
       ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,hg,hs,wax0,wax3,d1x0,d2x0,d3x2]
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,hg,hs,wax1,wax3,d0x0,d3x0,d3x1]
       ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,hg,hs,wax1,wax3,d0x0,d3x0,d3x3]
       ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax1,wax3,d2x0,d3x3]
       ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax3,d2x0,d3x0,d3x2]
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,hg,hs,wax1,wax3,d0x0,d3x0,d3x1]
       ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,hg,hs,wax1,wax3,d0x0,d3x0,d3x3]
       ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,hs,g0x0,wax1,wax3,d0x0,d1x0,d3x3]
       ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,hs,g0x0,wax3,d0x0,d1x0,d3x0,d3x2]
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[up67,lev,hg,d1x1,d3x0]
       ·linarith only[up67,lev,hg,d1x1,d3x0]
       ·linarith only[up67,lev,hg,d1x1,d3x0]
       ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax3,d1x0,d2x0,d3x2]
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[up67,lev,hg,d1x1,d3x0]
       ·linarith only[up67,lev,hg,d1x1,d3x0]
       ·linarith only[up67,lev,hg,d1x1,d3x0]
       ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,hg,hs,wax0,wax3,d1x0,d2x0,d3x2]
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax2,d0x0,d2x0,d2x1]
      ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax2,d0x0,d2x0,d2x3]
      ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax2,d0x0,d2x0,d2x3]
      ·linarith only[up67,lev,h.q.hc,h.q.hi,h.q.hs,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,ue,hs,rv,lmu2,g0x0,wax2,d0x0,d2x2]
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax2,d0x0,d2x0,d2x1]
      ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax2,d0x0,d2x0,d2x3]
      ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax2,d0x0,d2x0,d2x3]
      ·linarith only[up67,lev,h.q.hc,h.q.hi,h.q.hs,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,ue,hs,rv,lmu2,g0x0,wax2,d0x0,d2x2]
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,hg,hs,wax0,wax2,d0x0,d2x0,d2x1]
      ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,hg,hs,wax0,wax2,d0x0,d2x0,d2x3]
      ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,hg,hs,wax0,wax2,d0x0,d2x0,d2x3]
      ·linarith only[up67,lev,h.q.hc,h.q.hi,h.q.hs,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,ue,hs,rv,lmu,g0x0,wax2,d1x0,d2x2]
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,hg,hs,wax0,wax2,d0x0,d2x0,d2x1]
      ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,hg,hs,wax0,wax2,d0x0,d2x0,d2x3]
      ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,hg,hs,wax0,wax2,d0x0,d2x0,d2x3]
      ·linarith only[up67,lev,h.q.hc,h.q.hi,h.q.hs,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ur,ue,hs,rv,g0x0,wax0,wax2,d2x2]
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·linarith only[up67,lev,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hs,hL,lmu2,g0x0,y2,y,d0x0,d1x0]
    ·linarith only[up67,lev,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hs,lmu2,lmu,g0x0,y2,y,d0x0,d1x0]
   ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
    ·rcases nu with d2x0|d2x0
     ·linarith only[up67,lev,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,cm,hs,lmu,g0x0,y2,y,d0x0,d1x0,d2x0]
     ·linarith only[up67,lev,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,cm,hs,lmu2,g0x0,y2,y,d0x0,d1x0,d2x0]
    ·rcases nu with d2x0|d2x0
     ·linarith only[up67,lev,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,ue,cm,hs,rv,lmu,g0x0,y2,y,d0x0,d1x1,d2x0]
     ·linarith only[up67,lev,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,ur,ue,cm,hs,rv,g0x0,y2,y,d1x0,d1x1,d2x0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  have up67:0≤0*(k+i)+500000*G:=by linarith only[h.q.hK,high.hi,lev]
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·have extra:=mainY g0x0
   simp only[Main,TSpec62,psiSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[up67,lev,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[up67,lev,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·rcases extra with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
    ·linarith only[up67,lev,wax0,d0x0]
    ·linarith only[up67,lev,wax0,d0x0]
    ·linarith only[up67,lev,h.q.hc,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,la,hw,high.eq,wax0,wax1,wax2,d0x2]
    ·linarith only[up67,lev,wax0,d0x0]
    ·linarith only[up67,lev,wax0,d0x0]
    ·linarith only[up67,lev,wax0,d0x0]
    ·linarith only[up67,lev,wax0,d0x0]
    ·linarith only[up67,lev,wax0,d0x0]
   ·rcases extra with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
    ·linarith only[up67,lev,wax0,d0x0]
    ·linarith only[up67,lev,wax0,d0x0]
    ·linarith only[up67,lev,wax0,d0x0]
    ·rcases splitGap53 h.q.hp (by decide) (921) with d1x0|d1x0
     ·rcases step53 k (1125) with d2x0|d2x0
      ·linarith only[up67,lev,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d2x0]
      ·rcases step53 i (0) with d3x0|d3x0
       ·linarith only[up67,lev,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,hg,la,high.eq,wax0,d1x0,d3x0]
       ·linarith [h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.he.2,h.q.hi,h.q.hv.1,h.q.hv.2,h.q.hr,h.q.ha,h.q.hK,h.q.hs,h.b0,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,h.limit,high.hi,high.src,high.hw,high.eq,high.w2,high.w5,h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.q.ha,h.b0,h.cz,h.pay.pos,ut,av,hg,high.eq,wax0,wax1,d0x1,d2x0,d3x0]
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·linarith [h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.he.2,h.q.hi,h.q.hv.1,h.q.hv.2,h.q.hr,h.q.ha,h.q.hK,h.q.hs,h.b0,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,h.limit,high.hi,high.src,high.hw,high.eq,high.w2,high.w5,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,g0x0,wax0,wax1,d0x1,d1x0,d2x0,d3x0]
       ·linarith [h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.he.2,h.q.hi,h.q.hv.1,h.q.hv.2,h.q.hr,h.q.ha,h.q.hK,h.q.hs,h.b0,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,h.limit,high.hi,high.src,high.hw,high.eq,high.w2,high.w5,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,hg,high.eq,wax0,wax1,d0x1,d2x0,d3x1,d3x2]
      ·linarith [h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.he.2,h.q.hi,h.q.hv.1,h.q.hv.2,h.q.hr,h.q.ha,h.q.hK,h.q.hs,h.b0,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,h.limit,high.hi,high.src,high.hw,high.eq,high.w2,high.w5,h.q.hc,h.q.hL,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ie,high.eq,g0x0,wax0,wax1,d0x1,d1x0,d2x0,d2x1,d2x5]
    ·linarith only[up67,lev,wax0,d0x0]
    ·linarith only[up67,lev,wax0,d0x0]
    ·linarith only[up67,lev,wax0,d0x0]
    ·linarith only[up67,lev,wax0,d0x0]
   ·rcases extra with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
    ·linarith only[up67,lev,wax0,d0x0]
    ·linarith only[up67,lev,wax0,d0x0]
    ·linarith only[up67,lev,wax0,d0x0]
    ·linarith only[up67,lev,wax0,d0x0]
    ·linarith only[up67,lev,h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,la,high.eq,wax0,wax1,wax3,d0x3]
    ·linarith only[up67,lev,wax0,d0x0]
    ·linarith only[up67,lev,wax0,d0x0]
    ·linarith only[up67,lev,wax0,d0x0]
   ·rcases extra with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
    ·linarith only[up67,lev,wax0,d0x0]
    ·linarith only[up67,lev,wax0,d0x0]
    ·linarith only[up67,lev,wax0,d0x0]
    ·linarith only[up67,lev,wax0,d0x0]
    ·linarith only[up67,lev,wax0,d0x0]
    ·rcases step53 r (1433) with d1x0|d1x0
     ·linarith only[up67,lev,h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,la,high.eq,wax0,wax2,d0x2,d1x0]
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·rcases splitGap53 h.q.hp (by decide) (716) with d4x0|d4x0
        ·linarith only[up67,lev,h.q.he.2,d1x0,d4x0]
        ·linarith [h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.he.2,h.q.hi,h.q.hv.1,h.q.hv.2,h.q.hr,h.q.ha,h.q.hK,h.q.hs,h.b0,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,h.limit,high.hi,high.src,high.hw,high.eq,high.w2,high.w5,h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,g0x0,wax0,wax2,d0x2,d1x0,d2x0,d3x0,d4x0]
       ·linarith [h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.he.2,h.q.hi,h.q.hv.1,h.q.hv.2,h.q.hr,h.q.ha,h.q.hK,h.q.hs,h.b0,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,h.limit,high.hi,high.src,high.hw,high.eq,high.w2,high.w5,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hg,high.eq,wax0,wax2,d0x2,d2x0,d3x0,d3x1]
      ·linarith [h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.he.2,h.q.hi,h.q.hv.1,h.q.hv.2,h.q.hr,h.q.ha,h.q.hK,h.q.hs,h.b0,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,h.limit,high.hi,high.src,high.hw,high.eq,high.w2,high.w5,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,uv,hg,high.eq,wax0,wax2,d0x2,d2x1,d2x2]
    ·linarith only[up67,lev,wax0,d0x0]
    ·linarith only[up67,lev,wax0,d0x0]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·linarith only[up67,lev,d0x0,d1x0]
     ·rcases extra with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2,_⟩|⟨d2x0,d2x1⟩
      ·linarith only[up67,lev,wax0,d2x0]
      ·linarith only[up67,lev,wax0,d2x0]
      ·linarith only[up67,lev,wax0,d2x0]
      ·linarith only[up67,lev,wax0,d2x0]
      ·linarith only[up67,lev,wax0,d2x0]
      ·linarith only[up67,lev,wax0,d2x0]
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·rcases splitGap53 h.q.hp (by decide) (682) with d4x0|d4x0
        ·rcases splitGap53 h.modT (by decide) (686) with d5x0|d5x0
         ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.cz,av,hg,lm,high.w2,wax0,wax1,wax2,d1x1,d2x2,d4x0,d5x0]
         ·linarith [h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.he.2,h.q.hi,h.q.hv.1,h.q.hv.2,h.q.hr,h.q.ha,h.q.hK,h.q.hs,h.b0,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,h.limit,high.hi,high.src,high.hw,high.eq,high.w2,high.w5,h.q.hc,h.q.hv.2,h.b0,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,d2x2,d3x0,d5x0]
        ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
         ·linarith [h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.he.2,h.q.hi,h.q.hv.1,h.q.hv.2,h.q.hr,h.q.ha,h.q.hK,h.q.hs,h.b0,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,h.limit,high.hi,high.src,high.hw,high.eq,high.w2,high.w5,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.floor,lm,high.eq,g0x0,wax0,wax1,wax2,d1x1,d2x2,d3x0,d4x0,d5x0]
         ·rcases splitGap53 h.q.hp (by decide) (683) with d6x0|d6x0
          ·linarith only[up67,lev,h.q.hc,h.b0,h.cz,h.pay.floor,um,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d1x1,d2x2,d3x0,d5x2,d6x0]
          ·linarith [h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.he.2,h.q.hi,h.q.hv.1,h.q.hv.2,h.q.hr,h.q.ha,h.q.hK,h.q.hs,h.b0,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,h.limit,high.hi,high.src,high.hw,high.eq,high.w2,high.w5,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.floor,um,high.eq,high.w5,g0x0,wax0,wax1,wax2,d1x1,d2x2,d3x0,d6x0]
       ·linarith only[up67,lev,d0x0,d3x4]
      ·linarith only[up67,lev,wax0,d2x0]
    ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
     ·linarith only[up67,lev,wax0,d1x0]
     ·linarith only[up67,lev,wax0,d1x0]
     ·linarith only[up67,lev,wax0,d1x0]
     ·linarith only[up67,lev,wax0,d1x0]
     ·linarith only[up67,lev,wax0,d1x0]
     ·linarith only[up67,lev,wax0,d1x0]
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases splitGap53 h.q.hp (by decide) (682) with d3x0|d3x0
       ·linarith only[up67,lev,h.q.hc,h.q.hv.1,h.q.ha,h.b0,h.cz,ut,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x0,d0x2,d0x3,d1x2,d3x0]
       ·linarith [h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.he.2,h.q.hi,h.q.hv.1,h.q.hv.2,h.q.hr,h.q.ha,h.q.hK,h.q.hs,h.b0,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,h.limit,high.hi,high.src,high.hw,high.eq,high.w2,high.w5,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3,d1x2,d2x0,d3x0]
      ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x3,d1x2,d2x0,d2x1,d2x5]
     ·linarith only[up67,lev,wax0,d1x0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases extra with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2,_⟩|⟨d2x0,d2x1⟩
      ·linarith only[up67,lev,wax0,d2x0]
      ·linarith only[up67,lev,wax0,d2x0]
      ·linarith only[up67,lev,wax0,d2x0]
      ·linarith only[up67,lev,wax0,d2x0]
      ·linarith only[up67,lev,wax0,d2x0]
      ·linarith only[up67,lev,wax0,d2x0]
      ·rcases step53 r (1365) with d3x0|d3x0
       ·linarith only[up67,lev,h.q.he.2,h.q.ha,hg,lm,d0x1,d1x0,d3x0]
       ·linarith [h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.he.2,h.q.hi,h.q.hv.1,h.q.hv.2,h.q.hr,h.q.ha,h.q.hK,h.q.hs,h.b0,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,h.limit,high.hi,high.src,high.hw,high.eq,high.w2,high.w5,h.q.hc,h.q.he.2,h.q.hi,h.b0,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x3,d1x0,d2x2,d3x0]
      ·linarith only[up67,lev,wax0,d2x0]
     ·linarith only[up67,lev,h.q.he.2,h.q.hi,high.w2,d0x2,d1x0,d1x1]
    ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
     ·linarith only[up67,lev,wax0,d1x0]
     ·linarith only[up67,lev,wax0,d1x0]
     ·linarith only[up67,lev,wax0,d1x0]
     ·linarith only[up67,lev,wax0,d1x0]
     ·linarith only[up67,lev,wax0,d1x0]
     ·linarith only[up67,lev,wax0,d1x0]
     ·linarith only[up67,lev,h.q.hc,h.q.he.1,h.q.hv.1,h.b0,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3,d1x2]
     ·linarith only[up67,lev,wax0,d1x0]
    ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
     ·linarith only[up67,lev,wax0,d1x0]
     ·linarith only[up67,lev,wax0,d1x0]
     ·linarith only[up67,lev,wax0,d1x0]
     ·linarith only[up67,lev,wax0,d1x0]
     ·linarith only[up67,lev,wax0,d1x0]
     ·linarith only[up67,lev,wax0,d1x0]
     ·linarith only[up67,lev,h.q.hc,h.q.he.1,h.q.hv.1,h.b0,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3,d1x2]
     ·linarith only[up67,lev,wax0,d1x0]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·linarith only[up67,lev,d0x0,d1x0]
      ·rcases extra with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2,_⟩|⟨d2x0,d2x1⟩
       ·linarith only[up67,lev,wax0,d2x0]
       ·linarith only[up67,lev,wax0,d2x0]
       ·linarith only[up67,lev,wax0,d2x0]
       ·linarith only[up67,lev,wax0,d2x0]
       ·linarith only[up67,lev,wax0,d2x0]
       ·linarith only[up67,lev,wax0,d2x0]
       ·linarith only[up67,lev,wax0,d2x0]
       ·linarith only[up67,lev,h.q.hc,h.q.hL,h.q.hi,h.b0,h.cz,h.pay.floor,uv,av,ie,lm,high.eq,high.w2,g0x0,wax0,y7,d1x1,d2x1]
     ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
      ·linarith only[up67,lev,wax0,d1x0]
      ·linarith only[up67,lev,wax0,d1x0]
      ·linarith only[up67,lev,wax0,d1x0]
      ·linarith only[up67,lev,wax0,d1x0]
      ·linarith only[up67,lev,wax0,d1x0]
      ·linarith only[up67,lev,wax0,d1x0]
      ·linarith only[up67,lev,wax0,d1x0]
      ·linarith only[up67,lev,h.q.hc,h.q.hL,h.q.hi,h.b0,h.cz,ut,av,lm,high.eq,high.w2,g0x0,wax0,y7,d0x0,d0x2,d0x3,d1x1]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases extra with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2,_⟩|⟨d2x0,d2x1⟩
       ·linarith only[up67,lev,wax0,d2x0]
       ·linarith only[up67,lev,wax0,d2x0]
       ·linarith only[up67,lev,wax0,d2x0]
       ·linarith only[up67,lev,wax0,d2x0]
       ·linarith only[up67,lev,wax0,d2x0]
       ·linarith only[up67,lev,wax0,d2x0]
       ·linarith only[up67,lev,wax0,d2x0]
       ·linarith only[up67,lev,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.cz,ut,lm,high.eq,g0x0,wax0,y7,d0x0,d0x3,d1x0,d2x1]
      ·linarith only[up67,lev,h.q.he.2,h.q.hi,high.w2,d0x2,d1x0,d1x1]
     ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
      ·linarith only[up67,lev,wax0,d1x0]
      ·linarith only[up67,lev,wax0,d1x0]
      ·linarith only[up67,lev,wax0,d1x0]
      ·linarith only[up67,lev,wax0,d1x0]
      ·linarith only[up67,lev,wax0,d1x0]
      ·linarith only[up67,lev,wax0,d1x0]
      ·linarith only[up67,lev,wax0,d1x0]
      ·linarith only[up67,lev,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.b0,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,d0x0,d0x1,d0x3,d1x1]
     ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
      ·linarith only[up67,lev,wax0,d1x0]
      ·linarith only[up67,lev,wax0,d1x0]
      ·linarith only[up67,lev,wax0,d1x0]
      ·linarith only[up67,lev,wax0,d1x0]
      ·linarith only[up67,lev,wax0,d1x0]
      ·linarith only[up67,lev,wax0,d1x0]
      ·linarith only[up67,lev,wax0,d1x0]
      ·linarith only[up67,lev,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.b0,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,d0x0,d0x1,d0x3,d1x1]
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·linarith only[up67,lev,d0x0,d1x0]
      ·rcases extra with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2,_⟩|⟨d2x0,d2x1⟩
       ·linarith only[up67,lev,ge8,d2x0]
       ·linarith only[up67,lev,ge8,d2x0]
       ·linarith only[up67,lev,ge8,d2x0]
       ·linarith only[up67,lev,ge8,d2x0]
       ·linarith only[up67,lev,ge8,d2x0]
       ·linarith only[up67,lev,ge8,d2x0]
       ·linarith only[up67,lev,ge8,d2x0]
       ·linarith only[up67,lev,h.q.hc,h.q.hL,h.q.hi,h.b0,h.cz,h.pay.floor,uv,av,ie,lm,high.eq,high.w2,g0x0,wax1,ge8,d1x1,d2x1]
     ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
      ·linarith only[up67,lev,ge8,d1x0]
      ·linarith only[up67,lev,ge8,d1x0]
      ·linarith only[up67,lev,ge8,d1x0]
      ·linarith only[up67,lev,ge8,d1x0]
      ·linarith only[up67,lev,ge8,d1x0]
      ·linarith only[up67,lev,ge8,d1x0]
      ·linarith only[up67,lev,ge8,d1x0]
      ·linarith only[up67,lev,h.q.hc,h.q.hL,h.q.hi,h.b0,h.cz,ut,av,lm,high.eq,high.w2,g0x0,wax1,ge8,d0x0,d0x2,d0x3,d1x1]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases extra with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2,_⟩|⟨d2x0,d2x1⟩
       ·linarith only[up67,lev,ge8,d2x0]
       ·linarith only[up67,lev,ge8,d2x0]
       ·linarith only[up67,lev,ge8,d2x0]
       ·linarith only[up67,lev,ge8,d2x0]
       ·linarith only[up67,lev,ge8,d2x0]
       ·linarith only[up67,lev,ge8,d2x0]
       ·linarith only[up67,lev,ge8,d2x0]
       ·linarith only[up67,lev,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.cz,ut,lm,high.eq,g0x0,wax1,ge8,d0x0,d0x3,d1x0,d2x1]
      ·linarith only[up67,lev,h.q.he.2,h.q.hi,high.w2,d0x2,d1x0,d1x1]
     ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
      ·linarith only[up67,lev,ge8,d1x0]
      ·linarith only[up67,lev,ge8,d1x0]
      ·linarith only[up67,lev,ge8,d1x0]
      ·linarith only[up67,lev,ge8,d1x0]
      ·linarith only[up67,lev,ge8,d1x0]
      ·linarith only[up67,lev,ge8,d1x0]
      ·linarith only[up67,lev,ge8,d1x0]
      ·linarith only[up67,lev,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.b0,h.cz,ut,ie,lm,high.eq,g0x0,wax1,ge8,d0x0,d0x1,d0x3,d1x1]
     ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
      ·linarith only[up67,lev,ge8,d1x0]
      ·linarith only[up67,lev,ge8,d1x0]
      ·linarith only[up67,lev,ge8,d1x0]
      ·linarith only[up67,lev,ge8,d1x0]
      ·linarith only[up67,lev,ge8,d1x0]
      ·linarith only[up67,lev,ge8,d1x0]
      ·linarith only[up67,lev,ge8,d1x0]
      ·linarith only[up67,lev,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.b0,h.cz,ut,ie,lm,high.eq,g0x0,wax1,ge8,d0x0,d0x1,d0x3,d1x1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[up67,lev,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,la,high.eq,g0x0,g0x1,y,y2,d0x0]
   ·linarith only[up67,lev,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,la,high.eq,g0x0,g0x1,y,y2,d0x0,d0x1]
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·linarith only[up67,lev,d1x0,d2x0]
     ·linarith only[up67,lev,h.q.hL,h.q.hi,h.b0,h.cz,h.pay.floor,uv,av,ie,lm,high.eq,high.w2,g0x0,g0x1,y,y2,d0x0,d2x1]
    ·linarith only[up67,lev,h.q.hL,h.q.hi,h.b0,h.cz,ut,av,lm,high.eq,high.w2,g0x0,g0x1,y,y2,d0x0,d1x0,d1x2,d1x3]
    ·linarith only[up67,lev,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,ut,uv,high.eq,high.w2,high.w5,g0x0,g0x1,y,y2,d0x0,d1x0,d1x3]
    ·linarith only[up67,lev,h.q.hL,h.q.he.1,h.q.hv.1,h.b0,h.cz,ut,ie,lm,high.eq,g0x0,g0x1,y,y2,d0x0,d1x0,d1x1,d1x3]
    ·linarith only[up67,lev,h.q.hL,h.q.he.1,h.q.hv.1,h.b0,h.cz,ut,ie,lm,high.eq,g0x0,g0x1,y,y2,d0x0,d1x0,d1x1,d1x3]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[up67,lev,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,la,high.eq,g0x0,g0x1,y,y2,d0x0]
   ·linarith only[up67,lev,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,lm,la,high.eq,high.w2,g0x0,g0x1,y,y2,d0x0,d0x1]
   ·linarith only[up67,lev,h.q.hL,h.q.hv.2,h.b0,h.cz,h.pay.floor,ut,uv,av,ie,lm,high.eq,high.w2,g0x0,g0x1,y,y2,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[up67,lev,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,av,lm,la,high.eq,high.w2,g0x0,g0x1,y,y2]
theorem cLocalG256At2048x65_2:MixRules62 .skip 2048 ⟨1860595789,1825630537,-1715168114,354225594,1062742390,-1416951984,-442254398,0,132817855,1073355697,25779071,38636137,-398696460,2862076534,114586,55022373,25964111⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·linarith only[lev,h.q.hc,h.q.hi,h.q.hv.1,h.q.hs,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,z0x2,z0x3]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[lev,h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,d0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[lev,d0x0,d1x0]
    ·linarith only[lev,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.floor,un,ezr,erz,az,hz.hw,z0x0,z0x1,d1x1]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·linarith only[lev,d1x0,d2x0]
     ·linarith only[lev,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.bi,h.cz,un,ezr,erz,az,hz.hw,z0x0,z0x1,d0x0,d2x1]
    ·linarith only[lev,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,z0x1,d0x0,d1x1]
    ·linarith only[lev,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d1x3]
    ·linarith only[lev,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d1x3]
    ·linarith only[lev,h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.ha,h.bi,h.cz,ut,ue,ezr,erz,z0x0,z0x1,d1x0,d1x2,d1x3]
    ·linarith only[lev,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,z0x0,z0x1,d1x3]
    ·linarith only[lev,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,z0x0,z0x1,d1x3]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[lev,h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,d0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[lev,d0x0,d1x0]
    ·linarith only[lev,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.floor,un,ezr,erz,az,hz.hw,z0x0,z0x1,d1x1]
   ·linarith only[lev,h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,un,ez,ezr,erz,az,hz.hw,z0x0,z0x1,d0x0]
  ·linarith only[lev,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.floor,av,rb,ezr,erz,z0x0,z0x1]
  ·linarith only[lev,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uk,ez,kz,kwz,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  have up67:0≤0*(k+i)+500000*G:=by linarith only[h.q.hK,hg,lev]
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·linarith only[up67,lev,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,uk,cm,hg,z0x1,d0x0]
   ·linarith only[up67,lev,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,z0x0,z0x1,d0x0]
  ·linarith only[up67,lev,h.q.hL,h.q.hX,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,hg,ie,gr,her,z0x0,z0x1]
  ·linarith only[up67,lev,h.q.hL,h.q.hX,h.q.hi,h.b0,h.cz,h.pay.pos,ut,uv,cm,hg,ie,ef,gr,her,z0x0,z0x2]
  ·linarith only[up67,lev,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,uv,av,cm,gr,her,hw,z0x0,z0x2]
  ·linarith only[up67,lev,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,uv,av,cm,gr,her,hw,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  have up67:0≤0*(k+i)+500000*G:=by linarith only[h.q.hK,hg,lev]
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with d0x0|d0x0
    ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,hk,hs,hL,hX,wax0,wax1,d0x0]
    ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hg,hk,hs,hL,hX,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,hk,hs,wax0,wax1,wax2,wax3,d0x0]
    ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hg,hk,hs,wax0,wax1,wax2,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,hk,hs,wax0,wax1,wax2,wax3,d0x0]
    ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hg,hk,hs,wax0,wax1,wax2,wax3,d0x0]
   ·linarith only[up67,lev,h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ut,uk,ue,hk,hs,rv,g0x0,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[up67,lev,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hk,hL,hX,xmu,g0x0,y,d0x0]
   ·linarith only[up67,lev,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,ur,ue,cm,hk,rv,lmu,xmu,g0x0,y,d0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  have up67:0≤0*(k+i)+500000*G:=by linarith only[h.q.hK,high.hi,lev]
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·have extra:=mainY g0x0
   simp only[Main,TSpec62,skipSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[up67,lev,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[up67,lev,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[up67,lev,h.q.hc,h.q.hX,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,la,hw,high.eq,wax0,wax1,wax2]
   ·rcases splitGap53 h.q.hp (by decide) (921) with d0x0|d0x0
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases step53 k (1125) with d2x0|d2x0
      ·linarith only[up67,lev,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d2x0]
      ·rcases step53 i (0) with d3x0|d3x0
       ·linarith only[up67,lev,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,hg,la,high.eq,wax0,d0x0,d3x0]
       ·linarith [h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.he.2,h.q.hi,h.q.hv.1,h.q.hv.2,h.q.hr,h.q.ha,h.q.hK,h.q.hs,h.b0,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,h.limit,high.hi,high.src,high.hw,high.eq,high.w2,high.w5,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.q.ha,h.bi,h.cz,h.pay.pos,h.pay.pole.1,hg,high.eq,wax0,wax1,d1x0,d2x0,d3x0]
     ·linarith only[up67,lev,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,high.eq,wax0,d0x0,d1x2]
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·linarith [h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.he.2,h.q.hi,h.q.hv.1,h.q.hv.2,h.q.hr,h.q.ha,h.q.hK,h.q.hs,h.b0,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,h.limit,high.hi,high.src,high.hw,high.eq,high.w2,high.w5,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,g0x0,wax0,wax1,d0x0,d1x0,d2x0]
      ·linarith [h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.he.2,h.q.hi,h.q.hv.1,h.q.hv.2,h.q.hr,h.q.ha,h.q.hK,h.q.hs,h.b0,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,h.limit,high.hi,high.src,high.hw,high.eq,high.w2,high.w5,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ie,high.eq,g0x0,wax0,wax1,d0x0,d1x0,d2x0,d2x1]
     ·linarith [h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.he.2,h.q.hi,h.q.hv.1,h.q.hv.2,h.q.hr,h.q.ha,h.q.hK,h.q.hs,h.b0,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,h.limit,high.hi,high.src,high.hw,high.eq,high.w2,high.w5,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,uv,hg,high.eq,wax0,wax1,d0x0,d1x1,d1x2]
   ·rcases step53 r (1638) with d0x0|d0x0
    ·rcases splitGap53 h.q.hp (by decide) (818) with d1x0|d1x0
     ·linarith only[up67,lev,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d1x0]
     ·linarith only[up67,lev,h.q.hv.1,h.q.ha,h.b0,h.so,hg,ie,high.eq,wax0,d0x0,d1x0]
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·linarith [h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.he.2,h.q.hi,h.q.hv.1,h.q.hv.2,h.q.hr,h.q.ha,h.q.hK,h.q.hs,h.b0,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,h.limit,high.hi,high.src,high.hw,high.eq,high.w2,high.w5,h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,g0x0,wax0,wax1,wax2,wax3,d0x0,d1x0,d2x0]
      ·linarith [h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.he.2,h.q.hi,h.q.hv.1,h.q.hv.2,h.q.hr,h.q.ha,h.q.hK,h.q.hs,h.b0,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,h.limit,high.hi,high.src,high.hw,high.eq,high.w2,high.w5,h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hg,high.eq,wax0,wax1,wax2,wax3,d1x0,d2x0,d2x1]
     ·linarith [h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.he.2,h.q.hi,h.q.hv.1,h.q.hv.2,h.q.hr,h.q.ha,h.q.hK,h.q.hs,h.b0,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,h.limit,high.hi,high.src,high.hw,high.eq,high.w2,high.w5,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,um,hg,high.eq,wax0,wax1,wax2,wax3,d1x1,d1x2]
   ·rcases step53 r (1433) with d0x0|d0x0
    ·linarith only[up67,lev,h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,ie,la,high.eq,wax0,wax1,wax2,d0x0]
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases splitGap53 h.q.hp (by decide) (716) with d3x0|d3x0
       ·linarith only[up67,lev,h.q.he.2,d0x0,d3x0]
       ·linarith [h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.he.2,h.q.hi,h.q.hv.1,h.q.hv.2,h.q.hr,h.q.ha,h.q.hK,h.q.hs,h.b0,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,h.limit,high.hi,high.src,high.hw,high.eq,high.w2,high.w5,h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,g0x0,wax0,wax1,wax2,d0x0,d1x0,d2x0,d3x0]
      ·linarith [h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.he.2,h.q.hi,h.q.hv.1,h.q.hv.2,h.q.hr,h.q.ha,h.q.hK,h.q.hs,h.b0,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,h.limit,high.hi,high.src,high.hw,high.eq,high.w2,high.w5,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hg,high.eq,wax0,wax1,wax2,d1x0,d2x0,d2x1]
     ·linarith [h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.he.2,h.q.hi,h.q.hv.1,h.q.hv.2,h.q.hr,h.q.ha,h.q.hK,h.q.hs,h.b0,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,h.limit,high.hi,high.src,high.hw,high.eq,high.w2,high.w5,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,um,hg,high.eq,wax0,wax1,wax2,d1x1,d1x2]
   ·clear * - wax0 extra lev
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·linarith only[up67,lev,d0x0,d1x0]
      ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
       ·rcases splitGap53 h.q.hp (by decide) (682) with d3x0|d3x0
        ·rcases splitGap53 h.modT (by decide) (1710) with d4x0|d4x0
         ·linarith only[up67,lev,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.cz,av,hg,high.eq,high.w2,wax0,y7,d1x1,d3x0,d4x0]
         ·linarith only[up67,lev,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,high.eq,high.w2,g0x0,wax0,y7,d3x0,d4x0]
        ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
         ·rcases splitGap53 h.modT (by decide) (1706) with d5x0|d5x0
          ·linarith [h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.he.2,h.q.hi,h.q.hv.1,h.q.hv.2,h.q.hr,h.q.ha,h.q.hK,h.q.hs,h.b0,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,h.limit,high.hi,high.src,high.hw,high.eq,high.w2,high.w5,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,wax0,y7,d1x1,d2x0,d3x0,d4x0,d5x0]
          ·rcases step53 k (2218) with d6x0|d6x0
           ·linarith only[up67,lev,h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.cz,h.pay.floor,ie,high.eq,high.w5,g0x0,wax0,y7,d1x1,d3x0,d4x0,d6x0]
           ·linarith [h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.he.2,h.q.hi,h.q.hv.1,h.q.hv.2,h.q.hr,h.q.ha,h.q.hK,h.q.hs,h.b0,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,h.limit,high.hi,high.src,high.hw,high.eq,high.w2,high.w5,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,high.eq,g0x0,eq7,y7,d1x1,d2x0,d3x0,d4x0,d6x0]
         ·rcases splitGap53 h.q.hp (by decide) (683) with d5x0|d5x0
          ·linarith only[up67,lev,h.q.hc,h.q.hL,h.q.hX,h.bi,h.cz,h.pay.floor,um,ie,lm,high.eq,g0x0,wax0,y7,d1x1,d2x0,d4x2,d5x0]
          ·linarith [h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.he.2,h.q.hi,h.q.hv.1,h.q.hv.2,h.q.hr,h.q.ha,h.q.hK,h.q.hs,h.b0,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,h.limit,high.hi,high.src,high.hw,high.eq,high.w2,high.w5,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,um,high.eq,high.w5,g0x0,wax0,y7,d1x1,d2x0,d5x0]
       ·linarith only[up67,lev,d0x0,d2x4]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·linarith only[up67,lev,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.ha,h.bi,h.cz,ut,lm,high.eq,high.w2,g0x0,wax0,y7,d0x0,d0x3,d1x0]
      ·linarith only[up67,lev,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,wax0,y7,d0x3,d1x0,d1x1,d1x5]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases step53 r (1365) with d2x0|d2x0
       ·linarith only[up67,lev,h.q.he.2,h.q.ha,hg,lm,d0x1,d1x0,d2x0]
       ·linarith [h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.he.2,h.q.hi,h.q.hv.1,h.q.hv.2,h.q.hr,h.q.ha,h.q.hK,h.q.hs,h.b0,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,h.limit,high.hi,high.src,high.hw,high.eq,high.w2,high.w5,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,y7,d0x0,d0x3,d1x0,d2x0]
      ·linarith only[up67,lev,h.q.he.2,h.q.hi,high.w2,d0x2,d1x0,d1x1]
     ·linarith only[up67,lev,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,d0x0,d0x1,d0x3]
     ·linarith only[up67,lev,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,d0x0,d0x1,d0x3]
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·linarith only[up67,lev,d0x0,d1x0]
      ·linarith only[up67,lev,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.floor,uv,av,ie,lm,high.eq,high.w2,g0x0,wax1,ge8,d1x1]
     ·linarith only[up67,lev,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,ut,av,lm,high.eq,high.w2,g0x0,wax1,ge8,d0x0,d0x2,d0x3]
     ·linarith only[up67,lev,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,ut,uv,high.eq,high.w2,high.w5,g0x0,wax1,ge8,d0x0,d0x3]
     ·linarith only[up67,lev,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax1,ge8,d0x0,d0x1,d0x3]
     ·linarith only[up67,lev,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax1,ge8,d0x0,d0x1,d0x3]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[up67,lev,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,la,high.eq,g0x0,g0x1,y,d0x0]
   ·linarith only[up67,lev,h.q.hX,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,la,high.eq,g0x0,g0x1,y,d0x0,d0x1]
   ·linarith only[up67,lev,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,uv,av,lm,high.eq,high.w2,g0x0,g0x1,y,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[up67,lev,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,la,high.eq,g0x0,g0x1,y,d0x0]
   ·linarith only[up67,lev,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,lm,la,high.eq,high.w2,g0x0,g0x1,y,d0x0,d0x1,d0x2]
   ·linarith only[up67,lev,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,uv,av,lm,high.eq,high.w2,g0x0,g0x1,y,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[up67,lev,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,av,cm,lm,la,high.eq,high.w2,g0x1,y]
theorem cLocalG256At2048x65_3:MixRules62 .aux 2048 ⟨1747274793,1863424263,-1750922369,562530500,883859351,-1446373851,-61775602,0,284356019,1161911176,26314014,39399667,-795637039,3488433626,56366419,45718266,5147967⟩ 25812724:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,auxSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases mix with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[lev,h.q.hc,h.q.hi,h.q.hs,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,z0x0,z0x1,z0x2,z0x3,d0x3]
   ·linarith only[lev,h.q.hc,h.q.hi,h.q.hs,h.b0,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,z0x0,z0x1,z0x2,z0x3,d0x3,d0x4]
   ·linarith only[lev,z0x0,d0x0]
   ·linarith only[lev,z0x0,d0x0]
   ·linarith only[lev,z0x0,d0x0]
   ·linarith only[lev,z0x0,d0x0]
   ·linarith only[lev,z0x0,d0x0]
   ·linarith only[lev,z0x0,d0x0]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[lev,h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,d0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[lev,d0x0,d1x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.b0,h.cz,h.pay.floor,re,av,ur,ue,erz,hz.hw,z0x0,z0x1,d1x1,d2x1]
     ·linarith only[lev,h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.b0,h.pay.floor,re,av,ur,ue,erz,hz.hw,z0x0,z0x1,d1x1,d2x1,d2x2]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·linarith only[lev,d1x0,d2x0]
     ·rcases mix with ⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·linarith only[lev,z0x0,d3x0]
      ·linarith only[lev,z0x0,d3x0]
      ·linarith only[lev,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.q.ha,h.b0,h.cz,av,ur,erz,z0x0,z0x1,d0x0,d2x1,d3x1]
      ·linarith only[lev,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.q.ha,h.b0,av,ur,erz,z0x0,z0x1,d0x0,d2x1,d3x1,d3x2]
      ·linarith only[lev,z0x0,d3x0]
      ·linarith only[lev,z0x0,d3x0]
      ·linarith only[lev,z0x0,d3x0]
      ·linarith only[lev,z0x0,d3x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,z0x1,d0x0,d1x1,d2x1]
     ·linarith only[lev,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,z0x1,d0x0,d1x1,d2x1,d2x2]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d1x3,d2x1]
     ·linarith only[lev,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.limit,ut,erz,z0x0,z0x1,d1x0,d1x3,d2x1,d2x2]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·rcases h.zero66 with d3x0|d3x0|d3x0|d3x0
      ·linarith only[lev,d1x0,d3x0]
      ·linarith only[lev,d1x1,d3x0]
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[lev,d1x0,d4x0]
       ·linarith only[lev,d1x1,d4x0]
       ·linarith only[lev,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hr,h.b0,h.cz,h.limit,ut,erz,hz.hw,z0x0,z0x1,d1x0,d2x1,d4x0]
       ·linarith only[lev,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d2x1,d3x0,d4x1]
       ·linarith only[lev,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.cz,ut,erz,z0x0,z0x1,d1x0,d1x3,d2x1,d3x0,d4x0]
       ·linarith only[lev,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d2x1,d3x0,d4x0]
       ·linarith only[lev,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d2x1,d3x0,d4x0]
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[lev,d1x0,d4x0]
       ·linarith only[lev,d1x1,d4x0]
       ·linarith only[lev,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.cz,ut,erz,z0x0,z0x1,d1x0,d2x1,d3x0,d4x0]
       ·linarith only[lev,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.cz,ut,ue,erz,z0x0,z0x1,d1x0,d2x1,d3x0,d4x1]
       ·linarith only[lev,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.q.ha,h.b0,h.cz,ut,erz,z0x0,z0x1,d1x0,d1x3,d2x1,d4x0]
       ·linarith only[lev,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.cz,ut,ue,erz,z0x0,z0x1,d1x0,d2x1,d3x0,d4x0]
       ·linarith only[lev,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.cz,ut,ue,erz,z0x0,z0x1,d1x0,d2x1,d3x0,d4x0]
     ·linarith only[lev,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.limit,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d1x3,d2x1,d2x2]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.ha,h.b0,h.cz,re,ut,ue,erz,z0x0,z0x1,d1x0,d1x2,d1x3,d2x1]
     ·linarith only[lev,h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.ha,h.b0,re,ut,ue,erz,z0x0,z0x1,d1x0,d1x2,d1x3,d2x1,d2x2]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[lev,d1x0,d3x0]
      ·linarith only[lev,d1x1,d3x0]
      ·linarith only[lev,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d2x1,d3x0]
      ·linarith only[lev,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.cz,h.limit,ut,ue,erz,z0x0,z0x1,d1x0,d2x1,d3x1]
      ·linarith only[lev,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.cz,ut,erz,z0x0,z0x1,d1x0,d1x3,d2x1,d3x0]
      ·linarith only[lev,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.cz,h.limit,ut,ue,erz,z0x0,z0x1,d1x0,d2x1,d3x0]
      ·linarith only[lev,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.cz,h.limit,ut,ue,erz,z0x0,z0x1,d1x0,d2x1,d3x0]
     ·linarith only[lev,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,z0x1,d0x0,d1x3,d2x1,d2x2]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[lev,d1x0,d3x0]
      ·linarith only[lev,d1x1,d3x0]
      ·linarith only[lev,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.cz,h.limit,ut,ezr,erz,z0x0,z0x1,d1x0,d2x1,d3x0]
      ·linarith only[lev,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.cz,h.limit,ut,ue,erz,z0x0,z0x1,d1x0,d2x1,d3x1]
      ·linarith only[lev,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.cz,ut,erz,z0x0,z0x1,d1x0,d1x3,d2x1,d3x0]
      ·linarith only[lev,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.cz,h.limit,ut,ue,erz,z0x0,z0x1,d1x0,d2x1,d3x0]
      ·linarith only[lev,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.cz,h.limit,ut,ue,erz,z0x0,z0x1,d1x0,d2x1,d3x0]
     ·linarith only[lev,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.limit,h.pay.pole.1,un,ez,ezr,erz,z0x0,z0x1,d1x3,d2x1,d2x2]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[lev,h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,d0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[lev,d0x0,d1x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.b0,h.cz,h.pay.floor,re,ue,ezr,erz,az,hz.hw,z0x0,z0x1,d1x1,d2x1]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·linarith only[lev,d1x0,d2x0]
     ·rcases mix with ⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·linarith only[lev,z0x0,d3x0]
      ·linarith only[lev,z0x0,d3x0]
      ·linarith only[lev,z0x0,d3x0]
      ·linarith only[lev,z0x0,d3x0]
      ·linarith only[lev,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.q.ha,h.b0,h.cz,av,ur,erz,z0x0,z0x1,d0x0,d2x1,d3x1]
      ·linarith only[lev,z0x0,d3x0]
      ·linarith only[lev,z0x0,d3x0]
      ·linarith only[lev,z0x0,d3x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,z0x1,d0x0,d1x1,d2x1]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d1x3,d2x1]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d1x3,d2x1]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.ha,h.b0,h.cz,re,ut,ue,erz,z0x0,z0x1,d1x0,d1x2,d1x3,d2x1]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,z0x1,d0x0,d1x3,d2x1]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,z0x0,z0x1,d1x3,d2x1]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[lev,h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,d0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[lev,d0x0,d1x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.b0,h.cz,h.pay.floor,re,ue,ezr,erz,az,hz.hw,z0x0,z0x1,d1x1,d2x1]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·linarith only[lev,d1x0,d2x0]
     ·rcases mix with ⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·linarith only[lev,z0x0,d3x0]
      ·linarith only[lev,z0x0,d3x0]
      ·linarith only[lev,z0x0,d3x0]
      ·linarith only[lev,z0x0,d3x0]
      ·linarith only[lev,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.q.ha,h.b0,h.cz,av,ur,erz,z0x0,z0x1,d0x0,d2x1,d3x1]
      ·linarith only[lev,z0x0,d3x0]
      ·linarith only[lev,z0x0,d3x0]
      ·linarith only[lev,z0x0,d3x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,z0x1,d0x0,d1x1,d2x1]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d1x3,d2x1]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d1x3,d2x1]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.ha,h.b0,h.cz,re,ut,ue,erz,z0x0,z0x1,d1x0,d1x2,d1x3,d2x1]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,z0x1,d0x0,d1x3,d2x1]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,z0x0,z0x1,d1x3,d2x1]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
     ·linarith only[lev,z0x0,d2x0]
  ·rcases mix with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[lev,z0x0,d0x0]
   ·linarith only[lev,z0x0,d0x0]
   ·linarith only[lev,z0x0,d0x0]
   ·linarith only[lev,z0x0,d0x0]
   ·linarith only[lev,z0x0,d0x0]
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.fix with d2x0|⟨d2x0,d2x1,d2x2⟩
     ·have gap67:H≤4*(r-e):=by
       have even:=h.q.hp
       have div:=h.hd
       have non:=h.q.hv.1
       clear * - even div non ez kwz z0x0
       omega
      rcases splitGap53 h.q.hp (by decide) (255) with d3x0|d3x0
      ·linarith only[lev,h.q.hv.1,ez,kwz,z0x0,d3x0]
      ·rcases h.zeros60 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·linarith only[lev,d2x0,d4x0]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·linarith [gap67,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.he.2,h.q.hi,h.q.hv.1,h.q.hv.2,h.q.hr,h.q.ha,h.q.hK,h.q.hs,h.b0,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,h.limit,h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,ay,z0x1,d0x0,d0x1,d0x2,d1x0,d2x0,d3x0,d4x1,d5x0]
        ·rcases step53 w (0) with d6x0|d6x0
         ·linarith [gap67,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.he.2,h.q.hi,h.q.hv.1,h.q.hv.2,h.q.hr,h.q.ha,h.q.hK,h.q.hs,h.b0,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,h.limit,h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,z0x1,d0x0,d0x1,d0x2,d1x0,d2x0,d3x0,d6x0]
         ·linarith only[lev,h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,ez,z0x0,z0x1,d0x1,d0x2,d2x0,d6x0]
       ·linarith only[lev,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.floor,ut,z0x0,z0x1,d0x1,d0x2,d1x0,d2x0,d4x1,d4x2]
       ·linarith only[lev,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,ut,z0x0,z0x1,d0x1,d0x2,d1x0,d2x0,d4x1,d4x2,d4x3]
       ·linarith only[lev,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.floor,ut,z0x0,z0x1,d0x1,d0x2,d1x0,d2x0,d4x1,d4x2]
       ·linarith only[lev,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,ut,z0x0,z0x1,d0x1,d0x2,d1x0,d2x0,d4x1,d4x2,d4x3]
       ·linarith only[lev,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,ut,z0x0,z0x1,d0x1,d0x2,d1x0,d2x0,d4x1,d4x2,d4x3]
     ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
      ·linarith only[lev,d2x0,d3x0]
      ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
       ·have gap67:H≤4*(r-e):=by
         have even:=h.q.hp
         have div:=h.hd
         have non:=h.q.hv.1
         clear * - even div non ez kwz z0x0
         omega
        rcases splitGap53 h.q.hp (by decide) (255) with d5x0|d5x0
        ·linarith only[lev,h.q.hv.1,ez,kwz,z0x0,d5x0]
        ·linarith [gap67,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.he.2,h.q.hi,h.q.hv.1,h.q.hv.2,h.q.hr,h.q.ha,h.q.hK,h.q.hs,h.b0,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,h.limit,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,z0x1,d0x0,d0x1,d0x2,d1x0,d2x0,d4x0,d5x0]
       ·have gap67:H≤4*(r-e):=by
         have even:=h.q.hp
         have div:=h.hd
         have non:=h.q.hv.1
         clear * - even div non ez kwz z0x0
         omega
        rcases splitGap53 h.q.hp (by decide) (255) with d5x0|d5x0
        ·linarith only[lev,h.q.hv.1,ez,kwz,z0x0,d5x0]
        ·rcases step53 T (10) with d6x0|d6x0
         ·linarith [gap67,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.he.2,h.q.hi,h.q.hv.1,h.q.hv.2,h.q.hr,h.q.ha,h.q.hK,h.q.hs,h.b0,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,h.limit,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,uk,z0x0,z0x1,d0x1,d0x2,d1x0,d3x1,d4x0,d4x2,d5x0,d6x0]
         ·rcases splitGap53 h.modT (by decide) (2) with d7x0|d7x0
          ·linarith only[lev,um,d6x0,d7x0]
          ·linarith [gap67,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.he.2,h.q.hi,h.q.hv.1,h.q.hv.2,h.q.hr,h.q.ha,h.q.hK,h.q.hs,h.b0,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,h.limit,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,um,uk,z0x1,d0x0,d0x1,d0x2,d1x0,d5x0,d7x0]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     rcases h.neg hz with d2x0|⟨d2x0,d2x1⟩
     ·linarith only[lev,h.q.hc,h.q.hL,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,z0x0,z0x1,d0x1,d0x2,d1x0,d1x3,d1x5,ve,d2x0]
     ·linarith only[lev,h.q.hc,h.q.hL,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,kz,z0x0,z0x1,d0x1,d0x2,d1x0,d1x5,ve,d2x1]
   ·linarith only[lev,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.b0,h.pay.pos,ut,uv,uk,ez,kz,kwz,z0x0,z0x1,d0x1,d0x2]
   ·linarith only[lev,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.b0,h.cz,h.pay.pos,ut,uv,uk,ez,kz,kwz,z0x1,d0x0,d0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  have up67:0≤0*(k+i)+500000*G:=by linarith only[h.q.hK,hg,lev]
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[up67,lev,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.q.hK,h.b0,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,uv,av,cm,hg,z0x1,d0x0,d1x1]
    ·linarith only[up67,lev,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,cm,hg,z0x1,d0x0,d1x0,d1x2]
    ·linarith only[up67,lev,z0x0,d1x0]
    ·linarith only[up67,lev,z0x0,d1x0]
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[up67,lev,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,z0x0,z0x1,d0x0,d1x1]
    ·linarith only[up67,lev,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,z0x0,z0x1,d0x0,d1x2]
    ·linarith only[up67,lev,z0x0,d1x0]
    ·linarith only[up67,lev,z0x0,d1x0]
  ·rcases hf with d0x0|d0x0
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·rcases costs53 mix hp with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[up67,lev,z0x0,d2x0]
     ·linarith only[up67,lev,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,cm,hg,z0x0,z0x1,d0x0,d1x0,d2x2]
     ·linarith only[up67,lev,z0x0,d2x0]
     ·linarith only[up67,lev,z0x0,d2x0]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·linarith only[up67,lev,d1x0,d2x0]
     ·rcases costs53 mix hp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·linarith only[up67,lev,z0x0,d3x0]
      ·linarith only[up67,lev,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,z0x0,z0x1,d0x0,d1x0,d2x1,d3x2]
      ·linarith only[up67,lev,z0x0,d3x0]
      ·linarith only[up67,lev,z0x0,d3x0]
     ·rcases costs53 mix hp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·linarith only[up67,lev,z0x0,d3x0]
      ·linarith only[up67,lev,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,z0x0,z0x1,d0x0,d2x0,d2x1,d3x2]
      ·linarith only[up67,lev,z0x0,d3x0]
      ·linarith only[up67,lev,z0x0,d3x0]
     ·rcases costs53 mix hp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·linarith only[up67,lev,z0x0,d3x0]
      ·linarith only[up67,lev,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,z0x0,z0x1,d0x0,d2x0,d2x1,d3x2]
      ·linarith only[up67,lev,z0x0,d3x0]
      ·linarith only[up67,lev,z0x0,d3x0]
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·rcases costs53 mix hp with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[up67,lev,z0x0,d2x0]
     ·linarith only[up67,lev,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,z0x0,z0x1,d0x0,d1x0,d2x2]
     ·linarith only[up67,lev,z0x0,d2x0]
     ·linarith only[up67,lev,z0x0,d2x0]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·linarith only[up67,lev,d1x0,d2x0]
     ·rcases costs53 mix hp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·linarith only[up67,lev,z0x0,d3x0]
      ·linarith only[up67,lev,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,z0x0,z0x1,d0x0,d1x0,d2x1,d3x2]
      ·linarith only[up67,lev,z0x0,d3x0]
      ·linarith only[up67,lev,z0x0,d3x0]
     ·rcases costs53 mix hp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·linarith only[up67,lev,z0x0,d3x0]
      ·linarith only[up67,lev,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,z0x0,z0x1,d0x0,d2x0,d2x1,d3x2]
      ·linarith only[up67,lev,z0x0,d3x0]
      ·linarith only[up67,lev,z0x0,d3x0]
     ·rcases costs53 mix hp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·linarith only[up67,lev,z0x0,d3x0]
      ·linarith only[up67,lev,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,z0x0,z0x1,d0x0,d2x0,d2x1,d3x2]
      ·linarith only[up67,lev,z0x0,d3x0]
      ·linarith only[up67,lev,z0x0,d3x0]
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[up67,lev,z0x0,d0x0]
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[up67,lev,z0x0,d1x0]
    ·linarith only[up67,lev,z0x0,d1x1]
    ·linarith only[up67,lev,h.q.hX,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,ie,ef,gr,her,z0x0,z0x2,d0x1,d1x2]
    ·linarith only[up67,lev,d0x0,d1x0]
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[up67,lev,d0x0,d1x0]
    ·linarith only[up67,lev,d0x0,d1x1]
    ·linarith only[up67,lev,d0x0,d1x0]
    ·linarith only[up67,lev,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.cz,h.pay.pole.1,h.pay.floor,uv,av,cm,gr,her,hw,z0x2,d0x0,d1x1]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[up67,lev,z0x0,d0x0]
   ·linarith only[up67,lev,z0x0,d0x1]
   ·linarith only[up67,lev,z0x0,d0x0]
   ·linarith only[up67,lev,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.cz,h.pay.pole.1,h.pay.floor,uv,av,cm,gr,her,hw,z0x0,z0x2,d0x1]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[up67,lev,z0x0,d0x0]
   ·linarith only[up67,lev,z0x0,d0x1]
   ·linarith only[up67,lev,z0x0,d0x0]
   ·linarith only[up67,lev,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.cz,h.pay.pole.1,h.pay.floor,uv,av,cm,gr,her,hw,z0x0,z0x1,d0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  have up67:0≤0*(k+i)+500000*G:=by linarith only[h.q.hK,hg,lev]
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn2 g0x0
   simp only[TSpec62,auxSpec] at eqn2
   specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,hL,hX,wax1,d0x0,d2x0,d2x1]
      ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,wax0,wax1,d1x0,d2x1,d2x2,d2x3]
      ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,wax0,wax1,d1x0,d2x1,d2x2,d2x3]
      ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,wax0,wax1,d1x0,d2x0,d2x1,d2x2]
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hg,hk,hL,hX,wax0,wax1,d1x0,d2x1]
      ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hg,hk,wax0,wax1,d1x0,d2x1,d2x2,d2x3]
      ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hg,hk,wax0,wax1,d1x0,d2x1,d2x2,d2x3]
      ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,hg,hk,wax0,wax1,d1x0,d2x0,d2x1,d2x2]
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hg,hk,hL,hX,wax1,d0x0,d3x0,d3x1]
       ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,wax0,wax1,d2x0,d3x1,d3x2,d3x3]
       ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,wax0,wax1,d2x0,d3x1,d3x2,d3x3]
       ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,wax0,wax1,d2x0,d3x0,d3x1,d3x2]
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,hg,hk,hL,hX,wax1,d0x0,d3x0,d3x1]
       ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,hg,hk,wax0,wax1,d2x0,d3x1,d3x2,d3x3]
       ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,hg,hk,wax0,wax1,d2x0,d3x1,d3x2,d3x3]
       ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,hg,hk,wax0,wax1,d2x0,d3x0,d3x1,d3x2]
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[up67,lev,hg,d1x1,d3x0]
       ·linarith only[up67,lev,hg,d1x1,d3x0]
       ·linarith only[up67,lev,hg,d1x1,d3x0]
       ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,wax0,wax1,d1x0,d2x0,d3x1,d3x2]
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[up67,lev,hg,d1x1,d3x0]
       ·linarith only[up67,lev,hg,d1x1,d3x0]
       ·linarith only[up67,lev,hg,d1x1,d3x0]
       ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,hg,hk,wax0,wax1,d1x0,d2x0,d3x1,d3x2]
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,wax1,wax2,wax3,d0x0,d2x0,d2x1]
      ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,wax1,wax2,wax3,d0x0,d2x0,d2x3]
      ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,wax0,wax1,wax3,d1x0,d2x2,d2x3]
      ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,wax0,wax3,d1x0,d2x0,d2x1,d2x2]
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,wax1,wax2,wax3,d0x0,d2x0,d2x1]
      ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hg,hk,wax0,wax1,wax2,wax3,d1x0,d2x3]
      ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hg,hk,wax0,wax1,wax3,d1x0,d2x2,d2x3]
      ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,hg,hk,wax0,wax3,d1x0,d2x0,d2x1,d2x2]
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hg,hk,wax1,wax2,wax3,d0x0,d3x0,d3x1]
       ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hg,hk,wax1,wax2,wax3,d0x0,d3x0,d3x3]
       ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,wax0,wax1,wax3,d2x0,d3x2,d3x3]
       ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,wax0,wax3,d2x0,d3x0,d3x1,d3x2]
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,hg,hk,wax1,wax2,wax3,d0x0,d3x0,d3x1]
       ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,hg,hk,wax1,wax2,wax3,d0x0,d3x0,d3x3]
       ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,hg,hk,wax0,wax1,wax3,d2x0,d3x2,d3x3]
       ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,hg,hk,wax0,wax3,d2x0,d3x0,d3x1,d3x2]
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[up67,lev,hg,d1x1,d3x0]
       ·linarith only[up67,lev,hg,d1x1,d3x0]
       ·linarith only[up67,lev,hg,d1x1,d3x0]
       ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,wax0,wax3,d1x0,d2x0,d3x1,d3x2]
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[up67,lev,hg,d1x1,d3x0]
       ·linarith only[up67,lev,hg,d1x1,d3x0]
       ·linarith only[up67,lev,hg,d1x1,d3x0]
       ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,hg,hk,wax0,wax3,d1x0,d2x0,d3x1,d3x2]
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,wax1,wax2,wax3,d0x0,d2x0,d2x1]
      ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,wax1,wax2,wax3,d0x0,d2x0,d2x3]
      ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,wax1,wax2,wax3,d0x0,d2x0,d2x3]
      ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,wax0,wax3,d1x0,d2x0,d2x1,d2x2]
     ·rcases nearDiv53 nuq2 with d2x0|⟨d2x0,d2x1⟩
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,wax1,wax2,wax3,d0x0,d3x0,d3x1]
       ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,wax1,wax2,wax3,d0x0,d3x0,d3x3]
       ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hk,g0x0,wax1,wax2,wax3,d0x0,d2x0,d3x3]
       ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hk,g0x0,wax3,d0x0,d2x0,d3x0,d3x1,d3x2]
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[up67,lev,hg,d2x1,d3x0]
       ·linarith only[up67,lev,hg,d2x1,d3x0]
       ·linarith only[up67,lev,hg,d2x1,d3x0]
       ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hg,hk,wax0,wax3,d1x0,d2x0,d3x1,d3x2]
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hg,hk,wax1,wax2,wax3,d0x0,d3x0,d3x1]
       ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hg,hk,wax1,wax2,wax3,d0x0,d3x0,d3x3]
       ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,wax0,wax1,wax2,wax3,d2x0,d3x3]
       ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,wax0,wax3,d2x0,d3x0,d3x1,d3x2]
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,hg,hk,wax1,wax2,wax3,d0x0,d3x0,d3x1]
       ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,hg,hk,wax1,wax2,wax3,d0x0,d3x0,d3x3]
       ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,hk,g0x0,wax1,wax2,wax3,d0x0,d1x0,d3x3]
       ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,hk,g0x0,wax3,d0x0,d1x0,d3x0,d3x1,d3x2]
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[up67,lev,hg,d1x1,d3x0]
       ·linarith only[up67,lev,hg,d1x1,d3x0]
       ·linarith only[up67,lev,hg,d1x1,d3x0]
       ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,wax0,wax3,d1x0,d2x0,d3x1,d3x2]
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[up67,lev,hg,d1x1,d3x0]
       ·linarith only[up67,lev,hg,d1x1,d3x0]
       ·linarith only[up67,lev,hg,d1x1,d3x0]
       ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,hg,hk,wax0,wax3,d1x0,d2x0,d3x1,d3x2]
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,wax0,wax1,wax2,d0x0,d2x0,d2x1]
      ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,wax0,wax1,wax2,d0x0,d2x0,d2x3]
      ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,wax0,wax1,wax2,d0x0,d2x0,d2x3]
      ·linarith only[up67,lev,h.q.hc,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,ue,hg,hk,rv,lmu2,xmu2,wax2,d0x0,d2x2]
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,wax0,wax1,wax2,d0x0,d2x0,d2x1]
      ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,wax0,wax1,wax2,d0x0,d2x0,d2x3]
      ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,wax0,wax1,wax2,d0x0,d2x0,d2x3]
      ·linarith only[up67,lev,h.q.hc,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,ue,hg,hk,rv,lmu2,xmu2,wax2,d0x0,d2x2]
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,hg,hk,wax0,wax1,wax2,d0x0,d2x0,d2x1]
      ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,hg,hk,wax0,wax1,wax2,d0x0,d2x0,d2x3]
      ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,hg,hk,wax0,wax1,wax2,d0x0,d2x0,d2x3]
      ·linarith only[up67,lev,h.q.hc,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,ue,hg,hk,rv,lmu,xmu,wax2,d1x0,d2x2]
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,hg,hk,wax0,wax1,wax2,d0x0,d2x0,d2x1]
      ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,hg,hk,wax0,wax1,wax2,d0x0,d2x0,d2x3]
      ·linarith only[up67,lev,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,hg,hk,wax0,wax1,wax2,d0x0,d2x0,d2x3]
      ·linarith only[up67,lev,h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ie,hk,rv,g0x0,wax0,wax1,wax2,d2x2]
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·linarith only[up67,lev,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hs,hL,lmu2,xmu2,g0x0,y2,y,d0x0,d1x0]
    ·linarith only[up67,lev,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hk,lmu2,xmu2,xmu,g0x0,y2,y,d0x0,d1x0]
   ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
    ·rcases nu with d2x0|d2x0
     ·linarith only[up67,lev,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,cm,hk,lmu,xmu,g0x0,y2,y,d0x0,d1x0,d2x0]
     ·linarith only[up67,lev,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,cm,hk,lmu2,xmu2,g0x0,y2,y,d0x0,d1x0,d2x0]
    ·rcases nu with d2x0|d2x0
     ·linarith only[up67,lev,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,ue,cm,hk,lmu,xmu,g0x0,y2,y,d1x1,d2x0]
     ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
      ·linarith only[up67,lev,g0x0,d3x0]
      ·linarith only[up67,lev,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,ue,ie,hk,rv,xmu2,g0x0,y2,y,d1x0,d1x1,d2x0,d3x1]
      ·linarith only[up67,lev,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,ue,ie,hk,rv,xmu2,y2,y,d1x0,d1x1,d2x0,d3x0,d3x1]
      ·linarith only[up67,lev,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,ue,cm,ie,hk,rv,xmu2,y2,y,d1x0,d1x1,d2x0,d3x1]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  have up67:0≤0*(k+i)+500000*G:=by linarith only[h.q.hK,high.hi,lev]
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·have extra:=mainY g0x0
   simp only[Main,TSpec62,auxSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[up67,lev,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[up67,lev,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·rcases extra with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
    ·linarith only[up67,lev,wax0,d0x0]
    ·linarith only[up67,lev,wax0,d0x0]
    ·linarith only[up67,lev,h.q.hc,h.q.hX,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,la,hw,high.eq,wax0,wax1,wax2,d0x2]
    ·linarith only[up67,lev,wax0,d0x0]
    ·linarith only[up67,lev,wax0,d0x0]
    ·linarith only[up67,lev,wax0,d0x0]
    ·linarith only[up67,lev,wax0,d0x0]
    ·linarith only[up67,lev,wax0,d0x0]
   ·rcases extra with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
    ·linarith only[up67,lev,wax0,d0x0]
    ·linarith only[up67,lev,wax0,d0x0]
    ·linarith only[up67,lev,wax0,d0x0]
    ·linarith only[up67,lev,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,la,high.eq,wax0,wax1,d0x1]
    ·linarith only[up67,lev,wax0,d0x0]
    ·linarith only[up67,lev,wax0,d0x0]
    ·linarith only[up67,lev,wax0,d0x0]
    ·linarith only[up67,lev,wax0,d0x0]
   ·rcases extra with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
    ·linarith only[up67,lev,wax0,d0x0]
    ·linarith only[up67,lev,wax0,d0x0]
    ·linarith only[up67,lev,wax0,d0x0]
    ·linarith only[up67,lev,wax0,d0x0]
    ·linarith only[up67,lev,h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,la,high.eq,wax0,wax1,wax2,wax3,d0x3]
    ·linarith only[up67,lev,wax0,d0x0]
    ·linarith only[up67,lev,wax0,d0x0]
    ·linarith only[up67,lev,wax0,d0x0]
   ·rcases extra with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
    ·linarith only[up67,lev,wax0,d0x0]
    ·linarith only[up67,lev,wax0,d0x0]
    ·linarith only[up67,lev,wax0,d0x0]
    ·linarith only[up67,lev,wax0,d0x0]
    ·linarith only[up67,lev,wax0,d0x0]
    ·rcases step53 r (1433) with d1x0|d1x0
     ·linarith only[up67,lev,h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,ie,la,high.eq,wax0,wax1,wax2,d0x2,d1x0]
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·linarith [h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.he.2,h.q.hi,h.q.hv.1,h.q.hv.2,h.q.hr,h.q.ha,h.q.hK,h.q.hs,h.b0,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,h.limit,high.hi,high.src,high.hw,high.eq,high.w2,high.w5,h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,la,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d2x0,d3x0]
       ·linarith [h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.he.2,h.q.hi,h.q.hv.1,h.q.hv.2,h.q.hr,h.q.ha,h.q.hK,h.q.hs,h.b0,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,h.limit,high.hi,high.src,high.hw,high.eq,high.w2,high.w5,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hg,high.eq,wax0,wax1,wax2,d0x2,d2x0,d3x0,d3x1]
      ·linarith [h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.he.2,h.q.hi,h.q.hv.1,h.q.hv.2,h.q.hr,h.q.ha,h.q.hK,h.q.hs,h.b0,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,h.limit,high.hi,high.src,high.hw,high.eq,high.w2,high.w5,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,uv,hg,high.eq,wax0,wax1,wax2,d0x2,d2x1,d2x2]
    ·linarith only[up67,lev,wax0,d0x0]
    ·linarith only[up67,lev,wax0,d0x0]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·linarith only[up67,lev,d0x0,d1x0]
     ·rcases extra with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2,_⟩|⟨d2x0,d2x1⟩
      ·linarith only[up67,lev,wax0,d2x0]
      ·linarith only[up67,lev,wax0,d2x0]
      ·linarith only[up67,lev,wax0,d2x0]
      ·linarith only[up67,lev,wax0,d2x0]
      ·linarith only[up67,lev,wax0,d2x0]
      ·linarith only[up67,lev,wax0,d2x0]
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·rcases splitGap53 h.q.hp (by decide) (682) with d4x0|d4x0
        ·rcases splitGap53 h.modT (by decide) (686) with d5x0|d5x0
         ·linarith only[up67,lev,h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.cz,av,hg,lm,high.w2,wax0,wax1,wax2,d1x1,d2x2,d4x0,d5x0]
         ·linarith [h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.he.2,h.q.hi,h.q.hv.1,h.q.hv.2,h.q.hr,h.q.ha,h.q.hK,h.q.hs,h.b0,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,h.limit,high.hi,high.src,high.hw,high.eq,high.w2,high.w5,h.q.hc,h.q.hX,h.q.hv.2,h.b0,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,d2x2,d3x0,d5x0]
        ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
         ·linarith [h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.he.2,h.q.hi,h.q.hv.1,h.q.hv.2,h.q.hr,h.q.ha,h.q.hK,h.q.hs,h.b0,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,h.limit,high.hi,high.src,high.hw,high.eq,high.w2,high.w5,h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.floor,lm,high.eq,g0x0,wax0,wax1,wax2,d1x1,d2x2,d3x0,d4x0,d5x0]
         ·rcases splitGap53 h.q.hp (by decide) (683) with d6x0|d6x0
          ·linarith only[up67,lev,h.q.hc,h.q.hX,h.b0,h.cz,h.pay.floor,um,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d1x1,d2x2,d3x0,d5x2,d6x0]
          ·linarith [h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.he.2,h.q.hi,h.q.hv.1,h.q.hv.2,h.q.hr,h.q.ha,h.q.hK,h.q.hs,h.b0,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,h.limit,high.hi,high.src,high.hw,high.eq,high.w2,high.w5,h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.floor,um,high.eq,high.w5,g0x0,wax0,wax1,wax2,d1x1,d2x2,d3x0,d6x0]
       ·linarith only[up67,lev,d0x0,d3x4]
      ·linarith only[up67,lev,wax0,d2x0]
    ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
     ·linarith only[up67,lev,wax0,d1x0]
     ·linarith only[up67,lev,wax0,d1x0]
     ·linarith only[up67,lev,wax0,d1x0]
     ·linarith only[up67,lev,wax0,d1x0]
     ·linarith only[up67,lev,wax0,d1x0]
     ·linarith only[up67,lev,wax0,d1x0]
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases splitGap53 h.q.hp (by decide) (682) with d3x0|d3x0
       ·linarith only[up67,lev,h.q.hc,h.q.hX,h.q.hv.1,h.q.ha,h.b0,h.cz,ut,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x0,d0x2,d0x3,d1x2,d3x0]
       ·linarith [h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.he.2,h.q.hi,h.q.hv.1,h.q.hv.2,h.q.hr,h.q.ha,h.q.hK,h.q.hs,h.b0,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,h.limit,high.hi,high.src,high.hw,high.eq,high.w2,high.w5,h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3,d1x2,d2x0,d3x0]
      ·linarith only[up67,lev,h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x3,d1x2,d2x0,d2x1,d2x5]
     ·linarith only[up67,lev,wax0,d1x0]
    ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
     ·linarith only[up67,lev,wax0,d1x0]
     ·linarith only[up67,lev,wax0,d1x0]
     ·linarith only[up67,lev,wax0,d1x0]
     ·linarith only[up67,lev,wax0,d1x0]
     ·linarith only[up67,lev,wax0,d1x0]
     ·linarith only[up67,lev,wax0,d1x0]
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases step53 r (1365) with d3x0|d3x0
       ·linarith only[up67,lev,h.q.he.2,h.q.ha,hg,lm,d0x1,d2x0,d3x0]
       ·linarith [h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.he.2,h.q.hi,h.q.hv.1,h.q.hv.2,h.q.hr,h.q.ha,h.q.hK,h.q.hs,h.b0,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,h.limit,high.hi,high.src,high.hw,high.eq,high.w2,high.w5,h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x3,d1x2,d2x0,d3x0]
      ·linarith only[up67,lev,h.q.he.2,h.q.hi,high.w2,d0x2,d2x0,d2x1]
     ·linarith only[up67,lev,wax0,d1x0]
    ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
     ·linarith only[up67,lev,wax0,d1x0]
     ·linarith only[up67,lev,wax0,d1x0]
     ·linarith only[up67,lev,wax0,d1x0]
     ·linarith only[up67,lev,wax0,d1x0]
     ·linarith only[up67,lev,wax0,d1x0]
     ·linarith only[up67,lev,wax0,d1x0]
     ·linarith only[up67,lev,h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.b0,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3,d1x2]
     ·linarith only[up67,lev,wax0,d1x0]
    ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
     ·linarith only[up67,lev,wax0,d1x0]
     ·linarith only[up67,lev,wax0,d1x0]
     ·linarith only[up67,lev,wax0,d1x0]
     ·linarith only[up67,lev,wax0,d1x0]
     ·linarith only[up67,lev,wax0,d1x0]
     ·linarith only[up67,lev,wax0,d1x0]
     ·linarith only[up67,lev,h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.b0,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3,d1x2]
     ·linarith only[up67,lev,wax0,d1x0]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·linarith only[up67,lev,d0x0,d1x0]
      ·rcases extra with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2,_⟩|⟨d2x0,d2x1⟩
       ·linarith only[up67,lev,wax0,d2x0]
       ·linarith only[up67,lev,wax0,d2x0]
       ·linarith only[up67,lev,wax0,d2x0]
       ·linarith only[up67,lev,wax0,d2x0]
       ·linarith only[up67,lev,wax0,d2x0]
       ·linarith only[up67,lev,wax0,d2x0]
       ·linarith only[up67,lev,wax0,d2x0]
       ·linarith only[up67,lev,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.b0,h.cz,h.pay.floor,uv,av,ie,lm,high.eq,high.w2,g0x0,wax0,y7,d1x1,d2x1]
     ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
      ·linarith only[up67,lev,wax0,d1x0]
      ·linarith only[up67,lev,wax0,d1x0]
      ·linarith only[up67,lev,wax0,d1x0]
      ·linarith only[up67,lev,wax0,d1x0]
      ·linarith only[up67,lev,wax0,d1x0]
      ·linarith only[up67,lev,wax0,d1x0]
      ·linarith only[up67,lev,wax0,d1x0]
      ·linarith only[up67,lev,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.b0,h.cz,ut,av,lm,high.eq,high.w2,g0x0,wax0,y7,d0x0,d0x2,d0x3,d1x1]
     ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
      ·linarith only[up67,lev,wax0,d1x0]
      ·linarith only[up67,lev,wax0,d1x0]
      ·linarith only[up67,lev,wax0,d1x0]
      ·linarith only[up67,lev,wax0,d1x0]
      ·linarith only[up67,lev,wax0,d1x0]
      ·linarith only[up67,lev,wax0,d1x0]
      ·linarith only[up67,lev,wax0,d1x0]
      ·linarith only[up67,lev,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,ut,lm,high.eq,high.w2,high.w5,g0x0,wax0,y7,d0x0,d0x3,d1x1]
     ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
      ·linarith only[up67,lev,wax0,d1x0]
      ·linarith only[up67,lev,wax0,d1x0]
      ·linarith only[up67,lev,wax0,d1x0]
      ·linarith only[up67,lev,wax0,d1x0]
      ·linarith only[up67,lev,wax0,d1x0]
      ·linarith only[up67,lev,wax0,d1x0]
      ·linarith only[up67,lev,wax0,d1x0]
      ·linarith only[up67,lev,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.b0,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,d0x0,d0x1,d0x3,d1x1]
     ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
      ·linarith only[up67,lev,wax0,d1x0]
      ·linarith only[up67,lev,wax0,d1x0]
      ·linarith only[up67,lev,wax0,d1x0]
      ·linarith only[up67,lev,wax0,d1x0]
      ·linarith only[up67,lev,wax0,d1x0]
      ·linarith only[up67,lev,wax0,d1x0]
      ·linarith only[up67,lev,wax0,d1x0]
      ·linarith only[up67,lev,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.b0,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,d0x0,d0x1,d0x3,d1x1]
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·linarith only[up67,lev,d0x0,d1x0]
      ·rcases extra with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2,_⟩|⟨d2x0,d2x1⟩
       ·linarith only[up67,lev,ge8,d2x0]
       ·linarith only[up67,lev,ge8,d2x0]
       ·linarith only[up67,lev,ge8,d2x0]
       ·linarith only[up67,lev,ge8,d2x0]
       ·linarith only[up67,lev,ge8,d2x0]
       ·linarith only[up67,lev,ge8,d2x0]
       ·linarith only[up67,lev,ge8,d2x0]
       ·linarith only[up67,lev,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.b0,h.cz,h.pay.floor,uv,av,ie,lm,high.eq,high.w2,g0x0,wax1,ge8,d1x1,d2x1]
     ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
      ·linarith only[up67,lev,ge8,d1x0]
      ·linarith only[up67,lev,ge8,d1x0]
      ·linarith only[up67,lev,ge8,d1x0]
      ·linarith only[up67,lev,ge8,d1x0]
      ·linarith only[up67,lev,ge8,d1x0]
      ·linarith only[up67,lev,ge8,d1x0]
      ·linarith only[up67,lev,ge8,d1x0]
      ·linarith only[up67,lev,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.b0,h.cz,ut,av,lm,high.eq,high.w2,g0x0,wax1,ge8,d0x0,d0x2,d0x3,d1x1]
     ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
      ·linarith only[up67,lev,ge8,d1x0]
      ·linarith only[up67,lev,ge8,d1x0]
      ·linarith only[up67,lev,ge8,d1x0]
      ·linarith only[up67,lev,ge8,d1x0]
      ·linarith only[up67,lev,ge8,d1x0]
      ·linarith only[up67,lev,ge8,d1x0]
      ·linarith only[up67,lev,ge8,d1x0]
      ·linarith only[up67,lev,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,ut,lm,high.eq,high.w2,high.w5,g0x0,wax1,ge8,d0x0,d0x3,d1x1]
     ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
      ·linarith only[up67,lev,ge8,d1x0]
      ·linarith only[up67,lev,ge8,d1x0]
      ·linarith only[up67,lev,ge8,d1x0]
      ·linarith only[up67,lev,ge8,d1x0]
      ·linarith only[up67,lev,ge8,d1x0]
      ·linarith only[up67,lev,ge8,d1x0]
      ·linarith only[up67,lev,ge8,d1x0]
      ·linarith only[up67,lev,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.b0,h.cz,ut,ie,lm,high.eq,g0x0,wax1,ge8,d0x0,d0x1,d0x3,d1x1]
     ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
      ·linarith only[up67,lev,ge8,d1x0]
      ·linarith only[up67,lev,ge8,d1x0]
      ·linarith only[up67,lev,ge8,d1x0]
      ·linarith only[up67,lev,ge8,d1x0]
      ·linarith only[up67,lev,ge8,d1x0]
      ·linarith only[up67,lev,ge8,d1x0]
      ·linarith only[up67,lev,ge8,d1x0]
      ·linarith only[up67,lev,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.b0,h.cz,ut,ie,lm,high.eq,g0x0,wax1,ge8,d0x0,d0x1,d0x3,d1x1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[up67,lev,h.q.hL,h.q.hX,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,ie,lm,la,high.eq,high.w2,g0x0,g0x1,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[up67,lev,h.q.hL,h.q.hX,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,ie,lm,la,high.eq,high.w2,g0x0,g0x1,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[up67,lev,h.q.hL,h.q.hX,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,ie,lm,la,high.eq,high.w2,g0x0,g0x1,y,y2]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
