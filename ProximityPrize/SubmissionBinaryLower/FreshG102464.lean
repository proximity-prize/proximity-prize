import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem freshG1024_0_64 {P:ℤ} (hp0:1024≤P):Rules53 .g P ⟨175236129,178562283,-167732601,39741740,98838880,-138580020,-27950396,0,1500000050,102810772,2521233,18873853,-53361966,1500000020,5321536,3704350,2329200⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:1024≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·linarith only[h.q.hc,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,kwz,z0x0,z0x1,z0x2,z0x3]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,hmin,az,hz.hw,z0x0,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.floor,av,hmin,ezr,erz,z0x0,z0x1,d0x1]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,av,hmin,ezr,erz,z0x0,z0x1,d0x0,d1x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.limit,h.pay.pole.1,un,hmin,ez,ezr,z0x0,z0x1,d0x0,d1x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.b0,h.cz,h.limit,h.pay.pole.1,ut,hmin,ezr,erz,hz.hw,z0x0,z0x1,d1x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.limit,h.pay.pole.1,un,hmin,ezr,erz,z0x0,z0x1,d1x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.ha,h.b0,h.cz,re,ut,ue,hmin,erz,z0x0,z0x1,d1x0,d1x2,d1x3]
    ·rcases step53 k (289) with d2x0|d2x0
     ·rcases step53 p (4059) with d3x0|d3x0
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases step53 e (0) with d5x0|d5x0
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.b0,h.cz,h.limit,ut,hmin,z0x0,z0x1,d1x0,d1x3,d2x0,d3x0,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.b0,h.cz,h.oddLimit,ut,ay,hmin,ez,z0x0,z0x1,d1x0,d1x3,d2x0,d3x0,d5x0]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        linarith only[h.q.he.1,h.q.hv.2,hmin,z0x0,d1x3,d2x0,d3x0,d4x0,d4x1,vr]
      ·rcases splitMultiple53 h.hd (by decide) (64) with d4x0|d4x0
       ·rcases step53 k (288) with d5x0|d5x0
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.limit,h.pay.pole.1,un,hmin,ez,ezr,z0x0,z0x1,d1x3,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pole.1,un,ez,ezr,z0x0,z0x1,d3x0,d4x0,d5x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,z0x1,d1x3,d2x0,d4x0]
     ·rcases splitMultiple53 h.hd (by decide) (64) with d3x0|d3x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pole.1,un,ez,ezr,z0x0,z0x1,d0x0,d1x3,d2x0,d3x0]
      ·rcases step53 k (294) with d4x0|d4x0
       ·rcases step53 p (4109) with d5x0|d5x0
        ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
         ·rcases step53 e (0) with d7x0|d7x0
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.b0,h.cz,h.limit,ut,z0x0,z0x1,d0x0,d1x0,d1x3,d3x0,d5x0,d6x0,d7x0]
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.b0,h.cz,h.oddLimit,ut,ay,ez,z0x0,z0x1,d1x0,d1x3,d3x0,d4x0,d5x0,d7x0]
         ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d6x0
          linarith only[h.q.he.1,h.q.hv.2,z0x0,d1x3,d3x0,d4x0,d5x0,d6x0,d6x1,vr]
        ·rcases splitMultiple53 h.hd (by decide) (65) with d6x0|d6x0
         ·rcases step53 k (293) with d7x0|d7x0
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,z0x1,d1x3,d3x0,d7x0]
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pole.1,un,ez,ezr,z0x0,z0x1,d5x0,d6x0,d7x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,z0x1,d1x3,d4x0,d6x0]
       ·rcases splitMultiple53 hwke (by decide) (130) with d5x0|d5x0
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pole.1,un,ue,ezr,z0x0,z0x1,d0x0,d1x3,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,z0x1,d0x0,d1x3,d5x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.limit,h.pay.pole.1,un,hmin,ez,ezr,erz,z0x0,z0x1,d1x3]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.cz,h.pay.floor,um,rb,hmin,ezr,erz,az,z0x0,z0x1]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.b0,h.cz,h.pay.floor,um,rb,hmin,ez,ezr,erz,az,hz.hw,z0x0,z0x1]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,ut,uk,hmin,ez,kz,kwz,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:1024≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.q.hK,h.b0,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,uv,av,hmin,hg,z0x1,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,hg,z0x0,z0x1,d0x0]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hmin,hg,z0x0,z0x1,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,hg,z0x0,z0x1,d0x0]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,hmin,ie,gr,her,z0x0,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pole.1,h.pay.floor,uv,av,cm,hmin,ie,her,hw,z0x0,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.b0,h.cz,h.pay.pole.1,h.pay.floor,uv,av,cm,hmin,ie,her,hw,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:1024≤H:=by unfold Level53 at lev;split at lev<;>omega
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
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,hmin,hg,hs,hL,xmu,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,hg,hs,xmu,wax0,wax1,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hmin,hg,hs,wax0,wax1,wax2,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,hg,hs,lmu,wax0,wax2,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,hmin,hg,hs,lmu,xmu,wax0,wax3,d0x0]
   ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,ue,hmin,ie,hs,rv,g0x0,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with leftCost|rightCost
   ·linarith only[h.q.hi,h.q.ha,h.q.hv.1,h.q.he.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ut,uv,cm,hmin,ie,hk,hs,hL,hX,rv,g0x0,leftCost,y]
   ·linarith only[h.q.hi,h.q.hv.1,h.q.he.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ut,uv,cm,hmin,ie,hk,hs,hL,hX,rv,g0x0,rightCost,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:1024≤H:=by unfold Level53 at lev;split at lev<;>omega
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
   ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hmin,hg,la,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hmin,hg,la,high.eq,wax0,wax1]
   ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hmin,hg,la,high.eq,wax0,wax1,wax2,wax3]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hmin,hg,la,high.eq,wax0,wax1,wax2]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·linarith only[h.q.hc,h.q.hX,h.q.hv.2,h.b0,h.cz,h.pay.floor,uv,av,hmin,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x1]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitMultiple53 hkpe (by decide) (213) with d2x0|d2x0
      ·linarith only[h.q.he.1,h.q.ha,hmin,high.eq,g0x0,wax0,d0x1,d2x0]
      ·rcases splitGap53 h.q.hp (by decide) (342) with d3x0|d3x0
       ·rcases step53 e (0) with d4x0|d4x0
        ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.b0,h.cz,ut,hg,high.eq,wax0,wax1,wax2,d0x0,d0x1,d0x3,d1x0,d2x0,d3x0,d4x0]
        ·rcases splitMultiple53 hgap (by decide) (171) with d5x0|d5x0
         ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.b0,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x2,d0x3,d1x0,d2x0,d4x0,d5x0]
         ·rcases splitMultiple53 hkpe (by decide) (214) with d6x0|d6x0
          ·linarith only[h.q.he.2,h.q.ha,high.eq,g0x0,wax0,d0x1,d5x0,d6x0]
          ·linarith only[h.q.he.2,hg,high.eq,wax0,d3x0,d5x0,d6x0]
       ·rcases splitMultiple53 hgap (by decide) (171) with d4x0|d4x0
        ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3,d1x0,d3x0,d4x0]
        ·rcases step53 p (3414) with d5x0|d5x0
         ·rcases splitMultiple53 h.hd (by decide) (64) with d6x0|d6x0
          ·linarith only[high.eq,g0x0,d3x0,d4x0,d6x0]
          ·rcases splitMultiple53 hgre (by decide) (1) with d7x0|d7x0
           ·linarith only[h.q.hc,h.q.hX,h.b0,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x2,d0x3,d1x0,d5x0,d6x0,d7x0]
           ·rcases step53 p (3413) with d8x0|d8x0
            ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,high.eq,g0x0,wax0,d0x1,d0x3,d6x0,d7x0,d8x0]
            ·rcases splitMultiple53 h.hd (by decide) (65) with d9x0|d9x0
             ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.ha,h.b0,h.cz,ut,lm,high.w2,g0x0,wax0,wax1,wax2,d0x0,d0x2,d7x0,d8x0,d9x0]
             ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,high.eq,g0x0,wax0,d0x1,d0x3,d5x0,d7x0,d9x0]
         ·rcases splitMultiple53 h.hd (by decide) (64) with d6x0|d6x0
          ·linarith only[high.eq,g0x0,d3x0,d4x0,d6x0]
          ·rcases splitMultiple53 hrp (by decide) (-174) with d7x0|d7x0
           ·rcases splitMultiple53 hkpe (by decide) (217) with d8x0|d8x0
            ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.ha,h.b0,h.cz,ut,lm,g0x0,wax0,wax1,wax2,d0x0,d0x1,d1x0,d5x0,d7x0,d8x0]
            ·rcases splitMultiple53 hrp (by decide) (-175) with d9x0|d9x0
             ·rcases splitMultiple53 hwke (by decide) (1137) with d10x0|d10x0
              ·rcases splitMultiple53 hkpe (by decide) (218) with d11x0|d11x0
               ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,g0x0,wax0,d0x1,d9x0,d11x0]
               ·rcases splitMultiple53 hgap (by decide) (175) with d12x0|d12x0
                ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.b0,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x3,d1x0,d10x0,d11x0,d12x0]
                ·linarith only[h.q.he.2,h.q.ha,high.eq,g0x0,wax0,d0x1,d10x0,d12x0]
              ·rcases splitMultiple53 h.hd (by decide) (65) with d11x0|d11x0
               ·linarith only[g0x0,wax0,d9x0,d10x0,d11x0]
               ·rcases step53 p (3494) with d12x0|d12x0
                ·rcases splitMultiple53 hgre (by decide) (0) with d13x0|d13x0
                 ·linarith only[h.q.hc,h.q.hX,h.b0,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3,d1x0,d11x0,d12x0,d13x0]
                 ·rcases step53 e (0) with d14x0|d14x0
                  ·linarith only[h.q.ha,d0x1,d13x0,d14x0]
                  ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.ha,h.b0,h.cz,ut,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x0,d0x2,d0x3,d11x0,d14x0]
                ·rcases splitMultiple53 h.hd (by decide) (66) with d13x0|d13x0
                 ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.q.ha,h.b0,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x3,d1x0,d12x0,d13x0]
                 ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.q.ha,h.b0,h.cz,ut,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x0,d0x3,d1x0,d13x0]
             ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.b0,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3,d1x0,d8x0,d9x0]
           ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3,d1x0,d6x0,d7x0]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pole.1,hmin,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x3,d1x0,d1x1,d1x5]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitMultiple53 hgre (by decide) (1) with d2x0|d2x0
      ·rcases step53 k (853) with d3x0|d3x0
       ·linarith only[h.q.he.2,hmin,lm,high.eq,g0x0,wax0,d0x1,d1x0,d3x0]
       ·rcases splitMultiple53 hwke (by decide) (1109) with d4x0|d4x0
        ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.cz,ut,hg,high.eq,wax0,wax1,wax2,d0x0,d0x3,d1x0,d3x0,d4x0]
        ·rcases splitMultiple53 h4 (by decide) (384) with d5x0|d5x0
         ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x3,d1x0,d3x0,d4x0,d5x0]
         ·rcases splitMultiple53 hrp (by decide) (-172) with d6x0|d6x0
          ·rcases splitMultiple53 hwke (by decide) (1115) with d7x0|d7x0
           ·linarith only[high.eq,g0x0,wax0,d2x0,d6x0,d7x0]
           ·rcases splitMultiple53 hkpe (by decide) (215) with d8x0|d8x0
            ·linarith only[h.q.hi,h.q.ha,lm,high.eq,g0x0,wax0,d0x1,d1x0,d7x0,d8x0]
            ·rcases splitMultiple53 hrp (by decide) (-173) with d9x0|d9x0
             ·rcases splitMultiple53 hkpe (by decide) (216) with d10x0|d10x0
              ·linarith only[h.q.ha,lm,high.eq,high.w2,g0x0,wax0,d0x1,d2x0,d9x0,d10x0]
              ·rcases splitMultiple53 hgap (by decide) (173) with d11x0|d11x0
               ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x3,d1x0,d10x0,d11x0]
               ·rcases splitMultiple53 hwke (by decide) (1128) with d12x0|d12x0
                ·linarith only[high.eq,g0x0,wax0,d2x0,d11x0,d12x0]
                ·rcases splitMultiple53 h.hd (by decide) (65) with d13x0|d13x0
                 ·linarith only[high.eq,g0x0,wax0,d11x0,d12x0,d13x0]
                 ·rcases splitMultiple53 hrp (by decide) (-177) with d14x0|d14x0
                  ·rcases splitMultiple53 hkpe (by decide) (221) with d15x0|d15x0
                   ·linarith only[h.q.ha,lm,high.eq,high.w2,g0x0,wax0,d0x1,d2x0,d14x0,d15x0]
                   ·rcases splitMultiple53 hgap (by decide) (177) with d16x0|d16x0
                    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x3,d1x0,d15x0,d16x0]
                    ·rcases splitMultiple53 hwke (by decide) (1154) with d17x0|d17x0
                     ·linarith only[high.eq,g0x0,wax0,d2x0,d16x0,d17x0]
                     ·rcases splitMultiple53 h.hd (by decide) (66) with d18x0|d18x0
                      ·linarith only[g0x0,wax0,d14x0,d17x0,d18x0]
                      ·rcases step53 k (893) with d19x0|d19x0
                       ·linarith only[h.q.he.2,lm,high.eq,g0x0,wax0,d0x1,d1x0,d18x0,d19x0]
                       ·rcases splitMultiple53 hwke (by decide) (1161) with d20x0|d20x0
                        ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.cz,ut,hg,high.eq,wax0,wax1,wax2,d0x0,d0x3,d1x0,d19x0,d20x0]
                        ·rcases splitMultiple53 h4 (by decide) (402) with d21x0|d21x0
                         ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x3,d1x0,d19x0,d20x0,d21x0]
                         ·rcases splitMultiple53 hrp (by decide) (-180) with d22x0|d22x0
                          ·rcases splitMultiple53 hwke (by decide) (1167) with d23x0|d23x0
                           ·linarith only[high.eq,g0x0,wax0,d2x0,d22x0,d23x0]
                           ·rcases splitMultiple53 hkpe (by decide) (225) with d24x0|d24x0
                            ·linarith only[h.q.hi,h.q.ha,lm,high.eq,g0x0,wax0,d0x1,d1x0,d23x0,d24x0]
                            ·rcases splitMultiple53 hgap (by decide) (180) with d25x0|d25x0
                             ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x3,d1x0,d24x0,d25x0]
                             ·rcases splitMultiple53 hkpe (by decide) (226) with d26x0|d26x0
                              ·linarith only[h.q.ha,lm,high.eq,g0x0,wax0,d0x1,d1x0,d2x0,d25x0,d26x0]
                              ·rcases splitMultiple53 hgap (by decide) (181) with d27x0|d27x0
                               ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x3,d1x0,d26x0,d27x0]
                               ·rcases splitMultiple53 hwke (by decide) (1180) with d28x0|d28x0
                                ·linarith only[high.eq,g0x0,wax0,d2x0,d27x0,d28x0]
                                ·rcases splitMultiple53 h.hd (by decide) (68) with d29x0|d29x0
                                 ·linarith only[high.eq,g0x0,wax0,d27x0,d28x0,d29x0]
                                 ·rcases splitMultiple53 hrp (by decide) (-185) with d30x0|d30x0
                                  ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x3,d1x0,d2x0,d30x0]
                                  ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x3,d1x0,d29x0,d30x0]
                          ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x3,d1x0,d21x0,d22x0]
                  ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x3,d1x0,d13x0,d14x0]
             ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x3,d1x0,d8x0,d9x0]
          ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x3,d1x0,d5x0,d6x0]
      ·linarith only[h.q.he.2,h.q.ha,lm,high.eq,high.w2,d0x1,d2x0]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,d0x2,d1x0,d1x1]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.b0,h.cz,ut,hmin,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.b0,h.cz,ut,hmin,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.b0,h.cz,h.pay.floor,uv,av,hmin,ie,lm,high.eq,high.w2,g0x0,wax0,y7,d0x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.b0,h.cz,ut,av,hmin,lm,high.eq,high.w2,g0x0,wax0,y7,d0x0,d0x2,d0x3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,ut,uv,hmin,high.eq,high.w2,high.w5,g0x0,wax0,y7,d0x0,d0x3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.b0,h.cz,ut,hmin,ie,lm,high.eq,g0x0,wax0,y7,d0x0,d0x1,d0x3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.b0,h.cz,ut,hmin,ie,lm,high.eq,g0x0,wax0,y7,d0x0,d0x1,d0x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.b0,h.cz,h.pay.pole.1,h.pay.floor,ut,av,hmin,lm,high.eq,high.w2,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hmin,lm,la,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,cm,hmin,lm,la,high.eq,high.w2,g0x0,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hmin,lm,la,high.eq,high.w2,g0x0,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
