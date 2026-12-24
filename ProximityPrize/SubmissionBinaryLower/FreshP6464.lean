import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem freshP64_0_64 {P:ℤ} (hp0:64≤P):Rules53 .p P ⟨18195709,17632527,-16561243,4368116,9316048,-6240970,-3935572,0,991440,1858805,248957,1626068,-4128498,693025,115579,230695,495691⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:64≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,re,un,ezr,erz,kz,hz.hw,z0x1,z0x2,z0x3]
  ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,re,un,hmin,ezr,erz,kz,hz.hw,z0x1,z0x2,z0x3,z0x4]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pos,um,ut,hmin,erz,az,z0x0,z0x1,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,un,hmin,ezr,erz,az,hz.hw,z0x0,z0x1,d0x1]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.bi,h.cz,un,hmin,ezr,erz,az,hz.hw,z0x0,z0x1,d0x0,d1x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,uv,hmin,ez,ezr,z0x0,z0x1,d0x0,d1x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.limit,ut,hmin,ezr,erz,hz.hw,z0x0,z0x1,d1x0,d1x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,hmin,ezr,erz,hz.hw,z0x0,z0x1,d1x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.q.ha,h.bi,h.cz,ut,hmin,erz,hz.hw,z0x0,z0x1,d1x0,d1x2,d1x3]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 p (219) with d3x0|d3x0
      ·rcases h.neg hz with d4x0|⟨d4x0,d4x1⟩
       ·rcases step53 a (3) with d5x0|d5x0
        ·rcases step53 e (0) with d6x0|d6x0
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,h.limit,ut,hmin,z0x0,z0x1,d1x0,d1x3,d2x0,d3x0,d4x0,d6x0]
         ·linarith only[h.q.hv.1,h.limit,hmin,ez,z0x0,d1x3,d3x0,d4x0,d5x0,d6x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,ut,hmin,erz,z0x0,z0x1,d1x0,d1x3,d2x0,d5x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.limit,re,ut,hmin,z0x0,z0x1,d0x0,d1x0,d1x3,d2x0,d4x0]
      ·rcases step53 e (0) with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hr,h.bi,h.cz,h.limit,ut,hmin,erz,z0x0,z0x1,d1x0,d1x3,d2x0,d4x0]
       ·rcases splitMultiple53 h.hd (by decide) (4) with d5x0|d5x0
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.bi,h.cz,re,ut,erz,z0x0,z0x1,d1x0,d3x0,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,re,ut,erz,z0x0,z0x1,d1x0,d1x3,d2x0,d5x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,hmin,z0x0,z0x1,d1x3,d2x0,d2x1,d2x5,ve,vr,vw]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,uv,hmin,ezr,erz,z0x0,z0x1,d1x3]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.pay.floor,ut,rb,hmin,ezr,erz,az,hz.hw,z0x0,z0x1,z0x2]
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·linarith only[d0x0,d1x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,h.limit,un,uv,rb,hmin,ez,ezr,z0x0,z0x1,d0x0,d1x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.limit,ut,hmin,ezr,erz,hz.hw,z0x0,z0x1,d0x0,d1x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,hmin,ezr,erz,hz.hw,z0x0,z0x1,d1x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.q.ha,h.bi,h.cz,ut,hmin,erz,hz.hw,z0x0,z0x1,d0x0,d1x2,d1x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,uv,hmin,ez,ezr,erz,z0x0,z0x1,d1x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,uv,hmin,ezr,erz,z0x0,z0x1,d1x3]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,h.pay.floor,un,hmin,ez,ezr,az,hz.hw,z0x0,z0x1,d0x1,d0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uk,hmin,ez,kz,kwz,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.pay.pos,ut,uk,hmin,ez,kz,kwz,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uk,hmin,ez,kz,kwz,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:64≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uk,hmin,hg,z0x1,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,hg,z0x0,z0x1,d0x0]
  ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,hmin,ie,gr,her,z0x1,z0x2]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hmin,hg,z0x0,z0x1,z0x2,d0x0]
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.cz,h.pay.pos,ut,av,hmin,ef,her,z0x0,z0x1,z0x2,d0x0,d1x0]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hmin,hg,z0x0,z0x1,z0x2,d0x0,d1x0,d1x1,d1x5]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,uv,av,cm,hmin,gr,her,hw,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:64≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,hg,hs,hL,hX,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hmin,hg,hs,hL,xmu,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,hg,hk,hs,xmu,wax0,wax1,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hmin,hg,hs,wax0,wax1,wax2,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,hg,hs,wax0,wax1,wax2,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hmin,hg,hs,lmu,xmu,wax0,wax3,d0x0]
   ·linarith only[h.q.hc,h.q.hi,h.q.hs,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uk,ue,hmin,hs,rv,g0x0,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hmin,hk,hs,hL,lmu,xmu,g0x0,y,d0x0]
   ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,re,ut,ue,cm,hmin,hk,rv,lmu,xmu,g0x0,y,d0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:64≤H:=by unfold Level53 at lev;split at lev<;>omega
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
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,hmin,hg,la,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,hmin,hg,la,high.eq,wax0,wax1]
   ·rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hmin,hg,la,high.eq,wax0,wax1,wax2,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,um,hmin,hg,high.eq,wax0,wax1,wax2,wax3,d0x1,d0x2]
   ·rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hmin,hg,la,high.eq,wax0,wax1,wax2,d0x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,um,hmin,hg,high.eq,wax0,wax1,wax2,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,uv,av,hmin,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases splitMultiple53 hgap (by decide) (11) with d2x0|d2x0
       ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
        ·rcases step53 e (0) with d4x0|d4x0
         ·rcases splitMultiple53 hkpe (by decide) (17) with d5x0|d5x0
          ·linarith only[h.q.he.1,h.q.hv.1,h.q.ha,hmin,ie,lm,high.eq,g0x0,wax0,d5x0]
          ·rcases splitMultiple53 h.hd (by decide) (4) with d6x0|d6x0
           ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.bi,h.cz,h.pay.floor,ie,lm,high.eq,g0x0,wax0,y7,d0x1,d1x0,d3x0,d4x0,d5x0,d6x0]
           ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.cz,h.pay.floor,ie,high.eq,high.w5,g0x0,wax0,wax1,d0x1,d1x0,d2x0,d3x0,d6x0]
         ·rcases splitGap53 h.modT (by decide) (12) with d5x0|d5x0
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,hmin,lm,high.eq,g0x0,wax0,wax1,d0x1,d1x0,d2x0,d3x0,d4x0,d5x0]
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,h.pay.floor,hmin,lm,high.eq,g0x0,wax0,wax1,d1x0,d2x0,d3x0,d4x0,d5x0]
        ·rcases splitMultiple53 hgap (by decide) (10) with d4x0|d4x0
         ·rcases splitGap53 h.modT (by decide) (11) with d5x0|d5x0
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.bi,h.cz,um,hmin,ie,lm,high.eq,g0x0,wax0,wax1,d0x1,d1x0,d3x2,d4x0,d5x0]
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.cz,h.pay.floor,um,ie,lm,high.eq,g0x0,wax0,wax1,d1x0,d3x2,d4x0,d5x0]
         ·rcases splitMultiple53 h.hd (by decide) (4) with d5x0|d5x0
          ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,lm,high.w5,g0x0,d3x2,d4x0,d5x0]
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.cz,h.pay.floor,um,ie,high.eq,high.w5,g0x0,wax0,wax1,d0x1,d1x0,d2x0,d5x0]
       ·rcases splitMultiple53 h.hd (by decide) (4) with d3x0|d3x0
        ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,high.w5,g0x0,d2x0,d3x0]
        ·rcases splitGap53 h.modT (by decide) (15) with d4x0|d4x0
         ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,d0x1,d1x0,d3x0,d4x0,d5x0]
          ·rcases step53 w (108) with d6x0|d6x0
           ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.floor,um,hg,lm,high.eq,wax0,wax1,d0x1,d1x0,d3x0,d5x2,d6x0]
           ·rcases splitMultiple53 h.hd (by decide) (5) with d7x0|d7x0
            ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,h.pay.floor,um,ie,high.eq,high.w5,g0x0,wax0,y7,d0x1,d1x0,d6x0,d7x0]
            ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,um,ie,lm,high.eq,g0x0,wax0,wax1,d0x1,d1x0,d4x0,d5x2,d7x0]
         ·rcases splitMultiple53 hgap (by decide) (14) with d5x0|d5x0
          ·rcases splitMultiple53 h.hd (by decide) (5) with d6x0|d6x0
           ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,lm,high.eq,high.w2,g0x0,wax0,y7,d1x0,d4x0,d5x0,d6x0]
           ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.cz,h.pay.floor,um,ie,high.eq,high.w5,g0x0,wax0,wax1,d0x1,d1x0,d5x0,d6x0]
          ·rcases splitMultiple53 h.hd (by decide) (5) with d6x0|d6x0
           ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,high.w5,g0x0,d5x0,d6x0]
           ·rcases splitMultiple53 hkpe (by decide) (26) with d7x0|d7x0
            ·rcases splitGap53 h.modT (by decide) (18) with d8x0|d8x0
             ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.cz,av,ie,lm,high.eq,g0x0,wax0,wax1,d0x1,d1x0,d6x0,d7x0,d8x0]
             ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,d6x0,d7x0,d8x0]
            ·rcases splitMultiple53 h.hd (by decide) (6) with d8x0|d8x0
             ·rcases h.uCases with d9x0|⟨d9x0,d9x1,d9x2,d9x3,d9x4⟩
              ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.floor,lm,high.eq,g0x0,wax0,y7,d0x1,d1x0,d7x0,d8x0,d9x0]
              ·rcases splitMultiple53 hgre (by decide) (-1) with d10x0|d10x0
               ·rcases step53 e (0) with d11x0|d11x0
                ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.bi,h.cz,h.pay.floor,um,ie,high.eq,high.w5,g0x0,wax0,y7,d0x1,d1x0,d7x0,d8x0,d11x0]
                ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,h.pay.floor,um,high.eq,high.w5,g0x0,wax0,y7,d0x1,d1x0,d6x0,d10x0,d11x0]
               ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,lm,high.eq,d9x2,d10x0]
             ·rcases splitMultiple53 hgap (by decide) (19) with d9x0|d9x0
              ·rcases h.uCases with d10x0|⟨d10x0,d10x1,d10x2,d10x3,d10x4⟩
               ·rcases step53 e (0) with d11x0|d11x0
                ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.cz,h.pay.floor,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,d0x1,d8x0,d10x0,d11x0]
                ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,h.pay.floor,lm,high.eq,g0x0,wax0,wax1,d0x1,d1x0,d8x0,d9x0,d10x0,d11x0]
               ·rcases splitMultiple53 hrp (by decide) (-19) with d11x0|d11x0
                ·rcases splitMultiple53 h.hd (by decide) (7) with d12x0|d12x0
                 ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,lm,g0x0,d10x2,d11x0,d12x0]
                 ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.cz,h.pay.floor,um,ie,high.eq,high.w5,g0x0,wax0,wax1,d0x1,d1x0,d9x0,d12x0]
                ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.bi,h.cz,h.pay.floor,um,ie,lm,high.eq,g0x0,wax0,wax1,d0x1,d1x0,d8x0,d10x2,d11x0]
              ·rcases splitMultiple53 h.hd (by decide) (7) with d10x0|d10x0
               ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,high.w5,g0x0,d9x0,d10x0]
               ·rcases splitGap53 h.modT (by decide) (24) with d11x0|d11x0
                ·rcases h.uCases with d12x0|⟨d12x0,d12x1,d12x2,d12x3,d12x4⟩
                 ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,d0x1,d1x0,d10x0,d11x0,d12x0]
                 ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,h.pay.floor,um,ie,lm,high.eq,g0x0,wax0,wax1,d0x1,d1x0,d10x0,d12x2]
                ·rcases splitMultiple53 h.hd (by decide) (8) with d12x0|d12x0
                 ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,lm,high.eq,high.w2,g0x0,wax0,y7,d1x0,d11x0,d12x0]
                 ·rcases splitMultiple53 hkpe (by decide) (39) with d13x0|d13x0
                  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,d0x1,d12x0,d13x0]
                  ·rcases splitMultiple53 h.hd (by decide) (9) with d14x0|d14x0
                   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,ie,lm,high.eq,g0x0,wax0,y7,d0x1,d1x0,d13x0,d14x0]
                   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,d0x1,d1x0,d14x0]
      ·linarith only[d0x0,d1x4]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases splitMultiple53 hrp (by decide) (-12) with d2x0|d2x0
       ·rcases splitMultiple53 h.hd (by decide) (4) with d3x0|d3x0
        ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,g0x0,d2x0,d3x0]
        ·rcases step53 p (613) with d4x0|d4x0
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d0x2,d0x3,d3x0,d4x0]
         ·rcases splitMultiple53 h.hd (by decide) (5) with d5x0|d5x0
          ·rcases splitMultiple53 hgre (by decide) (1) with d6x0|d6x0
           ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.ha,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,y7,d0x0,d0x1,d0x3,d1x0,d3x0,d6x0]
           ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.ha,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,y7,d0x0,d1x0,d4x0,d5x0,d6x0]
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.ha,h.bi,h.cz,ut,lm,high.eq,high.w2,g0x0,wax0,wax1,d0x0,d0x2,d0x3,d1x0,d5x0]
       ·rcases step53 b (0) with d3x0|d3x0
        ·rcases step53 i (0) with d4x0|d4x0
         ·rcases splitMultiple53 hkpe (by decide) (17) with d5x0|d5x0
          ·linarith only[h.q.he.1,h.q.ha,hmin,high.eq,g0x0,wax0,d0x1,d5x0]
          ·rcases splitMultiple53 h.hd (by decide) (4) with d6x0|d6x0
           ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,ut,high.eq,g0x0,wax0,y7,d0x0,d0x2,d0x3,d1x0,d3x0,d5x0,d6x0]
           ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.cz,ut,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d0x2,d0x3,d1x0,d2x0,d3x0,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.cz,ut,hmin,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d0x3,d1x0,d2x0,d3x0,d4x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,ut,hmin,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d0x3,d1x0,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,hmin,high.eq,high.w2,g0x0,wax0,wax1,d0x3,d1x0,d1x1,d1x5]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases splitMultiple53 hgre (by decide) (1) with d2x0|d2x0
       ·rcases step53 k (69) with d3x0|d3x0
        ·linarith only[h.q.he.2,hmin,lm,high.eq,g0x0,wax0,d0x1,d1x0,d3x0]
        ·rcases splitMultiple53 h.hd (by decide) (4) with d4x0|d4x0
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,ut,high.eq,g0x0,eq7,y7,d0x0,d0x3,d1x0,d3x0,d4x0]
         ·rcases splitMultiple53 hrp (by decide) (-14) with d5x0|d5x0
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,d0x0,d0x3,d1x0,d2x0,d5x0]
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,ut,lm,high.eq,high.w5,g0x0,wax0,wax1,d0x0,d0x3,d1x0,d4x0,d5x0]
       ·linarith only[h.q.he.2,h.q.ha,lm,high.eq,high.w2,d0x1,d2x0]
      ·linarith only[h.q.he.2,h.q.hi,high.w2,d0x2,d1x0,d1x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,ut,hmin,ie,lm,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d0x3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,ut,hmin,ie,lm,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d0x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,uv,av,hmin,lm,high.eq,high.w2,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,hmin,la,high.eq,g0x0,g0x1,y,d0x0]
   ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,hmin,la,high.eq,g0x0,g0x1,y,d0x0,d0x1]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,h.pay.pos,h.pay.floor,ut,uv,av,hmin,lm,high.eq,high.w2,g0x0,g0x1,y,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,cm,hmin,la,high.eq,g0x0,y,d0x0]
   ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,av,cm,hmin,lm,la,high.eq,g0x0,y,d0x0,d0x1,d0x2]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,uv,av,cm,hmin,lm,high.eq,high.w2,g0x0,y,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,av,cm,hmin,lm,la,high.eq,high.w2,g0x1,y]
theorem freshP64_1_64 {P:ℤ} (hp0:64≤P):Rules53 .p P ⟨18177735,17638522,-16566914,4365265,9323565,-5221132,-3910248,0,984647,843738,249042,1626622,-4159674,717368,120735,241005,492294⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:64≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·linarith only[h.q.hc,h.q.hi,h.q.hr,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,kz,hz.hw,z0x1,z0x2,z0x3]
  ·linarith only[h.q.hc,h.q.hi,h.q.hr,h.bi,h.pay.pos,h.pay.pole.1,un,ue,hmin,ezr,kz,hz.hw,z0x1,z0x2,z0x3,z0x4]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pos,um,ut,hmin,erz,az,z0x0,z0x1,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,un,hmin,ezr,erz,az,hz.hw,z0x0,z0x1,d0x1]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,hmin,ezr,erz,az,hz.hw,z0x0,z0x1,d0x0,d1x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,uv,hmin,ez,ezr,z0x0,z0x1,d0x0,d1x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.limit,ut,hmin,ezr,erz,hz.hw,z0x0,z0x1,d1x0,d1x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,hmin,ezr,erz,hz.hw,z0x0,z0x1,d1x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.q.ha,h.bi,h.cz,ut,hmin,erz,hz.hw,z0x0,z0x1,d1x0,d1x2,d1x3]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 p (219) with d3x0|d3x0
      ·rcases h.neg hz with d4x0|⟨d4x0,d4x1⟩
       ·rcases step53 a (3) with d5x0|d5x0
        ·rcases step53 e (0) with d6x0|d6x0
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,h.limit,ut,hmin,z0x0,z0x1,d1x0,d1x3,d2x0,d3x0,d4x0,d6x0]
         ·linarith only[h.q.hv.1,h.limit,hmin,ez,z0x0,d1x3,d3x0,d4x0,d5x0,d6x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,ut,hmin,erz,z0x0,z0x1,d1x0,d1x3,d2x0,d5x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.limit,re,ut,hmin,z0x0,z0x1,d0x0,d1x0,d1x3,d2x0,d4x0]
      ·rcases step53 e (0) with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hr,h.bi,h.cz,h.limit,ut,hmin,erz,z0x0,z0x1,d1x0,d1x3,d2x0,d4x0]
       ·rcases splitMultiple53 h.hd (by decide) (4) with d5x0|d5x0
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,re,ut,erz,z0x0,z0x1,d1x0,d2x0,d3x0,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,re,ut,erz,z0x0,z0x1,d1x0,d1x3,d2x0,d5x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,hmin,z0x0,z0x1,d1x3,d2x0,d2x1,d2x5,ve,vr,vw]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.limit,re,ut,hmin,erz,hz.hw,z0x0,z0x1,d1x0,d1x3,d2x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,hmin,z0x0,z0x1,d1x3,d2x0,d2x1,d2x5,ve,vr,vw]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.bi,h.pay.floor,ut,rb,hmin,ezr,erz,az,hz.hw,z0x0,z0x1,z0x2]
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·linarith only[d0x0,d1x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,h.limit,un,uv,rb,hmin,ez,ezr,z0x0,z0x1,d0x0,d1x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.limit,ut,hmin,ezr,erz,hz.hw,z0x0,z0x1,d0x0,d1x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,hmin,ezr,erz,hz.hw,z0x0,z0x1,d1x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.q.ha,h.bi,h.cz,ut,hmin,erz,hz.hw,z0x0,z0x1,d0x0,d1x2,d1x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,uv,hmin,ez,ezr,erz,z0x0,z0x1,d1x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,uv,hmin,ezr,erz,z0x0,z0x1,d1x3]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,h.pay.floor,un,hmin,ez,ezr,az,hz.hw,z0x0,z0x1,d0x1,d0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uk,hmin,ez,kz,kwz,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.pay.pos,ut,uk,hmin,ez,kz,kwz,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uk,hmin,ez,kz,kwz,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:64≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uk,hmin,hg,z0x1,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,hg,z0x0,z0x1,d0x0]
  ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,hmin,ie,gr,her,z0x1,z0x2]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hmin,hg,z0x0,z0x1,z0x2,d0x0]
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.cz,h.pay.pos,ut,av,hmin,ef,her,z0x0,z0x1,z0x2,d0x0,d1x0]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hmin,hg,z0x0,z0x1,z0x2,d0x0,d1x0,d1x1,d1x5]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,uv,av,cm,hmin,gr,her,hw,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:64≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,hg,hs,hL,hX,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hmin,hg,hs,hL,xmu,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,hg,hk,hs,xmu,wax0,wax1,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hmin,hg,hs,wax0,wax1,wax2,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,hg,hs,wax0,wax1,wax2,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hmin,hg,hs,lmu,xmu,wax0,wax3,d0x0]
   ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uk,ue,hmin,hs,rv,g0x0,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hmin,hk,hs,hL,lmu,xmu,g0x0,y,d0x0]
   ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,ue,cm,hmin,hs,rv,lmu,xmu,g0x0,y,d0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:64≤H:=by unfold Level53 at lev;split at lev<;>omega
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
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,hmin,hg,la,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,hmin,hg,la,high.eq,wax0,wax1]
   ·rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hmin,hg,la,high.eq,wax0,wax1,wax2,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,um,hmin,hg,high.eq,wax0,wax1,wax2,wax3,d0x1,d0x2]
   ·rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hmin,hg,la,high.eq,wax0,wax1,wax2,d0x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,um,hmin,hg,high.eq,wax0,wax1,wax2,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,uv,av,hmin,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases splitMultiple53 hgap (by decide) (11) with d2x0|d2x0
       ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
        ·rcases step53 e (0) with d4x0|d4x0
         ·rcases splitMultiple53 hkpe (by decide) (17) with d5x0|d5x0
          ·linarith only[h.q.he.1,h.q.hv.1,h.q.ha,hmin,ie,lm,high.eq,g0x0,wax0,d5x0]
          ·rcases splitMultiple53 h.hd (by decide) (4) with d6x0|d6x0
           ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.bi,h.cz,h.pay.floor,ie,lm,high.eq,g0x0,wax0,y7,d0x1,d1x0,d3x0,d4x0,d5x0,d6x0]
           ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.cz,h.pay.floor,ie,high.eq,high.w5,g0x0,wax0,wax1,d0x1,d1x0,d2x0,d3x0,d6x0]
         ·rcases splitGap53 h.modT (by decide) (12) with d5x0|d5x0
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,hmin,lm,high.eq,g0x0,wax0,wax1,d0x1,d1x0,d2x0,d3x0,d4x0,d5x0]
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,h.pay.floor,hmin,lm,high.eq,g0x0,wax0,wax1,d1x0,d2x0,d3x0,d4x0,d5x0]
        ·rcases splitMultiple53 hgap (by decide) (10) with d4x0|d4x0
         ·rcases splitGap53 h.modT (by decide) (11) with d5x0|d5x0
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.bi,h.cz,um,hmin,ie,lm,high.eq,g0x0,wax0,wax1,d0x1,d1x0,d3x2,d4x0,d5x0]
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.cz,h.pay.floor,um,ie,lm,high.eq,g0x0,wax0,wax1,d1x0,d3x2,d4x0,d5x0]
         ·rcases splitMultiple53 h.hd (by decide) (4) with d5x0|d5x0
          ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,lm,high.w5,g0x0,d3x2,d4x0,d5x0]
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.cz,h.pay.floor,um,ie,high.eq,high.w5,g0x0,wax0,wax1,d0x1,d1x0,d2x0,d5x0]
       ·rcases splitMultiple53 h.hd (by decide) (4) with d3x0|d3x0
        ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,high.w5,g0x0,d2x0,d3x0]
        ·rcases splitGap53 h.modT (by decide) (15) with d4x0|d4x0
         ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,d0x1,d1x0,d3x0,d4x0,d5x0]
          ·rcases step53 w (108) with d6x0|d6x0
           ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.floor,um,hg,lm,high.eq,wax0,wax1,d0x1,d1x0,d3x0,d5x2,d6x0]
           ·rcases splitMultiple53 h.hd (by decide) (5) with d7x0|d7x0
            ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,h.pay.floor,um,ie,high.eq,high.w5,g0x0,wax0,y7,d0x1,d1x0,d6x0,d7x0]
            ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,um,ie,lm,high.eq,g0x0,wax0,wax1,d0x1,d1x0,d4x0,d5x2,d7x0]
         ·rcases splitMultiple53 hgap (by decide) (14) with d5x0|d5x0
          ·rcases splitMultiple53 h.hd (by decide) (5) with d6x0|d6x0
           ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,lm,high.eq,high.w2,g0x0,wax0,y7,d1x0,d4x0,d5x0,d6x0]
           ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.cz,h.pay.floor,um,ie,high.eq,high.w5,g0x0,wax0,wax1,d0x1,d1x0,d5x0,d6x0]
          ·rcases splitMultiple53 h.hd (by decide) (5) with d6x0|d6x0
           ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,high.w5,g0x0,d5x0,d6x0]
           ·rcases splitMultiple53 hkpe (by decide) (26) with d7x0|d7x0
            ·rcases splitGap53 h.modT (by decide) (18) with d8x0|d8x0
             ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.cz,av,ie,lm,high.eq,g0x0,wax0,wax1,d0x1,d1x0,d6x0,d7x0,d8x0]
             ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,d6x0,d7x0,d8x0]
            ·rcases splitMultiple53 h.hd (by decide) (6) with d8x0|d8x0
             ·rcases h.uCases with d9x0|⟨d9x0,d9x1,d9x2,d9x3,d9x4⟩
              ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.floor,lm,high.eq,g0x0,wax0,y7,d0x1,d1x0,d7x0,d8x0,d9x0]
              ·rcases splitMultiple53 hgre (by decide) (-1) with d10x0|d10x0
               ·rcases step53 e (0) with d11x0|d11x0
                ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.bi,h.cz,h.pay.floor,um,ie,high.eq,high.w5,g0x0,wax0,y7,d0x1,d1x0,d7x0,d8x0,d11x0]
                ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,h.pay.floor,um,high.eq,high.w5,g0x0,wax0,y7,d0x1,d1x0,d6x0,d10x0,d11x0]
               ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,lm,high.eq,d9x2,d10x0]
             ·rcases splitMultiple53 hgap (by decide) (19) with d9x0|d9x0
              ·rcases h.uCases with d10x0|⟨d10x0,d10x1,d10x2,d10x3,d10x4⟩
               ·rcases step53 e (0) with d11x0|d11x0
                ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.cz,h.pay.floor,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,d0x1,d8x0,d10x0,d11x0]
                ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,h.pay.floor,lm,high.eq,g0x0,wax0,wax1,d0x1,d1x0,d8x0,d9x0,d10x0,d11x0]
               ·rcases splitMultiple53 hrp (by decide) (-19) with d11x0|d11x0
                ·rcases splitMultiple53 h.hd (by decide) (7) with d12x0|d12x0
                 ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,lm,g0x0,d10x2,d11x0,d12x0]
                 ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.cz,h.pay.floor,um,ie,high.eq,high.w5,g0x0,wax0,wax1,d0x1,d1x0,d9x0,d12x0]
                ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.bi,h.cz,h.pay.floor,um,ie,lm,high.eq,g0x0,wax0,wax1,d0x1,d1x0,d8x0,d10x2,d11x0]
              ·rcases splitMultiple53 h.hd (by decide) (7) with d10x0|d10x0
               ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,high.w5,g0x0,d9x0,d10x0]
               ·rcases splitGap53 h.modT (by decide) (24) with d11x0|d11x0
                ·rcases h.uCases with d12x0|⟨d12x0,d12x1,d12x2,d12x3,d12x4⟩
                 ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,d0x1,d1x0,d10x0,d11x0,d12x0]
                 ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,h.pay.floor,um,ie,lm,high.eq,g0x0,wax0,wax1,d0x1,d1x0,d10x0,d12x2]
                ·rcases splitMultiple53 h.hd (by decide) (8) with d12x0|d12x0
                 ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,lm,high.eq,high.w2,g0x0,wax0,y7,d1x0,d11x0,d12x0]
                 ·rcases splitMultiple53 hkpe (by decide) (39) with d13x0|d13x0
                  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,d0x1,d12x0,d13x0]
                  ·rcases splitMultiple53 h.hd (by decide) (9) with d14x0|d14x0
                   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,ie,lm,high.eq,g0x0,wax0,y7,d0x1,d1x0,d13x0,d14x0]
                   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,d0x1,d1x0,d14x0]
      ·linarith only[d0x0,d1x4]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases splitMultiple53 hrp (by decide) (-12) with d2x0|d2x0
       ·rcases splitMultiple53 h.hd (by decide) (4) with d3x0|d3x0
        ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,g0x0,d2x0,d3x0]
        ·rcases step53 p (613) with d4x0|d4x0
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d0x2,d0x3,d3x0,d4x0]
         ·rcases splitMultiple53 h.hd (by decide) (5) with d5x0|d5x0
          ·rcases splitMultiple53 hgre (by decide) (1) with d6x0|d6x0
           ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.ha,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,y7,d0x0,d0x1,d0x3,d1x0,d3x0,d6x0]
           ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.ha,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,y7,d0x0,d1x0,d4x0,d5x0,d6x0]
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.ha,h.bi,h.cz,ut,lm,high.eq,high.w2,g0x0,wax0,wax1,d0x0,d0x2,d0x3,d1x0,d5x0]
       ·rcases step53 b (0) with d3x0|d3x0
        ·rcases step53 i (0) with d4x0|d4x0
         ·rcases splitMultiple53 hkpe (by decide) (17) with d5x0|d5x0
          ·linarith only[h.q.he.1,h.q.ha,hmin,high.eq,g0x0,wax0,d0x1,d5x0]
          ·rcases splitMultiple53 h.hd (by decide) (4) with d6x0|d6x0
           ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,ut,high.eq,g0x0,wax0,y7,d0x0,d0x2,d0x3,d1x0,d3x0,d5x0,d6x0]
           ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.cz,ut,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d0x2,d0x3,d1x0,d2x0,d3x0,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.cz,ut,hmin,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d0x3,d1x0,d2x0,d3x0,d4x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,ut,hmin,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d0x3,d1x0,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,hmin,high.eq,high.w2,g0x0,wax0,wax1,d0x3,d1x0,d1x1,d1x5]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases splitMultiple53 hgre (by decide) (1) with d2x0|d2x0
       ·rcases step53 k (69) with d3x0|d3x0
        ·linarith only[h.q.he.2,hmin,lm,high.eq,g0x0,wax0,d0x1,d1x0,d3x0]
        ·rcases splitMultiple53 h.hd (by decide) (4) with d4x0|d4x0
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,ut,high.eq,g0x0,eq7,y7,d0x0,d0x3,d1x0,d3x0,d4x0]
         ·rcases splitMultiple53 hrp (by decide) (-14) with d5x0|d5x0
          ·rcases splitMultiple53 h.hd (by decide) (5) with d6x0|d6x0
           ·linarith only[high.eq,g0x0,d2x0,d5x0,d6x0]
           ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,d0x0,d0x3,d1x0,d2x0,d6x0]
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,ut,lm,high.eq,high.w5,g0x0,wax0,wax1,d0x0,d0x3,d1x0,d4x0,d5x0]
       ·linarith only[h.q.he.2,h.q.ha,lm,high.eq,high.w2,d0x1,d2x0]
      ·linarith only[h.q.he.2,h.q.hi,high.w2,d0x2,d1x0,d1x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,ut,hmin,ie,lm,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d0x3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,ut,hmin,ie,lm,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d0x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,uv,av,hmin,lm,high.eq,high.w2,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,hmin,la,high.eq,g0x0,g0x1,y,d0x0]
   ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,hmin,la,high.eq,g0x0,g0x1,y,d0x0,d0x1]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,h.pay.pos,h.pay.floor,ut,uv,av,hmin,lm,high.eq,high.w2,g0x0,g0x1,y,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,cm,hmin,la,high.eq,g0x0,y,d0x0]
   ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,ut,av,cm,hmin,lm,la,high.eq,g0x0,y,d0x0,d0x1,d0x2]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,uv,av,cm,hmin,lm,high.eq,high.w2,g0x0,y,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,cm,hmin,lm,la,high.eq,high.w2,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
