import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false

section
set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay72PriceProofF12863x417tr4 {P:ℤ} (hp0:2048≤P):Rules53 .f P ⟨40000003000,40000003000,-39999997000,-5380379045,40000000200,-34619620755,-5380379245,0,40000000000,120,2671229928,3999714577,-16267958749,10,1226883065,3786808896,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -H ∨ 0≤4*(k-r+w):=by simpa using splitMultiple53 hb0 (by omega) (-1)
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[h.q.hc,h.q.hi,h.q.hr,h.cz,h.pay.pos,h.pay.pole.1,re,un,ezr,erz,t0,l0,x0]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,hmin,az,hz.hw,t0,d0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[d0x0,d1x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.pay.floor,av,hmin,ezr,erz,t0,d1x1]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,um,hmin,ezr,erz,az,t0,d0x0,d1x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,h.limit,ut,hmin,ez,ezr,t0,d0x0,d1x0,d1x1]
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·linarith only[d1x0,d2x0]
     ·linarith only[d1x1,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,re,ut,hmin,erz,t0,d1x0,d1x3,d2x0]
     ·rcases splitMultiple53 hwke (by decide) (426) with d3x0|d3x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.limit,ut,hmin,ez,erz,t0,d1x0,d2x0,d3x0]
      ·rcases splitMultiple53 h.hd (by decide) (128) with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.pay.floor,ut,ez,hz.hw,t0,d1x0,d2x0,d3x0,d4x0]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (344) with d5x0|d5x0
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.cz,h.limit,ut,ay,erz,hz.hw,t0,d1x0,d2x0,d4x0,d5x0]
        ·rcases step53 a (690) with d6x0|d6x0
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.oddLimit,ut,erz,t0,d1x0,d2x0,d4x0,d5x0,d6x0]
         ·rcases splitMultiple53 hwke (by decide) (430) with d7x0|d7x0
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.cz,h.limit,ut,ez,erz,t0,d1x0,d2x0,d4x0,d6x0,d7x0]
          ·rcases splitGap53 h.q.hp (by decide) (172) with d8x0|d8x0
           ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.cz,h.limit,ut,ez,erz,t0,d1x0,d2x0,d6x0,d7x0,d8x0]
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (346) with d9x0|d9x0
            ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.pay.floor,ut,ay,erz,t0,d1x0,d2x0,d8x0,d9x0]
            ·rcases splitMultiple53 hwke (by decide) (432) with d10x0|d10x0
             ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.pay.floor,ut,ya,erz,t0,d1x0,d8x0,d9x0,d10x0]
             ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.limit,h.pay.floor,ut,erz,t0,d1x0,d2x0,d10x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,hmin,t0,d1x0,d2x0,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,ut,hmin,az,hz.hw,t0,d1x0,d1x2,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,hmin,hz.hw,t0,d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,hmin,ez,erz,t0,d1x0,d2x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,h.limit,h.pay.pole.1,un,hmin,ez,ezr,t0,d0x0,d1x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,ut,hmin,ez,erz,az,t0,d1x0,d1x2,d1x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,h.limit,ut,hmin,ez,ezr,t0,d0x0,d1x0,d1x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,h.limit,ut,hmin,ez,ezr,t0,d0x0,d1x0,d1x3]
  ·have tf:4*(k-r+w)≤ -H:=by omega
   linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,h.pay.pos,ut,uv,uk,hmin,ez,kwz,tf]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,cm,hmin,ie,her,z0x0]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,un,uv,av,cm,hmin,her,hw]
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
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.cz,h.pay.pos,h.pay.pole.1,un,av,hmin,hg,hk,hs,lmu,xmu,wax0,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.cz,h.pay.pos,un,ut,uv,hmin,hg,hk,hs,lmu,xmu,wax0,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.cz,h.pay.pos,h.pay.pole.1,un,av,hmin,hg,hk,hs,xmu,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.cz,h.pay.pos,un,ut,uv,hmin,hg,hk,hs,wax0,wax1,wax2,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.cz,h.pay.pos,h.pay.pole.1,un,av,hmin,hg,hk,hs,lmu,xmu,wax0,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.cz,h.pay.pos,un,ut,uv,hmin,hg,hk,hs,lmu,xmu,wax0,d0x0]
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·linarith only[h.q.hc,h.q.hi,h.cz,h.pay.pos,re,ut,ur,ue,hmin,hk,hs,g0x0,wax0,wax1,d0x0]
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·linarith only[h.q.he.2,vr,d1x0]
     ·linarith only[h.q.hc,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,hmin,ie,hk,hs,g0x0,wax0,wax1,d0x0,d0x5,d1x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.he.2,h.q.hi,h.cz,h.pay.pos,ut,uv,ue,cm,hmin,hk,hs,hL,hX,rv,g0x0]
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
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,hg,la,hw,high.eq,wax0,wax1]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,av,hmin,hg,la,high.eq,wax0]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,av,hmin,hg,la,high.eq,wax0,wax1,wax2]
   ·rcases splitMultiple53 hkpe (by decide) (333) with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,hg,high.eq,wax0,wax1,d0x0]
    ·rcases splitMultiple53 htri (by decide) (102) with d1x0|d1x0
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,av,hg,la,high.eq,wax0,wax1,d0x0,d1x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,la,high.eq,wax0,wax1,d1x0]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·linarith only[d0x0,d1x0]
     ·rcases splitGap53 h.modT (by decide) (686) with d2x0|d2x0
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·linarith only[h.q.hc,h.q.hX,h.q.hv.2,h.cz,h.pay.floor,av,hmin,ie,lm,high.eq,g0x0,wax0,wax1,d1x1,d2x0,d3x0]
       ·linarith only[d0x0,d3x4]
      ·rcases splitMultiple53 h4 (by decide) (768) with d3x0|d3x0
       ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.cz,h.pay.floor,av,lm,high.eq,high.w2,g0x0,wax0,wax1,d2x0,d3x0]
       ·rcases splitMultiple53 hgap (by decide) (342) with d4x0|d4x0
        ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
         ·linarith only[h.q.hc,h.q.hX,h.q.hv.2,h.cz,h.pay.floor,ie,lm,high.eq,g0x0,wax0,wax1,d1x1,d2x0,d3x0,d4x0,d5x0]
         ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.cz,h.pay.floor,um,lm,high.eq,g0x0,wax0,wax1,d1x1,d2x0,d5x2]
        ·rcases splitMultiple53 hwke (by decide) (2224) with d5x0|d5x0
         ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,high.eq,g0x0,wax0,d4x0,d5x0]
         ·rcases splitMultiple53 hkpe (by decide) (428) with d6x0|d6x0
          ·linarith only[h.q.hv.1,h.q.ha,ie,lm,high.eq,g0x0,wax0,d4x0,d5x0,d6x0]
          ·rcases splitMultiple53 hgap (by decide) (343) with d7x0|d7x0
           ·rcases h.uCases with d8x0|⟨d8x0,d8x1,d8x2,d8x3,d8x4⟩
            ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.cz,h.pay.floor,lm,high.eq,high.w2,g0x0,wax0,wax1,d1x1,d6x0,d7x0,d8x0]
            ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.cz,h.pay.floor,um,lm,high.eq,g0x0,wax0,wax1,d1x1,d4x0,d8x2]
           ·rcases splitMultiple53 hkpe (by decide) (429) with d8x0|d8x0
            ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,ie,lm,high.eq,g0x0,wax0,d7x0,d8x0]
            ·rcases splitMultiple53 hgap (by decide) (344) with d9x0|d9x0
             ·rcases h.uCases with d10x0|⟨d10x0,d10x1,d10x2,d10x3,d10x4⟩
              ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.cz,h.pay.floor,lm,high.eq,high.w2,g0x0,wax0,wax1,d1x1,d8x0,d9x0,d10x0]
              ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.cz,h.pay.floor,um,lm,high.eq,g0x0,wax0,wax1,d1x1,d7x0,d10x2]
             ·rcases splitMultiple53 hwke (by decide) (2237) with d10x0|d10x0
              ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,high.eq,g0x0,wax0,d9x0,d10x0]
              ·rcases splitMultiple53 h.hd (by decide) (129) with d11x0|d11x0
               ·linarith only[high.eq,g0x0,wax0,d9x0,d10x0,d11x0]
               ·rcases splitMultiple53 hkpe (by decide) (433) with d12x0|d12x0
                ·linarith only[h.q.he.1,h.q.hv.1,h.q.ha,ie,lm,high.eq,g0x0,wax0,d11x0,d12x0]
                ·rcases splitMultiple53 hgap (by decide) (347) with d13x0|d13x0
                 ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.cz,h.pay.floor,av,lm,high.eq,g0x0,wax0,wax1,d1x1,d12x0,d13x0]
                 ·rcases splitMultiple53 hkpe (by decide) (434) with d14x0|d14x0
                  ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,ie,lm,high.eq,g0x0,wax0,d13x0,d14x0]
                  ·rcases splitMultiple53 hrp (by decide) (-349) with d15x0|d15x0
                   ·rcases splitMultiple53 hwke (by decide) (2263) with d16x0|d16x0
                    ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,g0x0,wax0,d15x0,d16x0]
                    ·rcases splitMultiple53 h.hd (by decide) (130) with d17x0|d17x0
                     ·linarith only[g0x0,wax0,d15x0,d16x0,d17x0]
                     ·rcases splitGap53 h.modT (by decide) (702) with d18x0|d18x0
                      ·linarith only[h.q.hc,h.q.hX,h.q.hv.2,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,d1x1,d17x0,d18x0]
                      ·rcases splitMultiple53 h4 (by decide) (786) with d19x0|d19x0
                       ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.cz,h.pay.floor,av,lm,high.eq,high.w2,g0x0,wax0,wax1,d18x0,d19x0]
                       ·rcases splitMultiple53 hkpe (by decide) (437) with d20x0|d20x0
                        ·linarith only[h.q.he.1,h.q.hv.1,h.q.ha,ie,lm,high.eq,g0x0,wax0,d19x0,d20x0]
                        ·rcases splitGap53 h.q.hp (by decide) (699) with d21x0|d21x0
                         ·linarith only[h.q.he.2,hg,high.eq,wax0,d19x0,d20x0,d21x0]
                         ·rcases splitMultiple53 hwke (by decide) (2276) with d22x0|d22x0
                          ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,h.pay.floor,av,ie,lm,high.eq,g0x0,wax0,wax1,d1x1,d21x0,d22x0]
                          ·rcases splitMultiple53 hkpe (by decide) (438) with d23x0|d23x0
                           ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.ha,h.cz,h.pay.floor,av,ie,high.eq,high.w2,g0x0,wax0,wax1,d18x0,d22x0,d23x0]
                           ·rcases splitMultiple53 hgap (by decide) (351) with d24x0|d24x0
                            ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.cz,h.pay.floor,av,lm,high.eq,g0x0,wax0,wax1,d1x1,d23x0,d24x0]
                            ·rcases splitMultiple53 hkpe (by decide) (439) with d25x0|d25x0
                             ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,ie,lm,high.eq,g0x0,wax0,d24x0,d25x0]
                             ·rcases splitMultiple53 hgap (by decide) (352) with d26x0|d26x0
                              ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.cz,h.pay.floor,av,lm,high.eq,g0x0,wax0,wax1,d1x1,d25x0,d26x0]
                              ·rcases splitMultiple53 hwke (by decide) (2289) with d27x0|d27x0
                               ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,high.eq,g0x0,wax0,d26x0,d27x0]
                               ·rcases splitMultiple53 h.hd (by decide) (132) with d28x0|d28x0
                                ·linarith only[high.eq,g0x0,wax0,d26x0,d27x0,d28x0]
                                ·rcases splitMultiple53 hgap (by decide) (355) with d29x0|d29x0
                                 ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,h.pay.floor,av,ie,lm,high.eq,g0x0,wax0,wax1,d1x1,d28x0,d29x0]
                                 ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.cz,h.pay.floor,av,lm,high.eq,high.w2,g0x0,wax0,wax1,d1x1,d29x0]
                   ·rcases h.uCases with d16x0|⟨d16x0,d16x1,d16x2,d16x3,d16x4⟩
                    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.cz,h.pay.floor,lm,high.eq,high.w2,g0x0,wax0,wax1,d1x1,d14x0,d15x0,d16x0]
                    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.cz,h.pay.floor,um,lm,high.eq,g0x0,wax0,wax1,d1x1,d13x0,d16x2]
    ·rcases step53 p (6773) with d1x0|d1x0
     ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,ut,hmin,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d0x2,d0x3,d1x0]
     ·rcases splitMultiple53 h.hd (by decide) (128) with d2x0|d2x0
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·rcases step53 i (0) with d4x0|d4x0
        ·linarith only[h.q.hc,h.q.hX,h.q.ha,h.cz,ut,hmin,lm,high.eq,g0x0,wax0,wax1,d0x0,d0x2,d0x3,d3x0,d4x0]
        ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.cz,ut,high.eq,high.w2,g0x0,wax0,wax1,d0x0,d1x0,d2x0,d4x0]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.cz,h.pay.pole.1,hmin,high.eq,high.w2,g0x0,wax0,wax1,d0x3,d3x0,d3x1,d3x5]
      ·rcases splitMultiple53 hkpe (by decide) (430) with d3x0|d3x0
       ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.ha,h.cz,ut,ie,high.eq,high.w2,g0x0,wax0,wax1,d0x0,d0x3,d2x0,d3x0]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.cz,ut,high.eq,high.w2,g0x0,wax0,wax1,d0x0,d0x2,d0x3,d3x0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.highCash64 high with ⟨d2x0,d2x1⟩|d2x0|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
      ·linarith only[d0x0,d2x0]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.cz,ut,hmin,lm,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d0x3,d1x0,d2x0]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.cz,ut,hmin,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d1x0,d2x1,d2x2,d2x3]
      ·rcases step53 i (0) with d3x0|d3x0
       ·rcases splitMultiple53 hkpe (by decide) (582) with d4x0|d4x0
        ·rcases step53 p (2770) with d5x0|d5x0
         ·linarith only[h.q.hc,h.q.hX,h.cz,ut,hmin,high.eq,high.w5,g0x0,wax0,wax1,d0x0,d1x0,d2x3,d3x0,d4x0,d5x0]
         ·rcases step53 k (1768) with d6x0|d6x0
          ·rcases splitMultiple53 hkpe (by decide) (580) with d7x0|d7x0
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (274) with d8x0|d8x0
            ·rcases splitMultiple53 hgap (by decide) (189) with d9x0|d9x0
             ·linarith only[h.q.hi,ay,hmin,wax0,d0x1,d1x0,d6x0,d8x0,d9x0]
             ·rcases step53 p (2848) with d10x0|d10x0
              ·rcases splitMultiple53 hwke (by decide) (2370) with d11x0|d11x0
               ·linarith only[h.q.he.2,high.eq,high.w5,g0x0,wax0,d1x0,d2x3,d3x0,d9x0,d10x0,d11x0]
               ·linarith only[high.eq,high.w5,g0x0,wax0,d1x0,d2x3,d3x0,d6x0,d9x0,d10x0,d11x0]
              ·rcases step53 a (546) with d11x0|d11x0
               ·rcases splitMultiple53 htri (by decide) (454) with d12x0|d12x0
                ·rcases splitMultiple53 hgap (by decide) (190) with d13x0|d13x0
                 ·linarith only[h.q.hi,hmin,hg,high.eq,d0x1,d1x0,d12x0,d13x0]
                 ·rcases step53 p (2874) with d14x0|d14x0
                  ·rcases splitMultiple53 hwke (by decide) (2369) with d15x0|d15x0
                   ·linarith only[h.q.he.2,high.eq,high.w5,g0x0,wax0,d1x0,d2x3,d3x0,d13x0,d14x0,d15x0]
                   ·rcases splitMultiple53 hgre (by decide) (-452) with d16x0|d16x0
                    ·linarith only[high.eq,high.w5,g0x0,wax0,d0x1,d1x0,d3x0,d6x0,d13x0,d16x0]
                    ·linarith only[h.q.he.2,high.eq,high.w5,g0x0,wax0,d1x0,d2x3,d3x0,d14x0,d15x0,d16x0]
                  ·rcases splitMultiple53 htri (by decide) (451) with d15x0|d15x0
                   ·rcases splitMultiple53 hrp (by decide) (-192) with d16x0|d16x0
                    ·rcases step53 p (2900) with d17x0|d17x0
                     ·rcases splitMultiple53 hwke (by decide) (2368) with d18x0|d18x0
                      ·linarith only[h.q.he.2,high.eq,high.w5,g0x0,wax0,d1x0,d2x3,d3x0,d16x0,d17x0,d18x0]
                      ·rcases splitMultiple53 hgre (by decide) (-449) with d19x0|d19x0
                       ·linarith only[high.eq,high.w5,g0x0,wax0,d1x0,d2x3,d3x0,d6x0,d16x0,d17x0,d19x0]
                       ·linarith only[h.q.he.2,high.eq,high.w5,g0x0,wax0,d1x0,d2x3,d3x0,d17x0,d18x0,d19x0]
                     ·rcases step53 k (1766) with d18x0|d18x0
                      ·rcases splitMultiple53 hkpe (by decide) (575) with d19x0|d19x0
                       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (265) with d20x0|d20x0
                        ·rcases splitMultiple53 hkpe (by decide) (574) with d21x0|d21x0
                         ·rcases step53 p (2978) with d22x0|d22x0
                          ·linarith only[h.q.hc,h.q.hX,h.cz,ut,hmin,high.eq,high.w5,g0x0,wax0,wax1,d0x0,d1x0,d2x3,d3x0,d21x0,d22x0]
                          ·rcases step53 a (528) with d23x0|d23x0
                           ·rcases splitMultiple53 htri (by decide) (439) with d24x0|d24x0
                            ·rcases splitMultiple53 hkpe (by decide) (573) with d25x0|d25x0
                             ·rcases step53 p (3004) with d26x0|d26x0
                              ·linarith only[h.q.hc,h.q.hX,h.cz,ut,hmin,high.eq,high.w5,g0x0,wax0,wax1,d0x0,d1x0,d2x3,d3x0,d25x0,d26x0]
                              ·rcases splitMultiple53 htri (by decide) (436) with d27x0|d27x0
                               ·rcases splitMultiple53 hrp (by decide) (-197) with d28x0|d28x0
                                ·rcases step53 p (3030) with d29x0|d29x0
                                 ·rcases splitMultiple53 hwke (by decide) (2363) with d30x0|d30x0
                                  ·linarith only[h.q.he.2,high.eq,high.w5,g0x0,wax0,d1x0,d2x3,d3x0,d28x0,d29x0,d30x0]
                                  ·rcases splitMultiple53 hgre (by decide) (-434) with d31x0|d31x0
                                   ·linarith only[high.eq,high.w5,g0x0,wax0,d1x0,d2x3,d3x0,d18x0,d28x0,d29x0,d31x0]
                                   ·linarith only[h.q.he.2,high.eq,high.w5,g0x0,wax0,d1x0,d2x3,d3x0,d29x0,d30x0,d31x0]
                                 ·rcases step53 k (1764) with d30x0|d30x0
                                  ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.cz,ut,hmin,high.eq,high.w5,g0x0,wax0,wax1,d0x0,d1x0,d2x3,d3x0,d30x0]
                                  ·rcases splitMultiple53 hwke (by decide) (2363) with d31x0|d31x0
                                   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.cz,ut,high.eq,high.w5,g0x0,wax0,wax1,d0x0,d1x0,d2x3,d3x0,d30x0,d31x0]
                                   ·rcases splitGap53 h.q.hp (by decide) (827) with d32x0|d32x0
                                    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.cz,ut,high.eq,high.w5,g0x0,wax0,wax1,d0x0,d1x0,d2x3,d3x0,d31x0,d32x0]
                                    ·linarith only[high.w5,g0x0,wax0,d0x1,d1x0,d3x0,d18x0,d28x0,d32x0]
                                ·linarith only[h.q.hi,hmin,hg,d0x1,d1x0,d27x0,d28x0]
                               ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.cz,ut,high.eq,high.w5,g0x0,wax0,wax1,d0x0,d1x0,d2x3,d25x0,d26x0,d27x0]
                             ·linarith only[h.q.he.2,high.eq,high.w5,d3x0,d18x0,d24x0,d25x0]
                            ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.cz,ut,hmin,high.eq,g0x0,wax0,wax1,d0x0,d1x0,d2x3,d23x0,d24x0]
                           ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.cz,ut,hmin,high.eq,high.w5,g0x0,wax0,wax1,d0x0,d1x0,d21x0,d22x0,d23x0]
                         ·linarith only[h.q.he.2,ay,d18x0,d20x0,d21x0]
                        ·rcases step53 p (2952) with d21x0|d21x0
                         ·linarith only[h.q.hc,h.q.hX,h.cz,ut,hmin,high.eq,high.w5,g0x0,wax0,wax1,d0x0,d1x0,d2x3,d3x0,d19x0,d21x0]
                         ·rcases step53 k (1765) with d22x0|d22x0
                          ·linarith only[ya,hmin,high.eq,high.w5,g0x0,wax0,d0x1,d1x0,d3x0,d20x0,d22x0]
                          ·rcases splitMultiple53 h.hd (by decide) (128) with d23x0|d23x0
                           ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.cz,ut,high.eq,g0x0,wax0,wax1,d0x0,d1x0,d2x3,d19x0,d22x0,d23x0]
                           ·linarith only[ya,ie,high.eq,high.w5,g0x0,wax0,d0x1,d3x0,d18x0,d20x0,d23x0]
                       ·linarith only[hmin,high.eq,high.w5,g0x0,wax0,d0x1,d1x0,d3x0,d18x0,d19x0]
                      ·rcases splitMultiple53 hwke (by decide) (2368) with d19x0|d19x0
                       ·rcases splitMultiple53 h4 (by decide) (768) with d20x0|d20x0
                        ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.cz,ut,hg,high.eq,wax0,wax1,d0x0,d1x0,d2x3,d18x0,d19x0,d20x0]
                        ·rcases splitMultiple53 hgre (by decide) (-440) with d21x0|d21x0
                         ·linarith only[hg,high.eq,wax0,d19x0,d20x0,d21x0]
                         ·rcases splitMultiple53 hrp (by decide) (-196) with d22x0|d22x0
                          ·rcases splitMultiple53 htri (by decide) (438) with d23x0|d23x0
                           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (262) with d24x0|d24x0
                            ·rcases splitMultiple53 hgap (by decide) (196) with d25x0|d25x0
                             ·linarith only[h.q.hi,ay,d0x1,d1x0,d6x0,d20x0,d24x0,d25x0]
                             ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.cz,ut,high.eq,high.w5,g0x0,wax0,wax1,d0x0,d1x0,d2x3,d3x0,d18x0,d25x0]
                            ·rcases splitMultiple53 h.hd (by decide) (128) with d25x0|d25x0
                             ·linarith only[wax0,d20x0,d25x0]
                             ·linarith only[h.q.he.2,ya,hg,high.eq,high.w5,wax0,d3x0,d19x0,d24x0,d25x0]
                           ·linarith only[h.q.he.2,g0x0,wax0,d19x0,d22x0,d23x0]
                          ·linarith only[hg,high.eq,wax0,d20x0,d21x0,d22x0]
                       ·rcases splitGap53 h.q.hp (by decide) (832) with d20x0|d20x0
                        ·rcases splitMultiple53 h4 (by decide) (768) with d21x0|d21x0
                         ·linarith only[d19x0,d20x0,d21x0]
                         ·linarith only[h.q.hc,h.q.hX,h.cz,ut,high.eq,high.w5,g0x0,wax0,wax1,d0x0,d1x0,d2x3,d3x0,d6x0,d19x0,d21x0]
                        ·linarith only[high.w5,g0x0,wax0,d0x1,d1x0,d3x0,d6x0,d16x0,d20x0]
                    ·linarith only[h.q.hi,hmin,hg,d0x1,d1x0,d15x0,d16x0]
                   ·rcases splitMultiple53 h.hd (by decide) (128) with d16x0|d16x0
                    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.cz,ut,high.w5,g0x0,wax0,wax1,d0x0,d1x0,d14x0,d15x0,d16x0]
                    ·linarith only[ie,high.w5,g0x0,wax0,d0x1,d3x0,d6x0,d15x0,d16x0]
                ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.cz,ut,hmin,high.eq,g0x0,wax0,wax1,d0x0,d1x0,d2x3,d11x0,d12x0]
               ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.cz,ut,high.eq,high.w5,g0x0,wax0,wax1,d0x0,d1x0,d6x0,d10x0,d11x0]
            ·rcases step53 p (2822) with d9x0|d9x0
             ·linarith only[h.q.hc,h.q.hX,h.cz,ut,hmin,high.eq,high.w5,g0x0,wax0,wax1,d0x0,d1x0,d2x3,d3x0,d7x0,d9x0]
             ·rcases step53 k (1767) with d10x0|d10x0
              ·linarith only[ya,hmin,high.eq,high.w5,g0x0,wax0,d0x1,d1x0,d3x0,d8x0,d10x0]
              ·rcases splitMultiple53 h.hd (by decide) (128) with d11x0|d11x0
               ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.cz,ut,high.eq,g0x0,wax0,wax1,d0x0,d1x0,d2x3,d7x0,d10x0,d11x0]
               ·linarith only[ya,ie,high.eq,high.w5,g0x0,wax0,d0x1,d3x0,d6x0,d8x0,d11x0]
           ·linarith only[hmin,high.eq,high.w5,g0x0,wax0,d0x1,d1x0,d3x0,d6x0,d7x0]
          ·rcases splitMultiple53 hwke (by decide) (2373) with d7x0|d7x0
           ·rcases splitMultiple53 h4 (by decide) (768) with d8x0|d8x0
            ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.cz,ut,hg,high.eq,wax0,wax1,d0x0,d1x0,d2x3,d6x0,d7x0,d8x0]
            ·rcases splitMultiple53 hgre (by decide) (-455) with d9x0|d9x0
             ·linarith only[hg,high.eq,wax0,d7x0,d8x0,d9x0]
             ·rcases splitMultiple53 hkpe (by decide) (579) with d10x0|d10x0
              ·rcases splitMultiple53 htri (by decide) (453) with d11x0|d11x0
               ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (271) with d12x0|d12x0
                ·rcases splitMultiple53 hgap (by decide) (191) with d13x0|d13x0
                 ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.cz,ut,ay,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d1x0,d2x3,d8x0,d12x0,d13x0]
                 ·rcases splitMultiple53 htri (by decide) (450) with d14x0|d14x0
                  ·rcases splitMultiple53 h.hd (by decide) (128) with d15x0|d15x0
                   ·linarith only[wax0,d8x0,d15x0]
                   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.cz,ut,high.eq,high.w5,g0x0,wax0,wax1,d0x0,d1x0,d2x3,d3x0,d7x0,d15x0]
                  ·rcases splitMultiple53 hkpe (by decide) (578) with d15x0|d15x0
                   ·linarith only[high.eq,g0x0,wax0,d7x0,d13x0,d14x0,d15x0]
                   ·linarith only[h.q.he.2,hg,high.eq,wax0,d7x0,d13x0,d15x0]
                ·rcases splitMultiple53 h.hd (by decide) (128) with d13x0|d13x0
                 ·linarith only[wax0,d8x0,d13x0]
                 ·linarith only[h.q.he.2,ya,hg,high.eq,high.w5,wax0,d3x0,d7x0,d12x0,d13x0]
               ·linarith only[h.q.hc,h.q.hX,h.cz,ut,high.eq,high.w5,g0x0,wax0,wax1,d0x0,d1x0,d2x3,d3x0,d8x0,d10x0,d11x0]
              ·linarith only[h.q.he.2,hg,high.eq,wax0,d7x0,d9x0,d10x0]
           ·rcases splitMultiple53 hrp (by decide) (-188) with d8x0|d8x0
            ·rcases splitMultiple53 hkpe (by decide) (581) with d9x0|d9x0
             ·rcases splitMultiple53 htri (by decide) (459) with d10x0|d10x0
              ·rcases splitMultiple53 h.hd (by decide) (128) with d11x0|d11x0
               ·linarith only[h.q.hi,g0x0,wax0,d0x1,d1x0,d7x0,d10x0,d11x0]
               ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (270) with d12x0|d12x0
                ·rcases splitMultiple53 htri (by decide) (450) with d13x0|d13x0
                 ·rcases splitMultiple53 hkpe (by decide) (580) with d14x0|d14x0
                  ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.cz,ut,high.eq,high.w5,g0x0,wax0,wax1,d0x0,d1x0,d2x3,d3x0,d11x0,d14x0]
                  ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.cz,ut,high.eq,high.w5,g0x0,wax0,wax1,d0x0,d1x0,d2x3,d3x0,d13x0,d14x0]
                 ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.cz,ut,ay,high.eq,g0x0,wax0,wax1,d0x0,d1x0,d2x3,d11x0,d12x0,d13x0]
                ·linarith only[h.q.hc,h.q.hX,h.cz,ut,ya,high.eq,high.w5,g0x0,wax0,wax1,d0x0,d1x0,d2x3,d3x0,d9x0,d11x0,d12x0]
              ·linarith only[h.q.hc,h.q.hX,h.cz,ut,high.eq,high.w5,g0x0,wax0,wax1,d0x0,d1x0,d2x3,d3x0,d7x0,d9x0,d10x0]
             ·rcases splitMultiple53 htri (by decide) (462) with d10x0|d10x0
              ·rcases splitGap53 h.q.hp (by decide) (837) with d11x0|d11x0
               ·linarith only[h.q.he.2,hg,high.eq,wax0,d9x0,d10x0,d11x0]
               ·rcases step53 p (2840) with d12x0|d12x0
                ·rcases splitMultiple53 h.hd (by decide) (128) with d13x0|d13x0
                 ·linarith only[g0x0,d8x0,d11x0,d13x0]
                 ·linarith only[high.eq,high.w5,g0x0,wax0,d0x1,d1x0,d2x3,d3x0,d4x0,d12x0,d13x0]
                ·rcases splitMultiple53 h.hd (by decide) (128) with d13x0|d13x0
                 ·linarith only[g0x0,d8x0,d11x0,d13x0]
                 ·rcases step53 p (2910) with d14x0|d14x0
                  ·linarith only[h.q.hc,h.q.hX,h.cz,ut,high.eq,high.w5,g0x0,wax0,wax1,d0x0,d1x0,d2x3,d3x0,d4x0,d13x0,d14x0]
                  ·rcases splitMultiple53 h.hd (by decide) (129) with d15x0|d15x0
                   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.cz,ut,high.eq,high.w5,g0x0,wax0,wax1,d0x0,d1x0,d9x0,d14x0,d15x0]
                   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.cz,ut,high.eq,high.w5,g0x0,wax0,wax1,d0x0,d1x0,d2x3,d3x0,d4x0,d15x0]
              ·linarith only[h.q.hi,high.eq,g0x0,wax0,d0x1,d1x0,d4x0,d8x0,d10x0]
            ·linarith only[h.q.hc,h.q.hX,h.cz,ut,high.eq,high.w5,g0x0,wax0,wax1,d0x0,d1x0,d2x3,d3x0,d4x0,d7x0,d8x0]
        ·rcases splitMultiple53 hgre (by decide) (-465) with d5x0|d5x0
         ·rcases splitMultiple53 hkpe (by decide) (583) with d6x0|d6x0
          ·linarith only[h.q.hc,h.q.hX,h.cz,h.pay.floor,ut,high.eq,high.w5,g0x0,wax0,wax1,d0x0,d1x0,d2x3,d3x0,d5x0,d6x0]
          ·rcases splitMultiple53 htri (by decide) (466) with d7x0|d7x0
           ·rcases splitMultiple53 hgap (by decide) (187) with d8x0|d8x0
            ·linarith only[h.q.he.2,hg,high.eq,wax0,d6x0,d7x0,d8x0]
            ·rcases splitMultiple53 hwke (by decide) (2384) with d9x0|d9x0
             ·linarith only[high.eq,g0x0,wax0,d5x0,d8x0,d9x0]
             ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (279) with d10x0|d10x0
              ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.cz,ut,ay,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d1x0,d2x3,d5x0,d9x0,d10x0]
              ·linarith only[h.q.he.2,ya,high.eq,high.w5,d3x0,d7x0,d10x0]
           ·rcases splitMultiple53 hkpe (by decide) (584) with d8x0|d8x0
            ·linarith only[h.q.hc,h.q.hX,h.cz,h.pay.floor,ut,high.eq,high.w5,g0x0,wax0,wax1,d0x0,d1x0,d2x3,d3x0,d7x0,d8x0]
            ·rcases splitMultiple53 hgap (by decide) (187) with d9x0|d9x0
             ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.cz,h.pay.floor,ut,high.eq,high.w5,g0x0,wax0,wax1,d0x0,d1x0,d3x0,d8x0,d9x0]
             ·rcases splitMultiple53 hkpe (by decide) (585) with d10x0|d10x0
              ·linarith only[h.q.hi,high.eq,g0x0,wax0,d0x1,d1x0,d7x0,d9x0,d10x0]
              ·rcases splitMultiple53 hgre (by decide) (-467) with d11x0|d11x0
               ·rcases splitMultiple53 hwke (by decide) (2389) with d12x0|d12x0
                ·linarith only[high.eq,g0x0,wax0,d9x0,d11x0,d12x0]
                ·rcases splitMultiple53 hkpe (by decide) (586) with d13x0|d13x0
                 ·linarith only[h.q.hi,high.eq,g0x0,wax0,d0x1,d1x0,d11x0,d12x0,d13x0]
                 ·rcases splitMultiple53 h.hd (by decide) (129) with d14x0|d14x0
                  ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.cz,h.pay.floor,ut,high.eq,high.w5,g0x0,wax0,wax1,d0x0,d1x0,d3x0,d13x0,d14x0]
                  ·rcases splitMultiple53 hrp (by decide) (-190) with d15x0|d15x0
                   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (282) with d16x0|d16x0
                    ·rcases splitMultiple53 hgre (by decide) (-470) with d17x0|d17x0
                     ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.cz,ut,ay,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d1x0,d2x3,d15x0,d16x0,d17x0]
                     ·rcases splitMultiple53 hgap (by decide) (190) with d18x0|d18x0
                      ·linarith only[hg,high.eq,d14x0,d17x0,d18x0]
                      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (280) with d19x0|d19x0
                       ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.cz,ut,ay,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d1x0,d2x3,d11x0,d18x0,d19x0]
                       ·rcases step53 p (2842) with d20x0|d20x0
                        ·rcases splitMultiple53 hwke (by decide) (2409) with d21x0|d21x0
                         ·linarith only[h.q.he.2,high.eq,high.w5,g0x0,wax0,d1x0,d2x3,d3x0,d18x0,d20x0,d21x0]
                         ·rcases splitMultiple53 htri (by decide) (468) with d22x0|d22x0
                          ·linarith only[h.q.he.2,high.eq,high.w5,g0x0,wax0,d1x0,d2x3,d3x0,d20x0,d21x0,d22x0]
                          ·rcases splitMultiple53 hwke (by decide) (2411) with d23x0|d23x0
                           ·linarith only[h.q.he.2,high.eq,g0x0,wax0,d18x0,d22x0,d23x0]
                           ·rcases splitMultiple53 h.hd (by decide) (130) with d24x0|d24x0
                            ·linarith only[high.eq,g0x0,wax0,d18x0,d23x0,d24x0]
                            ·linarith only[h.q.he.2,ay,high.eq,high.w5,g0x0,wax0,d1x0,d2x3,d3x0,d16x0,d20x0,d24x0]
                        ·rcases splitMultiple53 h.hd (by decide) (130) with d21x0|d21x0
                         ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.cz,ut,high.eq,high.w5,g0x0,wax0,wax1,d0x0,d1x0,d2x3,d11x0,d20x0,d21x0]
                         ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.cz,ut,high.eq,high.w5,g0x0,wax0,wax1,d0x0,d1x0,d2x3,d3x0,d17x0,d21x0]
                    ·rcases splitMultiple53 hwke (by decide) (2410) with d17x0|d17x0
                     ·linarith only[h.q.he.2,ya,high.eq,high.w5,g0x0,wax0,d3x0,d15x0,d16x0,d17x0]
                     ·rcases splitMultiple53 hgre (by decide) (-471) with d18x0|d18x0
                      ·rcases splitMultiple53 hwke (by decide) (2412) with d19x0|d19x0
                       ·linarith only[high.eq,g0x0,wax0,d15x0,d18x0,d19x0]
                       ·rcases splitMultiple53 h.hd (by decide) (130) with d20x0|d20x0
                        ·linarith only[g0x0,wax0,d15x0,d19x0,d20x0]
                        ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.cz,h.pay.floor,ut,high.eq,high.w5,g0x0,wax0,wax1,d0x0,d1x0,d2x3,d3x0,d20x0]
                      ·linarith only[h.q.he.2,ya,high.eq,high.w5,d3x0,d16x0,d18x0]
                   ·linarith only[h.q.hc,h.q.hX,h.cz,h.pay.floor,ut,high.eq,high.w5,g0x0,wax0,wax1,d0x0,d0x1,d1x0,d3x0,d14x0,d15x0]
               ·rcases splitMultiple53 hgap (by decide) (188) with d12x0|d12x0
                ·linarith only[h.q.he.2,hg,high.eq,wax0,d10x0,d11x0,d12x0]
                ·rcases splitMultiple53 hwke (by decide) (2393) with d13x0|d13x0
                 ·linarith only[h.q.he.2,high.eq,g0x0,wax0,d7x0,d12x0,d13x0]
                 ·rcases splitMultiple53 h.hd (by decide) (129) with d14x0|d14x0
                  ·linarith only[high.eq,g0x0,wax0,d11x0,d13x0,d14x0]
                  ·rcases splitMultiple53 hkpe (by decide) (589) with d15x0|d15x0
                   ·linarith only[high.eq,g0x0,wax0,d7x0,d11x0,d14x0,d15x0]
                   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.cz,ut,high.eq,high.w5,g0x0,wax0,wax1,d0x0,d1x0,d2x3,d3x0,d11x0,d15x0]
         ·rcases splitGap53 h.q.hp (by decide) (838) with d6x0|d6x0
          ·linarith only[h.q.he.2,hg,high.eq,wax0,d4x0,d5x0,d6x0]
          ·rcases splitMultiple53 hgap (by decide) (187) with d7x0|d7x0
           ·linarith only[d5x0,d6x0,d7x0]
           ·rcases splitMultiple53 hwke (by decide) (2379) with d8x0|d8x0
            ·linarith only[high.eq,g0x0,wax0,d6x0,d7x0,d8x0]
            ·rcases splitMultiple53 hkpe (by decide) (583) with d9x0|d9x0
             ·rcases step53 p (2814) with d10x0|d10x0
              ·rcases splitMultiple53 h.hd (by decide) (128) with d11x0|d11x0
               ·linarith only[high.eq,g0x0,wax0,d7x0,d8x0,d11x0]
               ·linarith only[high.eq,high.w5,g0x0,wax0,d0x1,d1x0,d2x3,d3x0,d9x0,d10x0,d11x0]
              ·rcases splitMultiple53 h.hd (by decide) (128) with d11x0|d11x0
               ·linarith only[high.eq,g0x0,wax0,d7x0,d8x0,d11x0]
               ·rcases step53 p (2884) with d12x0|d12x0
                ·linarith only[h.q.hc,h.q.hX,h.cz,ut,high.eq,high.w5,g0x0,wax0,wax1,d0x0,d1x0,d2x3,d3x0,d9x0,d11x0,d12x0]
                ·rcases splitMultiple53 h.hd (by decide) (129) with d13x0|d13x0
                 ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.cz,ut,high.eq,high.w5,g0x0,wax0,wax1,d0x0,d1x0,d4x0,d12x0,d13x0]
                 ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.cz,ut,high.eq,high.w5,g0x0,wax0,wax1,d0x0,d1x0,d2x3,d3x0,d9x0,d13x0]
             ·rcases step53 p (2788) with d10x0|d10x0
              ·linarith only[h.q.he.2,high.eq,high.w5,g0x0,wax0,d1x0,d2x3,d3x0,d5x0,d7x0,d10x0]
              ·rcases splitMultiple53 h.hd (by decide) (128) with d11x0|d11x0
               ·linarith only[high.eq,g0x0,wax0,d7x0,d8x0,d11x0]
               ·rcases splitMultiple53 hgap (by decide) (189) with d12x0|d12x0
                ·linarith only[hg,high.eq,d5x0,d11x0,d12x0]
                ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (277) with d13x0|d13x0
                 ·rcases splitMultiple53 hgap (by decide) (190) with d14x0|d14x0
                  ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.cz,ut,ay,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d1x0,d2x3,d11x0,d13x0,d14x0]
                  ·rcases step53 p (2858) with d15x0|d15x0
                   ·rcases splitMultiple53 hwke (by decide) (2389) with d16x0|d16x0
                    ·linarith only[h.q.he.2,high.eq,high.w5,g0x0,wax0,d1x0,d2x3,d3x0,d14x0,d15x0,d16x0]
                    ·rcases splitMultiple53 hgre (by decide) (-460) with d17x0|d17x0
                     ·rcases splitMultiple53 hwke (by decide) (2391) with d18x0|d18x0
                      ·linarith only[high.eq,g0x0,wax0,d14x0,d17x0,d18x0]
                      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (276) with d19x0|d19x0
                       ·linarith only[ay,high.eq,high.w5,g0x0,wax0,d0x1,d1x0,d2x3,d15x0,d17x0,d18x0,d19x0]
                       ·rcases splitMultiple53 h.hd (by decide) (129) with d20x0|d20x0
                        ·linarith only[high.eq,g0x0,wax0,d14x0,d18x0,d20x0]
                        ·linarith only[h.q.he.2,ay,high.eq,high.w5,g0x0,wax0,d1x0,d2x3,d3x0,d13x0,d15x0,d20x0]
                     ·linarith only[h.q.he.2,high.eq,high.w5,g0x0,wax0,d1x0,d2x3,d3x0,d15x0,d16x0,d17x0]
                   ·rcases splitMultiple53 h.hd (by decide) (129) with d16x0|d16x0
                    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.cz,ut,high.eq,high.w5,g0x0,wax0,wax1,d0x0,d1x0,d9x0,d15x0,d16x0]
                    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.cz,ut,ay,high.eq,high.w5,g0x0,wax0,wax1,d0x0,d1x0,d2x3,d3x0,d13x0,d16x0]
                 ·rcases step53 p (2832) with d14x0|d14x0
                  ·rcases splitMultiple53 hwke (by decide) (2390) with d15x0|d15x0
                   ·linarith only[h.q.he.2,high.eq,high.w5,g0x0,wax0,d1x0,d2x3,d3x0,d12x0,d14x0,d15x0]
                   ·rcases splitMultiple53 hgre (by decide) (-463) with d16x0|d16x0
                    ·rcases splitMultiple53 hwke (by decide) (2392) with d17x0|d17x0
                     ·linarith only[high.eq,g0x0,wax0,d12x0,d16x0,d17x0]
                     ·rcases splitMultiple53 h.hd (by decide) (129) with d18x0|d18x0
                      ·linarith only[high.eq,g0x0,wax0,d12x0,d17x0,d18x0]
                      ·linarith only[h.q.he.2,high.eq,high.w5,g0x0,wax0,d1x0,d2x3,d3x0,d5x0,d14x0,d18x0]
                    ·linarith only[h.q.he.2,high.eq,high.w5,g0x0,wax0,d1x0,d2x3,d3x0,d14x0,d15x0,d16x0]
                  ·rcases step53 k (1781) with d15x0|d15x0
                   ·linarith only[ya,high.eq,high.w5,g0x0,wax0,d0x1,d1x0,d3x0,d11x0,d13x0,d15x0]
                   ·rcases splitMultiple53 h.hd (by decide) (129) with d16x0|d16x0
                    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.cz,ut,high.eq,g0x0,wax0,wax1,d0x0,d1x0,d2x3,d12x0,d15x0,d16x0]
                    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.cz,ut,high.eq,high.w5,g0x0,wax0,wax1,d0x0,d1x0,d2x3,d3x0,d5x0,d16x0]
       ·linarith only[h.q.he.2,d0x1,d1x0,d3x0]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,d0x2,d1x0,d1x1]
    ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,ut,hmin,ie,lm,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d0x3]
    ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,ut,hmin,ie,lm,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d0x3]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.cz,h.pay.floor,av,hmin,lm,high.eq,high.w2,g0x0,wax0,d0x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.cz,ut,hmin,high.eq,high.w2,g0x0,wax0,d0x0,d0x2,d0x3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.cz,h.pay.floor,ut,uv,hmin,ie,high.eq,high.w5,g0x0,wax0,d0x0,d0x3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,ut,hmin,ie,lm,high.eq,g0x0,wax0,d0x0,d0x1,d0x3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.cz,ut,hmin,ie,lm,high.eq,g0x0,wax0,d0x0,d0x1,d0x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.cz,h.pay.pole.1,h.pay.floor,av,hmin,lm,high.eq,g0x0,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,av,hmin,lm,high.w2,g0x0,g0x1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,av,cm,hmin,lm,high.w2,g0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,av,cm,hmin,lm,high.w2,g0x1]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

section
set_option linter.all false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
theorem cashF512x68p04c170f886:Rules53 .f 512 ⟨330308591,260175610,-358389192,76160308,217995206,-294139514,-23957575,0,51482554,588284029,5968076,8931342,-151110234,45598077,11685848,4843979,2994697⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -512 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,t0,l0,x0,y0]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,t0,d0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d0x0,d1x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.q.ha,h.bi,h.cz,h.pay.floor,ez,ezr,erz,t0,y0,d1x1]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d1x0,d2x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,ez,ezr,erz,az,hz.hw,t0,y0,d0x0,d2x1]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,t0,y0,d0x0,d1x1]
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d1x0,d2x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d1x1,d2x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,t0,y0,d1x0,d1x2,d1x3,d2x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.cz,h.limit,ut,ez,ezr,erz,hz.hw,t0,y0,d1x0,d2x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,t0,y0,d2x0,d2x1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,t0,y0,d1x0,d1x2,d2x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,t0,y0,d2x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,t0,y0,d2x0]
    ·rcases h.zero66 with d2x0|d2x0|d2x0|d2x0
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d1x0,d2x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d1x1,d2x0]
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d1x0,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d1x1,d3x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d1x0,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d1x1,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.cz,ut,erz,hz.hw,t0,y0,d1x0,d1x3,d3x0,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,t0,y0,d1x0,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,t0,y0,d2x0,d4x0,d4x1]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ezr,erz,t0,y0,d1x0,d1x3,d2x0,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,d1x0,d2x0,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,d1x0,d2x0,d4x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d1x0,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d1x1,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,ut,ezr,erz,t0,y0,d1x0,d1x3,d2x0,d3x1,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,t0,y0,d1x0,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,d1x0,d2x0,d4x0,d4x1]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ezr,erz,t0,y0,d1x0,d1x3,d2x0,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,d1x0,d2x0,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,d1x0,d2x0,d4x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ezr,erz,t0,y0,d1x0,d1x3,d2x0,d3x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d1x0,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d1x1,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,ut,ezr,erz,t0,y0,d1x0,d1x3,d2x0,d3x0,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,d1x0,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,d1x0,d2x0,d4x0,d4x1]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ezr,erz,t0,y0,d1x0,d1x3,d2x0,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,d1x0,d2x0,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,d1x0,d2x0,d4x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d1x0,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d1x1,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,ut,ezr,erz,t0,y0,d1x0,d1x3,d2x0,d3x0,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,d1x0,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,d1x0,d2x0,d4x0,d4x1]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ezr,erz,t0,y0,d1x0,d1x3,d2x0,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,d1x0,d2x0,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,d1x0,d2x0,d4x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,un,ue,ezr,erz,t0,y0,d1x3,d2x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,ez,erz,t0,y0,d1x0,d1x2,d1x3]
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d1x0,d2x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d1x1,d2x0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d1x0,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d1x1,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,t0,y0,d1x0,d1x3,d2x0,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,t0,y0,d1x0,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,t0,y0,d1x0,d3x1]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.cz,h.pay.pole.1,un,ez,ezr,erz,hz.hw,t0,y0,d1x3,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,t0,y0,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,hz.hw,t0,y0,d3x0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d1x0,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d1x1,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ezr,erz,t0,y0,d1x0,d2x0,d2x1,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,t0,y0,d1x0,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,t0,y0,d1x0,d3x0,d3x1]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,t0,y0,d1x0,d1x3,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,t0,y0,d1x0,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,t0,y0,d1x0,d3x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ez,erz,t0,y0,d1x0,d1x3,d2x0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d1x0,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d1x1,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ezr,erz,t0,y0,d1x0,d1x3,d2x0,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,ezr,erz,t0,y0,d1x0,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,t0,y0,d1x0,d3x0,d3x1]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ez,erz,t0,y0,d1x0,d1x3,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,t0,y0,d1x0,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,t0,y0,d1x0,d3x0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d1x0,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d1x1,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,re,ut,ezr,erz,t0,y0,d1x0,d1x3,d2x0,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.cz,h.limit,ut,ez,ezr,erz,hz.hw,t0,y0,d1x0,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,t0,y0,d1x0,d3x0,d3x1]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ez,erz,t0,y0,d1x0,d1x3,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,t0,y0,d1x0,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,t0,y0,d1x0,d3x0]
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d1x0,d2x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d1x1,d2x0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d1x0,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d1x1,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,t0,y0,d1x0,d1x3,d2x0,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.cz,h.limit,ut,ez,ezr,erz,hz.hw,t0,y0,d1x0,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,t0,y0,d3x0,d3x1]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,t0,y0,d1x0,d1x3,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,hz.hw,t0,y0,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,hz.hw,t0,y0,d3x0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d1x0,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d1x1,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ezr,erz,t0,y0,d1x0,d1x3,d2x1,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,d1x0,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,t0,y0,d1x0,d3x0,d3x1]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,t0,y0,d1x0,d1x3,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,t0,y0,d1x0,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,t0,y0,d1x0,d3x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,t0,y0,d1x0,d1x3,d2x0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d1x0,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d1x1,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ezr,erz,t0,y0,d1x0,d1x3,d2x0,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.cz,h.limit,ut,ez,ezr,erz,hz.hw,t0,y0,d1x0,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,t0,y0,d1x0,d3x0,d3x1]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,t0,y0,d1x0,d1x3,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,t0,y0,d1x0,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,t0,y0,d1x0,d3x0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d1x0,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d1x1,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,re,ut,ezr,erz,t0,y0,d1x0,d1x3,d2x0,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.cz,h.limit,ut,ez,ezr,erz,hz.hw,t0,y0,d1x0,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,t0,y0,d1x0,d3x0,d3x1]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,t0,y0,d1x0,d1x3,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,t0,y0,d1x0,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,t0,y0,d1x0,d3x0]
  ·have tf:4*(k-r+w)≤ -512:=by omega
   rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases splitGap53 h.q.hp (by decide) (63) with d1x0|d1x0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ez,kwz,tf,d1x0]
    ·rcases splitMultiple53 hb0 (by decide) (-2) with d2x0|d2x0
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,ut,ez,kz,kwz,y0,d0x0,d2x0]
     ·rcases h.neg hz with d3x0|⟨d3x0,d3x1⟩
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,y0,d0x0,d1x0,d2x0,d4x0]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,tf,y0,d3x0,d4x0,d4x3,d4x5,ve]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pos,ut,ez,y0,d0x0,d1x0,d2x0,d3x0,d3x1]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d0x0,d1x0]
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases splitGap53 h.q.hp (by decide) (63) with d3x0|d3x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ez,kwz,tf,d3x0]
      ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d0x0,d2x0,d4x0]
       ·rcases splitMultiple53 hb0 (by decide) (-2) with d5x0|d5x0
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hK,h.bi,h.cz,h.pay.pos,ez,kwz,y0,d0x1,d2x0,d4x0,d5x0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,y0,d0x1,d2x0,d3x0,d4x0,d5x0]
     ·rcases splitGap53 h.q.hp (by decide) (63) with d3x0|d3x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ez,kwz,tf,d3x0]
      ·rcases step53 T (15) with d4x0|d4x0
       ·rcases h.neg hz with d5x0|⟨d5x0,d5x1⟩
        ·rcases step53 T (10) with d6x0|d6x0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,uk,tf,y0,d0x1,d1x1,d2x0,d2x2,d5x0,d6x0]
         ·rcases splitGap53 h.modT (by decide) (2) with d7x0|d7x0
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[um,d6x0,d7x0]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,h.pay.pos,uk,ez,tf,y0,d0x1,d2x0,d5x0,d7x0]
        ·rcases splitGap53 h.modT (by decide) (3) with d6x0|d6x0
         ·rcases splitMultiple53 hb0 (by decide) (-2) with d7x0|d7x0
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,um,kwz,y0,d0x1,d1x1,d2x2,d5x0,d6x0,d7x0]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,um,kwz,y0,d0x1,d1x1,d2x2,d3x0,d5x0,d6x0,d7x0]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d2x0,d4x0,d6x0]
       ·rcases splitGap53 h.modT (by decide) (3) with d5x0|d5x0
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[um,d4x0,d5x0]
        ·rcases splitMultiple53 hb0 (by decide) (-2) with d6x0|d6x0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,h.pay.pos,um,uk,ez,kwz,y0,d0x1,d5x0,d6x0]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,um,uk,y0,d0x1,d3x0,d5x0,d6x0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases hf with d1x0|d1x0
    ·rcases more (by omega) with d2x0|d2x0
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,ut,cm,hg,ie,z0x1,d0x0,d1x0,d2x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,cm,hg,ie,z0x0,z0x1,d0x0,d2x0]
    ·rcases more (by omega) with d2x0|d2x0
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,cm,hg,ie,z0x0,z0x1,d0x0,d2x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,cm,hg,ie,z0x0,z0x1,d0x0,d2x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d0x0,d1x0]
    ·rcases hf with d2x0|d2x0
     ·rcases more (by omega) with d3x0|d3x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,av,cm,hg,z0x1,d0x0,d0x1,d2x0,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.1,h.bi,h.so,h.cz,h.pay.pos,um,cm,hg,ie,z0x0,z0x1,d0x0,d0x1,d3x0]
     ·rcases more (by omega) with d3x0|d3x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,av,cm,hg,z0x0,z0x1,d0x0,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.1,h.bi,h.so,h.cz,h.pay.pos,um,cm,hg,ie,z0x0,z0x1,d0x0,d0x1,d3x0]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,ut,cm,hg,ie,gr,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with d0x0|d0x0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,hL,hX,wax0,wax1,d0x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,hL,hX,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,wax0,wax1,wax2,wax3,d0x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,wax2,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,wax0,wax1,wax2,wax3,d0x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,wax2,wax3,d0x0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,ur,ie,hk,g0x0,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hi,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,ur,cm,ie,hs,lmu,xmu,g0x0,y,d0x0]
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,ut,cm,ie,hk,lmu,xmu,g0x0,y,d0x0,d1x0]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[g0x0,d2x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,ur,ie,hk,xmu,g0x0,y,d1x0,d1x1,d2x1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,ur,ie,hk,xmu,y,d1x0,d1x1,d2x0,d2x1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,ur,cm,ie,hk,xmu,y,d0x0,d1x0,d2x1]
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
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,la,hw,high.eq,wax0,wax1,wax2]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,la,high.eq,wax0,wax1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,la,high.eq,wax0,wax1,wax2,wax3]
   ·rcases step53 r (358) with d0x0|d0x0
    ·rcases splitGap53 h.q.hp (by decide) (178) with d1x0|d1x0
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d1x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,ie,high.eq,wax0,d0x0,d1x0]
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases splitGap53 h.q.hp (by decide) (179) with d2x0|d2x0
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,la,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x0,d2x0,d3x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,hg,high.eq,wax0,d2x0,d3x1,d3x3]
      ·rcases step53 w (666) with d3x0|d3x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ie,g0x0,wax0,wax1,wax2,d1x0,d2x0,d3x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ie,g0x0,wax0,wax1,wax2,d1x0,d3x0]
     ·rcases step53 k (333) with d2x0|d2x0
      ·rcases step53 e (0) with d3x0|d3x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.b0,h.so,hg,ie,high.eq,wax0,d1x2,d2x0,d3x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,um,hg,high.eq,wax0,wax1,wax2,d1x1,d1x2,d2x0,d3x0]
      ·rcases h.fix with d3x0|⟨d3x0,d3x1,d3x2⟩
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d1x1,d3x0]
       ·rcases h.cash67 with d4x0|⟨d4x0,d4x1⟩
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d1x1,d4x0]
        ·rcases step53 r (360) with d5x0|d5x0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[hg,high.eq,wax0,d1x2,d2x0,d5x0]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,um,high.eq,g0x0,wax0,wax1,wax2,d2x0,d3x1,d4x1,d5x0]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d0x0,d1x0]
     ·rcases splitGap53 h.q.hp (by decide) (170) with d2x0|d2x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.floor,av,ie,lm,high.w2,g0x0,wax0,wax1,wax2,d1x1,d2x0]
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·rcases splitGap53 h.modT (by decide) (170) with d4x0|d4x0
        ·rcases step53 p (658) with d5x0|d5x0
         ·rcases step53 a (1) with d6x0|d6x0
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hi,un,high.eq,g0x0,wax0,d1x1,d2x0,d4x0,d5x0,d6x0]
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d7x0|d7x0
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,d6x0,d7x0]
           ·rcases step53 k (426) with d8x0|d8x0
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,un,ie,lm,high.eq,high.w5,g0x0,wax0,d1x1,d4x0,d5x0,d8x0]
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,ie,high.eq,g0x0,wax0,wax1,wax2,d1x1,d3x0,d4x0,d5x0,d8x0]
         ·rcases step53 k (426) with d6x0|d6x0
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.hv.1,h.bi,h.cz,ie,high.eq,high.w5,g0x0,wax0,wax1,wax2,d1x1,d2x0,d3x0,d4x0,d6x0]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,ie,high.eq,g0x0,wax0,wax1,wax2,d1x1,d2x0,d3x0,d4x0,d6x0]
        ·rcases step53 k (426) with d5x0|d5x0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.hv.1,h.bi,h.cz,h.pay.floor,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d1x1,d2x0,d3x0,d5x0]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,ie,high.eq,g0x0,wax0,wax1,wax2,d1x1,d2x0,d3x0,d5x0]
       ·rcases splitGap53 h.q.hp (by decide) (171) with d4x0|d4x0
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.bi,h.cz,h.pay.floor,um,uv,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d1x1,d3x2,d4x0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.1,h.bi,h.cz,h.pay.floor,uv,ie,high.eq,high.w5,g0x0,wax0,wax1,wax2,d1x1,d3x0,d4x0]
    ·rcases splitGap53 h.q.hp (by decide) (170) with d1x0|d1x0
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.hv.1,h.q.ha,h.bi,h.cz,ut,ie,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x0,d0x3,d1x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3,d1x0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.hi,h.q.ha,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3,d1x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,high.w2,d0x2,d1x0,d1x1]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.ha,h.bi,h.cz,h.pay.pole.1,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax0,y7]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.ha,h.bi,h.cz,h.pay.pole.1,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,av,ie,lm,la,high.eq,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,av,ie,lm,la,high.eq,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,av,ie,lm,la,high.eq,g0x0,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

section
set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay72PriceProofF12863x312:Rules53 .f 256 ⟨21586897184,20617964392,-23059128424,4599657606,14213837595,-18813479202,-1514446775,0,3223371620,30000005000,419065113,1186131360,-9722205507,100,734558591,368267246,189305847⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -256 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[h.q.hc,h.q.hi,h.q.hs,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,t0,l0,x0,y0]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,t0,d0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[d0x0,d1x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.floor,ur,ue,erz,az,hz.hw,t0,y0,d1x1]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·linarith only[d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,ur,ezr,erz,az,hz.hw,t0,y0,d0x0,d2x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,t0,y0,d0x0,d1x1]
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·linarith only[d1x0,d2x0]
     ·linarith only[d1x1,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,t0,y0,d1x0,d1x3,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,t0,y0,d1x0,d2x0,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,t0,y0,d1x0,d1x2,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,t0,y0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,t0,y0,d2x0]
    ·rcases h.zero66 with d2x0|d2x0|d2x0|d2x0
     ·linarith only[d1x0,d2x0]
     ·linarith only[d1x1,d2x0]
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d1x0,d3x0]
      ·linarith only[d1x1,d3x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d1x0,d4x0]
       ·linarith only[d1x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,ut,erz,hz.hw,t0,y0,d1x0,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,t0,y0,d1x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,t0,y0,d1x0,d2x0,d4x0,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,t0,y0,d1x0,d1x2,d1x3,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,t0,y0,d1x0,d2x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,d1x0,d2x0,d4x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d1x0,d4x0]
       ·linarith only[d1x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hr,h.bi,h.cz,ut,ezr,erz,t0,y0,d1x0,d2x0,d3x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,t0,y0,d1x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,t0,y0,d1x0,d2x0,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,t0,y0,d1x0,d1x2,d1x3,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,t0,y0,d1x0,d2x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,d1x0,d2x0,d4x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hr,h.bi,h.cz,ut,av,erz,t0,y0,d1x0,d1x3,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,t0,y0,d1x0,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,d1x0,d2x0,d3x0]
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d1x0,d3x0]
      ·linarith only[d1x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,t0,y0,d1x0,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ezr,erz,t0,y0,d1x0,d2x0,d3x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.q.ha,h.bi,h.cz,ut,erz,t0,y0,d1x0,d1x2,d1x3,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ezr,erz,t0,y0,d1x0,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,ue,erz,t0,y0,d1x0,d2x0,d3x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,ez,erz,t0,y0,d1x0,d1x2,d1x3]
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·linarith only[d1x0,d2x0]
     ·linarith only[d1x1,d2x0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d1x0,d3x0]
      ·linarith only[d1x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,t0,y0,d1x0,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,t0,y0,d1x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,h.limit,re,ut,ez,ezr,erz,t0,y0,d1x0,d3x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,t0,y0,d1x0,d1x3,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,t0,y0,d1x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,t0,y0,d1x0,d3x0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d1x0,d3x0]
      ·linarith only[d1x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ezr,erz,t0,y0,d1x0,d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,t0,y0,d1x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,ezr,erz,t0,y0,d1x0,d3x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,t0,y0,d1x0,d1x3,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,ezr,erz,t0,y0,d1x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,t0,y0,d1x0,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,t0,y0,d1x0,d1x3,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,t0,y0,d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,t0,y0,d1x0,d2x0]
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·linarith only[d1x0,d2x0]
     ·linarith only[d1x1,d2x0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d1x0,d3x0]
      ·linarith only[d1x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,t0,y0,d1x0,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,t0,y0,d1x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,t0,y0,d1x0,d3x0,d3x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.cz,h.pay.pole.1,un,ez,ezr,erz,hz.hw,t0,y0,d1x3,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,h.limit,re,ut,ez,ezr,erz,t0,y0,d1x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,t0,y0,d3x0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d1x0,d3x0]
      ·linarith only[d1x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ezr,erz,t0,y0,d1x0,d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,t0,y0,d1x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,ezr,erz,t0,y0,d1x0,d3x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,t0,y0,d1x0,d1x3,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,ezr,erz,t0,y0,d1x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,t0,y0,d1x0,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,t0,y0,d1x0,d1x3,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,t0,y0,d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,t0,y0,d1x0,d2x0]
  ·have tf:4*(k-r+w)≤ -256:=by omega
   rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases h.fix with d1x0|⟨d1x0,d1x1,d1x2⟩
    ·rcases splitGap53 h.q.hp (by decide) (31) with d2x0|d2x0
     ·linarith only[h.q.hv.1,ez,kwz,tf,d2x0]
     ·rcases splitMultiple53 hb0 (by decide) (-2) with d3x0|d3x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hK,h.bi,h.cz,h.pay.pos,ut,kwz,y0,d0x0,d1x0,d3x0]
      ·rcases h.zeros60 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·linarith only[d1x0,d4x0]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·rcases step53 w (0) with d6x0|d6x0
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hK,h.bi,h.cz,h.pay.pos,ut,y0,d0x0,d1x0,d2x0,d3x0,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hK,h.so,h.cz,h.pay.pos,ut,ay,ez,y0,d0x0,d1x0,d2x0,d4x1,d5x0,d6x0]
        ·rcases step53 w (0) with d6x0|d6x0
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hK,h.bi,h.cz,h.pay.pos,ut,y0,d0x0,d1x0,d2x0,d3x0,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,ez,tf,y0,d1x0,d6x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.b0,h.so,h.cz,h.pay.floor,ut,ez,tf,y0,d0x0,d1x0,d4x1,d4x2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,ut,tf,y0,d0x0,d1x0,d4x1,d4x2,d4x3]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.b0,h.so,h.cz,h.pay.floor,ut,ez,tf,y0,d0x0,d1x0,d4x1,d4x2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,ut,tf,y0,d0x0,d1x0,d4x1,d4x2,d4x3]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,ut,tf,y0,d0x0,d1x0,d4x1,d4x2,d4x3]
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·linarith only[d1x0,d2x0]
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases splitGap53 h.q.hp (by decide) (31) with d4x0|d4x0
       ·linarith only[h.q.hv.1,ez,kwz,tf,d4x0]
       ·rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
        ·linarith only[d1x0,d3x0,d5x0]
        ·rcases splitMultiple53 hb0 (by decide) (-2) with d6x0|d6x0
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,kwz,y0,d0x0,d3x0,d5x0,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,y0,d0x0,d3x0,d4x0,d5x0,d6x0]
      ·rcases splitGap53 h.q.hp (by decide) (31) with d4x0|d4x0
       ·linarith only[h.q.hv.1,ez,kwz,tf,d4x0]
       ·rcases step53 T (15) with d5x0|d5x0
        ·rcases h.neg hz with d6x0|⟨d6x0,d6x1⟩
         ·rcases step53 T (10) with d7x0|d7x0
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,uk,tf,y0,d0x0,d2x1,d3x0,d3x2,d6x0,d7x0]
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,uk,tf,y0,d0x0,d3x0,d6x0,d7x0]
         ·rcases splitGap53 h.modT (by decide) (3) with d7x0|d7x0
          ·rcases splitMultiple53 hb0 (by decide) (-2) with d8x0|d8x0
           ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,um,kwz,y0,d0x0,d2x1,d3x2,d6x0,d7x0,d8x0]
           ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,um,kwz,y0,d0x0,d2x1,d3x2,d4x0,d6x0,d7x0,d8x0]
          ·linarith only[d3x0,d5x0,d7x0]
        ·rcases splitGap53 h.modT (by decide) (3) with d6x0|d6x0
         ·linarith only[um,d5x0,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,um,uk,kwz,y0,d0x0,d4x0,d6x0]
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d0x0
    rcases h.neg hz with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,tf,y0,d0x0,d0x3,d0x5,ve,d1x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,kz,tf,y0,d0x0,d0x5,ve,d1x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases hf with d1x0|d1x0
    ·rcases more (by omega) with d2x0|d2x0
     ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,cm,hg,ie,z0x1,d0x0,d1x0,d2x0]
     ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,hg,ie,z0x0,z0x1,d0x0,d2x0]
    ·rcases more (by omega) with d2x0|d2x0
     ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,cm,hg,ie,z0x0,z0x1,d0x0,d2x0]
     ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,hg,ie,z0x0,z0x1,d0x0,d2x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[d0x0,d1x0]
    ·rcases hf with d2x0|d2x0
     ·rcases more (by omega) with d3x0|d3x0
      ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,av,cm,hg,z0x1,d0x0,d0x1,d2x0,d3x0]
      ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,cm,hg,z0x0,z0x1,d0x0,d0x1,d3x0]
     ·rcases more (by omega) with d3x0|d3x0
      ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,av,cm,hg,z0x0,z0x1,d0x0,d3x0]
      ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,cm,hg,z0x0,z0x1,d0x0,d0x1,d3x0]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,hg,ie,gr,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,hL,hX,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hk,hL,hX,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,wax0,wax1,wax2,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hk,wax0,wax1,wax2,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,wax0,wax1,wax2,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hk,wax0,wax1,wax2,wax3,d0x0]
   ·linarith only[h.q.hc,h.q.hi,h.q.hr,h.q.hs,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ur,ue,ie,hk,g0x0,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,ur,cm,ie,hs,lmu,xmu,g0x0,y,d0x0]
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,ie,hk,lmu,xmu,g0x0,y,d0x0,d1x0]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·linarith only[g0x0,d2x0]
     ·linarith only[h.q.hi,h.q.hr,h.q.hs,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ur,ue,ie,hk,xmu,g0x0,y,d1x0,d1x1,d2x1]
     ·linarith only[h.q.hi,h.q.hr,h.q.hs,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ur,ue,ie,hk,xmu,y,d1x0,d1x1,d2x0,d2x1]
     ·linarith only[h.q.hi,h.q.hs,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ur,ue,cm,ie,hk,xmu,y,d0x0,d1x0,d2x1]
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
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,la,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,la,high.eq,wax0,wax1]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,la,high.eq,wax0,wax1,wax2,wax3]
   ·rcases splitGap53 h.q.hp (by decide) (89) with d0x0|d0x0
    ·rcases step53 k (165) with d1x0|d1x0
     ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d1x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,la,high.eq,wax0,wax1,wax2,d0x0,d1x0]
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases h.highCash64 high with ⟨d2x0,d2x1⟩|d2x0|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ie,g0x0,wax0,wax1,wax2,d0x0,d1x0,d2x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ie,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x0,d2x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hg,ie,high.eq,wax0,wax1,wax2,d1x0,d2x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pole.1,h.pay.floor,hg,ie,high.eq,wax0,wax1,wax2,d1x0,d2x2]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,uv,hg,high.eq,wax0,wax1,wax2,d1x1,d1x2]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·linarith only[d0x0,d1x0]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,d1x1]
    ·rcases splitGap53 h.q.hp (by decide) (85) with d1x0|d1x0
     ·rcases step53 r (170) with d2x0|d2x0
      ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,high.eq,d0x1,d2x0]
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·rcases step53 p (798) with d4x0|d4x0
        ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,high.eq,g0x0,wax0,d0x1,d0x3,d1x0,d4x0]
        ·rcases step53 k (213) with d5x0|d5x0
         ·linarith only[h.q.hc,h.q.hX,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x2,d1x0,d2x0,d3x0,d4x0,d5x0]
         ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.q.ha,h.bi,h.cz,ut,g0x0,wax0,wax1,wax2,d0x0,d0x3,d1x0,d2x0,d3x0,d5x0]
       ·linarith only[h.q.he.2,h.q.hv.2,hg,high.eq,high.w2,d1x0,d3x0,d3x1]
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
       ·linarith only[d0x0,d3x0]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x3,d1x0,d2x0,d3x0]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
        ·linarith only[ay,d3x1,d4x0]
        ·rcases step53 p (829) with d5x0|d5x0
         ·linarith only[h.q.hc,h.q.hX,h.bi,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d1x0,d2x0,d3x3,d5x0]
         ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d2x0,d3x1,d5x0]
       ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d1x0,d2x0,d3x2,d3x3]
      ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,ie,high.eq,g0x0,wax0,wax1,wax2,d0x3,d1x0,d2x0,d2x1,d2x5]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 k (213) with d2x0|d2x0
      ·linarith only[h.q.he.2,lm,high.eq,g0x0,wax0,d0x1,d1x0,d2x0]
      ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.q.ha,h.bi,h.cz,ut,hg,high.eq,wax0,wax1,wax2,d0x0,d0x2,d0x3,d1x0,d2x0]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,d0x2,d1x0,d1x1]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax0,y7]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,lm,la,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,lm,la,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,av,ie,lm,la,high.eq,g0x0,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

set_option linter.all false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
theorem cashF512x68p9ed7eb5a8b:Rules53 .f 512 ⟨319518695,263774152,-361793545,71718665,225238262,-296940927,-11998662,0,71959204,593886855,6019011,9007522,-166015759,70076254,11522438,0,3997734⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -512 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,kz,t0,l0,y0]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,t0,d0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d0x0,d1x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.floor,ez,ezr,erz,az,t0,y0,d1x1]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d1x0,d2x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,ez,ezr,erz,az,hz.hw,t0,y0,d0x0,d2x1]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,t0,y0,d0x0,d1x1]
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d1x0,d2x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d1x1,d2x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,ez,erz,t0,y0,d1x0,d1x3,d2x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,d1x0,d2x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,hz.hw,t0,y0,d2x1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,hz.hw,t0,y0,d1x2,d2x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,hz.hw,t0,y0,d2x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,hz.hw,t0,y0,d2x0]
    ·rcases h.zero66 with d2x0|d2x0|d2x0|d2x0
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d1x0,d2x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d1x1,d2x0]
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d1x0,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d1x1,d3x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d1x0,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d1x1,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.bi,h.cz,ut,erz,hz.hw,t0,y0,d1x0,d1x3,d3x0,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,t0,y0,d1x0,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,t0,y0,d2x0,d4x0,d4x1]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ezr,erz,t0,y0,d1x0,d1x3,d2x0,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,t0,y0,d1x0,d2x0,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,d1x0,d2x0,d4x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d1x0,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d1x1,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,ut,ezr,erz,t0,y0,d1x0,d1x3,d2x0,d3x1,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,t0,y0,d1x0,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,t0,y0,d1x0,d2x0,d4x1]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ezr,erz,t0,y0,d1x0,d1x3,d2x0,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,t0,y0,d1x0,d2x0,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,t0,y0,d1x0,d2x0,d4x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ezr,erz,t0,y0,d1x0,d1x3,d2x0,d3x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d1x0,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d1x1,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,ut,ezr,erz,t0,y0,d1x0,d1x3,d2x0,d3x0,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,t0,y0,d1x0,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,t0,y0,d1x0,d2x0,d4x1]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ezr,erz,t0,y0,d1x0,d1x3,d2x0,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,t0,y0,d1x0,d2x0,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,t0,y0,d1x0,d2x0,d4x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d1x0,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d1x1,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,ut,ezr,erz,t0,y0,d1x0,d1x3,d2x0,d3x0,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,d1x0,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,t0,y0,d1x0,d2x0,d4x1]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ezr,erz,t0,y0,d1x0,d1x3,d2x0,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,t0,y0,d1x0,d2x0,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,d1x0,d2x0,d4x0]
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d1x0,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d1x1,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,ut,erz,t0,y0,d1x0,d1x3,d2x0,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,hz.hw,t0,y0,d2x0,d3x0,d3x1]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,hz.hw,t0,y0,d1x3,d2x0,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,hz.hw,t0,y0,d1x3,d2x0,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,hz.hw,t0,y0,d1x2,d2x0,d3x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,ez,erz,t0,y0,d1x0,d1x2,d1x3]
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d1x0,d2x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d1x1,d2x0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d1x0,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d1x1,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,t0,y0,d1x0,d1x3,d2x0,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.bi,h.cz,h.limit,ut,ez,ezr,erz,hz.hw,t0,y0,d1x0,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,t0,y0,d3x1]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.bi,h.cz,h.pay.pole.1,un,ez,ezr,erz,hz.hw,t0,y0,d1x3,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,t0,y0,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,hz.hw,t0,y0,d3x0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d1x0,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d1x1,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ezr,erz,t0,y0,d1x0,d2x0,d2x1,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,ezr,erz,t0,y0,d1x0,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,ezr,erz,t0,y0,d1x0,d3x1]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ez,ezr,erz,t0,y0,d1x0,d1x3,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,t0,y0,d1x0,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,t0,y0,d1x0,d3x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ez,ezr,erz,t0,y0,d1x0,d1x3,d2x0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d1x0,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d1x1,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ezr,erz,t0,y0,d1x0,d1x3,d2x0,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,ezr,erz,t0,y0,d1x0,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,t0,y0,d1x0,d3x1]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ez,ezr,erz,t0,y0,d1x0,d1x3,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,t0,y0,d1x0,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,t0,y0,d1x0,d3x0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d1x0,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d1x1,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ezr,erz,t0,y0,d1x0,d1x3,d2x0,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.bi,h.cz,h.limit,ut,ez,ezr,erz,hz.hw,t0,y0,d1x0,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,h.limit,re,ut,ez,ezr,erz,t0,y0,d1x0,d3x1]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ez,ezr,erz,t0,y0,d1x0,d1x3,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,ezr,erz,t0,y0,d1x0,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,t0,y0,d1x0,d3x0]
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d1x0,d2x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d1x1,d2x0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d1x0,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d1x1,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,t0,y0,d1x0,d1x3,d2x0,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.bi,h.cz,h.limit,ut,ez,ezr,erz,hz.hw,t0,y0,d1x0,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,t0,y0,d3x0,d3x1]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,t0,y0,d1x0,d1x3,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,hz.hw,t0,y0,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,hz.hw,t0,y0,d3x0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d1x0,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d1x1,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ezr,erz,t0,y0,d1x0,d1x3,d2x1,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,t0,y0,d1x0,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,t0,y0,d1x0,d3x1]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ez,erz,t0,y0,d1x0,d1x3,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,t0,y0,d1x0,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,t0,y0,d1x0,d3x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ez,erz,t0,y0,d1x0,d1x3,d2x0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d1x0,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d1x1,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ezr,erz,t0,y0,d1x0,d1x3,d2x0,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.bi,h.cz,h.limit,ut,ez,ezr,erz,hz.hw,t0,y0,d1x0,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,t0,y0,d1x0,d3x1]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ez,erz,t0,y0,d1x0,d1x3,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,t0,y0,d1x0,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,t0,y0,d1x0,d3x0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d1x0,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d1x1,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ezr,erz,t0,y0,d1x0,d1x3,d2x0,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.bi,h.cz,h.limit,ut,ez,ezr,erz,hz.hw,t0,y0,d1x0,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,h.limit,re,ut,ez,ezr,erz,t0,y0,d1x0,d3x1]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ez,erz,t0,y0,d1x0,d1x3,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,ezr,erz,t0,y0,d1x0,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,t0,y0,d1x0,d3x0]
  ·have tf:4*(k-r+w)≤ -512:=by omega
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,um,ut,uv,uk,ez,kwz,tf,y0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases hf with d1x0|d1x0
    ·rcases more (by omega) with d2x0|d2x0
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,cm,hg,ie,z0x1,d0x0,d1x0,d2x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,cm,hg,ie,z0x0,z0x1,d0x0,d2x0]
    ·rcases more (by omega) with d2x0|d2x0
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,cm,hg,ie,z0x0,z0x1,d0x0,d2x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,cm,hg,ie,z0x0,z0x1,d0x0,d2x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d0x0,d1x0]
    ·rcases hf with d2x0|d2x0
     ·rcases more (by omega) with d3x0|d3x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,av,cm,hg,z0x1,d0x0,d0x1,d2x0,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.1,h.bi,h.so,h.cz,h.pay.pos,um,cm,hg,ie,z0x0,z0x1,d0x0,d0x1,d3x0]
     ·rcases more (by omega) with d3x0|d3x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,av,cm,hg,z0x0,z0x1,d0x0,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.1,h.bi,h.so,h.cz,h.pay.pos,um,cm,hg,ie,z0x0,z0x1,d0x0,d0x1,d3x0]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,ut,cm,hg,ie,gr,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with d0x0|d0x0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,hL,wax0,wax1,d0x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,hL,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,wax0,wax1,wax3,d0x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,wax0,wax1,wax3,d0x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,wax3,d0x0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.q.hs,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ue,ie,hk,g0x0,wax0,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hi,h.q.ha,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,ur,cm,ie,hk,hs,lmu,g0x0,y,d0x0]
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,uv,cm,ie,hk,lmu,g0x0,y,d0x0,d1x0]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[g0x0,d2x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hi,h.q.hr,h.q.hs,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ue,ie,hk,g0x0,y,d1x0,d1x1,d2x1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hi,h.q.hr,h.q.hs,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ue,ie,hk,y,d1x0,d1x1,d2x0,d2x1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hi,h.q.hs,h.bi,h.cz,h.pay.pos,h.pay.pole.1,uk,ue,cm,ie,hk,y,d0x0,d1x0,d2x1]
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
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hw,high.eq,wax0,wax1,wax2]
   ·rcases splitGap53 h.q.hp (by decide) (230) with d0x0|d0x0
    ·rcases step53 r (460) with d1x0|d1x0
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d1x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pos,ut,av,hg,la,high.eq,wax0,wax1,d0x0,d1x0]
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ie,g0x0,wax0,wax1,d0x0,d1x0]
     ·rcases step53 r (462) with d2x0|d2x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.b0,h.so,hg,ie,high.eq,wax0,d0x0,d1x2,d2x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,uv,g0x0,wax0,wax1,d1x0,d1x1,d2x0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,high.eq,wax0,wax1,wax3]
   ·rcases step53 r (358) with d0x0|d0x0
    ·rcases splitGap53 h.q.hp (by decide) (178) with d1x0|d1x0
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d1x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,ie,high.eq,wax0,d0x0,d1x0]
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases splitGap53 h.q.hp (by decide) (179) with d2x0|d2x0
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,la,high.eq,g0x0,wax0,wax2,d0x0,d1x0,d2x0,d3x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,hg,high.eq,wax0,d2x0,d3x1,d3x3]
      ·rcases step53 w (666) with d3x0|d3x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ie,g0x0,wax0,wax2,d1x0,d2x0,d3x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ie,g0x0,wax0,wax2,d1x0,d3x0]
     ·rcases step53 k (333) with d2x0|d2x0
      ·rcases step53 e (0) with d3x0|d3x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.b0,h.so,hg,ie,high.eq,wax0,d1x2,d2x0,d3x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,um,hg,high.eq,wax0,wax2,d1x1,d1x2,d2x0,d3x0]
      ·rcases h.fix with d3x0|⟨d3x0,d3x1,d3x2⟩
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d1x1,d3x0]
       ·rcases h.cash67 with d4x0|⟨d4x0,d4x1⟩
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d1x1,d4x0]
        ·rcases step53 r (360) with d5x0|d5x0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[hg,high.eq,wax0,d1x2,d2x0,d5x0]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,um,high.eq,g0x0,wax0,wax2,d2x0,d3x1,d4x1,d5x0]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d0x0,d1x0]
     ·rcases splitGap53 h.q.hp (by decide) (170) with d2x0|d2x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.floor,av,ie,lm,high.w2,g0x0,wax0,wax1,wax2,d1x1,d2x0]
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·rcases splitGap53 h.modT (by decide) (170) with d4x0|d4x0
        ·rcases step53 p (658) with d5x0|d5x0
         ·rcases step53 a (1) with d6x0|d6x0
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hi,un,high.eq,g0x0,wax0,d1x1,d2x0,d4x0,d5x0,d6x0]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d1x1,d3x0,d4x0,d6x0]
         ·rcases step53 k (426) with d6x0|d6x0
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.cz,ie,high.eq,high.w5,g0x0,wax0,wax1,wax2,d1x1,d2x0,d3x0,d4x0,d6x0]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,ie,high.eq,g0x0,wax0,wax1,wax2,d1x1,d2x0,d3x0,d4x0,d6x0]
        ·rcases step53 k (426) with d5x0|d5x0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.cz,h.pay.floor,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d1x1,d2x0,d3x0,d5x0]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,ie,high.eq,g0x0,wax0,wax1,wax2,d1x1,d2x0,d3x0,d5x0]
       ·rcases splitGap53 h.q.hp (by decide) (171) with d4x0|d4x0
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.cz,h.pay.floor,um,uv,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d1x1,d3x2,d4x0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,uv,high.eq,high.w5,g0x0,wax0,wax1,wax2,d1x1,d3x0,d4x0]
    ·rcases splitGap53 h.q.hp (by decide) (170) with d1x0|d1x0
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.ha,h.bi,h.cz,ut,ie,lm,high.w2,g0x0,wax0,wax1,wax2,d0x0,d0x3,d1x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3,d1x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.cz,ut,ie,lm,high.w2,high.w5,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.floor,ut,av,ie,lm,high.eq,high.w2,g0x0,wax0,y7]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.floor,ut,av,ie,lm,high.eq,high.w2,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,ie,lm,high.eq,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,ie,lm,high.eq,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.1,h.q.hi,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,ie,lm,high.eq,g0x0,g0x1,y]

theorem cashF128x68pe90c10bfa9:Rules53 .f 128 ⟨150812399,3000,-113902045,22433125,69771079,-92188204,-7712379,0,16460954,244014011,2294062,5752358,-47338985,30175061,3267607,1784321,964047⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -128 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·rcases splitGap53 h.modT (by decide) (0) with d1x0|d1x0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,uk,ez,ezr,l0,x0,y0,d0x0,d1x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hr,h.bi,h.so,h.cz,h.pay.pos,re,un,ez,ezr,t0,l0,x0,y0,d1x0]
   ·rcases step53 k (-1) with d1x0|d1x0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.q.hr,h.so,h.cz,h.pay.pos,ut,ez,t0,l0,x0,y0,d0x0,d1x0]
    ·rcases step53 r (0) with d2x0|d2x0
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,re,un,ezr,t0,l0,x0,y0,d1x0,d2x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.bi,h.cz,h.pay.pos,ut,ez,ezr,erz,t0,l0,x0,y0,d0x0,d2x0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,ut,ez,erz,t0,l0,x0,y0,d0x0,d0x1,d0x2]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,ut,ez,erz,t0,l0,x0,y0,d0x0,d0x1,d0x2]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,ut,ez,erz,t0,l0,x0,y0,d0x0,d0x1,d0x2]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.cz,h.pay.pos,ut,ez,erz,t0,l0,x0,y0,d0x0,d0x1,d0x2,d0x3]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,ut,ez,t0,l0,x0,y0,d0x0,d0x1,d0x2,d0x3]
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d0x0,d1x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,rb,ez,t0,y0,d0x0,d1x1]
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d0x0,d2x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d1x1,d2x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ez,ezr,t0,y0,d1x2,d1x3,d2x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,t0,y0,d0x0,d2x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,ezr,erz,t0,y0,d0x0,d2x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,t0,y0,d0x0,d1x2,d2x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,t0,y0,d0x0,d2x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,t0,y0,d0x0,d2x0]
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d0x0,d2x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d1x1,d2x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,t0,y0,d1x3,d2x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,d0x0,d2x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,t0,y0,d0x0,d2x1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ez,erz,t0,y0,d0x0,d1x3,d2x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,t0,y0,d0x0,d2x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,d0x0,d2x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ez,erz,t0,y0,d0x0,d1x2,d1x3]
    ·rcases h.noGPay with d2x0|⟨d2x0,d2x1⟩|d2x0
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,t0,d2x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d0x0,d2x0]
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d0x0,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d1x1,d3x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d0x0,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d1x1,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ezr,t0,y0,d1x3,d3x0,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,ezr,hz.hw,t0,y0,d0x0,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,t0,y0,d0x0,d4x1]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,hz.hw,t0,y0,d1x3,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,hz.hw,t0,y0,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,d0x0,d4x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d0x0,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d1x1,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ez,ezr,t0,y0,d1x3,d3x0,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,t0,y0,d0x0,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,t0,y0,d0x0,d4x1]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,t0,y0,d0x0,d1x3,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,t0,y0,d0x0,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,d0x0,d4x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,t0,y0,d0x0,d1x3,d3x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d0x0,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d1x1,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ez,ezr,t0,y0,d1x3,d3x0,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,ut,ez,ezr,hz.hw,t0,y0,d0x0,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,t0,y0,d0x0,d4x1]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,t0,y0,d0x0,d1x3,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,t0,y0,d0x0,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,d0x0,d4x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d0x0,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d1x1,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ez,ezr,t0,y0,d1x3,d3x0,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,d0x0,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,t0,y0,d0x0,d4x1]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,t0,y0,d0x0,d1x3,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,t0,y0,d0x0,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,d0x0,d4x0]
    ·rcases h.noGPay with d2x0|⟨d2x0,d2x1⟩|d2x0
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,t0,d2x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d0x0,d2x0]
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d0x0,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d1x1,d3x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d0x0,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d1x1,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ezr,t0,y0,d1x3,d3x0,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,ezr,hz.hw,t0,y0,d0x0,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,ezr,erz,t0,y0,d0x0,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,t0,y0,d0x0,d1x3,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,hz.hw,t0,y0,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,hz.hw,t0,y0,d4x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d0x0,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d1x1,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ez,ezr,t0,y0,d1x3,d3x1,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,t0,y0,d0x0,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,t0,y0,d0x0,d4x1]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,t0,y0,d0x0,d1x3,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,t0,y0,d0x0,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,d0x0,d4x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,t0,y0,d0x0,d1x3,d3x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d0x0,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d1x1,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ez,ezr,t0,y0,d1x3,d3x0,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,ut,ezr,erz,hz.hw,t0,y0,d0x0,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,t0,y0,d0x0,d4x1]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,t0,y0,d0x0,d1x3,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,t0,y0,d0x0,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,d0x0,d4x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d0x0,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d1x1,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ez,ezr,t0,y0,d1x3,d3x0,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,ut,ezr,erz,hz.hw,t0,y0,d0x0,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,t0,y0,d0x0,d4x1]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,t0,y0,d0x0,d1x3,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,t0,y0,d0x0,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,d0x0,d4x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d0x0,d1x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.floor,av,ezr,erz,t0,y0,d1x1]
  ·have tf:4*(k-r+w)≤ -128:=by omega
   rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·rcases splitGap53 h.q.hp (by decide) (15) with d2x0|d2x0
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ez,kwz,tf,d2x0]
     ·rcases splitMultiple53 hb0 (by decide) (-2) with d3x0|d3x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ut,ez,kwz,y0,d1x0,d3x0]
      ·rcases h.zeros60 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d1x0,d4x0]
       ·rcases step53 k (-1) with d5x0|d5x0
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.so,h.cz,h.pay.pos,ut,y0,d1x0,d2x0,d3x0,d5x0]
        ·rcases step53 a (1) with d6x0|d6x0
         ·rcases step53 r (32) with d7x0|d7x0
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pos,ut,y0,d0x0,d1x0,d2x0,d3x0,d5x0,d7x0]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,ut,y0,d0x0,d1x0,d3x0,d4x1,d6x0,d7x0]
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d7x0|d7x0
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,d6x0,d7x0]
          ·rcases step53 r (32) with d8x0|d8x0
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pos,ut,y0,d0x0,d1x0,d2x0,d3x0,d5x0,d8x0]
           ·rcases step53 w (0) with d9x0|d9x0
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,ut,y0,d0x0,d1x0,d3x0,d8x0,d9x0]
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,ut,ez,tf,y0,d1x0,d8x0,d9x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,h.pay.floor,ut,ez,tf,y0,d1x0,d4x1,d4x2]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.so,h.cz,ut,ez,tf,y0,d1x0,d4x1,d4x2,d4x3]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,h.pay.floor,ut,ez,tf,y0,d1x0,d4x1,d4x2]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.so,h.cz,ut,ez,tf,y0,d1x0,d4x1,d4x2,d4x3]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,ut,ez,tf,y0,d1x0,d4x1,d4x2,d4x3]
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases splitGap53 h.q.hp (by decide) (15) with d3x0|d3x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ez,kwz,tf,d3x0]
      ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d1x0,d2x0,d4x0]
       ·rcases splitMultiple53 hb0 (by decide) (-2) with d5x0|d5x0
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ez,kwz,y0,d2x0,d4x0,d5x0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ez,y0,d0x0,d2x0,d3x0,d4x0,d5x0]
     ·rcases splitGap53 h.q.hp (by decide) (15) with d3x0|d3x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ez,kwz,tf,d3x0]
      ·rcases step53 T (15) with d4x0|d4x0
       ·rcases h.neg hz with d5x0|⟨d5x0,d5x1⟩
        ·rcases step53 T (10) with d6x0|d6x0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,uk,ez,tf,y0,d0x0,d1x1,d2x0,d2x2,d3x0,d6x0]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.bi,h.cz,h.pay.pos,uk,ez,y0,d0x0,d1x1,d2x0,d2x2,d3x0,d5x0,d6x0]
        ·rcases splitGap53 h.modT (by decide) (3) with d6x0|d6x0
         ·rcases splitMultiple53 hb0 (by decide) (-2) with d7x0|d7x0
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,um,y0,d1x1,d2x2,d5x0,d5x1,d6x0,d7x0]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,um,y0,d0x0,d1x1,d2x2,d3x0,d5x0,d5x1,d6x0,d7x0]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d2x0,d4x0,d6x0]
       ·rcases h.neg hz with d5x0|⟨d5x0,d5x1⟩
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,h.pay.pos,uk,ez,y0,d0x0,d2x0,d3x0,d4x0,d5x0]
        ·rcases splitGap53 h.modT (by decide) (3) with d6x0|d6x0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[um,d4x0,d6x0]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,um,y0,d0x0,d3x0,d5x0,d5x1,d6x0]
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d0x0
    rcases h.neg hz with d1x0|⟨d1x0,d1x1⟩
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,tf,y0,d0x0,d0x3,d0x5,ve,d1x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,h.pay.pos,h.pay.pole.1,kz,tf,y0,d0x0,d0x5,ve,d1x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases hf with d1x0|d1x0
    ·rcases more (by omega) with d2x0|d2x0
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,ut,cm,hg,ie,z0x1,d0x0,d1x0,d2x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,ut,cm,hg,ie,z0x0,z0x1,d0x0,d2x0]
    ·rcases more (by omega) with d2x0|d2x0
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,ut,cm,hg,ie,z0x0,z0x1,d0x0,d2x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,ut,cm,hg,ie,z0x0,z0x1,d0x0,d2x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d0x0,d1x0]
    ·rcases hf with d2x0|d2x0
     ·rcases more (by omega) with d3x0|d3x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,av,cm,hg,ie,z0x1,d0x0,d2x0,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,um,cm,hg,ie,z0x0,z0x1,d0x0,d3x0]
     ·rcases more (by omega) with d3x0|d3x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,av,cm,hg,ie,z0x0,z0x1,d0x0,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,um,cm,hg,ie,z0x0,z0x1,d0x0,d3x0]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,ut,cm,hg,ie,gr,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with d0x0|d0x0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,hL,hX,wax0,wax1,d0x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,hL,hX,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax0,wax1,wax2,wax3,d0x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,wax2,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax0,wax1,wax2,wax3,d0x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,wax2,wax3,d0x0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hr,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ur,ie,hk,rv,g0x0,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hv.1,h.q.hr,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,ie,hs,lmu,xmu,g0x0,y,d0x0]
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,um,ut,cm,ie,hk,lmu,xmu,g0x0,y,d0x0,d1x0]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[g0x0,d2x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hr,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ur,ie,hk,rv,xmu,g0x0,y,d1x0,d1x1,d2x1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hr,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ur,ie,hk,rv,xmu,y,d1x0,d1x1,d2x0,d2x1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hr,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ur,cm,ie,hk,rv,xmu,y,d0x0,d1x0,d2x1]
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
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.hv.1,h.q.ha,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,la,hw,high.eq,wax0,wax1,wax2]
   ·rcases splitGap53 h.q.hp (by decide) (57) with d0x0|d0x0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,la,high.eq,wax0,wax1,d0x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,av,ie,high.eq,g0x0,wax0,wax1,d0x0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,high.eq,wax0,wax1,wax2,wax3]
   ·rcases step53 r (89) with d0x0|d0x0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,high.eq,wax0,wax1,wax2,d0x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,av,ie,high.eq,g0x0,wax0,wax1,wax2,d0x0]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d0x0,d1x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,d1x1]
    ·rcases splitGap53 h.q.hp (by decide) (42) with d1x0|d1x0
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.hv.1,h.q.ha,h.bi,h.cz,ut,ie,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x0,d0x3,d1x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3,d1x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.bi,h.cz,ut,ie,lm,high.eq,high.w2,high.w5,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax0,y7]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,ie,lm,high.eq,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,ie,lm,high.eq,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pos,h.pay.pole.1,av,ie,lm,la,high.eq,g0x0,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
