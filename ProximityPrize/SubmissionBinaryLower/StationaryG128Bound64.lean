import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem stG128range0x64 {P:ℤ} (hp0:128≤P):Rules53 .g P ⟨32703153,1351701,-29139949,6547841,8022734,-5139069,-3999576,0,225362,50,0,5000000000,-4204193,21,392457,2639,291833⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.so,h.cz,un,ezr,z0x0,z0x1,z0x2,z0x3,d0x0]
   ·rcases step53 k (-1) with d1x0|d1x0
    ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.so,h.cz,h.pay.pole.1,un,ezr,z0x0,z0x1,z0x2,z0x3,d1x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·linarith only[h.q.hc,h.q.hr,h.bi,h.cz,h.pay.pole.1,re,ut,erz,z0x0,z0x1,z0x2,z0x3,d1x0,d2x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pole.1,z0x0,z0x1,z0x2,z0x3,d0x1,d2x0,d2x1,d2x5,ve,vr]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,ut,erz,z0x0,z0x1,z0x2,z0x3,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,ut,erz,z0x0,z0x1,z0x2,z0x3,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,ut,erz,z0x0,z0x1,z0x2,z0x3,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,ut,erz,z0x0,z0x1,z0x2,z0x3,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,ut,erz,z0x0,z0x1,z0x2,z0x3,d0x1,d0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,un,ut,hmin,erz,z0x0,z0x1]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.bi,h.cz,un,ut,hmin,ezr,erz,hz.hw,z0x0,z0x1]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.bi,h.cz,un,ut,hmin,ezr,erz,hz.hw,z0x0,z0x1]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.so,h.cz,un,ut,hmin,ez,kz,kwz,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.q.hK,h.bi,h.so,h.cz,un,ut,uv,hmin,hg,z0x1,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.q.ha,h.q.hK,h.bi,h.so,h.cz,un,ut,av,hmin,hg,z0x1,d0x0]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,un,ut,uv,hmin,hg,z0x0,z0x1,d0x0]
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·rcases splitMultiple53 hwke (by decide) (85) with d2x0|d2x0
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hmin,hg,z0x0,d0x0,d2x0]
     ·rcases splitMultiple53 h.hd (by decide) (8) with d3x0|d3x0
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases h.bucket hg with d5x0|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.bi,h.so,h.cz,un,ut,ie,z0x0,z0x1,d1x0,d2x0,d3x0,d4x0,d5x0]
        ·linarith only[h.q.hL,h.q.he.2,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,un,ut,hmin,z0x0,z0x1,d0x0,d1x0,d4x0,d5x0,d5x1]
        ·linarith only[h.q.hL,h.q.he.2,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,un,ut,hmin,z0x0,z0x1,d0x0,d1x0,d4x0,d5x0,d5x1]
        ·linarith only[h.q.hL,h.q.he.2,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,un,ut,hmin,z0x0,z0x1,d0x0,d1x0,d4x0,d5x0,d5x1]
       ·rcases splitMultiple53 hwke (by decide) (86) with d5x0|d5x0
        ·linarith only[h.q.he.2,hmin,hg,z0x0,d0x0,d4x1,d4x3,d5x0]
        ·linarith only[h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,cm,z0x0,z0x1,d0x0,d1x0,d3x0,d4x0,d4x1,d4x5,d5x0]
      ·rcases splitMultiple53 hwke (by decide) (96) with d4x0|d4x0
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,z0x0,d0x0,d3x0,d4x0]
       ·rcases splitMultiple53 h.hd (by decide) (9) with d5x0|d5x0
        ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
         ·linarith only[h.q.hL,h.q.he.2,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,un,ut,cm,z0x0,z0x1,d0x0,d1x0,d4x0,d5x0,d6x0]
         ·linarith only[h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,cm,hg,z0x0,z0x1,d0x0,d1x0,d3x0,d6x0,d6x1,d6x5]
        ·rcases splitMultiple53 hwke (by decide) (107) with d6x0|d6x0
         ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,z0x0,d0x0,d5x0,d6x0]
         ·rcases splitMultiple53 h.hd (by decide) (10) with d7x0|d7x0
          ·linarith only[h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,un,ut,av,cm,hg,z0x0,z0x1,d0x0,d1x0,d6x0,d7x0]
          ·rcases step53 k (78) with d8x0|d8x0
           ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.so,h.cz,un,ut,hg,z0x0,z0x1,d0x0,d1x0,d7x0,d8x0]
           ·rcases splitMultiple53 h.hd (by decide) (11) with d9x0|d9x0
            ·linarith only[h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,un,ut,av,cm,hg,z0x0,z0x1,d0x0,d1x0,d8x0,d9x0]
            ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,un,ut,av,hg,z0x0,z0x1,d0x0,d1x0,d9x0]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,un,ut,av,cm,hmin,z0x0,z0x1,d0x0,d1x0]
  ·rcases hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[hmin,z0x0,d0x0]
   ·linarith only[h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,un,ut,uv,cm,hmin,gr,her,z0x0,z0x2,d0x1]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,uv,cm,hmin,gr,her,hw,z0x2,d0x0]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,uv,cm,hmin,gr,her,hw,z0x0,z0x2]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,uv,cm,hmin,gr,her,hw,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,un,ut,av,hmin,hg,hk,hX,lmu,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,un,ut,uv,hmin,hg,hk,lmu,xmu,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,un,ut,av,hmin,hg,hk,wax0,wax1,wax2,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,un,ut,uv,hmin,hg,hk,wax0,wax1,wax2,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,un,ut,av,hmin,hg,hk,lmu,wax0,wax2,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.bi,h.so,h.cz,un,ut,uv,hmin,hg,ie,hk,lmu,xmu,wax0,wax3,d0x0]
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases step53 w (1) with d1x0|d1x0
     ·rcases step53 e (0) with d2x0|d2x0
      ·linarith only[h.q.hc,h.q.hr,h.bi,h.cz,un,ut,uk,hmin,ie,hs,g0x0,wax0,wax1,wax2,d0x0,d2x0]
      ·rcases step53 b (0) with d3x0|d3x0
       ·linarith only[h.q.hc,h.q.hi,h.so,h.cz,re,un,ut,hmin,hs,g0x0,wax0,wax1,wax2,d0x0,d2x0,d3x0]
       ·linarith only[h.q.hc,h.bi,h.cz,re,un,ut,hmin,hk,g0x0,wax0,wax1,wax2,d0x0,d1x0,d2x0,d3x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,un,ut,hmin,hk,g0x0,wax0,wax1,wax2,d1x0]
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·linarith only[h.q.he.2,vr,d1x0]
     ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,hmin,ie,hk,g0x0,wax0,wax1,wax2,d0x0,d0x5,d1x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[h.q.he.2,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,un,ut,av,cm,hmin,hk,hL,hX,lmu,g0x0,y,d0x0]
   ·linarith only[h.q.he.2,h.bi,h.so,h.cz,re,un,ut,cm,hmin,ie,hk,rv,lmu,xmu,g0x0,y,d0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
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
   ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.so,h.cz,un,ut,hmin,hg,ie,la,hw,high.eq,wax0,wax1,wax2]
   ·rcases splitMultiple53 hgre (by decide) (-46) with d0x0|d0x0
    ·rcases splitMultiple53 h.hd (by decide) (8) with d1x0|d1x0
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.so,h.cz,un,ut,uv,ie,high.eq,g0x0,wax0,wax1,d0x0,d1x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,un,ut,av,hg,la,high.eq,wax0,wax1,d1x0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitMultiple53 hgre (by decide) (-44) with d2x0|d2x0
      ·rcases splitMultiple53 h.hd (by decide) (8) with d3x0|d3x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.so,h.cz,un,ut,ie,high.eq,g0x0,wax0,wax1,d1x0,d2x0,d3x0]
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d0x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,un,ut,hmin,hg,la,high.eq,wax0,wax1,d2x0]
     ·linarith only[h.q.he.2,hmin,hg,high.eq,wax0,d0x0,d1x1,d1x3]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,un,ut,av,hmin,hg,la,high.eq,wax0,wax1,wax2,wax3]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,un,ut,uv,hmin,hg,la,high.eq,wax0,wax1,wax2]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,uv,av,hmin,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x0]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,ut,hmin,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x1]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,hmin,lm,high.eq,g0x0,wax0,wax1,wax2,d0x1,d1x0]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,d0x2,d1x0,d1x1]
    ·linarith only[h.q.hc,h.q.hX,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,ut,hmin,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x1,d0x2]
    ·linarith only[h.q.hc,h.q.hX,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,ut,hmin,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x1,d0x2]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,un,ut,hmin,lm,high.eq,high.w2,high.w5,g0x0,wax0,y7]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,un,ut,hmin,lm,high.eq,high.w2,high.w5,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,un,ut,uv,hmin,la,high.eq,g0x0,g0x1,y,d0x0]
   ·linarith only[h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,un,ut,uv,hmin,la,high.eq,g0x0,g0x1,y,d0x0,d0x1]
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,av,hmin,lm,high.eq,high.w2,g0x0,g0x1,y,d0x0,d1x0,d2x0]
     ·rcases splitMultiple53 hkpe (by decide) (45) with d3x0|d3x0
      ·linarith only[h.q.he.1,h.q.ha,hmin,high.eq,g0x0,d0x0,d2x1,d3x0]
      ·rcases splitMultiple53 h.hd (by decide) (8) with d4x0|d4x0
       ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,h.pay.pole.1,ut,high.eq,g0x0,g0x1,y,d0x0,d1x0,d2x1,d2x2,d3x0,d4x0]
       ·rcases splitMultiple53 hrp (by decide) (-49) with d5x0|d5x0
        ·rcases splitMultiple53 h.hd (by decide) (9) with d6x0|d6x0
         ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,g0x0,d5x0,d6x0]
         ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,high.eq,g0x0,g0x1,y,d0x0,d1x0,d2x1,d2x2,d6x0]
        ·linarith only[h.q.hL,h.q.hX,h.bi,h.cz,h.pay.pole.1,ut,lm,high.eq,g0x0,g0x1,y,d0x0,d1x0,d2x1,d2x2,d4x0,d5x0]
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,hmin,lm,high.eq,g0x0,g0x1,y,d0x0,d1x0,d2x1]
     ·linarith only[h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,ut,hmin,ie,lm,high.eq,g0x0,g0x1,y,d0x0,d1x0,d2x1]
     ·linarith only[h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,ut,hmin,ie,lm,high.eq,g0x0,g0x1,y,d0x0,d1x0,d2x1]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,hmin,high.eq,high.w2,g0x0,g0x1,y,d0x0,d1x0,d1x1,d1x5]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,un,ut,uv,cm,hmin,la,high.eq,g0x0,y,d0x0]
   ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,un,ut,cm,hmin,la,high.eq,high.w2,g0x0,y,d0x0,d0x1,d0x2]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,un,ut,cm,hmin,lm,high.eq,high.w2,high.w5,g0x0,y,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,un,ut,hmin,lm,la,high.eq,high.w2,g0x0,g0x1,y]
theorem stG128high0x64 {P:ℤ} (hp0:128≤P):Rules53 .g P ⟨31351801,15676026,-24569925,5369850,6915713,-4480624,-3340829,0,188332,50,0,5000000000,-3594473,20,328055,0,253589⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,un,ut,ezr,erz,kz,z0x1,z0x3]
  ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,un,ut,hmin,ezr,erz,z0x0,z0x1]
  ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,un,ut,hmin,ezr,erz,hz.hw,z0x0,z0x1]
  ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,un,ut,hmin,ezr,erz,hz.hw,z0x0,z0x1]
  ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,un,ut,uv,hmin,ez,kz,kwz,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hK,h.bi,h.so,h.cz,un,ut,uv,hmin,hg,z0x1,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hK,h.bi,h.so,h.cz,un,ut,uv,av,hmin,hg,z0x1,d0x0]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,hmin,hg,z0x0,z0x1,d0x0]
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·rcases splitMultiple53 hwke (by decide) (86) with d2x0|d2x0
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,av,hmin,hg,z0x0,z0x1,d0x0,d2x0]
     ·rcases splitMultiple53 h.hd (by decide) (8) with d3x0|d3x0
      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,cm,z0x0,z0x1,d0x0,d2x0,d3x0]
      ·rcases splitGap53 h.q.hp (by decide) (79) with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,av,hg,z0x0,z0x1,d0x0,d3x0,d4x0]
       ·rcases splitMultiple53 h.hd (by decide) (9) with d5x0|d5x0
        ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,cm,z0x0,z0x1,d0x0,d4x0,d5x0]
        ·rcases step53 r (177) with d6x0|d6x0
         ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,av,hg,z0x0,z0x1,d0x0,d5x0,d6x0]
         ·rcases splitMultiple53 h.hd (by decide) (10) with d7x0|d7x0
          ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,cm,z0x0,z0x1,d0x0,d6x0,d7x0]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,hg,z0x0,z0x1,d0x0,d7x0]
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,cm,hmin,z0x0,z0x1,d0x0,d1x0]
  ·rcases hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[hmin,z0x0,d0x0]
   ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,cm,hmin,gr,her,z0x0,z0x2,d0x1]
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,uv,cm,hmin,gr,her,hw,z0x2,d0x0]
  ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,uv,cm,hmin,gr,her,hw,z0x0,z0x2]
  ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,uv,cm,hmin,gr,her,hw,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,hmin,hg,hs,hL,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,hmin,hg,hk,hL,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,hmin,hg,hs,wax0,wax1,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,hmin,hg,hk,wax0,wax1,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,hmin,hg,hs,lmu,wax0,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,hmin,hg,hk,lmu,wax0,wax3,d0x0]
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·linarith only[h.q.hc,h.q.hi,h.q.hr,h.q.hs,h.bi,h.cz,un,ut,ue,hmin,hs,g0x0,wax0,wax2,d0x0]
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·linarith only[h.q.he.2,vr,d1x0]
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,hmin,ie,hk,g0x0,wax0,wax2,d0x0,d0x5,d1x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,cm,hmin,hs,hL,lmu,g0x0,y,d0x0]
   ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,cm,hmin,hs,rv,lmu,g0x0,y,d0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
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
   ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.so,h.cz,un,ut,hmin,hg,ie,la,hw,high.eq,wax0,wax1,wax2]
   ·rcases splitMultiple53 hgre (by decide) (-46) with d0x0|d0x0
    ·rcases splitMultiple53 h.hd (by decide) (8) with d1x0|d1x0
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,ie,high.eq,g0x0,wax0,wax1,d0x0,d1x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,hg,high.eq,wax0,wax1,d1x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,av,hmin,hg,la,high.eq,wax0,wax1,d0x0]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,hmin,hg,high.eq,wax0,wax1,wax3]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,hmin,hg,high.eq,wax0,wax2]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.cz,uv,hmin,high.w2,high.w5,g0x0,wax0,wax1,wax2,d0x0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·linarith only[h.q.hc,h.q.hi,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,hmin,lm,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,hmin,high.eq,high.w2,g0x0,wax0,wax1,wax2,d1x0,d1x1,d1x5]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,hmin,lm,high.eq,g0x0,wax0,wax1,wax2,d1x0]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,d0x2,d1x0,d1x1]
    ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,hmin,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x1,d0x2]
    ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,hmin,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x1,d0x2]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.cz,uv,hmin,high.w2,high.w5,g0x0,wax0,y7,d0x0]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,hmin,lm,high.eq,g0x0,wax0,y7,d0x2,d1x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,hmin,high.eq,high.w2,g0x0,wax0,y7,d1x0,d1x1,d1x5]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,hmin,lm,high.eq,g0x0,wax0,y7,d1x0]
      ·linarith only[h.q.he.2,h.q.hi,high.w2,d0x2,d1x0,d1x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,hmin,ie,lm,high.eq,g0x0,wax0,y7,d0x1,d0x2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,hmin,ie,lm,high.eq,g0x0,wax0,y7,d0x1,d0x2]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,uv,hmin,high.w2,high.w5,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,hmin,high.eq,g0x0,g0x1,y,d0x0]
   ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,hmin,high.eq,g0x0,g0x1,y,d0x0,d0x1]
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,un,ut,hmin,lm,high.eq,g0x0,g0x1,y,d0x0,d1x0]
    ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·linarith only[d1x4,d2x0]
     ·rcases splitMultiple53 hrp (by decide) (-43) with d3x0|d3x0
      ·rcases splitMultiple53 h.hd (by decide) (8) with d4x0|d4x0
       ·linarith only[h.q.he.2,h.q.hv.2,high.eq,high.w2,g0x0,d1x0,d1x1,d3x0,d4x0]
       ·rcases splitMultiple53 hkpe (by decide) (52) with d5x0|d5x0
        ·linarith only[h.q.hi,ie,high.eq,high.w2,g0x0,d0x0,d1x0,d1x1,d4x0,d5x0]
        ·rcases splitMultiple53 h.hd (by decide) (9) with d6x0|d6x0
         ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,g0x1,y,d1x0,d1x1,d1x5,d5x0,d6x0]
         ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,g0x1,y,d0x0,d1x0,d1x1,d1x5,d6x0]
      ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,hmin,ie,high.eq,g0x0,g0x1,y,d0x0,d1x0,d1x1,d1x5,d3x0]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,d1x0,d1x1,d2x2]
     ·linarith only[ie,high.w2,d1x0,d1x1,d2x1]
     ·linarith only[ie,high.w2,d1x0,d1x1,d2x1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,cm,hmin,high.eq,g0x0,y,d0x0]
   ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,cm,hmin,la,high.eq,high.w2,g0x0,y,d0x0,d0x1]
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,uv,cm,hmin,high.w2,high.w5,g0x0,y,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,hmin,high.eq,high.w2,g0x0,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
