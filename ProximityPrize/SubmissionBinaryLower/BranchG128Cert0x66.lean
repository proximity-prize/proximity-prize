import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.FarkasCore
set_option Elab.async false

set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem upperG1280x66 {P:ℤ} (hp0:128≤P):Rules53 .g P ⟨31351801,15676026,-24569925,5401753,6883809,-12284962,-3330223,0,223327,15692015,0,5000000000,-3648014,20,348395,0,250498⟩:=by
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
  ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.cz,un,ut,ezr,erz,kz,z0x0,z0x1,z0x3]
  ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,un,ut,hmin,ezr,erz,z0x0,z0x1]
  ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,un,ut,hmin,ezr,erz,hz.hw,z0x0,z0x1]
  ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,un,ut,hmin,ezr,erz,hz.hw,z0x0,z0x1]
  ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.so,h.cz,un,ut,hmin,ez,kz,kwz,z0x0,z0x1]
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
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hK,h.bi,h.so,h.cz,un,ut,uv,hmin,hg,ie,z0x1,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hK,h.bi,h.so,h.cz,un,ut,uv,av,hmin,hg,ie,z0x1,d0x0]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,hmin,hg,ie,z0x0,z0x1,d0x0]
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·rcases splitMultiple53 hwke (by decide) (86) with d2x0|d2x0
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,un,ut,av,hmin,hg,z0x0,z0x1,d0x0,d2x0]
     ·rcases splitMultiple53 h.hd (by decide) (8) with d3x0|d3x0
      ·linarith only[h.q.hL,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,cm,ie,z0x0,z0x1,d0x0,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,hg,ie,z0x0,z0x1,d0x0,d3x0]
    ·linarith only[h.q.hL,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,cm,hmin,ie,z0x0,z0x1,d0x0,d1x0]
  ·rcases hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[hmin,z0x0,d0x0]
   ·linarith only[h.q.hi,h.bi,h.so,h.cz,un,ut,uv,cm,hmin,ie,gr,her,z0x0,z0x2,d0x1]
   ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,un,ut,uv,cm,hmin,ie,gr,her,hw,z0x2,d0x0]
  ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,un,ut,uv,cm,hmin,ie,gr,her,hw,z0x0,z0x2]
  ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,un,ut,uv,cm,hmin,ie,gr,her,hw,z0x0,z0x1]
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
    ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,hmin,hg,ie,hs,hL,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,hmin,hg,ie,hk,hL,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,hmin,hg,ie,hs,wax0,wax1,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,hmin,hg,ie,hk,wax0,wax1,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,hmin,hg,ie,hs,lmu,wax0,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,hmin,hg,ie,hk,lmu,wax0,wax3,d0x0]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.so,h.cz,un,ut,hmin,hs,rv,g0x0,wax0,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,cm,hmin,ie,hs,hL,lmu,g0x0,y,d0x0]
   ·linarith only[h.q.hi,h.bi,h.so,h.cz,un,ut,uv,cm,hmin,ie,hs,rv,lmu,g0x0,y,d0x0]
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
   ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hmin,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hmin,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hc,h.q.hv.1,h.so,h.cz,un,ut,av,hmin,hg,ie,la,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,hmin,hg,ie,high.eq,wax0,wax1]
   ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,hmin,hg,ie,high.eq,wax0,wax1,wax3]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,hmin,hg,ie,high.eq,wax0,wax2]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,uv,hmin,ie,lm,high.eq,high.w2,high.w5,g0x0,wax0,wax1,wax2,d0x0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,hmin,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x1,d1x0]
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pole.1,hmin,ie,high.eq,high.w2,g0x0,wax0,wax1,wax2,d1x0,d1x1,d1x5]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,yn,ya,hmin,lm,high.eq,g0x0,wax0,wax1,wax2,d0x1,d1x0]
     ·exfalso;linarith only[h.q.he.2,h.q.hi,high.w2,d0x2,d1x0,d1x1]
    ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,hmin,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x1,d0x2]
    ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,hmin,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x1,d0x2]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,uv,hmin,ie,lm,high.eq,high.w2,high.w5,g0x0,wax0,y7,d0x0]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,hmin,high.eq,high.w2,g0x0,wax0,y7,d0x1,d1x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,hmin,ie,high.eq,high.w2,g0x0,wax0,y7,d1x0,d1x1,d1x5]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,yn,ya,hmin,lm,high.eq,g0x0,wax0,y7,d0x1,d1x0]
      ·exfalso;linarith only[h.q.he.2,h.q.hi,high.w2,d0x2,d1x0,d1x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,hmin,ie,lm,high.eq,g0x0,wax0,y7,d0x1,d0x2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,hmin,ie,lm,high.eq,g0x0,wax0,y7,d0x1,d0x2]
    ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,un,ut,uv,hmin,ie,high.w2,high.w5,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.hL,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,hmin,ie,high.eq,g0x0,g0x1,y,d0x0]
   ·linarith only[h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,hmin,ie,high.eq,g0x0,g0x1,y,d0x0,d0x1]
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,un,ut,hmin,lm,high.eq,high.w2,g0x0,g0x1,y,d0x0,d1x0]
    ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,hmin,ie,high.eq,high.w2,g0x0,g0x1,y,d0x0,d1x0,d1x1,d1x5]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[h.q.hL,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,cm,hmin,ie,high.eq,g0x0,y,d0x0]
   ·linarith only[h.q.he.1,h.q.hi,h.bi,h.so,h.cz,un,ut,av,cm,hmin,ie,high.eq,high.w2,g0x0,y,d0x1]
   ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,un,ut,uv,cm,hmin,ie,high.w2,high.w5,g0x0,y,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,un,ut,av,hmin,ie,high.eq,high.w2,g0x0,g0x1,y]
theorem upperG1281x66 {P:ℤ} (hp0:128≤P):Rules53 .g P ⟨31351801,15676026,-24569925,5365409,6920154,-12284962,-3297484,0,150898,50,0,5000000000,-3590669,20,327308,0,253499⟩:=by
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
  ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.cz,un,ut,ezr,erz,kz,z0x0,z0x1,z0x3]
  ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,un,ut,hmin,ezr,erz,z0x0,z0x1]
  ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,un,ut,hmin,ezr,erz,hz.hw,z0x0,z0x1]
  ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,un,ut,hmin,ezr,erz,hz.hw,z0x0,z0x1]
  ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.so,h.cz,un,ut,hmin,ez,kz,kwz,z0x0,z0x1]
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
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.so,h.cz,un,ut,hmin,hg,z0x0,z0x1,d0x0,d3x0]
      ·exfalso;linarith only[h.q.he.2,hmin,hg,z0x0,d0x0,d2x0,d3x1,d3x3]
     ·rcases splitMultiple53 h.hd (by decide) (8) with d3x0|d3x0
      ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,z0x0,z0x1,d2x0,d3x0,d4x0]
       ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,hmin,z0x0,z0x1,d0x0,d4x0,d4x1]
       ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,hmin,z0x0,z0x1,d0x0,d4x0,d4x1]
       ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,hmin,z0x0,z0x1,d0x0,d4x0,d4x1]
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
   ·exfalso;linarith only[hmin,z0x0,d0x0]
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
    ·rcases step53 w (0) with d1x0|d1x0
     ·linarith only[h.q.hc,h.q.hi,h.q.hr,h.bi,h.cz,re,un,ut,hmin,hk,g0x0,wax0,wax2,d0x0,d1x0]
     ·rcases step53 k (0) with d2x0|d2x0
      ·rcases step53 b (0) with d3x0|d3x0
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.so,h.cz,un,ut,hmin,hs,g0x0,wax0,wax2,d1x0,d2x0,d3x0]
       ·linarith only[h.q.hc,h.q.he.2,h.bi,h.so,h.cz,re,un,ut,hmin,hk,g0x0,wax0,wax2,d0x0,d3x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,hmin,hk,g0x0,wax0,wax2,d0x0,d1x0,d2x0]
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·exfalso;linarith only[h.q.he.2,vr,d1x0]
     ·rcases step53 k (2) with d2x0|d2x0
      ·exfalso;linarith only[h.q.hi,ie,hk,d0x0,d0x3,d1x0,d2x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,hmin,hk,g0x0,wax0,wax2,d0x0,d0x5,d1x0,d2x0]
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
   ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hmin,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hmin,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.so,h.cz,un,ut,hmin,hg,la,hw,high.eq,wax0,wax1,wax2]
   ·rcases splitMultiple53 hgre (by decide) (-46) with d0x0|d0x0
    ·rcases splitMultiple53 h.hd (by decide) (8) with d1x0|d1x0
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,high.eq,g0x0,wax0,wax1,d0x0,d1x0]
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
     ·exfalso;linarith only[h.q.he.2,h.q.hi,high.w2,d0x2,d1x0,d1x1]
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
      ·exfalso;linarith only[h.q.he.2,h.q.hi,high.w2,d0x2,d1x0,d1x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,hmin,ie,lm,high.eq,g0x0,wax0,y7,d0x1,d0x2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,hmin,ie,lm,high.eq,g0x0,wax0,y7,d0x1,d0x2]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,uv,hmin,high.w2,high.w5,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,hmin,high.eq,g0x0,g0x1,y,d0x0]
   ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,hmin,high.eq,g0x0,g0x1,y,d0x0,d0x1]
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,av,hmin,lm,high.eq,g0x0,g0x1,y,d0x0,d1x0,d2x0]
     ·linarith only[h.q.hL,h.q.hi,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,hmin,lm,high.eq,g0x0,g0x1,y,d0x0,d1x0,d2x2]
     ·rcases splitMultiple53 hgre (by decide) (1) with d3x0|d3x0
      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,hmin,lm,high.eq,g0x0,g0x1,y,d0x0,d1x0,d3x0]
      ·exfalso;linarith only[h.q.he.2,h.q.ha,lm,high.eq,high.w2,d2x1,d3x0]
     ·linarith only[h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,ut,hmin,lm,high.eq,g0x0,g0x1,y,d0x0,d1x0,d2x1]
     ·linarith only[h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,ut,hmin,lm,high.eq,g0x0,g0x1,y,d0x0,d1x0,d2x1]
    ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·exfalso;linarith only[d1x4,d2x0]
     ·rcases splitMultiple53 hrp (by decide) (-43) with d3x0|d3x0
      ·rcases splitMultiple53 h.hd (by decide) (8) with d4x0|d4x0
       ·exfalso;linarith only[h.q.he.2,h.q.hv.2,high.eq,high.w2,g0x0,d1x0,d1x1,d3x0,d4x0]
       ·rcases splitMultiple53 hkpe (by decide) (52) with d5x0|d5x0
        ·exfalso;linarith only[h.q.hi,ie,high.eq,high.w2,g0x0,d0x0,d1x0,d1x1,d4x0,d5x0]
        ·rcases splitMultiple53 h.hd (by decide) (9) with d6x0|d6x0
         ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,g0x1,y,d1x0,d1x1,d1x5,d5x0,d6x0]
         ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,g0x1,y,d0x0,d1x0,d1x1,d1x5,d6x0]
      ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,hmin,ie,high.eq,g0x0,g0x1,y,d0x0,d1x0,d1x1,d1x5,d3x0]
     ·exfalso;linarith only[h.q.he.2,h.q.hi,high.w2,d1x0,d1x1,d2x2]
     ·exfalso;linarith only[ie,high.w2,d1x0,d1x1,d2x1]
     ·exfalso;linarith only[ie,high.w2,d1x0,d1x1,d2x1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,cm,hmin,high.eq,g0x0,y,d0x0]
   ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,cm,hmin,la,high.eq,high.w2,g0x0,y,d0x0,d0x1]
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,uv,cm,hmin,high.w2,high.w5,g0x0,y,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,hmin,high.eq,high.w2,g0x0,g0x1,y]
theorem planG128gapx66 {P:ℤ} (hp0:128≤P):Rules53 .g P ⟨73296875,31644963,-40885418,9973636,23064221,-11448876,-11202962,-5930454,705127,50,0,5000000000,-7159767,20,899566,0,395728⟩:=by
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
  ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.oddLimit,un,ut,ezr,erz,z0x0,z0x1,z0x3]
  ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.oddLimit,un,ut,ya,hmin,erz,z0x0,z0x1]
  ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.bi,h.cz,h.oddLimit,un,ut,hmin,ezr,erz,hz.hw,z0x0,z0x1]
  ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.bi,h.cz,h.oddLimit,un,ut,hmin,ezr,erz,hz.hw,z0x0,z0x1]
  ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.so,h.cz,h.oddLimit,un,ut,hmin,ez,kz,kwz,z0x0,z0x1]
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
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.q.hK,h.bi,h.so,h.cz,h.oddLimit,un,ut,hmin,hg,z0x1,d0x0,d1x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,un,uk,ya,hmin,hg,z0x1,d0x0,d1x0,d1x1]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,un,ut,av,ya,hmin,hg,z0x0,z0x1,d0x0]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.oddLimit,un,ut,uv,hmin,hg,z0x0,z0x1,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,un,ut,av,ya,hmin,hg,z0x0,z0x1,d0x0]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.oddLimit,un,ut,uv,hmin,hg,z0x0,z0x2,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,ya,hmin,hg,ie,ef,her,z0x2,d0x0]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.oddLimit,un,ut,uv,cm,hmin,ef,hw,z0x0,z0x2,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,uv,ya,hmin,hg,her,hw,z0x0,z0x2,d0x0]
  ·rcases hf with d0x0|d0x0
   ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.oddLimit,un,ut,uv,hmin,hw,z0x0,z0x1,d0x0,d1x0]
    ·linarith only[h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.oddLimit,un,ut,uv,hmin,ef,hw,z0x1,d0x0,d1x0,d1x1]
    ·linarith only[h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.oddLimit,un,ut,uv,cm,hmin,ef,hw,z0x1,d0x0,d1x0]
    ·linarith only[h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.oddLimit,un,ut,uv,hmin,ef,hw,z0x1,d0x0,d1x0,d1x1]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,uv,ya,hmin,hg,her,hw,z0x0,z0x1,d0x0]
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
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,un,ut,ya,hmin,hg,hs,hL,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.oddLimit,un,ut,uv,hmin,hg,hk,hL,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,un,ut,ya,hmin,hg,hs,wax0,wax1,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.oddLimit,un,ut,uv,hmin,hg,hk,wax0,wax1,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,un,ut,ya,hmin,hg,hs,lmu,wax0,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.oddLimit,un,ut,uv,hmin,hg,hk,lmu,wax0,wax3,d0x0]
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases step53 w (0) with d1x0|d1x0
     ·linarith only[h.q.hc,h.q.hi,h.q.hr,h.bi,h.cz,h.oddLimit,re,un,ut,hmin,hk,g0x0,wax0,wax2,d0x0,d1x0]
     ·rcases step53 b (0) with d2x0|d2x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.so,h.cz,un,ut,hmin,hs,g0x0,wax0,wax2,d1x0,d2x0,d3x0]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.so,h.cz,h.oddLimit,un,ut,hmin,hs,g0x0,wax0,wax2,d0x0,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.he.2,h.bi,h.so,h.cz,h.oddLimit,re,un,ut,hmin,hk,g0x0,wax0,wax2,d0x0,d2x0]
    ·have vr:=hv d0x0
     linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,ya,hmin,hk,g0x0,wax0,wax2,d0x0,d0x1,d0x5,vr]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[h.q.he.2,h.q.ha,h.b0,h.bi,h.so,h.cz,un,ut,av,ue,ya,cm,hmin,hs,lmu,g0x0,y,d0x0]
   ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.oddLimit,un,ut,uv,cm,hmin,hk,rv,lmu,g0x0,y,d0x0]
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
   ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hmin,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hmin,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.so,h.cz,un,ut,ya,hmin,hg,ie,la,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,un,ut,ya,hmin,hg,la,high.eq,wax0,wax1]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,un,ut,ya,hmin,hg,la,high.eq,wax0,wax1,wax3]
   ·rcases splitMultiple53 hkpe (by decide) (21) with d0x0|d0x0
    ·rcases splitMultiple53 htri (by decide) (6) with d1x0|d1x0
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.ha,h.bi,h.cz,un,ut,ya,hmin,hg,la,high.eq,wax0,wax2,d0x0,d1x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,un,ut,ya,hmin,hg,ie,wax0,wax2,d0x0,d1x0]
    ·rcases splitMultiple53 h.hd (by decide) (8) with d1x0|d1x0
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,high.eq,g0x0,wax0,wax2,d0x0,d1x0,d2x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,ya,high.eq,g0x0,wax0,wax2,d0x0,d1x0,d2x0]
     ·rcases splitMultiple53 hgre (by decide) (-7) with d2x0|d2x0
      ·rcases splitMultiple53 hkpe (by decide) (25) with d3x0|d3x0
       ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
        ·rcases h.highCash64 high with ⟨d5x0,d5x1⟩|d5x0|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
         ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,av,ya,hg,high.eq,wax0,wax2,d2x0,d3x0,d4x0,d5x0]
         ·rcases splitMultiple53 hgap (by decide) (22) with d6x0|d6x0
          ·rcases splitMultiple53 h.hd (by decide) (9) with d7x0|d7x0
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d8x0|d8x0
            ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.cz,un,ut,la,high.eq,g0x0,wax0,wax2,d2x0,d7x0,d8x0]
            ·exfalso;linarith only[ya,d5x0,d8x0]
           ·exfalso;linarith only[h.q.he.1,wax0,d3x0,d6x0,d7x0]
          ·rcases splitMultiple53 h.hd (by decide) (9) with d7x0|d7x0
           ·exfalso;linarith only[high.eq,g0x0,d2x0,d6x0,d7x0]
           ·exfalso;linarith only[h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,hg,ie,high.eq,wax0,d3x0,d7x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pole.1,ut,ya,hg,high.eq,wax0,wax2,d1x0,d5x1]
         ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.b0,h.so,hg,high.eq,wax0,d1x0,d3x0,d5x2]
        ·rcases splitMultiple53 hgap (by decide) (21) with d5x0|d5x0
         ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,ya,hg,ie,high.eq,wax0,wax2,d1x0,d4x0,d4x1,d4x5,d5x0]
         ·exfalso;linarith only[h.q.he.2,hg,high.eq,wax0,d3x0,d4x1,d4x3,d5x0]
       ·rcases splitMultiple53 hrp (by decide) (-24) with d4x0|d4x0
        ·rcases splitMultiple53 h.hd (by decide) (9) with d5x0|d5x0
         ·exfalso;linarith only[high.eq,g0x0,d2x0,d4x0,d5x0]
         ·rcases splitMultiple53 htri (by decide) (8) with d6x0|d6x0
          ·rcases splitMultiple53 hgap (by decide) (24) with d7x0|d7x0
           ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.so,h.cz,un,ut,ya,hg,la,high.eq,wax0,wax2,d5x0,d6x0,d7x0]
           ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,un,ut,ya,hg,la,high.eq,wax0,wax2,d6x0,d7x0]
          ·rcases splitMultiple53 h.hd (by decide) (10) with d7x0|d7x0
           ·rcases h.vCases with d8x0|⟨d8x0,d8x1,d8x2,d8x3,d8x4,d8x5⟩
            ·rcases h.highCash64 high with ⟨d9x0,d9x1⟩|d9x0|⟨d9x0,d9x1,d9x2,d9x3⟩|⟨d9x0,d9x1,d9x2,d9x3⟩
             ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,av,ya,high.eq,g0x0,wax0,wax2,d6x0,d7x0,d8x0,d9x0]
             ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,un,ut,ya,high.eq,g0x0,wax0,wax2,d4x0,d6x0,d7x0,d8x0,d9x0]
             ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pole.1,ut,ya,high.eq,g0x0,wax0,wax2,d4x0,d7x0,d9x1]
             ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.b0,h.so,hg,high.eq,wax0,d4x0,d9x2]
            ·exfalso;linarith only[h.q.he.2,hg,high.eq,wax0,d4x0,d7x0,d8x1,d8x3]
           ·rcases splitMultiple53 hgap (by decide) (26) with d8x0|d8x0
            ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,ya,hg,high.eq,wax0,wax2,d7x0,d8x0]
            ·rcases splitMultiple53 h.hd (by decide) (11) with d9x0|d9x0
             ·exfalso;linarith only[h.q.he.2,high.eq,g0x0,d6x0,d8x0,d9x0]
             ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d10x0|d10x0
              ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.cz,un,ut,hg,la,high.eq,wax0,wax2,d9x0,d10x0]
              ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,un,ut,ya,hg,high.eq,wax0,wax2,d9x0,d10x0]
        ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
         ·rcases h.highCash64 high with ⟨d6x0,d6x1⟩|d6x0|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩
          ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,av,ya,hg,high.eq,wax0,wax2,d3x0,d4x0,d5x0,d6x0]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,ya,hg,high.eq,wax0,wax2,d3x0,d4x0,d5x0,d6x0]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pole.1,ut,ya,hg,high.eq,wax0,wax2,d3x0,d6x1]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pole.1,ut,ya,hg,high.eq,wax0,wax2,d1x0,d6x2]
         ·rcases splitMultiple53 h.hd (by decide) (9) with d6x0|d6x0
          ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,ya,high.eq,g0x0,wax0,wax2,d3x0,d5x0,d5x1,d5x5,d6x0]
          ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,ya,hg,ie,high.eq,wax0,wax2,d4x0,d5x0,d5x1,d5x5,d6x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,un,ut,ya,hg,la,high.eq,wax0,wax2,d1x0,d2x0]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.cz,uv,ya,hmin,high.eq,high.w2,high.w5,g0x0,wax0,wax1,wax2,d0x0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitMultiple53 hgap (by decide) (21) with d2x0|d2x0
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,ya,hmin,high.eq,g0x0,wax0,wax1,wax2,d0x1,d0x2,d1x0,d2x0]
      ·rcases splitMultiple53 hkpe (by decide) (27) with d3x0|d3x0
       ·linarith only[h.q.hc,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,ya,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x2,d2x0,d3x0]
       ·rcases splitMultiple53 h.hd (by decide) (8) with d4x0|d4x0
        ·exfalso;linarith only[h.q.he.2,wax0,d2x0,d3x0,d4x0]
        ·rcases splitMultiple53 hkpe (by decide) (30) with d5x0|d5x0
         ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,ut,ya,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x1,d4x0,d5x0]
         ·rcases splitMultiple53 h.hd (by decide) (9) with d6x0|d6x0
          ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,ya,high.eq,g0x0,wax0,wax1,wax2,d0x1,d0x2,d1x0,d5x0,d6x0]
          ·rcases step53 e (0) with d7x0|d7x0
           ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,ya,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x1,d1x0,d6x0,d7x0]
           ·linarith only[h.q.hc,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,ya,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x2,d1x0,d6x0,d7x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,ya,hmin,high.eq,high.w2,g0x0,wax0,wax1,wax2,d1x0,d1x1,d1x5]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 r (85) with d2x0|d2x0
      ·exfalso;linarith only[h.q.he.2,h.q.ha,hmin,hg,lm,d0x1,d1x0,d2x0]
      ·rcases splitMultiple53 hgap (by decide) (21) with d3x0|d3x0
       ·rcases h.highCash64 high with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
        ·exfalso;linarith only[d0x0,d4x0]
        ·exfalso;linarith only[h.q.hi,hmin,hg,high.eq,d0x1,d0x2,d1x0,d3x0,d4x0]
        ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,ya,hmin,high.eq,g0x0,wax0,wax1,wax2,d0x1,d1x0,d4x1,d4x2]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
         ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,hmin,lm,high.eq,g0x0,wax0,wax1,wax2,d0x1,d1x0,d3x0,d5x0]
         ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,ya,hmin,high.eq,high.w5,g0x0,wax0,wax1,wax2,d0x1,d1x0,d5x0]
       ·rcases splitMultiple53 h.hd (by decide) (8) with d4x0|d4x0
        ·exfalso;linarith only[h.q.he.2,high.eq,g0x0,d2x0,d3x0,d4x0]
        ·rcases splitMultiple53 hrp (by decide) (-25) with d5x0|d5x0
         ·rcases splitMultiple53 h.hd (by decide) (9) with d6x0|d6x0
          ·exfalso;linarith only[h.q.he.2,h.q.ha,lm,high.eq,high.w2,g0x0,d0x1,d5x0,d6x0]
          ·rcases splitMultiple53 hgre (by decide) (1) with d7x0|d7x0
           ·rcases step53 k (133) with d8x0|d8x0
            ·exfalso;linarith only[h.q.he.2,lm,high.eq,g0x0,wax0,d0x1,d1x0,d6x0,d8x0]
            ·rcases splitMultiple53 h.hd (by decide) (10) with d9x0|d9x0
             ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,ya,high.eq,g0x0,wax0,wax1,wax2,d1x0,d8x0,d9x0]
             ·rcases splitMultiple53 hgap (by decide) (29) with d10x0|d10x0
              ·rcases h.highCash64 high with ⟨d11x0,d11x1⟩|d11x0|⟨d11x0,d11x1,d11x2,d11x3⟩|⟨d11x0,d11x1,d11x2,d11x3⟩
               ·exfalso;linarith only[d0x0,d11x0]
               ·exfalso;linarith only[h.q.hi,hg,high.eq,d0x1,d0x2,d1x0,d9x0,d10x0,d11x0]
               ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,ya,high.eq,g0x0,wax0,wax1,wax2,d0x1,d1x0,d9x0,d11x1,d11x2]
               ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d12x0|d12x0
                ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x1,d1x0,d9x0,d10x0,d12x0]
                ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,ya,high.eq,high.w5,g0x0,wax0,wax1,wax2,d0x1,d1x0,d9x0,d12x0]
              ·rcases splitMultiple53 h.hd (by decide) (11) with d11x0|d11x0
               ·exfalso;linarith only[high.eq,g0x0,d7x0,d10x0,d11x0]
               ·rcases splitMultiple53 hrp (by decide) (-33) with d12x0|d12x0
                ·rcases splitMultiple53 hkpe (by decide) (41) with d13x0|d13x0
                 ·exfalso;linarith only[h.q.ha,lm,high.eq,high.w2,g0x0,wax0,d0x1,d7x0,d12x0,d13x0]
                 ·rcases h.highCash64 high with ⟨d14x0,d14x1⟩|d14x0|⟨d14x0,d14x1,d14x2,d14x3⟩|⟨d14x0,d14x1,d14x2,d14x3⟩
                  ·exfalso;linarith only[d0x0,d14x0]
                  ·rcases splitMultiple53 htri (by decide) (0) with d15x0|d15x0
                   ·rcases splitMultiple53 h.hd (by decide) (12) with d16x0|d16x0
                    ·exfalso;linarith only[h.q.he.2,high.eq,wax0,d12x0,d13x0,d16x0]
                    ·rcases step53 k (173) with d17x0|d17x0
                     ·exfalso;linarith only[h.q.he.2,lm,high.eq,g0x0,wax0,d0x1,d1x0,d16x0,d17x0]
                     ·rcases splitMultiple53 h.hd (by decide) (13) with d18x0|d18x0
                      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,ya,high.eq,g0x0,wax0,wax1,wax2,d1x0,d17x0,d18x0]
                      ·rcases splitMultiple53 hkpe (by decide) (47) with d19x0|d19x0
                       ·exfalso;linarith only[h.q.hi,h.q.ha,lm,high.eq,g0x0,wax0,d0x1,d1x0,d18x0,d19x0]
                       ·rcases splitMultiple53 h.hd (by decide) (14) with d20x0|d20x0
                        ·exfalso;linarith only[h.q.he.2,hg,high.eq,wax0,d15x0,d19x0,d20x0]
                        ·rcases splitMultiple53 hrp (by decide) (-41) with d21x0|d21x0
                         ·rcases splitMultiple53 hkpe (by decide) (51) with d22x0|d22x0
                          ·exfalso;linarith only[h.q.ha,lm,high.eq,high.w2,g0x0,wax0,d0x1,d7x0,d21x0,d22x0]
                          ·rcases splitMultiple53 h.hd (by decide) (15) with d23x0|d23x0
                           ·exfalso;linarith only[h.q.he.2,high.eq,wax0,d21x0,d22x0,d23x0]
                           ·rcases step53 w (341) with d24x0|d24x0
                            ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,ya,hg,high.eq,wax0,wax1,wax2,d1x0,d23x0,d24x0]
                            ·rcases splitMultiple53 h.hd (by decide) (16) with d25x0|d25x0
                             ·exfalso;linarith only[h.q.he.2,lm,high.eq,g0x0,d0x1,d1x0,d15x0,d24x0,d25x0]
                             ·rcases splitMultiple53 hrp (by decide) (-46) with d26x0|d26x0
                              ·rcases splitMultiple53 h.hd (by decide) (17) with d27x0|d27x0
                               ·exfalso;linarith only[high.eq,g0x0,d7x0,d26x0,d27x0]
                               ·rcases splitMultiple53 hrp (by decide) (-49) with d28x0|d28x0
                                ·rcases splitMultiple53 hkpe (by decide) (61) with d29x0|d29x0
                                 ·exfalso;linarith only[h.q.ha,lm,high.eq,high.w2,g0x0,wax0,d0x1,d7x0,d28x0,d29x0]
                                 ·rcases splitMultiple53 h.hd (by decide) (18) with d30x0|d30x0
                                  ·exfalso;linarith only[h.q.he.2,high.eq,wax0,d28x0,d29x0,d30x0]
                                  ·rcases step53 k (253) with d31x0|d31x0
                                   ·exfalso;linarith only[h.q.he.2,lm,high.eq,g0x0,wax0,d0x1,d1x0,d30x0,d31x0]
                                   ·rcases splitMultiple53 h.hd (by decide) (19) with d32x0|d32x0
                                    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,ya,high.eq,g0x0,wax0,wax1,wax2,d1x0,d31x0,d32x0]
                                    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,ya,lm,high.eq,g0x0,wax0,wax1,wax2,d1x0,d7x0,d32x0]
                                ·exfalso;linarith only[h.q.hi,hg,d0x1,d1x0,d15x0,d27x0,d28x0]
                              ·exfalso;linarith only[h.q.hi,hg,d0x1,d1x0,d15x0,d25x0,d26x0]
                         ·exfalso;linarith only[h.q.hi,hg,d0x1,d1x0,d15x0,d20x0,d21x0]
                   ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,ya,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d12x0,d14x0,d15x0]
                  ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,ya,high.eq,g0x0,wax0,wax1,wax2,d0x1,d1x0,d12x0,d14x1,d14x2]
                  ·rcases splitMultiple53 h.hd (by decide) (12) with d15x0|d15x0
                   ·exfalso;linarith only[h.q.he.2,high.eq,wax0,d12x0,d13x0,d15x0]
                   ·rcases splitMultiple53 hgap (by decide) (34) with d16x0|d16x0
                    ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,ya,high.eq,high.w5,g0x0,wax0,wax1,wax2,d0x1,d1x0,d15x0,d16x0]
                    ·rcases splitMultiple53 h.hd (by decide) (13) with d17x0|d17x0
                     ·exfalso;linarith only[h.q.he.2,lm,high.w5,g0x0,d0x1,d1x0,d14x1,d16x0,d17x0]
                     ·rcases step53 w (299) with d18x0|d18x0
                      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,ya,hg,high.eq,wax0,wax1,wax2,d1x0,d14x1,d17x0,d18x0]
                      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d19x0|d19x0
                       ·rcases splitMultiple53 h.hd (by decide) (14) with d20x0|d20x0
                        ·linarith only[h.q.hc,h.q.he.2,h.bi,h.cz,h.pay.pole.1,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x1,d1x0,d18x0,d19x0,d20x0]
                        ·rcases splitMultiple53 htri (by decide) (1) with d21x0|d21x0
                         ·linarith only[h.q.hc,h.q.he.2,h.bi,h.cz,h.pay.pole.1,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d1x0,d14x1,d19x0,d20x0,d21x0]
                         ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,lm,high.eq,high.w5,g0x0,wax0,wax1,wax2,d1x0,d19x0,d20x0,d21x0]
                       ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,ya,high.eq,high.w5,g0x0,wax0,wax1,wax2,d0x1,d1x0,d17x0,d19x0]
                ·rcases h.highCash64 high with ⟨d13x0,d13x1⟩|d13x0|⟨d13x0,d13x1,d13x2,d13x3⟩|⟨d13x0,d13x1,d13x2,d13x3⟩
                 ·exfalso;linarith only[d0x0,d13x0]
                 ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,ya,hg,high.eq,wax0,wax1,wax2,d0x1,d1x0,d11x0,d12x0,d13x0]
                 ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,ya,high.eq,g0x0,wax0,wax1,wax2,d0x1,d1x0,d11x0,d13x1,d13x2]
                 ·rcases splitMultiple53 htri (by decide) (1) with d14x0|d14x0
                  ·linarith only[h.q.hc,h.q.he.2,h.bi,h.cz,h.pay.pole.1,ut,ya,lm,high.eq,g0x0,wax0,wax1,wax2,d1x0,d11x0,d13x1,d14x0]
                  ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d15x0|d15x0
                   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d1x0,d11x0,d14x0,d15x0]
                   ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,ya,high.eq,high.w5,g0x0,wax0,wax1,wax2,d0x1,d1x0,d11x0,d15x0]
           ·exfalso;linarith only[h.q.he.2,h.q.ha,lm,high.eq,high.w2,d0x1,d7x0]
         ·rcases h.highCash64 high with ⟨d6x0,d6x1⟩|d6x0|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩
          ·exfalso;linarith only[d0x0,d6x0]
          ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,ya,hg,high.eq,wax0,wax1,wax2,d0x1,d1x0,d4x0,d5x0,d6x0]
          ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,ya,high.eq,g0x0,wax0,wax1,wax2,d0x1,d1x0,d4x0,d6x1,d6x2]
          ·rcases splitMultiple53 hgre (by decide) (-1) with d7x0|d7x0
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d8x0|d8x0
            ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x1,d1x0,d4x0,d7x0,d8x0]
            ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,ya,high.eq,high.w5,g0x0,wax0,wax1,wax2,d0x1,d1x0,d4x0,d8x0]
           ·linarith only[h.q.hc,h.q.he.2,h.bi,h.cz,h.pay.pole.1,ut,ya,lm,high.eq,g0x0,wax0,wax1,wax2,d1x0,d4x0,d6x1,d7x0]
     ·exfalso;linarith only[h.q.he.2,h.q.hi,high.w2,d0x2,d1x0,d1x1]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,ya,hmin,lm,high.eq,g0x0,wax0,wax1,wax2,d0x1,d0x2,d1x0]
     ·exfalso;linarith only[ie,high.w2,d0x1,d1x0,d1x1]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,ya,hmin,lm,high.eq,g0x0,wax0,wax1,wax2,d0x1,d0x2,d1x0]
     ·exfalso;linarith only[ie,high.w2,d0x1,d1x0,d1x1]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,uv,ya,hmin,ie,high.eq,high.w2,high.w5,g0x0,wax0,y7,d0x0]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,ya,hmin,lm,high.eq,g0x0,wax0,y7,d0x2,d1x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,ya,hmin,high.eq,high.w2,g0x0,wax0,y7,d1x0,d1x1,d1x5]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases step53 r (85) with d2x0|d2x0
       ·exfalso;linarith only[h.q.he.2,h.q.ha,hmin,hg,lm,d0x1,d1x0,d2x0]
       ·rcases splitMultiple53 hgap (by decide) (21) with d3x0|d3x0
        ·rcases h.highCash64 high with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
         ·exfalso;linarith only[d0x0,d4x0]
         ·exfalso;linarith only[h.q.hi,hmin,hg,high.eq,d0x1,d0x2,d1x0,d3x0,d4x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,ya,hmin,high.eq,g0x0,wax0,y7,d0x1,d1x0,d4x1,d4x2]
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
          ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,hmin,lm,high.eq,g0x0,wax0,y7,d0x1,d1x0,d3x0,d5x0]
          ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,ya,hmin,high.eq,high.w5,g0x0,wax0,y7,d0x1,d1x0,d5x0]
        ·rcases splitMultiple53 h.hd (by decide) (8) with d4x0|d4x0
         ·exfalso;linarith only[h.q.he.2,high.eq,g0x0,d2x0,d3x0,d4x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,ya,lm,high.eq,g0x0,wax0,y7,d1x0,d4x0]
      ·exfalso;linarith only[h.q.he.2,h.q.hi,high.w2,d0x2,d1x0,d1x1]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,ya,hmin,lm,high.eq,g0x0,wax0,y7,d0x1,d0x2,d1x0]
      ·exfalso;linarith only[ie,high.w2,d0x1,d1x0,d1x1]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,ya,hmin,lm,high.eq,g0x0,wax0,y7,d0x1,d0x2,d1x0]
      ·exfalso;linarith only[ie,high.w2,d0x1,d1x0,d1x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,uv,ya,hmin,high.eq,high.w2,high.w5,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,un,ut,ya,hmin,la,high.eq,g0x0,g0x1,y,d0x0]
   ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,un,ut,ya,hmin,la,high.eq,g0x0,g0x1,y,d0x0,d0x1]
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,av,ya,hmin,lm,high.eq,g0x0,g0x1,y,d0x0,d1x0,d2x0]
     ·rcases step53 e (0) with d3x0|d3x0
      ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,ya,hmin,high.eq,high.w2,g0x0,g0x1,y,d0x0,d1x0,d2x1,d3x0]
      ·linarith only[h.q.hL,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,ya,hmin,high.eq,g0x0,g0x1,y,d0x0,d1x0,d2x1,d2x2,d3x0]
     ·rcases splitMultiple53 hgre (by decide) (1) with d3x0|d3x0
      ·rcases step53 k (181) with d4x0|d4x0
       ·exfalso;linarith only[h.q.he.2,hmin,lm,high.eq,g0x0,d0x0,d1x0,d2x1,d4x0]
       ·rcases splitMultiple53 h.hd (by decide) (8) with d5x0|d5x0
        ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,ya,lm,high.eq,g0x0,g0x1,y,d1x0,d3x0,d4x0,d5x0]
        ·rcases splitMultiple53 hrp (by decide) (-49) with d6x0|d6x0
         ·rcases splitMultiple53 h.hd (by decide) (9) with d7x0|d7x0
          ·exfalso;linarith only[high.eq,g0x0,d3x0,d6x0,d7x0]
          ·rcases splitMultiple53 hrp (by decide) (-54) with d8x0|d8x0
           ·rcases splitMultiple53 h.hd (by decide) (10) with d9x0|d9x0
            ·exfalso;linarith only[high.eq,g0x0,d3x0,d8x0,d9x0]
            ·rcases step53 k (249) with d10x0|d10x0
             ·exfalso;linarith only[h.q.he.2,lm,high.eq,g0x0,d0x0,d1x0,d2x1,d9x0,d10x0]
             ·rcases splitMultiple53 h.hd (by decide) (11) with d11x0|d11x0
              ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,ya,lm,high.eq,g0x0,g0x1,y,d1x0,d3x0,d10x0,d11x0]
              ·rcases splitMultiple53 hkpe (by decide) (68) with d12x0|d12x0
               ·exfalso;linarith only[h.q.hi,h.q.ha,lm,high.eq,high.w2,g0x0,d0x0,d2x1,d11x0,d12x0]
               ·rcases h.highCash64 high with ⟨d13x0,d13x1⟩|d13x0|⟨d13x0,d13x1,d13x2,d13x3⟩|⟨d13x0,d13x1,d13x2,d13x3⟩
                ·exfalso;linarith only[d2x0,d13x0]
                ·rcases splitMultiple53 htri (by decide) (0) with d14x0|d14x0
                 ·rcases splitMultiple53 h.hd (by decide) (12) with d15x0|d15x0
                  ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,ya,lm,high.eq,g0x0,g0x1,y,d1x0,d12x0,d14x0,d15x0]
                  ·rcases splitMultiple53 hgap (by decide) (69) with d16x0|d16x0
                   ·exfalso;linarith only[h.q.hi,high.eq,g0x0,d1x0,d2x1,d14x0,d15x0,d16x0]
                   ·rcases splitMultiple53 h.hd (by decide) (13) with d17x0|d17x0
                    ·exfalso;linarith only[high.eq,g0x0,d3x0,d16x0,d17x0]
                    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,ya,lm,high.eq,g0x0,g0x1,y,d0x0,d1x0,d3x0,d17x0]
                 ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,ya,high.eq,g0x0,g0x1,y,d0x0,d1x0,d2x2,d12x0,d13x0,d14x0]
                ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,ya,high.eq,g0x0,g0x1,y,d0x0,d1x0,d2x1,d11x0,d13x1,d13x2]
                ·rcases splitMultiple53 hgre (by decide) (-1) with d14x0|d14x0
                 ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d15x0|d15x0
                  ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,lm,high.eq,g0x0,g0x1,y,d0x0,d1x0,d2x1,d12x0,d14x0,d15x0]
                  ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,ya,high.eq,high.w5,g0x0,g0x1,y,d0x0,d1x0,d2x1,d11x0,d15x0]
                 ·linarith only[h.q.hL,h.q.he.2,h.bi,h.cz,h.pay.pole.1,ut,ya,lm,high.eq,g0x0,g0x1,y,d0x0,d1x0,d12x0,d13x1,d14x0]
           ·rcases h.highCash64 high with ⟨d9x0,d9x1⟩|d9x0|⟨d9x0,d9x1,d9x2,d9x3⟩|⟨d9x0,d9x1,d9x2,d9x3⟩
            ·exfalso;linarith only[d2x0,d9x0]
            ·exfalso;linarith only[h.q.hi,high.eq,g0x0,d1x0,d2x1,d2x2,d7x0,d8x0,d9x0]
            ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,ya,high.eq,g0x0,g0x1,y,d0x0,d1x0,d2x1,d7x0,d9x1,d9x2]
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d10x0|d10x0
             ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,lm,high.eq,g0x0,g0x1,y,d0x0,d1x0,d2x1,d7x0,d8x0,d10x0]
             ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,ya,high.eq,high.w5,g0x0,g0x1,y,d0x0,d1x0,d2x1,d7x0,d10x0]
         ·rcases h.highCash64 high with ⟨d7x0,d7x1⟩|d7x0|⟨d7x0,d7x1,d7x2,d7x3⟩|⟨d7x0,d7x1,d7x2,d7x3⟩
          ·exfalso;linarith only[d2x0,d7x0]
          ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,ya,high.eq,g0x0,g0x1,y,d0x0,d1x0,d2x1,d5x0,d6x0,d7x0]
          ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,ya,high.eq,g0x0,g0x1,y,d0x0,d1x0,d2x1,d5x0,d7x1,d7x2]
          ·rcases splitMultiple53 htri (by decide) (1) with d8x0|d8x0
           ·linarith only[h.q.hL,h.q.he.2,h.bi,h.cz,h.pay.pole.1,ut,ya,lm,high.eq,g0x0,g0x1,y,d0x0,d1x0,d5x0,d7x1,d8x0]
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d9x0|d9x0
            ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,lm,high.eq,high.w5,g0x0,g0x1,y,d0x0,d1x0,d5x0,d8x0,d9x0]
            ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,ya,high.eq,high.w5,g0x0,g0x1,y,d0x0,d1x0,d2x1,d5x0,d9x0]
      ·exfalso;linarith only[h.q.he.2,h.q.ha,lm,high.eq,high.w2,d2x1,d3x0]
     ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,ya,hmin,lm,high.eq,g0x0,g0x1,y,d0x0,d1x0,d2x1,d2x2]
     ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,ya,hmin,lm,high.eq,g0x0,g0x1,y,d0x0,d1x0,d2x1,d2x2]
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,ya,hmin,high.eq,high.w2,g0x0,g0x1,y,d0x0,d1x0,d1x1,d1x5]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,un,ut,ya,cm,hmin,la,high.eq,g0x0,y,d0x0]
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases splitMultiple53 hgap (by decide) (64) with d2x0|d2x0
     ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,av,ya,cm,hmin,lm,g0x0,y,d0x0,d0x1,d1x0,d2x0,d3x0]
      ·rcases h.mains60 high with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
       ·linarith only[h.q.hi,h.bi,h.so,h.cz,av,ya,cm,hmin,lm,g0x0,y,d0x0,d0x1,d1x0,d2x0,d3x0,d4x0]
       ·rcases step53 e (0) with d5x0|d5x0
        ·linarith only[h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,ut,ya,cm,hmin,high.eq,g0x0,y,d0x0,d0x1,d1x0,d2x0,d5x0]
        ·linarith only[h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,ya,cm,hmin,high.eq,g0x0,y,d0x0,d0x1,d1x0,d2x0,d3x0,d5x0]
       ·linarith only[h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,ya,cm,hmin,high.eq,g0x0,y,d0x0,d0x1,d1x0,d2x0,d3x0,d4x1]
       ·exfalso;linarith only[h.q.hv.1,ie,lm,high.eq,d3x0,d4x1]
       ·exfalso;linarith only[h.q.hv.1,ie,lm,high.eq,d3x0,d4x1]
      ·linarith only[h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,ut,ya,cm,hmin,high.eq,g0x0,y,d0x0,d0x1,d1x0,d3x1,d3x2]
      ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pole.1,ut,ya,cm,hmin,high.eq,g0x0,y,d0x0,d0x1,d3x1]
     ·rcases splitMultiple53 h.hd (by decide) (8) with d3x0|d3x0
      ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,high.eq,g0x0,d2x0,d3x0]
      ·rcases splitMultiple53 hgap (by decide) (72) with d4x0|d4x0
       ·rcases h.highCash64 high with ⟨d5x0,d5x1⟩|d5x0|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
        ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,av,ya,cm,lm,g0x0,y,d0x0,d0x1,d1x0,d3x0,d4x0,d5x0]
        ·rcases h.mains60 high with ⟨d6x0,d6x1⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
         ·linarith only[h.q.hi,h.bi,h.so,h.cz,av,ya,cm,lm,g0x0,y,d0x0,d0x1,d1x0,d3x0,d4x0,d5x0,d6x0]
         ·linarith only[h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,ut,ya,cm,lm,g0x0,y,d0x0,d0x1,d1x0,d3x0,d4x0,d6x2]
         ·linarith only[h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,ya,cm,high.eq,g0x0,y,d0x0,d0x1,d1x0,d3x0,d4x0,d5x0,d6x1]
         ·exfalso;linarith only[h.q.hv.1,ie,lm,high.eq,d5x0,d6x1]
         ·exfalso;linarith only[h.q.hv.1,ie,lm,high.eq,d5x0,d6x1]
        ·linarith only[h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,ut,ya,cm,high.eq,g0x0,y,d0x0,d0x1,d1x0,d3x0,d5x1,d5x2]
        ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pole.1,ut,ya,cm,high.eq,g0x0,y,d0x0,d0x1,d3x0,d5x1]
       ·rcases splitMultiple53 h.hd (by decide) (9) with d5x0|d5x0
        ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,high.eq,g0x0,d4x0,d5x0]
        ·rcases splitMultiple53 hgap (by decide) (80) with d6x0|d6x0
         ·rcases h.highCash64 high with ⟨d7x0,d7x1⟩|d7x0|⟨d7x0,d7x1,d7x2,d7x3⟩|⟨d7x0,d7x1,d7x2,d7x3⟩
          ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,av,ya,cm,lm,g0x0,y,d0x0,d0x1,d1x0,d5x0,d6x0,d7x0]
          ·rcases h.mains60 high with ⟨d8x0,d8x1⟩|⟨d8x0,d8x1,d8x2,d8x3⟩|⟨d8x0,d8x1,d8x2,d8x3⟩|⟨d8x0,d8x1,d8x2,d8x3,d8x4⟩|⟨d8x0,d8x1,d8x2,d8x3,d8x4⟩
           ·linarith only[h.q.hi,h.bi,h.so,h.cz,av,ya,cm,lm,g0x0,y,d0x0,d0x1,d1x0,d5x0,d6x0,d7x0,d8x0]
           ·linarith only[h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,ut,ya,cm,lm,g0x0,y,d0x0,d0x1,d1x0,d5x0,d6x0,d8x2]
           ·linarith only[h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,ya,cm,high.eq,g0x0,y,d0x0,d0x1,d1x0,d5x0,d6x0,d7x0,d8x1]
           ·exfalso;linarith only[h.q.hv.1,ie,lm,high.eq,d7x0,d8x1]
           ·exfalso;linarith only[h.q.hv.1,ie,lm,high.eq,d7x0,d8x1]
          ·linarith only[h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,ut,ya,cm,high.eq,g0x0,y,d0x0,d0x1,d1x0,d5x0,d7x1,d7x2]
          ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pole.1,ut,ya,cm,high.eq,g0x0,y,d0x0,d0x1,d5x0,d7x1]
         ·rcases splitMultiple53 h.hd (by decide) (10) with d7x0|d7x0
          ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,high.eq,g0x0,d6x0,d7x0]
          ·rcases splitMultiple53 hgap (by decide) (88) with d8x0|d8x0
           ·rcases h.highCash64 high with ⟨d9x0,d9x1⟩|d9x0|⟨d9x0,d9x1,d9x2,d9x3⟩|⟨d9x0,d9x1,d9x2,d9x3⟩
            ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,av,ya,cm,lm,g0x0,y,d0x0,d0x1,d1x0,d7x0,d8x0,d9x0]
            ·rcases h.mains60 high with ⟨d10x0,d10x1⟩|⟨d10x0,d10x1,d10x2,d10x3⟩|⟨d10x0,d10x1,d10x2,d10x3⟩|⟨d10x0,d10x1,d10x2,d10x3,d10x4⟩|⟨d10x0,d10x1,d10x2,d10x3,d10x4⟩
             ·linarith only[h.q.hi,h.bi,h.so,h.cz,av,ya,cm,lm,g0x0,y,d0x0,d0x1,d1x0,d7x0,d8x0,d9x0,d10x0]
             ·linarith only[h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,ut,ya,cm,lm,g0x0,y,d0x0,d0x1,d1x0,d7x0,d8x0,d10x2]
             ·linarith only[h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,ya,cm,high.eq,g0x0,y,d0x0,d0x1,d1x0,d7x0,d8x0,d9x0,d10x1]
             ·exfalso;linarith only[h.q.hv.1,ie,lm,high.eq,d9x0,d10x1]
             ·exfalso;linarith only[h.q.hv.1,ie,lm,high.eq,d9x0,d10x1]
            ·linarith only[h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,ut,ya,cm,high.eq,g0x0,y,d0x0,d0x1,d1x0,d7x0,d9x1,d9x2]
            ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pole.1,ut,ya,cm,high.eq,g0x0,y,d0x0,d0x1,d7x0,d9x1]
           ·rcases splitMultiple53 h.hd (by decide) (11) with d9x0|d9x0
            ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,high.eq,g0x0,d8x0,d9x0]
            ·rcases splitMultiple53 hgap (by decide) (96) with d10x0|d10x0
             ·rcases h.highCash64 high with ⟨d11x0,d11x1⟩|d11x0|⟨d11x0,d11x1,d11x2,d11x3⟩|⟨d11x0,d11x1,d11x2,d11x3⟩
              ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,av,ya,cm,lm,g0x0,y,d0x0,d0x1,d1x0,d9x0,d10x0,d11x0]
              ·linarith only[h.q.hi,h.bi,h.so,h.cz,un,ut,ya,cm,lm,g0x0,y,d0x0,d0x1,d1x0,d9x0,d10x0,d11x0]
              ·linarith only[h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,ut,ya,cm,high.eq,g0x0,y,d0x0,d0x1,d1x0,d9x0,d11x1,d11x2]
              ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pole.1,ut,ya,cm,high.eq,g0x0,y,d0x0,d0x1,d9x0,d11x1]
             ·rcases splitMultiple53 h.hd (by decide) (12) with d11x0|d11x0
              ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,high.eq,g0x0,d10x0,d11x0]
              ·rcases splitMultiple53 hgap (by decide) (104) with d12x0|d12x0
               ·rcases h.highCash64 high with ⟨d13x0,d13x1⟩|d13x0|⟨d13x0,d13x1,d13x2,d13x3⟩|⟨d13x0,d13x1,d13x2,d13x3⟩
                ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,av,ya,cm,lm,g0x0,y,d0x0,d0x1,d1x0,d11x0,d12x0,d13x0]
                ·linarith only[h.q.hi,h.bi,h.so,h.cz,un,ut,ya,cm,lm,g0x0,y,d0x0,d0x1,d1x0,d11x0,d12x0,d13x0]
                ·linarith only[h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,ut,ya,cm,high.eq,g0x0,y,d0x0,d0x1,d1x0,d11x0,d13x1,d13x2]
                ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pole.1,ut,ya,cm,high.eq,g0x0,y,d0x0,d0x1,d11x0,d13x1]
               ·rcases splitMultiple53 h.hd (by decide) (13) with d13x0|d13x0
                ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,high.eq,g0x0,d12x0,d13x0]
                ·rcases splitMultiple53 hgap (by decide) (112) with d14x0|d14x0
                 ·rcases h.highCash64 high with ⟨d15x0,d15x1⟩|d15x0|⟨d15x0,d15x1,d15x2,d15x3⟩|⟨d15x0,d15x1,d15x2,d15x3⟩
                  ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,av,ya,cm,lm,g0x0,y,d0x0,d0x1,d1x0,d13x0,d14x0,d15x0]
                  ·linarith only[h.q.hi,h.bi,h.so,h.cz,un,ut,ya,cm,lm,g0x0,y,d0x0,d0x1,d1x0,d13x0,d14x0,d15x0]
                  ·linarith only[h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,ut,ya,cm,high.eq,g0x0,y,d0x0,d0x1,d1x0,d13x0,d15x1,d15x2]
                  ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pole.1,ut,ya,cm,high.eq,g0x0,y,d0x0,d0x1,d13x0,d15x1]
                 ·rcases splitMultiple53 h.hd (by decide) (14) with d15x0|d15x0
                  ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,high.eq,g0x0,d14x0,d15x0]
                  ·rcases splitMultiple53 hgap (by decide) (120) with d16x0|d16x0
                   ·rcases h.highCash64 high with ⟨d17x0,d17x1⟩|d17x0|⟨d17x0,d17x1,d17x2,d17x3⟩|⟨d17x0,d17x1,d17x2,d17x3⟩
                    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,av,ya,cm,lm,g0x0,y,d0x0,d0x1,d1x0,d15x0,d16x0,d17x0]
                    ·linarith only[h.q.hi,h.bi,h.so,h.cz,un,ut,ya,cm,lm,g0x0,y,d0x0,d0x1,d1x0,d15x0,d16x0,d17x0]
                    ·linarith only[h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,ut,ya,cm,high.eq,g0x0,y,d0x0,d0x1,d1x0,d15x0,d17x1,d17x2]
                    ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pole.1,ut,ya,cm,high.eq,g0x0,y,d0x0,d0x1,d15x0,d17x1]
                   ·rcases splitMultiple53 h.hd (by decide) (15) with d17x0|d17x0
                    ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,high.eq,g0x0,d16x0,d17x0]
                    ·rcases splitMultiple53 hgap (by decide) (128) with d18x0|d18x0
                     ·rcases h.highCash64 high with ⟨d19x0,d19x1⟩|d19x0|⟨d19x0,d19x1,d19x2,d19x3⟩|⟨d19x0,d19x1,d19x2,d19x3⟩
                      ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,av,ya,cm,lm,g0x0,y,d0x0,d0x1,d1x0,d17x0,d18x0,d19x0]
                      ·linarith only[h.q.hi,h.bi,h.so,h.cz,un,ut,ya,cm,lm,g0x0,y,d0x0,d0x1,d1x0,d17x0,d18x0,d19x0]
                      ·linarith only[h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,ut,ya,cm,high.eq,g0x0,y,d0x0,d0x1,d1x0,d17x0,d19x1,d19x2]
                      ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pole.1,ut,ya,cm,high.eq,g0x0,y,d0x0,d0x1,d17x0,d19x1]
                     ·rcases splitMultiple53 h.hd (by decide) (16) with d19x0|d19x0
                      ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,high.eq,g0x0,d18x0,d19x0]
                      ·rcases splitMultiple53 hkpe (by decide) (136) with d20x0|d20x0
                       ·linarith only[h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,un,ut,ya,cm,lm,high.w2,g0x0,y,d0x1,d19x0,d20x0]
                       ·rcases h.highCash64 high with ⟨d21x0,d21x1⟩|d21x0|⟨d21x0,d21x1,d21x2,d21x3⟩|⟨d21x0,d21x1,d21x2,d21x3⟩
                        ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,av,ya,cm,lm,high.eq,g0x0,y,d0x0,d0x1,d1x0,d20x0,d21x0]
                        ·rcases splitMultiple53 htri (by decide) (0) with d22x0|d22x0
                         ·rcases splitMultiple53 h.hd (by decide) (17) with d23x0|d23x0
                          ·exfalso;linarith only[h.q.he.2,high.eq,g0x0,d0x0,d20x0,d22x0,d23x0]
                          ·rcases splitMultiple53 hgap (by decide) (144) with d24x0|d24x0
                           ·linarith only[h.q.hi,h.bi,h.so,h.cz,un,ut,ya,cm,lm,high.w2,g0x0,y,d0x1,d1x0,d22x0,d23x0,d24x0]
                           ·rcases splitMultiple53 h.hd (by decide) (18) with d25x0|d25x0
                            ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,high.eq,g0x0,d24x0,d25x0]
                            ·rcases splitMultiple53 hgap (by decide) (152) with d26x0|d26x0
                             ·linarith only[h.q.hi,h.bi,h.so,h.cz,un,ut,ya,cm,lm,high.w2,g0x0,y,d0x1,d1x0,d22x0,d25x0,d26x0]
                             ·rcases splitMultiple53 h.hd (by decide) (19) with d27x0|d27x0
                              ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,high.eq,g0x0,d26x0,d27x0]
                              ·linarith only[h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,ya,cm,lm,la,g0x0,y,d0x0,d0x1,d1x0,d22x0,d27x0]
                         ·linarith only[h.q.he.1,h.q.hi,h.bi,h.cz,un,ut,ya,cm,high.eq,g0x0,y,d0x0,d0x1,d1x0,d20x0,d21x0,d22x0]
                        ·linarith only[h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,ut,ya,cm,high.eq,g0x0,y,d0x0,d0x1,d1x0,d20x0,d21x1,d21x2]
                        ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pole.1,ut,ya,cm,high.eq,g0x0,y,d0x0,d0x1,d19x0,d21x1]
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,ya,cm,hmin,high.eq,high.w2,g0x0,y,d0x0,d0x1,d1x0,d1x1,d1x5]
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,uv,ya,cm,hmin,high.eq,high.w2,high.w5,g0x0,y,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,ya,cm,hmin,lm,high.eq,high.w2,high.w5,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
