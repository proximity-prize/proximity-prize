import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.AlignPay73
import ProximityPrize.SubmissionBinaryLower.CompatibleRows67
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false

set_option linter.all false
section
set_option linter.all false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
theorem cost70A1024x142q3:Rules53 .a 1024 ⟨1482289952,1461990943,-1628392799,458434939,870105245,-1328524184,0,0,349534699,2198626429,29599750,44318579,-794729173,178383529,54047985,44194888,29730571⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,z0x0,z0x1,z0x2,z0x3]
  ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,z0x0,z0x1,z0x2,z0x3,z0x4]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,d0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.floor,ue,ezr,erz,az,hz.hw,z0x0,z0x1,d1x1]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,ez,ezr,erz,az,hz.hw,z0x0,z0x1,d0x0,d2x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,z0x1,d0x0,d1x1]
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exfalso;linarith only[d1x0,d2x0]
     ·exfalso;linarith only[d1x1,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,d1x0,d1x3,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d2x0,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,ezr,erz,z0x0,z0x1,d1x0,d1x2,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d2x0]
    ·rcases h.zero66 with d2x0|d2x0|d2x0|d2x0
     ·exfalso;linarith only[d1x0,d2x0]
     ·exfalso;linarith only[d1x1,d2x0]
     ·rcases h.alignedZero73 d1x0 d1x1 with ⟨d3x0,alignedPay⟩|⟨⟨d3x0,d3x1⟩,alignedPay⟩|⟨d3x0,alignedPay⟩|⟨d3x0,alignedPay⟩|⟨d3x0,alignedPay⟩
      ·rcases alignedPay with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,ut,erz,hz.hw,z0x0,z0x1,d1x0,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,z0x0,z0x1,d1x0,d4x0]
      ·rcases alignedPay with d4x0|⟨d4x0,d4x1⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hr,h.bi,h.cz,ut,ezr,erz,z0x0,z0x1,d1x0,d2x0,d3x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,z0x0,z0x1,d1x0,d2x0,d4x0,d4x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hr,h.bi,h.cz,ut,ezr,erz,z0x0,z0x1,d1x0,d1x3,d2x0,d3x0]
      ·rcases alignedPay with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hr,h.bi,h.cz,ut,ezr,erz,z0x0,z0x1,d1x0,d2x0,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,z0x0,z0x1,d1x0,d2x0,d4x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d3x0]
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d1x0,d3x0]
      ·exfalso;linarith only[d1x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d1x3,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ezr,erz,z0x0,z0x1,d1x0,d2x0,d3x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.q.ha,h.bi,h.cz,re,ut,erz,z0x0,z0x1,d1x0,d1x3,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ezr,erz,z0x0,z0x1,d1x0,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,d1x0,d1x2,d2x0,d3x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,ez,erz,z0x0,z0x1,d1x0,d1x2,d1x3]
    ·rcases h.alignedZero73 d1x0 d1x1 with ⟨d2x0,alignedPay⟩|⟨⟨d2x0,d2x1⟩,alignedPay⟩|⟨d2x0,alignedPay⟩|⟨d2x0,alignedPay⟩|⟨d2x0,alignedPay⟩
     ·rcases alignedPay with d3x0|d3x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,d1x0,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d1x0,d3x0]
     ·rcases alignedPay with d3x0|⟨d3x0,d3x1⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ezr,erz,z0x0,z0x1,d1x0,d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,ezr,erz,z0x0,z0x1,d1x0,d3x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,z0x0,z0x1,d1x0,d1x3,d2x0]
     ·rcases alignedPay with d3x0|d3x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ezr,erz,z0x0,z0x1,d1x0,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,ezr,erz,z0x0,z0x1,d1x0,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d1x0,d2x0]
    ·rcases h.alignedZero73 d1x0 d1x1 with ⟨d2x0,alignedPay⟩|⟨⟨d2x0,d2x1⟩,alignedPay⟩|⟨d2x0,alignedPay⟩|⟨d2x0,alignedPay⟩|⟨d2x0,alignedPay⟩
     ·rcases alignedPay with d3x0|d3x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,d1x0,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d1x0,d3x0]
     ·rcases alignedPay with d3x0|⟨d3x0,d3x1⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ezr,erz,z0x0,z0x1,d1x0,d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,ezr,erz,z0x0,z0x1,d1x0,d3x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,z0x0,z0x1,d1x0,d1x3,d2x0]
     ·rcases alignedPay with d3x0|d3x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ezr,erz,z0x0,z0x1,d1x0,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,ezr,erz,z0x0,z0x1,d1x0,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d1x0,d2x0]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.pay.floor,re,rb,ez,ezr,erz,az,hz.hw,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.cz,h.pay.floor,re,rb,ez,ezr,erz,az,hz.hw,z0x0,z0x1]
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases splitGap53 h.q.hp (by decide) (127) with d1x0|d1x0
    ·exfalso;linarith only[h.q.hv.1,ez,kwz,z0x0,d1x0]
    ·rcases h.neg hz with d2x0|⟨d2x0,d2x1⟩
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,z0x0,z0x1,z0x2,d0x0,d1x0,d3x0]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,z0x0,z0x1,z0x2,d2x0,d3x0,d3x3,d3x5,ve]
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,ut,ez,z0x0,z0x1,z0x2,d0x0,d1x0,d2x0,d2x1]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases splitGap53 h.q.hp (by decide) (127) with d3x0|d3x0
      ·exfalso;linarith only[h.q.hv.1,ez,kwz,z0x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,z0x0,z0x1,z0x2,d0x0,d0x1,d2x0,d3x0]
     ·rcases splitGap53 h.q.hp (by decide) (127) with d3x0|d3x0
      ·exfalso;linarith only[h.q.hv.1,ez,kwz,z0x0,d3x0]
      ·rcases step53 T (10) with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,uk,z0x0,z0x1,z0x2,d0x1,d1x1,d2x0,d2x2,d3x0,d4x0]
       ·rcases splitGap53 h.modT (by decide) (2) with d5x0|d5x0
        ·exfalso;linarith only[um,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,um,uk,z0x1,z0x2,d0x1,d3x0,d5x0]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.pay.pos,um,ut,uv,uk,ez,kwz,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pos,um,ut,uv,uk,ez,kwz,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.hK,h.bi,h.cz,h.pay.pos,ut,uv,uk,cm,hg,ie,z0x1,d0x0]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,z0x0,z0x1,d0x0]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,hg,ie,z0x0,z0x2,d0x0]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,z0x1,z0x2,d0x0]
  ·linarith only[h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,hg,ie,gr,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.floor,ut,uv,av,cm,hg,ie,gr,her,hw,z0x0,z0x1]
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
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,ur,hk,rv,g0x0,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hs,hX,lmu,xmu,g0x0,y,d0x0]
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,ie,hk,lmu,xmu,g0x0,y,d0x0,d1x0]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[g0x0,d2x0]
     ·linarith only[h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,ur,hk,rv,xmu,g0x0,y,d1x0,d1x1,d2x1]
     ·linarith only[h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,ur,hk,rv,xmu,y,d1x0,d1x1,d2x0,d2x1]
     ·linarith only[h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,ur,cm,ie,hk,rv,xmu,y,d0x0,d1x0,d2x1]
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
   ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,la,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,la,high.eq,wax0,wax1]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,la,high.eq,wax0,wax1,wax2,wax3]
   ·rcases splitGap53 h.q.hp (by decide) (358) with d0x0|d0x0
    ·rcases step53 r (716) with d1x0|d1x0
     ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d1x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pos,ut,av,hg,la,high.eq,wax0,wax1,wax2,d0x0,d1x0]
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ie,g0x0,wax0,wax1,wax2,d0x0,d1x0]
     ·rcases step53 r (718) with d2x0|d2x0
      ·exfalso;linarith only[h.q.hv.1,h.b0,h.so,hg,ie,high.eq,wax0,d0x0,d1x2,d2x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,uv,g0x0,wax0,wax1,wax2,d1x0,d1x1,d2x0]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exfalso;linarith only[d0x0,d1x0]
     ·rcases splitGap53 h.q.hp (by decide) (341) with d2x0|d2x0
      ·rcases splitGap53 h.modT (by decide) (343) with d3x0|d3x0
       ·rcases step53 r (682) with d4x0|d4x0
        ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,ie,lm,d4x0]
        ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
         ·rcases h.uCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
          ·rcases splitGap53 h.modT (by decide) (342) with d7x0|d7x0
           ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,d1x1,d2x0,d4x0,d5x0,d6x0,d7x0]
           ·rcases step53 k (853) with d8x0|d8x0
            ·linarith only[h.q.hc,h.q.hX,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,d1x1,d2x0,d3x0,d4x0,d5x0,d6x0,d8x0]
            ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.q.ha,h.bi,h.cz,g0x0,wax0,wax1,wax2,d1x1,d2x0,d3x0,d4x0,d5x0,d6x0,d8x0]
          ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,hg,lm,d2x0,d6x2]
         ·exfalso;linarith only[d0x0,d5x4]
       ·rcases step53 r (682) with d4x0|d4x0
        ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,ie,lm,d4x0]
        ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
         ·rcases h.uCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
          ·rcases step53 p (1310) with d7x0|d7x0
           ·rcases step53 b (0) with d8x0|d8x0
            ·rcases step53 i (0) with d9x0|d9x0
             ·exfalso;linarith only[h.pay.floor,high.eq,high.w5,g0x0,wax0,d2x0,d4x0,d7x0,d9x0]
             ·rcases step53 T (1379) with d10x0|d10x0
              ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.cz,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d1x1,d4x0,d6x0,d8x0,d9x0,d10x0]
              ·rcases step53 k (852) with d11x0|d11x0
               ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,g0x0,wax0,d11x0]
               ·linarith only[h.q.hc,h.q.hX,h.cz,h.pay.floor,ie,high.eq,g0x0,wax0,wax1,wax2,d1x1,d4x0,d5x0,d6x0,d8x0,d9x0,d11x0]
            ·rcases step53 T (1379) with d9x0|d9x0
             ·rcases step53 p (1295) with d10x0|d10x0
              ·exfalso;linarith only[h.q.hv.1,un,ie,lm,high.eq,g0x0,wax0,d1x1,d2x0,d4x0,d9x0,d10x0]
              ·linarith only[h.q.hc,h.q.hX,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,d1x1,d2x0,d4x0,d5x0,d6x0,d8x0,d10x0]
             ·rcases step53 k (852) with d10x0|d10x0
              ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,g0x0,wax0,d10x0]
              ·linarith only[h.q.hc,h.q.hX,h.bi,h.cz,h.pay.floor,high.eq,g0x0,wax0,wax1,wax2,d1x1,d2x0,d4x0,d5x0,d6x0,d8x0,d10x0]
           ·rcases step53 b (0) with d8x0|d8x0
            ·rcases step53 i (0) with d9x0|d9x0
             ·linarith only[h.q.hc,h.q.hX,h.cz,h.pay.floor,lm,high.eq,g0x0,wax0,wax1,wax2,d2x0,d3x0,d4x0,d5x0,d6x0,d8x0,d9x0]
             ·linarith only[h.q.hc,h.q.hX,h.cz,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d3x0,d4x0,d5x0,d6x0,d7x0,d8x0,d9x0]
            ·linarith only[h.q.hc,h.q.hX,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,d2x0,d3x0,d4x0,d5x0,d6x0,d7x0,d8x0]
          ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,hg,lm,d2x0,d6x2]
         ·exfalso;linarith only[un,d3x0,d5x4]
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·rcases step53 p (1328) with d4x0|d4x0
        ·rcases step53 T (1364) with d5x0|d5x0
         ·rcases step53 k (853) with d6x0|d6x0
          ·exfalso;linarith only[h.q.hv.1,un,ie,lm,high.eq,high.w5,g0x0,wax0,d1x1,d4x0,d5x0,d6x0]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.bi,h.cz,h.pay.floor,ie,high.eq,high.w5,g0x0,wax0,wax1,wax2,d1x1,d3x0,d4x0,d5x0,d6x0]
         ·rcases step53 k (853) with d6x0|d6x0
          ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.bi,h.cz,h.pay.floor,ie,high.eq,high.w5,g0x0,wax0,wax1,wax2,d1x1,d2x0,d3x0,d6x0]
          ·linarith only[h.q.hc,h.q.hX,h.q.hv.2,h.bi,h.cz,h.pay.floor,ie,high.eq,g0x0,wax0,wax1,wax2,d1x1,d2x0,d3x0,d4x0,d6x0]
        ·rcases step53 k (853) with d5x0|d5x0
         ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.bi,h.cz,ie,high.eq,high.w5,g0x0,wax0,wax1,wax2,d1x1,d2x0,d3x0,d4x0,d5x0]
         ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,ie,high.eq,g0x0,wax0,wax1,wax2,d1x1,d2x0,d3x0,d5x0]
       ·rcases step53 k (853) with d4x0|d4x0
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
         ·exfalso;linarith only[h.q.hv.1,ay,ie,lm,high.eq,g0x0,wax0,d2x0,d4x0,d5x0]
         ·rcases step53 r (684) with d6x0|d6x0
          ·exfalso;linarith only[h.q.hv.1,ya,hg,ie,lm,d2x0,d5x0,d6x0]
          ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.bi,h.cz,h.pay.floor,um,ie,high.eq,high.w5,g0x0,wax0,wax1,wax2,d1x1,d4x0,d6x0]
        ·rcases step53 r (684) with d5x0|d5x0
         ·exfalso;linarith only[hg,high.eq,wax0,d3x2,d4x0,d5x0]
         ·rcases splitGap53 h.q.hp (by decide) (342) with d6x0|d6x0
          ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.floor,uv,high.eq,g0x0,wax0,wax1,wax2,d1x1,d3x0,d4x0,d5x0,d6x0]
          ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,uv,high.eq,g0x0,wax0,wax1,wax2,d1x1,d3x0,d4x0,d6x0]
    ·rcases splitGap53 h.q.hp (by decide) (341) with d1x0|d1x0
     ·rcases step53 r (682) with d2x0|d2x0
      ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,high.eq,d0x1,d2x0]
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·linarith only[h.q.hc,h.q.hX,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x2,d0x3,d1x0,d2x0,d3x0]
       ·exfalso;linarith only[h.q.he.2,h.q.hv.2,hg,high.eq,high.w2,d1x0,d3x0,d3x1]
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
       ·exfalso;linarith only[d0x0,d3x0]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x3,d1x0,d2x0,d3x0]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d2x0,d3x1,d3x3]
       ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d1x0,d2x0,d3x2,d3x3]
      ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,ie,high.eq,g0x0,wax0,wax1,wax2,d0x3,d1x0,d2x0,d2x1,d2x5]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 k (853) with d2x0|d2x0
      ·exfalso;linarith only[h.q.he.2,lm,high.eq,g0x0,wax0,d0x1,d1x0,d2x0]
      ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.q.ha,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x2,d0x3,d1x0,d2x0]
     ·exfalso;linarith only[h.q.he.2,h.q.hi,high.w2,d0x2,d1x0,d1x1]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.ha,h.bi,h.cz,h.pay.pole.1,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax0,wax1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.ha,h.bi,h.cz,h.pay.pole.1,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,ut,av,lm,la,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,ut,av,lm,la,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,lm,la,high.eq,high.w2,g0x0,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
section
set_option linter.all false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
section
set_option linter.all false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
theorem cost70A128x108q3:Rules53 .a 128 ⟨1531285918,1445650281,-1612933931,461783318,854035897,-1315803215,0,0,358992334,1018674500,29368459,79535198,-784835224,181655025,53492838,38910853,30275821⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,re,ur,ue,ezr,erz,z0x0,z0x1,z0x2,z0x3]
  ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,re,ur,ue,ezr,erz,z0x0,z0x1,z0x2,z0x3,z0x4]
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,ut,rb,ez,ezr,z0x0,z0x1,d0x0,d1x1]
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exfalso;linarith only[d0x0,d2x0]
     ·exfalso;linarith only[d1x1,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,d0x0,d1x3,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d0x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d2x0,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,hz.hw,z0x0,z0x1,d0x0,d1x2,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d2x0]
    ·rcases h.zero66 with d2x0|d2x0|d2x0|d2x0
     ·exfalso;linarith only[d0x0,d2x0]
     ·exfalso;linarith only[d1x1,d2x0]
     ·rcases h.alignedZero73 d1x0 d1x1 with ⟨d3x0,alignedPay⟩|⟨⟨d3x0,d3x1⟩,alignedPay⟩|⟨d3x0,alignedPay⟩|⟨d3x0,alignedPay⟩|⟨d3x0,alignedPay⟩
      ·rcases alignedPay with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,ut,erz,hz.hw,z0x0,z0x1,d0x0,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,z0x0,z0x1,d0x0,d4x0]
      ·rcases alignedPay with d4x0|⟨d4x0,d4x1⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hr,h.bi,h.cz,ut,ezr,erz,z0x0,z0x1,d0x0,d2x0,d3x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,z0x0,z0x1,d0x0,d2x0,d4x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hr,h.bi,h.cz,ut,av,erz,z0x0,z0x1,d0x0,d1x3,d2x0,d3x0]
      ·rcases alignedPay with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hr,h.bi,h.cz,ut,ezr,erz,z0x0,z0x1,d0x0,d2x0,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,z0x0,z0x1,d0x0,d2x0,d4x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d0x0,d3x0]
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d0x0,d3x0]
      ·exfalso;linarith only[d1x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d1x3,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d1x3,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,d0x0,d1x2,d2x0,d3x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,ez,erz,z0x0,z0x1,d0x0,d1x2,d1x3]
    ·rcases h.noGPay with d2x0|⟨d2x0,d2x1⟩|d2x0
     ·exfalso;linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,d2x0]
     ·exfalso;linarith only[d0x0,d2x0]
     ·rcases h.alignedZero73 d1x0 d1x1 with ⟨d3x0,alignedPay⟩|⟨⟨d3x0,d3x1⟩,alignedPay⟩|⟨d3x0,alignedPay⟩|⟨d3x0,alignedPay⟩|⟨d3x0,alignedPay⟩
      ·rcases alignedPay with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,d0x0,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d0x0,d4x0]
      ·rcases alignedPay with d4x0|⟨d4x0,d4x1⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ezr,erz,z0x0,z0x1,d0x0,d3x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,ezr,erz,z0x0,z0x1,d0x0,d4x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,hz.hw,z0x0,z0x1,d0x0,d1x3,d3x0]
      ·rcases alignedPay with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ezr,erz,z0x0,z0x1,d0x0,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,z0x0,z0x1,d0x0,d4x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d0x0,d3x0]
    ·rcases h.noGPay with d2x0|⟨d2x0,d2x1⟩|d2x0
     ·exfalso;linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,d2x0]
     ·exfalso;linarith only[d0x0,d2x0]
     ·rcases h.alignedZero73 d1x0 d1x1 with ⟨d3x0,alignedPay⟩|⟨⟨d3x0,d3x1⟩,alignedPay⟩|⟨d3x0,alignedPay⟩|⟨d3x0,alignedPay⟩|⟨d3x0,alignedPay⟩
      ·rcases alignedPay with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,d0x0,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d0x0,d4x0]
      ·rcases alignedPay with d4x0|⟨d4x0,d4x1⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ezr,erz,z0x0,z0x1,d0x0,d3x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,ezr,erz,z0x0,z0x1,d0x0,d4x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,d0x0,d1x3,d3x0]
      ·rcases alignedPay with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ezr,erz,z0x0,z0x1,d0x0,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,z0x0,z0x1,d0x0,d4x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d0x0,d3x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.q.ha,h.bi,h.cz,h.pay.floor,ur,erz,z0x0,z0x1,d1x1]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.q.ha,h.bi,h.pay.floor,rb,ez,ezr,erz,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.floor,av,rb,ez,ezr,erz,z0x0,z0x1]
  ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases h.fix with d1x0|⟨d1x0,d1x1,d1x2⟩
    ·rcases splitGap53 h.q.hp (by decide) (15) with d2x0|d2x0
     ·exfalso;linarith only[h.q.hv.1,ez,kwz,z0x0,d2x0]
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·exfalso;linarith only[d1x0,d3x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
       ·rcases step53 w (0) with d5x0|d5x0
        ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,ut,kwz,z0x0,z0x1,z0x2,d0x0,d1x0,d2x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hK,h.so,h.cz,h.pay.pos,ut,ay,ez,z0x1,z0x2,d0x0,d1x0,d2x0,d3x1,d4x0,d5x0]
       ·rcases step53 w (0) with d5x0|d5x0
        ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,ut,kwz,z0x0,z0x1,z0x2,d0x0,d1x0,d2x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,ez,z0x0,z0x1,z0x2,d1x0,d5x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.b0,h.so,h.cz,h.pay.floor,ut,ez,z0x0,z0x1,z0x2,d0x0,d1x0,d3x1,d3x2]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,ut,z0x0,z0x1,z0x2,d0x0,d1x0,d3x1,d3x2,d3x3]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.b0,h.so,h.cz,h.pay.floor,ut,ez,z0x0,z0x1,z0x2,d0x0,d1x0,d3x1,d3x2]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,ut,z0x0,z0x1,z0x2,d0x0,d1x0,d3x1,d3x2,d3x3]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,ut,z0x0,z0x1,z0x2,d0x0,d1x0,d3x1,d3x2,d3x3]
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases splitGap53 h.q.hp (by decide) (15) with d4x0|d4x0
       ·exfalso;linarith only[h.q.hv.1,ez,kwz,z0x0,d4x0]
       ·rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
        ·exfalso;linarith only[d1x0,d3x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,z0x0,z0x1,z0x2,d0x0,d3x0,d4x0,d5x0]
      ·rcases splitGap53 h.q.hp (by decide) (15) with d4x0|d4x0
       ·exfalso;linarith only[h.q.hv.1,ez,kwz,z0x0,d4x0]
       ·rcases step53 T (10) with d5x0|d5x0
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,uk,z0x0,z0x1,z0x2,d0x0,d2x1,d3x0,d3x2,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,um,uk,z0x1,z0x2,d0x0,d4x0,d5x0]
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d0x0
    rcases h.neg hz with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,z0x0,z0x1,z0x2,d0x0,d0x3,d0x5,ve,d1x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,kz,z0x0,z0x1,z0x2,d0x0,d0x5,ve,d1x1]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.pay.pos,ut,uv,uk,ez,kz,kwz,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uv,uk,ez,kz,kwz,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hK,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,uv,cm,hg,z0x1,d0x0]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,z0x0,z0x1,d0x0]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,cm,hg,z0x0,z0x2,d0x0]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,z0x1,z0x2,d0x0]
  ·linarith only[h.q.hX,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uv,cm,ie,gr,her,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,uv,av,cm,ie,gr,her,hw,z0x0,z0x1]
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
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,hL,hX,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hg,hk,hL,hX,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,wax0,wax1,wax2,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hg,hk,wax0,wax1,wax2,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,wax0,wax1,wax2,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hg,hk,wax0,wax1,wax2,wax3,d0x0]
   ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,ur,ue,hk,rv,g0x0,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hk,hX,lmu,xmu,g0x0,y,d0x0]
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,cm,hk,lmu,xmu,g0x0,y,d0x0,d1x0]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[g0x0,d2x0]
     ·linarith only[h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,ur,ue,hk,rv,xmu,g0x0,y,d1x0,d1x1,d2x1]
     ·linarith only[h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,ur,ue,hk,rv,xmu,y,d1x0,d1x1,d2x0,d2x1]
     ·linarith only[h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,ur,ue,cm,hk,rv,xmu,y,d1x0,d1x1,d2x1]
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
   ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,la,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,la,high.eq,wax0,wax1]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,la,high.eq,wax0,wax1,wax2,wax3]
   ·rcases step53 r (89) with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,ie,la,high.eq,wax0,wax1,wax2,d0x0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,la,high.eq,g0x0,wax1,wax2,d0x0,d1x0,d2x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,hg,high.eq,wax0,wax1,wax2,d1x0,d2x1,d2x2]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hg,high.eq,wax0,wax1,wax2,d1x0,d1x1,d1x5]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exfalso;linarith only[d0x0,d1x0]
     ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.floor,uv,av,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,d1x1]
    ·rcases step53 p (373) with d1x0|d1x0
     ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x2,d0x3,d1x0]
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases step53 b (0) with d3x0|d3x0
       ·linarith only[h.q.hc,h.q.hX,h.q.ha,h.cz,ut,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x0,d0x3,d1x0,d2x0,d3x0]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.ha,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x0,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x3,d2x0,d2x1,d2x5]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.ha,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3,d1x0]
     ·exfalso;linarith only[h.q.he.2,h.q.hi,high.w2,d0x2,d1x0,d1x1]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,av,lm,high.eq,high.w2,g0x0,wax0,wax1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,av,lm,high.eq,high.w2,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,lm,la,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,lm,la,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,lm,la,high.eq,high.w2,g0x0,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
section
set_option linter.all false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
section
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
theorem cost703x74q4:EvenRules53 32 ⟨2017870472,1236265091,-2322243505,640883560,697261361,-1163415306,-809773289,12581560,281417656,1972824275,27213467,23962430,6000,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
   ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,un,yn,ez,ezr,erz,d0x0,d1x0]
   ·rcases step53 r (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,re,un,yn,ezr,d0x0,d2x0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
     ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.pay.pos,h.pay.pole.1,un,ay,erz,d0x0,d1x1,d2x0,d3x0]
     ·rcases step53 e (0) with d4x0|d4x0
      ·linarith only[h.q.hc,h.b0,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ezr,d0x0,d2x0,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ay,ez,erz,d0x0,d1x1,d4x0]
   ·rcases step53 k (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ay,ez,d0x0,d1x1,d1x2,d2x0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·linarith only[h.q.hc,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ay,ez,erz,az,d0x0,d2x0,d3x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ya,ez,d0x0,d1x1,d3x0]
   ·rcases step53 w (1) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.pos,h.pay.pole.1,un,ay,erz,az,d0x0,d1x1,d1x2,d2x0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ay,ez,d0x0,d1x2,d2x0,d3x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ez,erz,d2x0,d3x0]
   ·rcases step53 w (1) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.pos,h.pay.pole.1,un,ay,erz,az,d0x0,d1x1,d1x2,d2x0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ay,ez,d0x0,d1x2,d2x0,d3x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ez,erz,d2x0,d3x0]
   ·rcases step53 k (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ay,ez,d0x0,d1x1,d1x2,d2x0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·linarith only[h.q.hc,h.bi,h.so,h.pay.pole.1,un,ay,ez,erz,d0x0,d1x1,d1x3,d2x0,d3x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,erz,d0x0,d2x0,d3x0]
   ·rcases step53 k (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ay,ez,d0x0,d1x1,d1x2,d2x0]
    ·linarith only[h.q.hc,h.q.he.2,h.bi,h.so,h.pay.pole.1,un,ay,ez,erz,d0x0,d1x1,d1x3,d2x0]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ay,erz,az,d0x0]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,yn,ez,kz,d0x0]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases step53 k (2) with d0x0|d0x0
  ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
   ·linarith only[h.q.hc,h.q.he.1,h.q.hr,h.q.hs,h.bi,h.pay.pos,h.pay.pole.1,un,yn,hg,ie,hw,d1x0]
   ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,un,yn,hg,ie,d0x0,d1x0,d1x2,d1x3]
  ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,uv,yn,hg,ie,hw,d0x0]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases splitMultiple53 hb0 (by decide) (2) with d0x0|d0x0
  ·rcases step53 w (38) with d1x0|d1x0
   ·rcases splitMultiple53 hb0 (by decide) (1) with d2x0|d2x0
    ·linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,cm,hg,ie,hw,high.eq,d2x0]
    ·linarith only[h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,av,yn,cm,hg,ie,high.eq,d1x0,d2x0]
   ·rcases h.highCash64 high.toHigh53 with ⟨d2x0,d2x1⟩|d2x0|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
    ·rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
     ·rcases step53 r (27) with d4x0|d4x0
      ·linarith only[h.q.hv.1,h.b0,h.so,h.pay.pos,av,ay,cm,hg,ie,high.eq,d0x0,d2x0,d3x0,d4x0]
      ·linarith only[h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pos,uv,ay,cm,hg,high.eq,d0x0,d2x0,d3x0,d4x0]
     ·rcases step53 k (19) with d4x0|d4x0
      ·rcases step53 e (0) with d5x0|d5x0
       ·exfalso;linarith only[h.q.hv.1,h.b0,h.so,ie,d1x0,d4x0,d5x0]
       ·linarith only[h.q.hv.1,h.bi,h.so,h.pay.pos,un,yn,cm,hg,la,high.eq,d0x0,d1x0,d3x0,d5x0]
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·linarith only[h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pos,un,ay,cm,hg,high.eq,d0x0,d3x0,d4x0,d5x0]
       ·exfalso;linarith only[d2x0,d5x4]
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·rcases step53 e (0) with d4x0|d4x0
      ·exfalso;linarith only[h.q.hv.1,h.b0,h.so,ie,high.eq,d0x0,d1x0,d2x0,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,yn,hg,la,high.eq,d0x0,d1x0,d4x0]
     ·linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,ie,hw,high.eq,d0x0,d3x0,d3x1]
     ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,d0x0,d3x0]
     ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,d0x0,d3x0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
     ·exfalso;linarith only[ay,d2x1,d3x0]
     ·rcases splitGap53 h.q.hp (by decide) (13) with d4x0|d4x0
      ·linarith only[h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,cm,hg,ie,high.eq,d0x0,d2x1,d3x0,d4x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·linarith only[h.q.he.1,h.b0,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ay,cm,ie,high.eq,d0x0,d4x0,d5x0]
       ·linarith only[h.q.he.1,h.b0,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,cm,hg,ie,d0x0,d4x0,d5x0]
    ·linarith only[h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,h.pay.floor,un,ay,cm,hg,high.eq,d0x0,d2x2]
  ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
   ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
    ·rcases h.highCash64 high.toHigh53 with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
     ·rcases h.cash67 with d4x0|⟨d4x0,d4x1⟩
      ·exfalso;linarith only[d3x0,d4x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·rcases splitGap53 h.q.hp (by decide) (11) with d6x0|d6x0
        ·rcases splitGap53 h.modT (by decide) (10) with d7x0|d7x0
         ·rcases step53 p (18) with d8x0|d8x0
          ·exfalso;linarith only[h.q.he.1,h.q.hv.1,un,ie,lm,high.eq,d0x0,d1x0,d4x1,d6x0,d7x0,d8x0]
          ·rcases step53 k (26) with d9x0|d9x0
           ·linarith only[h.q.hc,h.q.hv.1,h.bi,un,ay,ie,lm,high.eq,d0x0,d1x0,d4x1,d5x0,d7x0,d9x0]
           ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ay,lm,high.eq,d1x0,d2x0,d4x1,d6x0,d7x0,d9x0]
         ·rcases step53 w (43) with d8x0|d8x0
          ·rcases step53 k (26) with d9x0|d9x0
           ·linarith only[h.q.hc,h.q.hv.1,h.q.ha,h.bi,h.pay.pos,un,yn,hg,ie,high.w2,d0x0,d4x1,d8x0,d9x0]
           ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.floor,un,yn,lm,high.eq,d1x0,d2x0,d4x1,d8x0,d9x0]
          ·rcases step53 a (2) with d9x0|d9x0
           ·linarith only[h.q.hc,h.bi,h.pay.pos,un,ay,ie,lm,high.eq,d0x0,d1x0,d2x0,d4x1,d8x0,d9x0]
           ·linarith only[h.q.hc,h.bi,h.pay.pos,un,ay,ie,lm,high.eq,d0x0,d1x0,d2x0,d4x1,d6x0,d9x0]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.floor,un,ay,high.eq,d0x0,d1x0,d2x0,d4x1,d5x0,d6x0]
       ·rcases splitGap53 h.q.hp (by decide) (11) with d6x0|d6x0
        ·linarith only[h.q.hc,h.bi,h.pay.pos,un,ya,ie,lm,high.w5,d0x0,d1x0,d2x0,d4x1,d5x0,d6x0]
        ·rcases step53 T (40) with d7x0|d7x0
         ·rcases step53 k (26) with d8x0|d8x0
          ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d0x0,d1x0,d6x0,d8x0]
          ·rcases splitGap53 h.q.hp (by decide) (12) with d9x0|d9x0
           ·rcases step53 w (45) with d10x0|d10x0
            ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,high.eq,d1x0,d2x0,d4x1,d5x0,d6x0,d7x0,d8x0,d10x0]
            ·linarith only[h.q.hc,h.bi,un,ay,ie,high.eq,high.w5,d1x0,d2x0,d4x1,d7x0,d8x0,d9x0,d10x0]
           ·rcases step53 k (27) with d10x0|d10x0
            ·linarith only[h.q.hc,h.q.hv.1,h.bi,un,ay,ie,high.eq,high.w5,d0x0,d1x0,d4x1,d7x0,d9x0,d10x0]
            ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ay,high.eq,high.w5,d0x0,d1x0,d2x0,d4x1,d7x0,d10x0]
         ·rcases splitGap53 h.modT (by decide) (10) with d8x0|d8x0
          ·rcases h.uCases with d9x0|⟨d9x0,d9x1,d9x2,d9x3,d9x4⟩
           ·exfalso;linarith only[d7x0,d8x0,d9x0]
           ·rcases step53 k (26) with d10x0|d10x0
            ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d0x0,d1x0,d6x0,d10x0]
            ·rcases splitGap53 h.q.hp (by decide) (12) with d11x0|d11x0
             ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,ay,high.eq,high.w5,d1x0,d2x0,d4x1,d8x0,d9x0,d10x0,d11x0]
             ·linarith only[h.q.hc,h.q.he.1,h.bi,ay,ie,high.eq,high.w5,d0x0,d1x0,d2x0,d4x1,d8x0,d9x0,d11x0]
          ·rcases step53 p (4) with d9x0|d9x0
           ·rcases step53 a (5) with d10x0|d10x0
            ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.floor,un,ie,high.eq,d0x0,d1x0,d4x1,d5x0,d6x0,d9x0,d10x0]
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with d11x0|d11x0
             ·exfalso;linarith only[ay,d10x0,d11x0]
             ·rcases step53 r (24) with d12x0|d12x0
              ·exfalso;linarith only[h.q.hv.1,hg,ie,high.eq,high.w5,d6x0,d10x0,d12x0]
              ·rcases splitGap53 h.q.hp (by decide) (12) with d13x0|d13x0
               ·linarith only[h.q.hc,h.bi,h.pay.pos,un,ay,ie,high.eq,high.w5,d0x0,d1x0,d2x0,d4x1,d12x0,d13x0]
               ·linarith only[h.q.hc,h.bi,h.pay.floor,un,ay,ie,high.eq,high.w5,d0x0,d1x0,d2x0,d8x0,d9x0,d13x0]
           ·rcases step53 k (26) with d10x0|d10x0
            ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d0x0,d1x0,d6x0,d10x0]
            ·rcases step53 p (6) with d11x0|d11x0
             ·rcases step53 a (5) with d12x0|d12x0
              ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.floor,un,ie,high.eq,d0x0,d1x0,d4x1,d5x0,d6x0,d11x0,d12x0]
              ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with d13x0|d13x0
               ·exfalso;linarith only[ay,d12x0,d13x0]
               ·rcases step53 r (24) with d14x0|d14x0
                ·exfalso;linarith only[h.q.hv.1,hg,ie,high.eq,high.w5,d6x0,d12x0,d14x0]
                ·rcases splitGap53 h.q.hp (by decide) (12) with d15x0|d15x0
                 ·linarith only[h.q.hc,h.bi,un,high.eq,high.w5,d0x0,d1x0,d2x0,d4x1,d9x0,d10x0,d13x0,d14x0,d15x0]
                 ·linarith only[h.q.hc,h.q.he.1,h.bi,h.pay.floor,un,ay,ie,high.eq,high.w5,d0x0,d1x0,d2x0,d8x0,d15x0]
             ·rcases step53 w (45) with d12x0|d12x0
              ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,hg,d2x0,d5x0,d6x0,d8x0,d10x0,d11x0,d12x0]
              ·rcases splitGap53 h.q.hp (by decide) (12) with d13x0|d13x0
               ·linarith only[h.q.hc,h.bi,un,ay,ie,high.eq,high.w5,d1x0,d2x0,d4x1,d10x0,d11x0,d12x0,d13x0]
               ·linarith only[h.q.hc,h.q.he.1,h.bi,un,ay,ie,high.eq,high.w5,d0x0,d1x0,d2x0,d8x0,d11x0,d13x0]
     ·rcases h.mains60 high.toHigh53 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·rcases h.cash67 with d5x0|⟨d5x0,d5x1⟩
       ·exfalso;linarith only[d4x0,d5x0]
       ·rcases step53 p (7) with d6x0|d6x0
        ·rcases step53 T (43) with d7x0|d7x0
         ·exfalso;linarith only[h.q.hv.1,h.pay.floor,un,ie,lm,high.eq,d0x0,d1x0,d3x0,d5x1,d6x0,d7x0]
         ·rcases step53 k (26) with d8x0|d8x0
          ·linarith only[h.q.hc,h.bi,h.pay.pos,un,yn,ie,lm,high.eq,d0x0,d1x0,d2x0,d3x0,d5x1,d8x0]
          ·linarith only[h.q.hc,h.bi,h.pay.floor,un,yn,ie,lm,high.eq,d1x0,d2x0,d3x0,d5x1,d6x0,d8x0]
        ·rcases step53 k (26) with d7x0|d7x0
         ·linarith only[h.q.hc,h.bi,un,yn,ie,lm,high.eq,d0x0,d1x0,d2x0,d3x0,d5x1,d6x0,d7x0]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.floor,un,yn,lm,high.eq,d1x0,d2x0,d3x0,d5x1,d7x0]
      ·rcases splitGap53 h.q.hp (by decide) (10) with d5x0|d5x0
       ·rcases step53 p (53) with d6x0|d6x0
        ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,high.eq,d0x0,d1x0,d4x1,d4x3,d5x0,d6x0]
        ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.pay.pole.1,un,yn,hg,high.w2,d0x0,d5x0,d6x0]
       ·rcases step53 p (79) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.pole.1,un,yn,ie,high.eq,d0x0,d1x0,d3x0,d4x3,d5x0,d6x0]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,yn,high.eq,d0x0,d1x0,d2x0,d4x1,d5x0,d6x0]
      ·linarith only[h.q.hc,h.q.he.2,h.bi,h.pay.pole.1,un,yn,lm,high.eq,d0x0,d1x0,d2x0,d3x0,d4x1,d4x3]
      ·exfalso;linarith only[h.q.hv.1,ie,lm,high.eq,d3x0,d4x1]
      ·exfalso;linarith only[h.q.hv.1,ie,lm,high.eq,d3x0,d4x1]
     ·rcases h.mains60 high.toHigh53 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·exfalso;linarith only[d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d1x0,d2x0,d3x1,d3x2,d3x3,d4x1]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d1x0,d2x0,d3x1,d3x2,d3x3,d4x1]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.pay.pole.1,un,ay,ie,high.eq,d0x0,d1x0,d3x1,d3x2,d4x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.pay.pole.1,un,ay,ie,high.eq,d0x0,d1x0,d3x1,d3x2,d4x3]
     ·rcases h.mains60 high.toHigh53 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·exfalso;linarith only[d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d1x0,d2x0,d3x1,d3x3,d4x1,d4x2]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with d5x0|d5x0
       ·rcases splitGap53 h.q.hp (by decide) (12) with d6x0|d6x0
        ·rcases step53 b (0) with d7x0|d7x0
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with d8x0|d8x0
          ·rcases splitGap53 h.q.hp (by decide) (11) with d9x0|d9x0
           ·rcases step53 k (26) with d10x0|d10x0
            ·exfalso;linarith only[h.q.he.2,lm,high.eq,d0x0,d1x0,d2x0,d4x1,d10x0]
            ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,un,ay,lm,high.eq,d1x0,d2x0,d3x3,d4x1,d7x0,d9x0,d10x0]
           ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,un,ay,high.eq,d0x0,d1x0,d2x0,d3x3,d4x1,d7x0,d8x0,d9x0]
          ·rcases step53 w (45) with d9x0|d9x0
           ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,un,ya,hg,high.eq,d0x0,d2x0,d3x3,d6x0,d7x0,d8x0,d9x0]
           ·rcases step53 i (0) with d10x0|d10x0
            ·exfalso;linarith only[h.q.he.2,high.w5,d1x0,d6x0,d9x0,d10x0]
            ·exfalso;linarith only[h.q.he.2,d2x0,d4x1,d10x0]
         ·exfalso;linarith only[h.q.he.2,h.bi,d2x0,d4x1,d7x0]
        ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d1x0,d2x0,d3x3,d4x1,d5x0,d6x0]
       ·rcases step53 k (27) with d6x0|d6x0
        ·exfalso;linarith only[h.q.he.2,ya,high.eq,high.w5,d0x0,d1x0,d2x0,d4x1,d5x0,d6x0]
        ·rcases step53 e (0) with d7x0|d7x0
         ·exfalso;linarith only[h.q.hi,d2x0,d4x1,d7x0]
         ·rcases step53 w (47) with d8x0|d8x0
          ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,h.pay.floor,un,ya,hg,high.eq,d2x0,d5x0,d6x0,d7x0,d8x0]
          ·rcases step53 r (27) with d9x0|d9x0
           ·exfalso;linarith only[h.q.he.2,high.w5,d1x0,d2x0,d4x1,d8x0,d9x0]
           ·rcases splitGap53 h.q.hp (by decide) (13) with d10x0|d10x0
            ·exfalso;linarith only[h.q.he.2,d9x0,d10x0]
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (6) with d11x0|d11x0
             ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,h.pay.floor,un,ay,high.eq,d0x0,d1x0,d2x0,d7x0,d10x0,d11x0]
             ·rcases step53 b (0) with d12x0|d12x0
              ·rcases step53 i (0) with d13x0|d13x0
               ·linarith only[h.q.hc,h.pay.pole.1,h.pay.floor,un,ya,high.eq,high.w5,d0x0,d1x0,d2x0,d7x0,d11x0,d12x0,d13x0]
               ·exfalso;linarith only[h.q.he.2,d2x0,d4x1,d13x0]
              ·exfalso;linarith only[h.q.he.2,h.bi,d2x0,d4x1,d12x0]
      ·linarith only[h.q.hc,h.q.he.1,h.bi,h.pay.pole.1,un,ay,ie,lm,high.eq,high.w5,d0x0,d1x0,d2x0,d4x3]
      ·linarith only[h.q.hc,h.q.he.1,h.bi,h.pay.pole.1,un,ay,ie,lm,high.eq,high.w5,d0x0,d1x0,d2x0,d4x3]
    ·rcases h.mains60 high.toHigh53 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·exfalso;linarith only[d2x4,d3x0]
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,yn,ie,high.eq,high.w2,d0x0,d1x0,d2x0,d2x1,d3x3]
     ·exfalso;linarith only[h.q.he.2,h.q.hi,high.w2,d2x0,d2x1,d3x2]
     ·exfalso;linarith only[ie,high.w2,d2x0,d2x1,d3x1]
     ·exfalso;linarith only[ie,high.w2,d2x0,d2x1,d3x1]
   ·linarith only[h.q.he.1,h.b0,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,yn,ie,lm,high.eq,high.w2,d1x0,d1x1]
   ·linarith only[h.q.he.1,h.b0,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,yn,ie,lm,high.eq,high.w2,d1x0,d1x1]
   ·linarith only[h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,yn,cm,ie,lm,high.eq,high.w2,d1x1]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
section
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
theorem cost703x74q3:EvenRules53 32 ⟨1580845962,1094411252,-2315073130,595407597,670854951,-1101237013,-768026398,7337340,269806248,1985062060,27384414,34513939,6000,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
   ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.bi,h.so,h.pay.pos,ay,ezr,az,d0x0,d1x0,d2x0]
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,un,yn,ez,ezr,erz,d0x0,d2x0]
   ·rcases step53 r (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,re,un,yn,ezr,d0x0,d2x0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
     ·linarith only[h.q.hc,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ay,ezr,erz,d0x0,d1x1,d2x0,d3x0]
     ·rcases step53 e (0) with d4x0|d4x0
      ·linarith only[h.q.hc,h.b0,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ezr,d0x0,d2x0,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ay,ez,erz,d0x0,d1x1,d4x0]
   ·rcases step53 k (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ay,ez,d0x0,d1x1,d1x2,d2x0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·linarith only[h.q.hc,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ay,ez,erz,az,d0x0,d2x0,d3x0]
     ·linarith only[h.q.hc,h.q.he.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ez,erz,d0x0,d2x0,d3x0]
   ·rcases step53 k (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ay,ez,d0x0,d1x1,d1x2,d2x0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·linarith only[h.q.hc,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ay,ez,erz,az,d0x0,d2x0,d3x0]
     ·linarith only[h.q.hc,h.q.he.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ez,erz,d0x0,d2x0,d3x0]
   ·rcases step53 k (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ay,ez,d0x0,d1x1,d1x2,d2x0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·linarith only[h.q.hc,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ay,ez,erz,az,d0x0,d2x0,d3x0]
     ·linarith only[h.q.hc,h.q.he.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ez,erz,d0x0,d2x0,d3x0]
   ·rcases step53 k (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ay,ez,d0x0,d1x1,d1x2,d2x0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·linarith only[h.q.hc,h.bi,h.so,h.pay.pole.1,un,ay,ez,erz,d0x0,d1x1,d1x3,d2x0,d3x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.so,h.pay.pos,h.pay.pole.1,un,ya,ez,erz,d0x0,d1x1,d3x0]
   ·rcases step53 k (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ay,ez,d0x0,d1x1,d1x2,d2x0]
    ·linarith only[h.q.hc,h.q.he.2,h.bi,h.so,h.pay.pole.1,un,ay,ez,erz,d0x0,d1x1,d1x3,d2x0]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ay,erz,az,d0x0]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,yn,ez,kwz,d0x0]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases step53 k (2) with d0x0|d0x0
  ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,yn,hg,hw,d1x0]
   ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,un,yn,hg,ie,d0x0,d1x0,d1x2,d1x3]
  ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,uv,yn,hg,ie,hw,d0x0]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases splitMultiple53 hb0 (by decide) (2) with d0x0|d0x0
  ·rcases step53 w (38) with d1x0|d1x0
   ·rcases splitMultiple53 hb0 (by decide) (1) with d2x0|d2x0
    ·linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,cm,hg,ie,hw,high.eq,d2x0]
    ·linarith only[h.b0,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,av,yn,cm,hg,ie,high.eq,d1x0,d2x0]
   ·rcases h.highCash64 high.toHigh53 with ⟨d2x0,d2x1⟩|d2x0|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
    ·rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
     ·rcases step53 r (27) with d4x0|d4x0
      ·linarith only[h.q.hv.1,h.b0,h.so,h.pay.pos,av,ay,cm,hg,ie,high.eq,d0x0,d2x0,d3x0,d4x0]
      ·linarith only[h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pos,uv,ay,cm,hg,high.eq,d0x0,d2x0,d3x0,d4x0]
     ·rcases step53 k (19) with d4x0|d4x0
      ·rcases step53 e (0) with d5x0|d5x0
       ·exfalso;linarith only[h.q.hv.1,h.b0,h.so,ie,d1x0,d4x0,d5x0]
       ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,h.pay.pos,un,yn,cm,hg,la,high.eq,d0x0,d3x0,d5x0]
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·linarith only[h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pos,un,ay,cm,hg,high.eq,d0x0,d3x0,d4x0,d5x0]
       ·exfalso;linarith only[d2x0,d5x4]
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·rcases step53 e (0) with d4x0|d4x0
      ·exfalso;linarith only[h.q.hv.1,h.b0,h.so,ie,high.eq,d0x0,d1x0,d2x0,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.hv.2,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,hg,high.eq,d0x0,d1x0,d4x0]
     ·linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,ie,hw,high.eq,d0x0,d3x0,d3x1]
     ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,d0x0,d3x0]
     ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,d0x0,d3x0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
     ·exfalso;linarith only[ay,d2x1,d3x0]
     ·rcases splitGap53 h.q.hp (by decide) (13) with d4x0|d4x0
      ·linarith only[h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,cm,hg,ie,high.eq,d0x0,d2x1,d3x0,d4x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·linarith only[h.q.he.1,h.b0,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ay,cm,ie,high.eq,d0x0,d4x0,d5x0]
       ·linarith only[h.q.he.1,h.b0,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,cm,hg,ie,d0x0,d4x0,d5x0]
    ·linarith only[h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,h.pay.floor,un,ay,cm,hg,high.eq,d0x0,d2x2]
  ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
   ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
    ·rcases h.highCash64 high.toHigh53 with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
     ·rcases h.cash67 with d4x0|⟨d4x0,d4x1⟩
      ·exfalso;linarith only[d3x0,d4x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·rcases splitGap53 h.q.hp (by decide) (11) with d6x0|d6x0
        ·rcases splitGap53 h.modT (by decide) (10) with d7x0|d7x0
         ·rcases step53 p (18) with d8x0|d8x0
          ·exfalso;linarith only[h.q.he.1,h.q.hv.1,un,ie,lm,high.eq,d0x0,d1x0,d4x1,d6x0,d7x0,d8x0]
          ·rcases step53 k (26) with d9x0|d9x0
           ·linarith only[h.q.hc,h.q.hv.1,h.bi,un,ay,ie,lm,high.eq,d0x0,d1x0,d4x1,d5x0,d7x0,d9x0]
           ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ay,lm,high.eq,d1x0,d2x0,d4x1,d6x0,d7x0,d9x0]
         ·rcases step53 w (43) with d8x0|d8x0
          ·rcases step53 k (26) with d9x0|d9x0
           ·linarith only[h.q.hc,h.q.hv.1,h.q.ha,h.bi,h.pay.pos,un,yn,hg,ie,high.w2,d0x0,d4x1,d8x0,d9x0]
           ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.floor,un,yn,lm,high.eq,d1x0,d2x0,d4x1,d8x0,d9x0]
          ·rcases step53 a (2) with d9x0|d9x0
           ·linarith only[h.q.hc,h.bi,h.pay.pos,un,ay,ie,lm,high.eq,d0x0,d1x0,d2x0,d4x1,d8x0,d9x0]
           ·linarith only[h.q.hc,h.bi,h.pay.pos,un,ay,ie,lm,high.eq,d0x0,d1x0,d2x0,d4x1,d6x0,d9x0]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.floor,un,ay,high.eq,d0x0,d1x0,d2x0,d4x1,d5x0,d6x0]
       ·rcases splitGap53 h.q.hp (by decide) (11) with d6x0|d6x0
        ·linarith only[h.q.hc,h.bi,h.pay.pos,un,ya,ie,high.eq,high.w5,d0x0,d1x0,d2x0,d4x1,d5x0,d6x0]
        ·rcases step53 T (40) with d7x0|d7x0
         ·rcases step53 k (26) with d8x0|d8x0
          ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d0x0,d1x0,d6x0,d8x0]
          ·rcases splitGap53 h.q.hp (by decide) (12) with d9x0|d9x0
           ·rcases step53 w (45) with d10x0|d10x0
            ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,high.eq,d1x0,d2x0,d4x1,d5x0,d6x0,d7x0,d8x0,d10x0]
            ·linarith only[h.q.hc,h.bi,un,ay,ie,high.eq,high.w5,d1x0,d2x0,d4x1,d7x0,d8x0,d9x0,d10x0]
           ·rcases step53 k (27) with d10x0|d10x0
            ·linarith only[h.q.hc,h.q.hv.1,h.bi,un,ay,ie,high.eq,high.w5,d0x0,d1x0,d4x1,d7x0,d9x0,d10x0]
            ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ay,high.eq,high.w5,d0x0,d1x0,d2x0,d4x1,d7x0,d10x0]
         ·rcases splitGap53 h.modT (by decide) (10) with d8x0|d8x0
          ·rcases h.uCases with d9x0|⟨d9x0,d9x1,d9x2,d9x3,d9x4⟩
           ·exfalso;linarith only[d7x0,d8x0,d9x0]
           ·rcases step53 k (26) with d10x0|d10x0
            ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d0x0,d1x0,d6x0,d10x0]
            ·rcases splitGap53 h.q.hp (by decide) (12) with d11x0|d11x0
             ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,ay,high.eq,high.w5,d1x0,d2x0,d4x1,d8x0,d9x0,d10x0,d11x0]
             ·linarith only[h.q.hc,h.q.he.1,h.bi,ay,ie,high.eq,high.w5,d0x0,d1x0,d2x0,d4x1,d8x0,d9x0,d11x0]
          ·rcases step53 p (4) with d9x0|d9x0
           ·rcases step53 a (5) with d10x0|d10x0
            ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.floor,un,ie,high.eq,d0x0,d1x0,d4x1,d5x0,d6x0,d9x0,d10x0]
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with d11x0|d11x0
             ·exfalso;linarith only[ay,d10x0,d11x0]
             ·rcases step53 r (24) with d12x0|d12x0
              ·exfalso;linarith only[h.q.hv.1,hg,ie,high.eq,high.w5,d6x0,d10x0,d12x0]
              ·rcases splitGap53 h.q.hp (by decide) (12) with d13x0|d13x0
               ·linarith only[h.q.hc,h.bi,h.pay.pos,un,ay,ie,high.eq,high.w5,d0x0,d1x0,d2x0,d4x1,d12x0,d13x0]
               ·linarith only[h.q.hc,h.bi,h.pay.floor,un,ay,ie,high.eq,high.w5,d0x0,d1x0,d2x0,d8x0,d9x0,d13x0]
           ·rcases step53 k (26) with d10x0|d10x0
            ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d0x0,d1x0,d6x0,d10x0]
            ·rcases step53 p (6) with d11x0|d11x0
             ·rcases step53 a (5) with d12x0|d12x0
              ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.floor,un,ie,high.eq,d0x0,d1x0,d4x1,d5x0,d6x0,d11x0,d12x0]
              ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with d13x0|d13x0
               ·exfalso;linarith only[ay,d12x0,d13x0]
               ·rcases step53 r (24) with d14x0|d14x0
                ·exfalso;linarith only[h.q.hv.1,hg,ie,high.eq,high.w5,d6x0,d12x0,d14x0]
                ·rcases splitGap53 h.q.hp (by decide) (12) with d15x0|d15x0
                 ·linarith only[h.q.hc,h.bi,un,high.eq,high.w5,d0x0,d1x0,d2x0,d4x1,d9x0,d10x0,d13x0,d14x0,d15x0]
                 ·linarith only[h.q.hc,h.q.he.1,h.bi,h.pay.floor,un,ay,ie,high.eq,high.w5,d0x0,d1x0,d2x0,d8x0,d15x0]
             ·rcases step53 w (45) with d12x0|d12x0
              ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,hg,d2x0,d5x0,d6x0,d8x0,d10x0,d11x0,d12x0]
              ·rcases splitGap53 h.q.hp (by decide) (12) with d13x0|d13x0
               ·linarith only[h.q.hc,h.bi,un,ay,ie,high.eq,high.w5,d1x0,d2x0,d4x1,d10x0,d11x0,d12x0,d13x0]
               ·linarith only[h.q.hc,h.q.he.1,h.bi,un,ay,ie,high.eq,high.w5,d0x0,d1x0,d2x0,d8x0,d11x0,d13x0]
     ·rcases h.mains60 high.toHigh53 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·rcases h.cash67 with d5x0|⟨d5x0,d5x1⟩
       ·exfalso;linarith only[d4x0,d5x0]
       ·rcases step53 p (7) with d6x0|d6x0
        ·rcases step53 T (43) with d7x0|d7x0
         ·exfalso;linarith only[h.q.hv.1,h.pay.floor,un,ie,lm,high.eq,d0x0,d1x0,d3x0,d5x1,d6x0,d7x0]
         ·rcases step53 k (26) with d8x0|d8x0
          ·linarith only[h.q.hc,h.bi,h.pay.pos,un,yn,ie,lm,high.eq,d0x0,d1x0,d2x0,d3x0,d5x1,d8x0]
          ·linarith only[h.q.hc,h.bi,h.pay.floor,un,yn,ie,lm,high.eq,d1x0,d2x0,d3x0,d5x1,d6x0,d8x0]
        ·rcases step53 k (26) with d7x0|d7x0
         ·linarith only[h.q.hc,h.bi,un,yn,ie,lm,high.eq,d0x0,d1x0,d2x0,d3x0,d5x1,d6x0,d7x0]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.floor,un,yn,lm,high.eq,d1x0,d2x0,d3x0,d5x1,d7x0]
      ·rcases splitGap53 h.q.hp (by decide) (10) with d5x0|d5x0
       ·rcases step53 p (53) with d6x0|d6x0
        ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,high.eq,d0x0,d1x0,d4x1,d4x3,d5x0,d6x0]
        ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.pay.pole.1,un,yn,hg,high.w2,d0x0,d5x0,d6x0]
       ·rcases step53 p (79) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.pole.1,un,yn,ie,high.eq,d0x0,d1x0,d3x0,d4x3,d5x0,d6x0]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,yn,high.eq,d0x0,d1x0,d2x0,d4x1,d5x0,d6x0]
      ·linarith only[h.q.hc,h.q.he.2,h.bi,h.pay.pole.1,un,yn,lm,high.eq,d0x0,d1x0,d2x0,d3x0,d4x1,d4x3]
      ·exfalso;linarith only[h.q.hv.1,ie,lm,high.eq,d3x0,d4x1]
      ·exfalso;linarith only[h.q.hv.1,ie,lm,high.eq,d3x0,d4x1]
     ·rcases h.mains60 high.toHigh53 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·exfalso;linarith only[d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d1x0,d2x0,d3x1,d3x2,d3x3,d4x1]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d1x0,d2x0,d3x1,d3x2,d3x3,d4x1]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.pay.pole.1,un,ay,ie,high.eq,d0x0,d1x0,d3x1,d3x2,d4x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.pay.pole.1,un,ay,ie,high.eq,d0x0,d1x0,d3x1,d3x2,d4x3]
     ·rcases h.mains60 high.toHigh53 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·exfalso;linarith only[d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d1x0,d2x0,d3x1,d3x3,d4x1,d4x2]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with d5x0|d5x0
       ·rcases splitGap53 h.q.hp (by decide) (12) with d6x0|d6x0
        ·rcases step53 b (0) with d7x0|d7x0
         ·rcases step53 i (0) with d8x0|d8x0
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with d9x0|d9x0
           ·rcases splitGap53 h.q.hp (by decide) (11) with d10x0|d10x0
            ·rcases step53 a (2) with d11x0|d11x0
             ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,un,ay,lm,high.eq,d0x0,d1x0,d2x0,d3x3,d4x1,d7x0,d11x0]
             ·linarith only[h.q.hc,h.pay.pole.1,un,ay,lm,high.w5,d0x0,d1x0,d2x0,d3x3,d7x0,d8x0,d10x0,d11x0]
            ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,un,ay,high.eq,d0x0,d1x0,d2x0,d3x3,d4x1,d7x0,d9x0,d10x0]
           ·rcases step53 w (45) with d10x0|d10x0
            ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,un,ya,hg,high.eq,d0x0,d2x0,d3x3,d6x0,d7x0,d9x0,d10x0]
            ·exfalso;linarith only[h.q.he.2,high.w5,d1x0,d6x0,d8x0,d10x0]
          ·exfalso;linarith only[h.q.he.2,d2x0,d4x1,d8x0]
         ·exfalso;linarith only[h.q.he.2,h.bi,d2x0,d4x1,d7x0]
        ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d1x0,d2x0,d3x3,d4x1,d5x0,d6x0]
       ·rcases step53 k (27) with d6x0|d6x0
        ·exfalso;linarith only[h.q.he.2,ya,high.eq,high.w5,d0x0,d1x0,d2x0,d4x1,d5x0,d6x0]
        ·rcases step53 e (0) with d7x0|d7x0
         ·exfalso;linarith only[h.q.hi,d2x0,d4x1,d7x0]
         ·rcases step53 w (47) with d8x0|d8x0
          ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,h.pay.floor,un,ya,hg,high.eq,d2x0,d5x0,d6x0,d7x0,d8x0]
          ·rcases step53 r (27) with d9x0|d9x0
           ·exfalso;linarith only[h.q.he.2,high.w5,d1x0,d2x0,d4x1,d8x0,d9x0]
           ·rcases splitGap53 h.q.hp (by decide) (13) with d10x0|d10x0
            ·exfalso;linarith only[h.q.he.2,d9x0,d10x0]
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (6) with d11x0|d11x0
             ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,h.pay.floor,un,ay,high.eq,d0x0,d1x0,d2x0,d7x0,d10x0,d11x0]
             ·rcases step53 b (0) with d12x0|d12x0
              ·rcases step53 i (0) with d13x0|d13x0
               ·linarith only[h.q.hc,h.pay.pole.1,h.pay.floor,un,ya,high.eq,high.w5,d0x0,d1x0,d2x0,d7x0,d11x0,d12x0,d13x0]
               ·exfalso;linarith only[h.q.he.2,d2x0,d4x1,d13x0]
              ·exfalso;linarith only[h.q.he.2,h.bi,d2x0,d4x1,d12x0]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.pay.pole.1,un,ay,ie,lm,high.eq,high.w5,d0x0,d1x0,d4x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.pay.pole.1,un,ay,ie,lm,high.eq,high.w5,d0x0,d1x0,d4x3]
    ·rcases h.mains60 high.toHigh53 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·exfalso;linarith only[d2x4,d3x0]
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,yn,ie,high.eq,high.w2,d0x0,d1x0,d2x0,d2x1,d3x3]
     ·exfalso;linarith only[h.q.he.2,h.q.hi,high.w2,d2x0,d2x1,d3x2]
     ·exfalso;linarith only[ie,high.w2,d2x0,d2x1,d3x1]
     ·exfalso;linarith only[ie,high.w2,d2x0,d2x1,d3x1]
   ·linarith only[h.q.he.1,h.b0,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,yn,ie,lm,high.eq,high.w2,d1x0,d1x1]
   ·linarith only[h.q.he.1,h.b0,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,yn,ie,lm,high.eq,high.w2,d1x0,d1x1]
   ·linarith only[h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,yn,cm,ie,lm,high.eq,high.w2,d1x1]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
