import ProximityPrize.SubmissionBinaryLower.WidePrice73
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AlignPay73
import ProximityPrize.SubmissionBinaryLower.ZeroJoin73
set_option Elab.async false

set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem G1024Pay73Mainx222a0n0:Rules53 .g 1024 ⟨157342055800228050187422318592,157342055800228050187422318592,-302225529968836953971723091968,-13062379834254186821135335824,242846172718786688900708041104,-229783792884532502079572705280,-13062379834254186821135335824,0,10577876933961377272133276743,-5614472067418659020800000,11667518102208095012941873152,17383253126266684910900391936,-131211549104811292095439555412,0,13129607050469806478058302328,8529079978857113355537686198,5900654049915956050569720834⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·linarith only[re,ezr,h.q.hc,z0x0,h.q.hi,h.pay.pos,h.pay.pole.1,un,z0x1,z0x2,z0x3]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[h.so,hz.hw,az,d0x0,h.b0,h.q.hv.1,h.q.hv.2,h.q.he.1,z0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·linarith only[h.pay.floor,hz.hw,h.q.hr,ezr,av,h.q.hc,erz,d1x1,h.q.hv.1,h.q.hv.2,h.q.hL,h.q.hX,z0x1,z0x0]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·linarith only[d0x0,hz.hw,h.q.hv.2,az,h.q.hv.1,h.q.hc,d2x1,erz,ezr,av,h.q.hL,h.q.hX,z0x1,z0x0]
    ·linarith only[d0x0,h.limit,ez,h.q.hr,h.q.hv.2,h.q.hc,d1x1,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.q.hv.1,z0x0]
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exfalso;linarith only[d2x0,d1x0]
     ·exfalso;linarith only[d2x0,d1x1]
     ·linarith only[d1x3,ez,ezr,h.q.hv.2,h.q.hc,hz.hw,h.q.hv.1,h.pay.pole.1,ut,h.q.hL,h.q.hX,z0x1,d2x0,z0x0]
     ·rcases step53 a (343) with d3x0|d3x0
      ·rcases step53 r (170) with d4x0|d4x0
       ·linarith only[d2x0,erz,h.q.hv.2,h.q.hc,hz.hw,h.q.he.1,d4x0,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.limit,z0x0]
       ·linarith only[d2x0,erz,d3x0,h.q.hc,h.q.hv.1,h.q.he.1,h.q.hv.2,d1x0,ut,h.q.hL,h.q.hX,z0x1,d4x0,z0x0]
      ·linarith only[erz,h.pay.floor,ez,h.q.he.1,h.q.hv.1,h.q.hc,d3x0,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.limit,z0x0]
     ·linarith only[d2x0,h.q.hr,h.q.hv.2,h.q.hc,ezr,h.limit,d2x1,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.q.hv.1,z0x0]
     ·linarith only[d2x0,h.q.hv.2,h.q.hr,h.q.hv.1,h.q.hc,d1x2,h.q.he.1,d1x0,ut,h.q.hL,h.q.hX,z0x1,erz,z0x0]
     ·linarith only[d2x0,h.q.hv.2,h.limit,h.q.hr,h.q.hc,h.q.he.1,erz,ezr,ut,h.q.hL,h.q.hX,z0x1,h.q.hv.1,z0x0]
     ·linarith only[d2x0,h.q.hr,h.limit,erz,h.q.hv.2,h.q.hc,h.q.he.1,h.q.hv.1,ut,h.q.hL,h.q.hX,z0x1,ezr,z0x0]
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exfalso;linarith only[d2x0,d1x0]
     ·exfalso;linarith only[d1x1,d2x0]
     ·linarith only[d1x3,h.q.he.1,ez,h.limit,h.q.hc,h.q.hv.1,d2x0,erz,d1x0,ut,h.q.hL,h.q.hX,z0x1,z0x0]
     ·linarith only[h.limit,d2x1,h.q.hr,erz,h.q.hc,h.q.hv.1,h.q.he.1,ez,d1x0,ut,h.q.hL,h.q.hX,z0x1,z0x0]
     ·linarith only[d1x3,d2x0,erz,h.q.hc,d1x0,h.q.hv.2,h.q.he.1,h.q.hv.1,ut,h.q.hL,h.q.hX,z0x1,h.q.hr,z0x0]
     ·linarith only[d2x0,erz,h.q.he.1,h.q.hv.1,h.q.hc,h.limit,ez,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.q.hr,z0x0]
     ·linarith only[d2x0,erz,h.limit,h.q.he.1,h.q.hc,d1x0,h.q.hv.2,h.q.hv.1,ut,h.q.hL,h.q.hX,z0x1,h.q.hr,z0x0]
    ·linarith only[d1x3,h.q.hv.2,ez,h.q.hv.1,h.q.hc,erz,d1x2,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.q.hr,z0x0]
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exfalso;linarith only[d2x0,d1x0]
     ·exfalso;linarith only[d2x0,d1x1]
     ·linarith only[d1x3,h.q.hv.1,h.q.he.1,h.q.hc,h.q.hv.2,d2x0,erz,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.limit,z0x0]
     ·linarith only[d2x1,h.q.hv.2,d2x0,h.q.he.1,h.q.hc,h.q.hr,ezr,h.q.hv.1,ut,h.q.hL,h.q.hX,z0x1,h.limit,z0x0]
     ·linarith only[d1x3,d2x0,h.q.he.1,h.q.hr,h.q.hc,erz,h.q.hv.2,hz.hw,d1x0,ut,h.q.hL,h.q.hX,z0x1,z0x0]
     ·linarith only[d2x0,h.q.hr,h.q.hv.1,h.q.hv.2,h.q.hc,erz,h.limit,hz.hw,d1x0,ut,h.q.hL,h.q.hX,z0x1,z0x0]
     ·linarith only[d2x0,h.q.hr,h.limit,h.q.hv.1,h.q.hc,erz,h.q.hv.2,hz.hw,d1x0,ut,h.q.hL,h.q.hX,z0x1,z0x0]
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exfalso;linarith only[d2x0,d1x0]
     ·exfalso;linarith only[d2x0,d1x1]
     ·linarith only[d1x3,h.q.hv.1,h.q.he.1,h.q.hc,h.q.hv.2,d2x0,erz,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.limit,z0x0]
     ·linarith only[h.limit,d2x1,h.q.he.1,d2x0,h.q.hr,h.q.hc,ezr,h.q.hv.2,h.q.hv.1,ut,h.q.hL,h.q.hX,z0x1,z0x0]
     ·linarith only[d1x3,d2x0,hz.hw,h.q.hr,h.q.hc,erz,h.q.hv.2,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.q.he.1,z0x0]
     ·linarith only[d2x0,h.q.hv.2,hz.hw,h.q.hr,h.q.hc,erz,h.limit,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.q.hv.1,z0x0]
     ·linarith only[d2x0,hz.hw,h.limit,h.q.hr,h.q.hc,erz,h.q.hv.2,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.q.hv.1,z0x0]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[h.so,hz.hw,az,d0x0,h.b0,h.q.hv.1,h.q.hv.2,h.q.he.1,z0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·linarith only[h.pay.floor,hz.hw,h.q.hr,ezr,av,h.q.hc,erz,d1x1,h.q.hv.1,h.q.hv.2,h.q.hL,h.q.hX,z0x1,z0x0]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·linarith only[d1x1,hz.hw,ez,az,h.q.hr,h.q.hc,h.q.hv.1,h.q.hv.2,d0x0,h.q.hL,h.q.hX,z0x1,ezr,z0x0]
    ·linarith only[d0x0,h.limit,ez,h.q.hr,h.q.hv.2,h.q.hc,d1x1,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.q.hv.1,z0x0]
    ·linarith only[d1x3,erz,h.q.hv.1,h.q.hv.2,h.q.hc,hz.hw,h.limit,d1x0,ut,h.q.hL,h.q.hX,z0x1,d0x0,z0x0]
    ·linarith only[d1x3,ezr,ez,d0x0,h.q.hc,h.q.hr,h.q.hv.2,h.q.hv.1,ut,h.q.hL,h.q.hX,z0x1,h.limit,z0x0]
    ·linarith only[d1x3,h.q.hv.2,ez,h.q.hv.1,h.q.hc,erz,d1x2,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.q.hr,z0x0]
    ·linarith only[d1x3,d0x0,ez,h.q.hv.1,h.q.hc,h.q.hr,h.q.hv.2,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.limit,z0x0]
    ·linarith only[d1x3,d0x0,ez,h.q.hv.1,h.q.hc,h.q.hr,h.q.hv.2,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.limit,z0x0]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[h.so,hz.hw,az,d0x0,h.b0,h.q.hv.1,h.q.hv.2,h.q.he.1,z0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·linarith only[h.pay.floor,hz.hw,h.q.hr,ezr,av,h.q.hc,erz,d1x1,h.q.hv.1,h.q.hv.2,h.q.hL,h.q.hX,z0x1,z0x0]
   ·linarith only[d0x0,h.q.hr,ez,az,hz.hw,h.q.hc,h.q.hv.1,h.q.hv.2,ut,h.q.hL,h.q.hX,z0x1,ezr,z0x0]
  ·linarith only[ez,kwz,h.q.hc,h.q.hi,h.pay.pos,uv,ut,h.q.hL,h.q.hX,z0x1,h.q.he.2,z0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases hf with d1x0|d1x0
    ·rcases step53 p (40909) with d2x0|d2x0
     ·rcases step53 w (-10246) with d3x0|d3x0
      ·exfalso;linarith only[h.q.hv.1,h.q.ha,h.pay.floor,d2x0,ie,h.q.hv.2,h.q.hK,d3x0]
      ·rcases splitMultiple53 hb0 (by decide) (-49) with d4x0|d4x0
       ·linarith only[cm,h.pay.floor,h.q.he.2,h.q.hK,ie,d1x0,av,h.q.hv.1,d3x0,uk,ut,h.q.hL,h.q.hX,z0x1,d4x0]
       ·linarith only[h.q.hv.1,d1x0,h.q.he.2,h.q.hK,h.pay.floor,h.q.hc,av,h.q.hv.2,d4x0,d0x0,ut,h.q.hL,h.q.hX,z0x1,hg]
     ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
      ·rcases step53 w (-10246) with d4x0|d4x0
       ·rcases step53 p (40913) with d5x0|d5x0
        ·rcases step53 r (2047) with d6x0|d6x0
         ·exfalso;linarith only[h.q.hK,d6x0,lf,h.q.hv.2,h.q.hv.1,d4x0,uk,d5x0,d0x0]
         ·linarith only[h.q.ha,cm,h.pay.floor,h.q.he.2,ie,d3x0,av,d6x0,h.q.hv.1,uk,ut,h.q.hL,h.q.hX,z0x1,d5x0]
        ·rcases step53 w (-10247) with d6x0|d6x0
         ·rcases step53 p (40920) with d7x0|d7x0
          ·rcases splitMultiple53 hb0 (by decide) (-49) with d8x0|d8x0
           ·linarith only[d7x0,h.q.hv.2,h.q.hK,uk,h.q.he.2,d3x0,h.q.hv.1,h.pay.floor,cm,av,ut,h.q.hL,h.q.hX,z0x1,d8x0]
           ·exfalso;linarith only[h.q.hv.1,lf,ut,h.q.hv.2,d8x0,d6x0,d0x0,d7x0]
          ·rcases step53 w (-10248) with d8x0|d8x0
           ·rcases splitMultiple53 hb0 (by decide) (-49) with d9x0|d9x0
            ·linarith only[lf,h.q.hv.1,d0x0,h.q.he.2,ie,d3x0,av,h.pay.floor,cm,uk,ut,h.q.hL,h.q.hX,z0x1,d9x0]
            ·linarith only[h.q.hv.1,d1x0,h.q.he.2,lf,ut,h.q.hv.2,h.q.hc,d9x0,hg,d8x0,d0x0,h.q.hL,h.q.hX,z0x1]
           ·rcases h.vCases with d9x0|⟨d9x0,d9x1,d9x2,d9x3,d9x4,d9x5⟩
            ·rcases splitMultiple53 hb0 (by decide) (-49) with d10x0|d10x0
             ·linarith only[d7x0,d8x0,h.q.hK,d9x0,h.q.he.2,d3x0,h.q.hv.2,cm,uk,ut,h.q.hL,h.q.hX,z0x1,d10x0]
             ·linarith only[h.q.hv.1,d1x0,h.q.he.2,lf,ut,h.q.hv.2,h.q.hc,d10x0,hg,d6x0,d0x0,h.q.hL,h.q.hX,z0x1]
            ·linarith only[d1x0,h.q.he.2,lf,cm,h.q.hv.2,h.q.hK,d9x0,d6x0,uv,d0x0,h.q.hL,h.q.hX,z0x1,d3x0]
         ·rcases h.vCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4,d7x5⟩
          ·rcases splitMultiple53 hb0 (by decide) (-49) with d8x0|d8x0
           ·linarith only[d5x0,d6x0,h.q.hK,d7x0,h.q.he.2,d3x0,h.q.hv.2,cm,uk,ut,h.q.hL,h.q.hX,z0x1,d8x0]
           ·linarith only[h.q.hv.1,d1x0,h.q.he.2,lf,ut,h.q.hv.2,h.q.hc,d8x0,hg,d4x0,d0x0,h.q.hL,h.q.hX,z0x1]
          ·linarith only[h.q.hK,h.q.he.2,lf,d1x0,h.q.hv.2,d3x0,d7x0,d4x0,uv,d0x0,h.q.hL,h.q.hX,z0x1,cm]
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·rcases splitMultiple53 hb0 (by decide) (-49) with d6x0|d6x0
         ·linarith only[d2x0,h.q.hv.2,d5x0,h.q.hK,h.q.he.2,d3x0,d4x0,cm,uk,ut,h.q.hL,h.q.hX,z0x1,d6x0]
         ·linarith only[d1x0,h.q.he.2,d6x0,d5x0,h.q.hc,h.q.hv.2,hg,d0x0,ut,h.q.hL,h.q.hX,z0x1,d2x0]
        ·linarith only[d5x1,d1x0,h.q.he.2,d0x0,h.pay.floor,h.q.hc,d5x0,h.q.hv.2,hg,uk,ut,h.q.hL,h.q.hX,z0x1,lf]
      ·linarith only[h.q.hv.1,d3x1,h.q.he.2,h.q.hK,ie,d1x0,h.pay.floor,av,d3x0,d0x0,ut,h.q.hL,h.q.hX,z0x1,lf]
      ·linarith only[h.q.hv.1,d3x1,h.q.he.2,h.q.hK,ie,d1x0,h.pay.floor,av,d3x0,d0x0,ut,h.q.hL,h.q.hX,z0x1,lf]
      ·linarith only[h.q.hv.1,h.q.he.2,h.q.hK,ie,d3x1,d1x0,h.pay.floor,av,d3x0,d0x0,ut,h.q.hL,h.q.hX,z0x1,lf]
    ·linarith only[z0x0,d1x0,h.q.he.2,h.so,h.q.ha,h.q.hc,h.b0,h.q.hi,av,h.pay.pos,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,hg]
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.q.he.2,d1x0,d0x2,uk,h.q.hv.1,h.pay.floor,h.q.hc,h.q.hv.2,h.pay.pos,av,h.q.hL,h.q.hX,z0x1,um,hg]
    ·linarith only[h.q.he.2,d1x0,h.so,z0x0,h.q.hv.1,d0x0,h.q.hc,h.b0,av,h.q.hi,h.pay.pos,un,h.q.hL,h.q.hX,z0x1,hg]
  ·rcases hf with d0x0|d0x0
   ·linarith only[z0x0,h.q.hv.2,h.q.hi,h.q.hc,h.q.he.2,d0x0,h.pay.pos,uv,ut,h.q.hL,h.q.hX,z0x1,hg]
   ·linarith only[h.so,z0x0,h.q.he.2,h.q.hv.1,h.q.hi,h.q.hc,h.b0,av,d0x0,h.pay.pos,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,hg]
  ·linarith only[h.pay.pos,ie,h.q.he.2,her,gr,cm,h.q.hi,uv,ut,h.q.hL,h.q.hX,z0x2,z0x0]
  ·linarith only[hw,h.pay.floor,ie,av,h.q.he.2,her,gr,ut,cm,uv,h.q.hL,h.q.hX,z0x2,h.q.hv.1,z0x0]
  ·linarith only[hw,h.pay.floor,ie,av,h.q.he.2,her,gr,uv,cm,ut,h.q.hL,h.q.hX,z0x1,h.q.hv.1,z0x0]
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
    ·linarith only[hk,h.q.hi,h.so,h.q.ha,d0x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pos,h.pay.pole.1,un,wax0,hX,wax1,lmu,hg]
    ·linarith only[hk,h.q.hv.2,h.q.hi,d0x0,h.q.hc,h.q.he.2,h.pay.pos,uv,ut,wax0,hX,wax1,lmu,hg]
   ·rcases nu with d0x0|d0x0
    ·linarith only[hk,h.q.hi,h.so,h.q.ha,d0x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pos,h.pay.pole.1,un,wax3,wax0,hg,xmu,wax1]
    ·linarith only[hk,h.q.hv.2,h.q.hi,d0x0,h.q.hc,h.q.he.2,h.pay.pos,uv,ut,wax3,wax0,hg,xmu,wax1]
   ·rcases nu with d0x0|d0x0
    ·linarith only[hk,h.q.hi,h.so,h.q.ha,wax0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pos,h.pay.pole.1,un,hg,d0x0,xmu,lmu,wax3]
    ·linarith only[hk,h.q.hv.2,h.q.hi,wax0,h.q.hc,h.q.he.2,h.pay.pos,uv,ut,hg,d0x0,xmu,lmu,wax3]
   ·rcases nu with d0x0|d0x0
    ·linarith only[hk,h.q.hi,h.so,rv,d0x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pos,h.pay.pole.1,un,re,hg,xmu,lmu,wax2]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.fix with d2x0|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[hk,d2x0,d1x0,g0x0,h.q.he.2,h.pay.pos,ue,ut,wax1,cm,wax0,re,wax2]
      ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
       ·exfalso;linarith only[d2x0,d3x0]
       ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
        ·linarith only[hk,d1x0,h.q.hi,h.q.he.2,g0x0,d2x0,h.pay.pos,d4x0,wax1,cm,wax0,re,wax2]
        ·linarith only[ur,hk,h.q.he.2,d4x2,h.q.hv.2,g0x0,uv,d3x1,h.pay.pos,wax1,cm,wax0,uk,d4x0,wax2]
     ·have vr:=hv d1x0
      rcases nearDiv53 nuq with d2x0|⟨d2x0,d2x1⟩
      ·linarith only[hk,h.q.hv.2,d0x0,g0x0,h.q.hi,h.q.he.2,h.pay.pos,uv,ut,wax1,cm,wax0,d2x0,wax2]
      ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
       ·exfalso;linarith only[vr,h.q.he.2,d3x0]
       ·linarith only[d3x0,ie,h.q.hi,h.q.he.2,g0x0,h.pay.pos,uv,ut,wax1,cm,wax0,hk,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[hk,h.q.hi,h.so,h.q.ha,d0x0,av,h.b0,h.q.he.2,cm,h.pay.pos,h.pay.pole.1,un,y,hX,xmu,lmu,g0x0]
   ·linarith only[hk,h.q.hi,d0x0,h.q.he.2,cm,h.pay.pos,uv,ut,y,rv,xmu,lmu,ue,g0x0]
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
   ·exfalso;linarith only[hw,high.eq,h.b0,h.q.hv.2,h.q.hv.1,h.so,h.q.ha,wax0,hg]
   ·exfalso;linarith only[h.q.hv.1,h.q.ha,h.q.hv.2,wax0,h.b0,hw,h.so,high.eq,hg]
   ·linarith only[av,un,h.pay.pole.1,la,h.q.he.2,h.q.hc,h.b0,h.q.hv.2,hg,high.eq,h.pay.pos,wax1,h.q.hX,wax2,wax0]
   ·linarith only[h.q.he.2,high.eq,av,h.so,la,h.q.hc,h.b0,h.pay.pos,hg,h.pay.pole.1,un,h.q.hL,h.q.hX,wax1,wax0]
   ·linarith only[h.b0,high.eq,h.so,la,h.q.hc,h.q.he.2,h.pay.pos,hg,av,h.pay.pole.1,un,wax1,wax2,wax3,wax0]
   ·rcases splitGap53 h.q.hp (by decide) (358) with d0x0|d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (357) with d2x0|d2x0
      ·exfalso;linarith only[h.q.hv.2,h.q.hv.1,h.so,h.q.he.2,h.q.ha,high.eq,h.b0,hg,d2x0,wax0]
      ·linarith only[la,high.eq,hg,h.q.ha,d2x0,h.q.hc,h.b0,h.q.he.2,ut,h.pay.pos,av,d1x0,h.q.hL,wax1,wax2,wax0]
     ·exfalso;linarith only[d1x3,d1x1,high.eq,h.q.he.2,hg,d0x0,wax0]
    ·linarith only[cm,g0x0,h.q.he.2,d0x0,h.pay.pos,uv,h.q.hi,h.q.hv.2,ut,h.q.hL,wax1,wax2,wax0]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exfalso;linarith only[d0x0,d1x0]
     ·rcases splitGap53 h.q.hp (by decide) (340) with d2x0|d2x0
      ·exfalso;linarith only[hg,h.q.ha,h.q.hv.2,h.q.hv.1,d2x0,lm,h.q.he.2]
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
        ·rcases step53 T (1379) with d5x0|d5x0
         ·rcases step53 p (1295) with d6x0|d6x0
          ·rcases step53 k (852) with d7x0|d7x0
           ·exfalso;linarith only[ie,lm,d7x0,high.eq,g0x0,h.q.hv.1,h.q.hv.2,wax0]
           ·linarith only[d7x0,d6x0,d5x0,h.q.he.2,high.eq,g0x0,d1x1,cm,h.pay.floor,d3x0,wax1,h.q.hX,wax2,wax0,d4x0]
          ·rcases splitGap53 h.modT (by decide) (344) with d7x0|d7x0
           ·rcases step53 a (0) with d8x0|d8x0
            ·rcases splitGap53 h.modT (by decide) (343) with d9x0|d9x0
             ·rcases step53 r (682) with d10x0|d10x0
              ·exfalso;linarith only[ie,h.q.hv.1,hg,d10x0,h.q.ha,lm,d2x0]
              ·linarith only[d9x0,h.q.hi,d2x0,d10x0,d8x0,high.eq,g0x0,d1x1,cm,d4x0,av,wax1,h.q.hX,wax2,wax0]
             ·rcases step53 r (682) with d10x0|d10x0
              ·exfalso;linarith only[hg,d2x0,ie,h.q.hv.1,lm,d10x0,h.q.ha]
              ·linarith only[d10x0,d9x0,h.q.he.2,cm,d8x0,high.eq,g0x0,av,d1x1,un,h.pay.floor,wax1,h.q.hX,wax2,wax0]
            ·rcases step53 e (0) with d9x0|d9x0
             ·linarith only[h.pay.floor,d9x0,ie,lm,high.eq,g0x0,d8x0,d1x1,cm,d4x0,d3x0,wax1,h.q.hX,wax2,wax0]
             ·rcases step53 i (0) with d10x0|d10x0
              ·linarith only[h.pay.floor,d10x0,d4x0,lm,high.eq,g0x0,h.q.he.2,d1x1,cm,d8x0,d3x0,wax1,h.q.hX,wax2,wax0]
              ·rcases step53 k (852) with d11x0|d11x0
               ·exfalso;linarith only[lm,ie,h.q.hv.1,d11x0,high.eq,g0x0,h.q.hv.2,wax0]
               ·linarith only[g0x0,d2x0,d11x0,wax0,high.eq,d7x0,h.q.hv.2,d1x1,d10x0,d3x0,wax1,h.q.hX,wax2,h.q.he.2,cm]
           ·exfalso;linarith only[d7x0,d5x0,un]
         ·rcases step53 k (852) with d6x0|d6x0
          ·exfalso;linarith only[h.q.hv.1,ie,lm,high.eq,g0x0,d6x0,h.q.hv.2,wax0]
          ·rcases step53 i (0) with d7x0|d7x0
           ·linarith only[d3x0,d5x0,cm,d4x0,h.q.ha,high.eq,d7x0,d2x0,g0x0,h.pay.floor,lm,wax1,h.q.hX,wax2,wax0]
           ·rcases step53 T (1383) with d8x0|d8x0
            ·rcases splitGap53 h.modT (by decide) (345) with d9x0|d9x0
             ·linarith only[d6x0,d9x0,cm,d2x0,high.eq,g0x0,d4x0,d1x1,d7x0,h.q.he.2,wax1,h.q.hX,wax2,d3x0,wax0]
             ·exfalso;linarith only[un,d8x0,d9x0]
            ·linarith only[d6x0,h.q.hv.2,cm,d2x0,high.eq,g0x0,d4x0,d8x0,h.pay.floor,h.q.he.2,wax1,h.q.hX,wax2,d3x0,wax0]
        ·exfalso;linarith only[d0x0,d4x4]
       ·rcases splitGap53 h.q.hp (by decide) (341) with d4x0|d4x0
        ·exfalso;linarith only[h.q.hv.2,hg,d3x2,h.q.hv.1,d4x0,lm,h.q.he.2]
        ·linarith only[h.pay.floor,cm,uv,high.eq,g0x0,d4x0,d1x1,h.q.he.2,h.q.hv.1,high.w5,wax1,h.q.hX,wax2,ie,wax0]
    ·rcases splitGap53 h.q.hp (by decide) (340) with d1x0|d1x0
     ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,lm,hg,h.q.he.2,d1x0]
     ·rcases step53 p (3358) with d2x0|d2x0
      ·linarith only[d0x3,h.q.he.2,h.q.hv.2,h.q.hv.1,high.eq,g0x0,d0x1,cm,d0x0,ut,wax1,h.q.hX,wax2,d2x0,wax0]
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·rcases step53 a (0) with d4x0|d4x0
        ·linarith only[d0x3,high.eq,lm,av,d4x0,d1x0,g0x0,cm,ie,h.pay.pole.1,un,wax1,h.q.hX,wax2,wax0]
        ·rcases step53 k (853) with d5x0|d5x0
         ·linarith only[h.q.he.2,h.q.hv.2,d5x0,cm,d0x1,g0x0,d4x0,d2x0,d0x2,d0x0,ut,wax1,h.q.hX,wax2,wax0]
         ·linarith only[d0x3,high.eq,h.q.hv.2,d3x0,d5x0,cm,g0x0,d4x0,h.q.he.2,d0x0,ut,wax1,h.q.hX,wax2,wax0]
       ·linarith only[d0x3,high.eq,cm,d3x0,high.w2,g0x0,h.q.hv.2,h.q.he.2,uv,ut,wax1,h.q.hX,wax2,d3x1,wax0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.highCash64 high with ⟨d2x0,d2x1⟩|d2x0|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
      ·exfalso;linarith only[d2x0,d0x0]
      ·rcases step53 i (0) with d3x0|d3x0
       ·linarith only[d0x3,d3x0,cm,lm,g0x0,d1x0,h.q.he.2,high.eq,d0x0,ut,wax1,h.q.hX,wax2,d2x0,wax0]
       ·exfalso;linarith only[d1x0,h.q.he.2,d0x1,d3x0]
      ·linarith only[d1x0,cm,d2x3,high.eq,d0x1,g0x0,h.q.he.2,d2x2,d0x0,ut,wax1,h.q.hX,wax2,d2x1,wax0]
      ·linarith only[d2x3,cm,high.w5,lm,g0x0,h.q.he.2,d0x1,d1x0,d0x0,ut,wax1,h.q.hX,wax2,high.eq,wax0]
     ·exfalso;linarith only[h.q.hi,d0x2,high.w2,h.q.he.2,d1x0,d1x1]
    ·linarith only[d0x3,h.q.hv.1,h.q.he.2,high.eq,lm,g0x0,d0x1,cm,d0x0,ut,wax1,h.q.hX,wax2,ie,wax0]
    ·linarith only[d0x3,h.q.he.2,cm,d0x1,high.eq,g0x0,h.q.hv.1,lm,d0x0,ut,wax1,h.q.hX,wax2,ie,wax0]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exfalso;linarith only[d0x0,d1x0]
      ·linarith only[h.pay.floor,cm,h.q.hv.1,ie,high.eq,g0x0,h.q.he.2,d1x1,high.w2,av,lm,h.q.hL,h.q.hX,y7,wax0]
     ·linarith only[d0x3,high.eq,h.q.hv.2,d0x1,h.q.ha,d0x2,g0x0,cm,h.q.he.2,d0x0,ut,h.q.hL,h.q.hX,y7,wax0]
     ·linarith only[d0x3,h.q.hv.2,cm,high.w5,high.w2,g0x0,h.q.he.2,lm,d0x0,ut,h.q.hL,h.q.hX,y7,high.eq,wax0]
     ·linarith only[d0x3,h.q.hv.1,h.q.he.2,high.eq,lm,g0x0,d0x1,cm,d0x0,ut,h.q.hL,h.q.hX,y7,ie,wax0]
     ·linarith only[d0x3,h.q.hv.1,cm,d0x1,h.q.he.2,g0x0,high.eq,lm,d0x0,ut,h.q.hL,h.q.hX,y7,ie,wax0]
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exfalso;linarith only[d0x0,d1x0]
      ·linarith only[h.pay.floor,cm,h.q.hv.1,ie,high.eq,g0x0,h.q.he.2,d1x1,high.w2,av,lm,h.q.hL,h.q.hX,wax1,ge8]
     ·linarith only[d0x3,high.eq,h.q.hv.2,d0x1,h.q.ha,d0x2,g0x0,cm,h.q.he.2,av,ut,h.q.hL,h.q.hX,wax1,ge8]
     ·linarith only[d0x3,h.q.he.2,cm,high.w5,h.q.hv.2,g0x0,high.w2,lm,d0x0,ut,h.q.hL,h.q.hX,wax1,high.eq,ge8]
     ·linarith only[d0x3,lm,h.q.he.2,high.eq,d0x1,g0x0,h.q.hv.1,cm,d0x0,ut,h.q.hL,h.q.hX,wax1,ie,ge8]
     ·linarith only[d0x3,h.q.hv.1,cm,d0x1,h.q.he.2,g0x0,high.eq,lm,d0x0,ut,h.q.hL,h.q.hX,wax1,ie,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[av,high.eq,la,g0x1,d0x0,h.b0,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,un,h.q.hL,h.q.hX,y,g0x0]
   ·linarith only[h.so,av,g0x1,high.eq,la,h.b0,h.pay.pos,g0x0,h.q.he.2,h.pay.pole.1,un,d0x1,h.q.hX,y,d0x0]
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·rcases splitGap53 h.modT (by decide) (174) with d3x0|d3x0
      ·linarith only[h.pay.floor,g0x1,d3x0,ie,high.eq,g0x0,h.q.he.2,d2x1,high.w2,lm,av,h.q.hL,h.q.hX,y,d0x0]
      ·linarith only[high.eq,g0x1,h.q.hv.1,g0x0,h.q.ha,h.q.hv.2,h.q.he.2,d0x0,d3x0,av,h.pay.floor,h.q.hL,h.q.hX,y,lm]
    ·rcases step53 p (1653) with d2x0|d2x0
     ·linarith only[d1x3,h.q.hv.1,h.q.hv.2,g0x1,d2x0,high.eq,d1x1,g0x0,h.q.he.2,d1x0,ut,h.q.hL,h.q.hX,y,d0x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 k (1450) with d4x0|d4x0
       ·linarith only[h.q.he.2,d3x0,g0x1,d1x2,d2x0,d4x0,g0x0,high.eq,h.pay.pole.1,av,un,h.q.hL,h.q.hX,y,h.q.hv.2]
       ·linarith only[d1x3,d3x0,h.q.hv.2,g0x1,h.q.ha,d4x0,g0x0,h.q.he.2,high.eq,d1x0,ut,h.q.hL,h.q.hX,y,lm]
      ·linarith only[d1x3,d3x0,g0x0,g0x1,high.w2,h.q.he.2,high.eq,h.q.hv.2,uv,ut,h.q.hL,h.q.hX,y,d3x1,d0x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·linarith only[d1x3,g0x1,g0x0,high.w5,lm,h.q.he.2,d1x1,d2x0,d1x0,ut,h.q.hL,h.q.hX,y,high.eq,d0x0]
     ·exfalso;linarith only[d1x2,h.q.hi,high.w2,h.q.he.2,d2x0,d2x1]
    ·linarith only[d1x3,h.q.hv.1,h.q.he.2,high.eq,lm,d1x1,g0x1,g0x0,d1x0,ut,h.q.hL,h.q.hX,y,ie,d0x0]
    ·linarith only[d1x3,g0x1,g0x0,d1x1,high.eq,h.q.he.2,h.q.hv.1,lm,d1x0,ut,h.q.hL,h.q.hX,y,ie,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[av,g0x1,la,d0x0,high.eq,h.b0,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,un,h.q.hL,h.q.hX,y,g0x0]
   ·linarith only[h.pay.pos,g0x1,av,la,high.eq,high.w2,h.b0,h.q.he.2,g0x0,h.pay.pole.1,un,d0x1,d0x2,y,d0x0]
   ·linarith only[d0x0,g0x0,h.q.hv.1,h.q.hv.2,h.q.he.2,high.eq,h.pay.floor,av,cm,high.w2,lm,ut,h.q.hL,h.q.hX,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[av,high.eq,h.pay.floor,high.w2,g0x1,lm,h.q.he.2,h.pay.pole.1,h.pay.pos,h.q.hi,un,h.q.hL,h.q.hX,y,g0x0]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

section
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem G1024Pay73auxx668a0n1M:MixRules62 .aux 1024 ⟨11345852942002396697302025785083904,7032060545561001744913655040103424,-11498592923003440257242857388360704,3183593467695078592076317240282480,6594029999350651833112608220957328,-9777623467045730425188925461239808,-105605463219297512090715010682512,0,17833074149581124610016717050437706,-71433899282840217907056640,299457717765728556337247263119360,447147467675479896865442168179200,-5808350800473412938374804344456575,888198827067544653508296506682154,463602114942103367450702487840490,619278437858085287103533266842680,8800456458839780721563216007820⟩ 134460194604729683202381619919737:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·have mixZ:=pickZero73_0 (by decide) z0x0 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
   ·linarith only[z0x0,re,erz,ezr,h.q.hc,h.bi,h.q.hi,h.pay.pos,h.pay.pole.1,h.q.hv.1,h.cz,z0x1,z0x2,z0x3,d0x3]
   ·linarith only[z0x0,re,erz,ezr,h.q.hc,h.bi,h.q.hi,h.pay.pos,h.pay.pole.1,h.q.hv.1,z0x1,z0x2,z0x3,d0x4,d0x3]
  ·have mixZ:=pickZero73_1 (by decide) z0x0 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exfalso;linarith only[h.so,hz.hw,az,d1x0,h.b0,h.q.hv.1,h.q.hv.2,h.q.he.1,z0x0]
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·rcases splitGap53 h.modT (by decide) (514) with d3x0|d3x0
      ·rcases step53 k (255) with d4x0|d4x0
       ·linarith only[hz.hw,h.q.hr,ezr,av,h.q.hc,h.bi,erz,d2x1,d4x0,h.q.hv.1,d3x0,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,z0x0]
       ·linarith only[h.pay.floor,hz.hw,h.q.hv.1,ezr,h.q.hc,h.bi,av,d2x1,d4x0,erz,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,un,z0x0]
      ·linarith only[un,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hc,h.bi,h.q.ha,z0x0,erz,h.pay.floor,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,ezr,d3x0]
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
      ·exfalso;linarith only[d2x0,d3x0]
      ·linarith only[d1x0,hz.hw,h.q.hv.2,ezr,h.q.hv.1,h.q.hc,h.bi,d3x1,erz,h.q.hr,av,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,z0x0]
     ·linarith only[d1x0,h.limit,ez,h.q.hr,h.q.hv.2,h.q.hc,h.bi,d2x1,d2x0,ut,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,ezr,z0x0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d2x0]
      ·exfalso;linarith only[d3x0,d2x1]
      ·linarith only[d2x3,ezr,h.q.hv.1,h.q.hv.2,h.q.hc,h.bi,hz.hw,d2x2,h.pay.pole.1,un,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,d3x0,z0x0]
      ·linarith only[d3x0,erz,h.q.hv.2,h.q.hc,h.bi,hz.hw,h.q.hr,h.q.he.1,d2x0,ut,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,h.limit,z0x0]
      ·linarith only[d3x0,h.q.hr,h.q.hv.2,h.q.hc,h.bi,ezr,h.limit,erz,h.pay.pole.1,re,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,un,z0x0]
      ·linarith only[d3x0,h.q.hv.2,h.q.hr,h.q.hv.1,h.q.hc,h.bi,d2x2,h.q.he.1,d2x0,ut,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,erz,z0x0]
      ·linarith only[d3x0,h.q.hv.2,h.limit,h.q.hr,h.q.hc,h.bi,h.q.he.1,erz,ezr,ut,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,h.q.hv.1,z0x0]
      ·linarith only[d3x0,h.q.hv.2,h.limit,erz,h.q.hv.1,h.q.hc,h.bi,h.q.he.1,h.pay.pole.1,h.q.hr,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,ezr,z0x0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d2x0]
      ·exfalso;linarith only[d2x1,d3x0]
      ·linarith only[d2x3,h.q.hr,h.q.hv.1,erz,h.q.hc,h.bi,ezr,h.q.hi,h.pay.pole.1,un,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,d3x0,z0x0]
      ·linarith only[d3x0,erz,ez,h.q.hr,h.q.hc,h.bi,h.q.hv.1,h.limit,d2x0,ut,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,h.q.he.1,z0x0]
      ·linarith only[h.limit,d3x1,h.q.hr,h.q.he.1,h.q.hc,h.bi,h.q.hv.1,erz,d2x0,ut,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,ez,z0x0]
      ·linarith only[d3x0,erz,d2x3,h.q.hc,h.bi,d2x0,h.q.hv.2,h.q.he.1,h.q.hv.1,ut,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,h.q.hr,z0x0]
      ·linarith only[d3x0,erz,h.q.hv.2,h.q.hc,h.bi,h.q.hv.1,h.limit,h.q.he.1,ezr,ut,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,h.q.hr,z0x0]
      ·linarith only[d3x0,erz,h.limit,h.q.he.1,h.q.hc,h.bi,d2x0,h.q.hv.2,h.q.hv.1,ut,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,h.q.hr,z0x0]
     ·linarith only[d2x3,h.q.hv.2,h.q.hv.1,d2x2,h.q.hc,h.bi,erz,ez,d2x0,ut,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,h.q.hr,z0x0]
     ·rcases h.alignedZero73 d2x0 d2x1 with ⟨d3x0,alignedPay⟩|⟨⟨d3x0,d3x1⟩,alignedPay⟩|⟨d3x0,alignedPay⟩|⟨d3x0,alignedPay⟩|⟨d3x0,alignedPay⟩
      ·rcases alignedPay with d4x0|d4x0
       ·linarith only[d2x3,h.q.hr,h.q.he.1,h.q.hc,h.bi,hz.hw,d3x0,erz,ut,ezr,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,d4x0,z0x0]
       ·linarith only[h.limit,d4x0,ez,erz,h.q.hc,h.bi,h.q.hv.1,h.q.hr,d2x0,ut,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,h.q.he.1,z0x0]
      ·rcases alignedPay with d4x0|⟨d4x0,d4x1⟩
       ·linarith only[d3x1,erz,d3x0,h.q.he.1,h.q.hc,h.bi,h.q.hr,ezr,h.pay.pole.1,un,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,d4x0,z0x0]
       ·linarith only[d4x1,erz,h.q.hr,h.q.he.1,h.q.hc,h.bi,h.limit,ezr,h.pay.pole.1,h.q.hv.1,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,h.q.hv.2,z0x0]
      ·linarith only[d2x3,d3x0,h.q.hv.1,h.q.hr,h.q.hc,h.bi,erz,h.q.hv.2,hz.hw,d2x0,ut,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,z0x0]
      ·rcases alignedPay with d4x0|d4x0
       ·linarith only[d3x0,h.q.hr,h.q.hv.1,erz,h.q.hc,h.bi,ezr,d2x3,h.pay.pole.1,un,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,d4x0,z0x0]
       ·linarith only[d4x0,h.q.hr,h.q.hv.1,h.q.hv.2,h.q.hc,h.bi,erz,h.limit,hz.hw,d2x0,ut,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,z0x0]
      ·rcases alignedPay with d4x0|d4x0
       ·linarith only[d3x0,h.q.hr,d2x3,h.q.hv.1,h.q.hc,h.bi,ezr,erz,h.pay.pole.1,un,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,d4x0,z0x0]
       ·linarith only[d4x0,h.q.hr,h.limit,h.q.hv.1,h.q.hc,h.bi,erz,h.q.hv.2,hz.hw,d2x0,ut,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,z0x0]
     ·rcases h.alignedZero73 d2x0 d2x1 with ⟨d3x0,alignedPay⟩|⟨⟨d3x0,d3x1⟩,alignedPay⟩|⟨d3x0,alignedPay⟩|⟨d3x0,alignedPay⟩|⟨d3x0,alignedPay⟩
      ·rcases alignedPay with d4x0|d4x0
       ·linarith only[d2x3,h.q.hr,un,h.q.hc,h.bi,re,d3x0,ezr,h.pay.pole.1,erz,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,d4x0,z0x0]
       ·linarith only[h.q.hr,d4x0,ez,erz,h.q.hc,h.bi,h.q.hv.1,h.limit,d2x0,ut,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,h.q.he.1,z0x0]
      ·rcases alignedPay with d4x0|⟨d4x0,d4x1⟩
       ·linarith only[d2x3,d3x1,re,h.q.hr,h.q.hc,h.bi,ezr,erz,h.pay.pole.1,un,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,d4x0,z0x0]
       ·linarith only[d4x1,h.q.he.1,h.q.hr,h.limit,h.q.hc,h.bi,ezr,erz,h.pay.pole.1,h.q.hv.1,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,h.q.hv.2,z0x0]
      ·linarith only[d2x3,d3x0,hz.hw,h.q.hr,h.q.hc,h.bi,erz,h.q.hv.2,d2x0,ut,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,h.q.hv.1,z0x0]
      ·rcases alignedPay with d4x0|d4x0
       ·linarith only[d3x0,erz,h.q.hv.1,h.q.hr,h.q.hc,h.bi,ezr,d2x3,h.pay.pole.1,un,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,d4x0,z0x0]
       ·linarith only[d4x0,h.q.hv.2,hz.hw,h.q.hr,h.q.hc,h.bi,erz,h.limit,d2x0,ut,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,h.q.hv.1,z0x0]
      ·rcases alignedPay with d4x0|d4x0
       ·linarith only[d3x0,re,d2x3,h.q.hr,h.q.hc,h.bi,ezr,erz,h.pay.pole.1,un,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,d4x0,z0x0]
       ·linarith only[d4x0,hz.hw,h.limit,h.q.hr,h.q.hc,h.bi,erz,h.q.hv.2,d2x0,ut,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,h.q.hv.1,z0x0]
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exfalso;linarith only[hz.hw,az,d1x0,h.b0,h.q.hv.1,h.q.hv.2,h.so,h.q.he.1,z0x0]
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·linarith only[d0x1,hz.hw,h.q.hr,ezr,av,h.q.hc,h.bi,erz,d2x1,h.q.hv.1,h.q.hv.2,h.pay.floor,h.q.hL,h.q.hX,z0x1,d0x2,z0x0]
    ·linarith only[d0x1,h.q.hr,ez,az,hz.hw,h.q.hc,h.bi,h.q.hv.1,h.q.hv.2,ut,d1x0,h.q.hL,h.q.hX,z0x1,d0x2,ezr,z0x0]
  ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1⟩
   ·linarith only[rb,hz.hw,h.q.hr,az,h.pay.floor,h.q.hc,h.bi,h.q.hv.1,h.q.hv.2,ezr,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,ez,z0x0]
  ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1⟩
   ·linarith only[rb,hz.hw,h.q.hr,az,h.pay.floor,h.q.hc,h.bi,h.q.hv.1,h.q.hv.2,ezr,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,ez,z0x0]
  ·have mixZ:=pickZero73_4 (by decide) z0x0 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases h.fix with d1x0|⟨d1x0,d1x1,d1x2⟩
    ·rcases splitGap53 h.q.hp (by decide) (127) with d2x0|d2x0
     ·exfalso;linarith only[kwz,d2x0,h.q.hv.1,ez,z0x0]
     ·rcases h.neg hz with d3x0|⟨d3x0,d3x1⟩
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases h.zeros60 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
        ·exfalso;linarith only[d5x0,d1x0]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d6x0|d6x0
         ·linarith only[d1x0,ay,d2x0,d4x0,h.q.hc,h.bi,h.so,h.q.hi,h.pay.pos,d5x1,ut,h.cz,h.q.hL,d0x1,z0x1,d0x2,d6x0,d0x0]
         ·rcases step53 k (0) with d7x0|d7x0
          ·linarith only[h.so,d7x0,h.q.hv.1,h.q.hc,h.bi,d2x0,h.q.he.1,h.pay.pos,d1x0,ut,h.cz,h.q.hL,d0x1,z0x1,d0x2,d0x0]
          ·linarith only[d4x0,ez,d2x0,h.q.hi,h.q.hc,h.bi,d7x0,h.pay.pos,d1x0,ut,h.cz,h.q.hL,d0x1,z0x1,d0x2,d0x0]
        ·linarith only[ez,h.q.hv.1,h.so,d5x1,h.q.hc,h.bi,d5x2,h.pay.floor,d1x0,ut,h.cz,h.q.hL,d0x1,z0x1,d0x2,h.q.he.2,z0x0]
        ·linarith only[d5x3,ez,h.so,d5x1,h.q.hc,h.bi,d5x2,h.q.hi,d1x0,ut,h.cz,h.q.hL,d0x1,z0x1,d0x2,h.q.he.2,z0x0]
        ·linarith only[ez,h.q.hv.1,h.so,d5x1,h.q.hc,h.bi,d5x2,h.pay.floor,d1x0,ut,h.cz,h.q.hL,d0x1,z0x1,d0x2,h.q.he.2,z0x0]
        ·linarith only[h.q.he.2,h.q.hv.1,h.so,d5x1,h.q.hc,h.bi,d5x3,d5x2,d1x0,ut,h.cz,h.q.hL,d0x1,z0x1,d0x2,ez,z0x0]
        ·linarith only[h.q.he.2,h.q.hv.1,h.so,d5x1,h.q.hc,h.bi,d5x3,d5x2,d1x0,ut,h.cz,h.q.hL,d0x1,z0x1,d0x2,ez,z0x0]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        linarith only[d3x0,d4x0,ut,h.q.hi,h.q.hc,h.b0,h.so,h.pay.pos,ez,h.cz,h.q.hL,d0x1,z0x1,d0x2,d1x0,z0x0]
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·linarith only[d3x0,d2x0,h.q.hc,h.bi,h.q.hi,ut,h.pay.pos,d1x0,d4x0,h.cz,h.q.hL,d0x1,z0x1,d0x2,d0x0]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        linarith only[ut,d4x0,h.q.hi,h.q.hc,h.bi,kz,d3x1,h.pay.pos,d1x0,ez,h.cz,h.q.hL,d0x1,z0x1,d0x2,z0x0]
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d2x0,d1x0]
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases splitGap53 h.q.hp (by decide) (127) with d4x0|d4x0
       ·exfalso;linarith only[kwz,h.q.hv.1,ez,d4x0,z0x0]
       ·linarith only[d1x0,d3x0,d4x0,d1x1,h.q.hc,h.bi,h.q.hi,h.pay.pos,h.so,h.cz,h.q.hL,d0x1,z0x1,d0x2,h.q.he.2,d0x0]
      ·rcases splitGap53 h.q.hp (by decide) (127) with d4x0|d4x0
       ·exfalso;linarith only[kwz,h.q.hv.1,ez,d4x0,z0x0]
       ·rcases step53 T (10) with d5x0|d5x0
        ·linarith only[h.q.he.2,d2x1,d4x0,h.q.hi,h.q.hc,h.bi,d3x4,d5x0,av,d1x1,h.cz,h.q.hL,d0x1,z0x1,d0x2,d3x0,z0x0]
        ·rcases splitGap53 h.modT (by decide) (2) with d6x0|d6x0
         ·exfalso;linarith only[d5x0,d6x0,um]
         ·linarith only[d6x0,h.q.he.2,d4x0,um,h.q.hc,h.bi,d3x4,h.pay.pos,d1x1,h.cz,h.q.hL,d0x1,z0x1,d0x2,h.q.hi,d0x0]
   ·rcases h.fix with d1x0|⟨d1x0,d1x1,d1x2⟩
    ·rcases splitGap53 h.q.hp (by decide) (127) with d2x0|d2x0
     ·exfalso;linarith only[kwz,d2x0,h.q.hv.1,ez,z0x0]
     ·rcases h.neg hz with d3x0|⟨d3x0,d3x1⟩
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases h.zeros60 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
        ·exfalso;linarith only[d1x0,d5x0]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d6x0|d6x0
         ·linarith only[d0x1,d1x0,ay,d2x0,d4x0,h.q.hc,h.bi,h.so,h.q.hi,h.pay.pos,d5x1,ut,h.q.hL,h.q.hX,z0x1,d0x2,d6x0,d0x0]
         ·rcases step53 k (0) with d7x0|d7x0
          ·linarith only[d0x1,h.so,d7x0,h.q.hv.1,h.q.hc,h.bi,d2x0,h.q.he.1,h.pay.pos,d1x0,ut,h.q.hL,h.q.hX,z0x1,d0x2,d0x0]
          ·linarith only[d0x1,ez,d2x0,h.q.hi,h.q.hc,h.bi,d7x0,h.pay.pos,d1x0,ut,d4x0,h.q.hL,h.q.hX,z0x1,d0x2,d0x0]
        ·linarith only[d0x1,h.q.hv.1,h.so,d5x1,h.q.hc,h.bi,d5x2,h.pay.floor,d1x0,ut,ez,h.q.hL,h.q.hX,z0x1,d0x2,h.q.he.2,z0x0]
        ·linarith only[d0x1,ez,h.so,d5x1,h.q.hc,h.bi,d5x2,h.q.hi,d1x0,ut,d5x3,h.q.hL,h.q.hX,z0x1,d0x2,h.q.he.2,z0x0]
        ·linarith only[d0x1,h.q.hv.1,h.so,d5x1,h.q.hc,h.bi,d5x2,h.pay.floor,d1x0,ut,ez,h.q.hL,h.q.hX,z0x1,d0x2,h.q.he.2,z0x0]
        ·linarith only[d0x1,h.q.hv.1,h.so,d5x1,h.q.hc,h.bi,d5x3,d5x2,d1x0,ut,h.q.he.2,h.q.hL,h.q.hX,z0x1,d0x2,ez,z0x0]
        ·linarith only[d0x1,h.q.hv.1,h.so,d5x1,h.q.hc,h.bi,d5x3,d5x2,d1x0,ut,h.q.he.2,h.q.hL,h.q.hX,z0x1,d0x2,ez,z0x0]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        linarith only[d0x1,d4x0,ut,h.q.hi,h.q.hc,h.b0,h.so,h.pay.pos,ez,d3x0,h.q.hL,h.q.hX,z0x1,d0x2,d1x0,z0x0]
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·linarith only[d0x1,d2x0,h.q.hc,h.bi,h.q.hi,ut,h.pay.pos,d1x0,d4x0,d3x0,h.q.hL,h.q.hX,z0x1,d0x2,d0x0]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        linarith only[d0x1,ut,d4x0,h.q.hi,h.q.hc,h.bi,kz,d3x1,h.pay.pos,d1x0,ez,h.q.hL,h.q.hX,z0x1,d0x2,z0x0]
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d2x0,d1x0]
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases splitGap53 h.q.hp (by decide) (127) with d4x0|d4x0
       ·exfalso;linarith only[kwz,h.q.hv.1,ez,d4x0,z0x0]
       ·linarith only[d0x1,d3x0,d4x0,d1x1,h.q.hc,h.bi,h.q.hi,h.pay.pos,h.so,d1x0,h.q.hL,h.q.hX,z0x1,d0x2,h.q.he.2,d0x0]
      ·rcases splitGap53 h.q.hp (by decide) (127) with d4x0|d4x0
       ·exfalso;linarith only[kwz,h.q.hv.1,ez,d4x0,z0x0]
       ·rcases step53 T (10) with d5x0|d5x0
        ·linarith only[d0x1,d2x1,d4x0,h.q.hi,h.q.hc,h.bi,d3x4,d5x0,av,d1x1,h.q.he.2,h.q.hL,h.q.hX,z0x1,d0x2,d3x0,z0x0]
        ·rcases splitGap53 h.modT (by decide) (2) with d6x0|d6x0
         ·exfalso;linarith only[d6x0,um,d5x0]
         ·linarith only[d0x1,h.q.he.2,d4x0,um,h.q.hc,h.bi,d3x4,h.pay.pos,d1x1,d6x0,h.q.hL,h.q.hX,z0x1,d0x2,h.q.hi,d0x0]
   ·linarith only[ez,kwz,h.q.hc,h.bi,h.q.hi,uk,h.pay.pos,uv,ut,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,h.q.he.2,d0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·obtain ⟨d0x0,d0x1⟩:=jointFarLeft73 mix z0x0
   rcases hf with d1x0|d1x0
   ·linarith only[uk,d1x0,h.q.he.2,h.q.hi,h.pay.floor,h.q.hc,h.bi,av,h.q.hv.2,h.pay.pos,ut,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,uv,hg]
   ·linarith only[z0x0,d1x0,h.q.he.2,h.so,h.q.ha,h.q.hc,h.bi,h.q.hi,av,h.pay.pos,h.pay.pole.1,h.q.hv.1,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,hg]
  ·obtain ⟨d0x0,d0x1,d0x2⟩:=jointFarOne73 mix z0x0 (by decide)
   rcases hf with d1x0|d1x0
   ·linarith only[h.so,z0x0,h.q.hv.2,h.q.hc,h.bi,h.q.he.2,d1x0,h.pay.pos,uv,ut,h.cz,h.q.hL,h.q.hX,z0x1,d0x2,h.q.hv.1,hg]
   ·linarith only[h.so,z0x0,h.q.he.2,h.q.hv.1,h.q.hi,h.q.hc,h.bi,av,d1x0,h.pay.pos,h.pay.pole.1,un,h.cz,h.q.hL,h.q.hX,z0x1,d0x2,hg]
  ·rcases jointFarTwo73 mix z0x0 hp (by decide) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[h.pay.pos,h.so,ie,h.q.he.2,her,h.q.hc,h.bi,cm,h.q.hi,uv,ut,h.cz,d0x1,h.q.hX,z0x2,d0x2,z0x0]
   ·linarith only[hw,h.pay.floor,ie,h.q.he.2,her,h.q.hc,h.bi,av,cm,h.q.hi,uv,ut,h.cz,h.q.hL,h.q.hX,z0x2,d0x1,d0x0]
  ·obtain ⟨d0x0,d0x1⟩:=jointFarRest73 mix z0x0 (by decide) (by decide)
   linarith only[hw,h.pay.floor,ie,av,h.q.he.2,her,h.q.hc,h.bi,ut,cm,uv,h.q.hi,h.cz,h.q.hL,h.q.hX,z0x2,d0x1,z0x0]
  ·obtain ⟨d0x0,d0x1⟩:=jointFarRest73 mix z0x0 (by decide) (by decide)
   linarith only[hw,h.pay.floor,ie,av,h.q.he.2,her,h.q.hc,h.bi,uv,cm,h.q.hi,ut,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,z0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  rcases h.step hg with g0x0|g0x0
  ·obtain ⟨M,nu,lmu,xmu,nuq,paired⟩:=commonBands73 (by decide) g0x0 cost mix mix (by decide) (by decide) (by decide)
   simp only[Mode53.spec,gSpec45,pSpec45,TSpec62,auxSpec] at paired
   rcases paired with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·obtain ⟨d0x0,d0x1⟩:=mixCell
    rcases nu with d1x0|d1x0
    ·linarith only[hk,h.q.hi,h.so,h.q.ha,d1x0,h.q.hc,h.bi,h.q.he.2,av,h.pay.pos,h.pay.pole.1,h.q.hv.1,h.cz,d0x0,hX,wax1,d0x1,lmu,hg]
    ·linarith only[h.so,hk,h.q.hv.2,d1x0,h.q.hc,h.bi,h.q.he.2,h.pay.pos,uv,ut,h.cz,d0x0,hX,wax1,d0x1,lmu,h.q.hv.1,hg]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixCell
    rcases nu with d1x0|d1x0
    ·linarith only[hk,h.q.hi,h.so,h.q.ha,d1x0,h.q.hc,h.bi,h.q.he.2,av,h.pay.pos,h.pay.pole.1,h.q.hv.1,h.cz,wax3,d0x0,hg,d0x3,xmu,wax1]
    ·linarith only[h.so,hk,h.q.hv.2,d1x0,h.q.hc,h.bi,h.q.he.2,h.pay.pos,uv,ut,h.cz,wax3,d0x0,hg,d0x3,xmu,h.q.hv.1,wax1]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixCell
    rcases nu with d1x0|d1x0
    ·linarith only[hk,h.q.hi,h.so,h.q.ha,d0x0,h.q.hc,h.bi,h.q.he.2,av,h.pay.pos,h.pay.pole.1,h.q.hv.1,h.cz,hg,d1x0,d0x3,xmu,lmu,wax3]
    ·have d2x0:=d1x0
     rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
     ·rcases splitGap53 h.q.hp (by decide) (255) with d4x0|d4x0
      ·linarith only[h.so,hk,h.q.he.2,lmu,wax0,h.q.hc,h.bi,d4x0,h.pay.pos,d3x0,ut,h.cz,hg,d1x0,d0x3,xmu,h.q.hv.2,wax3]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,wax2,h.q.hc,h.bi,h.q.he.2,h.pay.pos,uv,ut,h.cz,cm,d0x3,wax1,d4x0,wax3]
     ·rcases step53 T (2) with d4x0|d4x0
      ·rcases step53 k (169) with d5x0|d5x0
       ·exfalso;linarith only[hk,h.q.hv.2,d5x0,wax0,h.b0,h.q.hv.1,h.so,hg,d2x0]
       ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
        ·rcases step53 r (511) with d7x0|d7x0
         ·linarith only[d3x1,hk,h.q.hv.2,d7x0,lmu,wax0,h.q.hc,h.bi,h.q.he.2,h.pay.pos,av,d5x0,h.cz,hg,d1x0,d0x3,xmu,d4x0,wax3]
         ·rcases splitGap53 h.q.hp (by decide) (255) with d8x0|d8x0
          ·exfalso;linarith only[h.q.he.2,d8x0,d7x0]
          ·linarith only[hk,d6x0,d3x0,h.q.he.2,wax2,h.q.hc,h.bi,h.so,h.q.hi,h.pay.pos,h.cz,cm,d0x3,wax1,d8x0,um,wax3]
        ·have vr:=hv d6x0
         exfalso;linarith only[d6x4,d3x0]
      ·rcases step53 a (3) with d5x0|d5x0
       ·rcases step53 k (169) with d6x0|d6x0
        ·exfalso;linarith only[h.so,hk,h.q.hv.2,d6x0,wax0,h.b0,h.q.hv.1,hg,d2x0]
        ·rcases h.vCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4,d7x5⟩
         ·rcases step53 r (511) with d8x0|d8x0
          ·rcases step53 T (7) with d9x0|d9x0
           ·rcases h.uCases with d10x0|⟨d10x0,d10x1,d10x2,d10x3,d10x4⟩
            ·linarith only[hk,h.q.hv.2,d8x0,lmu,wax0,h.q.hc,h.bi,h.q.he.2,h.pay.pos,d10x0,h.cz,hg,d1x0,d0x3,xmu,d4x0,d6x0,wax3]
            ·rcases splitGap53 h.modT (by decide) (1) with d11x0|d11x0
             ·linarith only[d3x1,hk,lmu,d8x0,wax0,h.q.hc,h.bi,d6x0,ie,d10x2,h.q.he.2,h.cz,hg,d1x0,d0x3,xmu,d11x0,um,wax3]
             ·exfalso;linarith only[d10x0,d11x0,d9x0]
           ·rcases splitGap53 h.modT (by decide) (1) with d10x0|d10x0
            ·exfalso;linarith only[d10x0,d9x0,um]
            ·linarith only[d6x0,hk,h.q.hv.2,d8x0,lmu,wax0,h.q.hc,h.bi,h.q.he.2,h.pay.pos,d10x0,h.cz,hg,d1x0,d0x3,xmu,um,wax3]
          ·rcases splitGap53 h.q.hp (by decide) (255) with d9x0|d9x0
           ·exfalso;linarith only[h.q.he.2,d9x0,d8x0]
           ·linarith only[h.so,hk,d7x0,d4x0,h.q.he.2,wax2,h.q.hc,h.bi,h.q.hi,h.pay.pos,h.cz,cm,d0x3,wax1,d9x0,um,wax3]
         ·have vr:=hv d7x0
          exfalso;linarith only[d4x0,d7x4]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d6x0|d6x0
        ·exfalso;linarith only[d5x0,ay,d6x0]
        ·rcases splitGap53 h.modT (by decide) (0) with d7x0|d7x0
         ·exfalso;linarith only[d7x0,um,d4x0]
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with d8x0|d8x0
          ·rcases step53 k (169) with d9x0|d9x0
           ·exfalso;linarith only[h.so,hk,h.q.hv.2,d9x0,wax0,h.b0,h.q.hv.1,hg,d2x0]
           ·rcases h.vCases with d10x0|⟨d10x0,d10x1,d10x2,d10x3,d10x4,d10x5⟩
            ·rcases step53 r (511) with d11x0|d11x0
             ·rcases splitGap53 h.modT (by decide) (1) with d12x0|d12x0
              ·linarith only[d3x1,hk,lmu,d11x0,wax0,h.q.hc,h.bi,d9x0,ie,um,h.q.he.2,h.cz,hg,d1x0,d0x3,xmu,d5x0,d12x0,wax3]
              ·linarith only[d9x0,hk,h.q.hv.2,d11x0,wax0,h.q.hc,h.bi,h.q.he.2,h.pay.pos,um,h.cz,hg,d1x0,d0x3,xmu,d12x0,lmu,wax3]
             ·rcases splitGap53 h.q.hp (by decide) (255) with d12x0|d12x0
              ·exfalso;linarith only[h.q.he.2,d12x0,d11x0]
              ·linarith only[h.so,hk,d10x0,wax2,h.q.hc,h.bi,h.q.he.2,h.q.hi,h.pay.pos,um,h.cz,cm,d0x3,wax1,d12x0,d7x0,wax3]
            ·have vr:=hv d10x0
             exfalso;linarith only[d5x0,d10x1]
          ·rcases step53 k (169) with d9x0|d9x0
           ·exfalso;linarith only[hk,h.q.hv.2,d9x0,wax0,h.b0,h.q.hv.1,hg,h.so,d2x0]
           ·rcases h.vCases with d10x0|⟨d10x0,d10x1,d10x2,d10x3,d10x4,d10x5⟩
            ·rcases step53 r (511) with d11x0|d11x0
             ·linarith only[d3x1,hk,lmu,d11x0,wax0,h.q.hc,h.bi,d9x0,ie,h.pay.pos,ya,h.q.he.2,h.cz,hg,d1x0,d0x3,xmu,d8x0,um,wax3]
             ·rcases splitGap53 h.q.hp (by decide) (255) with d12x0|d12x0
              ·exfalso;linarith only[h.q.he.2,d12x0,d11x0]
              ·linarith only[hk,d10x0,h.so,d7x0,wax2,h.q.hc,h.bi,h.q.he.2,h.q.hi,h.pay.pos,h.cz,cm,d0x3,wax1,d12x0,um,wax3]
            ·have vr:=hv d10x0
             exfalso;linarith only[d8x0,ya,d10x1]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    rcases nu with d1x0|d1x0
    ·linarith only[hk,h.q.hi,h.so,h.q.ha,d1x0,h.q.hc,h.bi,h.q.he.2,av,h.pay.pos,h.pay.pole.1,h.q.hv.1,h.cz,re,hg,xmu,wax2,lmu,d0x2]
    ·have d2x0:=d1x0
     rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·rcases nearDiv53 nuq with d5x0|⟨d5x0,d5x1⟩
       ·linarith only[h.so,hk,h.q.hv.2,d3x0,d1x0,h.q.hc,h.bi,h.q.he.2,h.pay.pos,d4x0,ut,h.cz,wax1,cm,wax0,wax2,d5x0,d0x2]
       ·have d6x0:=d5x0
        have d6x1:=d5x1
        rcases step53 k (0) with d7x0|d7x0
        ·linarith only[ue,re,h.q.hv.1,hk,h.q.hc,h.bi,h.so,d4x0,h.pay.pos,ut,h.cz,wax1,cm,wax0,wax2,d7x0,d0x2]
        ·linarith only[hk,re,d3x0,h.q.hc,h.bi,h.q.hi,h.pay.pos,h.q.he.2,ut,h.cz,wax1,cm,wax0,wax2,d7x0,ue,d0x2]
      ·rcases nearDiv53 nuq with d5x0|⟨d5x0,d5x1⟩
       ·linarith only[h.so,hk,h.q.hv.2,d4x1,d1x0,h.q.hc,h.bi,uv,h.q.he.2,h.pay.pos,h.cz,wax1,cm,wax0,wax2,d5x0,h.q.hv.1,d0x2]
       ·have d6x0:=d5x0
        have d6x1:=d5x1
        rcases h.cash67 with d7x0|⟨d7x0,d7x1⟩
        ·exfalso;linarith only[d4x1,d7x0]
        ·linarith only[d4x0,h.q.he.2,d4x4,ur,h.q.hc,h.bi,uv,h.q.hv.2,h.pay.pos,d7x1,h.cz,wax1,cm,wax0,wax2,d4x2,hk,d0x2]
     ·have vr:=hv d3x0
      rcases nearDiv53 nuq with d4x0|⟨d4x0,d4x1⟩
      ·linarith only[h.so,hk,h.q.hv.2,d1x0,h.q.hc,h.bi,h.q.he.2,h.pay.pos,uv,ut,h.cz,wax1,cm,wax0,wax2,d4x0,d3x0,d0x2]
      ·have d5x0:=d4x0
       have d5x1:=d4x1
       rcases splitGap53 h.q.hp (by decide) (0) with d6x0|d6x0
       ·exfalso;linarith only[vr,h.q.he.2,d6x0]
       ·linarith only[d6x0,ie,h.q.hi,h.q.hc,h.bi,h.so,h.pay.pos,uv,ut,h.cz,wax1,cm,wax0,wax2,hk,h.q.he.2,d0x2]
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·linarith only[hk,h.q.hi,h.so,h.q.ha,d0x0,av,h.bi,h.q.he.2,cm,h.pay.pos,h.pay.pole.1,h.q.hv.1,h.cz,y,hX,xmu2,y2,lmu2,d1x0,g0x0]
    ·linarith only[cm,hk,d1x0,h.q.hv.1,d0x0,h.so,h.bi,h.pay.pole.1,h.q.he.2,h.q.hi,un,h.cz,y,h.pay.pos,xmu,lmu2,xmu2,y2,av,g0x0]
   ·rcases nu with d1x0|d1x0
    ·linarith only[cm,hk,d0x0,h.q.hv.1,d1x0,h.so,h.bi,h.pay.pole.1,h.q.he.2,h.q.hi,un,h.cz,xmu2,y2,lmu,h.pay.pos,y,xmu,av,g0x0]
    ·linarith only[h.so,hk,h.q.hv.2,d0x0,h.q.he.2,h.bi,cm,h.pay.pos,uv,ut,h.cz,y,y2,xmu2,rv,lmu2,d1x0,ue,g0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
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
  ·have paired:=mainBands73 (by decide) (one g0x0) (mainY g0x0) (mainY g0x0)
   simp only[Mode53.spec,gSpec45,pSpec45,TSpec62,auxSpec] at paired
   rcases paired with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,_⟩|⟨⟨wax0,wax1⟩,mixCell,_⟩
   ·exfalso;linarith only[hw,high.eq,h.b0,h.q.hv.2,h.q.hv.1,h.so,h.q.ha,wax0,hg]
   ·exfalso;linarith only[h.q.hv.1,h.q.ha,h.q.hv.2,wax0,h.b0,hw,h.so,high.eq,hg]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    linarith only[hw,h.q.hv.1,ut,av,la,h.q.he.2,h.q.hc,h.b0,h.so,hg,high.eq,h.pay.pos,h.cz,wax1,h.q.hX,wax2,d0x2,wax0]
   ·obtain ⟨d0x0,d0x1⟩:=mixCell
    rcases splitGap53 h.q.hp (by decide) (460) with d1x0|d1x0
    ·linarith only[d1x0,high.eq,h.q.he.2,h.q.hv.1,h.q.ha,h.q.hc,h.b0,h.pay.pos,hg,la,av,ut,h.cz,h.q.hL,h.q.hX,wax1,d0x1,wax0]
    ·linarith only[h.pay.pos,h.so,high.eq,h.q.hi,h.q.he.2,la,h.q.hc,h.b0,wax0,av,hg,d1x0,ut,h.cz,h.q.hL,h.q.hX,wax1,d0x1]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixCell
    linarith only[h.b0,high.eq,h.q.ha,la,h.q.hi,h.q.hc,h.q.he.2,h.pay.pos,d0x3,av,h.q.hv.1,ut,h.cz,wax1,wax2,wax3,hg,wax0]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    linarith only[h.q.ha,h.q.hi,av,la,high.eq,h.q.hc,h.b0,h.pay.pos,hg,h.q.he.2,h.q.hv.1,ut,h.cz,h.q.hL,wax1,wax2,d0x2,wax0]
   ·obtain ⟨d0x0,d0x1,d0x2,_⟩:=mixCell
    rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·rcases splitGap53 h.q.hp (by decide) (340) with d3x0|d3x0
      ·exfalso;linarith only[hg,h.q.ha,h.q.hv.2,h.q.hv.1,d3x0,lm,h.q.he.2]
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
        ·rcases step53 T (1379) with d6x0|d6x0
         ·rcases step53 p (1295) with d7x0|d7x0
          ·rcases step53 k (852) with d8x0|d8x0
           ·exfalso;linarith only[ie,lm,d8x0,high.eq,g0x0,h.q.hv.1,h.q.hv.2,wax0]
           ·linarith only[d8x0,d7x0,d6x0,h.q.he.2,high.eq,h.q.hc,h.bi,d2x1,cm,h.pay.floor,d5x0,h.cz,wax1,h.q.hX,wax2,d0x2,wax0,d4x0]
          ·rcases splitGap53 h.modT (by decide) (344) with d8x0|d8x0
           ·rcases step53 a (0) with d9x0|d9x0
            ·rcases splitGap53 h.modT (by decide) (343) with d10x0|d10x0
             ·linarith only[h.pay.floor,d10x0,d3x0,d4x0,high.eq,g0x0,h.bi,lm,d2x1,cm,d5x0,av,h.cz,wax1,h.q.hX,wax2,d0x2,wax0]
             ·linarith only[av,d10x0,d3x0,ie,d9x0,high.eq,h.q.hc,h.bi,cm,lm,un,h.pay.floor,h.cz,wax1,h.q.hX,wax2,d0x2,wax0]
            ·rcases step53 b (0) with d10x0|d10x0
             ·linarith only[h.pay.floor,d10x0,h.q.he.2,lm,high.eq,h.q.hc,d8x0,d9x0,d2x1,cm,d4x0,d5x0,h.cz,wax1,h.q.hX,wax2,d0x2,wax0]
             ·rcases step53 k (852) with d11x0|d11x0
              ·exfalso;linarith only[lm,ie,h.q.hv.1,d11x0,high.eq,g0x0,h.q.hv.2,wax0]
              ·linarith only[h.q.he.2,d9x0,d10x0,d11x0,wax0,d4x0,cm,h.bi,h.q.hc,d2x1,high.eq,d8x0,d5x0,h.cz,wax1,h.q.hX,wax2,d0x2]
           ·exfalso;linarith only[d8x0,d6x0,un]
         ·rcases step53 k (852) with d7x0|d7x0
          ·exfalso;linarith only[h.q.hv.1,ie,lm,high.eq,g0x0,d7x0,h.q.hv.2,wax0]
          ·rcases step53 b (0) with d8x0|d8x0
           ·linarith only[d7x0,cm,d3x0,high.eq,h.q.hc,d8x0,d4x0,lm,d6x0,h.pay.floor,h.q.he.2,h.cz,wax1,h.q.hX,wax2,d0x2,d5x0,wax0]
           ·linarith only[d7x0,h.q.hv.2,cm,d3x0,high.eq,d8x0,h.q.hc,h.bi,d2x1,wax0,h.pay.floor,h.q.he.2,h.cz,wax1,h.q.hX,wax2,d0x2,d5x0]
        ·rcases splitGap53 h.q.hp (by decide) (341) with d6x0|d6x0
         ·exfalso;linarith only[h.q.hv.2,hg,d5x2,d6x0,lm,h.q.he.2,h.q.hv.1]
         ·linarith only[h.pay.floor,cm,d4x0,high.eq,h.q.hc,h.bi,ie,d2x1,h.q.he.2,um,high.w5,h.cz,wax1,h.q.hX,wax2,d0x2,d6x0,wax0]
       ·exfalso;linarith only[d1x0,d4x4]
    ·rcases splitGap53 h.q.hp (by decide) (340) with d2x0|d2x0
     ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,lm,hg,h.q.he.2,d2x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 p (3358) with d4x0|d4x0
       ·linarith only[d1x3,h.q.he.2,h.q.hv.1,h.q.hv.2,high.eq,g0x0,h.bi,d1x1,cm,d1x0,ut,h.cz,wax1,h.q.hX,wax2,d0x2,d4x0,wax0]
       ·rcases step53 a (0) with d5x0|d5x0
        ·linarith only[d1x3,high.eq,lm,av,d5x0,d2x0,g0x0,h.bi,cm,ie,h.pay.pole.1,un,h.cz,wax1,h.q.hX,wax2,d0x2,wax0]
        ·linarith only[h.q.hv.2,high.eq,d1x2,d3x0,cm,h.q.hc,h.bi,d5x0,d4x0,h.q.he.2,d1x0,ut,h.cz,wax1,h.q.hX,wax2,d0x2,wax0]
      ·linarith only[d1x3,h.q.he.2,high.w2,d3x0,high.eq,h.q.hc,h.bi,h.q.hv.2,cm,uv,ut,h.cz,wax1,h.q.hX,wax2,d0x2,d3x1,wax0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 b (0) with d3x0|d3x0
      ·linarith only[d1x3,cm,h.q.ha,lm,h.q.hc,d3x0,h.q.he.2,d1x1,d2x0,d1x0,ut,h.cz,wax1,h.q.hX,wax2,d0x2,high.eq,wax0]
      ·exfalso;linarith only[h.bi,d2x0,h.q.he.2,d1x1,d3x0]
     ·exfalso;linarith only[h.q.hi,d1x2,high.w2,h.q.he.2,d2x0,d2x1]
    ·linarith only[d1x3,h.q.hv.1,h.q.he.2,high.eq,lm,g0x0,h.bi,d1x1,cm,d1x0,ut,h.cz,wax1,h.q.hX,wax2,d0x2,ie,wax0]
    ·linarith only[d1x3,h.q.he.2,cm,d1x1,high.eq,g0x0,h.bi,h.q.hv.1,lm,d1x0,ut,h.cz,wax1,h.q.hX,wax2,d0x2,ie,wax0]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨d0x0,d0x1⟩:=mixCell
     linarith only[h.pay.floor,h.q.hv.1,lm,h.q.he.2,ut,h.q.hc,h.bi,av,cm,high.w2,high.eq,h.q.hv.2,h.cz,h.q.hL,h.q.hX,y7,d0x1,wax0]
    ·obtain ⟨d0x0,d0x1⟩:=mixCell
     linarith only[ge8,h.pay.floor,lm,h.q.hv.2,h.q.hv.1,high.eq,h.q.hc,h.bi,h.q.he.2,cm,high.w2,av,ut,h.cz,h.q.hL,h.q.hX,wax1,d0x1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[av,high.eq,la,g0x1,high.w2,lm,h.bi,h.q.he.2,h.pay.pole.1,h.pay.pos,h.q.hi,ut,h.cz,h.q.hL,h.q.hX,y,y2,g0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[av,g0x1,la,high.w2,lm,high.eq,h.bi,h.q.he.2,h.pay.pole.1,h.pay.pos,h.q.hi,ut,h.cz,h.q.hL,h.q.hX,y,y2,g0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[av,high.eq,la,high.w2,g0x1,lm,h.bi,h.q.he.2,h.pay.pole.1,h.pay.pos,h.q.hi,ut,h.cz,h.q.hL,h.q.hX,y,y2,g0x0]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

section
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem G2048Pay73skipx1241a0n1M:MixRules62 .skip 2048 ⟨1141665067253812704673374555884482717559751072,1141665067253812704673374555884482717559751072,-1183505341049283811400198831726836908552484464,221902214951127286386605159169664068267676904,684699094288881606645186840745916167082472880,-906601291563731821971301487830868589019429784,-281935195915677535066940426940126317567740696,-8838138535530245256042355823165360000,2041060710323006637727020763986589061205472729,-44185327816960285122994445176656718704148480,16794580362226827381784852870326346194513920,113378360492500000937006308010083659072179154,-256684962814274026375129742065605279881502211,0,1106202539549807730552057539877922482213,36800059942528572806479051438527386227501831,16255770338180914873776732405699724880277514⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  have high73:2048≤H:=lev
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·linarith only[z0x0,re,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,h.pay.pole.1,h.q.hv.1,z0x1,z0x2,z0x3,h.oddLimit]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[h.so,hz.hw,az,d0x0,h.b0,h.q.hv.1,h.q.hv.2,z0x0,h.q.he.1,high73]
   ·linarith only[d0x1,hz.hw,h.q.hv.1,az,h.q.hr,h.q.hc,erz,h.q.hv.2,h.pay.floor,ezr,h.q.hL,h.q.hX,z0x1,z0x0,ya,high73]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·linarith only[d1x1,hz.hw,ez,az,h.q.hr,h.q.hc,erz,h.q.hv.1,d0x0,ya,h.q.hL,h.q.hX,z0x1,z0x0,ezr,high73]
    ·linarith only[d0x0,h.limit,ez,ezr,h.q.hv.2,h.q.hc,h.oddLimit,d1x1,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,z0x0,h.q.hi,high73]
    ·linarith only[d1x3,erz,h.q.hv.1,h.oddLimit,h.q.hr,h.q.hc,hz.hw,h.limit,d1x0,ut,h.q.hL,h.q.hX,z0x1,z0x0,h.q.hi,high73]
    ·linarith only[d1x3,ezr,h.q.hv.1,erz,h.oddLimit,h.q.hc,h.q.hi,h.q.he.2,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,z0x0,h.limit,high73]
    ·linarith only[d1x3,d1x0,h.q.hi,re,erz,h.q.hc,d1x2,h.q.hv.1,ut,h.q.hL,h.q.hX,z0x1,z0x0,h.oddLimit,high73]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·linarith only[d1x3,h.q.hi,d2x0,h.oddLimit,h.q.hc,re,h.q.he.2,d1x0,ut,h.q.hL,h.q.hX,z0x1,z0x0,h.limit,high73]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      linarith only[d1x3,ez,h.q.hi,ya,h.q.hc,vr,h.q.hv.2,uv,ut,h.q.hL,h.q.hX,z0x1,z0x0,d2x1,high73]
    ·linarith only[d1x3,erz,ez,h.oddLimit,h.q.hi,h.q.hc,ezr,h.q.he.2,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,z0x0,h.limit,high73]
  ·linarith only[rb,hz.hw,ya,az,h.pay.floor,h.q.hc,erz,h.q.hv.1,um,ezr,h.q.hL,h.q.hX,z0x1,z0x0,ez,high73]
  ·linarith only[rb,hz.hw,ya,az,h.pay.floor,h.q.hc,erz,h.q.hv.1,um,ezr,h.q.hL,h.q.hX,z0x1,z0x0,ez,high73]
  ·linarith only[h.q.he.2,ez,kwz,ya,h.q.hc,h.q.hi,kz,h.pay.pos,uk,ut,h.q.hL,h.q.hX,z0x1,z0x0,h.pay.floor,high73]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  have high73:2048≤H:=lev
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hi,d0x0,h.q.he.2,h.q.hK,h.so,h.q.hc,h.b0,h.pay.floor,h.q.hv.2,h.pay.pos,uv,ut,h.q.hL,h.q.hX,z0x1,hg,ya,high73]
   ·linarith only[z0x0,d0x0,h.q.he.2,h.so,h.q.hv.1,h.q.hc,h.b0,h.q.hi,av,h.pay.pos,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,hg,ya,high73]
  ·linarith only[h.so,z0x0,h.q.hv.2,h.q.hi,her,h.q.hc,h.b0,h.pay.floor,h.q.he.2,h.pay.pos,uv,ut,h.q.hL,h.q.hX,z0x1,cm,ya,high73]
  ·linarith only[h.pay.pos,h.so,ie,h.q.he.2,her,h.q.hc,h.b0,h.pay.floor,cm,h.q.hi,uv,ut,h.q.hL,h.q.hX,z0x2,z0x0,ya,high73]
  ·linarith only[hw,h.pay.floor,ie,av,h.q.he.2,her,h.q.hc,ut,cm,uv,h.q.hi,h.q.hL,h.q.hX,z0x2,z0x0,ya,high73]
  ·linarith only[hw,h.pay.floor,ie,av,h.q.he.2,her,h.q.hc,uv,cm,h.q.hi,ut,h.q.hL,h.q.hX,z0x1,z0x0,ya,high73]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  have high73:2048≤H:=lev
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with d0x0|d0x0
    ·linarith only[hk,h.q.hi,h.so,h.q.hv.1,d0x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pos,h.pay.pole.1,un,wax0,hX,wax1,lmu,hg,ya,high73]
    ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d0x0,h.q.hc,h.b0,h.pay.floor,h.q.he.2,h.pay.pos,uv,ut,wax0,hX,wax1,lmu,hg,ya,high73]
   ·rcases nu with d0x0|d0x0
    ·linarith only[hk,h.q.hi,h.so,h.q.hv.1,d0x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pos,h.pay.pole.1,un,wax3,wax0,hg,xmu,wax1,ya,high73]
    ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d0x0,h.q.hc,h.b0,h.pay.floor,h.q.he.2,h.pay.pos,uv,ut,wax3,wax0,hg,xmu,wax1,ya,high73]
   ·rcases nu with d0x0|d0x0
    ·linarith only[hk,h.q.hi,h.so,h.q.hv.1,wax0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pos,h.pay.pole.1,un,hg,d0x0,xmu,lmu,wax3,ya,high73]
    ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,wax0,h.q.hc,h.b0,h.pay.floor,h.q.he.2,h.pay.pos,uv,ut,hg,d0x0,xmu,lmu,wax3,ya,high73]
   ·rcases nu with d0x0|d0x0
    ·linarith only[hk,h.q.hi,h.so,rv,d0x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pos,h.pay.pole.1,un,re,hg,xmu,lmu,wax2,ya,high73]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases nearDiv53 nuq with d2x0|⟨d2x0,d2x1⟩
      ·linarith only[h.pay.floor,hk,h.q.hi,d1x0,d0x0,h.q.hc,h.b0,h.so,h.q.he.2,h.pay.pos,ya,ut,wax1,cm,wax0,d2x0,wax2,um,high73]
      ·rcases step53 k (0) with d3x0|d3x0
       ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
         ·rcases step53 i (0) with d6x0|d6x0
          ·linarith only[re,d3x0,h.q.hv.1,hk,h.q.hc,d6x0,h.so,h.b0,h.pay.pos,uk,ut,wax1,cm,wax0,wax2,h.oddLimit,high73]
          ·linarith only[h.so,re,d4x0,ie,h.q.hc,h.b0,h.q.he.2,hk,h.pay.pos,d5x0,ut,wax1,cm,wax0,d6x0,wax2,high73]
         ·linarith only[d3x0,h.so,hk,h.q.hc,h.b0,d1x0,h.q.he.2,h.pay.pos,d4x0,ut,wax1,cm,wax0,d5x0,wax2,h.oddLimit,high73]
        ·linarith only[um,d4x4,d4x1,ya,h.q.hc,h.q.he.2,ie,h.pay.pos,d4x3,d3x0,wax1,cm,wax0,h.limit,wax2,hk,high73]
       ·linarith only[hk,re,d1x0,h.q.he.2,h.q.hc,h.oddLimit,h.q.hi,h.pay.pos,ue,ut,wax1,cm,wax0,d3x0,wax2,high73]
     ·have vr:=hv d1x0
      rcases nearDiv53 nuq with d2x0|⟨d2x0,d2x1⟩
      ·linarith only[h.so,hk,h.q.hv.2,d1x1,d0x0,h.q.hc,h.b0,h.q.hi,h.q.he.2,h.pay.pos,uv,ut,wax1,cm,wax0,d2x0,wax2,ya,high73]
      ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
       ·exfalso;linarith only[vr,h.q.he.2,d3x0]
       ·linarith only[d3x0,ie,h.q.hi,h.q.he.2,h.q.hc,h.b0,d1x1,h.so,h.pay.pos,uv,ut,wax1,cm,wax0,hk,wax2,ya,high73]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[hk,h.q.hi,h.so,h.q.hv.1,d0x0,av,h.b0,h.q.he.2,cm,h.pay.pos,h.pay.pole.1,un,y,re,xmu,lmu,g0x0,ya,high73]
   ·linarith only[h.so,hk,h.oddLimit,h.q.hi,d0x0,h.q.he.2,h.b0,cm,h.pay.pos,ue,ut,y,rv,xmu,lmu,g0x0,uv,high73]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  have high73:2048≤H:=lev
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
   ·exfalso;linarith only[hw,high.eq,h.b0,h.q.hv.2,h.q.hv.1,h.so,h.q.ha,wax0,hg,high73]
   ·exfalso;linarith only[h.q.hv.1,h.q.ha,h.q.hv.2,wax0,h.b0,hw,h.so,high.eq,hg,high73]
   ·linarith only[hw,h.q.hv.1,ut,av,la,h.q.he.2,h.q.hc,h.b0,h.q.ha,hg,high.eq,h.pay.pos,wax1,h.q.hX,wax2,wax0,ya,high73]
   ·rcases step53 r (1843) with d0x0|d0x0
    ·linarith only[h.q.ha,high.eq,av,ut,d0x0,h.q.hc,h.b0,h.pay.pos,hg,la,h.q.hv.1,h.q.he.2,h.q.hL,h.q.hX,wax1,wax0,ya,high73]
    ·rcases splitGap53 h.q.hp (by decide) (921) with d1x0|d1x0
     ·exfalso;linarith only[d0x0,h.q.he.2,d1x0]
     ·rcases step53 w (2254) with d2x0|d2x0
      ·linarith only[d1x0,wax0,la,high.eq,h.q.hi,h.q.hc,h.b0,av,hg,h.pay.pos,d2x0,ut,h.q.hL,h.q.hX,wax1,h.q.he.2,ya,h.pay.pole.1]
      ·rcases step53 r (1845) with d3x0|d3x0
       ·linarith only[av,high.eq,d3x0,la,ya,d2x0,h.q.hc,h.b0,h.q.hv.1,h.pay.pos,h.q.ha,ut,h.q.hL,h.q.hX,wax1,h.q.he.2,hg,wax0]
       ·rcases splitGap53 h.q.hp (by decide) (922) with d4x0|d4x0
        ·exfalso;linarith only[d3x0,d4x0,h.q.he.2]
        ·linarith only[la,high.eq,ut,av,h.q.hi,h.q.hc,h.b0,d4x0,h.q.he.2,h.pay.pos,h.q.hv.1,ya,h.q.hL,h.q.hX,wax1,h.q.ha,hg,wax0]
   ·rcases step53 r (1638) with d0x0|d0x0
    ·linarith only[h.q.he.2,high.eq,ut,h.b0,d0x0,h.q.ha,h.q.hc,la,h.pay.pos,hg,av,h.q.hv.1,wax1,wax2,wax3,wax0,ya,high73]
    ·rcases step53 k (1229) with d1x0|d1x0
     ·linarith only[h.so,wax0,high.eq,ut,hg,av,h.q.hc,h.b0,h.q.he.2,d1x0,h.pay.pos,la,wax1,wax2,wax3,d0x0,ya,h.q.hv.1]
     ·rcases splitGap53 h.q.hp (by decide) (819) with d2x0|d2x0
      ·linarith only[high73,wax0,h.q.he.2,un,d1x0,h.pay.pole.1,h.q.hc,h.q.hi,h.pay.pos,hg,av,wax1,wax2,wax3,d2x0,ya,high.eq]
      ·linarith only[h.pay.pos,wax0,ut,h.q.he.2,h.q.hv.1,h.q.hc,h.b0,av,h.q.ha,h.q.hi,hg,d2x0,wax1,wax2,wax3,la,ya,high.eq]
   ·rcases splitGap53 h.q.hp (by decide) (716) with d0x0|d0x0
    ·linarith only[la,h.q.hv.1,h.q.he.2,h.q.ha,high.eq,h.q.hc,h.b0,h.pay.pos,hg,d0x0,av,ut,h.q.hL,wax1,wax2,wax0,ya,high73]
    ·rcases step53 w (2664) with d1x0|d1x0
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·linarith only[d2x0,d0x0,cm,d1x0,h.pay.pos,ya,h.q.hc,h.q.he.2,high.eq,h.q.hi,h.b0,av,ut,h.q.hL,wax1,wax2,wax0,h.so]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
       ·linarith only[h.pay.pos,h.so,hg,h.b0,d2x1,h.q.he.2,h.q.hc,h.q.hi,high.eq,high73,av,d2x0,ut,h.q.hL,wax1,wax2,wax0,d3x0]
       ·exfalso;linarith only[d2x1,d3x0,ya]
     ·rcases step53 r (1435) with d2x0|d2x0
      ·rcases step53 k (1332) with d3x0|d3x0
       ·linarith only[h.so,high.eq,h.q.hv.1,d0x0,h.b0,hg,h.q.hc,d3x0,la,wax0,h.pay.pos,av,ut,h.q.hL,wax1,wax2,ya,h.q.he.2]
       ·exfalso;linarith only[high.eq,d1x0,hg,wax0,h.q.ha,d3x0,d2x0]
      ·rcases splitGap53 h.q.hp (by decide) (717) with d3x0|d3x0
       ·exfalso;linarith only[d2x0,h.q.he.2,d3x0]
       ·rcases step53 k (1334) with d4x0|d4x0
        ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
         ·linarith only[h.q.hv.1,high.eq,d3x0,la,d5x0,h.q.hc,hg,h.q.he.2,wax0,h.pay.pos,av,ut,h.q.hL,wax1,wax2,ya,h.b0,d4x0]
         ·linarith only[d3x0,high.eq,av,d5x1,hg,h.q.hc,ya,h.q.he.2,wax0,h.pay.pos,h.q.hi,h.q.hv.1,h.q.hL,wax1,wax2,h.so,h.b0,d5x0]
        ·rcases step53 r (1437) with d5x0|d5x0
         ·linarith only[d5x0,high.eq,h.q.hi,un,h.q.he.2,av,h.q.hc,wax0,h.pay.pos,h.pay.pole.1,d4x0,h.q.hL,wax1,wax2,h.q.hv.2,ya,hg]
         ·rcases splitGap53 h.q.hp (by decide) (718) with d6x0|d6x0
          ·exfalso;linarith only[d5x0,h.q.he.2,d6x0]
          ·rcases step53 k (1336) with d7x0|d7x0
           ·rcases h.uCases with d8x0|⟨d8x0,d8x1,d8x2,d8x3,d8x4⟩
            ·linarith only[ut,high.eq,h.q.hv.1,ya,d8x0,h.q.hc,h.b0,d6x0,wax0,h.pay.pos,la,h.q.he.2,h.q.hL,wax1,wax2,d7x0,av,hg]
            ·linarith only[h.q.hv.1,high.eq,d8x1,av,ya,h.q.hc,h.so,d6x0,wax0,h.pay.pos,h.q.hi,h.q.he.2,h.q.hL,wax1,wax2,d8x0,h.b0,hg]
           ·rcases step53 r (1439) with d8x0|d8x0
            ·linarith only[high.eq,h.q.hi,un,h.q.he.2,av,h.q.hc,d7x0,wax0,h.pay.pos,h.pay.pole.1,h.q.hv.2,h.q.hL,wax1,wax2,d8x0,ya,hg]
            ·rcases splitGap53 h.q.hp (by decide) (719) with d9x0|d9x0
             ·exfalso;linarith only[d8x0,h.q.he.2,d9x0]
             ·rcases step53 w (2675) with d10x0|d10x0
              ·rcases h.vCases with d11x0|⟨d11x0,d11x1,d11x2,d11x3,d11x4,d11x5⟩
               ·linarith only[high.eq,av,h.q.he.2,ut,h.q.hi,h.q.hc,h.b0,d9x0,wax0,h.pay.pos,ya,d11x0,h.q.hL,wax1,wax2,d10x0,h.so,cm]
               ·linarith only[high.eq,av,h.q.he.2,h.q.hi,hg,h.q.hc,d11x1,h.so,wax0,h.pay.pos,d11x0,ut,h.q.hL,wax1,wax2,d9x0,ya,h.b0]
              ·rcases step53 k (1338) with d11x0|d11x0
               ·rcases h.uCases with d12x0|⟨d12x0,d12x1,d12x2,d12x3,d12x4⟩
                ·linarith only[d9x0,high.eq,d11x0,ya,h.q.he.2,h.q.hc,d12x0,la,wax0,h.pay.pos,av,ut,h.q.hL,wax1,wax2,h.q.hv.1,h.b0,hg]
                ·linarith only[h.so,high.eq,d11x0,d12x1,h.b0,h.q.he.2,h.q.hc,ya,wax0,h.pay.pos,h.q.hi,d12x2,h.q.hL,wax1,wax2,um,d10x0,hg]
               ·rcases splitGap53 h.q.hp (by decide) (720) with d12x0|d12x0
                ·exfalso;linarith only[high.eq,d12x0,h.q.he.2,d11x0,wax0,h.q.ha,d10x0,hg]
                ·rcases step53 w (2679) with d13x0|d13x0
                 ·rcases h.vCases with d14x0|⟨d14x0,d14x1,d14x2,d14x3,d14x4,d14x5⟩
                  ·linarith only[high.eq,h.b0,h.q.he.2,d12x0,ya,h.q.hc,h.q.hi,d13x0,wax0,h.pay.pos,av,ut,h.q.hL,wax1,wax2,d14x0,h.so,cm]
                  ·linarith only[h.pay.pole.1,high.eq,h.b0,h.q.hi,d12x0,ut,h.q.hc,h.q.he.2,av,wax0,h.pay.pos,d14x0,la,h.q.hL,wax1,wax2,ya,hg]
                 ·rcases step53 k (1340) with d14x0|d14x0
                  ·linarith only[h.q.hv.1,high.eq,h.q.hi,ya,h.q.he.2,h.q.hc,d13x0,la,wax0,h.pay.pos,av,ut,h.q.hL,wax1,wax2,d14x0,h.b0,hg]
                  ·rcases splitGap53 h.q.hp (by decide) (721) with d15x0|d15x0
                   ·exfalso;linarith only[high.eq,d15x0,d14x0,h.q.he.2,d13x0,wax0,h.q.ha,hg]
                   ·linarith only[high.eq,ya,h.q.hi,d15x0,h.q.he.2,h.q.hc,ut,av,wax0,h.pay.pos,h.q.hv.1,h.q.ha,h.q.hL,wax1,wax2,la,h.b0,hg]
   ·clear * - wax0 extra high73
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases step53 T (1519) with d2x0|d2x0
       ·linarith only[d0x1,d1x0,d2x0,h.q.ha,ie,h.q.hc,lm,cm,high.eq,ya,av,h.q.hL,h.q.hX,y7,wax0,h.q.he.2,high73]
       ·rcases step53 r (1365) with d3x0|d3x0
        ·linarith only[high.eq,lm,high.w2,h.q.hv.1,h.q.hv.2,h.q.hc,h.q.he.2,d2x0,cm,h.pay.floor,av,h.q.hL,h.q.hX,y7,wax0,ya,d3x0]
        ·rcases splitGap53 h.q.hp (by decide) (682) with d4x0|d4x0
         ·exfalso;linarith only[h.q.he.2,d4x0,d3x0]
         ·rcases splitGap53 h.modT (by decide) (380) with d5x0|d5x0
          ·linarith only[d0x1,high.eq,d4x0,cm,ya,h.pay.floor,h.q.hc,d1x0,d5x0,lm,av,h.q.hL,h.q.hX,y7,wax0,h.q.he.2,ie]
          ·rcases step53 w (2739) with d6x0|d6x0
           ·linarith only[lm,high.eq,d6x0,d1x0,h.pay.floor,h.q.hc,av,d5x0,un,h.q.hv.2,cm,h.q.hL,h.q.hX,y7,wax0,ya,h.q.he.2]
           ·rcases step53 r (1369) with d7x0|d7x0
            ·exfalso;linarith only[d7x0,h.q.ha,h.q.hv.2,d6x0,high.eq,lm,h.q.hv.1,ie]
            ·rcases splitGap53 h.q.hp (by decide) (684) with d8x0|d8x0
             ·exfalso;linarith only[h.q.he.2,d7x0,d8x0]
             ·rcases splitGap53 h.modT (by decide) (381) with d9x0|d9x0
              ·linarith only[d9x0,d0x1,d8x0,ya,lm,h.q.hc,d1x0,wax0,av,high.eq,cm,h.q.hL,h.q.hX,y7,ie,h.q.he.2,h.pay.floor]
              ·rcases step53 w (2746) with d10x0|d10x0
               ·linarith only[d9x0,lm,d10x0,d1x0,h.q.hv.2,h.q.hc,av,wax0,un,high.eq,cm,h.q.hL,h.q.hX,y7,h.q.he.2,ya,h.pay.floor]
               ·rcases step53 T (1528) with d11x0|d11x0
                ·linarith only[d11x0,d0x1,lm,cm,d9x0,h.q.hv.2,h.q.hc,d1x0,wax0,high.eq,d10x0,h.q.hL,h.q.hX,y7,h.q.he.2,ya,h.q.ha]
                ·rcases splitGap53 h.q.hp (by decide) (686) with d12x0|d12x0
                 ·linarith only[d11x0,av,cm,lm,h.q.hv.2,h.q.hc,un,wax0,h.q.he.2,high.eq,d12x0,h.q.hL,h.q.hX,y7,d10x0,ya,h.pay.floor]
                 ·rcases step53 T (1530) with d13x0|d13x0
                  ·linarith only[h.q.he.2,high.eq,cm,d13x0,d0x1,h.q.hc,d1x0,wax0,av,d12x0,lm,h.q.hL,h.q.hX,y7,ie,ya,h.pay.floor]
                  ·rcases step53 r (1375) with d14x0|d14x0
                   ·linarith only[d13x0,high.eq,h.q.hv.2,h.q.he.2,d1x0,lm,h.q.hc,un,wax0,av,d14x0,cm,h.q.hL,h.q.hX,y7,ya,h.pay.floor]
                   ·rcases splitGap53 h.q.hp (by decide) (687) with d15x0|d15x0
                    ·exfalso;linarith only[h.q.he.2,d14x0,d15x0]
                    ·rcases step53 k (2237) with d16x0|d16x0
                     ·linarith only[ya,high.eq,d15x0,cm,d16x0,d0x1,h.q.hc,d1x0,wax0,av,lm,h.q.hL,h.q.hX,y7,ie,h.q.he.2,h.pay.floor]
                     ·rcases step53 G (2066) with d17x0|d17x0
                      ·linarith only[wax0,av,h.q.he.2,d1x0,h.pay.floor,h.q.hc,d17x0,d16x0,cm,high.eq,un,h.q.hL,h.q.hX,y7,d0x1,ya,lm]
                      ·rcases step53 T (1533) with d18x0|d18x0
                       ·linarith only[wax0,ie,d17x0,h.q.ha,d0x1,h.q.hc,high.eq,d18x0,av,ya,cm,h.q.hL,h.q.hX,y7,d1x0,h.q.he.2,lm]
                       ·linarith only[wax0,h.q.he.2,h.q.hv.2,high.w2,d0x1,h.q.hc,high.eq,lm,av,h.pay.floor,cm,h.q.hL,h.q.hX,y7,d1x0,ya,d18x0]
      ·exfalso;linarith only[d0x0,d1x4]
     ·rcases step53 p (17013) with d1x0|d1x0
      ·linarith only[d0x3,high.eq,ya,h.q.he.2,h.q.hv.1,d0x2,g0x0,cm,ie,d0x0,ut,h.q.hL,h.q.hX,y7,wax0,d1x0,high73]
      ·rcases step53 w (2731) with d2x0|d2x0
       ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
        ·rcases step53 k (2218) with d4x0|d4x0
         ·linarith only[high.w2,lm,d4x0,h.q.ha,high.eq,h.q.hc,h.q.he.2,cm,high73,av,ut,h.q.hL,h.q.hX,y7,wax0,ya,d1x0]
         ·linarith only[d2x0,h.q.he.2,d0x2,d4x0,h.q.ha,d3x0,h.q.hc,cm,wax0,high.eq,av,ut,h.q.hL,h.q.hX,y7,d0x3,ya]
        ·linarith only[d0x3,ya,h.q.hi,d3x0,high.w2,h.q.he.2,h.q.hc,high.eq,cm,high73,uv,ut,h.q.hL,h.q.hX,y7,wax0,d3x1]
       ·rcases step53 r (1365) with d3x0|d3x0
        ·exfalso;linarith only[h.q.ha,h.q.he.2,d0x1,d3x0,d2x0]
        ·rcases splitGap53 h.q.hp (by decide) (682) with d4x0|d4x0
         ·exfalso;linarith only[d4x0,d3x0,h.q.he.2]
         ·rcases step53 p (17038) with d5x0|d5x0
          ·linarith only[high.eq,cm,h.q.he.2,d4x0,d0x1,g0x0,d5x0,wax0,d0x2,d0x0,ut,h.q.hL,h.q.hX,y7,d0x3,ie,ya]
          ·rcases step53 k (2221) with d6x0|d6x0
           ·linarith only[high.eq,cm,d0x2,d0x3,d4x0,d0x1,h.q.hc,high.w2,wax0,ya,d0x0,ut,h.q.hL,h.q.hX,y7,d6x0,d5x0]
           ·rcases step53 r (1367) with d7x0|d7x0
            ·exfalso;linarith only[eq7,d7x0,high.eq,h.q.ha,d6x0,d2x0,hg]
            ·rcases splitGap53 h.q.hp (by decide) (683) with d8x0|d8x0
             ·exfalso;linarith only[d8x0,h.q.he.2,d7x0]
             ·rcases step53 k (2224) with d9x0|d9x0
              ·linarith only[wax0,high.eq,d8x0,d9x0,d0x2,d0x3,h.q.hc,ie,high.w2,d0x1,d0x0,ut,h.q.hL,h.q.hX,y7,cm,ya]
              ·rcases step53 G (2054) with d10x0|d10x0
               ·linarith only[wax0,high.eq,av,high.w2,d0x3,h.q.hc,d0x2,d9x0,h.q.he.2,h.pay.pole.1,un,h.q.hL,h.q.hX,y7,ya,cm,d10x0]
               ·rcases step53 k (2225) with d11x0|d11x0
                ·exfalso;linarith only[wax0,high.eq,h.q.ha,h.q.he.2,g0x0,d0x1,d10x0,d11x0]
                ·rcases splitGap53 h.q.hp (by decide) (684) with d12x0|d12x0
                 ·exfalso;linarith only[eq7,h.q.ha,d12x0,d10x0,hg,h.q.he.2,d11x0,high.eq]
                 ·rcases step53 p (17088) with d13x0|d13x0
                  ·linarith only[wax0,high.eq,d0x3,d0x2,ya,d13x0,g0x0,cm,d0x1,d0x0,ut,h.q.hL,h.q.hX,y7,h.q.he.2,ie,d12x0]
                  ·rcases step53 k (2227) with d14x0|d14x0
                   ·linarith only[wax0,d12x0,d0x2,cm,d0x3,d14x0,h.q.hc,ya,d0x1,high.eq,d0x0,ut,h.q.hL,h.q.hX,y7,high.w2,d13x0]
                   ·rcases step53 p (17090) with d15x0|d15x0
                    ·linarith only[wax0,d0x3,h.q.he.2,high.eq,cm,g0x0,h.q.hv.2,d14x0,d0x1,d0x0,ut,h.q.hL,h.q.hX,y7,h.q.hv.1,ya,d15x0]
                    ·rcases step53 w (2743) with d16x0|d16x0
                     ·linarith only[wax0,d0x3,cm,h.q.he.2,high.eq,h.q.hc,av,d14x0,d16x0,h.pay.pole.1,un,h.q.hL,h.q.hX,y7,d0x2,ya,high.w2]
                     ·rcases step53 r (1371) with d17x0|d17x0
                      ·exfalso;linarith only[h.q.he.2,h.q.ha,d0x1,d17x0,d16x0]
                      ·rcases splitGap53 h.q.hp (by decide) (685) with d18x0|d18x0
                       ·exfalso;linarith only[d17x0,h.q.he.2,d18x0]
                       ·linarith only[wax0,high.eq,cm,d0x2,h.q.hv.1,h.q.hc,av,h.q.he.2,d18x0,h.pay.pole.1,un,h.q.hL,h.q.hX,y7,d0x3,ie,ya]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases step53 k (2218) with d2x0|d2x0
       ·exfalso;linarith only[lm,d1x0,g0x0,h.q.he.2,d0x1,d2x0,wax0,high.eq,high73]
       ·rcases step53 r (1365) with d3x0|d3x0
        ·exfalso;linarith only[h.q.ha,d3x0,high.eq,high73,eq7,hg,d2x0]
        ·rcases splitGap53 h.q.hp (by decide) (682) with d4x0|d4x0
         ·exfalso;linarith only[d3x0,h.q.he.2,d4x0]
         ·rcases step53 w (2733) with d5x0|d5x0
          ·linarith only[d0x3,h.q.he.2,d4x0,d5x0,h.q.hc,high.eq,lm,d0x0,ya,wax0,ut,h.q.hL,h.q.hX,y7,d1x0,cm,h.q.hi]
          ·rcases step53 G (2050) with d6x0|d6x0
           ·linarith only[wax0,high.eq,d5x0,d6x0,ya,d0x3,h.q.hc,h.q.he.2,d1x0,lm,d0x0,ut,h.q.hL,h.q.hX,y7,d0x1,cm]
           ·rcases step53 i (0) with d7x0|d7x0
            ·rcases step53 r (1367) with d8x0|d8x0
             ·exfalso;linarith only[d7x0,d8x0,high.w2,d6x0,h.q.ha,d0x1,lm,high.eq]
             ·rcases splitGap53 h.q.hp (by decide) (683) with d9x0|d9x0
              ·exfalso;linarith only[d8x0,h.q.he.2,d9x0]
              ·rcases step53 w (2737) with d10x0|d10x0
               ·linarith only[d9x0,d10x0,lm,cm,d0x3,h.q.hc,high.eq,d1x0,h.q.hi,d0x0,ut,h.q.hL,h.q.hX,y7,h.q.he.2,wax0,ya]
               ·rcases step53 G (2053) with d11x0|d11x0
                ·linarith only[wax0,d7x0,d10x0,d11x0,ya,d0x3,h.q.hc,d1x0,lm,d0x0,ut,h.q.hL,h.q.hX,y7,h.q.he.2,cm,high.eq]
                ·rcases step53 k (2225) with d12x0|d12x0
                 ·exfalso;linarith only[wax0,d7x0,g0x0,d1x0,d12x0,lm,d0x1,d11x0,high.eq]
                 ·rcases splitGap53 h.q.hp (by decide) (684) with d13x0|d13x0
                  ·exfalso;linarith only[eq7,hg,high.eq,d12x0,d11x0,h.q.ha,h.q.he.2,d13x0]
                  ·rcases step53 w (2741) with d14x0|d14x0
                   ·linarith only[d13x0,d14x0,lm,cm,ya,d0x3,h.q.hc,high.eq,d1x0,h.q.hi,d0x0,ut,h.q.hL,h.q.hX,y7,h.q.he.2,wax0]
                   ·rcases step53 G (2056) with d15x0|d15x0
                    ·linarith only[wax0,d7x0,lm,d15x0,ya,d0x3,h.q.hc,d1x0,d14x0,d0x0,ut,h.q.hL,h.q.hX,y7,h.q.he.2,cm,high.eq]
                    ·rcases step53 r (1371) with d16x0|d16x0
                     ·exfalso;linarith only[d7x0,d16x0,d15x0,high.w2,h.q.ha,d0x1,lm,high.eq]
                     ·rcases splitGap53 h.q.hp (by decide) (685) with d17x0|d17x0
                      ·exfalso;linarith only[d16x0,h.q.he.2,d17x0]
                      ·rcases step53 w (2745) with d18x0|d18x0
                       ·linarith only[d17x0,d18x0,lm,cm,d0x3,h.q.hc,high.eq,d1x0,h.q.hi,d0x0,ut,h.q.hL,h.q.hX,y7,h.q.he.2,wax0,ya]
                       ·linarith only[wax0,d7x0,cm,ya,h.q.ha,d0x3,h.q.hc,d1x0,lm,d0x0,ut,h.q.hL,h.q.hX,y7,h.q.he.2,d18x0,high.eq]
            ·exfalso;linarith only[d7x0,d0x1,d1x0,h.q.he.2]
      ·exfalso;linarith only[h.q.hi,d0x2,high.w2,h.q.he.2,d1x0,d1x1]
     ·linarith only[d0x3,d0x2,h.q.he.2,high.eq,ya,lm,h.q.hc,d0x1,cm,d0x0,ut,h.q.hL,h.q.hX,y7,wax0,ie,high73]
     ·linarith only[d0x3,d0x2,cm,d0x1,ya,h.q.he.2,h.q.hc,high.eq,lm,d0x0,ut,h.q.hL,h.q.hX,y7,wax0,ie,high73]
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·linarith only[d0x1,av,h.q.hv.2,high.w2,h.q.he.2,h.q.hc,cm,high.eq,lm,h.pay.floor,ya,h.q.hL,h.q.hX,wax1,ge8,uv,high73]
     ·linarith only[d0x3,high.eq,high.w2,d0x1,h.q.he.2,d0x2,h.q.hc,cm,h.q.hv.1,ya,av,ut,h.q.hL,h.q.hX,wax1,ge8,high73]
     ·linarith only[d0x3,h.q.he.2,cm,high.w5,ya,h.q.hv.2,h.q.hc,high.w2,h.q.hi,uv,ut,h.q.hL,h.q.hX,wax1,ge8,high.eq,high73]
     ·linarith only[d0x3,lm,h.q.he.2,high.eq,ya,d0x1,h.q.hc,d0x2,cm,d0x0,ut,h.q.hL,h.q.hX,wax1,ge8,ie,high73]
     ·linarith only[d0x3,d0x2,cm,d0x1,ya,h.q.he.2,h.q.hc,high.eq,lm,d0x0,ut,h.q.hL,h.q.hX,wax1,ge8,ie,high73]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[av,high.eq,la,g0x1,high.w2,lm,h.b0,h.q.he.2,h.pay.pole.1,h.pay.pos,h.q.hi,ut,h.q.hL,h.q.hX,y,g0x0,ya,high73]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[av,g0x1,la,high.w2,lm,high.eq,h.b0,h.q.he.2,h.pay.pole.1,h.pay.pos,h.q.hi,ut,h.q.hL,h.q.hX,y,g0x0,ya,high73]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[av,high.eq,la,high.w2,g0x1,lm,h.b0,h.q.he.2,h.pay.pole.1,h.pay.pos,h.q.hi,ut,h.q.hL,h.q.hX,y,cm,ya,high73]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

section
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem G256Pay73auxx589a0n1M:MixRules62 .aux 256 ⟨1274143165875716241897211328318789488698981726208,1274143165875716241897211328318789488698981726208,-4265196694009186284983336380302011823406233903104,656428261200798310581081821796721962334426317840,1476170085803794831910586368354283949368690633712,-2132598347004593142491668190151005911703116951552,-6423320897115200384140037985431215980367356912,0,297988373568568793144666034815220549097436543261,5269161013738823471952116864054944071459153255936,73487338245333981576322316518442636669416163840,132277208841601166837380169733196746004949094912,-1297500257561420015493455576377118000612155757080,201333377192061601663721145148560655875524220986,100134730036994817465331099099059557805747547540,141174735077675552266931344473663668688930731482,2471924035835413150601515722017928824769133466⟩ 30079321057193024698394900337448493593296744752:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·have mixZ:=pickZero73_0 (by decide) z0x0 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
   ·linarith only[h.q.hi,z0x0,erz,ezr,h.q.hc,h.pay.pos,h.pay.pole.1,un,h.cz,z0x1,z0x2,z0x3,d0x3]
   ·linarith only[h.q.hi,z0x0,erz,ezr,h.q.hc,h.pay.pos,h.pay.pole.1,un,z0x1,z0x2,z0x3,d0x4,d0x3]
  ·have mixZ:=pickZero73_1 (by decide) z0x0 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exfalso;linarith only[h.so,hz.hw,h.q.he.1,az,d1x0,h.b0,h.q.hv.1,h.q.hv.2,z0x0]
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·linarith only[h.pay.floor,hz.hw,h.q.hr,ezr,h.q.hv.2,h.q.hc,erz,d2x1,h.q.hv.1,av,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,z0x0]
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
      ·exfalso;linarith only[d2x0,d3x0]
      ·linarith only[d1x0,hz.hw,az,av,h.q.hc,d3x1,erz,h.q.hv.2,ezr,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,h.q.hv.1,z0x0]
     ·linarith only[d1x0,h.limit,ez,ezr,h.q.hv.2,h.q.hc,d2x1,h.pay.pole.1,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,h.q.hi,z0x0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d2x0]
      ·exfalso;linarith only[d3x0,d2x1]
      ·linarith only[d2x3,ezr,h.q.he.1,h.q.hv.2,h.q.hc,hz.hw,d2x2,h.pay.pole.1,un,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,d3x0,z0x0]
      ·linarith only[d3x0,erz,h.q.hv.2,h.q.hc,hz.hw,h.q.he.1,d2x0,ut,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,h.limit,z0x0]
      ·linarith only[d3x0,erz,h.q.hv.2,h.q.hc,ezr,h.limit,d3x1,h.pay.pole.1,un,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,h.q.he.1,z0x0]
      ·linarith only[d3x0,h.q.hv.2,h.q.hv.1,ezr,d2x2,h.q.hc,erz,h.q.he.1,d2x0,ut,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,z0x0]
      ·linarith only[d3x0,h.q.hv.2,h.limit,h.q.hr,h.q.hc,h.q.he.1,erz,ezr,ut,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,h.q.hv.1,z0x0]
      ·linarith only[d3x0,h.q.hv.2,h.limit,erz,h.q.hv.1,h.q.hc,h.q.he.1,h.pay.pole.1,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,ezr,z0x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.alignedZero73 d2x0 d2x1 with ⟨d4x0,alignedPay⟩|⟨⟨d4x0,d4x1⟩,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[d2x3,h.q.hr,h.q.he.1,h.q.hv.2,h.q.hc,ezr,d4x0,h.pay.pole.1,un,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,d5x0,z0x0]
        ·linarith only[d5x0,h.q.hv.1,h.q.hv.2,h.q.hc,erz,h.limit,d2x0,ut,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,h.q.he.1,z0x0]
       ·rcases alignedPay with d5x0|⟨d5x0,d5x1⟩
        ·linarith only[d2x3,d4x1,h.q.he.1,h.q.hr,h.q.hc,ezr,h.q.hv.2,h.pay.pole.1,un,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,d5x0,z0x0]
        ·linarith only[d5x0,d5x1,h.limit,h.q.hr,h.q.hc,d3x0,h.q.hv.2,d2x0,ut,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,re,z0x0]
       ·linarith only[d2x3,d4x0,h.q.he.1,h.q.hc,ezr,h.q.hr,erz,h.pay.pole.1,h.q.hv.1,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,h.q.hv.2,z0x0]
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[d4x0,h.q.hr,h.q.he.1,h.q.hv.2,h.q.hc,ezr,d2x3,h.pay.pole.1,un,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,d5x0,z0x0]
        ·linarith only[d5x0,erz,h.q.hv.2,h.q.hc,h.q.hv.1,h.limit,h.q.he.1,d2x0,ut,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,h.q.hr,z0x0]
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[d4x0,h.q.hr,d2x3,h.q.he.1,h.q.hc,ezr,h.q.hv.2,h.pay.pole.1,un,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,d5x0,z0x0]
        ·linarith only[d5x0,erz,h.limit,h.q.he.1,h.q.hc,h.q.hv.1,h.q.hv.2,d2x0,ut,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,h.q.hr,z0x0]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       linarith only[d2x3,vr,ez,d1x0,h.q.hc,h.q.hi,h.q.hv.2,uv,ut,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,d3x1,z0x0]
     ·linarith only[d2x3,h.q.hv.2,d2x0,d2x2,h.q.hc,erz,ez,h.q.hv.1,ut,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,h.q.hr,z0x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.alignedZero73 d2x0 d2x1 with ⟨d4x0,alignedPay⟩|⟨⟨d4x0,d4x1⟩,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[d2x3,h.q.hr,h.q.he.1,h.q.hc,ezr,d4x0,erz,un,h.pay.pole.1,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,d5x0,z0x0]
        ·linarith only[d5x0,h.q.he.1,h.q.hv.1,h.q.hc,h.q.hv.2,h.limit,d2x0,ut,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,erz,z0x0]
       ·rcases alignedPay with d5x0|⟨d5x0,d5x1⟩
        ·linarith only[d4x1,h.q.hv.2,d4x0,h.q.he.1,h.q.hc,h.q.hr,ezr,h.pay.pole.1,un,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,d5x0,z0x0]
        ·linarith only[d5x1,h.q.hv.2,d5x0,h.q.he.1,h.q.hc,erz,ezr,h.pay.pole.1,un,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,h.limit,z0x0]
       ·linarith only[d2x3,d4x0,h.q.he.1,h.q.hr,h.q.hc,erz,h.q.hv.2,hz.hw,d2x0,ut,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,z0x0]
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[d4x0,h.q.hr,h.q.he.1,h.q.hv.2,h.q.hc,ezr,d2x3,h.pay.pole.1,un,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,d5x0,z0x0]
        ·linarith only[d5x0,h.q.hr,h.q.he.1,h.q.hv.2,h.q.hc,erz,h.limit,hz.hw,d2x0,ut,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,z0x0]
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[d4x0,h.q.hr,h.q.he.1,ezr,h.q.hc,d2x3,h.q.hv.2,h.pay.pole.1,un,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,d5x0,z0x0]
        ·linarith only[d5x0,h.q.hr,h.limit,h.q.he.1,h.q.hc,erz,h.q.hv.2,hz.hw,d2x0,ut,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,z0x0]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d2x0]
       ·exfalso;linarith only[d4x0,d2x1]
       ·linarith only[d2x3,h.q.hi,d3x0,ezr,h.q.hc,vr,d4x0,un,h.pay.pole.1,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,d3x1,z0x0]
       ·linarith only[d2x3,d4x1,vr,ez,h.q.hc,h.q.hi,h.q.he.1,uv,ut,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,d3x1,z0x0]
       ·linarith only[d2x3,d4x0,ez,vr,h.q.hc,h.q.hi,h.q.hv.2,uv,ut,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,d3x1,z0x0]
       ·linarith only[d4x0,vr,ez,h.q.hv.2,h.q.hc,h.q.hi,d2x3,uv,ut,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,d3x1,z0x0]
       ·linarith only[d4x0,vr,ez,h.q.hi,h.q.hc,d2x3,h.q.hv.2,uv,ut,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,d3x1,z0x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.alignedZero73 d2x0 d2x1 with ⟨d4x0,alignedPay⟩|⟨⟨d4x0,d4x1⟩,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[d2x3,h.q.hr,h.q.he.1,h.q.hc,erz,d4x0,un,h.pay.pole.1,ezr,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,d5x0,z0x0]
        ·linarith only[d5x0,h.q.he.1,h.q.hv.1,h.q.hc,h.q.hv.2,h.limit,d2x0,ut,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,erz,z0x0]
       ·rcases alignedPay with d5x0|⟨d5x0,d5x1⟩
        ·linarith only[d2x3,d4x1,h.q.he.1,h.q.hr,h.q.hc,ezr,h.q.hv.2,h.pay.pole.1,un,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,d5x0,z0x0]
        ·linarith only[d5x1,h.q.he.1,d5x0,erz,h.q.hc,ezr,h.q.hv.2,h.pay.pole.1,un,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,h.limit,z0x0]
       ·linarith only[d2x3,d4x0,hz.hw,h.q.hr,h.q.hc,erz,h.q.hv.2,d2x0,ut,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,h.q.he.1,z0x0]
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[d4x0,h.q.hv.2,h.q.he.1,h.q.hr,h.q.hc,ezr,d2x3,h.pay.pole.1,un,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,d5x0,z0x0]
        ·linarith only[d5x0,h.q.hv.2,hz.hw,h.q.hr,h.q.hc,erz,h.limit,d2x0,ut,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,h.q.he.1,z0x0]
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[d4x0,ezr,h.q.he.1,h.q.hr,h.q.hc,d2x3,h.q.hv.2,h.pay.pole.1,un,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,d5x0,z0x0]
        ·linarith only[d5x0,erz,h.q.he.1,h.q.hr,h.q.hc,h.limit,h.q.hv.2,d2x0,ut,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,hz.hw,z0x0]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d2x0]
       ·exfalso;linarith only[d4x0,d2x1]
       ·linarith only[d2x3,h.q.hi,h.q.he.1,ezr,h.q.hc,vr,d4x0,un,h.pay.pole.1,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,d3x1,z0x0]
       ·linarith only[d2x3,d4x1,vr,ez,h.q.hc,h.q.hi,h.q.he.1,uv,ut,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,d3x1,z0x0]
       ·linarith only[d2x3,d4x0,ez,vr,h.q.hc,h.q.hi,h.q.hv.2,uv,ut,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,d3x1,z0x0]
       ·linarith only[d4x0,h.q.hv.2,ez,vr,h.q.hc,h.q.hi,d2x3,uv,ut,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,d3x1,z0x0]
       ·linarith only[d4x0,h.q.hi,ez,vr,h.q.hc,d2x3,h.q.hv.2,uv,ut,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,d3x1,z0x0]
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exfalso;linarith only[hz.hw,h.q.he.1,az,d1x0,h.b0,h.q.hv.1,h.q.hv.2,h.so,z0x0]
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·linarith only[d0x1,hz.hw,h.q.hr,ezr,h.q.hv.2,h.q.hc,erz,d2x1,h.q.hv.1,av,h.pay.floor,h.q.hL,h.q.hX,z0x1,d0x2,z0x0]
    ·linarith only[d0x1,h.q.hr,ez,az,hz.hw,h.q.hc,h.q.hv.1,h.q.hv.2,ut,d1x0,h.q.hL,h.q.hX,z0x1,d0x2,ezr,z0x0]
  ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1⟩
   ·linarith only[rb,hz.hw,h.q.hr,az,h.pay.floor,h.q.hc,h.q.hv.1,h.q.hv.2,ezr,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,ez,z0x0]
  ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1⟩
   ·linarith only[rb,hz.hw,h.q.hr,az,h.pay.floor,h.q.hc,h.q.hv.1,h.q.hv.2,ezr,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,ez,z0x0]
  ·have mixZ:=pickZero73_4 (by decide) z0x0 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.fix with d2x0|⟨d2x0,d2x1,d2x2⟩
     ·rcases splitGap53 h.q.hp (by decide) (31) with d3x0|d3x0
      ·exfalso;linarith only[kwz,d3x0,h.q.hv.1,ez,z0x0]
      ·rcases h.zeros60 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·exfalso;linarith only[d4x0,d2x0]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·rcases step53 r (64) with d6x0|d6x0
         ·linarith only[d2x0,d6x0,d3x0,d1x0,h.q.hc,h.q.hK,kwz,h.q.hi,h.pay.pos,ut,h.cz,h.q.hL,d0x1,z0x1,d0x2]
         ·linarith only[d1x0,h.q.he.2,d6x0,ay,h.q.hc,d4x1,h.q.hi,h.pay.pos,d2x0,ut,h.cz,h.q.hL,d0x1,z0x1,d0x2,d5x0,d0x0]
        ·rcases step53 k (0) with d6x0|d6x0
         ·rcases step53 r (64) with d7x0|d7x0
          ·linarith only[d1x0,d3x0,d7x0,h.q.hc,d2x0,h.q.hi,h.pay.pos,uk,ut,h.cz,h.q.hL,d0x1,z0x1,d0x2,kwz]
          ·linarith only[d6x0,h.so,ez,d7x0,h.q.hv.1,h.q.hc,h.b0,h.pay.pos,d2x0,ut,h.cz,h.q.hL,d0x1,z0x1,d0x2,d0x0]
         ·linarith only[d1x0,ez,d3x0,h.q.hi,h.q.hc,d6x0,h.pay.pos,d2x0,ut,h.cz,h.q.hL,d0x1,z0x1,d0x2,d0x0]
       ·linarith only[ez,h.q.hv.1,h.so,d4x1,h.q.hc,h.b0,d4x2,h.pay.floor,d2x0,ut,h.cz,h.q.hL,d0x1,z0x1,d0x2,h.q.hv.2,z0x0]
       ·linarith only[d4x3,ez,h.so,d4x1,h.q.hc,h.b0,d4x2,d1x0,d2x0,ut,h.cz,h.q.hL,d0x1,z0x1,d0x2,h.q.he.2,z0x0]
       ·linarith only[ez,h.q.hv.1,h.so,d4x1,h.q.hc,h.b0,d4x2,h.pay.floor,d2x0,ut,h.cz,h.q.hL,d0x1,z0x1,d0x2,h.q.hv.2,z0x0]
       ·linarith only[h.q.he.2,d1x0,h.so,d4x1,h.q.hc,h.b0,d4x3,d4x2,d2x0,ut,h.cz,h.q.hL,d0x1,z0x1,d0x2,ez,z0x0]
       ·linarith only[h.q.he.1,h.q.hv.1,h.so,d4x1,h.q.hc,h.b0,d4x3,d4x2,d2x0,ut,h.cz,h.q.hL,d0x1,z0x1,d0x2,ez,z0x0]
     ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
      ·exfalso;linarith only[d3x0,d2x0]
      ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
       ·rcases splitGap53 h.q.hp (by decide) (31) with d5x0|d5x0
        ·exfalso;linarith only[kwz,h.q.hv.1,ez,d5x0,z0x0]
        ·rcases splitGap53 h.modT (by decide) (0) with d6x0|d6x0
         ·exfalso;linarith only[d2x0,d4x0,d6x0]
         ·linarith only[d6x0,d4x0,d5x0,d1x0,h.q.hc,h.b0,h.so,h.q.hi,h.pay.pos,h.cz,h.q.hL,d0x1,z0x1,d0x2,h.q.he.2,d0x0]
       ·rcases splitGap53 h.q.hp (by decide) (31) with d5x0|d5x0
        ·exfalso;linarith only[kwz,h.q.hv.1,ez,d5x0,z0x0]
        ·rcases step53 T (10) with d6x0|d6x0
         ·linarith only[h.q.he.2,d3x1,d6x0,ez,h.q.hc,d4x4,av,d1x0,h.cz,h.q.hL,d0x1,z0x1,d0x2,d4x0,z0x0]
         ·rcases splitGap53 h.modT (by decide) (2) with d7x0|d7x0
          ·exfalso;linarith only[d6x0,d7x0,um]
          ·linarith only[d7x0,h.q.he.2,d5x0,um,h.q.hc,d4x4,h.pay.pos,d1x0,h.cz,h.q.hL,d0x1,z0x1,d0x2,h.q.hi,d0x0]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     rcases h.neg hz with d2x0|⟨d2x0,d2x1⟩
     ·linarith only[d2x0,ez,ut,h.q.hi,h.q.hc,h.b0,h.so,h.pay.pos,d1x0,h.cz,h.q.hL,d0x1,z0x1,d0x2,uv,z0x0]
     ·rcases splitGap53 h.q.hp (by decide) (32) with d3x0|d3x0
      ·exfalso;linarith only[d1x0,d3x0,d2x1,ve,z0x0]
      ·linarith only[ut,d3x0,h.q.hi,h.q.hc,d2x0,d1x0,h.pay.pos,uv,h.cz,h.q.hL,d0x1,z0x1,d0x2,d0x0]
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.fix with d2x0|⟨d2x0,d2x1,d2x2⟩
     ·rcases splitGap53 h.q.hp (by decide) (31) with d3x0|d3x0
      ·exfalso;linarith only[kwz,d3x0,h.q.hv.1,ez,z0x0]
      ·rcases h.zeros60 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·exfalso;linarith only[d2x0,d4x0]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·rcases step53 r (64) with d6x0|d6x0
         ·linarith only[d0x1,d2x0,d6x0,d3x0,d1x0,h.q.hc,h.q.hK,kwz,h.q.hi,h.pay.pos,ut,h.q.hL,h.q.hX,z0x1,d0x2]
         ·linarith only[d0x1,h.q.he.2,d6x0,ay,h.q.hc,d4x1,h.q.hi,h.pay.pos,d2x0,ut,d1x0,h.q.hL,h.q.hX,z0x1,d0x2,d5x0,d0x0]
        ·rcases step53 k (0) with d6x0|d6x0
         ·rcases step53 r (64) with d7x0|d7x0
          ·linarith only[d0x1,d1x0,d3x0,d7x0,h.q.hc,d2x0,h.q.hi,h.pay.pos,uk,ut,h.q.hL,h.q.hX,z0x1,d0x2,kwz]
          ·linarith only[d0x1,h.so,ez,d7x0,h.q.hv.1,h.q.hc,h.b0,h.pay.pos,d2x0,ut,d6x0,h.q.hL,h.q.hX,z0x1,d0x2,d0x0]
         ·linarith only[d0x1,ez,d3x0,h.q.hi,h.q.hc,d6x0,h.pay.pos,d2x0,ut,d1x0,h.q.hL,h.q.hX,z0x1,d0x2,d0x0]
       ·linarith only[d0x1,h.q.hv.1,h.so,d4x1,h.q.hc,h.b0,d4x2,h.pay.floor,d2x0,ut,ez,h.q.hL,h.q.hX,z0x1,d0x2,h.q.hv.2,z0x0]
       ·linarith only[d0x1,ez,h.so,d4x1,h.q.hc,h.b0,d4x2,d1x0,d2x0,ut,d4x3,h.q.hL,h.q.hX,z0x1,d0x2,h.q.he.2,z0x0]
       ·linarith only[d0x1,h.q.hv.1,h.so,d4x1,h.q.hc,h.b0,d4x2,h.pay.floor,d2x0,ut,ez,h.q.hL,h.q.hX,z0x1,d0x2,h.q.hv.2,z0x0]
       ·linarith only[d0x1,d1x0,h.so,d4x1,h.q.hc,h.b0,d4x3,d4x2,d2x0,ut,h.q.he.2,h.q.hL,h.q.hX,z0x1,d0x2,ez,z0x0]
       ·linarith only[d0x1,h.q.hv.1,h.so,d4x1,h.q.hc,h.b0,d4x3,d4x2,d2x0,ut,h.q.he.1,h.q.hL,h.q.hX,z0x1,d0x2,ez,z0x0]
     ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
      ·exfalso;linarith only[d3x0,d2x0]
      ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
       ·rcases splitGap53 h.q.hp (by decide) (31) with d5x0|d5x0
        ·exfalso;linarith only[kwz,h.q.hv.1,ez,d5x0,z0x0]
        ·rcases splitGap53 h.modT (by decide) (0) with d6x0|d6x0
         ·exfalso;linarith only[d4x0,d6x0,d2x0]
         ·linarith only[d0x1,d4x0,d5x0,d1x0,h.q.hc,h.b0,h.so,h.q.hi,h.pay.pos,d6x0,h.q.hL,h.q.hX,z0x1,d0x2,h.q.he.2,d0x0]
       ·rcases splitGap53 h.q.hp (by decide) (31) with d5x0|d5x0
        ·exfalso;linarith only[kwz,h.q.hv.1,ez,d5x0,z0x0]
        ·rcases step53 T (10) with d6x0|d6x0
         ·linarith only[d0x1,d3x1,d6x0,ez,h.q.hc,d4x4,av,d1x0,h.q.he.2,h.q.hL,h.q.hX,z0x1,d0x2,d4x0,z0x0]
         ·rcases splitGap53 h.modT (by decide) (2) with d7x0|d7x0
          ·exfalso;linarith only[d7x0,um,d6x0]
          ·linarith only[d0x1,h.q.he.2,d5x0,um,h.q.hc,d4x4,h.pay.pos,d1x0,d7x0,h.q.hL,h.q.hX,z0x1,d0x2,h.q.hi,d0x0]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     rcases h.neg hz with d2x0|⟨d2x0,d2x1⟩
     ·linarith only[d0x1,ez,ut,h.q.hi,h.q.hc,h.b0,h.so,h.pay.pos,d1x0,d2x0,h.q.hL,h.q.hX,z0x1,d0x2,uv,z0x0]
     ·rcases splitGap53 h.q.hp (by decide) (32) with d3x0|d3x0
      ·exfalso;linarith only[d1x0,d3x0,d2x1,ve,z0x0]
      ·linarith only[d0x1,ut,d3x0,h.q.hi,h.q.hc,d2x0,d1x0,h.pay.pos,uv,h.q.hL,h.q.hX,z0x1,d0x2,d0x0]
   ·linarith only[ez,kwz,h.q.hc,h.q.hi,kz,h.pay.pos,uv,ut,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,uk,d0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·obtain ⟨d0x0,d0x1⟩:=jointFarLeft73 mix z0x0
   rcases hf with d1x0|d1x0
   ·linarith only[h.q.hi,d1x0,ie,h.q.he.2,h.pay.floor,h.q.hc,av,h.pay.pos,uk,ut,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,uv,hg]
   ·linarith only[z0x0,d1x0,ie,h.so,h.q.ha,h.q.hc,h.b0,h.q.he.1,h.q.hi,h.pay.pos,av,ut,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,hg]
  ·obtain ⟨d0x0,d0x1,d0x2⟩:=jointFarOne73 mix z0x0 (by decide)
   rcases hf with d1x0|d1x0
   ·linarith only[h.so,z0x0,h.q.hi,h.q.hc,h.b0,ie,d1x0,h.pay.pos,uv,ut,h.cz,h.q.hL,h.q.hX,z0x1,d0x2,h.q.he.1,hg]
   ·linarith only[h.so,z0x0,ie,h.q.he.1,h.q.hi,h.q.hc,h.b0,av,d1x0,h.pay.pos,h.pay.pole.1,un,h.cz,h.q.hL,h.q.hX,z0x1,d0x2,hg]
  ·rcases jointFarTwo73 mix z0x0 hp (by decide) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[h.pay.pos,h.so,ie,her,gr,h.b0,h.q.hc,h.q.he.1,h.q.hi,ut,h.cz,d0x1,h.q.hX,z0x2,d0x2,um,z0x0]
   ·linarith only[hw,h.pay.floor,ie,h.q.he.1,gr,av,cm,h.q.hi,uv,ut,h.cz,h.q.hL,h.q.hX,z0x2,d0x1,h.q.hc,d0x0]
  ·obtain ⟨d0x0,d0x1⟩:=jointFarRest73 mix z0x0 (by decide) (by decide)
   linarith only[hw,h.pay.floor,ie,av,h.q.he.1,gr,ut,cm,uv,h.q.hi,h.cz,h.q.hL,h.q.hX,z0x2,d0x1,h.q.hc,z0x0]
  ·obtain ⟨d0x0,d0x1⟩:=jointFarRest73 mix z0x0 (by decide) (by decide)
   linarith only[hw,h.pay.floor,ie,av,h.q.he.1,gr,uv,cm,h.q.hi,ut,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,h.q.hc,z0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  rcases h.step hg with g0x0|g0x0
  ·obtain ⟨M,nu,lmu,xmu,nuq,paired⟩:=commonBands73 (by decide) g0x0 cost mix mix (by decide) (by decide) (by decide)
   simp only[Mode53.spec,gSpec45,pSpec45,TSpec62,auxSpec] at paired
   rcases paired with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·obtain ⟨d0x0,d0x1⟩:=mixCell
    rcases nu with d1x0|d1x0
    ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d1x0,h.q.hc,h.b0,ie,h.q.hi,h.pay.pos,av,ut,h.cz,d0x0,hX,wax1,d0x1,lmu,hg]
    ·linarith only[h.so,hk,h.q.hi,d1x0,h.q.hc,h.b0,ie,h.pay.pos,uv,ut,h.cz,d0x0,hX,wax1,d0x1,lmu,h.q.he.1,hg]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixCell
    rcases nu with d1x0|d1x0
    ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d1x0,h.q.hc,h.b0,ie,h.q.hi,h.pay.pos,av,ut,h.cz,wax3,d0x0,hg,d0x3,xmu,wax1]
    ·linarith only[h.so,hk,h.q.hi,d1x0,h.q.hc,h.b0,ie,h.pay.pos,uv,ut,h.cz,wax3,d0x0,hg,d0x3,xmu,h.q.he.1,wax1]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixCell
    rcases nu with d1x0|d1x0
    ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d0x0,h.q.hc,h.b0,ie,h.q.hi,h.pay.pos,av,ut,h.cz,hg,d1x0,d0x3,xmu,lmu,wax3]
    ·have d2x0:=d1x0
     rcases step53 k (42) with d3x0|d3x0
     ·linarith only[hk,ie,h.so,wax0,h.q.hc,h.b0,lmu,d3x0,h.pay.pos,um,ut,h.cz,hg,d1x0,d0x3,xmu,h.q.hv.1,wax3]
     ·rcases h.fix with d4x0|⟨d4x0,d4x1,d4x2⟩
      ·linarith only[h.so,hk,h.q.hi,wax0,h.q.hc,h.b0,ie,h.pay.pos,uv,ut,h.cz,hg,d1x0,d0x3,xmu,lmu,d4x0,wax3]
      ·rcases h.cash67 with d5x0|⟨d5x0,d5x1⟩
       ·exfalso;linarith only[d4x0,d5x0]
       ·rcases splitGap53 h.modT (by decide) (0) with d6x0|d6x0
        ·linarith only[d4x2,hk,h.q.he.1,d4x0,wax2,g0x0,uv,h.q.hi,d6x0,av,h.cz,cm,d0x3,wax1,d3x0,wax3]
        ·linarith only[hk,d4x1,d6x0,ie,wax0,h.q.hc,d3x0,h.q.hi,h.pay.pos,h.cz,hg,d1x0,d0x3,xmu,lmu,um,wax3]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    linarith only[h.q.hi,ur,re,h.q.he.1,ie,g0x0,h.q.hs,h.pay.pos,uk,ut,h.cz,wax1,cm,wax0,wax2,d0x2]
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d0x0,h.q.hi,h.b0,ie,cm,h.pay.pos,av,ut,h.cz,y,hX,xmu2,y2,lmu2,d1x0,g0x0]
    ·linarith only[cm,hk,d1x0,h.q.ha,d0x0,h.so,h.b0,h.q.he.1,ie,h.q.hi,ut,h.cz,y,h.pay.pos,xmu,lmu2,xmu2,y2,av,g0x0]
   ·rcases nu with d1x0|d1x0
    ·linarith only[cm,hk,d0x0,h.q.ha,d1x0,h.so,h.b0,h.q.he.1,ie,h.q.hi,ut,h.cz,xmu2,y2,lmu,h.pay.pos,y,xmu,av,g0x0]
    ·rcases nearDiv53 nuq2 with d2x0|⟨d2x0,d2x1⟩
     ·linarith only[h.so,hk,h.q.hi,d0x0,ie,h.b0,cm,h.pay.pos,uv,ut,h.cz,y,y2,xmu2,d2x0,lmu2,d1x0,h.q.he.1,g0x0]
     ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
      ·exfalso;linarith only[d3x0,g0x0]
      ·linarith only[h.q.hK,d2x0,h.q.hi,y2,h.q.hs,h.q.he.1,ie,h.pay.pos,ur,ut,h.cz,d2x1,d3x1,rv,xmu2,y,d1x0,g0x0]
      ·linarith only[h.q.hK,d2x0,h.q.hi,d3x1,y2,h.q.he.1,ie,h.pay.pos,ur,ut,h.cz,d2x1,h.q.hs,rv,xmu2,y,d1x0,d3x0]
      ·linarith only[h.q.hK,d2x0,h.q.hi,d3x1,y2,h.q.he.1,ie,h.pay.pos,ur,ut,h.cz,d2x1,h.q.hs,rv,xmu2,y,d1x0,cm]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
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
  ·have paired:=mainBands73 (by decide) (one g0x0) (mainY g0x0) (mainY g0x0)
   simp only[Mode53.spec,gSpec45,pSpec45,TSpec62,auxSpec] at paired
   rcases paired with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,_⟩|⟨⟨wax0,wax1⟩,mixCell,_⟩
   ·exfalso;linarith only[hw,high.eq,h.b0,h.q.hv.2,h.q.hv.1,h.so,h.q.ha,wax0,hg]
   ·exfalso;linarith only[h.q.hv.1,h.q.ha,h.q.hv.2,wax0,h.b0,hw,h.so,high.eq,hg]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    linarith only[hw,h.q.hv.1,ut,av,ie,h.so,h.q.hc,h.b0,h.q.ha,hg,high.eq,h.pay.pos,h.cz,wax1,h.q.hX,wax2,d0x2,wax0]
   ·obtain ⟨d0x0,d0x1⟩:=mixCell
    rcases step53 r (230) with d1x0|d1x0
    ·rcases splitGap53 h.q.hp (by decide) (114) with d2x0|d2x0
     ·exfalso;linarith only[d2x0,high.eq,h.q.he.2,h.q.hv.1,h.q.ha,h.so,h.b0,hg,h.q.hv.2,wax0]
     ·exfalso;linarith only[d2x0,high.eq,h.so,h.q.ha,d1x0,h.b0,wax0,hg,h.q.hv.1,ie]
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases splitGap53 h.q.hp (by decide) (115) with d4x0|d4x0
       ·linarith only[d4x0,h.pay.pos,d2x0,d1x0,la,g0x0,h.b0,d3x0,h.so,cm,high.eq,ut,h.cz,h.q.hL,h.q.hX,wax1,d0x1,wax0]
       ·rcases step53 k (141) with d5x0|d5x0
        ·linarith only[d4x0,cm,h.pay.pos,d2x0,d5x0,ie,g0x0,h.b0,h.so,ut,h.cz,h.q.hL,h.q.hX,wax1,d0x1,h.q.hv.1,wax0]
        ·linarith only[h.q.he.1,d4x0,wax0,h.pay.pos,h.q.hi,g0x0,d3x0,d2x0,cm,ut,h.cz,h.q.hL,h.q.hX,wax1,d0x1,d5x0]
      ·rcases splitGap53 h.q.hp (by decide) (115) with d4x0|d4x0
       ·exfalso;linarith only[d4x0,wax0,h.q.he.2,d3x3,d3x1,hg,high.eq]
       ·linarith only[d4x0,h.pay.floor,wax0,uv,d3x0,h.q.hi,g0x0,cm,high.eq,ut,h.cz,h.q.hL,h.q.hX,wax1,d0x1,d3x1,ie]
     ·rcases step53 k (141) with d3x0|d3x0
      ·rcases step53 e (0) with d4x0|d4x0
       ·exfalso;linarith only[h.so,h.q.hv.1,ie,d3x0,h.b0,hg,d2x2,high.eq,d4x0,wax0]
       ·linarith only[hg,uv,d2x1,h.q.hv.2,h.so,h.q.hc,h.b0,d4x0,d2x2,high.eq,d2x0,h.cz,h.q.hL,h.q.hX,wax1,d0x1,h.pay.pos,wax0]
      ·rcases h.fix with d4x0|⟨d4x0,d4x1,d4x2⟩
       ·exfalso;linarith only[d2x1,d4x0]
       ·rcases h.cash67 with d5x0|⟨d5x0,d5x1⟩
        ·exfalso;linarith only[d5x0,d2x1]
        ·linarith only[h.pay.pos,h.q.he.1,cm,av,d3x0,h.q.hi,g0x0,uv,d5x1,high.eq,h.cz,h.q.hL,h.q.hX,wax1,d0x1,d2x0,wax0]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixCell
    linarith only[h.b0,high.eq,h.so,h.q.he.1,h.q.hi,h.q.hc,ie,h.pay.pos,d0x3,av,h.pay.pole.1,un,h.cz,wax1,wax2,wax3,hg,wax0]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    rcases splitGap53 h.q.hp (by decide) (89) with d1x0|d1x0
    ·linarith only[ie,h.b0,av,h.so,high.eq,h.q.hc,h.q.ha,h.pay.pos,hg,d1x0,h.q.hv.1,ut,h.cz,h.q.hL,wax1,wax2,d0x2,wax0]
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·linarith only[d1x0,h.b0,d2x0,g0x0,d3x0,h.q.he.1,h.q.hi,h.pay.pos,cm,h.so,h.cz,h.q.hL,wax1,wax2,d0x2,ie,wax0]
      ·linarith only[ie,high.eq,d1x0,h.pay.pos,h.q.he.1,cm,g0x0,d2x0,h.q.hi,ut,h.cz,h.q.hL,wax1,wax2,d0x2,d3x0,wax0]
      ·linarith only[ut,high.eq,d2x0,h.so,ie,h.q.hc,h.b0,hg,h.pay.pos,h.q.hi,d3x1,h.cz,h.q.hL,wax1,wax2,d0x2,h.q.he.1,wax0]
      ·linarith only[h.pay.floor,h.q.he.2,high.eq,h.so,h.q.hv.2,h.q.hc,h.b0,d3x2,hg,d2x0,ut,h.cz,h.q.hL,wax1,wax2,d0x2,h.q.hv.1,wax0]
     ·linarith only[h.b0,high.eq,h.so,h.pay.pos,d2x2,ie,h.q.hc,h.q.he.1,hg,d2x1,d2x0,h.cz,h.q.hL,wax1,wax2,d0x2,uv,wax0]
   ·obtain ⟨d0x0,d0x1,d0x2,_⟩:=mixCell
    rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·linarith only[h.pay.floor,cm,high.eq,ie,h.q.hi,g0x0,lm,d2x1,high.w2,h.q.he.1,av,h.cz,wax1,h.q.hX,wax2,d0x2,wax0]
    ·rcases splitGap53 h.q.hp (by decide) (85) with d2x0|d2x0
     ·rcases step53 r (170) with d3x0|d3x0
      ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,d1x1,d3x0,lm,hg,high.eq,h.q.ha]
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases step53 p (798) with d5x0|d5x0
        ·exfalso;linarith only[d1x3,high.eq,h.q.hv.2,h.q.hv.1,g0x0,d1x1,h.q.he.2,d5x0,d2x0,wax0]
        ·rcases step53 k (213) with d6x0|d6x0
         ·linarith only[high.eq,d2x0,d6x0,h.q.hv.2,d3x0,g0x0,cm,d5x0,d1x2,d1x0,ut,h.cz,wax1,h.q.hX,wax2,d0x2,wax0]
         ·linarith only[d1x3,d2x0,h.q.hv.2,av,h.q.he.2,hg,h.q.hc,d6x0,high.eq,h.pay.pole.1,un,h.cz,wax1,h.q.hX,wax2,d0x2,wax0]
       ·exfalso;linarith only[high.eq,d4x0,d4x1,high.w2,hg,h.q.hv.2,d2x0,h.q.he.2]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.highCash64 high with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·exfalso;linarith only[d1x0,d4x0]
       ·linarith only[d1x3,high.eq,h.q.he.1,h.q.hi,ie,g0x0,cm,d2x0,d1x0,ut,h.cz,wax1,h.q.hX,wax2,d0x2,d4x0,wax0]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·exfalso;linarith only[d4x1,ay,d5x0]
        ·rcases step53 p (829) with d6x0|d6x0
         ·linarith only[d4x3,high.eq,d3x0,d2x0,ie,d6x0,g0x0,d1x1,cm,d1x0,ut,h.cz,wax1,h.q.hX,wax2,d0x2,wax0]
         ·linarith only[d1x1,high.eq,d3x0,h.q.he.1,g0x0,d4x1,d6x0,h.q.hi,d1x0,ut,h.cz,wax1,h.q.hX,wax2,d0x2,cm,wax0]
       ·linarith only[d4x3,d3x0,d1x1,h.q.hi,high.eq,g0x0,cm,d4x2,d1x0,ut,h.cz,wax1,h.q.hX,wax2,d0x2,d2x0,wax0]
      ·linarith only[d1x3,ie,d3x0,high.eq,g0x0,h.q.hi,cm,d2x0,uv,ut,h.cz,wax1,h.q.hX,wax2,d0x2,d3x1,wax0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·exfalso;linarith only[d3x0,d1x0]
      ·rcases step53 i (0) with d4x0|d4x0
       ·linarith only[d1x3,cm,d2x0,lm,g0x0,d4x0,d1x1,high.eq,d1x0,ut,h.cz,wax1,h.q.hX,wax2,d0x2,wax0]
       ·exfalso;linarith only[d2x0,h.q.he.2,d1x1,d4x0]
      ·linarith only[d2x0,cm,d3x3,high.eq,d1x1,g0x0,h.q.hi,d3x2,d1x0,ut,h.cz,wax1,h.q.hX,wax2,d0x2,d3x1,wax0]
      ·linarith only[d3x3,cm,lm,g0x0,h.q.he.2,d1x1,d2x0,d1x0,ut,h.cz,wax1,h.q.hX,wax2,d0x2,high.eq,wax0]
     ·exfalso;linarith only[h.q.hi,d1x2,high.w2,h.q.he.2,d2x0,d2x1]
    ·linarith only[d1x3,h.q.hv.1,h.q.he.1,high.eq,lm,g0x0,d1x1,cm,d1x0,ut,h.cz,wax1,h.q.hX,wax2,d0x2,ie,wax0]
    ·linarith only[d1x3,h.q.he.1,cm,d1x1,high.eq,g0x0,h.q.hv.1,lm,d1x0,ut,h.cz,wax1,h.q.hX,wax2,d0x2,ie,wax0]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨d0x0,d0x1⟩:=mixCell
     linarith only[h.pay.floor,h.q.hv.1,lm,ie,high.eq,g0x0,h.q.he.1,cm,high.w2,av,ut,h.cz,h.q.hL,h.q.hX,y7,d0x1,wax0]
    ·obtain ⟨d0x0,d0x1⟩:=mixCell
     linarith only[ge8,h.pay.floor,lm,ut,h.q.hv.1,av,g0x0,ie,cm,high.w2,h.q.he.1,high.eq,h.cz,h.q.hL,h.q.hX,wax1,d0x1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[h.q.hi,high.eq,h.q.he.1,g0x1,h.q.ha,lm,h.b0,ie,h.so,h.pay.pos,av,ut,h.cz,h.q.hL,h.q.hX,y,y2,g0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[h.q.hi,g0x1,h.q.he.1,h.q.ha,lm,high.eq,h.b0,ie,h.so,h.pay.pos,av,ut,h.cz,h.q.hL,h.q.hX,y,y2,g0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[h.q.hi,high.eq,h.q.he.1,h.q.ha,g0x1,lm,h.b0,ie,h.so,h.pay.pos,av,ut,h.cz,h.q.hL,h.q.hX,y,y2,g0x0]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

section
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem G512Pay73Mainx188a0n0:Rules53 .g 512 ⟨6158175166527164904701601945538541568,0,-235676789234520096494447436333004107776,-2488442724890581216945764709466456696,120326837342150629464169482875968510584,-117838394617260048247223718166502053888,-8646617891417746121647366655004998264,0,334051747177041949322399329332628364340,380861074520472844839726187420256673792,5584010972536644167126105811048175616,8351667573750300651123201859838041728,-65171302114368609786737373650856048514,0,6562826903944971392215716642412581232,3927375259594416398332891687184303393,3015318746645052780319536891072534823⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·linarith only[z0x0,ez,h.q.hv.1,ezr,h.q.hc,h.bi,h.so,h.pay.pos,un,z0x1,z0x2,z0x3,d0x0]
   ·rcases step53 k (-1) with d1x0|d1x0
    ·linarith only[h.q.hs,h.q.hr,re,h.q.hc,h.so,h.q.hv.2,z0x0,h.pay.pos,uk,ut,z0x1,z0x2,z0x3,d1x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 r (0) with d3x0|d3x0
      ·linarith only[z0x0,ezr,h.q.hc,h.bi,d3x0,d1x0,h.pay.pos,h.pay.pole.1,un,z0x1,z0x2,z0x3]
      ·linarith only[z0x0,ezr,d2x0,h.q.hc,h.bi,ez,h.pay.pos,ue,ut,z0x1,z0x2,z0x3,erz,d3x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      linarith only[z0x0,d0x1,ez,vr,h.q.hv.2,h.q.hc,h.bi,h.q.hi,h.pay.pos,uv,ut,z0x1,z0x2,z0x3,d2x1]
   ·linarith only[h.so,ezr,ez,z0x0,h.q.hc,h.bi,h.q.hi,d0x2,h.pay.pos,h.pay.pole.1,un,z0x1,z0x2,z0x3,d0x1]
   ·linarith only[d0x2,ez,z0x0,h.q.hv.2,h.q.hc,h.b0,av,h.q.hi,h.pay.pos,h.pay.pole.1,h.so,z0x1,z0x2,z0x3,d0x1]
   ·linarith only[d0x2,ez,z0x0,h.q.hv.2,h.q.hc,h.b0,av,h.q.hi,h.pay.pos,h.pay.pole.1,h.so,z0x1,z0x2,z0x3,d0x1]
   ·linarith only[d0x3,d0x2,ez,z0x0,h.q.hc,h.b0,h.q.hv.2,h.pay.pos,d0x0,ut,z0x1,z0x2,z0x3,h.so,d0x1]
   ·linarith only[d0x3,d0x2,ez,z0x0,h.q.hc,h.b0,h.so,h.q.hv.2,h.pay.pos,d0x0,ut,z0x1,z0x2,z0x3,d0x1]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[h.so,hz.hw,az,d0x0,h.b0,h.q.hv.1,h.q.hv.2,h.q.he.1,z0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·linarith only[h.q.hv.2,hz.hw,h.q.hr,ezr,av,h.q.hc,h.bi,erz,d1x1,h.q.hv.1,h.pay.floor,h.q.hL,h.q.hX,z0x1,z0x0]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·linarith only[h.q.hv.2,hz.hw,d0x0,az,h.q.hv.1,h.q.hc,h.bi,d2x1,erz,ezr,av,h.q.hL,h.q.hX,z0x1,z0x0]
    ·linarith only[d0x0,h.limit,ez,h.q.hr,h.q.hv.2,h.q.hc,h.bi,d1x1,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.q.hv.1,z0x0]
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exfalso;linarith only[d2x0,d1x0]
     ·exfalso;linarith only[d2x0,d1x1]
     ·linarith only[d1x3,ez,ezr,h.q.hv.2,h.q.hc,h.bi,hz.hw,d1x2,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,d2x0,z0x0]
     ·linarith only[d2x0,erz,h.q.hv.2,h.q.hc,h.bi,hz.hw,h.q.he.1,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.limit,z0x0]
     ·linarith only[d2x0,h.q.hr,h.q.hv.2,h.q.hc,h.bi,ezr,h.limit,d2x1,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.q.hv.1,z0x0]
     ·linarith only[d2x0,h.q.hv.2,h.q.hr,h.q.hv.1,h.q.hc,h.bi,d1x2,h.q.he.1,d1x0,ut,h.q.hL,h.q.hX,z0x1,erz,z0x0]
     ·linarith only[d2x0,h.q.hv.2,h.limit,h.q.hr,h.q.hc,h.bi,h.q.he.1,erz,ezr,ut,h.q.hL,h.q.hX,z0x1,h.q.hv.1,z0x0]
     ·linarith only[d2x0,h.q.hv.2,h.limit,erz,h.q.hr,h.q.hc,h.bi,h.q.he.1,h.q.hv.1,ut,h.q.hL,h.q.hX,z0x1,ezr,z0x0]
    ·rcases h.alignedZero73 d1x0 d1x1 with ⟨d2x0,alignedPay⟩|⟨⟨d2x0,d2x1⟩,alignedPay⟩|⟨d2x0,alignedPay⟩|⟨d2x0,alignedPay⟩|⟨d2x0,alignedPay⟩
     ·rcases alignedPay with d3x0|d3x0
      ·linarith only[d1x3,h.q.hr,h.q.he.1,h.q.hv.2,h.q.hc,h.bi,ezr,d2x0,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,d3x0,z0x0]
      ·linarith only[d3x0,erz,h.q.he.1,h.q.hc,h.bi,h.q.hv.2,h.limit,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.q.hv.1,z0x0]
     ·rcases alignedPay with d3x0|⟨d3x0,d3x1⟩
      ·linarith only[d1x3,d2x1,h.q.hv.1,h.q.hr,h.q.hc,h.bi,ezr,h.q.hv.2,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,d3x0,z0x0]
      ·linarith only[h.limit,d3x1,h.q.hr,h.q.hv.1,h.q.hc,h.bi,h.q.hv.2,erz,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.q.he.1,z0x0]
     ·linarith only[d1x3,d2x0,erz,h.q.hc,h.bi,d1x0,h.q.hv.2,h.q.he.1,h.q.hv.1,ut,h.q.hL,h.q.hX,z0x1,h.q.hr,z0x0]
     ·rcases alignedPay with d3x0|d3x0
      ·linarith only[d2x0,h.q.hr,h.q.hv.1,h.q.hv.2,h.q.hc,h.bi,ezr,d1x3,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,d3x0,z0x0]
      ·linarith only[d3x0,erz,h.q.hv.2,h.q.hc,h.bi,h.q.hv.1,h.limit,h.q.he.1,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.q.hr,z0x0]
     ·rcases alignedPay with d3x0|d3x0
      ·linarith only[d2x0,h.q.hr,d1x3,h.q.hv.1,h.q.hc,h.bi,ezr,h.q.hv.2,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,d3x0,z0x0]
      ·linarith only[d3x0,erz,h.limit,h.q.he.1,h.q.hc,h.bi,d1x0,h.q.hv.2,h.q.hv.1,ut,h.q.hL,h.q.hX,z0x1,h.q.hr,z0x0]
    ·linarith only[d1x3,h.q.hv.2,ez,h.q.hv.1,h.q.hc,h.bi,erz,d1x2,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.q.hr,z0x0]
    ·rcases h.alignedZero73 d1x0 d1x1 with ⟨d2x0,alignedPay⟩|⟨⟨d2x0,d2x1⟩,alignedPay⟩|⟨d2x0,alignedPay⟩|⟨d2x0,alignedPay⟩|⟨d2x0,alignedPay⟩
     ·rcases alignedPay with d3x0|d3x0
      ·linarith only[d1x3,h.q.hr,h.q.he.1,h.q.hc,h.bi,ezr,d2x0,h.q.hv.2,un,h.pay.pole.1,h.q.hL,h.q.hX,z0x1,d3x0,z0x0]
      ·linarith only[d3x0,h.q.he.1,erz,h.q.hc,h.bi,h.q.hv.2,h.limit,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.q.hv.1,z0x0]
     ·rcases alignedPay with d3x0|⟨d3x0,d3x1⟩
      ·linarith only[d2x1,h.q.hv.2,d2x0,h.q.he.1,h.q.hc,h.bi,h.q.hr,ezr,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,d3x0,z0x0]
      ·linarith only[d3x1,h.q.hv.2,d3x0,h.q.he.1,h.q.hc,h.bi,h.q.hr,ezr,h.pay.pole.1,h.q.hv.1,h.q.hL,h.q.hX,z0x1,h.limit,z0x0]
     ·linarith only[d1x3,d2x0,h.q.he.1,h.q.hr,h.q.hc,h.bi,erz,h.q.hv.2,hz.hw,d1x0,ut,h.q.hL,h.q.hX,z0x1,z0x0]
     ·rcases alignedPay with d3x0|d3x0
      ·linarith only[d2x0,h.q.hr,h.q.he.1,h.q.hv.2,h.q.hc,h.bi,ezr,d1x3,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,d3x0,z0x0]
      ·linarith only[d3x0,h.q.hr,h.q.hv.1,h.q.hv.2,h.q.hc,h.bi,erz,h.limit,hz.hw,d1x0,ut,h.q.hL,h.q.hX,z0x1,z0x0]
     ·rcases alignedPay with d3x0|d3x0
      ·linarith only[d2x0,h.q.hr,d1x3,h.q.he.1,h.q.hc,h.bi,ezr,h.q.hv.2,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,d3x0,z0x0]
      ·linarith only[d3x0,h.q.hr,h.limit,h.q.hv.1,h.q.hc,h.bi,erz,h.q.hv.2,hz.hw,d1x0,ut,h.q.hL,h.q.hX,z0x1,z0x0]
    ·rcases h.alignedZero73 d1x0 d1x1 with ⟨d2x0,alignedPay⟩|⟨⟨d2x0,d2x1⟩,alignedPay⟩|⟨d2x0,alignedPay⟩|⟨d2x0,alignedPay⟩|⟨d2x0,alignedPay⟩
     ·rcases alignedPay with d3x0|d3x0
      ·linarith only[d1x3,h.q.hr,h.q.he.1,h.q.hc,h.bi,h.pay.pole.1,d2x0,ezr,un,h.q.hv.2,h.q.hL,h.q.hX,z0x1,d3x0,z0x0]
      ·linarith only[d3x0,h.q.he.1,erz,h.q.hc,h.bi,h.q.hv.2,h.limit,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.q.hv.1,z0x0]
     ·rcases alignedPay with d3x0|⟨d3x0,d3x1⟩
      ·linarith only[d1x3,d2x1,re,h.q.hr,h.q.hc,h.bi,ezr,h.q.hv.2,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,d3x0,z0x0]
      ·linarith only[d3x1,h.q.he.1,d3x0,h.q.hr,h.q.hc,h.bi,ezr,h.q.hv.2,h.pay.pole.1,h.q.hv.1,h.q.hL,h.q.hX,z0x1,h.limit,z0x0]
     ·linarith only[d1x3,d2x0,hz.hw,h.q.hr,h.q.hc,h.bi,erz,h.q.hv.2,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.q.hv.1,z0x0]
     ·rcases alignedPay with d3x0|d3x0
      ·linarith only[d2x0,h.q.hv.2,h.q.he.1,h.q.hr,h.q.hc,h.bi,ezr,d1x3,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,d3x0,z0x0]
      ·linarith only[d3x0,h.q.hv.2,hz.hw,h.q.hr,h.q.hc,h.bi,erz,h.limit,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.q.hv.1,z0x0]
     ·rcases alignedPay with d3x0|d3x0
      ·linarith only[d2x0,h.q.he.1,d1x3,h.q.hr,h.q.hc,h.bi,ezr,h.q.hv.2,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,d3x0,z0x0]
      ·linarith only[d3x0,hz.hw,h.limit,h.q.hr,h.q.hc,h.bi,erz,h.q.hv.2,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.q.hv.1,z0x0]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[h.so,hz.hw,az,d0x0,h.b0,h.q.hv.1,h.q.hv.2,h.q.he.1,z0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·linarith only[h.q.hv.2,hz.hw,h.q.hr,ezr,av,h.q.hc,h.bi,erz,d1x1,h.q.hv.1,h.pay.floor,h.q.hL,h.q.hX,z0x1,z0x0]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·linarith only[d1x1,hz.hw,ez,az,h.q.hr,h.q.hc,h.bi,h.q.hv.1,h.q.hv.2,d0x0,h.q.hL,h.q.hX,z0x1,ezr,z0x0]
    ·linarith only[d0x0,h.limit,ez,h.q.hr,h.q.hv.2,h.q.hc,h.bi,d1x1,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.q.hv.1,z0x0]
    ·linarith only[d1x3,erz,h.q.hv.1,h.q.hv.2,h.q.hc,h.bi,hz.hw,h.limit,d1x0,ut,h.q.hL,h.q.hX,z0x1,z0x0]
    ·linarith only[d1x3,ezr,ez,d0x0,h.q.hc,h.bi,h.q.hv.1,h.q.hv.2,h.pay.pole.1,h.q.hr,h.q.hL,h.q.hX,z0x1,h.limit,z0x0]
    ·linarith only[d1x3,h.q.hv.2,ez,h.q.hv.1,h.q.hc,h.bi,erz,d1x2,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.q.hr,z0x0]
    ·linarith only[d1x3,d0x0,ez,ezr,h.q.hc,h.bi,h.q.hr,h.q.hv.2,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.limit,z0x0]
    ·linarith only[d1x3,d0x0,ez,ezr,h.q.hc,h.bi,h.q.hr,h.q.hv.2,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.limit,z0x0]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[h.so,hz.hw,az,d0x0,h.b0,h.q.hv.1,h.q.hv.2,h.q.he.1,z0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·linarith only[h.q.hv.2,hz.hw,h.q.hr,ezr,av,h.q.hc,h.bi,erz,d1x1,h.q.hv.1,h.pay.floor,h.q.hL,h.q.hX,z0x1,z0x0]
   ·linarith only[d0x0,h.q.hr,ez,az,hz.hw,h.q.hc,h.bi,h.q.hv.1,h.q.hv.2,ut,h.q.hL,h.q.hX,z0x1,ezr,z0x0]
  ·linarith only[ez,kwz,h.q.hv.2,h.q.hc,h.bi,h.q.hi,kz,h.pay.pos,uv,ut,h.q.hL,h.q.hX,z0x1,z0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases hf with d1x0|d1x0
    ·rcases step53 p (20429) with d2x0|d2x0
     ·rcases step53 w (-5126) with d3x0|d3x0
      ·exfalso;linarith only[h.q.hv.1,h.q.ha,h.pay.floor,d2x0,ie,h.q.hv.2,h.q.hK,d3x0]
      ·rcases splitMultiple53 hb0 (by decide) (-49) with d4x0|d4x0
       ·linarith only[cm,h.pay.floor,h.q.he.2,h.q.hK,ie,h.q.hc,h.bi,av,h.q.hv.1,d3x0,uk,ut,h.q.hL,h.q.hX,z0x1,d4x0]
       ·linarith only[d0x0,d1x0,ie,h.pay.floor,h.q.hK,h.q.hc,h.bi,h.q.hv.1,h.q.he.2,d4x0,av,ut,h.q.hL,h.q.hX,z0x1,hg]
     ·rcases step53 w (-5126) with d3x0|d3x0
      ·rcases step53 p (20433) with d4x0|d4x0
       ·rcases splitMultiple53 hb0 (by decide) (-49) with d5x0|d5x0
        ·linarith only[d4x0,h.q.hv.2,h.q.hK,uk,ie,h.q.hc,h.bi,h.q.hv.1,h.pay.floor,cm,av,ut,h.q.hL,h.q.hX,z0x1,d5x0]
        ·exfalso;linarith only[h.q.hv.1,lf,ut,h.q.hv.2,d5x0,d3x0,d0x0,d4x0]
       ·rcases splitMultiple53 hb0 (by decide) (-49) with d5x0|d5x0
        ·linarith only[lf,h.q.he.2,d0x0,uk,ie,h.q.hc,h.bi,h.q.hv.1,cm,ut,h.q.hL,h.q.hX,z0x1,d5x0]
        ·linarith only[h.q.hv.1,d1x0,ie,lf,ut,h.q.hv.2,h.q.hc,h.bi,d5x0,hg,d3x0,d0x0,h.q.hL,h.q.hX,z0x1]
      ·rcases splitGap53 h.q.hp (by decide) (511) with d4x0|d4x0
       ·rcases splitMultiple53 hb0 (by decide) (-49) with d5x0|d5x0
        ·exfalso;linarith only[d3x0,h.q.he.2,h.q.hv.1,h.q.hv.2,d4x0,h.q.hK,d5x0]
        ·linarith only[h.q.hK,d1x0,ie,d5x0,d0x0,h.q.hc,h.bi,h.q.he.2,d4x0,hg,ut,h.q.hL,h.q.hX,z0x1,d2x0]
       ·linarith only[h.q.hv.1,cm,h.q.he.1,d0x0,ie,h.q.hc,h.bi,h.pay.floor,av,d4x0,h.q.hK,ut,h.q.hL,h.q.hX,z0x1,lf]
    ·linarith only[z0x0,d1x0,ie,h.so,h.q.ha,h.q.hc,h.b0,h.q.he.1,h.q.hi,h.pay.pos,av,ut,h.q.hL,h.q.hX,z0x1,hg]
   ·rcases hf with d1x0|d1x0
    ·linarith only[ie,d1x0,d0x2,h.q.ha,h.pay.floor,h.q.hc,h.bi,h.q.hv.1,h.q.he.2,h.pay.pos,av,h.q.hL,h.q.hX,z0x1,uk,hg]
    ·linarith only[h.q.he.1,d1x0,h.so,z0x0,ie,d0x0,h.q.hc,h.b0,av,h.pay.pos,un,h.q.hL,h.q.hX,z0x1,hg]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.so,z0x0,h.q.he.1,h.q.hi,h.q.hc,h.bi,ie,d0x0,h.pay.pos,ut,h.q.hL,h.q.hX,z0x1,um,hg]
   ·linarith only[h.so,z0x0,ie,h.q.he.1,h.q.hc,h.b0,av,d0x0,h.pay.pos,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,hg]
  ·linarith only[h.pay.pos,h.so,ie,her,h.q.hc,h.bi,h.q.he.1,cm,h.q.hi,ut,h.q.hL,h.q.hX,z0x2,um,z0x0]
  ·linarith only[hw,h.pay.floor,ie,h.q.he.1,her,h.q.hc,h.bi,ut,cm,av,h.q.hi,h.q.hL,h.q.hX,z0x2,um,z0x0]
  ·linarith only[hw,h.pay.floor,ie,h.q.he.1,her,h.q.hc,h.bi,av,cm,h.q.hi,ut,h.q.hL,h.q.hX,z0x1,um,z0x0]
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
    ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d0x0,h.q.hc,h.b0,ie,h.q.hi,h.pay.pos,av,ut,wax0,hX,wax1,lmu,hg]
    ·linarith only[h.so,hk,h.q.he.1,d0x0,h.q.hc,h.bi,h.q.hi,ie,h.pay.pos,ut,wax0,hX,wax1,lmu,um,hg]
   ·rcases nu with d0x0|d0x0
    ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d0x0,h.q.hc,h.b0,ie,h.q.hi,h.pay.pos,av,ut,wax3,wax0,hg,xmu,wax1]
    ·linarith only[h.so,hk,h.q.he.1,d0x0,h.q.hc,h.bi,h.q.hi,ie,h.pay.pos,ut,wax3,wax0,hg,xmu,um,wax1]
   ·rcases nu with d0x0|d0x0
    ·linarith only[hk,h.q.he.1,h.so,h.q.ha,wax0,h.q.hc,h.b0,ie,h.q.hi,h.pay.pos,av,ut,hg,d0x0,xmu,lmu,wax3]
    ·linarith only[h.so,hk,h.q.he.1,wax0,h.q.hc,h.bi,h.q.hi,ie,h.pay.pos,ut,hg,d0x0,xmu,lmu,um,wax3]
   ·linarith only[h.q.hi,h.q.hr,h.q.he.1,ur,ie,h.q.hc,h.bi,h.so,h.pay.pos,hk,ut,wax1,cm,wax0,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d0x0,h.q.hi,h.b0,ie,cm,h.pay.pos,av,ut,y,hX,xmu,lmu,g0x0]
   ·linarith only[h.q.hK,hk,h.q.he.1,d0x0,ie,h.bi,h.q.hi,cm,h.pay.pos,h.q.hr,ut,y,ur,xmu,lmu,g0x0]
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
   ·exfalso;linarith only[hw,high.eq,h.b0,h.q.hv.2,h.q.hv.1,h.so,h.q.ha,wax0,hg]
   ·exfalso;linarith only[h.q.hv.1,h.q.ha,h.q.hv.2,wax0,h.b0,hw,h.so,high.eq,hg]
   ·linarith only[hw,h.q.hv.1,ut,av,ie,h.so,h.q.hc,h.b0,h.q.ha,hg,high.eq,h.pay.pos,wax1,h.q.hX,wax2,wax0]
   ·rcases splitGap53 h.q.hp (by decide) (230) with d0x0|d0x0
    ·rcases step53 r (460) with d1x0|d1x0
     ·exfalso;linarith only[h.so,high.eq,h.q.hv.2,h.q.hv.1,h.q.ha,d1x0,h.b0,hg,wax0]
     ·linarith only[d0x0,h.pay.pos,h.pay.pole.1,av,h.q.hv.2,h.q.hc,h.b0,wax0,la,hg,high.eq,un,h.q.hL,h.q.hX,wax1,d1x0]
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·linarith only[ie,d0x0,h.q.hi,h.q.he.1,cm,h.q.hc,h.bi,wax0,h.pay.pos,d1x0,ut,h.q.hL,h.q.hX,wax1,h.so]
     ·rcases step53 r (462) with d2x0|d2x0
      ·exfalso;linarith only[d2x0,h.so,high.eq,d0x0,d1x2,h.q.hv.1,h.b0,wax0,hg,ie]
      ·linarith only[cm,d2x0,uv,d1x1,h.q.he.1,h.pay.pos,h.q.hc,h.bi,wax0,h.so,ie,d1x0,h.q.hL,h.q.hX,wax1]
   ·linarith only[h.b0,high.eq,h.so,h.q.he.1,h.q.hc,ie,h.pay.pos,hg,av,h.pay.pole.1,un,wax1,wax2,wax3,wax0]
   ·rcases step53 r (358) with d0x0|d0x0
    ·rcases splitGap53 h.q.hp (by decide) (178) with d1x0|d1x0
     ·exfalso;linarith only[h.q.hv.2,h.q.hv.1,h.so,h.q.he.2,h.q.ha,high.eq,h.b0,hg,d1x0,wax0]
     ·exfalso;linarith only[h.q.hv.1,high.eq,d1x0,hg,h.q.ha,h.so,d0x0,ie,h.b0,wax0]
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases splitGap53 h.q.hp (by decide) (179) with d2x0|d2x0
      ·linarith only[d0x0,high.eq,h.q.hv.2,d2x0,av,h.q.hc,h.b0,la,hg,h.pay.pos,h.pay.pole.1,un,h.q.hL,wax1,wax2,wax0]
      ·rcases step53 k (333) with d3x0|d3x0
       ·linarith only[d3x0,d1x0,h.pay.pos,ie,h.q.hc,h.b0,d2x0,h.so,cm,ut,h.q.hL,wax1,wax2,h.q.hv.1,wax0]
       ·linarith only[ie,d2x0,d1x0,h.pay.pos,h.q.he.1,h.q.hc,h.bi,cm,h.q.hi,ut,h.q.hL,wax1,wax2,d3x0,wax0]
     ·rcases step53 k (333) with d2x0|d2x0
      ·rcases step53 e (0) with d3x0|d3x0
       ·exfalso;linarith only[high.eq,d3x0,h.q.hv.1,d2x0,h.so,h.b0,d1x2,ie,hg,wax0]
       ·linarith only[high.eq,d3x0,h.pay.pos,h.b0,uv,h.q.hv.2,h.q.hc,h.so,d1x2,d1x1,h.q.hv.1,h.q.hL,wax1,wax2,hg,wax0]
      ·rcases h.fix with d3x0|⟨d3x0,d3x1,d3x2⟩
       ·exfalso;linarith only[d1x1,d3x0]
       ·rcases h.cash67 with d4x0|⟨d4x0,d4x1⟩
        ·exfalso;linarith only[d4x0,d1x1]
        ·linarith only[h.pay.pos,d1x0,h.q.hi,h.q.he.1,high.eq,d2x0,h.q.hc,uv,d4x1,av,h.bi,h.q.hL,wax1,wax2,hg,wax0]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exfalso;linarith only[d0x0,d1x0]
     ·rcases splitGap53 h.q.hp (by decide) (170) with d2x0|d2x0
      ·linarith only[h.q.hv.2,h.q.ha,hg,high.w2,d2x0,h.q.hc,h.bi,h.pay.floor,d1x1,lm,h.q.hv.1,av,wax1,h.q.hX,wax2,wax0]
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·rcases splitGap53 h.modT (by decide) (170) with d4x0|d4x0
        ·rcases step53 k (426) with d5x0|d5x0
         ·linarith only[h.q.hv.1,cm,d4x0,d5x0,ie,high.eq,g0x0,h.bi,d2x0,d1x1,lm,d3x0,wax1,h.q.hX,wax2,wax0]
         ·linarith only[d4x0,wax0,d2x0,high.eq,h.q.hc,h.bi,d5x0,d1x1,h.q.he.1,ie,d3x0,wax1,h.q.hX,wax2,h.q.hi,cm]
        ·rcases step53 k (426) with d5x0|d5x0
         ·linarith only[cm,h.q.hv.1,d2x0,lm,g0x0,h.bi,ie,d1x1,d5x0,d3x0,h.pay.floor,wax1,h.q.hX,wax2,high.eq,wax0]
         ·rcases step53 T (686) with d6x0|d6x0
          ·rcases splitGap53 h.modT (by decide) (171) with d7x0|d7x0
           ·linarith only[d5x0,d7x0,cm,h.q.hi,d2x0,h.q.he.1,h.q.hc,h.bi,high.eq,d1x1,d3x0,wax1,h.q.hX,wax2,ie,wax0]
           ·exfalso;linarith only[d6x0,d7x0,un]
          ·rcases splitGap53 h.modT (by decide) (171) with d7x0|d7x0
           ·exfalso;linarith only[d6x0,d3x0,d7x0]
           ·linarith only[h.q.hi,d3x0,cm,d5x0,h.q.he.1,d7x0,h.q.hc,h.bi,high.eq,h.pay.floor,d2x0,wax1,h.q.hX,wax2,ie,wax0]
       ·rcases splitGap53 h.q.hp (by decide) (171) with d4x0|d4x0
        ·rcases step53 T (692) with d5x0|d5x0
         ·linarith only[high.eq,cm,d3x2,ie,d4x0,h.q.hc,h.bi,d5x0,d1x1,lm,h.q.hv.1,wax1,h.q.hX,wax2,uv,wax0]
         ·linarith only[cm,d4x0,d3x0,ie,h.q.hv.1,av,h.q.hc,h.bi,lm,h.pay.floor,high.eq,wax1,h.q.hX,wax2,d5x0,wax0]
        ·linarith only[h.pay.floor,cm,uv,high.w5,high.eq,h.q.hc,h.bi,h.q.hv.1,d1x1,ie,h.q.he.1,wax1,h.q.hX,wax2,d4x0,wax0]
    ·rcases splitGap53 h.q.hp (by decide) (170) with d1x0|d1x0
     ·rcases step53 p (1653) with d2x0|d2x0
      ·exfalso;linarith only[d0x3,h.q.hv.1,h.q.hv.2,d0x1,d2x0,high.eq,g0x0,h.q.he.2,d1x0,wax0]
      ·linarith only[av,d0x2,d1x0,h.q.ha,high.eq,h.q.hc,h.bi,hg,d2x0,h.q.hv.2,h.pay.pole.1,h.q.hv.1,wax1,h.q.hX,wax2,wax0]
     ·rcases step53 p (1679) with d2x0|d2x0
      ·linarith only[d0x3,ie,h.q.hv.1,d2x0,high.eq,g0x0,h.bi,d0x1,cm,d0x0,ut,wax1,h.q.hX,wax2,d1x0,wax0]
      ·linarith only[high.eq,h.q.he.1,h.q.hi,d1x0,h.q.hc,h.bi,cm,d2x0,ie,d0x0,ut,wax1,h.q.hX,wax2,d0x1,wax0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·linarith only[d0x3,cm,lm,h.q.hc,h.bi,h.q.he.2,d0x1,d1x0,d0x0,ut,wax1,h.q.hX,wax2,high.eq,wax0]
     ·exfalso;linarith only[h.q.hi,d0x2,high.w2,h.q.he.2,d1x0,d1x1]
    ·linarith only[d0x3,h.q.hv.1,h.q.he.1,high.eq,lm,h.q.hc,h.bi,d0x1,cm,d0x0,ut,wax1,h.q.hX,wax2,ie,wax0]
    ·linarith only[d0x3,h.q.he.1,cm,d0x1,high.eq,h.q.hc,h.bi,h.q.hv.1,lm,d0x0,ut,wax1,h.q.hX,wax2,ie,wax0]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exfalso;linarith only[d0x0,d1x0]
      ·linarith only[h.pay.floor,cm,h.q.he.1,ie,high.eq,h.q.hc,h.bi,h.q.hv.1,d1x1,high.w2,av,lm,h.q.hL,h.q.hX,y7,wax0]
     ·linarith only[d0x3,high.eq,h.q.hv.1,d0x1,h.q.he.1,h.q.hc,h.bi,cm,ie,d0x0,ut,h.q.hL,h.q.hX,y7,high.w2,wax0]
     ·linarith only[d0x3,h.q.hi,cm,high.w5,high.w2,h.q.hc,h.bi,ie,lm,d0x0,ut,h.q.hL,h.q.hX,y7,high.eq,wax0]
     ·linarith only[d0x3,h.q.hv.1,h.q.he.1,high.eq,lm,h.q.hc,h.bi,d0x1,cm,d0x0,ut,h.q.hL,h.q.hX,y7,ie,wax0]
     ·linarith only[d0x3,h.q.hv.1,cm,d0x1,h.q.he.1,h.q.hc,h.bi,high.eq,lm,d0x0,ut,h.q.hL,h.q.hX,y7,ie,wax0]
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exfalso;linarith only[d0x0,d1x0]
      ·linarith only[h.pay.floor,cm,h.q.he.1,ie,high.eq,h.q.hc,h.bi,h.q.hv.1,d1x1,high.w2,av,lm,h.q.hL,h.q.hX,wax1,ge8]
     ·linarith only[d0x3,high.eq,ie,d0x1,h.q.he.1,h.q.hc,h.bi,cm,h.q.hv.1,high.w2,av,ut,h.q.hL,h.q.hX,wax1,ge8]
     ·linarith only[d0x3,ie,cm,high.w5,h.q.hi,h.q.hc,h.bi,high.w2,lm,d0x0,ut,h.q.hL,h.q.hX,wax1,high.eq,ge8]
     ·linarith only[d0x3,lm,h.q.he.1,high.eq,d0x1,h.q.hc,h.bi,h.q.hv.1,cm,d0x0,ut,h.q.hL,h.q.hX,wax1,ie,ge8]
     ·linarith only[d0x3,h.q.hv.1,cm,d0x1,h.q.he.1,h.q.hc,h.bi,high.eq,lm,d0x0,ut,h.q.hL,h.q.hX,wax1,ie,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hi,high.eq,h.q.he.1,g0x1,h.q.ha,lm,h.bi,ie,h.pay.floor,h.pay.pos,av,ut,h.q.hL,h.q.hX,y,g0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hi,g0x1,h.q.he.1,h.q.ha,lm,high.eq,h.bi,ie,h.pay.floor,h.pay.pos,av,ut,h.q.hL,h.q.hX,y,g0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hi,high.eq,h.q.he.1,h.q.ha,g0x1,lm,h.bi,ie,h.pay.floor,h.pay.pos,av,ut,h.q.hL,h.q.hX,y,g0x0]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
