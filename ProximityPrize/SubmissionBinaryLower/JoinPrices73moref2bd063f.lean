import ProximityPrize.SubmissionBinaryLower.WidePrice73
import ProximityPrize.SubmissionBinaryLower.AlignPay73
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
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
theorem G512Pay73Mainx202a0n0:Rules53 .g 512 ⟨767061116796159753166884978858762376192,767061116796159753166884978858762376192,-5074422012891973206351012654388183629824,-72493064473079804611273789548431530256,2609704070919066407786780116742523345168,-2537211006445986603175506327194091814912,-162183637296003175207287000156858833168,0,95779944919382529220560647667468680677,-15959112464788040669449856064092603247104,122376021681153161628974655829283225600,182165449416802277739130844820161601536,-1390179875820469027086367707110522337463,0,145431345038978479748049061434757942592,88192232681353571641913000534601265793,63894215461475948344550189988096403937⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·linarith only[h.q.hi,erz,ezr,h.q.hc,z0x0,h.pay.pos,h.pay.pole.1,un,z0x1,z0x2,z0x3]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[h.so,hz.hw,az,d0x0,h.b0,h.q.hv.1,h.q.hv.2,h.q.he.1,z0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·rcases splitGap53 h.modT (by decide) (258) with d2x0|d2x0
     ·linarith only[h.q.hv.2,hz.hw,ezr,az,av,h.q.hc,erz,d1x1,h.q.hv.1,d2x0,h.q.hL,h.q.hX,z0x1,z0x0]
     ·linarith only[un,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hc,av,z0x0,erz,h.pay.floor,h.q.hL,h.q.hX,z0x1,ezr,d2x0]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·linarith only[d0x0,hz.hw,h.q.hv.2,az,h.q.hv.1,h.q.hc,d2x1,erz,ezr,av,h.q.hL,h.q.hX,z0x1,z0x0]
    ·linarith only[d0x0,h.limit,ez,h.q.hr,h.q.hv.2,h.q.hc,d1x1,d1x0,ut,h.q.hL,h.q.hX,z0x1,ezr,z0x0]
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exfalso;linarith only[d2x0,d1x0]
     ·exfalso;linarith only[d2x0,d1x1]
     ·linarith only[d1x3,ezr,h.q.hv.1,h.q.hv.2,h.q.hc,hz.hw,d1x2,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,d2x0,z0x0]
     ·linarith only[d2x0,erz,h.q.hv.2,h.q.hc,hz.hw,h.q.he.1,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.limit,z0x0]
     ·linarith only[d2x0,h.q.hr,h.q.hv.2,h.q.hc,ezr,h.limit,d2x1,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.q.he.1,z0x0]
     ·linarith only[d2x0,h.q.hv.2,ezr,h.q.hv.1,h.q.hc,d1x2,h.q.he.1,d1x0,ut,h.q.hL,h.q.hX,z0x1,erz,z0x0]
     ·linarith only[d2x0,h.q.hv.2,h.limit,h.q.hr,h.q.hc,h.q.he.1,erz,ezr,ut,h.q.hL,h.q.hX,z0x1,h.q.hv.1,z0x0]
     ·linarith only[d2x0,h.q.hv.2,h.limit,erz,h.q.hv.1,h.q.hc,h.q.he.1,h.pay.pole.1,h.q.hL,h.q.hX,z0x1,ezr,z0x0]
    ·rcases h.alignedZero73 d1x0 d1x1 with ⟨d2x0,alignedPay⟩|⟨⟨d2x0,d2x1⟩,alignedPay⟩|⟨d2x0,alignedPay⟩|⟨d2x0,alignedPay⟩|⟨d2x0,alignedPay⟩
     ·rcases alignedPay with d3x0|d3x0
      ·linarith only[d1x3,h.q.hr,h.q.he.1,h.q.hv.2,h.q.hc,ezr,d2x0,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,d3x0,z0x0]
      ·linarith only[d3x0,erz,h.q.he.1,h.q.hc,h.q.hv.2,h.limit,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.q.hv.1,z0x0]
     ·rcases alignedPay with d3x0|⟨d3x0,d3x1⟩
      ·linarith only[d1x3,d2x1,h.q.he.1,h.q.hr,h.q.hc,ezr,h.q.hv.2,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,d3x0,z0x0]
      ·linarith only[h.limit,d3x1,h.q.hr,h.q.hv.1,h.q.hc,h.q.hv.2,erz,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.q.he.1,z0x0]
     ·linarith only[d1x3,d2x0,erz,h.q.hc,d1x0,h.q.hv.2,h.q.he.1,h.q.hv.1,ut,h.q.hL,h.q.hX,z0x1,h.q.hr,z0x0]
     ·rcases alignedPay with d3x0|d3x0
      ·linarith only[d2x0,h.q.hr,h.q.he.1,h.q.hv.2,h.q.hc,ezr,d1x3,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,d3x0,z0x0]
      ·linarith only[d3x0,erz,h.q.hv.2,h.q.hc,h.q.hv.1,h.limit,h.q.he.1,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.q.hr,z0x0]
     ·rcases alignedPay with d3x0|d3x0
      ·linarith only[d2x0,h.q.hr,d1x3,h.q.he.1,h.q.hc,ezr,h.q.hv.2,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,d3x0,z0x0]
      ·linarith only[d3x0,erz,h.limit,h.q.he.1,h.q.hc,d1x0,h.q.hv.2,h.q.hv.1,ut,h.q.hL,h.q.hX,z0x1,h.q.hr,z0x0]
    ·linarith only[d1x3,h.q.hv.2,ez,h.q.hv.1,h.q.hc,erz,d1x2,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.q.hr,z0x0]
    ·rcases h.alignedZero73 d1x0 d1x1 with ⟨d2x0,alignedPay⟩|⟨⟨d2x0,d2x1⟩,alignedPay⟩|⟨d2x0,alignedPay⟩|⟨d2x0,alignedPay⟩|⟨d2x0,alignedPay⟩
     ·rcases alignedPay with d3x0|d3x0
      ·linarith only[d1x3,h.q.hr,h.q.he.1,h.q.hc,ezr,d2x0,h.q.hv.2,un,h.pay.pole.1,h.q.hL,h.q.hX,z0x1,d3x0,z0x0]
      ·linarith only[d3x0,h.q.he.1,erz,h.q.hc,h.q.hv.2,h.limit,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.q.hv.1,z0x0]
     ·rcases alignedPay with d3x0|⟨d3x0,d3x1⟩
      ·linarith only[d2x1,h.q.hv.2,d2x0,h.q.he.1,h.q.hc,h.q.hr,ezr,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,d3x0,z0x0]
      ·linarith only[d3x1,h.q.hv.2,d3x0,h.q.he.1,h.q.hc,h.q.hr,ezr,h.pay.pole.1,h.q.hv.1,h.q.hL,h.q.hX,z0x1,h.limit,z0x0]
     ·linarith only[d1x3,d2x0,h.q.he.1,h.q.hr,h.q.hc,erz,h.q.hv.2,hz.hw,d1x0,ut,h.q.hL,h.q.hX,z0x1,z0x0]
     ·rcases alignedPay with d3x0|d3x0
      ·linarith only[d2x0,h.q.hr,h.q.he.1,h.q.hv.2,h.q.hc,ezr,d1x3,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,d3x0,z0x0]
      ·linarith only[d3x0,h.q.hr,h.q.he.1,h.q.hv.2,h.q.hc,erz,h.limit,hz.hw,d1x0,ut,h.q.hL,h.q.hX,z0x1,z0x0]
     ·rcases alignedPay with d3x0|d3x0
      ·linarith only[d2x0,h.q.hr,d1x3,h.q.he.1,h.q.hc,ezr,h.q.hv.2,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,d3x0,z0x0]
      ·linarith only[d3x0,h.q.hr,h.limit,h.q.he.1,h.q.hc,erz,h.q.hv.2,hz.hw,d1x0,ut,h.q.hL,h.q.hX,z0x1,z0x0]
    ·rcases h.alignedZero73 d1x0 d1x1 with ⟨d2x0,alignedPay⟩|⟨⟨d2x0,d2x1⟩,alignedPay⟩|⟨d2x0,alignedPay⟩|⟨d2x0,alignedPay⟩|⟨d2x0,alignedPay⟩
     ·rcases alignedPay with d3x0|d3x0
      ·linarith only[d1x3,h.q.hr,h.q.he.1,h.q.hc,h.pay.pole.1,d2x0,ezr,un,h.q.hv.2,h.q.hL,h.q.hX,z0x1,d3x0,z0x0]
      ·linarith only[d3x0,h.q.he.1,erz,h.q.hc,h.q.hv.2,h.limit,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.q.hv.1,z0x0]
     ·rcases alignedPay with d3x0|⟨d3x0,d3x1⟩
      ·linarith only[d1x3,d2x1,h.q.he.1,h.q.hr,h.q.hc,ezr,h.q.hv.2,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,d3x0,z0x0]
      ·linarith only[d3x1,h.q.he.1,d3x0,h.q.hr,h.q.hc,ezr,h.q.hv.2,h.pay.pole.1,h.q.hv.1,h.q.hL,h.q.hX,z0x1,h.limit,z0x0]
     ·linarith only[d1x3,d2x0,hz.hw,h.q.hr,h.q.hc,erz,h.q.hv.2,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.q.he.1,z0x0]
     ·rcases alignedPay with d3x0|d3x0
      ·linarith only[d2x0,h.q.hv.2,h.q.he.1,h.q.hr,h.q.hc,ezr,d1x3,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,d3x0,z0x0]
      ·linarith only[d3x0,h.q.hv.2,hz.hw,h.q.hr,h.q.hc,erz,h.limit,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.q.he.1,z0x0]
     ·rcases alignedPay with d3x0|d3x0
      ·linarith only[d2x0,h.q.he.1,d1x3,h.q.hr,h.q.hc,ezr,h.q.hv.2,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,d3x0,z0x0]
      ·linarith only[d3x0,hz.hw,h.limit,h.q.hr,h.q.hc,erz,h.q.hv.2,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.q.he.1,z0x0]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[h.so,hz.hw,az,d0x0,h.b0,h.q.hv.1,h.q.hv.2,h.q.he.1,z0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·linarith only[h.pay.floor,hz.hw,h.q.hr,ezr,av,h.q.hc,erz,d1x1,h.q.hv.1,h.q.hv.2,h.q.hL,h.q.hX,z0x1,z0x0]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·linarith only[d1x1,hz.hw,ez,az,h.q.hr,h.q.hc,h.q.hv.1,h.q.hv.2,d0x0,h.q.hL,h.q.hX,z0x1,ezr,z0x0]
    ·linarith only[d0x0,h.limit,ez,h.q.hr,h.q.hv.2,h.q.hc,d1x1,d1x0,ut,h.q.hL,h.q.hX,z0x1,ezr,z0x0]
    ·linarith only[d1x3,erz,h.q.hv.1,h.q.hv.2,h.q.hc,hz.hw,h.limit,d1x0,ut,h.q.hL,h.q.hX,z0x1,z0x0]
    ·linarith only[d1x3,ezr,ez,d0x0,h.q.hc,h.q.hv.1,h.q.hv.2,h.pay.pole.1,h.q.hr,h.q.hL,h.q.hX,z0x1,h.limit,z0x0]
    ·linarith only[d1x3,h.q.hv.2,ez,h.q.hv.1,h.q.hc,erz,d1x2,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.q.hr,z0x0]
    ·linarith only[d1x3,d0x0,ez,h.q.hv.1,h.q.hc,ezr,h.q.hv.2,h.q.hr,ut,h.q.hL,h.q.hX,z0x1,h.limit,z0x0]
    ·linarith only[d1x3,d0x0,ez,h.q.hv.1,h.q.hc,ezr,h.q.hv.2,h.q.hr,ut,h.q.hL,h.q.hX,z0x1,h.limit,z0x0]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[h.so,hz.hw,az,d0x0,h.b0,h.q.hv.1,h.q.hv.2,h.q.he.1,z0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·linarith only[h.pay.floor,hz.hw,h.q.hr,ezr,av,h.q.hc,erz,d1x1,h.q.hv.1,h.q.hv.2,h.q.hL,h.q.hX,z0x1,z0x0]
   ·linarith only[d0x0,h.q.hr,ez,az,hz.hw,h.q.hc,h.q.hv.1,h.q.hv.2,ut,h.q.hL,h.q.hX,z0x1,ezr,z0x0]
  ·linarith only[ez,kwz,h.q.hv.2,h.q.hc,h.q.hi,kz,h.pay.pos,uv,ut,h.q.hL,h.q.hX,z0x1,z0x0]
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
       ·linarith only[cm,h.pay.floor,h.q.he.2,h.q.hK,h.q.hv.2,d1x0,av,h.q.hv.1,d3x0,uk,ut,h.q.hL,h.q.hX,z0x1,d4x0]
       ·linarith only[h.q.hv.1,d1x0,h.q.he.2,h.q.hK,h.pay.floor,h.q.hc,av,h.q.hv.2,d4x0,d0x0,ut,h.q.hL,h.q.hX,z0x1,hg]
     ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
      ·rcases step53 w (-5126) with d4x0|d4x0
       ·rcases step53 p (20433) with d5x0|d5x0
        ·rcases splitMultiple53 hb0 (by decide) (-49) with d6x0|d6x0
         ·linarith only[d5x0,h.q.hv.2,h.q.hK,uk,h.q.he.2,d3x0,h.q.hv.1,h.pay.floor,cm,av,ut,h.q.hL,h.q.hX,z0x1,d6x0]
         ·exfalso;linarith only[h.q.hv.1,lf,ut,h.q.hv.2,d6x0,d4x0,d0x0,d5x0]
        ·rcases splitMultiple53 hb0 (by decide) (-49) with d6x0|d6x0
         ·linarith only[lf,h.q.hv.1,d0x0,h.q.he.2,ie,d3x0,cm,uk,ut,h.q.hL,h.q.hX,z0x1,d6x0]
         ·linarith only[h.q.hv.1,d1x0,h.q.he.2,lf,ut,h.q.hv.2,h.q.hc,d6x0,hg,d4x0,d0x0,h.q.hL,h.q.hX,z0x1]
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·rcases splitMultiple53 hb0 (by decide) (-49) with d6x0|d6x0
         ·linarith only[d2x0,h.q.hv.2,h.q.he.2,h.q.hK,d5x0,d3x0,d4x0,cm,uk,ut,h.q.hL,h.q.hX,z0x1,d6x0]
         ·linarith only[h.q.hK,d1x0,h.q.he.2,d6x0,d5x0,h.q.hc,h.q.hv.2,hg,d0x0,ut,h.q.hL,h.q.hX,z0x1,d2x0]
        ·linarith only[d5x1,d1x0,h.q.he.2,d0x0,h.pay.floor,h.q.hc,d5x0,h.q.hv.2,hg,uk,ut,h.q.hL,h.q.hX,z0x1,lf]
      ·linarith only[h.q.hv.1,d3x1,h.q.he.2,h.q.hK,h.q.hv.2,d1x0,h.pay.floor,av,d3x0,d0x0,ut,h.q.hL,h.q.hX,z0x1,lf]
      ·linarith only[h.q.hv.1,d3x1,h.q.he.2,h.q.hK,h.q.hv.2,d1x0,h.pay.floor,av,d3x0,d0x0,ut,h.q.hL,h.q.hX,z0x1,lf]
      ·linarith only[h.q.hv.1,h.q.he.2,h.q.hK,h.q.hv.2,d3x1,d1x0,h.pay.floor,av,d3x0,d0x0,ut,h.q.hL,h.q.hX,z0x1,lf]
    ·linarith only[z0x0,d1x0,h.q.he.2,h.so,h.q.hi,h.q.hc,h.b0,h.q.hv.2,av,h.pay.pos,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,hg]
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.q.he.2,d1x0,d0x2,uk,h.q.hv.1,h.pay.floor,h.q.hc,av,h.q.hv.2,h.pay.pos,h.q.ha,h.q.hL,h.q.hX,z0x1,hg]
    ·linarith only[h.q.he.2,d1x0,h.so,z0x0,d0x1,d0x0,h.q.hc,h.b0,av,h.q.hv.2,h.pay.pos,un,h.q.hL,h.q.hX,z0x1,hg]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.so,z0x0,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,d0x0,h.pay.pos,uv,ut,h.q.hL,h.q.hX,z0x1,hg]
   ·linarith only[h.so,z0x0,h.q.he.2,h.q.hv.2,h.q.hi,h.q.hc,h.b0,av,d0x0,h.pay.pos,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,hg]
  ·linarith only[h.pay.pos,h.so,ie,h.q.he.2,her,gr,h.b0,cm,h.q.hi,uv,ut,h.q.hL,h.q.hX,z0x2,z0x0]
  ·linarith only[hw,h.pay.floor,ie,h.q.he.2,h.q.hi,her,gr,ut,cm,uv,av,h.q.hL,h.q.hX,z0x2,z0x0]
  ·linarith only[hw,h.pay.floor,ie,h.q.he.2,h.q.hi,her,gr,uv,cm,av,ut,h.q.hL,h.q.hX,z0x1,z0x0]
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
    ·linarith only[hk,h.q.hv.2,h.so,h.q.hi,d0x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pos,h.pay.pole.1,un,wax0,hX,wax1,lmu,hg]
    ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d0x0,h.q.hc,h.b0,h.q.he.2,h.pay.pos,uv,ut,wax0,hX,wax1,lmu,hg]
   ·rcases nu with d0x0|d0x0
    ·linarith only[hk,h.q.hv.2,h.so,h.q.hi,d0x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pos,h.pay.pole.1,un,wax3,wax0,hg,xmu,wax1]
    ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d0x0,h.q.hc,h.b0,h.q.he.2,h.pay.pos,uv,ut,wax3,wax0,hg,xmu,wax1]
   ·rcases nu with d0x0|d0x0
    ·linarith only[hk,h.q.hv.2,h.so,h.q.hi,wax0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pos,h.pay.pole.1,un,hg,d0x0,xmu,lmu,wax3]
    ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,wax0,h.q.hc,h.b0,h.q.he.2,h.pay.pos,uv,ut,hg,d0x0,xmu,lmu,wax3]
   ·rcases nu with d0x0|d0x0
    ·linarith only[hk,h.q.hv.2,h.so,h.q.hi,d0x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pos,h.pay.pole.1,un,rv,hg,xmu,lmu,wax2]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases nearDiv53 nuq with d2x0|⟨d2x0,d2x1⟩
      ·linarith only[h.so,hk,h.q.hv.2,d1x0,d0x0,g0x0,h.b0,h.q.he.2,h.pay.pos,ut,wax1,cm,wax0,d2x0,um,wax2]
      ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
       ·rcases step53 k (0) with d4x0|d4x0
        ·linarith only[h.so,re,d4x0,d1x0,hk,g0x0,h.b0,h.q.he.2,h.pay.pos,d3x0,ut,wax1,cm,wax0,wax2]
        ·linarith only[hk,re,d1x0,h.q.he.2,g0x0,d3x0,h.pay.pos,ue,ut,wax1,cm,wax0,d4x0,wax2]
       ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
        ·linarith only[h.so,re,h.q.he.2,d1x0,hk,g0x0,h.b0,d4x0,h.pay.pos,ue,wax1,cm,wax0,d3x0,wax2]
        ·rcases step53 T (7) with d5x0|d5x0
         ·rcases splitGap53 h.modT (by decide) (1) with d6x0|d6x0
          ·linarith only[d4x0,h.q.he.2,d4x4,d6x0,g0x0,uv,h.q.hv.2,d3x1,wax1,cm,wax0,d4x2,hk,wax2]
          ·exfalso;linarith only[d5x0,d4x0,d6x0]
         ·rcases splitGap53 h.modT (by decide) (1) with d6x0|d6x0
          ·exfalso;linarith only[d6x0,um,d5x0]
          ·linarith only[d4x0,h.q.he.2,d4x3,g0x0,uv,h.q.hv.2,h.pay.pos,d6x0,wax1,cm,wax0,uk,hk,wax2]
     ·have vr:=hv d1x0
      rcases nearDiv53 nuq with d2x0|⟨d2x0,d2x1⟩
      ·linarith only[h.so,hk,h.q.hv.2,d0x0,g0x0,h.b0,h.q.hi,h.q.he.2,h.pay.pos,uv,ut,wax1,cm,wax0,d2x0,wax2]
      ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
       ·exfalso;linarith only[vr,h.q.he.2,d3x0]
       ·rcases step53 k (2) with d4x0|d4x0
        ·exfalso;linarith only[d1x3,d3x0,d4x0,h.q.hi,d1x0,ie,hk]
        ·linarith only[d3x0,h.q.he.2,ut,g0x0,hk,d1x0,h.pay.pos,uv,h.q.hi,wax1,cm,wax0,d4x0,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[hk,h.q.hv.2,h.so,h.q.hi,d0x0,av,h.b0,h.q.he.2,cm,h.pay.pos,h.pay.pole.1,un,y,hX,xmu,lmu,g0x0]
   ·linarith only[h.so,hk,h.q.hv.2,d0x0,h.q.he.2,h.b0,cm,h.pay.pos,uv,ut,y,rv,xmu,lmu,ue,g0x0]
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
   ·linarith only[hw,av,un,h.pay.pole.1,la,h.q.he.2,h.q.hc,h.b0,h.q.hv.2,hg,high.eq,h.pay.pos,wax1,h.q.hX,wax2,wax0]
   ·rcases splitGap53 h.q.hp (by decide) (230) with d0x0|d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (229) with d2x0|d2x0
      ·exfalso;linarith only[d2x0,high.eq,h.q.he.2,h.q.hv.1,h.q.ha,h.so,h.b0,hg,h.q.hv.2,wax0]
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·linarith only[h.q.he.2,high.eq,h.pay.pos,d3x0,wax0,g0x0,h.b0,d1x0,cm,la,av,ut,h.q.hL,h.q.hX,wax1,d2x0]
       ·exfalso;linarith only[d0x0,h.so,high.eq,d3x2,wax0,h.b0,h.q.hv.1,hg,h.q.hv.2,h.q.he.2]
     ·exfalso;linarith only[high.eq,d0x0,d1x1,d1x3,h.q.he.2,hg,wax0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·linarith only[d0x0,cm,h.q.he.2,h.q.hi,wax0,g0x0,h.b0,d1x0,h.pay.pos,h.so,ut,h.q.hL,h.q.hX,wax1,um]
     ·linarith only[d1x0,high.eq,h.q.hi,h.q.he.2,wax0,g0x0,d0x0,h.pay.pos,uv,ut,h.q.hL,h.q.hX,wax1,d1x1,cm]
   ·linarith only[h.b0,high.eq,h.so,h.q.hv.2,h.q.hi,h.q.hc,h.q.he.2,h.pay.pos,hg,av,h.pay.pole.1,un,wax1,wax2,wax3,wax0]
   ·rcases splitGap53 h.q.hp (by decide) (179) with d0x0|d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (178) with d2x0|d2x0
      ·exfalso;linarith only[h.q.hv.2,h.q.hv.1,h.so,h.q.he.2,h.q.ha,high.eq,h.b0,hg,d2x0,wax0]
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·linarith only[cm,h.q.he.2,d3x0,d1x0,g0x0,d2x0,h.q.hi,h.b0,h.pay.pos,h.so,ut,h.q.hL,wax1,wax2,wax0]
       ·exfalso;linarith only[h.b0,high.eq,h.so,hg,d3x2,h.q.hv.2,d0x0,h.q.hv.1,h.q.he.2,wax0]
     ·exfalso;linarith only[d1x1,high.eq,d1x3,h.q.he.2,hg,d0x0,wax0]
    ·linarith only[h.so,h.q.hv.2,h.q.he.2,g0x0,d0x0,cm,h.b0,h.q.hi,uv,ut,h.q.hL,wax1,wax2,h.pay.pos,wax0]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exfalso;linarith only[d0x0,d1x0]
     ·rcases splitGap53 h.modT (by decide) (174) with d2x0|d2x0
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·linarith only[h.pay.floor,cm,av,d3x0,high.eq,g0x0,d2x0,d1x1,h.q.he.2,lm,wax1,h.q.hX,wax2,h.q.hv.2,wax0]
       ·exfalso;linarith only[d0x0,d3x4]
      ·linarith only[high.eq,h.q.hv.2,h.q.hv.1,cm,h.q.ha,g0x0,h.q.he.2,lm,d2x0,av,h.pay.floor,wax1,h.q.hX,wax2,wax0]
    ·rcases step53 p (1653) with d1x0|d1x0
     ·linarith only[d0x3,d0x2,h.q.hv.2,h.q.hv.1,high.eq,g0x0,cm,h.q.he.2,d0x0,ut,wax1,h.q.hX,wax2,d1x0,wax0]
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·linarith only[h.q.hv.2,av,d0x2,d2x0,high.eq,h.q.hc,hg,d1x0,h.q.he.2,h.pay.pole.1,un,wax1,h.q.hX,wax2,wax0]
      ·linarith only[d0x3,d2x0,cm,high.eq,high.w2,h.q.hv.2,g0x0,h.q.he.2,uv,ut,wax1,h.q.hX,wax2,d2x1,wax0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·linarith only[d0x3,cm,lm,g0x0,h.q.he.2,d0x1,d1x0,d0x0,ut,wax1,h.q.hX,wax2,high.eq,wax0]
     ·exfalso;linarith only[h.q.hi,d0x2,high.w2,h.q.he.2,d1x0,d1x1]
    ·linarith only[d0x3,h.q.hv.1,h.q.he.2,high.eq,lm,g0x0,d0x1,cm,d0x0,ut,wax1,h.q.hX,wax2,ie,wax0]
    ·linarith only[d0x3,h.q.he.2,cm,d0x1,high.eq,g0x0,h.q.hv.1,lm,d0x0,ut,wax1,h.q.hX,wax2,ie,wax0]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exfalso;linarith only[d0x0,d1x0]
      ·linarith only[h.pay.floor,cm,av,h.q.he.2,high.eq,g0x0,h.q.hv.2,d1x1,high.w2,h.q.hv.1,lm,h.q.hL,h.q.hX,y7,wax0]
     ·linarith only[d0x3,high.eq,h.q.hv.2,h.q.hv.1,d0x2,g0x0,cm,h.q.he.2,d0x0,ut,h.q.hL,h.q.hX,y7,high.w2,wax0]
     ·linarith only[d0x3,h.q.hv.2,cm,high.w5,high.w2,g0x0,h.q.he.2,d0x0,lm,ut,h.q.hL,h.q.hX,y7,high.eq,wax0]
     ·linarith only[d0x3,h.q.hv.1,h.q.he.2,high.eq,lm,g0x0,d0x1,cm,d0x0,ut,h.q.hL,h.q.hX,y7,ie,wax0]
     ·linarith only[d0x3,h.q.hv.1,cm,d0x1,h.q.he.2,g0x0,high.eq,lm,d0x0,ut,h.q.hL,h.q.hX,y7,ie,wax0]
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exfalso;linarith only[d0x0,d1x0]
      ·linarith only[h.pay.floor,cm,av,h.q.he.2,high.eq,g0x0,h.q.hv.2,d1x1,high.w2,h.q.hv.1,lm,h.q.hL,h.q.hX,wax1,ge8]
     ·linarith only[d0x3,high.eq,h.q.hv.2,d0x1,h.q.ha,d0x2,g0x0,cm,h.q.he.2,av,ut,h.q.hL,h.q.hX,wax1,ge8]
     ·linarith only[d0x3,h.q.he.2,cm,high.w5,h.q.hv.2,g0x0,high.w2,d0x0,lm,ut,h.q.hL,h.q.hX,wax1,high.eq,ge8]
     ·linarith only[d0x3,lm,h.q.he.2,high.eq,d0x1,g0x0,h.q.hv.1,cm,d0x0,ut,h.q.hL,h.q.hX,wax1,ie,ge8]
     ·linarith only[d0x3,h.q.hv.1,cm,d0x1,h.q.he.2,g0x0,high.eq,lm,d0x0,ut,h.q.hL,h.q.hX,wax1,ie,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[av,high.eq,h.q.hv.2,g0x1,h.q.hi,d0x0,h.b0,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,un,h.q.hL,h.q.hX,y,g0x0]
   ·linarith only[h.so,h.q.hi,av,g0x1,high.eq,h.q.hv.2,h.b0,h.pay.pos,g0x0,h.q.he.2,h.pay.pole.1,un,d0x1,h.q.hX,y,d0x0]
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·rcases splitGap53 h.q.hp (by decide) (340) with d3x0|d3x0
      ·exfalso;linarith only[h.q.ha,h.q.hv.2,h.q.hv.1,lm,g0x0,h.q.he.2,d3x0]
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
        ·rcases step53 T (355) with d6x0|d6x0
         ·linarith only[h.q.hv.2,g0x1,high.eq,d4x0,g0x0,lm,d2x1,d3x0,h.q.he.2,d5x0,h.q.hL,h.q.hX,y,d6x0,d0x0]
         ·linarith only[g0x0,g0x1,d4x0,ie,d6x0,d3x0,d0x0,d5x0,h.pay.floor,high.eq,h.q.hL,h.q.hX,y,h.q.he.2,lm]
        ·rcases splitGap53 h.q.hp (by decide) (341) with d6x0|d6x0
         ·exfalso;linarith only[h.q.hv.2,d5x2,g0x0,d6x0,lm,h.q.he.2,h.q.hv.1]
         ·linarith only[h.pay.floor,g0x1,high.eq,h.q.hv.2,g0x0,high.w5,d2x1,h.q.he.2,d4x0,um,h.q.hL,h.q.hX,y,d6x0,d0x0]
       ·exfalso;linarith only[d4x4,d1x0]
    ·rcases splitGap53 h.q.hp (by decide) (340) with d2x0|d2x0
     ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,lm,g0x0,h.q.he.2,d2x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 p (798) with d4x0|d4x0
       ·linarith only[d1x3,h.q.he.2,h.q.hv.2,g0x1,high.eq,d1x2,h.q.hv.1,g0x0,d1x0,ut,h.q.hL,h.q.hX,y,d4x0,d0x0]
       ·rcases step53 k (725) with d5x0|d5x0
        ·linarith only[h.q.he.2,high.eq,d3x0,g0x1,d4x0,d5x0,g0x0,d1x2,d2x0,d1x0,ut,h.q.hL,h.q.hX,y,d0x0]
        ·linarith only[d1x3,high.eq,h.q.hv.2,g0x1,h.q.ha,d3x0,d5x0,h.q.he.2,g0x0,d1x0,ut,h.q.hL,h.q.hX,y,d2x0]
      ·linarith only[d1x3,h.q.he.2,high.w2,g0x1,high.eq,d3x0,h.q.hv.2,g0x0,uv,ut,h.q.hL,h.q.hX,y,d3x1,d0x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·linarith only[d1x3,g0x1,g0x0,lm,h.q.he.2,d1x1,d2x0,d1x0,ut,h.q.hL,h.q.hX,y,high.eq,d0x0]
     ·exfalso;linarith only[d1x2,h.q.hi,high.w2,h.q.he.2,d2x0,d2x1]
    ·linarith only[d1x3,h.q.hv.1,h.q.he.2,high.eq,lm,d1x1,g0x1,g0x0,d1x0,ut,h.q.hL,h.q.hX,y,ie,d0x0]
    ·linarith only[d1x3,g0x1,g0x0,d1x1,high.eq,h.q.he.2,h.q.hv.1,lm,d1x0,ut,h.q.hL,h.q.hX,y,ie,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[av,g0x1,h.q.hv.2,d0x0,h.q.hi,high.eq,h.b0,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,un,h.q.hL,h.q.hX,y,g0x0]
   ·linarith only[h.pay.pos,g0x1,h.q.hi,av,h.q.hv.2,high.eq,high.w2,h.q.he.2,g0x0,h.pay.pole.1,ut,d0x1,d0x2,y,d0x0]
   ·linarith only[d0x0,g0x0,h.q.hv.1,h.q.hv.2,h.q.he.2,high.eq,h.pay.floor,av,cm,high.w2,lm,ut,h.q.hL,h.q.hX,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[av,high.eq,h.q.hv.2,high.w2,g0x1,h.q.hi,h.q.he.2,h.pay.floor,h.pay.pos,h.pay.pole.1,ut,h.q.hL,h.q.hX,y,g0x0]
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
theorem G64Pay73auxx426a0n1SB:MixRules62 .aux 64 ⟨351421925962677513622203242999396598848,351421925962677513622203242999396598848,-504995637974850924960315395794441008448,85536851493377993244059939293229243468,228438679035900041090188639170128064692,-313975530529278034334248578463357308160,10051822236107772325841085279683152332,0,102336495606992044503218396440750646621,552466031801285847750278302913168525184,8443098114895627523117787107796363392,12297555949956674870628081222225137984,-204026596065463531211889619968017545830,52998871417132332735975898406987618316,11823989496632938320438924557281956357,0,2692606615122327343354908413491186068⟩ 8833145236188722122662649734497936386:=by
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
   ·linarith only[z0x0,re,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,h.pay.pole.1,un,h.cz,z0x1,z0x3,d0x3]
   ·linarith only[z0x0,re,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,h.pay.pole.1,un,z0x1,z0x3,d0x4,d0x3]
  ·have mixZ:=pickZero73_1 (by decide) z0x0 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.fix with d1x0|⟨d1x0,d1x1,d1x2⟩
    ·rcases h.noGPay with d2x0|⟨d2x0,d2x1⟩|d2x0
     ·linarith only[h.q.hv.1,ez,az,hz.hw,h.q.hc,d2x0,h.q.hv.2,h.pay.pos,d1x0,ut,h.cz,h.q.hL,z0x1,d0x1,z0x0]
     ·exfalso;linarith only[d2x0,d1x0]
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·exfalso;linarith only[d3x0,d1x0]
      ·linarith only[d2x0,h.limit,ez,ezr,h.q.hv.2,h.q.hc,d3x1,h.pay.pole.1,un,h.cz,h.q.hL,z0x1,d0x1,h.q.hi,z0x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d1x0]
       ·exfalso;linarith only[d4x0,d3x1]
       ·linarith only[d3x3,ezr,h.q.he.1,erz,h.q.hc,hz.hw,h.q.hi,h.pay.pole.1,un,h.cz,h.q.hL,z0x1,d0x1,d4x0,z0x0]
       ·linarith only[d4x0,erz,h.q.hv.2,h.q.hc,hz.hw,h.q.hr,h.q.he.1,d1x0,ut,h.cz,h.q.hL,z0x1,d0x1,h.limit,z0x0]
       ·linarith only[d4x0,h.pay.pole.1,erz,h.q.hc,h.q.hr,h.limit,d4x1,ezr,un,h.cz,h.q.hL,z0x1,d0x1,h.q.he.1,z0x0]
       ·linarith only[d4x0,d1x0,h.q.hv.1,ezr,d3x2,h.q.hc,erz,h.q.he.1,ut,h.cz,h.q.hL,z0x1,d0x1,h.q.hv.2,z0x0]
       ·linarith only[d4x0,h.q.hv.2,h.pay.pole.1,h.q.hc,h.q.he.1,erz,h.q.hv.1,ezr,un,h.cz,h.q.hL,z0x1,d0x1,h.limit,z0x0]
       ·linarith only[d4x0,h.q.hv.2,h.limit,erz,h.q.hv.1,h.q.hc,h.q.he.1,h.pay.pole.1,h.q.hr,h.cz,h.q.hL,z0x1,d0x1,ezr,z0x0]
      ·rcases h.alignedZero73 d3x0 d3x1 with ⟨d4x0,alignedPay⟩|⟨⟨d4x0,d4x1⟩,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[h.q.hi,h.q.hr,h.q.he.1,erz,h.q.hc,ezr,d4x0,h.pay.pole.1,h.q.hv.1,h.cz,h.q.hL,z0x1,d0x1,d5x0,z0x0]
        ·linarith only[d5x0,erz,h.q.hr,ez,h.q.hc,h.q.hv.1,h.limit,d1x0,ut,h.cz,h.q.hL,z0x1,d0x1,h.q.he.1,z0x0]
       ·rcases alignedPay with d5x0|⟨d5x0,d5x1⟩
        ·linarith only[h.q.hi,d4x1,h.q.he.1,h.q.hr,h.q.hc,ezr,erz,h.pay.pole.1,h.q.hv.1,h.cz,h.q.hL,z0x1,d0x1,d5x0,z0x0]
        ·linarith only[h.limit,d5x1,h.q.hr,h.q.he.1,h.q.hc,ezr,erz,d1x0,ut,h.cz,h.q.hL,z0x1,d0x1,ez,z0x0]
       ·linarith only[d3x3,d4x0,h.q.he.1,h.q.hi,h.q.hc,d1x0,erz,ezr,ut,h.cz,h.q.hL,z0x1,d0x1,h.q.hr,z0x0]
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[d4x0,h.q.hr,h.q.he.1,erz,h.q.hc,ezr,h.q.hi,h.pay.pole.1,h.q.hv.1,h.cz,h.q.hL,z0x1,d0x1,d5x0,z0x0]
        ·linarith only[d5x0,erz,h.q.hv.2,h.q.hc,h.q.hv.1,h.limit,h.q.he.1,ezr,ut,h.cz,h.q.hL,z0x1,d0x1,h.q.hr,z0x0]
       ·linarith only[d4x0,erz,h.limit,h.q.he.1,h.q.hc,d1x0,h.q.hv.2,ezr,ut,h.cz,h.q.hL,z0x1,d0x1,h.q.hr,z0x0]
      ·linarith only[d3x3,d1x0,ez,ezr,d3x2,h.q.hc,erz,h.q.hv.1,ut,h.cz,h.q.hL,z0x1,d0x1,h.q.he.1,z0x0]
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases h.neg hz with d5x0|⟨d5x0,d5x1⟩
        ·rcases h.alignedZero73 d3x0 d3x1 with ⟨d6x0,alignedPay⟩|⟨⟨d6x0,d6x1⟩,alignedPay⟩|⟨d6x0,alignedPay⟩|⟨d6x0,alignedPay⟩|⟨d6x0,alignedPay⟩
         ·rcases alignedPay with d7x0|d7x0
          ·linarith only[h.q.hi,hz.hw,ut,h.q.he.1,h.q.hc,d6x0,h.q.hr,d1x0,erz,h.cz,h.q.hL,z0x1,d0x1,d7x0,z0x0]
          ·linarith only[h.limit,d7x0,h.q.hv.1,h.q.hr,h.q.hc,h.q.he.1,h.q.hv.2,d1x0,ut,h.cz,h.q.hL,z0x1,d0x1,erz,z0x0]
         ·rcases alignedPay with d7x0|⟨d7x0,d7x1⟩
          ·linarith only[d6x1,h.q.hr,h.q.hi,h.q.he.1,h.q.hc,ezr,erz,h.pay.pole.1,h.q.hv.1,h.cz,h.q.hL,z0x1,d0x1,d7x0,z0x0]
          ·linarith only[d7x1,h.limit,h.q.hr,h.q.he.1,h.q.hc,ezr,erz,h.pay.pole.1,h.q.hv.1,h.cz,h.q.hL,z0x1,d0x1,h.q.hv.2,z0x0]
         ·linarith only[d3x3,d6x0,h.q.he.1,ezr,h.q.hc,erz,h.q.hr,d1x0,ut,h.cz,h.q.hL,z0x1,d0x1,h.q.hv.2,z0x0]
         ·rcases alignedPay with d7x0|d7x0
          ·linarith only[d6x0,h.q.hr,h.q.he.1,erz,h.q.hc,ezr,h.q.hi,h.pay.pole.1,h.q.hv.1,h.cz,h.q.hL,z0x1,d0x1,d7x0,z0x0]
          ·linarith only[d7x0,ezr,h.q.he.1,h.q.hr,h.q.hc,erz,h.limit,d1x0,ut,h.cz,h.q.hL,z0x1,d0x1,h.q.hv.2,z0x0]
         ·linarith only[d6x0,ezr,h.q.he.1,h.q.hr,h.q.hc,erz,h.limit,d1x0,ut,h.cz,h.q.hL,z0x1,d0x1,h.q.hv.2,z0x0]
        ·rcases h.zero67 with d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·exfalso;linarith only[d1x0,d6x0]
         ·exfalso;linarith only[d6x0,d3x1]
         ·linarith only[h.limit,d1x0,h.q.hi,re,ut,h.q.hc,d4x0,d6x0,h.q.hr,d5x0,h.cz,h.q.hL,z0x1,d0x1,z0x0]
         ·linarith only[re,d6x1,h.q.he.1,h.limit,h.q.hc,d5x0,h.q.hi,d4x0,ur,ut,h.cz,h.q.hL,z0x1,d0x1,z0x0]
         ·linarith only[h.q.hr,d6x0,re,d5x0,h.q.hc,av,h.q.hi,d4x0,h.pay.pole.1,un,h.cz,h.q.hL,z0x1,d0x1,z0x0]
         ·linarith only[d6x0,h.q.he.1,h.q.hi,d5x0,h.q.hc,h.limit,re,d4x0,ur,ut,h.cz,h.q.hL,z0x1,d0x1,z0x0]
         ·linarith only[d6x0,h.q.he.1,h.q.hi,d5x0,h.q.hc,h.limit,re,d4x0,ur,ut,h.cz,h.q.hL,z0x1,d0x1,z0x0]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        linarith only[d3x3,d2x0,ez,av,h.q.hc,h.q.hi,vr,uv,ut,h.cz,h.q.hL,z0x1,d0x1,d4x1,z0x0]
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases h.alignedZero73 d3x0 d3x1 with ⟨d5x0,alignedPay⟩|⟨⟨d5x0,d5x1⟩,alignedPay⟩|⟨d5x0,alignedPay⟩|⟨d5x0,alignedPay⟩|⟨d5x0,alignedPay⟩
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[h.q.hi,erz,ut,h.q.hr,h.q.hc,d5x0,hz.hw,d1x0,h.q.he.1,h.cz,h.q.hL,z0x1,d0x1,d6x0,z0x0]
         ·linarith only[h.limit,d6x0,h.q.hv.1,h.q.hr,h.q.hc,h.q.he.1,h.q.hv.2,d1x0,ut,h.cz,h.q.hL,z0x1,d0x1,erz,z0x0]
        ·rcases alignedPay with d6x0|⟨d6x0,d6x1⟩
         ·linarith only[h.q.hi,d5x1,h.q.hr,h.q.he.1,h.q.hc,ezr,erz,h.pay.pole.1,h.q.hv.1,h.cz,h.q.hL,z0x1,d0x1,d6x0,z0x0]
         ·linarith only[d6x1,h.limit,h.q.hr,h.q.he.1,h.q.hc,ezr,erz,h.pay.pole.1,h.q.hv.1,h.cz,h.q.hL,z0x1,d0x1,h.q.hv.2,z0x0]
        ·linarith only[d3x3,d5x0,h.q.he.1,ezr,h.q.hc,erz,h.q.hr,d1x0,ut,h.cz,h.q.hL,z0x1,d0x1,h.q.hv.2,z0x0]
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[d5x0,erz,h.q.he.1,h.q.hr,h.q.hc,ezr,h.q.hi,h.pay.pole.1,h.q.hv.1,h.cz,h.q.hL,z0x1,d0x1,d6x0,z0x0]
         ·linarith only[d6x0,h.q.hr,re,d4x0,h.q.hc,erz,h.limit,d1x0,ut,h.cz,h.q.hL,z0x1,d0x1,h.q.hv.2,z0x0]
        ·linarith only[d5x0,h.q.hr,h.q.hv.2,ezr,h.q.hc,erz,h.limit,d1x0,ut,h.cz,h.q.hL,z0x1,d0x1,h.q.he.1,z0x0]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        linarith only[d3x3,d2x0,ez,av,h.q.hc,h.q.hi,vr,uv,ut,h.cz,h.q.hL,z0x1,d0x1,d4x1,z0x0]
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·linarith only[h.pay.floor,h.q.hv.1,ezr,ur,h.q.hc,erz,d2x1,av,hz.hw,h.cz,h.q.hL,z0x1,d0x1,h.q.hr,z0x0]
   ·linarith only[d0x1,hz.hw,ez,az,h.pay.floor,h.q.hc,erz,h.q.hv.2,h.q.hr,ezr,rb,h.q.hL,z0x1,d0x2,z0x0]
  ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1⟩
   ·rcases h.fix with d1x0|⟨d1x0,d1x1,d1x2⟩
    ·linarith only[rb,hz.hw,ez,h.q.hc,erz,h.q.hv.2,h.q.hr,d1x0,ut,h.cz,h.q.hL,z0x1,d0x1,z0x0]
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·linarith only[h.pay.floor,hz.hw,h.q.hr,ur,ezr,h.q.hc,erz,d2x1,h.q.hv.1,av,h.cz,h.q.hL,z0x1,d0x1,z0x0]
  ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1⟩
   ·linarith only[rb,hz.hw,ez,az,h.pay.floor,h.q.hc,erz,h.q.hv.2,h.q.hr,ezr,h.cz,h.q.hL,z0x1,d0x1,z0x0]
  ·have mixZ:=pickZero73_4 (by decide) z0x0 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.fix with d2x0|⟨d2x0,d2x1,d2x2⟩
     ·rcases splitGap53 h.q.hp (by decide) (7) with d3x0|d3x0
      ·exfalso;linarith only[kwz,d3x0,h.q.hv.1,ez,z0x0]
      ·linarith only[d2x0,d3x0,d1x0,h.q.hc,h.b0,h.so,h.q.hi,h.pay.pos,ut,h.cz,h.q.hL,z0x1,d0x2,h.q.he.2,d0x0]
     ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
      ·exfalso;linarith only[d3x0,d2x0]
      ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
       ·rcases splitGap53 h.q.hp (by decide) (7) with d5x0|d5x0
        ·exfalso;linarith only[kwz,h.q.hv.1,ez,d5x0,z0x0]
        ·linarith only[d2x0,d4x0,d5x0,d1x0,h.q.hc,h.b0,h.so,h.q.hi,h.pay.pos,h.cz,h.q.hL,z0x1,d0x2,h.q.he.2,d0x0]
       ·rcases splitGap53 h.q.hp (by decide) (7) with d5x0|d5x0
        ·exfalso;linarith only[kwz,h.q.hv.1,ez,d5x0,z0x0]
        ·linarith only[h.q.he.2,d3x1,d5x0,h.q.hi,h.q.hc,d4x4,h.pay.pos,av,d1x0,h.cz,h.q.hL,z0x1,d0x2,um,z0x0]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     rcases h.neg hz with d2x0|⟨d2x0,d2x1⟩
     ·linarith only[d2x0,ez,ut,h.q.hi,h.q.hc,h.b0,h.so,h.pay.pos,uv,h.cz,h.q.hL,z0x1,d0x2,d1x0,z0x0]
     ·linarith only[uv,ez,h.q.hi,h.q.hc,kz,d2x1,h.pay.pos,d1x0,ut,h.cz,h.q.hL,z0x1,d0x2,z0x0]
   ·linarith only[d0x1,ez,kwz,h.q.hc,h.q.hi,uk,h.pay.pos,uv,ut,h.q.hL,z0x1,d0x2,kz,z0x0]
   ·linarith only[ez,kwz,h.q.hc,h.q.hi,uk,h.pay.pos,uv,ut,h.cz,h.q.hL,z0x1,d0x1,kz,d0x0]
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
   rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
   ·rcases hf with d2x0|d2x0
    ·rcases splitGap53 h.q.hp (by decide) (63) with d3x0|d3x0
     ·rcases step53 p (2509) with d4x0|d4x0
      ·rcases splitMultiple53 hb0 (by decide) (-49) with d5x0|d5x0
       ·exfalso;linarith only[h.pay.floor,h.q.he.2,h.q.hK,h.q.ha,h.q.hv.1,d3x0,h.q.hv.2,d4x0,d5x0]
       ·linarith only[h.q.hK,d2x0,h.q.hv.1,h.pay.floor,d3x0,h.q.hc,av,h.q.hv.2,d5x0,d1x0,ut,h.cz,h.q.hL,z0x1,d0x1,hg]
      ·rcases step53 w (-646) with d5x0|d5x0
       ·rcases splitMultiple53 hb0 (by decide) (-49) with d6x0|d6x0
        ·linarith only[lf,ie,h.q.hv.2,ut,d3x0,h.q.hc,d2x0,hg,d1x0,uk,h.cz,h.q.hL,z0x1,d0x1,d6x0]
        ·linarith only[d3x0,d2x0,ie,lf,ut,h.q.hv.2,h.q.hc,d6x0,hg,d5x0,d1x0,h.cz,h.q.hL,z0x1,d0x1]
       ·rcases splitMultiple53 hb0 (by decide) (-49) with d6x0|d6x0
        ·exfalso;linarith only[h.q.he.2,h.q.hv.1,d3x0,d5x0,h.q.hK,h.q.hv.2,d6x0]
        ·linarith only[h.q.hK,d2x0,h.q.he.2,d6x0,d3x0,h.q.hc,h.q.hv.2,hg,d1x0,ut,h.cz,h.q.hL,z0x1,d0x1,d4x0]
     ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
      ·rcases splitMultiple53 hb0 (by decide) (-49) with d5x0|d5x0
       ·linarith only[cm,d3x0,h.q.he.2,d1x0,ie,d4x0,lf,h.q.hi,uk,ut,h.cz,h.q.hL,z0x1,d0x1,d5x0]
       ·linarith only[av,cm,uv,d4x0,ie,h.q.he.2,h.pay.floor,h.q.hi,d5x0,uk,ut,h.cz,h.q.hL,z0x1,d0x1,d3x0]
      ·linarith only[h.q.hK,d4x0,d4x1,h.q.hi,h.pay.floor,d2x0,ie,av,h.q.hv.2,lf,d1x0,ut,h.cz,h.q.hL,z0x1,d0x1]
      ·linarith only[h.q.hi,d4x1,uv,h.q.he.2,ie,d2x0,h.pay.floor,av,lf,uk,d1x0,h.cz,h.q.hL,z0x1,d0x1,d4x0]
      ·linarith only[h.q.hi,uv,h.q.he.2,ie,d4x1,d2x0,h.pay.floor,av,lf,uk,d1x0,h.cz,h.q.hL,z0x1,d0x1,d4x0]
    ·linarith only[z0x0,d2x0,ie,h.so,h.q.hi,h.q.hc,h.b0,h.q.he.1,av,h.pay.pos,h.pay.pole.1,un,h.cz,h.q.hL,z0x1,d0x1,hg]
   ·rcases hf with d2x0|d2x0
    ·linarith only[ie,d2x0,d1x1,h.so,h.q.he.2,h.q.hc,h.b0,av,h.pay.pos,h.q.hi,h.q.hK,h.cz,h.q.hL,z0x1,d0x1,uk,hg]
    ·linarith only[ie,d2x0,h.q.he.1,z0x0,h.so,d1x0,h.q.hc,h.b0,av,h.pay.pos,h.q.hi,un,h.cz,h.q.hL,z0x1,d0x1,hg]
  ·obtain ⟨d0x0,d0x1,d0x2⟩:=jointFarOne73 mix z0x0 (by decide)
   rcases hf with d1x0|d1x0
   ·linarith only[h.so,z0x0,h.q.hi,h.q.hc,h.b0,ie,d1x0,h.pay.pos,uv,ut,h.cz,h.q.hL,z0x1,d0x2,h.q.he.1,hg]
   ·rcases step53 r (70) with d2x0|d2x0
    ·linarith only[h.q.hv.1,z0x0,ie,h.so,h.q.ha,h.q.hc,h.b0,av,d1x0,h.pay.pos,h.pay.pole.1,d2x0,h.cz,h.q.hL,z0x1,d0x2,hg]
    ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·rcases h.bucket hg with d5x0|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩
       ·linarith only[cm,z0x0,d4x0,h.q.hi,ie,d2x0,d5x0,h.b0,h.so,h.pay.pos,d3x0,ut,h.cz,h.q.hL,z0x1,d0x2]
       ·linarith only[av,z0x0,d5x1,h.q.hi,d1x0,ie,h.b0,h.so,h.q.he.1,h.pay.pos,h.pay.pole.1,un,h.cz,h.q.hL,z0x1,d0x2,d5x0]
       ·linarith only[d5x1,h.q.he.1,h.so,h.q.ha,d1x0,z0x0,h.b0,ie,h.q.hi,h.pay.pos,av,ut,h.cz,h.q.hL,z0x1,d0x2,d5x0]
       ·linarith only[z0x0,h.q.he.1,h.so,h.q.ha,d5x1,d1x0,h.b0,ie,h.q.hi,h.pay.pos,av,ut,h.cz,h.q.hL,z0x1,d0x2,d5x0]
      ·linarith only[hg,z0x0,d4x0,h.q.hi,h.so,h.q.hc,h.b0,d4x1,d1x0,h.pay.pos,d3x0,ut,h.cz,h.q.hL,z0x1,d0x2,ie]
     ·linarith only[hg,z0x0,h.q.he.1,d3x2,d3x1,h.so,h.q.hc,h.b0,uv,d1x0,h.pay.pos,h.q.hi,h.cz,h.q.hL,z0x1,d0x2,h.q.hv.1]
  ·rcases jointFarTwo73 mix z0x0 hp (by decide) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.pay.pos,h.so,d1x0,ie,h.q.hi,h.q.hc,h.b0,hg,uv,ut,h.cz,d0x1,z0x2,d0x2,h.q.he.1,z0x0]
    ·linarith only[h.pay.pos,h.so,d1x0,ie,h.q.he.1,h.q.hi,h.q.hc,h.b0,av,hg,h.pay.pole.1,un,h.cz,d0x1,z0x2,d0x2,d0x0]
   ·linarith only[hw,h.pay.floor,ie,her,gr,av,cm,h.q.hi,uv,ut,h.cz,h.q.hL,z0x2,d0x1,h.q.hc,d0x0]
  ·obtain ⟨d0x0,d0x1⟩:=jointFarRest73 mix z0x0 (by decide) (by decide)
   linarith only[hw,h.pay.floor,ie,av,her,gr,ut,cm,uv,h.q.hi,h.cz,h.q.hL,z0x2,d0x1,h.q.hc,z0x0]
  ·obtain ⟨d0x0,d0x1⟩:=jointFarRest73 mix z0x0 (by decide) (by decide)
   linarith only[hw,h.pay.floor,ie,av,her,gr,uv,cm,h.q.hi,ut,h.cz,h.q.hL,z0x1,d0x1,h.q.hc,z0x0]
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
    ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d1x0,h.q.hc,h.b0,ie,h.q.hi,h.pay.pos,av,ut,h.cz,d0x0,wax1,d0x1,lmu,hg]
    ·linarith only[h.so,hk,h.q.hi,d1x0,h.q.hc,h.b0,ie,h.pay.pos,uv,ut,h.cz,d0x0,wax1,d0x1,lmu,h.q.he.1,hg]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixCell
    rcases nu with d1x0|d1x0
    ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d1x0,h.q.hc,h.b0,ie,h.q.hi,h.pay.pos,av,ut,h.cz,wax3,d0x0,hg,d0x3,wax1]
    ·linarith only[h.so,hk,h.q.hi,d1x0,h.q.hc,h.b0,ie,h.pay.pos,uv,ut,h.cz,wax3,d0x0,hg,d0x3,h.q.he.1,wax1]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixCell
    rcases nu with d1x0|d1x0
    ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d0x0,h.q.hc,h.b0,ie,h.q.hi,h.pay.pos,av,ut,h.cz,hg,d1x0,d0x3,lmu,wax3]
    ·have d2x0:=d1x0
     rcases step53 k (10) with d3x0|d3x0
     ·linarith only[hk,ie,h.so,wax0,h.q.hc,h.b0,lmu,d3x0,h.pay.pos,uv,ut,h.cz,hg,d1x0,d0x3,h.q.hv.1,wax3]
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·rcases h.fix with d5x0|⟨d5x0,d5x1,d5x2⟩
       ·linarith only[d3x0,hk,h.q.he.1,d4x0,wax0,h.q.hc,h.q.hi,h.pay.pos,d5x0,ut,h.cz,hg,d1x0,d0x3,lmu,wax3]
       ·rcases h.cash67 with d6x0|⟨d6x0,d6x1⟩
        ·exfalso;linarith only[d5x0,d6x0]
        ·rcases splitGap53 h.modT (by decide) (0) with d7x0|d7x0
         ·linarith only[d5x2,hk,h.q.he.1,d5x0,wax0,h.q.hc,uv,h.q.hi,lmu,d7x0,av,h.cz,cm,d1x0,d0x3,d3x0,wax3]
         ·linarith only[hk,d4x0,d7x0,ie,wax0,h.q.hc,d3x0,h.q.hi,h.pay.pos,h.cz,hg,d1x0,d0x3,lmu,um,wax3]
      ·have vr:=hv d4x0
       rcases splitGap53 h.q.hp (by decide) (15) with d5x0|d5x0
       ·exfalso;linarith only[h.q.he.2,wax0,d4x0,d5x0,hg,h.q.hv.2,d2x0]
       ·linarith only[h.so,hk,g0x0,h.b0,h.q.hi,ie,h.pay.pos,uv,ut,h.cz,cm,d0x3,wax1,d5x0,d4x0,wax3]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    linarith only[hk,re,ue,ie,g0x0,h.q.hs,h.so,h.q.hi,h.pay.pos,h.b0,ut,h.cz,cm,wax0,wax2,d0x2]
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d0x0,h.q.hi,h.b0,ie,cm,h.pay.pos,av,ut,h.cz,y,h.q.hr,y2,lmu2,d1x0,g0x0]
    ·linarith only[cm,hk,d1x0,h.q.he.1,d0x0,h.so,h.b0,h.pay.pole.1,ie,h.q.hr,h.q.ha,h.cz,y,h.q.hi,h.pay.pos,lmu2,y2,av,g0x0]
   ·rcases nu with d1x0|d1x0
    ·linarith only[cm,hk,h.q.hi,d0x0,h.q.he.1,d1x0,h.so,h.b0,h.q.hr,ie,h.pay.pole.1,h.q.ha,h.cz,h.pay.pos,y2,lmu,y,av,g0x0]
    ·rcases nearDiv53 nuq2 with d2x0|⟨d2x0,d2x1⟩
     ·linarith only[h.so,hk,h.q.hi,d0x0,ie,h.b0,cm,h.pay.pos,uv,ut,h.cz,y,y2,d2x0,lmu2,d1x0,h.q.he.1,g0x0]
     ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
      ·exfalso;linarith only[d3x0,g0x0]
      ·linarith only[h.so,d2x0,h.q.hi,y2,hk,h.b0,h.q.hs,ie,h.pay.pos,ur,ut,h.cz,d2x1,d3x1,rv,y,d1x0,g0x0]
      ·linarith only[h.so,d2x0,h.q.hi,d3x1,y2,h.b0,h.q.hs,ie,h.pay.pos,ur,ut,h.cz,d2x1,hk,rv,y,d1x0,d3x0]
      ·linarith only[h.so,d2x0,h.q.hi,d3x1,y2,h.b0,h.q.hs,ie,h.pay.pos,ur,ut,h.cz,d2x1,hk,rv,y,d1x0,cm]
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
    linarith only[hw,h.q.hv.1,ut,av,ie,h.so,h.q.hc,h.b0,h.q.ha,hg,high.eq,h.pay.pos,h.cz,wax1,wax2,d0x2,wax0]
   ·obtain ⟨d0x0,d0x1⟩:=mixCell
    linarith only[ie,high.eq,h.so,h.q.he.1,h.q.hi,h.q.hc,h.b0,av,hg,h.pay.pos,h.pay.pole.1,un,h.cz,h.q.hL,wax1,d0x1,wax0]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixCell
    linarith only[ie,high.eq,h.b0,h.so,h.q.he.1,h.q.hi,h.q.hc,av,h.pay.pos,d0x3,h.pay.pole.1,un,h.cz,wax1,wax3,hg,wax0]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    rcases splitGap53 h.q.hp (by decide) (22) with d1x0|d1x0
    ·rcases step53 r (44) with d2x0|d2x0
     ·exfalso;linarith only[h.q.hv.2,h.q.hv.1,h.so,d2x0,h.q.ha,high.eq,h.b0,hg,wax0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·linarith only[d2x0,high.eq,h.pay.pos,h.q.ha,la,h.q.hc,h.b0,d3x0,d1x0,hg,av,ut,h.cz,h.q.hL,wax2,d0x2,wax0]
      ·exfalso;linarith only[h.q.he.2,high.eq,d3x1,d3x3,hg,d1x0,wax0]
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·linarith only[d1x0,ie,g0x0,cm,h.b0,h.pay.pos,d2x0,h.q.hi,h.q.he.1,ut,h.cz,h.q.hL,wax2,d0x2,h.so,wax0]
     ·rcases step53 r (46) with d3x0|d3x0
      ·exfalso;linarith only[h.b0,high.eq,h.so,d2x2,ie,d3x0,d1x0,h.q.hv.1,hg,wax0]
      ·linarith only[d3x0,h.pay.pos,d2x1,h.so,h.q.he.1,g0x0,uv,cm,h.q.hi,h.b0,d2x0,h.cz,h.q.hL,wax2,d0x2,wax0]
   ·obtain ⟨d0x0,d0x1,d0x2,_⟩:=mixCell
    rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·rcases splitGap53 h.q.hp (by decide) (21) with d3x0|d3x0
      ·rcases splitGap53 h.modT (by decide) (23) with d4x0|d4x0
       ·rcases step53 r (42) with d5x0|d5x0
        ·exfalso;linarith only[ie,hg,h.q.ha,h.q.hv.1,lm,d5x0,h.q.hv.2]
        ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
         ·rcases h.uCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4⟩
          ·rcases splitGap53 h.modT (by decide) (22) with d8x0|d8x0
           ·linarith only[d8x0,cm,d6x0,d5x0,lm,g0x0,h.q.hi,d2x1,high.eq,d3x0,d7x0,h.cz,wax1,wax2,d0x2,wax0]
           ·rcases step53 k (53) with d9x0|d9x0
            ·linarith only[d9x0,d4x0,cm,d3x0,high.eq,lm,g0x0,d6x0,d2x1,d7x0,h.cz,wax1,wax2,d0x2,d5x0,wax0]
            ·linarith only[d9x0,d4x0,h.q.he.2,high.eq,h.q.hi,h.q.hc,av,d2x1,hg,un,h.cz,wax1,wax2,d0x2,d3x0,wax0]
          ·exfalso;linarith only[h.q.hv.2,hg,d3x0,lm,h.q.hv.1,d7x2,h.q.he.2]
         ·exfalso;linarith only[d1x0,d6x4]
       ·rcases step53 r (42) with d5x0|d5x0
        ·exfalso;linarith only[h.q.hv.1,h.q.ha,d5x0,hg,lm,h.q.hv.2,ie]
        ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
         ·rcases h.uCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4⟩
          ·rcases step53 p (30) with d8x0|d8x0
           ·rcases step53 i (0) with d9x0|d9x0
            ·exfalso;linarith only[high.eq,d9x0,d8x0,lm,g0x0,d5x0,d3x0,h.pay.floor,wax0]
            ·rcases step53 T (99) with d10x0|d10x0
             ·rcases step53 k (52) with d11x0|d11x0
              ·exfalso;linarith only[d11x0,ie,high.eq,lm,g0x0,h.q.hv.1,h.q.hv.2,wax0]
              ·exfalso;linarith only[h.q.he.2,d10x0,d11x0,d9x0,g0x0,d2x1,high.eq,d8x0,un,d3x0,wax0]
             ·rcases step53 k (52) with d11x0|d11x0
              ·exfalso;linarith only[h.q.hv.2,ie,lm,g0x0,h.q.hv.1,d11x0,high.eq,wax0]
              ·linarith only[d9x0,cm,ie,high.eq,d11x0,d6x0,g0x0,wax0,d2x1,h.pay.floor,d5x0,h.cz,wax1,wax2,d0x2,d7x0]
           ·rcases step53 i (0) with d9x0|d9x0
            ·linarith only[cm,d4x0,d5x0,high.eq,d9x0,d6x0,g0x0,d7x0,d3x0,h.pay.floor,lm,h.cz,wax1,wax2,d0x2,wax0]
            ·linarith only[d8x0,d4x0,ie,d9x0,g0x0,h.q.hv.2,lm,d5x0,high.eq,d7x0,h.cz,wax1,wax2,d0x2,cm,wax0]
          ·exfalso;linarith only[d7x2,hg,h.q.he.2,lm,h.q.hv.2,d3x0,h.q.hv.1]
         ·exfalso;linarith only[d6x4,d4x0,un]
      ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
       ·rcases step53 k (53) with d5x0|d5x0
        ·linarith only[h.q.hv.1,cm,h.pay.floor,high.eq,g0x0,d3x0,d2x1,ie,d5x0,d4x0,h.cz,wax1,wax2,d0x2,lm,wax0]
        ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d7x0|d7x0
          ·linarith only[h.pay.floor,h.q.hi,d7x0,h.q.he.1,ay,high.eq,g0x0,ie,d2x1,wax0,d4x0,h.cz,wax1,wax2,d0x2,d3x0,cm]
          ·rcases step53 T (91) with d8x0|d8x0
           ·linarith only[d8x0,h.q.hi,wax0,ya,high.eq,g0x0,d6x0,d2x1,d7x0,d5x0,d4x0,h.cz,wax1,wax2,d0x2,h.q.he.1,cm]
           ·linarith only[d5x0,d8x0,d3x0,h.q.hi,d4x0,high.eq,g0x0,h.q.he.1,h.pay.floor,d6x0,h.cz,wax1,wax2,d0x2,cm,wax0]
         ·exfalso;linarith only[d6x4,d1x0]
       ·rcases step53 k (53) with d5x0|d5x0
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d6x0|d6x0
         ·exfalso;linarith only[h.q.hv.1,d3x0,lm,high.eq,g0x0,ay,d6x0,d5x0,ie,wax0]
         ·rcases step53 r (44) with d7x0|d7x0
          ·exfalso;linarith only[h.q.hv.1,ie,d6x0,lm,ya,d7x0,d3x0,hg]
          ·linarith only[h.q.hv.1,cm,high.w5,high.eq,g0x0,h.pay.floor,d2x1,ie,d5x0,um,h.cz,wax1,wax2,d0x2,d7x0,wax0]
        ·rcases step53 r (44) with d6x0|d6x0
         ·exfalso;linarith only[wax0,d4x2,high.eq,d6x0,d5x0,hg]
         ·rcases splitGap53 h.q.hp (by decide) (22) with d7x0|d7x0
          ·linarith only[h.pay.floor,h.q.hi,wax0,cm,g0x0,uv,d2x1,d7x0,d5x0,d4x0,h.cz,wax1,wax2,d0x2,d6x0,high.eq]
          ·linarith only[h.pay.floor,h.q.hi,wax0,h.q.he.1,high.eq,d7x0,uv,d2x1,d5x0,g0x0,d4x0,h.cz,wax1,wax2,d0x2,cm]
    ·rcases splitGap53 h.q.hp (by decide) (21) with d2x0|d2x0
     ·rcases step53 r (42) with d3x0|d3x0
      ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,d1x1,d3x0,lm,hg,high.eq,h.q.ha]
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·linarith only[d1x3,high.eq,d3x0,d1x2,ie,cm,g0x0,d4x0,d1x0,ut,h.cz,wax1,wax2,d0x2,d2x0,wax0]
       ·exfalso;linarith only[high.eq,d4x0,d2x0,high.w2,hg,h.q.hv.2,d4x1,h.q.he.2]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.highCash64 high with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·exfalso;linarith only[d4x0,d1x0]
       ·linarith only[d1x3,h.q.he.1,h.q.hi,d2x0,g0x0,cm,high.eq,ie,d1x0,ut,h.cz,wax1,wax2,d0x2,d4x0,wax0]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·exfalso;linarith only[d4x1,d5x0,ay]
        ·rcases step53 p (189) with d6x0|d6x0
         ·linarith only[d4x3,d1x1,d3x0,d6x0,ie,g0x0,cm,d2x0,d1x0,ut,h.cz,wax1,wax2,d0x2,high.eq,wax0]
         ·linarith only[d1x1,high.eq,d3x0,h.q.he.1,h.q.hc,d4x1,d6x0,h.q.hi,d1x0,ut,h.cz,wax1,wax2,d0x2,cm,wax0]
       ·linarith only[d4x3,cm,d1x1,high.eq,d2x0,g0x0,d3x0,d4x2,d1x0,ut,h.cz,wax1,wax2,d0x2,h.q.hi,wax0]
      ·linarith only[d1x3,high.eq,d3x0,d2x0,g0x0,h.q.hi,cm,ie,uv,ut,h.cz,wax1,wax2,d0x2,d3x1,wax0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 k (53) with d3x0|d3x0
      ·exfalso;linarith only[lm,d3x0,g0x0,h.q.he.2,d1x1,d2x0,high.eq,wax0]
      ·linarith only[d1x3,hg,d1x2,h.q.he.2,h.q.hi,h.q.hc,d3x0,d2x0,d1x0,ut,h.cz,wax1,wax2,d0x2,high.eq,wax0]
     ·exfalso;linarith only[h.q.hi,d2x0,d1x2,h.q.he.2,high.w2,d2x1]
    ·linarith only[d1x3,lm,h.q.hv.1,high.eq,d1x1,g0x0,cm,ie,h.q.he.1,d1x0,ut,h.cz,wax1,wax2,d0x2,wax0]
    ·linarith only[d1x3,cm,h.q.he.1,d1x1,ie,high.eq,g0x0,h.q.hv.1,lm,d1x0,ut,h.cz,wax1,wax2,d0x2,wax0]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨d0x0,d0x1⟩:=mixCell
     rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·linarith only[d1x1,av,h.q.he.1,high.w2,ie,g0x0,lm,cm,high.eq,h.pay.floor,h.q.hi,h.cz,h.q.hL,y7,d0x1,wax0]
     ·linarith only[d1x3,high.eq,h.q.hi,d1x1,h.q.he.1,g0x0,cm,h.q.hv.1,d1x0,ut,h.cz,h.q.hL,y7,d0x1,high.w2,wax0]
     ·linarith only[d1x3,h.q.hi,cm,high.w5,high.w2,g0x0,ie,d1x0,lm,ut,h.cz,h.q.hL,y7,d0x1,high.eq,wax0]
     ·linarith only[d1x3,h.q.hv.1,cm,high.eq,d1x1,g0x0,h.q.he.1,lm,d1x0,ut,h.cz,h.q.hL,y7,d0x1,ie,wax0]
     ·linarith only[d1x3,h.q.he.1,cm,d1x1,high.eq,g0x0,h.q.hv.1,lm,d1x0,ut,h.cz,h.q.hL,y7,d0x1,ie,wax0]
    ·obtain ⟨d0x0,d0x1⟩:=mixCell
     linarith only[ge8,h.pay.floor,ie,lm,h.q.hv.1,high.eq,g0x0,h.q.he.1,cm,high.w2,av,ut,h.cz,h.q.hL,wax1,d0x1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[av,high.eq,h.q.he.1,g0x1,h.q.hi,lm,h.b0,ie,h.so,h.pay.pos,h.pay.pole.1,un,h.cz,h.q.hL,y,y2,g0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[av,g0x1,h.q.he.1,h.q.hi,lm,high.eq,h.b0,ie,h.so,h.pay.pos,h.pay.pole.1,un,h.cz,h.q.hL,y,y2,g0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[av,high.eq,h.q.he.1,h.q.hi,g0x1,lm,h.b0,ie,h.so,h.pay.pos,h.pay.pole.1,un,h.cz,h.q.hL,y,y2,g0x0]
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
theorem G64Pay73auxx443a0n0SB:MixRules62 .aux 64 ⟨180480,90240,-137088,66416,47248,-113664,-23824,0,9187,137088,0,11712,-41232,6650,3186,4851,0⟩ 929:=by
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
   ·linarith only[z0x0,re,erz,ezr,h.q.hc,h.bi,h.pay.pole.1,h.q.hv.1,h.cz,z0x1,z0x2,d0x3]
   ·linarith only[z0x0,re,erz,ezr,h.q.hc,h.bi,h.pay.pole.1,h.q.hv.1,z0x1,z0x2,d0x4,d0x3]
  ·have mixZ:=pickZero73_1 (by decide) z0x0 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩
   ·linarith only[h.q.hv.1,h.pay.pole.1,h.q.hc,h.bi,erz,ezr,re,h.cz,h.q.hL,h.q.hX,d0x1,z0x0]
   ·linarith only[d0x1,h.q.hv.1,h.pay.pole.1,h.q.hc,h.bi,erz,ezr,re,h.q.hL,h.q.hX,d0x2,z0x0]
  ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1⟩
   ·linarith only[h.q.hv.1,h.pay.pole.1,ezr,h.q.hc,h.bi,erz,re,h.cz,h.q.hL,h.q.hX,d0x1,z0x0]
  ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1⟩
   ·linarith only[h.q.hv.1,h.pay.pole.1,ezr,h.q.hc,h.bi,erz,re,h.cz,h.q.hL,h.q.hX,d0x1,z0x0]
  ·have mixZ:=pickZero73_4 (by decide) z0x0 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases splitGap53 h.q.hp (by decide) (7) with d1x0|d1x0
    ·exfalso;linarith only[kwz,d1x0,h.q.hv.1,ez,z0x0]
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
       ·exfalso;linarith only[d3x0,d2x0,d4x0]
       ·rcases step53 k (0) with d5x0|d5x0
        ·linarith only[h.so,d1x0,d5x0,h.q.hc,h.bi,d4x0,ez,h.q.hv.1,h.cz,h.q.hL,d0x1,d0x2,d0x0]
        ·linarith only[kz,d1x0,h.q.hi,h.q.hc,h.bi,d5x0,d4x0,ez,h.cz,h.q.hL,d0x1,d0x2,z0x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·rcases step53 r (16) with d6x0|d6x0
         ·linarith only[d5x0,ut,d1x0,h.q.hK,h.q.hc,h.bi,h.so,h.q.hi,d6x0,h.cz,h.q.hL,d0x1,d0x2]
         ·linarith only[ay,h.q.he.2,d6x0,d3x1,h.q.hc,h.bi,d5x0,h.q.hi,ut,h.cz,h.q.hL,d0x1,d0x2,d4x0,d0x0]
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d5x0
         linarith only[ut,ez,d1x0,h.q.hi,h.q.hc,h.bi,kz,d5x0,h.cz,h.q.hL,d0x1,d0x2,z0x0]
       ·rcases step53 k (0) with d5x0|d5x0
        ·rcases step53 r (16) with d6x0|d6x0
         ·linarith only[h.so,d1x0,d6x0,h.q.hc,kz,h.bi,h.q.hi,ut,h.cz,h.q.hL,d0x1,d0x2,z0x0]
         ·linarith only[h.so,ez,d6x0,h.q.hc,h.b0,d5x0,ut,h.cz,h.q.hL,d0x1,d0x2,h.q.hv.1,d0x0]
        ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
         ·linarith only[ez,d1x0,h.q.hi,h.q.hc,h.bi,d5x0,d6x0,ut,h.cz,h.q.hL,d0x1,d0x2,z0x0]
         ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d6x0
          exfalso;linarith only[d4x0,d6x1,ya]
      ·linarith only[h.q.hi,h.so,ez,d3x1,h.q.hc,h.bi,d3x2,h.q.he.2,ut,h.cz,h.q.hL,d0x1,d0x2,z0x0]
      ·linarith only[h.so,ez,d3x1,h.q.hc,h.bi,d3x2,h.q.he.2,ut,h.cz,h.q.hL,d0x1,d0x2,h.q.hi,z0x0]
      ·linarith only[h.q.hi,h.so,ez,d3x1,h.q.hc,h.bi,d3x2,h.q.he.2,ut,h.cz,h.q.hL,d0x1,d0x2,z0x0]
      ·linarith only[h.q.he.2,h.so,d3x1,h.q.hc,d3x2,h.q.hi,h.bi,ut,h.cz,h.q.hL,d0x1,d0x2,ez,z0x0]
      ·linarith only[h.q.hi,h.so,d3x2,d3x1,h.q.hc,h.bi,ez,ut,h.cz,h.q.hL,d0x1,d0x2,h.q.he.2,z0x0]
     ·linarith only[h.q.he.2,d1x0,d2x1,h.q.hc,h.bi,d2x4,uv,h.cz,h.q.hL,d0x1,d0x2,d2x0,z0x0]
   ·rcases splitGap53 h.q.hp (by decide) (7) with d1x0|d1x0
    ·exfalso;linarith only[kwz,d1x0,h.q.hv.1,ez,z0x0]
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
       ·exfalso;linarith only[d2x0,d4x0,d3x0]
       ·rcases step53 k (0) with d5x0|d5x0
        ·linarith only[d0x1,h.so,d1x0,d5x0,h.q.hc,h.bi,d4x0,ez,h.q.hv.1,h.q.hL,h.q.hX,d0x2,d0x0]
        ·linarith only[d0x1,d1x0,h.q.hi,h.q.hc,h.bi,d5x0,d4x0,ez,kz,h.q.hL,h.q.hX,d0x2,z0x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·rcases step53 r (16) with d6x0|d6x0
         ·linarith only[d0x1,d5x0,ut,d1x0,h.q.hK,h.q.hc,h.bi,h.so,h.q.hi,d6x0,h.q.hL,h.q.hX,d0x2]
         ·linarith only[d0x1,h.q.he.2,d6x0,d3x1,h.q.hc,h.bi,d5x0,h.q.hi,ut,ay,h.q.hL,h.q.hX,d0x2,d4x0,d0x0]
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d5x0
         linarith only[d0x1,ez,d1x0,h.q.hi,h.q.hc,h.bi,kz,d5x0,ut,h.q.hL,h.q.hX,d0x2,z0x0]
       ·rcases step53 k (0) with d5x0|d5x0
        ·rcases step53 r (16) with d6x0|d6x0
         ·linarith only[d0x1,h.so,d1x0,d6x0,h.q.hc,kz,h.bi,h.q.hi,ut,h.q.hL,h.q.hX,d0x2,z0x0]
         ·linarith only[d0x1,h.so,ez,d6x0,h.q.hc,h.b0,d5x0,ut,h.q.hL,h.q.hX,d0x2,h.q.hv.1,d0x0]
        ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
         ·linarith only[d0x1,d1x0,h.q.hi,h.q.hc,h.bi,d5x0,d6x0,ut,ez,h.q.hL,h.q.hX,d0x2,z0x0]
         ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d6x0
          exfalso;linarith only[d6x1,d4x0,ya]
      ·linarith only[d0x1,h.so,ez,d3x1,h.q.hc,h.bi,d3x2,h.q.he.2,ut,h.q.hi,h.q.hL,h.q.hX,d0x2,z0x0]
      ·linarith only[d0x1,h.so,ez,d3x1,h.q.hc,h.bi,d3x2,h.q.he.2,ut,h.q.hL,h.q.hX,d0x2,h.q.hi,z0x0]
      ·linarith only[d0x1,h.so,ez,d3x1,h.q.hc,h.bi,d3x2,h.q.he.2,ut,h.q.hi,h.q.hL,h.q.hX,d0x2,z0x0]
      ·linarith only[d0x1,h.so,d3x1,h.q.hc,d3x2,h.q.hi,h.bi,ut,h.q.he.2,h.q.hL,h.q.hX,d0x2,ez,z0x0]
      ·linarith only[d0x1,h.so,d3x2,d3x1,h.q.hc,h.bi,ez,ut,h.q.hi,h.q.hL,h.q.hX,d0x2,h.q.he.2,z0x0]
     ·linarith only[d0x1,h.q.he.2,d1x0,d2x1,h.q.hc,h.bi,d2x4,uv,h.q.hL,h.q.hX,d0x2,d2x0,z0x0]
   ·linarith only[h.q.he.2,ez,kwz,h.q.hc,h.bi,h.q.hv.1,kz,ut,h.cz,h.q.hL,h.q.hX,d0x1,d0x0]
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
   ·linarith only[h.q.hi,d1x0,ie,h.q.hK,h.so,h.q.hc,h.bi,h.q.hv.2,ut,h.cz,h.q.hL,h.q.hX,d0x1,hg]
   ·linarith only[z0x0,d1x0,h.q.he.1,h.so,h.q.ha,h.q.hc,h.bi,h.q.hi,h.q.hv.1,ut,h.cz,h.q.hL,h.q.hX,d0x1,hg]
  ·obtain ⟨d0x0,d0x1,d0x2⟩:=jointFarOne73 mix z0x0 (by decide)
   rcases h.far1 hg more z0x0 with d1x0|d1x0
   ·linarith only[h.so,z0x0,h.q.hi,her,gr,h.bi,ie,h.q.hc,ut,h.cz,h.q.hL,d1x0,d0x2,h.q.he.1]
   ·linarith only[h.so,z0x0,h.q.hi,gr,ie,h.bi,cm,h.q.he.1,ut,h.cz,h.q.hL,h.q.hX,d0x2,d1x0]
  ·rcases jointFarTwo73 mix z0x0 hp (by decide) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[h.so,ie,her,gr,h.bi,h.q.he.1,h.q.hi,h.q.hc,ut,h.cz,d0x1,h.q.hX,d0x2,z0x0]
   ·linarith only[hw,ef,ie,h.q.he.2,gr,h.bi,cm,h.q.hi,ut,h.cz,h.q.hL,h.q.hX,d0x1,d0x0]
  ·obtain ⟨d0x0,d0x1⟩:=jointFarRest73 mix z0x0 (by decide) (by decide)
   linarith only[hw,ef,ie,h.q.he.2,gr,h.bi,ut,cm,h.q.hi,h.cz,h.q.hL,h.q.hX,d0x1,z0x0]
  ·obtain ⟨d0x0,d0x1⟩:=jointFarRest73 mix z0x0 (by decide) (by decide)
   linarith only[hw,ef,ie,h.q.he.2,gr,h.bi,cm,h.q.hi,ut,h.cz,h.q.hL,h.q.hX,d0x1,z0x0]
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
    ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d1x0,h.q.hc,h.bi,h.q.hi,h.q.hv.1,ut,h.cz,xmu,hX,d0x1,lmu,hg]
    ·linarith only[h.so,hk,d1x0,h.q.hc,h.bi,ie,h.q.hv.1,ut,h.cz,d0x0,hX,d0x1,lmu,hg]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixCell
    rcases nu with d1x0|d1x0
    ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d1x0,h.q.hc,h.bi,h.q.hi,h.q.hv.1,ut,h.cz,d0x0,hg,d0x3,xmu,wax1]
    ·linarith only[h.so,hk,d1x0,h.q.hc,h.bi,ie,h.q.hv.1,ut,h.cz,d0x0,hg,d0x3,xmu,wax1]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixCell
    rcases nu with d1x0|d1x0
    ·linarith only[hk,h.q.he.1,h.so,h.q.ha,wax2,h.q.hc,h.bi,h.q.hi,h.q.hv.1,ut,h.cz,hg,d1x0,d0x3,xmu,lmu]
    ·have d2x0:=d1x0
     rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·rcases step53 k (9) with d4x0|d4x0
      ·exfalso;linarith only[h.q.hv.2,hk,h.so,wax0,d4x0,hg,h.b0,d2x0,h.q.hv.1]
      ·rcases splitGap53 h.q.hp (by decide) (15) with d5x0|d5x0
       ·linarith only[d4x0,hk,h.q.he.2,lmu,wax0,h.q.hc,h.bi,d5x0,ut,h.cz,hg,d1x0,d0x3,xmu,h.q.hv.2]
       ·rcases step53 k (10) with d6x0|d6x0
        ·linarith only[hk,wax2,h.so,cm,g0x0,h.b0,d5x0,d6x0,ut,h.cz,ie,d0x3,wax1,h.q.hv.1]
        ·rcases h.vCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4,d7x5⟩
         ·linarith only[d6x0,hk,h.q.he.1,d7x0,wax0,h.q.hc,h.bi,h.q.hi,ut,h.cz,hg,d1x0,d0x3,xmu,lmu]
         ·have vr:=hv d7x0
          linarith only[h.so,hk,d7x0,wax2,g0x0,h.bi,h.q.hi,ie,ut,h.cz,cm,d0x3,wax1,d5x0]
     ·rcases step53 k (10) with d4x0|d4x0
      ·rcases splitGap53 h.q.hp (by decide) (15) with d5x0|d5x0
       ·rcases h.cash67 with d6x0|⟨d6x0,d6x1⟩
        ·exfalso;linarith only[d3x1,d6x0]
        ·rcases step53 k (9) with d7x0|d7x0
         ·exfalso;linarith only[hk,wax0,h.b0,h.q.hv.1,h.q.hv.2,d7x0,hg,h.so,d2x0]
         ·linarith only[hk,h.q.he.2,d5x0,h.bi,wax0,h.q.hc,lmu,d7x0,uv,ut,h.cz,hg,d1x0,d0x3,xmu,d3x0]
       ·linarith only[h.q.hv.1,hk,wax2,h.so,d3x1,cm,g0x0,h.b0,d4x0,wax1,d5x0,h.cz,ie,d0x3,um]
      ·linarith only[d4x0,hk,h.q.he.1,d3x1,wax0,h.q.hc,h.bi,uv,h.q.hi,h.cz,hg,d1x0,d0x3,xmu,lmu,d3x0]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    linarith only[h.bi,h.q.hr,re,h.q.hK,ie,g0x0,h.so,h.q.hi,ut,h.cz,wax1,cm,wax0,d0x2]
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d0x0,h.q.hv.1,h.bi,h.q.hi,cm,ut,h.cz,xmu2,hX,y2,lmu2,g0x0]
   ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[h.so,hk,d0x0,ie,h.bi,cm,h.q.hv.1,ut,h.cz,xmu2,y2,d1x0,lmu2,g0x0]
    ·rcases nu with d2x0|d2x0
     ·linarith only[d1x0,h.q.he.1,y2,h.q.ha,d2x0,h.q.hv.1,h.bi,h.q.hi,cm,ut,h.cz,d1x1,h.so,xmu,lmu,hk,g0x0]
     ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
      ·exfalso;linarith only[d3x0,g0x0]
      ·linarith only[h.so,d1x0,h.q.hi,y2,hk,h.bi,h.q.he.1,h.q.hv.1,ut,h.cz,d1x1,d3x1,rv,xmu2,g0x0]
      ·linarith only[h.so,d1x0,h.q.hi,d3x1,y2,h.bi,h.q.he.1,h.q.hv.1,ut,h.cz,d1x1,hk,rv,xmu2,d3x0]
      ·linarith only[h.so,d1x0,h.q.hi,d3x1,y2,h.bi,h.q.he.1,h.q.hv.1,ut,h.cz,d1x1,hk,rv,xmu2,cm]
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
    linarith only[hw,h.q.hv.1,ut,la,h.so,h.q.hc,ie,h.q.ha,hg,high.eq,h.cz,wax1,h.q.hX,d0x2,wax0]
   ·obtain ⟨d0x0,d0x1⟩:=mixCell
    rcases step53 r (57) with d1x0|d1x0
    ·linarith only[ie,high.eq,h.q.hv.1,h.q.ha,h.so,h.q.hc,h.q.he.2,d1x0,hg,ut,h.cz,h.q.hL,h.q.hX,d0x1,wax0]
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases step53 k (35) with d3x0|d3x0
      ·rcases step53 e (0) with d4x0|d4x0
       ·exfalso;linarith only[h.so,d3x0,d1x0,h.b0,d4x0,h.q.hv.1,ie,wax0]
       ·rcases splitGap53 h.q.hp (by decide) (28) with d5x0|d5x0
        ·exfalso;linarith only[d5x0,h.q.he.2,d1x0]
        ·linarith only[d5x0,cm,d3x0,g0x0,h.bi,d4x0,h.so,h.q.hv.1,ut,h.cz,h.q.hL,h.q.hX,d0x1,wax0]
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·linarith only[cm,d1x0,h.q.hi,g0x0,h.bi,d3x0,d4x0,wax0,ut,h.cz,h.q.hL,h.q.hX,d0x1,ie]
       ·linarith only[d4x0,h.so,hg,h.q.hi,h.q.hc,h.bi,d4x1,wax0,high.eq,ut,h.cz,h.q.hL,h.q.hX,d0x1,ie]
     ·linarith only[h.so,d2x1,h.q.he.1,h.q.hi,h.q.hc,h.bi,wax0,d2x2,hg,high.eq,h.q.hv.1,h.cz,h.q.hL,h.q.hX,d0x1,uv]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixCell
    linarith only[h.q.hv.1,high.eq,h.bi,h.so,h.q.he.1,h.q.hi,h.q.hc,av,d0x3,h.pay.pole.1,un,h.cz,wax1,wax2,hg,wax0]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    rcases splitGap53 h.q.hp (by decide) (22) with d1x0|d1x0
    ·rcases step53 r (44) with d2x0|d2x0
     ·exfalso;linarith only[h.q.hv.2,h.q.hv.1,h.so,d2x0,h.q.ha,high.eq,h.b0,hg,wax0]
     ·linarith only[la,high.eq,d2x0,d1x0,h.q.hc,ut,hg,h.q.hv.1,h.cz,h.q.hL,wax1,d0x2,wax0]
    ·linarith only[d1x0,ie,g0x0,cm,h.bi,h.q.hi,h.q.he.1,ut,h.cz,h.q.hL,wax1,d0x2,h.so,wax0]
   ·obtain ⟨d0x0,d0x1,d0x2,_⟩:=mixCell
    rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
      ·rcases step53 k (53) with d4x0|d4x0
       ·rcases h.cash67 with d5x0|⟨d5x0,d5x1⟩
        ·exfalso;linarith only[d1x0,d5x0]
        ·rcases step53 e (0) with d6x0|d6x0
         ·exfalso;linarith only[h.q.hv.1,d6x0,high.eq,g0x0,ie,d4x0,lm,wax0]
         ·rcases splitGap53 h.q.hp (by decide) (21) with d7x0|d7x0
          ·exfalso;linarith only[hg,d7x0,h.q.hv.2,av,h.q.hv.1,lm,d1x0,d3x0,h.q.he.2]
          ·linarith only[cm,high.w5,d7x0,g0x0,h.bi,d6x0,d1x0,um,h.cz,wax1,h.q.hX,d0x2,d2x0,wax0]
       ·linarith only[d3x0,av,d1x0,high.eq,g0x0,h.q.he.1,uv,d4x0,h.q.hi,cm,h.cz,wax1,h.q.hX,d0x2,h.bi,wax0]
      ·rcases h.cash67 with d4x0|⟨d4x0,d4x1⟩
       ·exfalso;linarith only[d4x0,d1x0]
       ·rcases splitGap53 h.q.hp (by decide) (21) with d5x0|d5x0
        ·rcases step53 r (42) with d6x0|d6x0
         ·exfalso;linarith only[ie,h.q.ha,hg,h.q.hv.1,lm,h.q.hv.2,d6x0]
         ·linarith only[high.eq,cm,d2x0,d6x0,lm,g0x0,h.bi,d3x0,d5x0,h.cz,wax1,h.q.hX,d0x2,wax0]
        ·rcases step53 k (53) with d6x0|d6x0
         ·linarith only[cm,ie,d3x0,high.eq,g0x0,h.bi,d5x0,d6x0,d2x0,h.cz,wax1,h.q.hX,d0x2,lm,wax0]
         ·linarith only[h.q.he.1,h.q.hi,wax0,g0x0,h.bi,d2x0,d3x0,d6x0,h.cz,wax1,h.q.hX,d0x2,d5x0,cm]
     ·exfalso;linarith only[d1x0,d2x4]
    ·rcases splitGap53 h.q.hp (by decide) (21) with d2x0|d2x0
     ·rcases step53 r (42) with d3x0|d3x0
      ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,d1x1,d3x0,lm,hg,high.eq,h.q.ha]
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·linarith only[high.eq,d3x0,d1x2,cm,g0x0,h.bi,d4x0,ut,h.cz,wax1,h.q.hX,d0x2,d2x0,wax0]
       ·exfalso;linarith only[high.eq,d4x0,d2x0,high.w2,hg,h.q.hv.2,d4x1,h.q.he.2]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·linarith only[d1x1,d3x0,h.q.he.1,d2x0,g0x0,h.bi,cm,high.eq,ut,h.cz,wax1,h.q.hX,d0x2,h.q.hi,wax0]
      ·linarith only[high.eq,d3x0,d2x0,g0x0,h.bi,h.q.hi,cm,ie,ut,h.cz,wax1,h.q.hX,d0x2,d3x1,wax0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 k (53) with d3x0|d3x0
      ·exfalso;linarith only[lm,d3x0,g0x0,h.q.he.2,d1x1,d2x0,high.eq,wax0]
      ·linarith only[h.q.ha,d1x2,h.q.he.2,h.q.hi,h.q.hc,h.bi,d3x0,d2x0,ut,h.cz,wax1,h.q.hX,d0x2,high.eq,wax0]
     ·exfalso;linarith only[h.q.hi,d2x0,d1x2,h.q.he.2,high.w2,d2x1]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
      ·exfalso;linarith only[lm,h.q.hv.1,high.eq,ay,d1x1,ie,d3x0]
      ·rcases step53 k (53) with d4x0|d4x0
       ·rcases splitGap53 h.q.hp (by decide) (21) with d5x0|d5x0
        ·exfalso;linarith only[lm,h.q.hv.1,ya,h.q.hv.2,hg,d3x0,d5x0,h.q.he.2]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d6x0|d6x0
         ·exfalso;linarith only[ie,lm,d5x0,high.eq,d4x0,g0x0,d6x0,h.q.hv.1,ay,wax0]
         ·rcases step53 r (44) with d7x0|d7x0
          ·exfalso;linarith only[ie,lm,d7x0,h.q.hv.1,hg,d6x0,d5x0,ya]
          ·linarith only[ie,d4x0,cm,d7x0,g0x0,h.bi,high.w5,ut,h.cz,wax1,h.q.hX,d0x2,d2x0,wax0]
       ·linarith only[h.q.he.1,d4x0,d1x1,h.q.hi,h.q.hc,h.bi,d2x0,hg,ut,h.cz,wax1,h.q.hX,d0x2,wax0,high.eq]
     ·exfalso;linarith only[d2x0,high.w2,ie,d1x1,d2x1]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
      ·exfalso;linarith only[d1x1,ie,high.eq,h.q.hv.1,lm,ay,d3x0]
      ·rcases step53 k (53) with d4x0|d4x0
       ·rcases splitGap53 h.q.hp (by decide) (21) with d5x0|d5x0
        ·exfalso;linarith only[hg,d5x0,h.q.hv.2,h.q.he.2,lm,d3x0,ya,h.q.hv.1]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d6x0|d6x0
         ·exfalso;linarith only[high.eq,h.q.hv.1,d6x0,d4x0,g0x0,ie,d5x0,ay,lm,wax0]
         ·rcases step53 r (44) with d7x0|d7x0
          ·exfalso;linarith only[lm,hg,h.q.hv.1,d5x0,d6x0,d7x0,ya,ie]
          ·linarith only[d7x0,high.w5,d2x0,cm,g0x0,h.bi,d4x0,ut,h.cz,wax1,h.q.hX,d0x2,ie,wax0]
       ·linarith only[high.eq,d4x0,ie,d2x0,wax0,h.q.hc,h.bi,d1x1,ut,h.cz,wax1,h.q.hX,d0x2,h.q.hi,hg]
     ·exfalso;linarith only[d1x1,ie,d2x0,high.w2,d2x1]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨d0x0,d0x1⟩:=mixCell
     linarith only[h.q.hi,lm,high.eq,ie,g0x0,h.bi,h.q.he.1,cm,high.w2,ut,h.cz,h.q.hL,h.q.hX,d0x1,wax0]
    ·obtain ⟨d0x0,d0x1⟩:=mixCell
     linarith only[ge8,high.eq,lm,h.q.hi,ie,g0x0,h.bi,h.q.he.1,cm,high.w2,ut,h.cz,h.q.hL,h.q.hX,d0x1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[h.q.hi,high.eq,h.q.he.1,g0x1,h.q.ha,lm,h.bi,ie,h.so,ut,h.cz,h.q.hL,h.q.hX,y2,g0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[h.q.hi,g0x1,h.q.he.1,h.q.ha,lm,high.eq,h.bi,ie,h.so,ut,h.cz,h.q.hL,h.q.hX,y2,g0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[h.q.hi,high.eq,h.q.he.1,h.q.ha,g0x1,lm,h.bi,ie,h.so,ut,h.cz,h.q.hL,h.q.hX,y2,g0x0]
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
theorem G64Pay73psix135a0n0SB:MixRules62 .psi 64 ⟨40238834918133632,36755116199082240,-52259985089446144,11699148438212280,24490552836044200,-36189701274256480,-8420269020854536,0,1461076413078462,52259985089446144,536635443226304,781621189047008,-12983973540585944,0,1244574383026055,0,0⟩ 1334279334746954:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·have mixZ:=rootZero73 (by decide) z0x0 mix (by decide)
   obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixZ
   linarith only[z0x0,re,erz,ezr,h.q.hc,h.bi,h.q.hi,h.pay.pos,h.pay.pole.1,h.q.hv.1,z0x1,d0x3]
  ·have mixZ:=rootOne73 (by decide) z0x0 mix (by decide)
   try simp only[TSpec62,psiSpec] at mixZ
   obtain ⟨d0x0,d0x1⟩:=mixZ
   rcases h.fix with d1x0|⟨d1x0,d1x1,d1x2⟩
   ·rcases h.noGPay with d2x0|⟨d2x0,d2x1⟩|d2x0
    ·linarith only[h.q.hv.1,ez,az,hz.hw,h.q.hc,h.bi,d2x0,h.q.hv.2,h.pay.pos,d1x0,ut,h.q.hL,d0x1,z0x0]
    ·exfalso;linarith only[d2x0,d1x0]
    ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
     ·exfalso;linarith only[d3x0,d1x0]
     ·linarith only[d2x0,h.limit,ez,ezr,h.q.hv.2,h.q.hc,h.bi,d3x1,h.pay.pole.1,un,h.q.hL,d0x1,h.q.hi,z0x0]
     ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
      ·exfalso;linarith only[d4x0,d1x0]
      ·exfalso;linarith only[d4x0,d3x1]
      ·linarith only[d3x3,ezr,h.q.hv.1,erz,h.q.hc,h.bi,hz.hw,h.q.hr,ut,h.q.hL,d0x1,d4x0,z0x0]
      ·linarith only[d4x0,erz,h.limit,h.q.hc,h.bi,hz.hw,h.q.hv.2,h.q.he.1,d1x0,ut,h.q.hL,d0x1,h.q.hr,z0x0]
      ·linarith only[d4x0,h.q.hv.1,erz,h.q.hc,h.bi,h.pay.pole.1,h.limit,d4x1,ezr,h.q.hr,h.q.hL,d0x1,h.q.he.1,z0x0]
      ·linarith only[d4x0,d1x0,h.q.hv.1,ezr,d3x2,h.q.hc,h.bi,erz,h.q.he.1,ut,h.q.hL,d0x1,h.q.hv.2,z0x0]
      ·linarith only[d4x0,h.q.hv.2,h.pay.pole.1,h.q.hc,h.bi,h.q.he.1,erz,h.q.hv.1,ezr,un,h.q.hL,d0x1,h.limit,z0x0]
      ·linarith only[d4x0,h.pay.pole.1,h.q.hv.2,h.limit,ezr,h.q.hc,h.bi,h.q.he.1,erz,un,h.q.hL,d0x1,h.q.hv.1,z0x0]
     ·rcases h.zero66 with d4x0|d4x0|d4x0|d4x0
      ·exfalso;linarith only[d4x0,d1x0]
      ·exfalso;linarith only[d3x1,d4x0]
      ·rcases h.alignedZero73 d3x0 d3x1 with ⟨d5x0,alignedPay⟩|⟨⟨d5x0,d5x1⟩,alignedPay⟩|⟨d5x0,alignedPay⟩|⟨d5x0,alignedPay⟩|⟨d5x0,alignedPay⟩
       ·rcases alignedPay with d6x0|d6x0
        ·linarith only[ut,h.q.he.1,erz,h.q.hc,h.bi,ezr,d5x0,h.q.hr,h.q.hv.1,h.q.hL,d0x1,d6x0,z0x0]
        ·linarith only[d6x0,erz,h.q.hr,ez,h.q.hc,h.bi,h.q.he.1,d1x0,h.q.hv.1,ut,h.q.hL,d0x1,h.limit,z0x0]
       ·rcases alignedPay with d6x0|⟨d6x0,d6x1⟩
        ·linarith only[d5x1,h.q.he.1,h.q.hr,h.q.hc,h.bi,ezr,erz,h.pay.pole.1,h.q.hv.1,h.q.hL,d0x1,d6x0,z0x0]
        ·linarith only[h.limit,d6x1,d1x0,h.q.hr,h.q.hc,h.bi,h.q.he.1,erz,h.q.hv.1,ut,h.q.hL,d0x1,ez,z0x0]
       ·linarith only[d3x3,d5x0,h.q.hv.1,h.q.hc,h.bi,d1x0,erz,ezr,ut,h.q.hL,d0x1,h.q.hr,z0x0]
       ·rcases alignedPay with d6x0|d6x0
        ·linarith only[d5x0,h.q.hr,h.q.he.1,erz,h.q.hc,h.bi,ezr,d3x3,h.pay.pole.1,h.q.hv.1,h.q.hL,d0x1,d6x0,z0x0]
        ·linarith only[d6x0,erz,h.q.hv.2,h.q.hc,h.bi,h.q.hv.1,h.limit,h.q.he.1,ezr,ut,h.q.hL,d0x1,h.q.hr,z0x0]
       ·rcases alignedPay with d6x0|d6x0
        ·linarith only[d5x0,h.q.hr,d3x3,h.q.he.1,h.q.hc,h.bi,ezr,erz,h.pay.pole.1,h.q.hv.1,h.q.hL,d0x1,d6x0,z0x0]
        ·linarith only[d6x0,h.q.he.1,h.limit,erz,h.q.hc,h.bi,d1x0,h.q.hv.2,h.q.hv.1,ut,h.q.hL,d0x1,h.q.hr,z0x0]
      ·rcases h.zero67 with d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
       ·exfalso;linarith only[d5x0,d1x0]
       ·exfalso;linarith only[d3x1,d5x0]
       ·linarith only[h.q.hr,erz,h.q.he.1,d3x2,h.q.hi,h.q.hc,h.bi,d4x0,d5x0,d1x0,ut,h.q.hL,d0x1,z0x0]
       ·linarith only[d5x1,d4x0,h.q.hv.1,h.q.hr,h.q.hc,h.bi,h.q.he.1,ezr,ut,h.q.hL,d0x1,erz,z0x0]
       ·linarith only[d3x3,d5x0,h.q.hr,h.q.hc,h.bi,h.q.he.1,h.q.hv.1,ezr,ut,h.q.hL,d0x1,erz,z0x0]
       ·linarith only[d5x0,d4x0,ezr,h.q.hv.1,h.q.hc,h.bi,d3x3,h.q.he.1,h.pay.pole.1,re,h.q.hL,d0x1,erz,z0x0]
       ·linarith only[d5x0,d4x0,h.q.hi,h.q.hv.1,d3x2,h.q.hc,h.bi,d1x0,ezr,ut,h.q.hL,d0x1,erz,z0x0]
     ·linarith only[d3x3,d1x0,ez,h.q.hr,erz,h.q.hc,h.bi,d3x2,h.q.hv.1,re,ut,h.q.hL,d0x1,z0x0]
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·rcases h.alignedZero73 d3x0 d3x1 with ⟨d5x0,alignedPay⟩|⟨⟨d5x0,d5x1⟩,alignedPay⟩|⟨d5x0,alignedPay⟩|⟨d5x0,alignedPay⟩|⟨d5x0,alignedPay⟩
       ·rcases alignedPay with d6x0|d6x0
        ·linarith only[hz.hw,ut,h.q.he.1,h.q.hc,h.bi,d5x0,h.q.hr,d1x0,erz,h.q.hL,d0x1,d6x0,z0x0]
        ·linarith only[h.limit,d6x0,h.q.hv.1,h.q.hr,h.q.hc,h.bi,h.q.he.1,h.q.hv.2,d1x0,ut,h.q.hL,d0x1,erz,z0x0]
       ·rcases alignedPay with d6x0|⟨d6x0,d6x1⟩
        ·linarith only[d5x1,h.q.hr,h.q.he.1,h.q.hc,h.bi,ezr,erz,h.pay.pole.1,h.q.hv.1,h.q.hL,d0x1,d6x0,z0x0]
        ·linarith only[d6x1,h.q.hr,h.limit,h.q.he.1,h.q.hc,h.bi,ezr,erz,h.pay.pole.1,h.q.hv.1,h.q.hL,d0x1,h.q.hv.2,z0x0]
       ·linarith only[d3x3,d5x0,h.q.hv.1,hz.hw,h.q.hc,h.bi,erz,h.q.hr,d1x0,ut,h.q.hL,d0x1,h.q.hv.2,z0x0]
       ·rcases alignedPay with d6x0|d6x0
        ·linarith only[d5x0,h.q.hr,h.q.he.1,erz,h.q.hc,h.bi,ezr,d3x3,h.pay.pole.1,h.q.hv.1,h.q.hL,d0x1,d6x0,z0x0]
        ·linarith only[d6x0,re,h.q.hv.1,h.q.hr,h.q.hc,h.bi,erz,h.limit,d1x0,ut,h.q.hL,d0x1,h.q.hv.2,z0x0]
       ·rcases alignedPay with d6x0|d6x0
        ·linarith only[d5x0,h.q.hr,h.q.he.1,erz,h.q.hc,h.bi,ezr,d3x3,h.pay.pole.1,h.q.hv.1,h.q.hL,d0x1,d6x0,z0x0]
        ·linarith only[d6x0,hz.hw,h.q.hv.1,h.q.hr,h.q.hc,h.bi,erz,h.limit,d1x0,ut,h.q.hL,d0x1,h.q.hv.2,z0x0]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
       linarith only[d3x3,erz,ez,av,h.q.hc,h.bi,h.q.hi,vr,uv,ut,h.q.hL,d0x1,d4x1,z0x0]
     ·rcases h.alignedZero73 d3x0 d3x1 with ⟨d4x0,alignedPay⟩|⟨⟨d4x0,d4x1⟩,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩
      ·rcases alignedPay with d5x0|d5x0
       ·linarith only[ut,h.q.he.1,h.q.hc,h.bi,h.q.hr,d4x0,hz.hw,d1x0,erz,h.q.hL,d0x1,d5x0,z0x0]
       ·linarith only[h.limit,d5x0,erz,ez,h.q.hc,h.bi,h.q.hv.1,h.q.hr,d1x0,ut,h.q.hL,d0x1,h.q.he.1,z0x0]
      ·rcases alignedPay with d5x0|⟨d5x0,d5x1⟩
       ·linarith only[d4x1,h.q.hr,h.q.he.1,h.q.hc,h.bi,ezr,erz,h.pay.pole.1,h.q.hv.1,h.q.hL,d0x1,d5x0,z0x0]
       ·linarith only[d5x1,h.q.hr,h.limit,h.q.he.1,h.q.hc,h.bi,ezr,erz,h.pay.pole.1,h.q.hv.1,h.q.hL,d0x1,h.q.hv.2,z0x0]
      ·linarith only[d3x3,d4x0,h.q.hv.1,hz.hw,h.q.hc,h.bi,erz,h.q.hr,d1x0,ut,h.q.hL,d0x1,h.q.hv.2,z0x0]
      ·rcases alignedPay with d5x0|d5x0
       ·linarith only[d4x0,erz,h.q.he.1,h.q.hr,h.q.hc,h.bi,ezr,d3x3,h.pay.pole.1,h.q.hv.1,h.q.hL,d0x1,d5x0,z0x0]
       ·linarith only[d5x0,h.q.hr,h.q.hv.1,re,h.q.hc,h.bi,erz,h.limit,d1x0,ut,h.q.hL,d0x1,h.q.hv.2,z0x0]
      ·rcases alignedPay with d5x0|d5x0
       ·linarith only[d4x0,erz,h.q.he.1,h.q.hr,h.q.hc,h.bi,ezr,d3x3,h.pay.pole.1,h.q.hv.1,h.q.hL,d0x1,d5x0,z0x0]
       ·linarith only[d5x0,h.q.hr,h.q.hv.2,hz.hw,h.q.hc,h.bi,erz,h.limit,d1x0,ut,h.q.hL,d0x1,h.q.hv.1,z0x0]
   ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
    ·exfalso;linarith only[d1x0,d2x0]
    ·linarith only[h.pay.floor,h.q.hv.1,ezr,h.q.hv.2,h.q.hc,h.bi,erz,d2x1,av,hz.hw,h.q.hL,d0x1,h.q.hr,z0x0]
  ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1⟩
   ·rcases h.fix with d1x0|⟨d1x0,d1x1,d1x2⟩
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·exfalso;linarith only[d2x0,d1x0]
     ·linarith only[rb,h.limit,ez,ezr,d1x0,h.q.hc,h.bi,d2x1,uv,h.q.he.1,h.q.hL,d0x1,h.q.hi,z0x0]
     ·linarith only[d2x3,erz,h.q.hv.1,h.q.hv.2,h.q.hc,h.bi,hz.hw,h.q.hr,d1x0,ut,h.q.hL,d0x1,h.limit,z0x0]
     ·linarith only[d2x3,ezr,h.q.hv.1,erz,h.q.hc,h.bi,h.q.hi,h.q.he.2,h.pay.pole.1,un,h.q.hL,d0x1,h.limit,z0x0]
     ·linarith only[d2x3,d1x0,ez,h.q.hr,erz,h.q.hc,h.bi,d2x2,h.q.hv.1,re,ut,h.q.hL,d0x1,z0x0]
     ·linarith only[d2x3,erz,ez,ezr,h.q.he.1,h.q.hc,h.bi,h.limit,h.pay.pole.1,un,h.q.hL,d0x1,h.q.hi,z0x0]
     ·linarith only[d2x3,erz,ez,ezr,h.q.he.2,h.q.hc,h.bi,h.limit,h.pay.pole.1,un,h.q.hL,d0x1,h.q.hi,z0x0]
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·linarith only[h.pay.floor,hz.hw,h.q.hr,h.q.hv.2,ezr,h.q.hc,h.bi,erz,d2x1,h.q.hv.1,av,h.q.hL,d0x1,z0x0]
  ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1⟩
   ·linarith only[rb,hz.hw,ez,az,h.pay.floor,h.q.hc,h.bi,erz,h.q.hv.1,h.q.hr,ezr,h.q.hL,d0x1,z0x0]
  ·have mixZ:=pickZero73_4 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[ez,kwz,h.q.hc,h.bi,h.q.hi,uk,h.pay.pos,uv,ut,h.q.hL,d0x2,kz,z0x0]
   ·linarith only[ez,kwz,h.q.hc,h.bi,h.q.hi,uk,h.pay.pos,uv,ut,h.q.hL,d0x2,kz,z0x0]
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases splitGap53 h.q.hp (by decide) (15) with d2x0|d2x0
     ·exfalso;linarith only[kwz,d2x0,h.q.hv.1,ez,d0x0]
     ·linarith only[d2x0,d1x0,h.q.hc,h.bi,h.so,h.q.hi,h.pay.pos,uk,ut,h.q.hL,d0x1,h.q.he.2,d0x0]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     linarith only[ut,ez,kwz,h.q.hi,h.q.hc,h.bi,kz,h.pay.pos,uv,h.q.hL,d0x1,d1x0,d0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·obtain ⟨d0x0,d0x1⟩:=jointFarLeft73 mix z0x0
   rcases hf with d1x0|d1x0
   ·linarith only[h.q.hi,d1x0,ie,uk,h.so,h.q.hc,h.bi,h.pay.pos,uv,ut,h.q.hL,d0x1,h.q.he.2,hg]
   ·linarith only[z0x0,d1x0,ie,h.so,h.q.ha,h.q.hc,h.b0,h.q.he.1,h.q.hi,h.pay.pos,av,ut,h.q.hL,d0x1,hg]
  ·obtain ⟨d0x0,d0x1,d0x2⟩:=jointFarOne73 mix z0x0 (by decide)
   rcases hf with d1x0|d1x0
   ·linarith only[h.so,z0x0,h.q.hi,h.q.hc,h.b0,ie,d1x0,h.pay.pos,uv,ut,h.q.hL,d0x2,h.q.he.1,hg]
   ·linarith only[h.so,z0x0,h.q.hv.1,h.q.he.1,h.q.hi,h.q.hc,h.b0,av,d1x0,h.pay.pos,h.pay.pole.1,un,h.q.hL,d0x2,hg]
  ·rcases jointFarTwo73 mix z0x0 hp (by decide) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[h.pay.pos,h.so,ie,her,gr,h.b0,uv,h.q.hi,h.q.hc,ut,d0x1,d0x2,um,ef]
   ·linarith only[hw,h.pay.floor,ie,h.q.he.2,her,gr,h.bi,av,cm,h.q.hi,uv,ut,h.q.hL,d0x1,d0x0]
  ·obtain ⟨d0x0,d0x1⟩:=jointFarRest73 mix z0x0 (by decide) (by decide)
   linarith only[hw,h.pay.floor,ie,av,h.q.he.2,her,gr,h.bi,ut,cm,uv,h.q.hi,h.q.hL,d0x1,z0x0]
  ·obtain ⟨d0x0,d0x1⟩:=jointFarRest73 mix z0x0 (by decide) (by decide)
   linarith only[hw,h.pay.floor,ie,av,h.q.he.2,her,gr,h.bi,uv,cm,h.q.hi,ut,h.q.hL,d0x1,z0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  rcases h.step hg with g0x0|g0x0
  ·obtain ⟨M,nu,lmu,xmu,nuq,paired⟩:=commonBands73 (by decide) g0x0 cost mix mix (by decide) (by decide) (by decide)
   simp only[Mode53.spec,gSpec45,pSpec45,TSpec62,psiSpec] at paired
   rcases paired with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·obtain ⟨d0x0,d0x1⟩:=mixCell
    rcases nu with d1x0|d1x0
    ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d1x0,h.q.hc,h.b0,ie,h.q.hi,h.pay.pos,av,ut,d0x0,d0x1,lmu,hg]
    ·linarith only[h.so,hk,h.q.hi,d1x0,h.q.hc,h.b0,ie,h.pay.pos,uv,ut,d0x0,d0x1,lmu,h.q.he.1,hg]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixCell
    rcases nu with d1x0|d1x0
    ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d1x0,h.q.hc,h.b0,ie,h.q.hi,h.pay.pos,av,ut,d0x0,hg,d0x3,wax1]
    ·linarith only[h.so,hk,h.q.hi,d1x0,h.q.hc,h.b0,ie,h.pay.pos,uv,ut,d0x0,hg,d0x3,h.q.he.1,wax1]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixCell
    rcases nu with d1x0|d1x0
    ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d0x0,h.q.hc,h.b0,ie,h.q.hi,h.pay.pos,av,ut,hg,d1x0,d0x3,lmu]
    ·linarith only[h.so,hk,h.q.hi,d0x0,h.q.hc,h.b0,ie,h.pay.pos,uv,ut,hg,d1x0,d0x3,lmu,h.q.he.1]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    linarith only[ur,re,h.q.hs,ie,g0x0,h.b0,h.so,h.q.hi,h.pay.pos,hk,ut,cm,d0x2,wax0]
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d0x0,h.q.hi,h.b0,ie,cm,h.pay.pos,av,ut,y2,hL,lmu2,g0x0]
   ·linarith only[h.so,hk,h.q.hi,d0x0,ie,h.b0,h.q.he.1,cm,h.pay.pos,ut,y2,rv,lmu2,ur,g0x0]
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
   simp only[Mode53.spec,gSpec45,pSpec45,TSpec62,psiSpec] at paired
   rcases paired with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,_⟩|⟨⟨wax0,wax1⟩,mixCell,_⟩
   ·exfalso;linarith only[hw,high.eq,h.b0,h.q.hv.2,h.q.hv.1,h.so,h.q.ha,wax0,hg]
   ·exfalso;linarith only[h.q.hv.1,h.q.ha,h.q.hv.2,wax0,h.b0,hw,h.so,high.eq,hg]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    linarith only[hw,h.q.hv.1,ut,av,ie,h.so,h.q.hc,h.b0,h.q.ha,hg,high.eq,h.pay.pos,wax1,d0x2,wax0]
   ·obtain ⟨d0x0,d0x1⟩:=mixCell
    rcases step53 r (57) with d1x0|d1x0
    ·linarith only[ie,high.eq,h.q.hv.1,h.q.ha,h.so,h.q.hc,h.b0,d1x0,hg,h.pay.pos,av,ut,h.q.hL,d0x1,wax0]
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 k (35) with d4x0|d4x0
       ·rcases step53 e (0) with d5x0|d5x0
        ·exfalso;linarith only[h.so,d4x0,d1x0,h.b0,d5x0,h.q.hv.1,ie,wax0]
        ·linarith only[h.pay.pos,h.q.hv.1,h.so,d2x0,d4x0,d1x0,g0x0,h.b0,d5x0,cm,ut,h.q.hL,d0x1,wax0]
       ·linarith only[cm,d1x0,h.q.hi,d2x0,h.pay.pos,g0x0,h.bi,d4x0,d3x0,wax0,ut,h.q.hL,d0x1,ie]
      ·linarith only[d3x0,h.so,hg,d2x0,h.q.hi,h.pay.pos,h.q.hc,h.b0,d3x1,wax0,high.eq,ut,h.q.hL,d0x1,ie]
     ·linarith only[h.pay.pos,h.so,d2x1,h.q.he.1,h.q.hi,h.q.hc,h.b0,wax0,d2x2,hg,high.eq,h.q.hv.1,h.q.hL,d0x1,uv]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixCell
    linarith only[h.q.hv.1,high.eq,h.b0,h.so,h.q.he.1,h.q.hi,h.q.hc,av,h.pay.pos,hg,h.pay.pole.1,un,wax1,d0x3,wax0]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    rcases splitGap53 h.q.hp (by decide) (22) with d1x0|d1x0
    ·rcases step53 r (44) with d2x0|d2x0
     ·exfalso;linarith only[h.q.hv.2,h.q.hv.1,h.so,d2x0,h.q.ha,high.eq,h.b0,hg,wax0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
       ·linarith only[d2x0,high.eq,h.pay.pos,d4x0,la,h.q.hc,h.b0,d3x0,d1x0,hg,ut,h.q.hL,d0x2,wax0]
       ·exfalso;linarith only[h.q.he.2,high.eq,h.so,d4x2,h.q.hv.1,h.b0,hg,d1x0,h.q.hv.2,wax0]
      ·exfalso;linarith only[h.q.he.2,high.eq,d3x1,d3x3,hg,d1x0,wax0]
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·linarith only[d1x0,ie,g0x0,cm,h.b0,h.pay.pos,h.q.he.1,h.q.hi,h.so,ut,h.q.hL,d0x2,d2x0,wax0]
     ·rcases step53 r (46) with d3x0|d3x0
      ·exfalso;linarith only[h.b0,high.eq,h.so,d2x2,ie,d3x0,d1x0,h.q.hv.1,hg,wax0]
      ·linarith only[d3x0,h.pay.pos,d2x1,h.so,h.q.he.1,g0x0,uv,cm,h.q.hi,h.b0,d2x0,h.q.hL,d0x2,wax0]
   ·obtain ⟨d0x0,d0x1,d0x2,_⟩:=mixCell
    rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
      ·exfalso;linarith only[d2x0,d3x0]
      ·rcases splitGap53 h.q.hp (by decide) (21) with d4x0|d4x0
       ·rcases splitGap53 h.modT (by decide) (23) with d5x0|d5x0
        ·rcases step53 r (42) with d6x0|d6x0
         ·exfalso;linarith only[ie,hg,h.q.ha,h.q.hv.1,lm,d6x0,h.q.hv.2]
         ·rcases h.uCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4⟩
          ·rcases splitGap53 h.modT (by decide) (22) with d8x0|d8x0
           ·rcases step53 k (53) with d9x0|d9x0
            ·linarith only[d1x0,cm,d9x0,d6x0,lm,g0x0,h.bi,d8x0,d3x1,high.eq,d4x0,d7x0,wax1,d0x2,wax0]
            ·linarith only[d8x0,h.q.hi,d4x0,wax0,d1x0,h.q.hc,h.bi,h.q.ha,d3x1,high.eq,d9x0,av,wax1,d0x2,d6x0]
           ·rcases step53 k (53) with d9x0|d9x0
            ·rcases step53 b (0) with d10x0|d10x0
             ·linarith only[d9x0,d5x0,cm,d4x0,high.eq,lm,g0x0,d10x0,d1x0,d3x1,d7x0,wax1,d0x2,d6x0,wax0]
             ·linarith only[d6x0,d5x0,d10x0,d1x0,high.eq,lm,g0x0,cm,h.bi,d3x1,ie,d7x0,wax1,d0x2,wax0]
            ·linarith only[d9x0,d5x0,h.q.he.2,high.eq,h.q.hi,h.q.hc,h.bi,av,d3x1,hg,un,wax1,d0x2,d4x0,wax0]
          ·exfalso;linarith only[h.q.hv.2,hg,d4x0,lm,h.q.hv.1,d7x2,h.q.he.2]
        ·rcases step53 r (42) with d6x0|d6x0
         ·exfalso;linarith only[h.q.hv.1,h.q.ha,d6x0,hg,lm,h.q.hv.2,ie]
         ·rcases h.uCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4⟩
          ·rcases step53 p (30) with d8x0|d8x0
           ·rcases step53 b (0) with d9x0|d9x0
            ·rcases step53 i (0) with d10x0|d10x0
             ·exfalso;linarith only[high.eq,d10x0,d8x0,lm,g0x0,d6x0,d4x0,h.pay.floor,wax0]
             ·rcases step53 T (99) with d11x0|d11x0
              ·rcases step53 k (52) with d12x0|d12x0
               ·exfalso;linarith only[d12x0,ie,high.eq,lm,g0x0,h.q.hv.1,h.q.hv.2,wax0]
               ·exfalso;linarith only[h.q.he.2,d11x0,d12x0,d10x0,g0x0,d3x1,high.eq,d8x0,un,d4x0,wax0]
              ·rcases step53 k (52) with d12x0|d12x0
               ·exfalso;linarith only[h.q.hv.2,ie,lm,g0x0,h.q.hv.1,d12x0,high.eq,wax0]
               ·linarith only[d10x0,cm,ie,high.eq,d12x0,d1x0,g0x0,d9x0,wax0,d3x1,h.pay.floor,d6x0,wax1,d0x2,d7x0]
            ·rcases step53 T (99) with d10x0|d10x0
             ·rcases step53 k (52) with d11x0|d11x0
              ·exfalso;linarith only[d11x0,high.eq,lm,g0x0,ie,h.q.hv.1,h.q.hv.2,wax0]
              ·exfalso;linarith only[h.q.he.2,d10x0,d11x0,h.bi,g0x0,wax0,d3x1,high.eq,d8x0,un,d4x0,d9x0]
             ·rcases step53 k (52) with d11x0|d11x0
              ·exfalso;linarith only[h.q.hv.2,ie,lm,g0x0,h.q.hv.1,d11x0,high.eq,wax0]
              ·linarith only[h.q.hv.2,cm,ie,high.eq,d11x0,h.bi,g0x0,wax0,d9x0,d3x1,h.pay.floor,d6x0,wax1,d0x2,d7x0]
           ·rcases step53 b (0) with d9x0|d9x0
            ·rcases step53 i (0) with d10x0|d10x0
             ·rcases step53 k (53) with d11x0|d11x0
              ·exfalso;linarith only[high.eq,d4x0,d11x0,d10x0,lm,g0x0,d6x0,wax0]
              ·linarith only[cm,d5x0,high.eq,h.q.hi,d1x0,g0x0,h.bi,d7x0,d6x0,h.pay.floor,d11x0,wax1,d0x2,d4x0,wax0]
             ·linarith only[d8x0,d5x0,ie,d10x0,g0x0,d9x0,h.q.hv.2,lm,d6x0,high.eq,d7x0,wax1,d0x2,cm,wax0]
            ·rcases step53 k (52) with d10x0|d10x0
             ·exfalso;linarith only[h.q.hv.2,lm,g0x0,d10x0,h.q.hv.1,high.eq,ie,wax0]
             ·linarith only[d8x0,d9x0,h.bi,high.eq,cm,g0x0,wax0,h.q.hv.2,d3x1,ie,d10x0,d7x0,wax1,d0x2,d6x0]
          ·exfalso;linarith only[d7x2,hg,h.q.he.2,lm,h.q.hv.2,d4x0,h.q.hv.1]
       ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
        ·rcases step53 k (53) with d6x0|d6x0
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d7x0|d7x0
          ·exfalso;linarith only[h.q.hv.1,d6x0,ie,ay,high.eq,g0x0,d4x0,d7x0,lm,wax0]
          ·rcases splitGap53 h.modT (by decide) (22) with d8x0|d8x0
           ·linarith only[h.q.hv.1,cm,d7x0,high.w5,ie,lm,g0x0,h.bi,ya,d3x1,d8x0,d5x0,wax1,d0x2,d6x0,wax0]
           ·rcases step53 r (44) with d9x0|d9x0
            ·exfalso;linarith only[d7x0,d9x0,ya,ie,lm,h.q.hv.1,hg,d4x0]
            ·linarith only[d9x0,high.eq,high.w5,cm,d6x0,g0x0,h.bi,h.q.hv.1,d3x1,h.pay.floor,d5x0,wax1,d0x2,ie,wax0]
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d7x0|d7x0
          ·linarith only[h.pay.floor,h.q.hi,d7x0,h.q.he.1,ay,high.eq,g0x0,h.bi,ie,d3x1,wax0,d5x0,wax1,d0x2,d4x0,cm]
          ·rcases step53 T (91) with d8x0|d8x0
           ·linarith only[d8x0,h.q.hi,wax0,ya,high.eq,g0x0,h.bi,d1x0,d3x1,d7x0,d6x0,d5x0,wax1,d0x2,h.q.he.1,cm]
           ·linarith only[d6x0,d8x0,h.q.hi,d4x0,d5x0,high.eq,g0x0,h.bi,h.q.he.1,h.pay.floor,d1x0,wax1,d0x2,cm,wax0]
        ·rcases step53 k (53) with d6x0|d6x0
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d7x0|d7x0
          ·exfalso;linarith only[h.q.hv.1,d6x0,lm,high.eq,g0x0,ay,d7x0,d4x0,ie,wax0]
          ·rcases step53 r (44) with d8x0|d8x0
           ·exfalso;linarith only[h.q.hv.1,ie,d7x0,lm,ya,d8x0,hg,d4x0]
           ·rcases step53 e (0) with d9x0|d9x0
            ·exfalso;linarith only[h.q.hv.1,high.w5,g0x0,d6x0,ie,d9x0,d8x0,wax0]
            ·linarith only[high.eq,cm,high.w5,h.pay.floor,d8x0,g0x0,h.bi,d9x0,d3x1,d1x0,um,wax1,d0x2,d6x0,wax0]
         ·rcases step53 r (44) with d7x0|d7x0
          ·exfalso;linarith only[wax0,d5x2,high.eq,d7x0,d6x0,hg]
          ·rcases splitGap53 h.q.hp (by decide) (22) with d8x0|d8x0
           ·linarith only[h.pay.floor,h.q.hi,wax0,cm,g0x0,h.bi,uv,d3x1,d8x0,d6x0,d5x0,wax1,d0x2,d7x0,high.eq]
           ·linarith only[h.pay.floor,h.q.hi,wax0,h.q.he.1,high.eq,d8x0,h.bi,uv,d3x1,d6x0,g0x0,d5x0,wax1,d0x2,cm]
     ·rcases splitGap53 h.q.hp (by decide) (21) with d3x0|d3x0
      ·rcases step53 r (42) with d4x0|d4x0
       ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,d2x1,d4x0,lm,hg,high.eq,h.q.ha]
       ·rcases step53 p (158) with d5x0|d5x0
        ·exfalso;linarith only[d2x3,high.eq,h.q.hv.2,h.q.hv.1,g0x0,d2x1,h.q.he.2,d5x0,d3x0,wax0]
        ·rcases step53 k (53) with d6x0|d6x0
         ·linarith only[high.eq,d3x0,d6x0,h.q.hv.2,d4x0,g0x0,h.bi,cm,d5x0,d2x2,d2x0,ut,wax1,d0x2,wax0]
         ·linarith only[d2x3,d3x0,h.q.hi,av,h.q.he.2,hg,h.q.hc,h.bi,d6x0,high.eq,h.pay.pole.1,un,wax1,d0x2,wax0]
      ·rcases h.highCash64 high with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·exfalso;linarith only[d4x0,d2x0]
       ·linarith only[d2x3,h.q.he.1,h.q.hi,d3x0,g0x0,h.bi,cm,high.eq,ie,d2x0,ut,wax1,d0x2,d4x0,wax0]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·exfalso;linarith only[d4x1,d5x0,ay]
        ·rcases step53 p (189) with d6x0|d6x0
         ·linarith only[d4x3,d2x1,d6x0,d1x0,ie,g0x0,h.bi,cm,d3x0,d2x0,ut,wax1,d0x2,high.eq,wax0]
         ·linarith only[d2x1,high.eq,d1x0,d3x0,g0x0,h.bi,d4x1,d6x0,h.q.hi,d2x0,ut,wax1,d0x2,cm,wax0]
       ·linarith only[d4x3,cm,d2x1,high.eq,d3x0,g0x0,h.bi,d1x0,d4x2,d2x0,ut,wax1,d0x2,h.q.hi,wax0]
     ·rcases step53 k (53) with d3x0|d3x0
      ·exfalso;linarith only[lm,d3x0,g0x0,h.q.he.2,d2x1,d1x0,high.eq,wax0]
      ·linarith only[d2x3,hg,d2x2,h.q.he.2,h.q.hi,h.q.hc,h.bi,d3x0,d1x0,d2x0,ut,wax1,d0x2,high.eq,wax0]
     ·linarith only[d2x3,lm,h.q.hi,high.eq,d2x1,g0x0,h.bi,cm,ie,h.q.he.1,d2x0,ut,wax1,d0x2,wax0]
     ·linarith only[d2x3,cm,h.q.he.1,d2x1,ie,high.eq,g0x0,h.bi,h.q.hi,lm,d2x0,ut,wax1,d0x2,wax0]
    ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·exfalso;linarith only[d2x0,d1x4]
     ·linarith only[d2x3,d1x0,high.w2,h.q.hi,ie,high.eq,g0x0,h.bi,cm,uv,ut,wax1,d0x2,d1x1,wax0]
     ·exfalso;linarith only[h.q.hi,d1x0,d2x2,h.q.he.2,high.w2,d1x1]
     ·exfalso;linarith only[d1x0,high.w2,ie,d2x1,d1x1]
     ·exfalso;linarith only[d2x1,ie,d1x0,high.w2,d1x1]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨d0x0,d0x1⟩:=mixCell
     rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
      ·exfalso;linarith only[d1x0,d2x0]
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·rcases splitGap53 h.q.hp (by decide) (21) with d4x0|d4x0
        ·rcases splitGap53 h.modT (by decide) (55) with d5x0|d5x0
         ·rcases step53 r (42) with d6x0|d6x0
          ·exfalso;linarith only[ie,hg,h.q.ha,h.q.hv.1,h.q.hv.2,lm,d6x0]
          ·linarith only[h.pay.floor,cm,d3x0,d6x0,d4x0,g0x0,h.bi,d5x0,d2x1,lm,high.eq,av,h.q.hL,d0x1,wax0]
         ·rcases step53 r (42) with d6x0|d6x0
          ·exfalso;linarith only[lm,d6x0,h.q.hv.1,h.q.hv.2,h.q.ha,ie,hg]
          ·linarith only[lm,d6x0,d3x0,h.pay.floor,g0x0,h.bi,d4x0,d2x1,cm,av,high.eq,h.q.hL,d0x1,h.q.hv.2,wax0]
        ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
         ·rcases step53 k (69) with d6x0|d6x0
          ·linarith only[h.q.hv.1,cm,high.eq,ie,h.pay.floor,g0x0,h.bi,d4x0,d2x1,d6x0,d5x0,h.q.hL,d0x1,lm,wax0]
          ·linarith only[h.pay.floor,h.q.hi,eq7,high.eq,g0x0,h.bi,d3x0,d2x1,h.q.he.1,d6x0,d5x0,h.q.hL,d0x1,d4x0,cm]
         ·rcases step53 k (69) with d6x0|d6x0
          ·linarith only[h.q.hv.1,cm,high.eq,h.pay.floor,lm,g0x0,h.bi,d2x1,d6x0,d4x0,um,h.q.hL,d0x1,ie,wax0]
          ·linarith only[h.pay.floor,h.q.hi,eq7,high.eq,g0x0,h.bi,uv,d2x1,d6x0,av,d5x0,h.q.hL,d0x1,h.q.he.1,cm]
       ·exfalso;linarith only[d3x4,d1x0]
     ·rcases splitGap53 h.q.hp (by decide) (21) with d2x0|d2x0
      ·rcases step53 r (42) with d3x0|d3x0
       ·exfalso;linarith only[lm,h.q.hv.2,d1x1,d3x0,h.q.hv.1,hg,high.eq,h.q.ha]
       ·linarith only[d1x3,high.w2,d3x0,high.eq,ie,d1x2,g0x0,h.bi,cm,d1x0,ut,h.q.hL,d0x1,d2x0,wax0]
      ·linarith only[d1x3,d1x1,h.q.hi,ie,d1x2,g0x0,h.bi,cm,high.eq,d1x0,ut,h.q.hL,d0x1,d2x0,wax0]
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·linarith only[d1x3,cm,h.q.ha,lm,g0x0,h.bi,h.q.hi,d1x1,d2x0,d1x0,ut,h.q.hL,d0x1,high.eq,wax0]
      ·exfalso;linarith only[h.q.hi,d1x2,high.w2,h.q.he.2,d2x0,d2x1]
     ·linarith only[d1x3,h.q.hi,cm,high.eq,d1x1,g0x0,h.bi,h.q.he.1,lm,d1x0,ut,h.q.hL,d0x1,ie,wax0]
     ·linarith only[d1x3,h.q.he.1,cm,d1x1,high.eq,g0x0,h.bi,h.q.hi,lm,d1x0,ut,h.q.hL,d0x1,ie,wax0]
    ·obtain ⟨d0x0,d0x1⟩:=mixCell
     linarith only[ge8,h.pay.floor,high.eq,lm,h.q.hi,ie,g0x0,h.bi,cm,high.w2,av,ut,h.q.hL,d0x1,uv]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.hi,high.eq,h.q.he.1,g0x1,h.q.ha,d0x0,h.b0,ie,h.so,h.pay.pos,av,ut,h.q.hL,y2,g0x0]
   ·linarith only[h.so,h.q.hi,av,g0x1,high.eq,h.q.he.1,h.b0,h.pay.pos,g0x0,h.q.hv.1,h.pay.pole.1,un,d0x1,y2,d0x0]
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·linarith only[d2x1,g0x1,h.pay.floor,d1x0,lm,high.w2,h.bi,ie,high.eq,h.q.he.1,g0x0,av,h.q.hL,y2,d0x0]
     ·linarith only[d2x3,d1x0,h.q.he.1,g0x1,lm,high.eq,d2x1,h.bi,g0x0,h.q.ha,d2x0,ut,h.q.hL,y2,d0x0]
     ·linarith only[d2x3,g0x1,g0x0,h.q.ha,high.eq,h.bi,h.q.hi,d2x1,lm,d2x0,ut,h.q.hL,y2,d1x0,d0x0]
     ·linarith only[d2x3,lm,h.q.hi,high.eq,ie,d2x1,h.bi,g0x1,g0x0,h.q.he.1,d2x0,ut,h.q.hL,y2,d0x0]
     ·linarith only[d2x3,g0x1,g0x0,h.q.he.1,high.eq,h.q.hi,h.bi,ie,d2x1,lm,d2x0,ut,h.q.hL,y2,d0x0]
    ·linarith only[d0x0,h.pay.floor,h.q.hi,g0x1,high.eq,h.bi,ie,g0x0,high.w2,uv,ut,h.q.hL,y2,d1x1,d1x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[h.q.hi,g0x1,h.q.he.1,d0x0,h.q.ha,high.eq,h.b0,ie,h.so,h.pay.pos,av,ut,h.q.hL,y2,g0x0]
   ·linarith only[h.pay.pos,g0x1,h.q.hi,av,h.q.he.1,high.eq,high.w2,h.b0,h.q.hv.1,h.q.ha,h.pay.pole.1,h.so,d0x1,y2,g0x0]
   ·linarith only[d0x0,g0x0,h.q.hi,lm,high.eq,ie,h.pay.floor,h.bi,cm,high.w2,av,ut,h.q.hL,y2,uv]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,high.eq,h.q.he.1,h.q.hi,g0x1,lm,h.b0,ie,h.so,h.pay.pos,h.pay.pole.1,un,h.q.hL,y2,cm]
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
theorem wide71PriceProofP6463x337r1:Rules53 .p 64 ⟨7284744809,3000,-13145795054,2862786722,3876555665,-6739341987,-2124628569,169855725,230870481,120,52013241,200,-1620938111,19207723139,44860150,66241922,220116717⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·rcases splitGap53 h.modT (by decide) (0) with d1x0|d1x0
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,av,ay,ez,ezr,az,z0x0,z0x1,z0x2,z0x3,d0x0,d1x0]
    ·rcases step53 r (0) with d2x0|d2x0
     ·rcases step53 k (-1) with d3x0|d3x0
      ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hr,h.so,h.cz,h.pay.pos,yn,ez,ezr,z0x0,z0x1,z0x2,z0x3,d1x0,d3x0]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pos,re,un,yn,ezr,z0x0,z0x1,z0x2,z0x3,d1x0,d2x0,d3x0]
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases step53 e (0) with d5x0|d5x0
        ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,yn,z0x0,z0x1,z0x2,z0x3,d1x0,d2x0,d3x0,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.cz,h.pay.pos,yn,ez,erz,z0x0,z0x1,z0x2,z0x3,d1x0,d2x0,d3x0,d5x0]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        exfalso;linarith only[d0x0,d4x4]
      ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,ay,ez,ezr,az,z0x0,z0x1,z0x2,z0x3,d1x0,d3x0,d3x2]
   ·rcases step53 r (0) with d1x0|d1x0
    ·rcases step53 k (-1) with d2x0|d2x0
     ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hr,h.so,h.cz,h.pay.pos,ut,ay,ez,z0x0,z0x1,z0x2,z0x3,d0x0,d0x1,d2x0]
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,re,un,yn,ezr,z0x0,z0x1,z0x2,z0x3,d1x0,d2x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
      ·linarith only[h.q.hc,h.q.he.2,h.bi,h.cz,h.pay.pos,ut,ay,erz,z0x0,z0x1,z0x2,z0x3,d0x0,d0x1,d1x0,d2x0,d3x0]
      ·rcases step53 e (0) with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ut,z0x0,z0x1,z0x2,z0x3,d0x0,d1x0,d2x0,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.cz,h.pay.pos,ut,ez,erz,z0x0,z0x1,z0x2,z0x3,d0x0,d1x0,d3x0,d4x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,yn,z0x0,z0x1,z0x2,z0x3,d0x1,d2x0,d2x1,d2x5,ve,vr]
   ·linarith only[h.q.hc,h.bi,h.so,h.cz,h.pay.pos,ut,yn,ez,erz,kz,z0x0,z0x1,z0x2,z0x3,d0x0,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ut,yn,ez,erz,z0x0,z0x1,z0x2,z0x3,d0x0,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ut,yn,ez,erz,z0x0,z0x1,z0x2,z0x3,d0x0,d0x1,d0x2]
   ·linarith only[h.q.hc,h.bi,h.so,h.cz,h.pay.pos,ut,ay,ez,erz,z0x0,z0x1,z0x2,z0x3,d0x0,d0x1,d0x2,d0x3]
   ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.cz,ut,ay,ez,erz,z0x0,z0x1,z0x2,z0x3,d0x0,d0x1,d0x2,d0x3]
  ·linarith only[h.q.hc,h.bi,h.so,h.pay.pos,h.pay.pole.1,re,un,yn,ez,ezr,erz,z0x0,z0x1,z0x2,z0x3,z0x4]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pos,um,ut,ay,ez,az,hz.hw,z0x0,z0x1,d0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.cz,av,yn,ez,ezr,erz,hz.hw,z0x0,z0x1,d0x0,d1x1]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,av,yn,ezr,erz,hz.hw,z0x0,z0x1,d0x0,d1x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,uv,ay,ez,ezr,z0x0,z0x1,d0x0,d1x1]
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exfalso;linarith only[d1x0,d2x0]
     ·exfalso;linarith only[d1x1,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,yn,ez,erz,z0x0,z0x1,d1x0,d1x3,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ay,erz,z0x0,z0x1,d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ay,ez,erz,z0x0,z0x1,d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,yn,ez,erz,z0x0,z0x1,d1x0,d1x2,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ay,ez,erz,z0x0,z0x1,d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,yn,ay,ez,erz,z0x0,z0x1,d1x0,d2x0]
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exfalso;linarith only[d1x0,d2x0]
     ·exfalso;linarith only[d1x1,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,yn,ez,erz,z0x0,z0x1,d1x0,d1x3,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.cz,h.limit,ut,ay,ez,erz,hz.hw,z0x0,z0x1,d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ay,ez,erz,z0x0,z0x1,d1x0,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ay,ez,erz,z0x0,z0x1,d1x0,d1x3,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ay,ez,erz,z0x0,z0x1,d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ay,ez,erz,z0x0,z0x1,d1x0,d1x3,d2x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,yn,ez,erz,z0x0,z0x1,d1x0,d1x2,d1x3]
    ·rcases h.alignedZero73 d1x0 d1x1 with ⟨d2x0,alignedPay⟩|⟨⟨d2x0,d2x1⟩,alignedPay⟩|⟨d2x0,alignedPay⟩|⟨d2x0,alignedPay⟩|⟨d2x0,alignedPay⟩
     ·rcases alignedPay with d3x0|d3x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,ut,yn,ez,ezr,erz,z0x0,z0x1,d1x3,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ay,erz,z0x0,z0x1,d1x0,d3x0]
     ·rcases alignedPay with d3x0|⟨d3x0,d3x1⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.pole.1,ut,yn,ez,ezr,erz,z0x0,z0x1,d1x3,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ay,ez,erz,z0x0,z0x1,d1x0,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ay,ez,erz,z0x0,z0x1,d1x0,d1x3,d2x0]
     ·rcases alignedPay with d3x0|d3x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.pole.1,ut,yn,ez,ezr,erz,z0x0,z0x1,d1x3,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ay,ez,erz,z0x0,z0x1,d1x0,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,un,ay,ezr,erz,hz.hw,z0x0,z0x1,d1x3,d2x0]
    ·rcases h.alignedZero73 d1x0 d1x1 with ⟨d2x0,alignedPay⟩|⟨⟨d2x0,d2x1⟩,alignedPay⟩|⟨d2x0,alignedPay⟩|⟨d2x0,alignedPay⟩|⟨d2x0,alignedPay⟩
     ·rcases alignedPay with d3x0|d3x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,yn,ez,ezr,z0x0,z0x1,d1x2,d1x3,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ay,ez,erz,z0x0,z0x1,d1x0,d3x0]
     ·rcases alignedPay with d3x0|⟨d3x0,d3x1⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,yn,ez,ezr,erz,z0x0,z0x1,d1x0,d1x3,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ay,ez,erz,z0x0,z0x1,d1x0,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ay,ez,erz,z0x0,z0x1,d1x0,d1x3,d2x0]
     ·rcases alignedPay with d3x0|d3x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,yn,ez,ezr,erz,z0x0,z0x1,d1x0,d1x3,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ay,ez,erz,z0x0,z0x1,d1x0,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ay,ezr,erz,z0x0,z0x1,d1x0,d1x3,d2x0]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.pay.floor,yn,ay,rb,ez,ezr,erz,az,hz.hw,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.cz,h.pay.floor,yn,ay,rb,ez,ezr,erz,az,hz.hw,z0x0,z0x1]
  ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,uk,yn,ez,kz,kwz,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.so,h.pay.pos,ut,uk,yn,ez,kz,kwz,z0x0,z0x1,z0x2]
  ·rcases splitGap53 h.q.hp (by decide) (15) with d0x0|d0x0
   ·exfalso;linarith only[h.q.hv.1,ez,kwz,z0x0,d0x0]
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases splitMultiple53 hb0 (by decide) (-3) with d3x0|d3x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,yn,ez,kwz,z0x1,d2x0,d3x0]
      ·rcases h.zeros60 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
        ·exfalso;linarith only[d2x0,d4x0,d5x0]
        ·rcases step53 w (0) with d6x0|d6x0
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hK,h.bi,h.cz,h.pay.pos,yn,z0x1,d0x0,d1x0,d2x0,d3x0,d5x0,d6x0]
         ·rcases step53 e (0) with d7x0|d7x0
          ·rcases step53 k (-1) with d8x0|d8x0
           ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.so,h.cz,h.pay.pos,yn,z0x1,d0x0,d2x0,d5x0,d6x0,d7x0,d8x0]
           ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.bi,h.so,h.cz,h.pay.pos,yn,z0x0,z0x1,d1x0,d2x0,d5x0,d6x0,d7x0,d8x0]
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d8x0|d8x0
           ·exfalso;linarith only[h.q.hv.1,ay,ez,az,d6x0,d7x0,d8x0]
           ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,ez,z0x0,z0x1,d2x0,d5x0,d6x0,d8x0]
       ·rcases step53 w (0) with d5x0|d5x0
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hK,h.bi,h.cz,h.pay.pos,h.pay.pole.1,yn,z0x1,d0x0,d1x0,d2x0,d3x0,d5x0]
        ·rcases step53 k (-1) with d6x0|d6x0
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.so,h.cz,h.pay.pos,h.pay.pole.1,ay,ez,z0x1,d0x0,d2x0,d4x1,d5x0,d6x0]
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d7x0|d7x0
          ·exfalso;linarith only[ay,d4x1,d5x0,d6x0,d7x0]
          ·rcases step53 k (0) with d8x0|d8x0
           ·rcases step53 e (0) with d9x0|d9x0
            ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,z0x0,z0x1,d1x0,d2x0,d5x0,d6x0,d7x0,d9x0]
            ·exfalso;linarith only[h.q.hv.1,h.b0,h.so,ez,d5x0,d8x0,d9x0]
           ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,z0x0,z0x1,d1x0,d2x0,d5x0,d7x0,d8x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.so,h.cz,h.pay.pole.1,h.pay.floor,ay,ez,z0x0,z0x1,d1x0,d2x0,d4x1,d4x2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.so,h.cz,h.pay.pole.1,ay,ez,z0x0,z0x1,d1x0,d2x0,d4x1,d4x2,d4x3]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.so,h.cz,h.pay.pole.1,h.pay.floor,ay,ez,z0x0,z0x1,d1x0,d2x0,d4x1,d4x2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.so,h.cz,h.pay.pole.1,ay,ez,z0x0,z0x1,d1x0,d2x0,d4x1,d4x2,d4x3]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.so,h.cz,h.pay.pole.1,ay,ez,z0x0,z0x1,d1x0,d2x0,d4x1,d4x2,d4x3]
     ·rcases h.fix with d3x0|⟨d3x0,d3x1,d3x2⟩
      ·exfalso;linarith only[d2x1,d3x0]
      ·rcases h.cash67 with d4x0|⟨d4x0,d4x1⟩
       ·exfalso;linarith only[d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,uk,ay,ez,z0x0,z0x1,d0x0,d1x0,d2x0,d2x1,d2x2,d4x1]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     rcases h.neg hz with d2x0|⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,yn,z0x0,z0x1,d1x0,d1x3,d1x5,ve,d2x0]
     ·rcases splitGap53 h.q.hp (by decide) (16) with d3x0|d3x0
      ·exfalso;linarith only[z0x0,d1x0,ve,d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,h.pay.pos,h.pay.pole.1,yn,kz,z0x1,d1x0,d1x5,ve,d2x0,d3x0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.q.hK,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,uk,yn,cm,hg,z0x1,d0x0]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,cm,hg,z0x0,z0x1,d0x0]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,yn,cm,gr,her,z0x1,z0x2]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,um,ut,av,ay,cm,hg,ie,z0x0,z0x1,z0x2,d0x0]
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·linarith only[h.q.hX,h.q.he.2,h.q.ha,h.bi,h.cz,h.pay.pos,ut,av,yn,cm,ef,her,hw,z0x0,z0x1,z0x2,d0x0,d1x0]
    ·rcases step53 r (65) with d2x0|d2x0
     ·exfalso;linarith only[hg,z0x0,d0x0,d1x1,d1x3,d2x0]
     ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,yn,z0x0,z0x1,z0x2,d1x0,d1x5,d2x0,d3x0]
      ·linarith only[h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,yn,z0x0,z0x1,z0x2,d0x0,d1x0,d1x1,d1x5,d3x0,d3x1]
      ·linarith only[h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,yn,z0x0,z0x1,z0x2,d0x0,d1x0,d1x1,d1x5,d3x0,d3x1]
      ·linarith only[h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,yn,z0x0,z0x1,z0x2,d0x0,d1x0,d1x1,d1x5,d3x0,d3x1]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,uv,av,yn,cm,gr,her,hw,z0x0,z0x1]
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
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,yn,hg,ie,hk,hL,hX,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,um,ut,av,ay,hg,ie,hk,hL,hX,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,yn,hg,ie,hk,wax0,wax1,wax2,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,um,ut,av,ay,hg,ie,hk,wax0,wax1,wax2,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,yn,hg,ie,hk,wax0,wax1,wax2,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,um,ut,av,ay,hg,ie,hk,wax0,wax1,wax2,wax3,d0x0]
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases step53 w (1) with d2x0|d2x0
      ·linarith only[h.q.hc,h.q.he.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,re,yn,hk,g0x0,wax0,wax1,wax2,d0x0,d1x0,d2x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,yn,hk,g0x0,wax0,wax1,wax2,d1x0,d2x0]
     ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
      ·exfalso;linarith only[d1x1,d2x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.cz,uk,ur,ay,hk,g0x0,wax0,wax1,wax2,d0x0,d1x0,d1x1,d1x2,d2x1]
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·exfalso;linarith only[h.q.he.2,vr,d1x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,yn,hs,g0x0,wax0,wax1,wax2,d0x0,d0x5,d1x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,cm,hk,hX,lmu,xmu,g0x0,y,d0x0]
   ·linarith only[h.q.he.2,h.bi,h.so,h.cz,h.pay.pos,re,ut,uv,av,ay,cm,ie,hk,rv,lmu,xmu,g0x0,y,d0x0]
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
   ·rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases splitGap53 h.q.hp (by decide) (31) with d1x0|d1x0
     ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d1x0]
     ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,ie,hw,wax0,d1x0]
    ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,hw,high.eq,wax0,d0x2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ut,av,yn,hg,la,high.eq,wax0,wax1]
   ·rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases step53 w (77) with d1x0|d1x0
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pos,h.pay.pole.1,yn,hg,la,high.eq,wax0,wax1,wax2,wax3,d0x0,d1x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ay,high.eq,g0x0,wax0,wax1,wax2,wax3,d0x0,d1x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,ay,hg,high.eq,wax0,wax1,wax2,wax3,d0x1,d0x2]
   ·rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,yn,hg,la,high.eq,wax0,wax1,wax2,d0x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,ay,hg,high.eq,wax0,wax1,wax2,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,uv,av,ay,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exfalso;linarith only[d0x0,d1x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,uv,ay,lm,high.eq,high.w2,high.w5,g0x0,wax0,wax1,d0x0,d1x1]
     ·rcases splitGap53 h.q.hp (by decide) (20) with d1x0|d1x0
      ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,d1x0]
      ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,ut,yn,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d0x3,d1x0,d2x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,yn,high.eq,high.w2,g0x0,wax0,wax1,d0x3,d2x0,d2x1,d2x5]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.ha,h.bi,h.cz,ut,yn,lm,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d0x3,d1x0]
      ·exfalso;linarith only[h.q.he.2,h.q.hi,high.w2,d0x2,d1x0,d1x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,ut,ay,ie,lm,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d0x2,d0x3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,ut,ay,ie,lm,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d0x2,d0x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,uv,av,ay,lm,high.eq,high.w2,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases hb2 g0x0 with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ut,av,yn,la,high.eq,g0x0,g0x1,y,d1x0]
    ·linarith only[h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ut,av,yn,la,high.eq,g0x0,g0x1,y,d1x0,d1x1]
    ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pos,av,yn,lm,high.eq,high.w2,g0x0,g0x1,y,d0x0,d1x0,d2x1]
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,yn,high.eq,high.w2,g0x0,g0x1,y,d1x0,d2x0,d2x2,d2x3]
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.ha,h.bi,h.cz,ut,yn,lm,high.eq,g0x0,g0x1,y,d0x0,d1x0,d2x0,d2x1,d2x3]
     ·linarith only[h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,ut,ay,ie,lm,high.eq,g0x0,g0x1,y,d0x0,d1x0,d2x0,d2x1,d2x3]
     ·linarith only[h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,ut,ay,ie,lm,high.eq,g0x0,g0x1,y,d0x0,d1x0,d2x0,d2x1,d2x3]
   ·rcases hb2 g0x0 with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,yn,high.eq,g0x0,g0x1,y,d0x0,d0x1,d0x5,d1x0]
    ·linarith only[h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,yn,high.eq,g0x0,g0x1,y,d0x0,d0x1,d0x5,d1x0,d1x1]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,yn,high.eq,high.w2,g0x0,g0x1,y,d0x0,d0x1,d0x5,d1x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ut,av,yn,la,high.eq,g0x0,g0x1,y,d0x0]
   ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
      ·exfalso;linarith only[d1x0,d2x0,d3x0]
      ·rcases splitGap53 h.q.hp (by decide) (63) with d4x0|d4x0
       ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,g0x0,d4x0]
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d6x0|d6x0
         ·linarith only[h.bi,h.so,h.cz,h.pay.pos,ay,ie,high.eq,g0x0,g0x1,y,d0x0,d0x1,d0x2,d1x0,d3x0,d4x0,d5x0,d6x0]
         ·rcases step53 w (257) with d7x0|d7x0
          ·linarith only[h.q.he.2,h.bi,h.so,h.cz,h.pay.pos,g0x0,g0x1,y,d0x0,d0x1,d0x2,d1x0,d3x0,d4x0,d5x0,d6x0,d7x0]
          ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ay,high.eq,g0x0,g0x1,y,d0x0,d0x1,d0x2,d1x0,d3x0,d7x0]
        ·exfalso;linarith only[d2x0,d5x4]
     ·rcases splitGap53 h.q.hp (by decide) (63) with d3x0|d3x0
      ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,g0x0,d3x0]
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·linarith only[h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ay,high.eq,g0x0,g0x1,y,d0x0,d0x1,d0x2,d1x0,d2x1,d3x0,d4x0,d5x0]
        ·linarith only[h.q.hv.2,h.bi,h.cz,h.pay.pos,h.pay.pole.1,high.eq,g0x0,g0x1,y,d0x0,d0x1,d0x2,d1x0,d2x1,d2x2,d3x0,d4x0,d5x0]
       ·rcases splitGap53 h.q.hp (by decide) (64) with d5x0|d5x0
        ·exfalso;linarith only[h.q.he.2,h.q.hv.2,high.eq,high.w2,g0x0,d4x0,d4x1,d5x0]
        ·linarith only[h.q.hi,h.bi,h.cz,h.pay.pole.1,yn,ie,high.eq,g0x0,g0x1,y,d0x0,d0x1,d0x2,d1x0,d2x3,d4x0,d4x1,d5x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 b (0) with d4x0|d4x0
       ·linarith only[h.q.he.2,h.q.ha,h.cz,h.pay.pos,h.pay.pole.1,yn,lm,la,high.eq,g0x0,g0x1,y,d0x0,d0x1,d0x2,d1x0,d3x0,d4x0]
       ·exfalso;linarith only[h.q.he.2,h.bi,d2x1,d3x0,d4x0]
      ·exfalso;linarith only[h.q.he.2,h.q.hi,high.w2,d2x2,d3x0,d3x1]
     ·linarith only[h.q.hv.1,h.q.hv.2,h.so,h.cz,h.pay.pos,h.pay.pole.1,ay,ie,lm,high.eq,g0x0,g0x1,y,d0x0,d0x1,d0x2,d1x0,d2x1]
     ·linarith only[h.q.hv.1,h.q.hv.2,h.so,h.cz,h.pay.pos,h.pay.pole.1,ay,ie,lm,high.eq,g0x0,g0x1,y,d0x0,d0x1,d0x2,d1x0,d2x1]
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x1,d2x0]
     ·rcases step53 r (129) with d3x0|d3x0
      ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,ie,lm,g0x0,d1x2,d3x0]
      ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,um,uv,ay,high.eq,g0x0,g0x1,y,d0x0,d0x1,d0x2,d1x1,d2x1,d3x0]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,uv,av,ay,lm,high.eq,high.w2,g0x0,g0x1,y,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ut,av,yn,lm,la,high.eq,high.w2,g0x0,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
