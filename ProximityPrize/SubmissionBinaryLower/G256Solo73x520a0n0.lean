import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false

set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem G256Solo73x520a0n0:Rules53 .g 256 ⟨79515674941994801871283837868912640,79515674941994801871283837868912640,-54423927540246513541614511062410240,-2802745472224895875272806966153520,43219162107901525586533361289712432,-40416416635676629711260554323558912,-2802745472224895875272806966153520,0,2062898417648530480682245377122613,54423927540246513541614511062410240,2208768748388744496424551051914240,3262953832847008915172632235782400,-22783828158509846623802928495818688,0,2130532948169163797836140055241772,1394286742682136834447618897722318,1119870681976308992123945731298294⟩:=by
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
   ·linarith only[h.so,hz.hw,h.q.he.1,az,d0x0,h.b0,h.q.hv.1,h.q.hv.2,z0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[d0x0,d1x0]
    ·linarith only[h.pay.floor,hz.hw,h.q.hr,ur,h.oddLimit,h.q.hc,erz,d1x1,h.q.hv.1,av,h.q.hL,h.q.hX,z0x1,yn,z0x0]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·linarith only[d1x0,d2x0]
     ·linarith only[d0x0,hz.hw,az,av,h.q.hc,d2x1,erz,h.q.hv.2,ezr,h.q.hL,h.q.hX,z0x1,h.q.hv.1,z0x0]
    ·linarith only[d0x0,h.limit,ez,ezr,h.q.hr,h.q.hc,d1x1,h.q.hv.1,ut,h.q.hL,h.q.hX,z0x1,h.q.he.1,z0x0]
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·linarith only[d2x0,d1x0]
     ·linarith only[d2x0,d1x1]
     ·linarith only[d1x3,ezr,h.q.he.1,erz,h.q.hc,hz.hw,h.q.hi,h.q.hr,ut,h.q.hL,h.q.hX,z0x1,d2x0,z0x0]
     ·rcases step53 a (87) with d3x0|d3x0
      ·rcases step53 r (42) with d4x0|d4x0
       ·linarith only[d2x0,erz,h.q.hc,hz.hw,h.q.he.1,d4x0,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.limit,z0x0]
       ·linarith only[d2x0,h.q.he.1,d3x0,h.q.hc,h.q.hv.1,d4x0,h.pay.floor,d1x0,ut,h.q.hL,h.q.hX,z0x1,erz,z0x0]
      ·linarith only[h.q.he.1,h.pay.floor,ez,erz,h.q.hv.1,h.q.hc,d3x0,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.limit,z0x0]
     ·linarith only[h.pay.pole.1,erz,h.q.hc,ezr,h.limit,d2x1,ut,h.q.hv.1,h.q.hL,h.q.hX,z0x1,h.q.he.1,z0x0]
     ·linarith only[d2x0,h.q.hv.1,ezr,d1x0,h.q.hc,erz,h.q.he.1,d1x2,ut,h.q.hL,h.q.hX,z0x1,z0x0]
     ·linarith only[d2x0,h.limit,ut,h.q.hc,h.q.he.1,erz,ezr,h.q.hv.1,h.q.hL,h.q.hX,z0x1,h.pay.pole.1,z0x0]
     ·linarith only[d2x0,h.q.hr,h.limit,erz,h.q.hc,h.q.he.1,h.q.hv.1,ut,h.q.hL,h.q.hX,z0x1,ezr,z0x0]
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·linarith only[d2x0,d1x0]
     ·linarith only[d1x1,d2x0]
     ·linarith only[d1x3,h.q.he.1,h.q.hv.1,h.limit,h.q.hc,h.q.hi,d2x0,erz,d1x0,ut,h.q.hL,h.q.hX,z0x1,z0x0]
     ·linarith only[h.limit,d2x1,h.q.hr,erz,h.q.hc,d1x0,h.q.he.1,ezr,ut,h.q.hL,h.q.hX,z0x1,z0x0]
     ·linarith only[d1x3,d2x0,h.q.he.1,h.q.hi,h.q.hc,d1x0,erz,ezr,ut,h.q.hL,h.q.hX,z0x1,h.q.hr,z0x0]
     ·linarith only[d2x0,erz,h.q.he.1,ezr,h.q.hc,h.limit,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.q.hr,z0x0]
     ·linarith only[d2x0,erz,h.limit,h.q.he.1,h.q.hc,d1x0,h.q.hv.1,ut,h.q.hL,h.q.hX,z0x1,h.q.hr,z0x0]
    ·linarith only[d1x3,d1x0,re,d1x2,h.q.hc,erz,h.q.hv.1,ut,h.q.hL,h.q.hX,z0x1,z0x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d3x0,d1x0]
      ·linarith only[d3x0,d1x1]
      ·linarith only[d1x3,h.q.hv.1,h.q.hi,h.q.hc,h.limit,d3x0,erz,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.q.he.1,z0x0]
      ·linarith only[d3x1,erz,h.q.he.1,h.q.hc,h.limit,ezr,h.pay.pole.1,h.q.hv.1,h.q.hL,h.q.hX,z0x1,ut,z0x0]
      ·linarith only[d1x3,d3x0,h.q.he.1,h.q.hr,h.q.hc,erz,h.q.hi,hz.hw,d1x0,ut,h.q.hL,h.q.hX,z0x1,z0x0]
      ·linarith only[d3x0,h.q.he.1,h.q.hr,h.q.hc,erz,h.limit,ezr,d1x0,ut,h.q.hL,h.q.hX,z0x1,z0x0]
      ·linarith only[d3x0,h.q.he.1,erz,h.q.hc,h.limit,h.q.hr,hz.hw,d1x0,ut,h.q.hL,h.q.hX,z0x1,z0x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d3x0,d1x0]
      ·linarith only[d3x0,d1x1]
      ·linarith only[d1x3,h.q.hi,d2x0,ezr,h.q.hc,vr,d3x0,h.q.he.1,h.pay.pole.1,h.q.hL,h.q.hX,z0x1,d2x1,z0x0]
      ·linarith only[d1x3,d3x1,vr,ez,h.q.hc,h.q.hi,h.q.he.1,uv,ut,h.q.hL,h.q.hX,z0x1,d2x1,z0x0]
      ·linarith only[d1x3,d3x0,ez,vr,h.q.hc,h.q.hi,h.q.hv.2,uv,ut,h.q.hL,h.q.hX,z0x1,d2x1,z0x0]
      ·linarith only[d3x0,vr,ez,h.q.hv.2,h.q.hc,h.q.hi,d1x3,uv,ut,h.q.hL,h.q.hX,z0x1,d2x1,z0x0]
      ·linarith only[d3x0,vr,ez,h.q.hi,h.q.hc,d1x3,h.q.hv.2,uv,ut,h.q.hL,h.q.hX,z0x1,d2x1,z0x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d3x0,d1x0]
      ·linarith only[d3x0,d1x1]
      ·linarith only[d1x3,h.q.hv.1,h.q.hc,h.limit,d3x0,erz,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.q.he.1,z0x0]
      ·linarith only[d3x1,h.q.he.1,h.q.hr,ut,h.q.hc,ezr,erz,h.limit,h.q.hv.1,h.q.hL,h.q.hX,z0x1,z0x0]
      ·linarith only[d1x3,d3x0,hz.hw,h.q.hc,erz,h.q.hr,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.q.he.1,z0x0]
      ·linarith only[d3x0,h.q.hr,ezr,h.limit,h.q.hc,erz,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.q.he.1,z0x0]
      ·linarith only[d3x0,erz,h.q.he.1,h.limit,h.q.hc,h.q.hr,d1x0,ut,h.q.hL,h.q.hX,z0x1,hz.hw,z0x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d3x0,d1x0]
      ·linarith only[d3x0,d1x1]
      ·linarith only[d1x3,h.q.hi,h.q.he.1,ezr,h.q.hc,vr,d3x0,un,h.pay.pole.1,h.q.hL,h.q.hX,z0x1,d2x1,z0x0]
      ·linarith only[d1x3,d3x1,vr,ez,h.q.hc,h.q.hi,h.q.he.1,uv,ut,h.q.hL,h.q.hX,z0x1,d2x1,z0x0]
      ·linarith only[d1x3,d3x0,ez,vr,h.q.hc,h.q.hi,h.q.hv.2,uv,ut,h.q.hL,h.q.hX,z0x1,d2x1,z0x0]
      ·linarith only[d3x0,h.q.hv.2,ez,vr,h.q.hc,h.q.hi,d1x3,uv,ut,h.q.hL,h.q.hX,z0x1,d2x1,z0x0]
      ·linarith only[d3x0,h.q.hi,ez,vr,h.q.hc,d1x3,h.q.hv.2,uv,ut,h.q.hL,h.q.hX,z0x1,d2x1,z0x0]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.so,hz.hw,az,d0x0,h.b0,h.q.hv.1,h.q.hv.2,h.q.he.1,z0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[d0x0,d1x0]
    ·linarith only[h.pay.floor,hz.hw,h.q.hr,ur,av,h.q.hc,erz,d1x1,h.q.hv.1,h.oddLimit,h.q.hL,h.q.hX,z0x1,yn,z0x0]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·linarith only[d1x1,hz.hw,ez,az,h.q.hc,h.q.hv.1,h.q.hv.2,d0x0,um,h.q.hL,h.q.hX,z0x1,ezr,z0x0]
    ·linarith only[d0x0,h.limit,ez,ezr,h.q.hr,h.q.hc,d1x1,h.q.hv.1,ut,h.q.hL,h.q.hX,z0x1,h.q.he.1,z0x0]
    ·linarith only[d1x3,erz,h.q.hv.1,h.q.hv.2,h.q.hc,hz.hw,h.limit,d1x0,ut,h.q.hL,h.q.hX,z0x1,d0x0,z0x0]
    ·linarith only[d1x3,ezr,ez,d0x0,h.q.hc,h.q.hi,h.pay.pole.1,un,re,h.q.hL,h.q.hX,z0x1,h.limit,z0x0]
    ·linarith only[d1x3,d1x0,re,d1x2,h.q.hc,erz,h.q.hv.1,ut,h.q.hL,h.q.hX,z0x1,z0x0]
    ·linarith only[d1x3,d0x0,ez,h.q.hi,h.q.hc,ezr,h.q.he.1,h.pay.pole.1,ut,h.q.hL,h.q.hX,z0x1,h.limit,z0x0]
    ·linarith only[d1x3,d0x0,ez,h.q.hi,h.q.hc,ezr,h.q.he.1,h.pay.pole.1,ut,h.q.hL,h.q.hX,z0x1,h.limit,z0x0]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.so,hz.hw,az,d0x0,h.b0,h.q.hv.1,h.q.hv.2,h.q.he.1,z0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[d0x0,d1x0]
    ·linarith only[h.pay.floor,hz.hw,h.q.hr,ur,av,h.q.hc,erz,d1x1,h.q.hv.1,h.oddLimit,h.q.hL,h.q.hX,z0x1,yn,z0x0]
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
    ·rcases step53 p (10189) with d2x0|d2x0
     ·rcases step53 w (-2566) with d3x0|d3x0
      ·linarith only[h.q.hv.1,h.q.ha,h.pay.floor,d2x0,ie,h.q.hv.2,h.q.hK,d3x0]
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases splitMultiple53 hb0 (by decide) (-49) with d5x0|d5x0
        ·linarith only[cm,h.pay.floor,d4x0,h.q.hK,ie,d1x0,av,h.q.he.2,d3x0,uk,ut,h.q.hL,h.q.hX,z0x1,d5x0]
        ·linarith only[d0x0,d1x0,h.q.he.2,h.pay.floor,d4x0,h.q.hc,av,ie,d5x0,h.q.hK,ut,h.q.hL,h.q.hX,z0x1,hg]
       ·linarith only[d4x1,d1x0,ie,d0x0,h.pay.floor,h.q.hc,d4x0,h.q.hv.2,d2x0,uk,ut,h.q.hL,h.q.hX,z0x1,hg]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
       ·rcases step53 w (-2566) with d5x0|d5x0
        ·rcases step53 p (10193) with d6x0|d6x0
         ·rcases splitMultiple53 hb0 (by decide) (-49) with d7x0|d7x0
          ·linarith only[d6x0,h.q.hv.2,h.q.hK,uk,ie,d4x0,h.q.hv.1,h.pay.floor,cm,av,ut,h.q.hL,h.q.hX,z0x1,d7x0]
          ·linarith only[h.q.hv.1,lf,ut,h.q.hv.2,d7x0,d5x0,d0x0,d6x0]
         ·rcases splitMultiple53 hb0 (by decide) (-49) with d7x0|d7x0
          ·linarith only[lf,h.q.he.2,d0x0,h.q.hv.1,ie,d4x0,av,h.pay.floor,cm,uk,ut,h.q.hL,h.q.hX,z0x1,d7x0]
          ·linarith only[h.q.hv.1,d1x0,ie,lf,ut,h.q.hv.2,h.q.hc,d7x0,hg,d5x0,d0x0,h.q.hL,h.q.hX,z0x1]
        ·rcases splitMultiple53 hb0 (by decide) (-49) with d6x0|d6x0
         ·linarith only[d2x0,h.pay.floor,d3x0,h.q.hK,ie,d4x0,av,d5x0,cm,uk,ut,h.q.hL,h.q.hX,z0x1,d6x0]
         ·linarith only[d0x0,d1x0,d6x0,h.pay.floor,d3x0,h.q.hc,av,ie,hg,h.q.hK,ut,h.q.hL,h.q.hX,z0x1,d2x0]
       ·linarith only[av,d4x1,h.q.hv.1,d0x0,ie,d1x0,h.pay.floor,h.q.he.2,d4x0,h.q.hK,ut,h.q.hL,h.q.hX,z0x1,lf]
       ·linarith only[av,d4x1,h.q.hv.1,d0x0,ie,d1x0,h.pay.floor,h.q.he.2,d4x0,h.q.hK,ut,h.q.hL,h.q.hX,z0x1,lf]
       ·linarith only[av,h.q.hv.1,d0x0,ie,d4x1,d1x0,h.pay.floor,h.q.he.2,d4x0,h.q.hK,ut,h.q.hL,h.q.hX,z0x1,lf]
      ·rcases splitGap53 h.q.hp (by decide) (255) with d4x0|d4x0
       ·linarith only[d1x0,h.q.he.2,d4x0,d3x0,h.q.hv.2,hg]
       ·linarith only[d3x0,cm,h.q.hK,ie,h.pay.floor,d1x0,d3x1,h.q.he.2,d4x0,uv,d0x0,h.q.hL,h.q.hX,z0x1,lf]
    ·linarith only[z0x0,d1x0,h.q.he.1,h.so,h.q.hv.1,h.q.hc,h.b0,h.q.hi,av,h.pay.pos,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,hg]
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.q.he.2,d1x0,d0x2,d0x1,h.pay.floor,h.q.hc,av,ie,h.pay.pos,h.q.ha,h.q.hL,h.q.hX,z0x1,uk,hg]
    ·linarith only[h.q.he.1,d1x0,h.so,z0x0,h.q.hv.1,d0x0,h.q.hc,h.b0,av,h.q.hi,h.pay.pos,un,h.q.hL,h.q.hX,z0x1,hg]
  ·rcases hf with d0x0|d0x0
   ·linarith only[z0x0,h.q.hv.2,h.q.hi,h.q.hc,ie,d0x0,h.pay.pos,uv,ut,h.q.hL,h.q.hX,z0x1,hg]
   ·linarith only[h.so,z0x0,h.q.hv.1,h.q.he.1,h.q.hi,h.q.hc,h.b0,av,d0x0,h.pay.pos,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,hg]
  ·linarith only[h.pay.pos,ie,her,gr,h.q.he.1,h.q.hi,uv,ut,h.q.hL,h.q.hX,z0x2,h.q.hc,z0x0]
  ·linarith only[hw,h.pay.floor,ie,av,her,gr,ut,h.q.he.1,uv,h.q.hi,h.q.hL,h.q.hX,z0x2,h.q.hc,z0x0]
  ·linarith only[hw,h.pay.floor,ie,av,her,gr,uv,h.q.he.1,h.q.hi,ut,h.q.hL,h.q.hX,z0x1,h.q.hc,z0x0]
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
    ·linarith only[hk,h.q.he.1,h.so,h.q.hv.1,d0x0,h.q.hc,h.b0,h.q.hi,av,h.pay.pos,h.pay.pole.1,un,wax0,hX,wax1,lmu,hg]
    ·linarith only[hk,h.q.hv.2,h.q.hi,d0x0,h.q.hc,ie,h.pay.pos,uv,ut,wax0,hX,wax1,lmu,hg]
   ·rcases nu with d0x0|d0x0
    ·linarith only[hk,h.q.he.1,h.so,h.q.hv.1,d0x0,h.q.hc,h.b0,h.q.hi,av,h.pay.pos,h.pay.pole.1,un,wax3,wax0,hg,xmu,wax1]
    ·linarith only[hk,h.q.hv.2,h.q.hi,d0x0,h.q.hc,ie,h.pay.pos,uv,ut,wax3,wax0,hg,xmu,wax1]
   ·rcases nu with d0x0|d0x0
    ·linarith only[hk,h.q.he.1,h.so,h.q.hv.1,wax0,h.q.hc,h.b0,h.q.hi,av,h.pay.pos,h.pay.pole.1,un,hg,d0x0,xmu,lmu,wax3]
    ·linarith only[hk,h.q.hv.2,h.q.hi,wax0,h.q.hc,ie,h.pay.pos,uv,ut,hg,d0x0,xmu,lmu,wax3]
   ·linarith only[re,hk,ie,g0x0,h.q.hi,h.pay.pos,ue,ut,wax1,cm,wax0,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[hk,h.q.he.1,h.so,h.q.hv.1,d0x0,av,h.b0,h.q.hi,cm,h.pay.pos,h.pay.pole.1,un,y,hX,xmu,lmu,g0x0]
   ·linarith only[hk,h.q.hi,d0x0,ie,cm,h.pay.pos,ur,ut,y,rv,xmu,lmu,uv,g0x0]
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
   ·linarith only[hw,high.eq,h.b0,h.q.hv.2,h.q.hv.1,h.so,h.q.ha,wax0,hg]
   ·linarith only[h.q.hv.1,h.q.ha,h.q.hv.2,wax0,h.b0,hw,h.so,high.eq,hg]
   ·linarith only[hw,h.q.hv.1,ut,av,ie,h.so,h.q.hc,h.b0,h.q.ha,hg,high.eq,h.pay.pos,wax1,h.q.hX,wax2,wax0]
   ·rcases step53 r (230) with d0x0|d0x0
    ·linarith only[ie,high.eq,d0x0,h.q.ha,h.so,h.q.hc,h.b0,h.pay.pos,hg,h.q.hv.1,av,ut,h.q.hL,h.q.hX,wax1,wax0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases splitGap53 h.q.hp (by decide) (115) with d3x0|d3x0
       ·linarith only[d3x0,h.pay.pos,d0x0,wax0,g0x0,d1x0,d2x0,cm,ut,h.q.hL,h.q.hX,wax1,h.q.hi]
       ·linarith only[h.q.he.1,d3x0,wax0,h.pay.pos,h.q.hi,g0x0,d1x0,d2x0,cm,ut,h.q.hL,h.q.hX,wax1]
      ·linarith only[h.q.hi,h.so,d2x1,d1x0,wax0,h.q.hc,h.b0,h.pay.pos,d2x2,hg,high.eq,um,h.q.hL,h.q.hX,wax1,h.q.he.1]
     ·rcases splitGap53 h.q.hp (by decide) (115) with d2x0|d2x0
      ·linarith only[d2x0,wax0,h.q.he.2,d1x3,d1x1,hg,high.eq]
      ·linarith only[d2x0,h.pay.floor,wax0,uv,d1x0,h.q.hi,g0x0,cm,high.eq,ut,h.q.hL,h.q.hX,wax1,d1x1,ie]
   ·linarith only[h.b0,high.eq,h.so,h.q.he.1,h.q.hi,h.q.hc,h.q.hv.1,h.pay.pos,hg,av,h.pay.pole.1,un,wax1,wax2,wax3,wax0]
   ·rcases splitGap53 h.q.hp (by decide) (89) with d0x0|d0x0
    ·linarith only[la,h.b0,av,h.q.he.2,high.eq,h.q.hc,h.q.ha,h.pay.pos,hg,d0x0,h.q.hv.1,ut,h.q.hL,wax1,wax2,wax0]
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·linarith only[ie,d0x0,h.pay.pos,cm,g0x0,h.q.hi,ut,h.q.hL,wax1,wax2,d1x0,wax0]
     ·linarith only[h.b0,high.eq,h.so,h.pay.pos,d1x2,h.q.hi,h.q.hc,h.q.he.1,hg,d1x1,h.q.hv.1,h.q.hL,wax1,wax2,uv,wax0]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·linarith only[d0x0,d1x0]
     ·rcases splitGap53 h.q.hp (by decide) (85) with d2x0|d2x0
      ·rcases splitGap53 h.modT (by decide) (87) with d3x0|d3x0
       ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
        ·rcases step53 p (300) with d5x0|d5x0
         ·rcases step53 r (170) with d6x0|d6x0
          ·linarith only[d6x0,ie,h.q.ha,h.q.hv.2,high.eq,d3x0,d5x0,d1x1,lm,h.q.hv.1,un,wax0]
          ·linarith only[high.eq,cm,d4x0,d6x0,d3x0,d2x0,g0x0,d5x0,d1x1,lm,h.q.hv.2,wax1,h.q.hX,wax2,wax0]
         ·rcases step53 r (170) with d6x0|d6x0
          ·linarith only[ie,d6x0,h.q.ha,h.q.hv.1,lm,hg,h.q.hv.2]
          ·rcases h.uCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4⟩
           ·rcases splitGap53 h.modT (by decide) (86) with d8x0|d8x0
            ·rcases step53 k (213) with d9x0|d9x0
             ·linarith only[d4x0,high.eq,d9x0,d6x0,lm,g0x0,d8x0,d1x1,cm,d2x0,d7x0,wax1,h.q.hX,wax2,wax0]
             ·linarith only[d8x0,d4x0,d2x0,wax0,d9x0,h.q.hc,h.q.ha,d1x1,h.q.hi,cm,av,wax1,h.q.hX,wax2,high.eq]
            ·rcases step53 k (213) with d9x0|d9x0
             ·linarith only[d2x0,d3x0,d6x0,d9x0,cm,lm,g0x0,d4x0,d1x1,d7x0,high.eq,wax1,h.q.hX,wax2,wax0]
             ·linarith only[h.q.he.2,d3x0,d9x0,high.eq,h.q.hi,h.q.hc,av,d1x1,un,hg,wax1,h.q.hX,wax2,d2x0,wax0]
           ·linarith only[h.q.hv.2,d7x2,lm,h.q.hv.1,hg,d2x0,h.q.he.2]
        ·linarith only[d4x4,d0x0]
       ·rcases step53 p (283) with d4x0|d4x0
        ·rcases step53 r (170) with d5x0|d5x0
         ·linarith only[hg,h.q.hv.2,h.q.hv.1,d5x0,h.q.ha,lm,ie]
         ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
          ·rcases h.uCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4⟩
           ·rcases step53 i (0) with d8x0|d8x0
            ·linarith only[d4x0,d5x0,high.eq,lm,g0x0,d8x0,d2x0,h.pay.floor,wax0]
            ·rcases step53 T (355) with d9x0|d9x0
             ·rcases step53 k (212) with d10x0|d10x0
              ·linarith only[h.q.hv.2,h.q.hv.1,high.eq,lm,g0x0,ie,d10x0,wax0]
              ·linarith only[d10x0,h.q.he.2,d8x0,g0x0,d9x0,d1x1,high.eq,un,d4x0,d2x0,wax0]
             ·rcases step53 k (212) with d10x0|d10x0
              ·linarith only[d10x0,h.q.hv.2,lm,high.eq,g0x0,ie,h.q.hv.1,wax0]
              ·linarith only[d10x0,d6x0,ie,cm,d8x0,g0x0,d1x1,high.eq,h.pay.floor,d7x0,wax1,h.q.hX,wax2,d5x0,wax0]
           ·linarith only[hg,h.q.hv.2,d7x2,h.q.hv.1,lm,h.q.he.2,d2x0]
          ·linarith only[d6x4,d3x0,un]
        ·rcases step53 r (170) with d5x0|d5x0
         ·linarith only[h.q.hv.1,hg,ie,h.q.hv.2,h.q.ha,lm,d5x0]
         ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
          ·rcases h.uCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4⟩
           ·rcases step53 p (286) with d8x0|d8x0
            ·rcases step53 i (0) with d9x0|d9x0
             ·linarith only[high.eq,d9x0,d8x0,lm,g0x0,d5x0,h.pay.floor,d2x0,wax0]
             ·linarith only[d5x0,d3x0,ie,d9x0,g0x0,h.q.hv.2,d7x0,cm,d4x0,wax1,h.q.hX,wax2,wax0]
            ·rcases step53 i (0) with d9x0|d9x0
             ·rcases step53 k (213) with d10x0|d10x0
              ·linarith only[d5x0,d2x0,d10x0,d9x0,lm,g0x0,high.eq,wax0]
              ·linarith only[d5x0,d3x0,high.eq,h.q.hi,d6x0,g0x0,d7x0,d10x0,h.pay.floor,cm,wax1,h.q.hX,wax2,d2x0,wax0]
             ·linarith only[d5x0,d3x0,ie,d9x0,g0x0,h.q.hv.2,d7x0,d8x0,wax1,h.q.hX,wax2,cm,wax0]
           ·linarith only[d7x2,hg,h.q.he.2,lm,h.q.hv.1,h.q.hv.2,d2x0]
          ·linarith only[d6x4,d3x0,un]
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·rcases step53 k (213) with d4x0|d4x0
        ·linarith only[h.q.hv.1,cm,high.eq,ie,g0x0,d2x0,d1x1,h.pay.floor,d4x0,d3x0,wax1,h.q.hX,wax2,lm,wax0]
        ·linarith only[h.pay.floor,h.q.hi,wax0,high.eq,g0x0,high.w2,d1x1,ie,d4x0,d3x0,wax1,h.q.hX,wax2,d2x0,cm]
       ·rcases step53 k (213) with d4x0|d4x0
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
         ·linarith only[h.q.hv.1,high.eq,d2x0,ay,lm,g0x0,d5x0,d4x0,ie,wax0]
         ·rcases step53 r (172) with d6x0|d6x0
          ·linarith only[h.q.hv.1,ie,lm,d6x0,d5x0,hg,d2x0,ya]
          ·linarith only[h.q.hv.1,cm,high.eq,high.w5,h.pay.floor,g0x0,d1x1,d6x0,d4x0,um,wax1,h.q.hX,wax2,ie,wax0]
        ·rcases step53 r (172) with d5x0|d5x0
         ·linarith only[d4x0,d3x2,high.eq,d5x0,wax0,hg]
         ·linarith only[h.pay.floor,h.q.hi,wax0,high.eq,d5x0,uv,d1x1,d4x0,g0x0,d3x0,wax1,h.q.hX,wax2,h.q.he.1,cm]
    ·rcases splitGap53 h.q.hp (by decide) (85) with d1x0|d1x0
     ·rcases step53 r (170) with d2x0|d2x0
      ·linarith only[h.q.hv.1,h.q.hv.2,d0x1,d2x0,lm,hg,high.eq,h.q.ha]
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·rcases step53 p (798) with d4x0|d4x0
        ·linarith only[d0x3,high.eq,h.q.hv.2,h.q.hv.1,g0x0,d0x1,h.q.he.2,d4x0,d1x0,wax0]
        ·rcases step53 k (213) with d5x0|d5x0
         ·linarith only[high.eq,d1x0,d5x0,h.q.hv.2,d2x0,g0x0,cm,d4x0,d0x2,d0x0,ut,wax1,h.q.hX,wax2,wax0]
         ·rcases step53 p (834) with d6x0|d6x0
          ·rcases step53 i (0) with d7x0|d7x0
           ·linarith only[d0x3,d7x0,d1x0,d5x0,g0x0,high.eq,d6x0,h.q.he.2,wax0]
           ·linarith only[d0x3,d1x0,d7x0,av,ie,cm,g0x0,d5x0,high.eq,wax0,ut,wax1,h.q.hX,wax2,h.q.hv.2]
          ·linarith only[high.eq,d1x0,av,h.q.ha,d0x2,h.q.hc,hg,d6x0,d2x0,h.pay.pole.1,d3x0,wax1,h.q.hX,wax2,wax0]
       ·linarith only[high.eq,d3x0,d3x1,high.w2,hg,h.q.hv.2,d1x0,h.q.he.2]
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·linarith only[d0x3,high.eq,d2x0,h.q.he.1,h.q.hi,g0x0,d0x1,cm,d0x0,ut,wax1,h.q.hX,wax2,d1x0,wax0]
      ·linarith only[d0x3,ie,d2x0,high.eq,g0x0,h.q.hi,cm,d1x0,uv,ut,wax1,h.q.hX,wax2,d2x1,wax0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.highCash64 high with ⟨d2x0,d2x1⟩|d2x0|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
      ·linarith only[d2x0,d0x0]
      ·rcases step53 k (213) with d3x0|d3x0
       ·linarith only[high.eq,d1x0,lm,g0x0,h.q.he.2,d0x1,d3x0,wax0]
       ·rcases step53 r (171) with d4x0|d4x0
        ·rcases step53 p (834) with d5x0|d5x0
         ·linarith only[d0x3,d3x0,hg,wax0,d0x2,d5x0,h.q.he.2,high.eq,d1x0,d4x0]
         ·linarith only[d3x0,hg,d5x0,d0x2,h.q.ha,h.q.hc,av,h.q.hi,high.eq,h.pay.pole.1,d1x0,wax1,h.q.hX,wax2,wax0]
        ·linarith only[h.q.hi,g0x0,high.eq,d4x0,d0x2,h.q.he.2,d2x0,d1x0]
      ·linarith only[d1x0,cm,d2x3,high.eq,d0x1,g0x0,h.q.hi,d2x2,d0x0,ut,wax1,h.q.hX,wax2,d2x1,wax0]
      ·rcases splitGap53 h.q.hp (by decide) (85) with d3x0|d3x0
       ·linarith only[d2x1,hg,lm,h.q.he.2,d0x1,d1x0,d3x0]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d4x0|d4x0
        ·linarith only[d2x3,high.eq,h.q.hi,ay,cm,g0x0,d1x0,d0x1,d3x0,d0x0,ut,wax1,h.q.hX,wax2,d4x0,wax0]
        ·rcases step53 k (213) with d5x0|d5x0
         ·linarith only[high.w5,d3x0,g0x0,h.q.he.2,d0x1,d5x0,d1x0,wax0]
         ·rcases splitGap53 h.q.hp (by decide) (86) with d6x0|d6x0
          ·linarith only[d2x3,h.q.he.2,d1x0,h.q.hi,d6x0,h.q.hc,d5x0,high.eq,ya,d0x0,ut,wax1,h.q.hX,wax2,d4x0,wax0]
          ·linarith only[d2x3,high.eq,high.w5,cm,g0x0,d6x0,h.q.hi,d1x0,d0x0,ut,wax1,h.q.hX,wax2,d0x1,wax0]
     ·linarith only[h.q.hi,d0x2,high.w2,h.q.he.2,d1x0,d1x1]
    ·linarith only[d0x3,h.q.hv.1,h.q.he.1,high.eq,lm,g0x0,d0x1,cm,d0x0,ut,wax1,h.q.hX,wax2,ie,wax0]
    ·linarith only[d0x3,h.q.he.1,cm,d0x1,high.eq,g0x0,h.q.hv.1,lm,d0x0,ut,wax1,h.q.hX,wax2,ie,wax0]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·linarith only[d0x0,d1x0]
      ·linarith only[h.pay.floor,cm,h.q.he.1,ie,high.eq,g0x0,h.q.hi,d1x1,high.w2,lm,av,h.q.hL,h.q.hX,y7,wax0]
     ·linarith only[d0x3,high.eq,h.q.hv.1,lm,h.q.he.1,g0x0,cm,d0x0,ut,h.q.hL,h.q.hX,y7,high.w2,wax0]
     ·linarith only[d0x3,h.q.hv.2,cm,high.w5,high.w2,g0x0,h.q.he.2,h.q.hi,uv,ut,h.q.hL,h.q.hX,y7,high.eq,wax0]
     ·linarith only[d0x3,h.q.hv.1,h.q.he.1,high.eq,lm,g0x0,d0x1,cm,d0x0,ut,h.q.hL,h.q.hX,y7,ie,wax0]
     ·linarith only[d0x3,h.q.hv.1,cm,d0x1,h.q.he.1,g0x0,high.eq,lm,d0x0,ut,h.q.hL,h.q.hX,y7,ie,wax0]
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·linarith only[d0x0,d1x0]
      ·linarith only[h.pay.floor,cm,h.q.he.1,ie,high.eq,g0x0,h.q.hi,d1x1,high.w2,av,lm,h.q.hL,h.q.hX,wax1,ge8]
     ·linarith only[d0x3,high.eq,high.w2,lm,h.q.he.1,g0x0,cm,h.q.hv.1,d0x0,ut,h.q.hL,h.q.hX,wax1,ge8]
     ·linarith only[d0x3,h.q.he.2,cm,high.w5,h.q.hv.2,g0x0,high.w2,h.q.hi,uv,ut,h.q.hL,h.q.hX,wax1,high.eq,ge8]
     ·linarith only[d0x3,lm,h.q.he.1,high.eq,d0x1,g0x0,h.q.hv.1,cm,d0x0,ut,h.q.hL,h.q.hX,wax1,ie,ge8]
     ·linarith only[d0x3,h.q.hv.1,cm,d0x1,h.q.he.1,g0x0,high.eq,lm,d0x0,ut,h.q.hL,h.q.hX,wax1,ie,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[av,high.eq,la,g0x1,h.q.hi,d0x0,h.b0,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,un,h.q.hL,h.q.hX,y,g0x0]
   ·linarith only[h.so,h.q.hi,av,g0x1,high.eq,h.q.he.1,h.b0,h.pay.pos,g0x0,h.q.hv.1,h.pay.pole.1,un,d0x1,h.q.hX,y,d0x0]
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·linarith only[d1x0,d2x0]
     ·rcases splitGap53 h.q.hp (by decide) (170) with d3x0|d3x0
      ·linarith only[g0x1,h.q.ha,h.q.he.2,high.w2,lm,h.q.hv.1,h.pay.floor,d2x1,h.q.hv.2,d3x0,av,h.q.hL,h.q.hX,y,d0x0]
      ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
       ·rcases splitGap53 h.modT (by decide) (42) with d5x0|d5x0
        ·rcases step53 k (362) with d6x0|d6x0
         ·linarith only[h.q.hv.1,g0x1,high.eq,d6x0,ie,d3x0,g0x0,lm,d2x1,d5x0,d4x0,h.q.hL,h.q.hX,y,d0x0]
         ·linarith only[d5x0,g0x1,d3x0,h.q.hi,high.eq,d4x0,d2x1,h.q.he.1,ie,d6x0,h.q.hL,h.q.hX,y,lm,g0x0]
        ·rcases step53 k (362) with d6x0|d6x0
         ·linarith only[d6x0,g0x1,d3x0,h.q.hv.1,g0x0,lm,ie,d2x1,d4x0,h.pay.floor,h.q.hL,h.q.hX,y,high.eq,d0x0]
         ·rcases step53 T (173) with d7x0|d7x0
          ·rcases step53 w (683) with d8x0|d8x0
           ·linarith only[g0x0,g0x1,h.q.he.1,high.eq,h.q.hi,d6x0,d7x0,ie,d2x1,d3x0,d4x0,h.q.hL,h.q.hX,y,d8x0]
           ·linarith only[d6x0,g0x1,high.w2,d8x0,lm,h.q.hi,ie,d2x1,d4x0,h.pay.floor,h.q.hL,h.q.hX,y,high.eq,g0x0]
          ·rcases splitGap53 h.modT (by decide) (43) with d8x0|d8x0
           ·linarith only[d7x0,d4x0,d8x0]
           ·rcases step53 w (683) with d9x0|d9x0
            ·linarith only[h.q.he.1,g0x1,h.q.hi,d8x0,g0x0,d4x0,ie,d0x0,h.pay.floor,d3x0,h.q.hL,h.q.hX,y,high.eq,d9x0]
            ·linarith only[d6x0,g0x1,high.eq,ie,high.w2,d4x0,d9x0,d2x1,h.pay.floor,d8x0,h.q.hL,h.q.hX,y,lm,g0x0]
       ·rcases splitGap53 h.q.hp (by decide) (171) with d5x0|d5x0
        ·rcases step53 T (180) with d6x0|d6x0
         ·rcases splitGap53 h.modT (by decide) (44) with d7x0|d7x0
          ·linarith only[h.pay.floor,g0x1,d4x2,d7x0,d5x0,g0x0,high.eq,d2x1,lm,d4x0,h.q.hL,h.q.hX,y,uv,d0x0]
          ·linarith only[d7x0,d4x0,d6x0]
         ·rcases step53 r (342) with d7x0|d7x0
          ·linarith only[h.q.hv.1,ie,lm,g0x0,d4x2,d3x0,d7x0]
          ·linarith only[d7x0,g0x1,g0x0,d5x0,d6x0,lm,high.eq,d2x1,d4x0,h.pay.floor,h.q.hL,h.q.hX,y,uv,d0x0]
        ·linarith only[h.pay.floor,g0x1,high.eq,high.w5,h.q.hi,g0x0,ie,d2x1,uv,h.q.he.1,h.q.hL,h.q.hX,y,d5x0,d0x0]
    ·rcases splitGap53 h.q.hp (by decide) (170) with d2x0|d2x0
     ·rcases step53 p (373) with d3x0|d3x0
      ·linarith only[d1x3,h.q.hv.1,h.q.hv.2,d3x0,high.eq,d1x1,g0x0,h.q.he.2,d2x0,d0x0]
      ·rcases step53 k (362) with d4x0|d4x0
       ·linarith only[d4x0,lm,g0x1,h.q.ha,d3x0,high.w2,g0x0,d2x0,high.eq,av,ut,h.q.hL,h.q.hX,y,d0x0]
       ·linarith only[d1x3,av,h.q.hv.2,g0x1,lm,g0x0,d4x0,d2x0,h.q.he.2,high.eq,h.pay.pole.1,un,h.q.hL,h.q.hX,y]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·linarith only[d1x3,high.eq,d3x0,g0x1,h.q.hi,h.q.he.1,d1x1,g0x0,d1x0,ut,h.q.hL,h.q.hX,y,d2x0,d0x0]
      ·linarith only[d1x3,high.eq,high.w2,g0x1,h.q.hi,d3x0,ie,g0x0,uv,ut,h.q.hL,h.q.hX,y,d3x1,d0x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·linarith only[d3x0,d1x0]
      ·rcases splitGap53 h.q.hp (by decide) (170) with d4x0|d4x0
       ·linarith only[g0x0,lm,d2x0,h.q.he.2,d1x1,d4x0,h.q.ha]
       ·linarith only[h.q.hi,d2x0,d1x2,high.eq,g0x0,d1x1,d4x0,d3x0]
      ·linarith only[d2x0,g0x1,high.eq,d3x3,d1x1,g0x0,h.q.hi,d3x2,d1x0,ut,h.q.hL,h.q.hX,y,d3x1,d0x0]
      ·linarith only[d3x3,g0x1,g0x0,high.w5,lm,h.q.he.2,d2x0,d1x0,ut,h.q.hL,h.q.hX,y,high.eq,d0x0]
     ·linarith only[d1x2,h.q.hi,high.w2,h.q.he.2,d2x0,d2x1]
    ·linarith only[d1x3,h.q.hv.1,g0x0,high.eq,lm,d1x1,h.q.he.1,g0x1,d1x0,ut,h.q.hL,h.q.hX,y,ie,d0x0]
    ·linarith only[d1x3,g0x1,h.q.hv.1,d1x1,high.eq,h.q.he.1,g0x0,lm,d1x0,ut,h.q.hL,h.q.hX,y,ie,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[av,g0x1,la,d0x0,h.q.hi,high.eq,h.b0,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,un,h.q.hL,h.q.hX,y,g0x0]
   ·linarith only[h.pay.pos,g0x1,h.q.hi,av,h.q.he.1,high.eq,high.w2,h.q.hv.1,g0x0,h.pay.pole.1,d0x1,d0x2,y,d0x0]
   ·linarith only[d0x0,g0x0,h.q.hv.1,ie,lm,high.eq,h.pay.floor,h.q.he.2,cm,high.w2,av,ut,h.q.hL,h.q.hX,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[av,high.eq,h.q.he.1,high.w2,g0x1,lm,h.q.hi,h.pay.floor,h.pay.pos,h.pay.pole.1,un,h.q.hL,h.q.hX,y,g0x0]
