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
theorem G128Solo73x398a0n0:Rules53 .g 128 ⟨303488856887373598110081999797379607785566208,303488856887373598110081999797379607785566208,-332994717973646031259673305333235958542496256,-14019345778968587444217415865550108300478104,180516704765791603074054068532168087571726232,-166497358986823015629836652666617979271248128,-14019345778968587444217415865550108300478104,0,33414598861862890066504135867614514935827532,349855210022944564488011194210868158975027712,8430246024649266614168944438816100216265728,12501671661553741967602809650744330434348608,-90455414318574207991056233351179523253837222,0,9088858995324990568400893223098608045661488,4021596139060876812319702542412646060424607,4670576657787957253388172536838572543324161⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·linarith only[ezr,h.q.hc,z0x0,h.q.hi,h.pay.pos,h.pay.pole.1,un,z0x1,z0x2,z0x3]
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·linarith only[hz.hw,h.q.he.1,az,d1x0,h.b0,h.q.hv.1,h.q.hv.2,h.so,z0x0]
    ·linarith only[d1x0,d0x0]
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·linarith only[d2x0,d0x0]
     ·linarith only[d1x0,h.limit,ez,ezr,h.q.hv.2,h.q.hc,d2x1,h.pay.pole.1,ut,h.q.hL,h.q.hX,z0x1,h.q.hi,z0x0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d3x0,d0x0]
      ·linarith only[d3x0,d2x1]
      ·linarith only[d2x3,ezr,h.q.he.1,erz,h.q.hc,hz.hw,h.q.hi,h.q.hr,ut,h.q.hL,h.q.hX,z0x1,d3x0,z0x0]
      ·rcases step53 r (21) with d4x0|d4x0
       ·rcases splitGap53 h.q.hp (by decide) (10) with d5x0|d5x0
        ·linarith only[d3x0,h.q.he.1,h.q.hc,hz.hw,d5x0,erz,d0x0,ut,h.q.hL,h.q.hX,z0x1,h.limit,z0x0]
        ·linarith only[h.q.he.1,d5x0,d4x0]
       ·linarith only[d3x0,h.pay.floor,d4x0,h.q.hc,erz,d1x0,h.q.he.1,d0x0,ut,h.q.hL,h.q.hX,z0x1,h.q.hv.2,z0x0]
      ·linarith only[ut,h.q.hc,h.pay.pole.1,h.limit,d3x1,ezr,erz,h.q.hL,h.q.hX,z0x1,h.q.he.1,z0x0]
      ·linarith only[d3x0,d0x0,d2x3,ezr,d2x2,h.q.hc,erz,h.q.he.1,ut,h.q.hL,h.q.hX,z0x1,z0x0]
      ·linarith only[d3x0,h.pay.pole.1,h.q.hc,h.q.he.1,erz,ezr,ut,h.q.hL,h.q.hX,z0x1,h.limit,z0x0]
      ·linarith only[d3x0,erz,h.limit,h.q.hv.1,h.q.hc,h.q.he.1,h.pay.pole.1,ut,h.q.hL,h.q.hX,z0x1,ezr,z0x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d4x0,d0x0]
       ·linarith only[d2x1,d4x0]
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·linarith only[d0x0,d5x0]
        ·linarith only[d2x1,d5x0]
        ·linarith only[h.q.hr,ut,h.q.he.1,erz,h.q.hc,h.q.hi,d4x0,d0x0,h.q.hv.1,h.q.hL,h.q.hX,z0x1,d5x0,z0x0]
        ·linarith only[d5x0,h.q.hv.1,h.q.hi,d2x3,erz,h.q.hc,h.limit,d0x0,ut,h.q.hL,h.q.hX,z0x1,h.q.he.1,z0x0]
        ·linarith only[h.q.hr,d5x1,erz,h.q.hc,d3x0,h.limit,d0x0,ut,h.q.hL,h.q.hX,z0x1,h.q.he.1,z0x0]
        ·linarith only[d5x0,d2x2,h.q.he.1,ezr,h.q.hc,d3x0,erz,d0x0,ut,h.q.hL,h.q.hX,z0x1,z0x0]
        ·linarith only[d5x0,erz,h.q.he.1,h.limit,h.q.hc,h.q.hr,d3x0,d0x0,ut,h.q.hL,h.q.hX,z0x1,z0x0]
        ·linarith only[d5x0,h.q.he.1,h.limit,h.q.hc,h.q.hr,erz,d0x0,ut,h.q.hL,h.q.hX,z0x1,d3x0,z0x0]
       ·linarith only[h.limit,d4x1,erz,h.q.hc,ezr,h.q.he.1,h.pay.pole.1,ut,h.q.hL,h.q.hX,z0x1,z0x0]
       ·linarith only[d2x3,d4x0,h.q.he.1,h.q.hr,h.q.hc,ezr,av,erz,h.pay.pole.1,ut,h.q.hL,h.q.hX,z0x1,z0x0]
       ·linarith only[d4x0,erz,h.q.he.1,h.q.hc,ezr,h.limit,h.pay.pole.1,ut,h.q.hL,h.q.hX,z0x1,z0x0]
       ·linarith only[d4x0,erz,h.limit,h.q.he.1,h.q.hc,ezr,h.q.hr,d0x0,ut,h.q.hL,h.q.hX,z0x1,z0x0]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d4x0,d0x0]
       ·linarith only[d4x0,d2x1]
       ·linarith only[d2x3,vr,h.q.hi,h.q.hv.2,h.q.hc,ez,d4x0,uv,ut,h.q.hL,h.q.hX,z0x1,d3x1,z0x0]
       ·linarith only[d2x3,d4x1,ez,vr,h.q.hc,h.q.hi,h.q.hv.2,uv,ut,h.q.hL,h.q.hX,z0x1,d3x1,z0x0]
       ·linarith only[d2x3,d4x0,ez,vr,h.q.hc,h.q.hi,h.q.hv.2,uv,ut,h.q.hL,h.q.hX,z0x1,d3x1,z0x0]
       ·linarith only[d4x0,vr,ez,h.q.hv.2,h.q.hc,h.q.hi,d2x3,uv,ut,h.q.hL,h.q.hX,z0x1,d3x1,z0x0]
       ·linarith only[d4x0,vr,d2x3,ez,h.q.hc,h.q.hi,h.q.hv.2,uv,ut,h.q.hL,h.q.hX,z0x1,d3x1,z0x0]
     ·linarith only[d2x3,d0x0,ez,d2x2,h.q.hc,erz,h.q.he.1,uv,ut,h.q.hL,h.q.hX,z0x1,av,z0x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d4x0,d0x0]
       ·linarith only[d4x0,d2x1]
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·linarith only[d0x0,d5x0]
        ·linarith only[d5x0,d2x1]
        ·linarith only[h.q.hr,h.q.hi,d0x0,h.q.he.1,h.q.hc,hz.hw,d4x0,ut,erz,h.q.hL,h.q.hX,z0x1,d5x0,z0x0]
        ·linarith only[d2x3,d5x0,h.q.hi,h.q.hv.1,h.q.he.1,h.q.hc,h.limit,d0x0,ut,h.q.hL,h.q.hX,z0x1,erz,z0x0]
        ·linarith only[ezr,d5x1,h.q.he.1,h.q.hc,h.limit,erz,h.pay.pole.1,ut,h.q.hL,h.q.hX,z0x1,z0x0]
        ·linarith only[d2x3,d5x0,h.q.he.1,h.q.hr,d3x0,h.q.hc,erz,h.q.hi,d0x0,ut,h.q.hL,h.q.hX,z0x1,z0x0]
        ·linarith only[d5x0,h.q.hr,d3x0,h.limit,h.q.he.1,h.q.hc,erz,d0x0,ut,h.q.hL,h.q.hX,z0x1,z0x0]
        ·linarith only[d5x0,erz,h.limit,h.q.he.1,h.q.hc,h.q.hr,d0x0,ut,h.q.hL,h.q.hX,z0x1,d3x0,z0x0]
       ·linarith only[d4x1,erz,h.q.he.1,h.q.hc,h.limit,ezr,h.pay.pole.1,ut,h.q.hL,h.q.hX,z0x1,z0x0]
       ·linarith only[d2x3,d4x0,h.q.he.1,d3x0,h.q.hr,h.q.hc,erz,h.q.hi,d0x0,ut,h.q.hL,h.q.hX,z0x1,z0x0]
       ·linarith only[d4x0,d3x0,h.q.hr,h.q.hc,erz,h.limit,d0x0,ut,h.q.hL,h.q.hX,z0x1,h.q.he.1,z0x0]
       ·linarith only[d4x0,ezr,h.q.hr,h.q.hc,erz,h.limit,d0x0,ut,h.q.hL,h.q.hX,z0x1,h.q.he.1,z0x0]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d4x0,d0x0]
       ·linarith only[d4x0,d2x1]
       ·linarith only[d2x3,h.q.hi,d3x0,ezr,h.q.hc,vr,d4x0,h.q.he.1,h.pay.pole.1,h.q.hL,h.q.hX,z0x1,d3x1,z0x0]
       ·linarith only[d2x3,d4x1,vr,ez,h.q.hc,h.q.hi,h.q.he.1,uv,ut,h.q.hL,h.q.hX,z0x1,d3x1,z0x0]
       ·linarith only[d2x3,d4x0,ez,vr,h.q.hc,h.q.hi,h.q.hv.2,uv,ut,h.q.hL,h.q.hX,z0x1,d3x1,z0x0]
       ·linarith only[d4x0,vr,ez,h.q.hv.2,h.q.hc,h.q.hi,d2x3,uv,ut,h.q.hL,h.q.hX,z0x1,d3x1,z0x0]
       ·linarith only[d4x0,vr,ez,h.q.hv.2,h.q.hc,h.q.hi,d2x3,uv,ut,h.q.hL,h.q.hX,z0x1,d3x1,z0x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d4x0,d0x0]
       ·linarith only[d4x0,d2x1]
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·linarith only[d5x0,d0x0]
        ·linarith only[d5x0,d2x1]
        ·linarith only[h.q.hr,h.q.hi,d0x0,hz.hw,h.q.hc,d5x0,d4x0,ut,h.q.he.1,h.q.hL,h.q.hX,z0x1,erz,z0x0]
        ·linarith only[d2x3,d5x0,h.q.hv.1,h.q.he.1,h.q.hc,h.limit,d0x0,ut,h.q.hL,h.q.hX,z0x1,erz,z0x0]
        ·linarith only[d5x1,ut,h.q.hc,h.q.he.1,erz,ezr,h.limit,h.pay.pole.1,h.q.hL,h.q.hX,z0x1,z0x0]
        ·linarith only[d2x3,d5x0,h.q.he.1,erz,d3x0,h.q.hc,h.q.hr,d0x0,ut,h.q.hL,h.q.hX,z0x1,z0x0]
        ·linarith only[d5x0,h.q.hr,h.q.he.1,h.q.hc,d3x0,erz,d0x0,ut,h.q.hL,h.q.hX,z0x1,h.limit,z0x0]
        ·linarith only[d5x0,h.q.hr,h.q.he.1,d3x0,h.q.hc,erz,d0x0,ut,h.q.hL,h.q.hX,z0x1,h.limit,z0x0]
       ·linarith only[d4x1,ut,h.q.he.1,h.q.hc,ezr,erz,h.limit,h.pay.pole.1,h.q.hL,h.q.hX,z0x1,z0x0]
       ·linarith only[d2x3,d4x0,h.q.he.1,ezr,h.q.hc,erz,h.q.hr,d0x0,ut,h.q.hL,h.q.hX,z0x1,z0x0]
       ·linarith only[d4x0,h.q.hr,h.q.he.1,d3x0,h.q.hc,erz,d0x0,ut,h.q.hL,h.q.hX,z0x1,h.limit,z0x0]
       ·linarith only[d4x0,h.q.hr,h.limit,ezr,h.q.hc,erz,d0x0,ut,h.q.hL,h.q.hX,z0x1,h.q.he.1,z0x0]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d4x0,d0x0]
       ·linarith only[d4x0,d2x1]
       ·linarith only[d2x3,h.q.hi,h.q.he.1,ezr,h.q.hc,vr,d4x0,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,d3x1,z0x0]
       ·linarith only[d2x3,d4x1,vr,ez,h.q.hc,h.q.hi,h.q.he.1,uv,ut,h.q.hL,h.q.hX,z0x1,d3x1,z0x0]
       ·linarith only[d2x3,d4x0,ez,vr,h.q.hc,h.q.hi,h.q.hv.2,uv,ut,h.q.hL,h.q.hX,z0x1,d3x1,z0x0]
       ·linarith only[d4x0,h.q.hv.2,ez,vr,h.q.hc,h.q.hi,d2x3,uv,ut,h.q.hL,h.q.hX,z0x1,d3x1,z0x0]
       ·linarith only[d4x0,h.q.hv.2,ez,vr,h.q.hc,h.q.hi,d2x3,uv,ut,h.q.hL,h.q.hX,z0x1,d3x1,z0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[d0x0,d1x0]
    ·linarith only[h.pay.floor,hz.hw,h.q.hr,ur,h.oddLimit,h.q.hc,erz,d1x1,h.q.he.1,av,h.q.hL,h.q.hX,z0x1,yn,z0x0]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.so,hz.hw,h.q.he.1,az,d0x0,h.b0,h.q.hv.1,h.q.hv.2,z0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[d0x0,d1x0]
    ·linarith only[h.pay.floor,hz.hw,h.q.hr,ur,h.oddLimit,h.q.hc,erz,d1x1,h.q.he.1,av,h.q.hL,h.q.hX,z0x1,yn,z0x0]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·linarith only[d1x1,hz.hw,ez,az,h.q.hr,h.q.hc,h.q.hv.2,d0x0,erz,h.q.hL,h.q.hX,z0x1,ezr,z0x0]
    ·linarith only[d0x0,h.limit,ez,ezr,h.q.hv.2,h.q.hc,d1x1,h.pay.pole.1,ut,h.q.hL,h.q.hX,z0x1,h.q.hi,z0x0]
    ·linarith only[d1x3,erz,h.q.he.1,h.q.hv.2,h.q.hc,hz.hw,h.limit,d1x0,ut,h.q.hL,h.q.hX,z0x1,d0x0,z0x0]
    ·linarith only[d1x3,ezr,ez,d0x0,h.q.hc,h.q.hi,h.q.hv.2,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,h.limit,z0x0]
    ·linarith only[d1x3,d1x0,ez,d1x2,h.q.hc,erz,h.q.he.1,uv,ut,h.q.hL,h.q.hX,z0x1,av,z0x0]
    ·linarith only[d1x3,d0x0,ez,h.q.hi,h.q.hc,ezr,h.q.hv.2,h.pay.pole.1,ut,h.q.hL,h.q.hX,z0x1,h.limit,z0x0]
    ·linarith only[d1x3,d0x0,ez,h.q.hi,h.q.hc,ezr,h.q.hv.2,h.pay.pole.1,ut,h.q.hL,h.q.hX,z0x1,h.limit,z0x0]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.so,hz.hw,h.q.he.1,az,d0x0,h.b0,h.q.hv.1,h.q.hv.2,z0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[d0x0,d1x0]
    ·linarith only[h.pay.floor,hz.hw,h.q.hr,ur,h.oddLimit,h.q.hc,erz,d1x1,h.q.he.1,av,h.q.hL,h.q.hX,z0x1,yn,z0x0]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·linarith only[d1x1,hz.hw,ez,az,h.q.hr,h.q.hc,h.q.hv.2,d0x0,erz,h.q.hL,h.q.hX,z0x1,ezr,z0x0]
    ·linarith only[d0x0,h.limit,ez,ezr,h.q.hv.2,h.q.hc,d1x1,h.pay.pole.1,ut,h.q.hL,h.q.hX,z0x1,h.q.hi,z0x0]
    ·linarith only[d1x3,erz,h.q.he.1,h.q.hv.2,h.q.hc,hz.hw,h.limit,d1x0,ut,h.q.hL,h.q.hX,z0x1,d0x0,z0x0]
    ·linarith only[d1x3,ezr,ez,d0x0,h.q.hc,h.q.hi,h.q.hv.2,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,h.limit,z0x0]
    ·linarith only[d1x3,d1x0,ez,d1x2,h.q.hc,erz,h.q.he.1,uv,ut,h.q.hL,h.q.hX,z0x1,av,z0x0]
    ·linarith only[d1x3,d0x0,ez,h.q.hi,h.q.hc,ezr,h.q.hv.2,h.pay.pole.1,ut,h.q.hL,h.q.hX,z0x1,h.limit,z0x0]
    ·linarith only[d1x3,d0x0,ez,h.q.hi,h.q.hc,ezr,h.q.hv.2,h.pay.pole.1,ut,h.q.hL,h.q.hX,z0x1,h.limit,z0x0]
  ·linarith only[ez,kwz,h.q.hv.2,h.q.hc,h.q.hi,h.pay.pos,uv,ut,h.q.hL,h.q.hX,z0x1,z0x0]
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
    ·rcases splitGap53 h.q.hp (by decide) (127) with d2x0|d2x0
     ·rcases step53 p (5069) with d3x0|d3x0
      ·rcases step53 w (-1286) with d4x0|d4x0
       ·linarith only[h.q.hv.1,h.q.ha,h.pay.floor,d3x0,ie,h.q.hv.2,h.q.hK,d4x0]
       ·rcases splitMultiple53 hb0 (by decide) (-49) with d5x0|d5x0
        ·linarith only[h.q.he.2,h.q.hK,h.q.hv.1,d2x0,h.q.hv.2,d4x0,d5x0]
        ·linarith only[h.pay.floor,d1x0,h.q.hv.1,h.q.hK,d2x0,h.q.hc,av,h.q.hv.2,d5x0,d0x0,ut,h.q.hL,h.q.hX,z0x1,hg]
      ·rcases step53 w (-1286) with d4x0|d4x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·rcases step53 p (5073) with d6x0|d6x0
         ·linarith only[h.q.hK,d2x0,lf,h.q.hv.2,d6x0,h.q.hv.1,d4x0,d0x0,uk,h.q.he.2]
         ·rcases splitMultiple53 hb0 (by decide) (-49) with d7x0|d7x0
          ·linarith only[lf,ie,h.q.hv.2,ut,d2x0,d1x0,h.q.hc,cm,d0x0,uk,h.q.hL,h.q.hX,z0x1,d7x0]
          ·linarith only[d2x0,d1x0,ie,lf,ut,h.q.hv.2,h.q.hc,d7x0,hg,d4x0,d0x0,h.q.hL,h.q.hX,z0x1]
        ·rcases step53 p (5074) with d6x0|d6x0
         ·rcases splitMultiple53 hb0 (by decide) (-49) with d7x0|d7x0
          ·linarith only[d6x0,h.q.he.2,d5x0,h.q.hK,ya,d2x0,h.q.hv.1,h.pay.floor,h.q.hv.2,d7x0]
          ·linarith only[h.q.hv.1,lf,d7x0,h.q.hv.2,d4x0,d0x0,ut,d6x0]
         ·rcases splitMultiple53 hb0 (by decide) (-49) with d7x0|d7x0
          ·linarith only[lf,ie,ut,h.q.hc,d2x0,d1x0,cm,d0x0,uk,h.q.hL,h.q.hX,z0x1,h.q.hv.2,d7x0]
          ·linarith only[d2x0,d1x0,ie,lf,d7x0,h.q.hv.2,h.q.hc,hg,d4x0,d0x0,ut,h.q.hL,h.q.hX,z0x1]
       ·rcases splitMultiple53 hb0 (by decide) (-49) with d5x0|d5x0
        ·linarith only[h.q.he.2,h.q.hv.1,d2x0,d4x0,h.q.hK,h.q.hv.2,d5x0]
        ·linarith only[d1x0,h.q.he.2,d5x0,d2x0,h.q.hc,h.q.hv.2,hg,d0x0,ut,h.q.hL,h.q.hX,z0x1,d3x0]
     ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
      ·rcases splitMultiple53 hb0 (by decide) (-49) with d4x0|d4x0
       ·linarith only[cm,h.pay.floor,h.q.he.2,d0x0,ie,d3x0,av,h.q.hi,lf,uk,ut,h.q.hL,h.q.hX,z0x1,d4x0]
       ·linarith only[av,cm,d0x0,d3x0,ie,h.pay.floor,h.q.hi,d4x0,h.q.hK,ut,h.q.hL,h.q.hX,z0x1,d2x0]
      ·linarith only[uk,d3x0,d3x1,h.q.hK,h.pay.floor,d1x0,ie,av,h.q.hv.2,lf,uv,d0x0,h.q.hL,h.q.hX,z0x1]
      ·linarith only[av,d3x1,h.q.he.2,h.q.hK,ie,d1x0,h.pay.floor,uk,lf,uv,d0x0,h.q.hL,h.q.hX,z0x1,d3x0]
      ·linarith only[av,h.q.he.2,h.q.hK,ie,d3x1,d1x0,h.pay.floor,uk,lf,uv,d0x0,h.q.hL,h.q.hX,z0x1,d3x0]
    ·linarith only[z0x0,d1x0,ie,h.so,h.q.hi,h.q.hc,h.b0,h.q.he.1,av,h.pay.pos,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,hg]
   ·rcases hf with d1x0|d1x0
    ·linarith only[ie,d1x0,d0x2,um,d0x1,h.pay.floor,h.q.hc,av,h.q.he.1,h.pay.pos,h.q.hL,h.q.hX,z0x1,uk,hg]
    ·linarith only[h.q.he.1,d1x0,h.so,z0x0,d0x1,d0x0,h.q.hc,h.b0,av,h.q.hi,h.pay.pos,un,h.q.hL,h.q.hX,z0x1,hg]
  ·rcases hf with d0x0|d0x0
   ·linarith only[z0x0,h.q.hv.2,h.q.hi,h.q.hc,ie,d0x0,h.pay.pos,uv,ut,h.q.hL,h.q.hX,z0x1,hg]
   ·linarith only[h.so,z0x0,ie,h.q.he.1,h.q.hi,h.q.hc,h.b0,av,d0x0,h.pay.pos,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,hg]
  ·linarith only[h.pay.pos,ie,her,gr,uv,cm,h.q.hi,ut,h.q.hL,h.q.hX,z0x2,um,z0x0]
  ·linarith only[hw,h.pay.floor,ie,uv,her,gr,ut,cm,av,h.q.hi,h.q.hL,h.q.hX,z0x2,um,z0x0]
  ·linarith only[hw,h.pay.floor,ie,uv,her,gr,av,cm,h.q.hi,ut,h.q.hL,h.q.hX,z0x1,um,z0x0]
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
    ·linarith only[hk,h.q.he.1,h.so,h.q.hi,d0x0,h.q.hc,h.b0,ie,av,h.pay.pos,h.pay.pole.1,un,wax0,hX,wax1,lmu,hg]
    ·linarith only[hk,h.q.hv.2,h.q.hi,d0x0,h.q.hc,ie,h.pay.pos,uv,ut,wax0,hX,wax1,lmu,hg]
   ·rcases nu with d0x0|d0x0
    ·linarith only[hk,h.q.he.1,h.so,h.q.hi,d0x0,h.q.hc,h.b0,ie,av,h.pay.pos,h.pay.pole.1,un,wax3,wax0,hg,xmu,wax1]
    ·linarith only[hk,h.q.hv.2,h.q.hi,d0x0,h.q.hc,ie,h.pay.pos,uv,ut,wax3,wax0,hg,xmu,wax1]
   ·rcases nu with d0x0|d0x0
    ·linarith only[hk,h.q.he.1,h.so,h.q.hi,wax0,h.q.hc,h.b0,ie,av,h.pay.pos,h.pay.pole.1,un,hg,d0x0,xmu,lmu,wax3]
    ·linarith only[hk,h.q.hv.2,h.q.hi,wax0,h.q.hc,ie,h.pay.pos,uv,ut,hg,d0x0,xmu,lmu,wax3]
   ·linarith only[ur,re,hk,ie,g0x0,h.q.hi,h.pay.pos,ue,ut,wax1,cm,wax0,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[hk,h.q.he.1,h.so,h.q.hi,d0x0,av,h.b0,ie,cm,h.pay.pos,h.pay.pole.1,un,y,hX,xmu,lmu,g0x0]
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
   ·linarith only[ie,high.eq,h.so,h.q.he.1,h.q.hi,h.q.hc,h.b0,av,hg,h.pay.pos,h.pay.pole.1,un,h.q.hL,h.q.hX,wax1,wax0]
   ·linarith only[h.b0,high.eq,h.so,h.q.he.1,h.q.hi,h.q.hc,ie,h.pay.pos,hg,av,h.pay.pole.1,un,wax1,wax2,wax3,wax0]
   ·rcases step53 r (89) with d0x0|d0x0
    ·linarith only[h.q.hv.1,h.so,d0x0,h.q.ha,high.eq,h.q.hc,h.b0,h.pay.pos,hg,ie,av,ut,h.q.hL,wax1,wax2,wax0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·linarith only[h.q.he.1,h.q.hi,d0x0,d2x0,g0x0,d1x0,cm,h.pay.pos,ut,h.q.hL,wax1,wax2,wax0]
      ·linarith only[h.q.hi,high.eq,h.so,d2x2,h.b0,h.q.hc,d1x0,hg,h.pay.pos,d2x1,um,h.q.hL,wax1,wax2,h.q.he.1,wax0]
     ·linarith only[ie,high.eq,h.q.hi,h.so,d1x1,h.pay.pos,h.q.hc,av,h.b0,hg,d1x0,ut,h.q.hL,wax1,wax2,wax0]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·linarith only[d0x0,d1x0]
     ·rcases splitGap53 h.q.hp (by decide) (42) with d2x0|d2x0
      ·linarith only[h.q.hv.1,h.q.ha,h.q.he.2,high.w2,lm,h.q.hc,h.pay.floor,d1x1,h.q.hv.2,d2x0,av,wax1,h.q.hX,wax2,wax0]
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·rcases splitGap53 h.modT (by decide) (42) with d4x0|d4x0
        ·rcases step53 k (106) with d5x0|d5x0
         ·linarith only[h.q.hv.1,cm,high.eq,d5x0,ie,d2x0,g0x0,lm,d1x1,d4x0,d3x0,wax1,h.q.hX,wax2,wax0]
         ·linarith only[d4x0,h.q.hi,ie,d2x0,high.eq,g0x0,high.w2,d1x1,d5x0,d3x0,wax1,h.q.hX,wax2,wax0,cm]
        ·rcases step53 k (106) with d5x0|d5x0
         ·linarith only[d5x0,d2x0,h.q.hv.1,cm,lm,g0x0,ie,d1x1,d3x0,h.pay.floor,wax1,h.q.hX,wax2,high.eq,wax0]
         ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
          ·rcases step53 T (174) with d7x0|d7x0
           ·rcases splitGap53 h.modT (by decide) (43) with d8x0|d8x0
            ·linarith only[d5x0,d8x0,cm,h.q.he.1,d2x0,d6x0,g0x0,high.eq,d1x1,d3x0,wax1,h.q.hX,wax2,h.q.hi,wax0]
            ·linarith only[d7x0,d8x0,un]
           ·rcases splitGap53 h.modT (by decide) (43) with d8x0|d8x0
            ·linarith only[d3x0,d8x0,d7x0]
            ·linarith only[d5x0,d3x0,cm,d2x0,h.q.he.1,h.q.hi,g0x0,d6x0,h.pay.floor,d8x0,wax1,h.q.hX,wax2,high.eq,wax0]
          ·linarith only[d6x4,d4x0,un]
       ·rcases splitGap53 h.q.hp (by decide) (43) with d4x0|d4x0
        ·linarith only[high.eq,cm,d3x2,ie,d4x0,g0x0,h.pay.floor,d1x1,lm,d3x0,wax1,h.q.hX,wax2,uv,wax0]
        ·linarith only[h.pay.floor,cm,high.eq,high.w5,h.q.hi,g0x0,ie,d1x1,uv,h.q.he.1,wax1,h.q.hX,wax2,d4x0,wax0]
    ·rcases splitGap53 h.q.hp (by decide) (42) with d1x0|d1x0
     ·linarith only[d0x3,av,lm,d0x1,high.eq,h.q.hc,hg,h.q.he.2,h.pay.pole.1,un,wax1,h.q.hX,wax2,d1x0,wax0]
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases step53 p (399) with d3x0|d3x0
       ·linarith only[d0x3,high.eq,d2x0,d3x0,ie,g0x0,d0x1,cm,d0x0,ut,wax1,h.q.hX,wax2,d1x0,wax0]
       ·linarith only[h.q.he.1,h.q.hi,d1x0,g0x0,cm,d3x0,ie,d0x0,ut,wax1,h.q.hX,wax2,wax0]
      ·linarith only[d0x3,high.eq,high.w2,d2x0,h.q.hi,g0x0,ie,cm,uv,ut,wax1,h.q.hX,wax2,d2x1,wax0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·linarith only[d0x3,cm,high.w5,lm,g0x0,h.q.hi,d0x1,d1x0,d0x0,ut,wax1,h.q.hX,wax2,high.eq,wax0]
     ·linarith only[h.q.hi,d0x2,high.w2,h.q.he.2,d1x0,d1x1]
    ·linarith only[d0x3,h.q.hv.1,cm,high.eq,lm,d0x1,g0x0,h.q.he.1,d0x0,ut,wax1,h.q.hX,wax2,ie,wax0]
    ·linarith only[d0x3,h.q.he.1,h.q.hv.1,d0x1,high.eq,g0x0,cm,lm,d0x0,ut,wax1,h.q.hX,wax2,ie,wax0]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·linarith only[d0x0,d1x0]
      ·linarith only[h.pay.floor,cm,high.eq,ie,h.q.hi,g0x0,lm,d1x1,high.w2,h.q.he.1,av,h.q.hL,h.q.hX,y7,wax0]
     ·linarith only[d0x3,high.eq,h.q.hi,d0x1,h.q.he.1,g0x0,cm,h.q.hv.1,d0x0,ut,h.q.hL,h.q.hX,y7,high.w2,wax0]
     ·linarith only[d0x3,h.q.hi,cm,high.w5,high.w2,g0x0,ie,d0x0,uv,ut,h.q.hL,h.q.hX,y7,high.eq,wax0]
     ·linarith only[d0x3,h.q.hv.1,h.q.he.1,high.eq,lm,g0x0,d0x1,cm,d0x0,ut,h.q.hL,h.q.hX,y7,ie,wax0]
     ·linarith only[d0x3,h.q.hv.1,cm,d0x1,h.q.he.1,g0x0,high.eq,lm,d0x0,ut,h.q.hL,h.q.hX,y7,ie,wax0]
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·linarith only[d0x0,d1x0]
      ·linarith only[h.pay.floor,cm,h.q.he.1,ie,high.eq,g0x0,h.q.hi,d1x1,high.w2,lm,av,h.q.hL,h.q.hX,wax1,ge8]
     ·linarith only[d0x3,high.eq,h.q.hv.1,d0x1,h.q.he.1,g0x0,cm,h.q.hi,high.w2,d0x0,ut,h.q.hL,h.q.hX,wax1,ge8]
     ·linarith only[d0x3,ie,cm,high.w5,h.q.hi,g0x0,high.w2,d0x0,uv,ut,h.q.hL,h.q.hX,wax1,high.eq,ge8]
     ·linarith only[d0x3,lm,h.q.he.1,high.eq,d0x1,g0x0,h.q.hv.1,cm,d0x0,ut,h.q.hL,h.q.hX,wax1,ie,ge8]
     ·linarith only[d0x3,h.q.hv.1,cm,d0x1,h.q.he.1,g0x0,high.eq,lm,d0x0,ut,h.q.hL,h.q.hX,wax1,ie,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[av,high.eq,h.q.he.1,g0x1,high.w2,h.q.ha,h.q.hi,h.pay.floor,h.pay.pos,ie,ut,h.q.hL,h.q.hX,y,g0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[av,g0x1,h.q.he.1,high.w2,h.q.ha,high.eq,h.q.hi,h.pay.floor,h.pay.pos,ie,ut,h.q.hL,h.q.hX,y,g0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[av,high.eq,h.q.he.1,high.w2,g0x1,h.q.ha,h.q.hi,h.pay.floor,h.pay.pos,ie,ut,h.q.hL,h.q.hX,y,g0x0]
