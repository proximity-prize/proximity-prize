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
theorem wideB128z:JRulesB72 .z .psi 128 ⟨65139127259904,60180629249280,-70167762608896,12036975405080,44974684268520,-57011659673600,-12314768872680,0,3794333761590,84220738755840,1326638673920,-13604539541120,-22397936172735,0,1153437931395,834090361810,610790645565⟩ 1246320281475 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero hdz
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  simp only[Zero,JSpec72,zSpec72] at jetCost
  simp only[Zero,TSpec62,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases mix with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases splitGap53 h.modT (by decide) (0) with d1x0|d1x0
    ·linarith only[z0x0,ue,h.q.hi,h.q.hv.1,erz,h.q.hc,h.bi,ezr,h.pay.pos,d1x0,z0x1,z0x2,z0x3,d0x3,bzero]
    ·linarith only[z0x0,re,erz,ezr,h.q.hc,h.bi,h.q.hi,h.pay.pos,bone,un,z0x1,z0x2,z0x3,d0x3,d1x0]
   ·rcases splitGap53 h.modT (by decide) (0) with d1x0|d1x0
    ·linarith only[z0x0,ue,h.q.hi,h.q.hv.1,erz,h.q.hc,h.bi,ezr,h.pay.pos,d1x0,z0x1,z0x2,z0x3,d0x4,bzero]
    ·linarith only[z0x0,re,erz,ezr,h.q.hc,h.bi,h.q.hi,h.pay.pos,bone,un,d1x0,z0x1,z0x2,z0x3,d0x4]
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
  ·rcases mix with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[d0x0,z0x0]
   ·linarith only[d0x0,z0x0]
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·linarith only[hz.hw,h.q.he.1,az,d1x0,h.b0,h.q.hv.1,h.q.hv.2,h.so,z0x0]
    ·linarith only[d1x1,hz.hw,ez,az,h.q.hr,h.q.hc,h.bi,erz,h.q.hv.2,bone,ezr,h.q.hL,h.q.hX,z0x1,d0x1,h.pay.floor,z0x0]
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·linarith only[d2x1,hz.hw,ez,az,h.q.hr,h.q.hc,h.bi,erz,h.q.hv.2,bone,h.q.hL,h.q.hX,z0x1,d0x1,ezr,d1x0,z0x0]
     ·linarith only[d1x0,h.limit,ez,ezr,d2x0,h.q.hc,h.bi,d2x1,un,re,h.q.hL,h.q.hX,z0x1,d0x1,h.q.hi,bzero,z0x0]
     ·linarith only[d2x3,erz,h.q.hv.1,h.q.hv.2,h.q.hc,h.bi,hz.hw,h.limit,d2x0,ut,h.q.hL,h.q.hX,z0x1,d0x1,h.q.hr,bzero,z0x0]
     ·linarith only[d2x3,ezr,ez,erz,h.q.hc,h.bi,h.q.hi,d2x0,un,re,h.q.hL,h.q.hX,z0x1,d0x1,h.limit,bzero,z0x0]
     ·linarith only[d2x3,h.q.hv.2,h.q.hv.1,erz,h.q.hc,h.bi,d2x2,ez,d2x0,ut,h.q.hL,h.q.hX,z0x1,d0x1,h.q.hr,bzero,z0x0]
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d3x0,d2x0]
      ·linarith only[d3x0,d2x1]
      ·linarith only[h.limit,h.q.hv.1,ez,h.q.hc,h.bi,h.q.hr,d3x0,erz,d2x0,ut,h.q.hL,h.q.hX,z0x1,d0x1,h.q.he.1,bzero,z0x0]
      ·linarith only[d3x1,erz,h.q.hr,h.q.he.1,h.q.hc,h.bi,h.limit,ezr,d2x0,h.q.hv.1,h.q.hL,h.q.hX,z0x1,d0x1,h.q.hv.2,bzero,z0x0]
      ·linarith only[d2x3,d3x0,h.q.hv.1,hz.hw,h.q.hc,h.bi,erz,h.q.hr,d2x0,ut,h.q.hL,h.q.hX,z0x1,d0x1,h.q.hv.2,bzero,z0x0]
      ·linarith only[d3x0,h.q.hv.2,hz.hw,h.q.hr,h.q.hc,h.bi,erz,h.limit,d2x0,ut,h.q.hL,h.q.hX,z0x1,d0x1,h.q.hv.1,bzero,z0x0]
      ·linarith only[d3x0,h.q.hv.2,hz.hw,h.q.hr,h.q.hc,h.bi,erz,h.limit,d2x0,ut,h.q.hL,h.q.hX,z0x1,d0x1,h.q.hv.1,bzero,z0x0]
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d3x0,d2x0]
      ·linarith only[d3x0,d2x1]
      ·linarith only[h.limit,h.q.hv.1,ez,h.q.hc,h.bi,h.q.hr,d3x0,erz,d2x0,ut,h.q.hL,h.q.hX,z0x1,d0x1,h.q.he.1,bzero,z0x0]
      ·linarith only[h.q.hv.2,d3x1,h.limit,h.q.hr,h.q.he.1,h.q.hc,h.bi,ezr,erz,d2x0,h.q.hv.1,h.q.hL,h.q.hX,z0x1,d0x1,bzero,z0x0]
      ·linarith only[d2x3,d3x0,h.q.hv.1,hz.hw,h.q.hc,h.bi,erz,h.q.hr,d2x0,ut,h.q.hL,h.q.hX,z0x1,d0x1,h.q.hv.2,bzero,z0x0]
      ·linarith only[d3x0,h.q.hr,h.q.hv.1,hz.hw,h.q.hc,h.bi,erz,h.limit,d2x0,ut,h.q.hL,h.q.hX,z0x1,d0x1,h.q.hv.2,bzero,z0x0]
      ·linarith only[d3x0,h.q.hr,h.q.hv.2,hz.hw,h.q.hc,h.bi,erz,h.limit,d2x0,ut,h.q.hL,h.q.hX,z0x1,d0x1,h.q.hv.1,bzero,z0x0]
   ·linarith only[hz.hw,ez,ezr,h.q.hc,h.bi,h.q.hv.1,h.q.hv.2,um,bone,rb,h.q.hL,h.q.hX,z0x1,d0x2,bzero,z0x0]
   ·linarith only[z0x0,d0x0]
   ·linarith only[d0x0,z0x0]
   ·linarith only[d0x0,z0x0]
   ·linarith only[z0x0,d0x0]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.so,hz.hw,h.q.he.1,az,d0x0,h.b0,h.q.hv.1,h.q.hv.2,z0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[d0x0,d1x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d0x1,hz.hw,h.q.hr,az,d0x0,h.q.hc,bone,erz,d1x1,h.q.hv.1,av,h.q.hL,h.q.hX,z0x1,d2x1,h.bi,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·linarith only[d1x0,d2x0]
     ·rcases mix with ⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d1x1,hz.hw,bone,az,av,h.q.hc,h.bi,d2x1,erz,d1x0,h.q.hr,h.q.hL,h.q.hX,z0x1,d3x1,h.q.hv.1,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d0x0,h.limit,ez,ezr,d1x0,h.q.hc,h.bi,d1x1,un,re,h.q.hL,h.q.hX,z0x1,d2x1,h.q.hi,bzero,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d1x3,erz,h.q.hv.1,h.q.hv.2,h.q.hc,h.bi,hz.hw,h.limit,d1x0,ut,h.q.hL,h.q.hX,z0x1,d2x1,h.q.hr,bzero,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d1x3,ezr,ez,erz,h.q.hc,h.bi,h.q.hi,d1x0,un,re,h.q.hL,h.q.hX,z0x1,d2x1,h.limit,bzero,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d1x3,h.q.hv.2,h.q.hv.1,erz,h.q.hc,h.bi,d1x2,ez,d1x0,ut,h.q.hL,h.q.hX,z0x1,d2x1,h.q.hr,bzero,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d1x3,d0x0,ez,h.q.hi,h.q.hc,h.bi,ezr,d1x0,un,re,h.q.hL,h.q.hX,z0x1,d2x1,h.limit,bzero,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d1x3,d0x0,ez,h.q.hi,h.q.hc,h.bi,ezr,d1x0,un,re,h.q.hL,h.q.hX,z0x1,d2x1,h.limit,bzero,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.so,hz.hw,h.q.he.1,az,d0x0,h.b0,h.q.hv.1,h.q.hv.2,z0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[d0x0,d1x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d0x1,hz.hw,h.q.hr,az,d0x0,h.q.hc,h.bi,bone,d1x1,h.q.hv.1,av,h.q.hL,h.q.hX,z0x1,d2x1,erz,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·linarith only[d1x0,d2x0]
     ·rcases mix with ⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d1x1,hz.hw,d1x0,az,h.q.hv.1,h.q.hc,h.bi,d2x1,erz,h.q.hr,av,h.q.hL,h.q.hX,z0x1,d3x1,bone,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d0x0,h.limit,ez,ezr,d1x0,h.q.hc,h.bi,d1x1,un,re,h.q.hL,h.q.hX,z0x1,d2x1,h.q.hi,bzero,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d1x3,erz,h.q.hv.1,h.q.hv.2,h.q.hc,h.bi,hz.hw,h.limit,d1x0,ut,h.q.hL,h.q.hX,z0x1,d2x1,h.q.hr,bzero,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d1x3,ezr,ez,erz,h.q.hc,h.bi,h.q.hi,d1x0,un,re,h.q.hL,h.q.hX,z0x1,d2x1,h.limit,bzero,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d1x3,h.q.hv.2,h.q.hv.1,erz,h.q.hc,h.bi,d1x2,ez,d1x0,ut,h.q.hL,h.q.hX,z0x1,d2x1,h.q.hr,bzero,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d1x3,d0x0,ez,h.q.hi,h.q.hc,h.bi,ezr,d1x0,un,re,h.q.hL,h.q.hX,z0x1,d2x1,h.limit,bzero,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d1x3,d0x0,ez,h.q.hi,h.q.hc,h.bi,ezr,d1x0,un,re,h.q.hL,h.q.hX,z0x1,d2x1,h.limit,bzero,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
  ·rcases mix with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[d0x0,z0x0]
   ·linarith only[d0x0,z0x0]
   ·linarith only[d0x0,z0x0]
   ·linarith only[d0x0,z0x0]
   ·linarith only[z0x0,d0x0]
   ·linarith only[ez,kwz,h.q.hc,h.bi,h.q.hi,uk,h.pay.pos,uv,bone,h.q.hL,d0x1,z0x1,d0x2,kz,bzero,z0x0]
   ·linarith only[ez,kwz,h.q.hc,h.bi,h.q.hi,uk,h.pay.pos,uv,bone,h.q.hL,h.q.hX,z0x1,d0x2,kz,bzero,z0x0]
   ·linarith only[ez,kwz,h.q.hc,h.bi,h.q.hi,uk,h.pay.pos,uv,bone,h.q.hL,h.q.hX,z0x1,d0x1,kz,bzero,d0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  simp only[JSpec72,zSpec72] at jetCost
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[h.q.hi,d0x0,ie,h.q.he.2,h.q.hc,h.bi,uk,h.pay.pos,bone,h.q.hL,h.q.hX,z0x1,d1x1,uv,bzero,hg]
    ·linarith only[d1x0,ie,h.q.hi,h.q.hc,h.b0,h.q.he.1,d0x0,h.pay.pos,uv,bone,h.q.hL,h.q.hX,z0x1,d1x2,h.so,bzero,hg]
    ·linarith only[z0x0,d1x0]
    ·linarith only[z0x0,d1x0]
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[z0x0,d0x0,h.q.hi,h.so,h.q.ha,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.pay.pos,av,bone,h.q.hL,h.q.hX,z0x1,d1x1,bzero,hg]
    ·linarith only[h.so,z0x0,h.q.hv.1,h.q.he.1,h.q.hi,h.q.hc,h.b0,av,d0x0,h.pay.pos,bone,un,h.q.hL,h.q.hX,z0x1,d1x2,bzero,hg]
    ·linarith only[z0x0,d1x0]
    ·linarith only[z0x0,d1x0]
  ·rcases hf with d0x0|d0x0
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[z0x0,d1x0]
    ·linarith only[z0x0,h.q.hi,h.q.he.1,h.q.hc,h.b0,ie,d0x0,h.pay.pos,uv,bone,h.q.hL,h.q.hX,z0x1,d1x2,h.so,bzero,hg]
    ·linarith only[z0x0,d1x0]
    ·linarith only[z0x0,d1x0]
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[z0x0,d1x0]
    ·linarith only[h.so,z0x0,h.q.hv.1,h.q.he.1,h.q.hi,h.q.hc,h.b0,av,d0x0,h.pay.pos,bone,un,h.q.hL,h.q.hX,z0x1,d1x2,bzero,hg]
    ·linarith only[z0x0,d1x0]
    ·linarith only[z0x0,d1x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[d0x0,z0x0]
   ·linarith only[d0x1,z0x0]
   ·linarith only[h.pay.pos,h.so,ie,her,gr,h.b0,h.q.hc,h.q.he.1,h.q.hi,bone,d0x1,h.q.hX,z0x2,d0x2,um,bzero,z0x0]
   ·linarith only[hw,h.pay.floor,ie,her,gr,h.bi,av,cm,h.q.hi,uv,bone,h.q.hL,h.q.hX,z0x2,d0x1,h.q.he.2,bzero,d0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[d0x0,z0x0]
   ·linarith only[d0x1,z0x0]
   ·linarith only[d0x0,z0x0]
   ·linarith only[hw,h.pay.floor,ie,av,her,gr,h.bi,bone,cm,uv,h.q.hi,h.q.hL,h.q.hX,z0x2,d0x1,h.q.he.2,bzero,z0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[d0x0,z0x0]
   ·linarith only[d0x1,z0x0]
   ·linarith only[d0x0,z0x0]
   ·linarith only[hw,h.pay.floor,ie,av,her,gr,h.bi,uv,cm,h.q.hi,bone,h.q.hL,h.q.hX,z0x1,d0x1,h.q.he.2,bzero,z0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn2 g0x0
   simp only[TSpec62,psiSpec] at eqn2
   specialize eqn3 g0x0
   simp only[JSpec72,zSpec72] at eqn3
   have jlz : L<0 ∨ (2*128≤L ∧ L<4*128) ∨ 6*128≤L:=by
     have hh:=jlog rfl g0x0
     clear * - hh
     omega
   specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu3 with d0x0|d0x0
    ·rcases nu2 with d1x0|d1x0
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d0x0,h.q.hc,h.b0,h.q.hi,h.q.hv.1,h.pay.pos,av,bone,wax0,hX,wax1,d3x1,lmu3,d2x0,bzero,hg]
       ·linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hi,h.q.hv.1,h.pay.pos,av,bone,hg,d3x2,wax1,d3x3,wax0,d2x0,bzero,d3x1]
       ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d3x2,h.q.hc,h.b0,h.q.hi,h.q.hv.1,h.pay.pos,av,bone,hg,wax1,d3x3,wax0,d2x0,bzero,d3x1]
       ·linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hi,h.q.hv.1,h.pay.pos,av,bone,d3x1,hg,wax1,d3x0,wax0,d2x0,bzero,d3x2]
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[hk,h.q.hi,d2x0,h.q.hc,h.b0,uv,ie,lmu,bone,wax0,hX,wax1,d3x1,h.pay.pos,h.so,h.q.he.1,bzero,hg]
       ·linarith only[hk,h.q.hi,d2x0,h.q.hc,h.b0,uv,ie,wax0,bone,hg,d3x2,wax1,d3x3,h.pay.pos,h.so,h.q.he.1,bzero,d3x1]
       ·linarith only[hk,h.q.hi,d2x0,d3x2,h.q.hc,h.b0,uv,ie,wax0,bone,hg,wax1,d3x3,h.pay.pos,h.so,h.q.he.1,bzero,d3x1]
       ·linarith only[hk,h.q.hi,d2x0,h.q.hc,h.b0,uv,ie,wax0,bone,d3x1,hg,wax1,d3x0,h.pay.pos,h.so,h.q.he.1,bzero,d3x2]
     ·rcases nu with d2x0|d2x0
      ·rcases jlz with d3x0|⟨d3x0,d3x1⟩|d3x0
       ·linarith only[hL,d3x0]
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[hk,h.q.hi,d1x0,h.q.hc,h.b0,uv,ie,d4x0,bone,hg,hX,wax1,d4x1,h.pay.pos,h.so,h.q.he.1,bzero,d3x0]
        ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,hg,d4x2,wax1,d4x3,wax0,h.pay.pos,av,d2x0,bzero,d3x0]
        ·linarith only[h.so,hk,h.q.ha,d4x2,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,hg,wax1,d4x3,wax0,h.pay.pos,av,d2x0,bzero,d3x0]
        ·linarith only[d3x1,d4x0]
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[hk,h.q.hi,d1x0,h.q.hc,h.b0,uv,ie,d4x0,bone,hg,hX,wax1,d4x1,h.pay.pos,h.so,h.q.he.1,bzero,d3x0]
        ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,hg,d4x2,wax1,d4x3,wax0,h.pay.pos,av,d2x0,bzero,d3x0]
        ·linarith only[h.so,hk,h.q.ha,d4x2,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,hg,wax1,d4x3,wax0,h.pay.pos,av,d2x0,bzero,d3x0]
        ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,d4x2,hg,wax1,d4x1,wax0,h.pay.pos,av,d2x0,bzero,d3x0]
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[hk,h.q.hi,d1x0,h.q.hc,h.b0,uv,ie,lmu2,bone,wax0,hX,wax1,d3x1,h.pay.pos,d2x0,h.so,h.q.he.1,bzero,hg]
       ·linarith only[hk,h.q.hi,h.q.hc,h.b0,uv,ie,wax0,bone,hg,d3x2,wax1,d3x3,h.pay.pos,d2x0,h.so,h.q.he.1,bzero,d3x1]
       ·linarith only[hk,h.q.hi,d3x2,h.q.hc,h.b0,uv,ie,wax0,bone,hg,wax1,d3x3,h.pay.pos,d2x0,h.so,h.q.he.1,bzero,d3x1]
       ·linarith only[hk,h.q.hi,h.q.hc,h.b0,uv,ie,wax0,bone,d3x1,hg,wax1,d3x0,h.pay.pos,d2x0,h.so,h.q.he.1,bzero,d3x2]
    ·rcases nearDiv53 nuq3 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu2 with d2x0|d2x0
      ·rcases nu with d3x0|d3x0
       ·rcases jlz with d4x0|⟨d4x0,d4x1⟩|d4x0
        ·linarith only[hL,d4x0]
        ·rcases eqn2 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[h.so,hk,d0x0,h.q.ha,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,hg,xmu3,wax1,d5x1,wax0,d3x0,av,h.pay.pos,bzero,d4x0]
         ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,hg,d5x2,wax1,d5x3,wax0,d3x0,av,h.pay.pos,bzero,d4x0]
         ·linarith only[h.so,hk,h.q.ha,d5x2,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,hg,wax1,d5x3,wax0,d3x0,av,h.pay.pos,bzero,d4x0]
         ·linarith only[d4x1,d5x0]
        ·rcases eqn2 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[h.so,hk,d0x0,h.q.ha,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,hg,xmu3,wax1,d5x1,wax0,d3x0,av,h.pay.pos,bzero,d4x0]
         ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,hg,d5x2,wax1,d5x3,wax0,d3x0,av,h.pay.pos,bzero,d4x0]
         ·linarith only[h.so,hk,h.q.ha,d5x2,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,hg,wax1,d5x3,wax0,d3x0,av,h.pay.pos,bzero,d4x0]
         ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,d5x2,hg,wax1,d5x1,wax0,d3x0,av,h.pay.pos,bzero,d4x0]
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[hk,h.q.hi,d0x0,h.q.hc,h.b0,uv,ie,lmu3,bone,wax0,hX,wax1,d4x1,h.pay.pos,h.q.he.1,h.so,d3x0,bzero,hg]
        ·linarith only[hk,h.q.hi,h.q.hc,h.b0,uv,ie,wax0,bone,hg,d4x2,wax1,d4x3,h.pay.pos,h.q.he.1,h.so,d3x0,bzero,d4x1]
        ·linarith only[hk,h.q.hi,d4x2,h.q.hc,h.b0,uv,ie,wax0,bone,hg,wax1,d4x3,h.pay.pos,h.q.he.1,h.so,d3x0,bzero,d4x1]
        ·linarith only[hk,h.q.hi,h.q.hc,h.b0,uv,ie,wax0,bone,d4x1,hg,wax1,d4x0,h.pay.pos,h.q.he.1,h.so,d3x0,bzero,d4x2]
      ·rcases nu with d3x0|d3x0
       ·rcases jlz with d4x0|⟨d4x0,d4x1⟩|d4x0
        ·linarith only[hL,d4x0]
        ·rcases eqn2 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hk,h.q.hi,h.q.hc,h.b0,uv,ie,d5x0,bone,hg,hX,wax1,d5x1,h.q.he.1,h.pay.pos,h.so,d2x0,bzero,d4x0]
         ·linarith only[h.so,hk,h.q.ha,d3x0,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,hg,d5x2,wax1,d5x3,wax0,h.pay.pos,av,bzero,d4x0]
         ·linarith only[h.so,hk,h.q.ha,d5x2,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,hg,d3x0,wax1,d5x3,wax0,h.pay.pos,av,bzero,d4x0]
         ·linarith only[d4x1,d5x0]
        ·rcases eqn2 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hk,h.q.hi,h.q.hc,h.b0,uv,ie,d5x0,bone,hg,hX,wax1,d5x1,h.q.he.1,h.pay.pos,h.so,d2x0,bzero,d4x0]
         ·linarith only[h.so,hk,h.q.ha,d3x0,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,hg,d5x2,wax1,d5x3,wax0,h.pay.pos,av,bzero,d4x0]
         ·linarith only[h.so,hk,h.q.ha,d5x2,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,hg,d3x0,wax1,d5x3,wax0,h.pay.pos,av,bzero,d4x0]
         ·linarith only[h.so,hk,h.q.ha,d3x0,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,d5x2,hg,wax1,d5x1,wax0,h.pay.pos,av,bzero,d4x0]
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[hk,h.q.hi,d0x0,h.q.hc,h.b0,h.q.he.1,ie,h.pay.pos,uv,bone,wax0,hX,wax1,d4x1,lmu3,d3x0,h.so,bzero,hg]
        ·linarith only[hk,h.q.hi,h.q.hc,h.b0,h.q.he.1,ie,h.pay.pos,uv,bone,hg,d4x2,wax1,d4x3,wax0,d3x0,h.so,bzero,d4x1]
        ·linarith only[hk,h.q.hi,d4x2,h.q.hc,h.b0,h.q.he.1,ie,h.pay.pos,uv,bone,hg,wax1,d4x3,wax0,d3x0,h.so,bzero,d4x1]
        ·linarith only[hk,h.q.hi,h.q.hc,h.b0,h.q.he.1,ie,h.pay.pos,uv,bone,d4x1,hg,wax1,d4x0,wax0,d3x0,h.so,bzero,d4x2]
     ·rcases nu2 with d2x0|d2x0
      ·rcases nu with d3x0|d3x0
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[d1x0,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,xmu3,h.q.hv.1,h.pay.pos,av,bone,d1x1,h.q.hi,wax1,d4x1,wax0,d3x0,hk,bzero,hg]
        ·linarith only[d1x1,h.q.he.1,d1x0,h.q.ha,h.q.hc,h.b0,xmu3,h.q.hv.1,h.pay.pos,av,bone,hg,h.q.hi,wax1,d4x3,wax0,d3x0,hk,bzero,h.so]
        ·linarith only[d1x1,h.q.he.1,d1x0,h.q.ha,h.q.hv.1,h.q.hc,h.b0,h.q.hi,xmu3,h.pay.pos,av,bone,hg,wax1,d4x3,wax0,d3x0,hk,bzero,h.so]
        ·linarith only[h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hi,h.q.hv.1,h.pay.pos,av,bone,d4x1,hg,wax1,d4x0,wax0,d3x0,hk,bzero,d4x2]
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[d1x0,h.q.hi,d3x0,h.q.hc,h.b0,xmu3,ie,wax0,bone,d1x1,uv,wax1,d4x1,h.pay.pos,h.q.he.1,h.so,hk,bzero,hg]
        ·linarith only[d1x1,h.q.hi,d3x0,h.q.hc,h.b0,xmu3,d1x0,wax0,bone,hg,uv,wax1,d4x3,h.pay.pos,h.q.he.1,h.so,hk,bzero,ie]
        ·linarith only[xmu3,d1x1,h.q.hi,d3x0,h.q.hc,h.b0,uv,d1x0,wax0,bone,hg,wax1,d4x3,h.pay.pos,h.q.he.1,h.so,hk,bzero,ie]
        ·linarith only[h.q.hi,d3x0,h.q.hc,h.b0,uv,ie,wax0,bone,d4x1,hg,wax1,d4x0,h.pay.pos,h.q.he.1,h.so,hk,bzero,d4x2]
      ·rcases nu with d3x0|d3x0
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[d1x0,h.q.hi,d2x0,h.q.hc,h.b0,xmu3,ie,d4x0,bone,d1x1,uv,wax1,d4x1,h.q.he.1,h.pay.pos,h.so,hk,bzero,hg]
        ·linarith only[h.so,d1x1,h.q.ha,d3x0,h.q.hc,h.b0,xmu3,d1x0,h.q.hi,bone,hg,h.q.he.1,wax1,d4x3,wax0,h.pay.pos,av,hk,bzero,h.q.hv.1]
        ·linarith only[xmu3,d1x1,h.q.ha,h.so,h.q.hc,h.b0,h.q.he.1,d1x0,h.q.hi,bone,hg,d3x0,wax1,d4x3,wax0,h.pay.pos,av,hk,bzero,h.q.hv.1]
        ·linarith only[h.so,h.q.ha,d3x0,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,d4x1,hg,wax1,d4x0,wax0,h.pay.pos,av,hk,bzero,d4x2]
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[d1x0,h.q.hi,hk,h.q.hc,h.b0,h.q.he.1,xmu3,h.pay.pos,uv,bone,d1x1,ie,wax1,d4x1,wax0,d3x0,h.so,bzero,hg]
        ·linarith only[d1x1,h.q.hi,d1x0,h.q.hc,h.b0,h.q.he.1,xmu3,h.pay.pos,uv,bone,hg,ie,wax1,d4x3,wax0,d3x0,h.so,bzero,hk]
        ·linarith only[d1x1,h.q.hi,ie,h.q.hc,h.b0,h.q.he.1,xmu3,h.pay.pos,uv,bone,hg,d1x0,wax1,d4x3,wax0,d3x0,h.so,bzero,hk]
        ·linarith only[h.q.hi,hk,h.q.hc,h.b0,h.q.he.1,ie,h.pay.pos,uv,bone,d4x1,hg,wax1,d4x0,wax0,d3x0,h.so,bzero,d4x2]
   ·rcases nu3 with d0x0|d0x0
    ·rcases nu2 with d1x0|d1x0
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hi,h.q.hv.1,h.pay.pos,av,bone,wax3,wax2,hg,d3x1,d3x0,d1x0,bzero,wax1]
       ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d0x0,h.q.hc,h.b0,h.q.hi,h.q.hv.1,h.pay.pos,av,bone,wax3,wax0,hg,d3x3,xmu3,d2x0,bzero,wax1]
       ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d3x2,h.q.hc,h.b0,h.q.hi,h.q.hv.1,h.pay.pos,av,bone,wax3,hg,d3x3,wax0,d2x0,bzero,wax1]
       ·linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hi,h.q.hv.1,h.pay.pos,av,bone,d3x1,wax3,hg,d3x0,wax0,d2x0,bzero,d3x2]
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,wax3,wax2,hg,d3x1,h.pay.pos,d3x0,av,d1x0,bzero,wax1]
       ·linarith only[h.so,hk,h.q.he.1,d2x0,h.q.hc,h.b0,uv,ie,h.q.hi,bone,wax3,wax0,hg,d3x3,h.pay.pos,xmu,bzero,wax1]
       ·linarith only[h.so,hk,h.q.he.1,d2x0,d3x2,h.q.hc,h.b0,uv,ie,h.q.hi,bone,wax3,hg,d3x3,h.pay.pos,wax0,bzero,wax1]
       ·linarith only[h.so,hk,h.q.he.1,d2x0,h.q.hc,h.b0,uv,ie,h.q.hi,bone,d3x1,wax3,hg,d3x0,h.pay.pos,wax0,bzero,d3x2]
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[hk,h.q.hi,d1x0,h.q.hc,h.b0,uv,ie,d3x0,bone,wax3,wax2,hg,d3x1,h.pay.pos,h.so,h.q.he.1,bzero,wax1]
       ·linarith only[h.so,hk,h.q.he.1,d1x0,h.q.hc,h.b0,uv,ie,h.q.hi,bone,wax3,d3x0,hg,d3x3,xmu2,h.pay.pos,bzero,wax1]
       ·linarith only[h.so,hk,h.q.ha,d3x2,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,wax3,hg,d3x3,wax0,h.pay.pos,av,d2x0,bzero,wax1]
       ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,d3x1,wax3,hg,d3x0,wax0,h.pay.pos,av,d2x0,bzero,d3x2]
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[hk,h.q.hi,d1x0,h.q.hc,h.b0,uv,ie,d3x0,bone,wax3,wax2,hg,d3x1,h.pay.pos,h.so,h.q.he.1,bzero,wax1]
       ·linarith only[h.so,hk,h.q.he.1,d1x0,h.q.hc,h.b0,uv,ie,h.q.hi,bone,wax3,wax0,hg,d3x3,h.pay.pos,d2x0,xmu2,bzero,wax1]
       ·linarith only[h.so,hk,h.q.he.1,d3x2,h.q.hc,h.b0,uv,ie,h.q.hi,bone,wax3,hg,d3x3,h.pay.pos,d2x0,wax0,bzero,wax1]
       ·linarith only[h.so,hk,h.q.he.1,h.q.hc,h.b0,uv,ie,h.q.hi,bone,d3x1,wax3,hg,d3x0,h.pay.pos,d2x0,wax0,bzero,d3x2]
    ·rcases nearDiv53 nuq3 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu2 with d2x0|d2x0
      ·rcases nu with d3x0|d3x0
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.so,hk,h.q.ha,d2x0,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,wax3,wax2,hg,d4x1,d4x0,av,h.pay.pos,bzero,wax1]
        ·linarith only[h.so,hk,d0x0,h.q.ha,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,wax3,wax0,hg,d4x3,xmu3,d3x0,av,h.pay.pos,bzero,wax1]
        ·linarith only[h.so,hk,h.q.ha,d4x2,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,wax3,hg,d4x3,wax0,d3x0,av,h.pay.pos,bzero,wax1]
        ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,d4x1,wax3,hg,d4x0,wax0,d3x0,av,h.pay.pos,bzero,d4x2]
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.so,hk,h.q.ha,d2x0,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,wax3,wax2,hg,d4x1,h.pay.pos,d4x0,av,bzero,wax1]
        ·linarith only[h.so,hk,h.q.he.1,d0x0,h.q.hc,h.b0,uv,ie,h.q.hi,bone,wax3,wax0,hg,d4x3,h.pay.pos,xmu3,d3x0,bzero,wax1]
        ·linarith only[h.so,hk,h.q.he.1,d4x2,h.q.hc,h.b0,uv,ie,h.q.hi,bone,wax3,hg,d4x3,h.pay.pos,wax0,d3x0,bzero,wax1]
        ·linarith only[h.so,hk,h.q.he.1,h.q.hc,h.b0,uv,ie,h.q.hi,bone,d4x1,wax3,hg,d4x0,h.pay.pos,wax0,d3x0,bzero,d4x2]
      ·rcases nu with d3x0|d3x0
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[hk,h.q.hi,h.q.hc,h.b0,uv,ie,d4x0,bone,wax3,wax2,hg,d4x1,h.q.he.1,h.pay.pos,h.so,d2x0,bzero,wax1]
        ·linarith only[h.so,hk,h.q.he.1,d0x0,h.q.hc,h.b0,uv,ie,h.q.hi,bone,wax3,d4x0,hg,d4x3,xmu3,h.pay.pos,d2x0,bzero,wax1]
        ·linarith only[h.so,hk,h.q.ha,d4x2,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,wax3,d3x0,hg,d4x3,wax0,h.pay.pos,av,bzero,wax1]
        ·linarith only[h.so,hk,h.q.ha,d3x0,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,d4x1,wax3,hg,d4x0,wax0,h.pay.pos,av,bzero,d4x2]
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[hk,h.q.hi,h.q.hc,h.b0,h.q.he.1,ie,h.pay.pos,uv,bone,wax3,wax2,hg,d4x1,d4x0,h.so,d2x0,bzero,wax1]
        ·linarith only[hk,h.q.hi,d0x0,h.q.hc,h.b0,h.q.he.1,ie,h.pay.pos,uv,bone,wax3,wax0,hg,d4x3,xmu3,d3x0,h.so,bzero,wax1]
        ·linarith only[hk,h.q.hi,d4x2,h.q.hc,h.b0,h.q.he.1,ie,h.pay.pos,uv,bone,wax3,hg,d4x3,wax0,d3x0,h.so,bzero,wax1]
        ·linarith only[hk,h.q.hi,h.q.hc,h.b0,h.q.he.1,ie,h.pay.pos,uv,bone,d4x1,wax3,hg,d4x0,wax0,d3x0,h.so,bzero,d4x2]
     ·rcases nu2 with d2x0|d2x0
      ·rcases nu with d3x0|d3x0
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[d1x1,h.q.he.1,d1x0,h.q.ha,d2x0,h.q.hc,h.b0,xmu3,h.q.hv.1,h.pay.pos,av,bone,wax3,h.q.hi,hg,d4x1,d4x0,hk,bzero,h.so]
        ·linarith only[d1x1,h.q.he.1,d1x0,h.q.ha,h.q.hc,h.b0,xmu3,h.q.hv.1,h.pay.pos,av,bone,wax3,h.q.hi,hg,d4x3,wax0,d3x0,hk,bzero,h.so]
        ·linarith only[d1x1,h.q.he.1,d1x0,h.q.ha,h.q.hv.1,h.q.hc,h.b0,h.q.hi,xmu3,h.pay.pos,av,bone,wax3,hg,d4x3,wax0,d3x0,hk,bzero,h.so]
        ·linarith only[h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hi,h.q.hv.1,h.pay.pos,av,bone,d4x1,wax3,hg,d4x0,wax0,d3x0,hk,bzero,d4x2]
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.so,d1x1,h.q.ha,d2x0,h.q.hc,h.b0,xmu3,d1x0,h.q.hi,bone,wax3,h.q.he.1,hg,d4x1,h.pay.pos,d4x0,av,hk,bzero,h.q.hv.1]
        ·linarith only[h.so,d1x1,h.q.he.1,d3x0,h.q.hc,h.b0,xmu3,d1x0,h.q.hi,bone,wax3,uv,hg,d4x3,h.pay.pos,wax0,hk,bzero,ie]
        ·linarith only[xmu3,d1x1,h.q.he.1,d3x0,h.so,h.q.hc,h.b0,uv,d1x0,h.q.hi,bone,wax3,hg,d4x3,h.pay.pos,wax0,hk,bzero,ie]
        ·linarith only[h.so,h.q.he.1,d3x0,h.q.hc,h.b0,uv,ie,h.q.hi,bone,d4x1,wax3,hg,d4x0,h.pay.pos,wax0,hk,bzero,d4x2]
      ·rcases nu with d3x0|d3x0
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[d1x1,h.q.hi,d2x0,h.q.hc,h.b0,xmu3,d1x0,d4x0,bone,wax3,uv,hg,d4x1,h.q.he.1,h.pay.pos,h.so,hk,bzero,ie]
        ·linarith only[h.so,d1x1,h.q.he.1,d2x0,h.q.hc,h.b0,xmu3,d1x0,h.q.hi,bone,wax3,uv,hg,d4x3,d4x0,h.pay.pos,hk,bzero,ie]
        ·linarith only[xmu3,d1x1,h.q.ha,h.so,h.q.hc,h.b0,h.q.he.1,d1x0,h.q.hi,bone,wax3,d3x0,hg,d4x3,wax0,h.pay.pos,av,hk,bzero,h.q.hv.1]
        ·linarith only[h.so,h.q.ha,d3x0,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,d4x1,wax3,hg,d4x0,wax0,h.pay.pos,av,hk,bzero,d4x2]
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[d1x1,h.q.hi,hk,h.q.hc,h.b0,h.q.he.1,xmu3,h.pay.pos,uv,bone,wax3,ie,hg,d4x1,d1x0,h.so,d2x0,bzero,d4x0]
        ·linarith only[d1x1,h.q.hi,hk,h.q.hc,h.b0,h.q.he.1,ie,h.pay.pos,uv,bone,wax3,wax0,hg,d4x3,d1x0,d3x0,h.so,bzero,xmu3]
        ·linarith only[d1x1,h.q.hi,ie,h.q.hc,h.b0,h.q.he.1,xmu3,h.pay.pos,uv,bone,wax3,hk,hg,d4x3,d1x0,d3x0,h.so,bzero,wax0]
        ·linarith only[h.q.hi,hk,h.q.hc,h.b0,h.q.he.1,ie,h.pay.pos,uv,bone,d4x1,wax3,hg,d4x0,wax0,d3x0,h.so,bzero,d4x2]
   ·rcases nu3 with d0x0|d0x0
    ·rcases nu2 with d1x0|d1x0
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[hk,h.q.he.1,h.so,h.q.ha,wax2,h.q.hc,h.b0,h.q.hi,h.q.hv.1,h.pay.pos,av,bone,hg,wax1,d3x1,d3x0,d1x0,bzero,wax3]
       ·linarith only[hk,h.q.he.1,h.so,h.q.ha,wax2,h.q.hc,h.b0,h.q.hi,h.q.hv.1,h.pay.pos,av,bone,hg,wax1,d3x3,d3x0,d1x0,bzero,wax3]
       ·linarith only[hk,h.q.he.1,h.so,h.q.ha,wax0,h.q.hc,h.b0,h.q.hi,h.q.hv.1,h.pay.pos,av,bone,hg,d0x0,xmu3,d3x3,lmu3,d2x0,bzero,wax3]
       ·linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hi,h.q.hv.1,h.pay.pos,av,bone,d3x1,hg,d3x2,d3x0,wax0,d2x0,bzero,wax3]
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[h.so,hk,h.q.ha,wax2,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,hg,wax1,d3x1,h.pay.pos,d3x0,av,d1x0,bzero,wax3]
       ·linarith only[h.so,hk,h.q.ha,wax2,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,hg,wax1,d3x3,h.pay.pos,d3x0,av,d1x0,bzero,wax3]
       ·linarith only[h.so,hk,h.q.ha,d3x0,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,hg,d0x0,xmu3,d3x3,h.pay.pos,lmu3,av,d1x0,bzero,wax3]
       ·linarith only[h.so,hk,h.q.he.1,d2x0,h.q.hc,h.b0,uv,ie,h.q.hi,bone,d3x1,hg,d3x2,d3x0,h.pay.pos,wax0,bzero,wax3]
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[hk,h.q.hi,d1x0,wax2,h.q.hc,h.b0,uv,ie,d3x0,bone,hg,wax1,d3x1,h.pay.pos,h.so,h.q.he.1,bzero,wax3]
       ·linarith only[h.so,hk,h.q.he.1,d1x0,wax2,h.q.hc,h.b0,uv,ie,h.q.hi,bone,hg,wax1,d3x3,d3x0,h.pay.pos,bzero,wax3]
       ·linarith only[h.so,hk,h.q.ha,wax0,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,hg,d0x0,xmu3,d3x3,lmu3,h.pay.pos,av,d2x0,bzero,wax3]
       ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,d3x1,hg,d3x2,d3x0,wax0,h.pay.pos,av,d2x0,bzero,wax3]
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[hk,h.q.hi,d1x0,wax2,h.q.hc,h.b0,uv,ie,d3x0,bone,hg,wax1,d3x1,h.pay.pos,h.so,h.q.he.1,bzero,wax3]
       ·linarith only[h.so,hk,h.q.he.1,d1x0,wax2,h.q.hc,h.b0,uv,ie,h.q.hi,bone,hg,wax1,d3x3,h.pay.pos,d3x0,bzero,wax3]
       ·linarith only[h.so,hk,h.q.he.1,wax0,h.q.hc,h.b0,uv,ie,h.q.hi,bone,hg,d0x0,xmu3,d3x3,h.pay.pos,d2x0,av,lmu3,bzero,wax3]
       ·linarith only[h.so,hk,h.q.he.1,h.q.hc,h.b0,uv,ie,h.q.hi,bone,d3x1,hg,d3x2,d3x0,h.pay.pos,d2x0,wax0,bzero,wax3]
    ·rcases nearDiv53 nuq3 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu2 with d2x0|d2x0
      ·rcases nu with d3x0|d3x0
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.so,hk,h.q.ha,wax2,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,hg,d2x0,wax1,d4x1,d4x0,av,h.pay.pos,bzero,wax3]
        ·linarith only[h.so,hk,h.q.ha,wax2,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,hg,d2x0,wax1,d4x3,d4x0,av,h.pay.pos,bzero,wax3]
        ·linarith only[h.so,hk,h.q.ha,wax0,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,hg,d2x0,xmu2,d4x3,lmu2,d3x0,av,h.pay.pos,bzero,wax3]
        ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,d4x1,hg,d4x2,d4x0,wax0,d3x0,av,h.pay.pos,bzero,wax3]
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.so,hk,h.q.ha,wax2,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,hg,d2x0,wax1,d4x1,h.pay.pos,d4x0,av,bzero,wax3]
        ·linarith only[h.so,hk,h.q.ha,wax2,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,hg,d2x0,wax1,d4x3,h.pay.pos,d4x0,av,bzero,wax3]
        ·linarith only[h.so,hk,h.q.ha,d4x0,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,hg,d2x0,xmu2,d4x3,h.pay.pos,lmu2,av,bzero,wax3]
        ·linarith only[h.so,hk,h.q.he.1,h.q.hc,h.b0,uv,ie,h.q.hi,bone,d4x1,hg,d4x2,d4x0,h.pay.pos,wax0,d3x0,bzero,wax3]
      ·rcases nu with d3x0|d3x0
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[hk,h.q.hi,wax2,h.q.hc,h.b0,uv,ie,d4x0,bone,hg,wax1,d4x1,h.q.he.1,h.pay.pos,h.so,d2x0,bzero,wax3]
        ·linarith only[h.so,hk,h.q.he.1,wax2,h.q.hc,h.b0,uv,ie,h.q.hi,bone,hg,wax1,d4x3,d4x0,h.pay.pos,d2x0,bzero,wax3]
        ·linarith only[h.so,hk,h.q.ha,wax0,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,hg,d3x0,xmu,d4x3,lmu,h.pay.pos,av,bzero,wax3]
        ·linarith only[h.so,hk,h.q.ha,d3x0,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,d4x1,hg,d4x2,d4x0,wax0,h.pay.pos,av,bzero,wax3]
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[hk,h.q.hi,wax2,h.q.hc,h.b0,h.q.he.1,ie,h.pay.pos,uv,bone,hg,wax1,d4x1,d4x0,h.so,d2x0,bzero,wax3]
        ·linarith only[hk,h.q.hi,wax2,h.q.hc,h.b0,h.q.he.1,ie,h.pay.pos,uv,bone,hg,wax1,d4x3,d4x0,h.so,d2x0,bzero,wax3]
        ·linarith only[hk,h.q.hi,wax0,h.q.hc,h.b0,h.q.he.1,ie,h.pay.pos,uv,bone,hg,d0x0,xmu3,d4x3,lmu3,d3x0,h.so,bzero,wax3]
        ·linarith only[hk,h.q.hi,h.q.hc,h.b0,h.q.he.1,ie,h.pay.pos,uv,bone,d4x1,hg,d4x2,d4x0,wax0,d3x0,h.so,bzero,wax3]
     ·rcases nu2 with d2x0|d2x0
      ·rcases nu with d3x0|d3x0
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[d1x1,h.q.he.1,d1x0,h.q.ha,h.q.hv.1,h.q.hc,h.b0,h.q.hi,xmu3,h.pay.pos,av,bone,hg,d2x0,h.so,d4x1,d4x0,hk,bzero,wax3]
        ·linarith only[d1x1,h.q.he.1,d1x0,h.q.ha,h.q.hv.1,h.q.hc,h.b0,h.q.hi,xmu3,h.pay.pos,av,bone,hg,d2x0,h.so,d4x3,d4x0,hk,bzero,wax3]
        ·linarith only[d1x1,h.q.he.1,d1x0,h.q.ha,h.q.hv.1,h.q.hc,h.b0,h.q.hi,xmu3,h.pay.pos,av,bone,hg,h.so,d4x3,wax0,d3x0,hk,bzero,wax3]
        ·linarith only[h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hi,h.q.hv.1,h.pay.pos,av,bone,d4x1,hg,d4x2,d4x0,wax0,d3x0,hk,bzero,wax3]
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[xmu3,d1x1,h.q.ha,h.so,h.q.hc,h.b0,h.q.he.1,d1x0,h.q.hi,bone,hg,d2x0,h.q.hv.1,d4x1,h.pay.pos,d4x0,av,hk,bzero,wax3]
        ·linarith only[xmu3,d1x1,h.q.ha,h.so,h.q.hc,h.b0,h.q.he.1,d1x0,h.q.hi,bone,hg,d2x0,h.q.hv.1,d4x3,h.pay.pos,d4x0,av,hk,bzero,wax3]
        ·linarith only[xmu3,d1x1,h.q.ha,h.so,h.q.hc,h.b0,h.q.he.1,d1x0,h.q.hi,bone,hg,d2x0,h.q.hv.1,d4x3,h.pay.pos,d4x0,av,hk,bzero,wax3]
        ·linarith only[h.so,h.q.he.1,d3x0,h.q.hc,h.b0,uv,ie,h.q.hi,bone,d4x1,hg,d4x2,d4x0,h.pay.pos,wax0,hk,bzero,wax3]
      ·rcases nu with d3x0|d3x0
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[xmu3,d1x1,h.q.hi,d2x0,h.q.hc,h.b0,uv,d1x0,d4x0,bone,hg,ie,d4x1,h.q.he.1,h.pay.pos,h.so,hk,bzero,wax3]
        ·linarith only[xmu3,d1x1,h.q.he.1,d2x0,h.so,h.q.hc,h.b0,uv,d1x0,h.q.hi,bone,hg,ie,d4x3,d4x0,h.pay.pos,hk,bzero,wax3]
        ·linarith only[xmu3,d1x1,h.q.ha,h.so,h.q.hc,h.b0,h.q.he.1,d1x0,h.q.hi,bone,hg,d3x0,h.q.hv.1,d4x3,wax0,h.pay.pos,av,hk,bzero,wax3]
        ·linarith only[h.so,h.q.ha,d3x0,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,d4x1,hg,d4x2,d4x0,wax0,h.pay.pos,av,hk,bzero,wax3]
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[d1x1,h.q.hi,ie,h.q.hc,h.b0,h.q.he.1,xmu3,h.pay.pos,uv,bone,hg,hk,d4x0,d4x1,d1x0,h.so,d2x0,bzero,wax3]
        ·linarith only[d1x1,h.q.hi,ie,h.q.hc,h.b0,h.q.he.1,xmu3,h.pay.pos,uv,bone,hg,hk,d4x0,d4x3,d1x0,h.so,d2x0,bzero,wax3]
        ·linarith only[d1x1,h.q.hi,wax0,h.q.hc,h.b0,h.q.he.1,ie,h.pay.pos,uv,bone,hg,hk,xmu3,d4x3,d1x0,d3x0,h.so,bzero,wax3]
        ·linarith only[h.q.hi,hk,h.q.hc,h.b0,h.q.he.1,ie,h.pay.pos,uv,bone,d4x1,hg,d4x2,d4x0,wax0,d3x0,h.so,bzero,wax3]
   ·rcases nu3 with d0x0|d0x0
    ·rcases nu2 with d1x0|d1x0
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hi,h.q.hv.1,h.pay.pos,av,bone,wax1,hg,wax0,d3x1,d3x0,d1x0,bzero,wax2]
       ·linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hi,h.q.hv.1,h.pay.pos,av,bone,wax1,hg,wax0,d3x3,d3x0,d1x0,bzero,wax2]
       ·linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hi,h.q.hv.1,h.pay.pos,av,bone,wax1,hg,wax0,d3x3,d3x0,d1x0,bzero,wax2]
       ·linarith only[hk,re,h.so,ie,d0x0,g0x0,h.b0,h.q.hi,uk,h.pay.pos,av,bone,h.q.hr,cm,d3x2,xmu3,lmu3,bzero,wax2]
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,wax1,hg,wax0,d3x1,h.pay.pos,d3x0,av,d1x0,bzero,wax2]
       ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,wax1,hg,wax0,d3x3,h.pay.pos,d3x0,av,d1x0,bzero,wax2]
       ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,wax1,hg,wax0,d3x3,h.pay.pos,d3x0,av,d1x0,bzero,wax2]
       ·linarith only[h.so,hk,ur,h.q.he.1,d0x0,g0x0,h.b0,h.q.hs,h.q.hi,bone,rv,cm,d3x2,xmu3,h.pay.pos,lmu3,av,bzero,wax2]
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[hk,h.q.hi,d1x0,h.q.hc,h.b0,uv,ie,d3x0,bone,wax1,hg,wax0,d3x1,h.pay.pos,h.so,h.q.he.1,bzero,wax2]
       ·linarith only[h.so,hk,h.q.he.1,d1x0,h.q.hc,h.b0,uv,ie,h.q.hi,bone,wax1,hg,wax0,d3x3,d3x0,h.pay.pos,bzero,wax2]
       ·linarith only[h.so,hk,h.q.he.1,d1x0,h.q.hc,h.b0,uv,ie,h.q.hi,bone,wax1,hg,wax0,d3x3,d3x0,h.pay.pos,bzero,wax2]
       ·linarith only[h.so,hk,ur,h.q.he.1,d0x0,g0x0,h.b0,h.q.hs,h.q.hi,bone,rv,cm,d3x2,xmu3,lmu3,h.pay.pos,av,bzero,wax2]
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[hk,h.q.hi,d1x0,h.q.hc,h.b0,uv,ie,d3x0,bone,wax1,hg,wax0,d3x1,h.pay.pos,h.so,h.q.he.1,bzero,wax2]
       ·linarith only[h.so,hk,h.q.he.1,d1x0,h.q.hc,h.b0,uv,ie,h.q.hi,bone,wax1,hg,wax0,d3x3,h.pay.pos,d3x0,bzero,wax2]
       ·linarith only[h.so,hk,h.q.he.1,d1x0,h.q.hc,h.b0,uv,ie,h.q.hi,bone,wax1,hg,wax0,d3x3,h.pay.pos,d3x0,bzero,wax2]
       ·linarith only[h.so,hk,ur,h.q.he.1,d0x0,g0x0,h.b0,h.q.hs,h.q.hi,bone,rv,cm,d3x2,xmu3,h.pay.pos,av,lmu3,bzero,wax2]
    ·rcases nu2 with d1x0|d1x0
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[h.so,hk,h.q.ha,d1x0,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,wax1,hg,wax0,d3x1,d3x0,av,h.pay.pos,bzero,wax2]
       ·linarith only[h.so,hk,h.q.ha,d1x0,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,wax1,hg,wax0,d3x3,d3x0,av,h.pay.pos,bzero,wax2]
       ·linarith only[h.so,hk,h.q.ha,d1x0,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,wax1,hg,wax0,d3x3,d3x0,av,h.pay.pos,bzero,wax2]
       ·linarith only[h.so,hk,ur,h.q.he.1,d1x0,g0x0,h.b0,h.q.hs,h.q.hi,bone,rv,cm,d3x2,xmu2,lmu2,av,h.pay.pos,bzero,wax2]
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[h.so,hk,h.q.ha,d1x0,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,wax1,hg,wax0,d3x1,h.pay.pos,d3x0,av,bzero,wax2]
       ·linarith only[h.so,hk,h.q.ha,d1x0,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,wax1,hg,wax0,d3x3,h.pay.pos,d3x0,av,bzero,wax2]
       ·linarith only[h.so,hk,h.q.ha,d1x0,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,wax1,hg,wax0,d3x3,h.pay.pos,d3x0,av,bzero,wax2]
       ·linarith only[h.so,hk,ur,h.q.he.1,d1x0,g0x0,h.b0,h.q.hs,h.q.hi,bone,rv,cm,d3x2,xmu2,h.pay.pos,lmu2,av,bzero,wax2]
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[hk,h.q.hi,h.q.hc,h.b0,uv,ie,d3x0,bone,wax1,hg,wax0,d3x1,h.q.he.1,h.pay.pos,h.so,d1x0,bzero,wax2]
       ·linarith only[h.so,hk,h.q.he.1,h.q.hc,h.b0,uv,ie,h.q.hi,bone,wax1,hg,wax0,d3x3,d3x0,h.pay.pos,d1x0,bzero,wax2]
       ·linarith only[h.so,hk,h.q.he.1,h.q.hc,h.b0,uv,ie,h.q.hi,bone,wax1,hg,wax0,d3x3,d3x0,h.pay.pos,d1x0,bzero,wax2]
       ·linarith only[h.so,hk,ur,h.q.he.1,d2x0,g0x0,h.b0,h.q.hs,h.q.hi,bone,rv,cm,d3x2,xmu,lmu,h.pay.pos,av,bzero,wax2]
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[hk,h.q.hi,h.q.hc,h.b0,h.q.he.1,ie,h.pay.pos,uv,bone,wax1,hg,wax0,d3x1,d3x0,h.so,d1x0,bzero,wax2]
       ·linarith only[hk,h.q.hi,h.q.hc,h.b0,h.q.he.1,ie,h.pay.pos,uv,bone,wax1,hg,wax0,d3x3,d3x0,h.so,d1x0,bzero,wax2]
       ·linarith only[hk,h.q.hi,h.q.hc,h.b0,h.q.he.1,ie,h.pay.pos,uv,bone,wax1,hg,wax0,d3x3,d3x0,h.so,d1x0,bzero,wax2]
       ·rcases jlz with d4x0|⟨d4x0,d4x1⟩|d4x0
        ·linarith only[d4x0,wax0]
        ·linarith only[d4x1,wax0]
        ·rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
         ·linarith only[h.so,hk,h.q.hi,g0x0,h.b0,h.q.he.1,ie,h.pay.pos,ur,d5x0,wax1,cm,d3x2,d4x0,rv,bzero,wax2]
         ·linarith only[h.q.hK,hk,h.q.he.1,d5x0,h.q.hi,g0x0,h.bi,h.q.hs,h.pay.pos,bone,un,wax1,cm,d3x2,d4x0,rv,wax2]
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y3:=rest3 (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with d0x0|d0x0
   ·rcases nu2 with d1x0|d1x0
    ·rcases nu with d2x0|d2x0
     ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d0x0,h.q.hv.1,h.b0,h.q.hi,cm,h.pay.pos,av,bone,y2,hX,xmu3,y,lmu3,d2x0,d1x0,bzero,g0x0]
     ·linarith only[cm,hk,d2x0,h.q.ha,d0x0,h.so,h.b0,h.q.he.1,un,h.q.hi,bone,y,h.pay.pos,h.q.hr,lmu3,xmu3,y2,av,d1x0,bzero,g0x0]
    ·rcases nu with d2x0|d2x0
     ·linarith only[cm,hk,d1x0,ie,d0x0,h.so,h.b0,h.q.he.1,un,h.q.hi,bone,y2,h.pay.pos,lmu3,h.q.hr,y,xmu3,av,d2x0,bzero,g0x0]
     ·linarith only[cm,hk,ur,d1x0,h.q.he.1,d0x0,h.so,h.b0,h.q.hs,h.q.hi,bone,y2,h.pay.pos,rv,y,xmu3,d2x0,av,lmu3,bzero,g0x0]
   ·rcases nearDiv53 nuq3 with d1x0|⟨d1x0,d1x1⟩
    ·rcases nu2 with d2x0|d2x0
     ·rcases nu with d3x0|d3x0
      ·linarith only[cm,hk,d0x0,h.q.ha,d2x0,h.so,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,xmu3,h.pay.pos,lmu2,y,y2,d3x0,av,xmu2,bzero,g0x0]
      ·linarith only[cm,hk,d0x0,h.q.ha,d2x0,h.so,h.b0,h.q.he.1,un,h.q.hi,bone,y,h.pay.pos,d1x0,lmu2,xmu2,y2,av,d3x0,bzero,g0x0]
     ·rcases nu with d3x0|d3x0
      ·linarith only[cm,hk,d0x0,ie,d3x0,h.so,h.b0,h.q.he.1,un,h.q.hi,bone,y2,h.pay.pos,lmu,d1x0,y,xmu,av,d2x0,bzero,g0x0]
      ·linarith only[hk,h.q.hi,d0x0,ie,h.b0,h.q.he.1,cm,h.pay.pos,uv,bone,y2,d1x0,xmu3,y,lmu3,d3x0,h.so,d2x0,bzero,g0x0]
    ·rcases nu2 with d2x0|d2x0
     ·rcases nu with d3x0|d3x0
      ·linarith only[d1x0,h.q.he.1,lmu2,h.q.ha,d2x0,h.q.hv.1,h.b0,h.q.hi,cm,h.pay.pos,av,bone,h.so,xmu2,y,y2,d3x0,hk,bzero,g0x0]
      ·linarith only[cm,h.q.hr,d3x0,h.q.ha,d2x0,h.so,h.b0,h.q.he.1,lmu2,h.q.hi,bone,un,h.pay.pos,xmu2,y,y2,av,hk,bzero,g0x0]
     ·rcases nu with d3x0|d3x0
      ·linarith only[cm,h.q.hr,d2x0,ie,d3x0,h.so,h.b0,h.q.he.1,lmu,h.q.hi,bone,un,xmu,h.pay.pos,y,y2,av,hk,bzero,g0x0]
      ·linarith only[h.so,d1x0,h.q.hi,xmu3,ie,h.q.hK,h.q.he.1,cm,h.pay.pos,ur,bone,d1x1,hk,y2,rv,y,d3x0,d2x0,bzero,g0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·have jlz : L<0 ∨ (2*128≤L ∧ L<4*128) ∨ 6*128≤L:=by
     have hh:=jlog rfl g0x0
     clear * - hh
     omega
   have extraJ:=mainJ g0x0
   simp only[Main,JSpec72,zSpec72] at extraJ
   have extra:=mainY g0x0
   simp only[Main,TSpec62,psiSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[hw,high.eq,h.b0,h.q.hv.2,h.q.hv.1,h.so,h.q.ha,wax0,hg]
   ·linarith only[h.q.hv.1,h.q.ha,h.q.hv.2,wax0,h.b0,hw,h.so,high.eq,hg]
   ·rcases extra with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
    ·linarith only[d0x0,wax0]
    ·linarith only[d0x0,wax0]
    ·linarith only[hw,h.q.hv.1,bone,av,ie,h.so,h.q.hc,h.b0,h.q.ha,hg,high.eq,h.pay.pos,wax1,h.q.hX,wax2,d0x2,bzero,wax0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
   ·rcases extra with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
    ·linarith only[d0x0,wax0]
    ·linarith only[d0x0,wax0]
    ·linarith only[d0x0,wax0]
    ·rcases splitGap53 h.modT (by decide) (0) with d1x0|d1x0
     ·rcases splitGap53 h.q.hp (by decide) (57) with d2x0|d2x0
      ·rcases step53 k (69) with d3x0|d3x0
       ·linarith only[d3x0,high.eq,h.q.hv.2,h.q.hv.1,h.q.ha,h.so,h.b0,hg,wax0]
       ·linarith only[high.eq,la,h.q.hv.1,h.q.ha,h.pay.pos,h.q.hc,h.b0,d3x0,hg,d2x0,av,d1x0,h.q.hL,h.q.hX,wax1,d0x1,bzero,wax0]
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·rcases h.highCash64 high with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
        ·linarith only[d4x0,d3x0,d1x0]
        ·linarith only[d2x0,high.eq,h.q.hi,h.q.he.1,g0x0,h.bi,wax0,h.pay.pos,ie,d1x0,d3x0,h.q.hL,h.q.hX,wax1,d0x1,d4x0,bzero,cm]
        ·linarith only[wax0,d4x1,h.so,ie,h.q.hc,h.b0,high.eq,hg,h.pay.pos,d3x0,d1x0,h.q.hL,h.q.hX,wax1,d0x1,h.q.he.1,bzero,h.q.hi]
        ·linarith only[h.q.hv.2,high.eq,h.so,h.q.he.2,hw,h.b0,d4x2,hg,h.q.hv.1,wax0]
       ·rcases splitGap53 h.q.hp (by decide) (58) with d4x0|d4x0
        ·rcases step53 r (116) with d5x0|d5x0
         ·linarith only[h.so,h.q.hv.1,high.eq,d2x0,d3x2,ie,h.b0,wax0,d5x0,hg]
         ·linarith only[hg,h.so,h.q.hv.1,d4x0,h.pay.pos,h.q.hc,h.b0,wax0,d3x2,d5x0,high.eq,d1x0,h.q.hL,h.q.hX,wax1,d0x1,uv,bzero]
        ·linarith only[d4x0,cm,h.so,h.q.he.1,g0x0,h.b0,wax0,uv,h.q.hi,h.q.hv.1,d1x0,h.q.hL,h.q.hX,wax1,d0x1,h.pay.pos,bzero]
     ·rcases splitGap53 h.q.hp (by decide) (57) with d2x0|d2x0
      ·linarith only[d1x0,high.eq,bone,h.b0,h.so,h.q.hc,h.q.ha,h.q.hv.1,hg,h.pay.pos,ie,d2x0,h.q.hL,h.q.hX,wax1,d0x1,un,wax0]
      ·linarith only[d1x0,d2x0,h.q.hi,bone,g0x0,h.b0,wax0,h.pay.pos,ie,h.q.he.1,h.q.hL,h.q.hX,wax1,d0x1,h.so,un,cm]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
   ·rcases extra with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
    ·linarith only[d0x0,wax0]
    ·linarith only[d0x0,wax0]
    ·linarith only[d0x0,wax0]
    ·linarith only[d0x0,wax0]
    ·linarith only[h.b0,high.eq,h.so,h.q.he.1,h.q.hi,h.q.hc,h.q.hv.1,h.pay.pos,hg,av,bone,un,wax1,wax2,wax3,d0x3,bzero,wax0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
   ·rcases extra with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
    ·linarith only[d0x0,wax0]
    ·linarith only[d0x0,wax0]
    ·linarith only[d0x0,wax0]
    ·linarith only[d0x0,wax0]
    ·linarith only[d0x0,wax0]
    ·rcases splitGap53 h.modT (by decide) (0) with d1x0|d1x0
     ·rcases step53 r (89) with d2x0|d2x0
      ·linarith only[h.q.hv.1,h.so,d2x0,h.q.ha,high.eq,h.q.hc,h.b0,h.pay.pos,hg,ie,av,d1x0,h.q.hL,wax1,wax2,d0x2,bzero,wax0]
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
        ·rcases step53 k (83) with d5x0|d5x0
         ·linarith only[ie,h.pay.pos,h.q.hv.1,d5x0,g0x0,h.b0,cm,d2x0,h.so,d3x0,d1x0,h.q.hL,wax1,wax2,d0x2,bzero,wax0]
         ·linarith only[h.q.he.1,h.q.hi,d2x0,d3x0,g0x0,h.bi,d4x0,cm,h.pay.pos,d5x0,d1x0,h.q.hL,wax1,wax2,d0x2,bzero,wax0]
        ·linarith only[ie,high.eq,h.q.hi,h.so,d4x1,h.pay.pos,h.q.hc,d4x0,h.b0,hg,d3x0,d1x0,h.q.hL,wax1,wax2,d0x2,bzero,wax0]
       ·rcases step53 r (91) with d4x0|d4x0
        ·linarith only[high.eq,h.so,d3x2,h.q.hv.1,h.q.hc,d4x0,ie,hg,h.b0,um,d1x0,h.q.hL,wax1,wax2,d0x2,h.pay.pos,bzero,wax0]
        ·linarith only[d4x0,h.q.hv.1,h.so,uv,g0x0,cm,h.q.hi,h.q.he.1,h.b0,d1x0,h.q.hL,wax1,wax2,d0x2,h.pay.pos,bzero,wax0]
     ·rcases step53 r (89) with d2x0|d2x0
      ·linarith only[h.q.hv.1,h.so,bone,h.q.ha,high.eq,h.q.hc,h.b0,h.pay.pos,hg,d1x0,un,ie,h.q.hL,wax1,wax2,d0x2,d2x0,wax0]
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·rcases step53 k (83) with d4x0|d4x0
        ·linarith only[ie,d1x0,bone,d4x0,g0x0,h.b0,cm,d2x0,h.so,un,h.pay.pos,h.q.hL,wax1,wax2,d0x2,h.q.hv.1,wax0]
        ·linarith only[bone,h.q.hi,d2x0,d4x0,g0x0,h.bi,d3x0,cm,d1x0,un,h.pay.pos,h.q.hL,wax1,wax2,d0x2,h.q.he.1,wax0]
       ·linarith only[d1x0,un,d3x4]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·linarith only[d0x0,d1x0]
     ·rcases extra with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2,_⟩|⟨d2x0,d2x1⟩
      ·linarith only[d2x0,wax0]
      ·linarith only[d2x0,wax0]
      ·linarith only[d2x0,wax0]
      ·linarith only[d2x0,wax0]
      ·linarith only[d2x0,wax0]
      ·linarith only[d2x0,wax0]
      ·linarith only[d0x1,cm,high.eq,ie,bone,g0x0,h.bi,lm,d1x1,high.w2,h.q.he.1,av,wax1,h.q.hX,wax2,d2x2,h.q.hi,wax0]
      ·linarith only[wax0,d2x0]
    ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
     ·linarith only[d1x0,wax0]
     ·linarith only[d1x0,wax0]
     ·linarith only[d1x0,wax0]
     ·linarith only[d1x0,wax0]
     ·linarith only[d1x0,wax0]
     ·linarith only[d1x0,wax0]
     ·rcases jlz with d2x0|⟨d2x0,d2x1⟩|d2x0
      ·linarith only[d2x0,wax1]
      ·rcases splitGap53 h.q.hp (by decide) (42) with d3x0|d3x0
       ·rcases step53 p (373) with d4x0|d4x0
        ·linarith only[d0x3,h.q.hv.1,h.q.hv.2,d0x1,d4x0,high.eq,g0x0,h.q.he.2,d3x0,wax0]
        ·linarith only[av,d0x2,d3x0,h.q.ha,high.eq,h.q.hc,h.bi,hg,d4x0,d2x0,d0x0,h.q.hv.1,h.q.hv.2,h.q.hX,wax2,d1x2,bzero,wax0]
       ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
        ·linarith only[d0x3,high.eq,d4x0,h.q.he.1,h.q.hi,g0x0,h.bi,d0x1,d2x0,d0x0,ut,cm,h.q.hX,wax2,d1x2,d3x0,bzero,wax0]
        ·linarith only[d0x3,high.eq,high.w2,d4x0,h.q.hi,g0x0,h.bi,ie,d2x0,uv,d0x0,cm,h.q.hX,wax2,d1x2,d4x1,bzero,wax0]
      ·linarith only[d2x0,h.q.he.1,h.q.hv.1,d0x1,lm,high.eq,g0x0,h.bi,cm,d0x0,ut,d0x3,h.q.hX,wax2,d1x2,high.w2,bzero,wax0]
     ·linarith only[wax0,d1x0]
    ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
     ·linarith only[d1x0,wax0]
     ·linarith only[d1x0,wax0]
     ·linarith only[d1x0,wax0]
     ·linarith only[d1x0,wax0]
     ·linarith only[d1x0,wax0]
     ·linarith only[d1x0,wax0]
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases jlz with d3x0|⟨d3x0,d3x1⟩|d3x0
       ·linarith only[d3x0,wax1]
       ·linarith only[d0x3,cm,h.q.ha,lm,g0x0,h.bi,h.q.hi,d3x0,d2x0,d0x0,ut,d0x1,h.q.hX,wax2,d1x2,high.eq,bzero,wax0]
       ·linarith only[d3x0,cm,h.q.ha,lm,g0x0,h.bi,h.q.hi,d0x1,d2x0,d0x0,ut,d0x3,h.q.hX,wax2,d1x2,high.eq,bzero,wax0]
      ·linarith only[h.q.hi,d0x2,high.w2,h.q.he.2,d2x0,d2x1]
     ·linarith only[wax0,d1x0]
    ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
     ·linarith only[d1x0,wax0]
     ·linarith only[d1x0,wax0]
     ·linarith only[d1x0,wax0]
     ·linarith only[d1x0,wax0]
     ·linarith only[d1x0,wax0]
     ·linarith only[d1x0,wax0]
     ·linarith only[d0x3,h.q.hv.1,cm,high.eq,lm,d0x1,g0x0,h.bi,h.q.he.1,d0x0,ut,wax1,h.q.hX,wax2,d1x2,ie,bzero,wax0]
     ·linarith only[wax0,d1x0]
    ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
     ·linarith only[d1x0,wax0]
     ·linarith only[d1x0,wax0]
     ·linarith only[d1x0,wax0]
     ·linarith only[d1x0,wax0]
     ·linarith only[d1x0,wax0]
     ·linarith only[d1x0,wax0]
     ·linarith only[d0x3,h.q.he.1,h.q.hv.1,d0x1,high.eq,g0x0,h.bi,cm,lm,d0x0,ut,wax1,h.q.hX,wax2,d1x2,ie,bzero,wax0]
     ·linarith only[wax0,d1x0]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·linarith only[d0x0,d1x0]
      ·rcases extra with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2,_⟩|⟨d2x0,d2x1⟩
       ·linarith only[d2x0,wax0]
       ·linarith only[d2x0,wax0]
       ·linarith only[d2x0,wax0]
       ·linarith only[d2x0,wax0]
       ·linarith only[d2x0,wax0]
       ·linarith only[d2x0,wax0]
       ·linarith only[d2x0,wax0]
       ·linarith only[d0x1,cm,high.eq,ie,bone,g0x0,h.bi,lm,d1x1,high.w2,h.q.he.1,av,h.q.hL,h.q.hX,y7,d2x1,h.q.hi,wax0]
     ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
      ·linarith only[d1x0,wax0]
      ·linarith only[d1x0,wax0]
      ·linarith only[d1x0,wax0]
      ·linarith only[d1x0,wax0]
      ·linarith only[d1x0,wax0]
      ·linarith only[d1x0,wax0]
      ·linarith only[d1x0,wax0]
      ·rcases splitGap53 h.q.hp (by decide) (42) with d2x0|d2x0
       ·rcases step53 p (1013) with d3x0|d3x0
        ·linarith only[d0x3,high.eq,h.q.hv.2,d0x1,d3x0,h.q.hv.1,g0x0,h.q.he.2,d2x0,wax0]
        ·linarith only[av,d0x2,d2x0,h.q.ha,high.eq,h.q.hc,h.bi,hg,h.q.hv.2,wax0,d0x0,h.q.hv.1,h.q.hL,h.q.hX,y7,d1x1,bzero,d3x0]
       ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
        ·linarith only[d0x3,d0x1,d3x0,cm,h.q.he.1,g0x0,h.bi,h.q.hi,high.eq,d0x0,ut,h.q.hL,h.q.hX,y7,d1x1,d2x0,bzero,wax0]
        ·linarith only[d0x3,ie,high.w2,cm,d3x0,g0x0,h.bi,h.q.hi,high.eq,uv,d0x0,h.q.hL,h.q.hX,y7,d1x1,d3x1,bzero,wax0]
     ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
      ·linarith only[d1x0,wax0]
      ·linarith only[d1x0,wax0]
      ·linarith only[d1x0,wax0]
      ·linarith only[d1x0,wax0]
      ·linarith only[d1x0,wax0]
      ·linarith only[d1x0,wax0]
      ·linarith only[d1x0,wax0]
      ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
       ·linarith only[d0x3,cm,h.q.ha,lm,g0x0,h.bi,h.q.hi,d0x1,d2x0,d0x0,ut,h.q.hL,h.q.hX,y7,d1x1,high.eq,bzero,wax0]
       ·linarith only[h.q.hi,d0x2,high.w2,h.q.he.2,d2x0,d2x1]
     ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
      ·linarith only[d1x0,wax0]
      ·linarith only[d1x0,wax0]
      ·linarith only[d1x0,wax0]
      ·linarith only[d1x0,wax0]
      ·linarith only[d1x0,wax0]
      ·linarith only[d1x0,wax0]
      ·linarith only[d1x0,wax0]
      ·linarith only[d0x3,h.q.hv.1,h.q.he.1,high.eq,lm,g0x0,h.bi,d0x1,cm,d0x0,ut,h.q.hL,h.q.hX,y7,d1x1,ie,bzero,wax0]
     ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
      ·linarith only[d1x0,wax0]
      ·linarith only[d1x0,wax0]
      ·linarith only[d1x0,wax0]
      ·linarith only[d1x0,wax0]
      ·linarith only[d1x0,wax0]
      ·linarith only[d1x0,wax0]
      ·linarith only[d1x0,wax0]
      ·linarith only[d0x3,h.q.hv.1,cm,d0x1,h.q.he.1,g0x0,h.bi,high.eq,lm,d0x0,ut,h.q.hL,h.q.hX,y7,d1x1,ie,bzero,wax0]
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·linarith only[d0x0,d1x0]
      ·rcases extra with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2,_⟩|⟨d2x0,d2x1⟩
       ·linarith only[d2x0,ge8]
       ·linarith only[d2x0,ge8]
       ·linarith only[d2x0,ge8]
       ·linarith only[d2x0,ge8]
       ·linarith only[d2x0,ge8]
       ·linarith only[d2x0,ge8]
       ·linarith only[d2x0,ge8]
       ·linarith only[d0x1,cm,h.q.he.1,ie,high.eq,g0x0,h.bi,bone,d1x1,high.w2,lm,av,h.q.hL,h.q.hX,wax1,d2x1,h.q.hi,ge8]
     ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
      ·linarith only[d1x0,ge8]
      ·linarith only[d1x0,ge8]
      ·linarith only[d1x0,ge8]
      ·linarith only[d1x0,ge8]
      ·linarith only[d1x0,ge8]
      ·linarith only[d1x0,ge8]
      ·linarith only[d1x0,ge8]
      ·linarith only[d0x3,high.eq,d0x1,lm,h.q.he.1,g0x0,h.bi,cm,h.q.hv.1,high.w2,d0x0,ut,h.q.hL,h.q.hX,wax1,d1x1,bzero,ge8]
     ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
      ·linarith only[d1x0,ge8]
      ·linarith only[d1x0,ge8]
      ·linarith only[d1x0,ge8]
      ·linarith only[d1x0,ge8]
      ·linarith only[d1x0,ge8]
      ·linarith only[d1x0,ge8]
      ·linarith only[d1x0,ge8]
      ·linarith only[d0x3,ie,cm,high.w5,h.q.hi,g0x0,h.bi,high.w2,lm,d0x0,ut,h.q.hL,h.q.hX,wax1,d1x1,high.eq,bzero,ge8]
     ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
      ·linarith only[d1x0,ge8]
      ·linarith only[d1x0,ge8]
      ·linarith only[d1x0,ge8]
      ·linarith only[d1x0,ge8]
      ·linarith only[d1x0,ge8]
      ·linarith only[d1x0,ge8]
      ·linarith only[d1x0,ge8]
      ·linarith only[d0x3,lm,h.q.he.1,high.eq,d0x1,g0x0,h.bi,h.q.hv.1,cm,d0x0,ut,h.q.hL,h.q.hX,wax1,d1x1,ie,bzero,ge8]
     ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
      ·linarith only[d1x0,ge8]
      ·linarith only[d1x0,ge8]
      ·linarith only[d1x0,ge8]
      ·linarith only[d1x0,ge8]
      ·linarith only[d1x0,ge8]
      ·linarith only[d1x0,ge8]
      ·linarith only[d1x0,ge8]
      ·linarith only[d0x3,h.q.hv.1,cm,d0x1,h.q.he.1,g0x0,h.bi,high.eq,lm,d0x0,ut,h.q.hL,h.q.hX,wax1,d1x1,ie,bzero,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.hv.1,high.eq,h.q.he.1,g0x1,h.q.ha,d0x0,h.b0,h.q.hi,h.so,h.pay.pos,av,bone,h.q.hL,h.q.hX,y,y2,bzero,g0x0]
   ·linarith only[h.so,h.q.hi,av,g0x1,high.eq,h.q.he.1,h.b0,h.pay.pos,g0x0,h.q.hv.1,bone,un,d0x1,h.q.hX,y,y2,bzero,d0x0]
   ·linarith only[d0x0,h.pay.floor,h.q.hv.1,lm,g0x1,high.eq,ie,h.bi,h.q.he.1,g0x0,high.w2,av,bone,h.q.hL,h.q.hX,y,y2,bzero]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[h.q.hv.1,g0x1,h.q.he.1,d0x0,h.q.ha,high.eq,h.b0,h.q.hi,h.so,h.pay.pos,av,bone,h.q.hL,h.q.hX,y,y2,bzero,g0x0]
   ·rcases splitGap53 h.modT (by decide) (0) with d1x0|d1x0
    ·linarith only[h.pay.pos,g0x1,h.q.hi,av,h.q.he.1,high.eq,high.w2,h.b0,h.q.hv.1,g0x0,d1x0,h.so,d0x1,d0x2,y,y2,bzero,d0x0]
    ·linarith only[d1x0,g0x1,h.q.hi,av,h.q.he.1,high.eq,high.w2,h.b0,bone,h.so,un,h.pay.pos,d0x1,d0x2,y,y2,h.q.hv.1,g0x0]
   ·linarith only[d0x0,g0x0,h.q.hv.1,lm,ie,high.eq,h.pay.floor,h.bi,h.q.he.1,cm,high.w2,av,bone,h.q.hL,h.q.hX,y,y2,bzero]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,high.eq,h.q.he.1,h.q.hi,g0x1,lm,h.b0,ie,h.so,h.pay.pos,bone,un,h.q.hL,h.q.hX,y,y2,bzero,cm]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
