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
theorem highB128e:JRulesB72 .e .psi 128 ⟨646202789537579825967048743424,570324067408565213451261338112,-677553120676951501136597771776,131540247888180378770672627200,418326685177026403473751257600,-549866933065206782244423884800,-92481796195937383844126118400,0,20894559623767072327378018157,600113993963190401650602393600,13018143602507730030789672960,-63675734783828597284840017920,-236412149065890930526662531034,0,23504766506766579721487334874,0,3092315509145352819235649438⟩ 13843502521548287503324581286 7875307081806677811911214720:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero hdz
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  simp only[Zero,JSpec72,eSpec] at jetCost
  simp only[Zero,TSpec62,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases mix with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases jetCost with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
     ·linarith only[z0x0,h.q.hv.1,re,erz,h.q.hi,h.q.hc,h.bi,ezr,h.pay.pos,d2x0,z0x1,z0x3,d0x3,d1x3,bzero]
     ·linarith only[z0x0,re,erz,ezr,h.q.hc,h.bi,h.q.hi,h.pay.pos,bone,un,z0x1,z0x3,d0x3,d1x3,d2x0]
    ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
     ·linarith only[z0x0,h.q.hv.1,re,erz,h.q.hi,h.q.hc,h.bi,ezr,h.pay.pos,d2x0,z0x1,z0x3,d0x3,d1x4,bzero]
     ·linarith only[z0x0,re,erz,ezr,h.q.hc,h.bi,h.q.hi,h.pay.pos,bone,un,d2x0,z0x1,z0x3,d0x3,d1x4]
    ·linarith only[z0x0,d1x0]
    ·linarith only[z0x0,d1x0]
    ·linarith only[z0x0,d1x0]
    ·linarith only[z0x0,d1x0]
    ·linarith only[z0x0,d1x0]
    ·linarith only[z0x0,d1x0]
   ·rcases jetCost with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
     ·linarith only[z0x0,h.q.hv.1,re,erz,h.q.hi,h.q.hc,h.bi,ezr,h.pay.pos,d2x0,z0x1,z0x3,d0x4,d1x3,bzero]
     ·linarith only[z0x0,re,erz,ezr,h.q.hc,h.bi,h.q.hi,h.pay.pos,bone,un,d2x0,z0x1,z0x3,d0x4,d1x3]
    ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
     ·linarith only[z0x0,h.q.hv.1,re,erz,h.q.hi,h.q.hc,h.bi,ezr,h.pay.pos,d2x0,z0x1,z0x3,d0x4,d1x4,bzero]
     ·linarith only[z0x0,re,erz,ezr,h.q.hc,h.bi,h.q.hi,h.pay.pos,bone,un,d2x0,z0x1,z0x3,d0x4,d1x4]
    ·linarith only[z0x0,d1x0]
    ·linarith only[z0x0,d1x0]
    ·linarith only[z0x0,d1x0]
    ·linarith only[z0x0,d1x0]
    ·linarith only[z0x0,d1x0]
    ·linarith only[z0x0,d1x0]
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
  ·rcases mix with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[d0x0,z0x0]
   ·linarith only[d0x0,z0x0]
   ·rcases jetCost with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[d1x0,z0x0]
    ·linarith only[d1x0,z0x0]
    ·rcases h.noGPay with d2x0|⟨d2x0,d2x1⟩|d2x0
     ·linarith only[hz.hw,h.q.he.1,az,d2x0,h.b0,h.q.hv.1,h.q.hv.2,h.so,z0x0]
     ·linarith only[d2x1,hz.hw,ez,az,h.q.hr,h.q.hc,h.bi,erz,h.q.hv.2,bone,ezr,h.q.hL,z0x1,d0x1,d1x1,d2x0,z0x0]
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·linarith only[d3x1,hz.hw,ez,az,h.q.hr,h.q.hc,h.bi,un,h.q.hv.2,bone,h.q.hL,z0x1,d0x1,ezr,d1x1,d3x0,z0x0]
      ·linarith only[d2x0,h.limit,ez,ezr,d3x0,h.q.hc,h.bi,d3x1,un,re,h.q.hL,z0x1,d0x1,h.q.hi,d1x1,bzero,z0x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d4x0,d3x0]
       ·linarith only[d4x0,d3x1]
       ·linarith only[d3x3,ezr,h.q.hv.1,erz,h.q.hc,h.bi,hz.hw,d3x2,d3x0,un,h.q.hL,z0x1,d0x1,d4x0,d1x1,bzero,z0x0]
       ·linarith only[d4x0,erz,h.q.hv.2,h.q.hc,h.bi,hz.hw,h.q.hr,h.q.he.1,d3x0,ut,h.q.hL,z0x1,d0x1,h.limit,d1x1,bzero,z0x0]
       ·linarith only[d4x0,un,erz,h.q.hc,h.bi,ezr,h.limit,d4x1,d3x0,h.q.hr,h.q.hL,z0x1,d0x1,h.q.hv.1,d1x1,bzero,z0x0]
       ·linarith only[d4x0,h.q.hv.2,h.q.hv.1,ezr,d3x0,h.q.hc,h.bi,erz,h.q.he.1,d3x2,ut,h.q.hL,z0x1,d0x1,d1x1,bzero,z0x0]
       ·linarith only[d4x0,h.q.hr,d3x0,h.q.hc,h.bi,h.q.he.1,erz,h.q.hv.1,ezr,h.q.hv.2,h.q.hL,z0x1,d0x1,h.limit,d1x1,bzero,z0x0]
       ·linarith only[d4x0,d3x0,h.limit,erz,h.q.hv.2,h.q.hc,h.bi,h.q.he.1,h.q.hv.1,h.q.hr,h.q.hL,z0x1,d0x1,ezr,d1x1,bzero,z0x0]
      ·rcases h.zero66 with d4x0|d4x0|d4x0|d4x0
       ·linarith only[d4x0,d3x0]
       ·linarith only[d3x1,d4x0]
       ·rcases h.zero67 with d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·linarith only[d5x0,d3x0]
        ·linarith only[d3x1,d5x0]
        ·rcases h.zero67plus with d6x0|d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·linarith only[d3x0,d6x0]
         ·linarith only[d3x1,d6x0]
         ·linarith only[d3x3,h.q.hr,h.q.he.1,erz,h.q.hc,h.bi,ezr,d5x0,d3x0,h.q.hv.1,h.q.hL,z0x1,d0x1,d6x0,d1x1,bzero,z0x0]
         ·linarith only[d6x0,erz,ez,h.q.hr,h.q.he.1,h.q.hc,h.bi,h.q.hv.1,d3x0,ut,h.q.hL,z0x1,d0x1,h.limit,d1x1,bzero,z0x0]
         ·linarith only[d6x0,un,d6x1,d4x0,h.q.hc,h.bi,ezr,h.limit,d3x0,h.q.hr,h.q.hL,z0x1,d0x1,erz,d1x1,bzero,z0x0]
         ·linarith only[d6x0,h.q.hv.1,d3x3,ezr,h.q.hc,h.bi,h.q.he.1,erz,d3x0,un,h.q.hL,z0x1,d0x1,h.q.hv.2,d1x1,bzero,z0x0]
         ·linarith only[d6x0,h.q.he.1,ez,h.limit,h.q.hc,h.bi,erz,d3x0,ezr,h.q.hr,h.q.hL,z0x1,d0x1,h.q.hv.1,d1x1,bzero,z0x0]
         ·linarith only[d6x0,d3x0,h.q.he.1,h.limit,erz,h.q.hc,h.bi,h.q.hv.1,h.q.hv.2,h.q.hr,h.q.hL,z0x1,d0x1,ezr,d1x1,bzero,z0x0]
        ·rcases h.zero67plus with d6x0|d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·linarith only[d6x0,d3x0]
         ·linarith only[d3x1,d6x0]
         ·linarith only[d3x3,d5x1,h.q.he.1,h.q.hr,h.q.hc,h.bi,ezr,erz,d3x0,h.q.hv.1,h.q.hL,z0x1,d0x1,d6x0,d1x1,bzero,z0x0]
         ·linarith only[d6x0,h.q.hv.2,ut,h.q.hr,h.limit,h.q.hc,h.bi,d3x0,erz,h.q.he.1,h.q.hL,z0x1,d0x1,h.q.hv.1,d1x1,bzero,z0x0]
         ·linarith only[h.limit,d6x1,ut,h.q.hr,h.q.hc,h.bi,h.q.he.1,erz,h.q.hv.1,d3x0,h.q.hL,z0x1,d0x1,ez,d1x1,bzero,z0x0]
         ·linarith only[d6x0,re,d3x3,h.q.hc,h.bi,d3x0,h.q.hv.2,erz,h.q.hv.1,ut,h.q.hL,z0x1,d0x1,h.q.hr,d1x1,bzero,z0x0]
         ·linarith only[d6x0,h.q.hv.2,h.q.hr,erz,h.q.hc,h.bi,h.q.hv.1,h.limit,h.q.he.1,d3x0,ut,h.q.hL,z0x1,d0x1,d1x1,bzero,z0x0]
         ·linarith only[d6x0,h.q.he.1,h.limit,erz,h.q.hc,h.bi,ut,h.q.hv.2,h.q.hv.1,d3x0,h.q.hL,z0x1,d0x1,h.q.hr,d1x1,bzero,z0x0]
        ·linarith only[d3x3,d5x0,re,h.q.hc,h.bi,d3x0,h.q.hv.2,erz,h.q.hv.1,ut,h.q.hL,z0x1,d0x1,h.q.hr,d1x1,bzero,z0x0]
        ·rcases h.zero67plus with d6x0|d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·linarith only[d6x0,d3x0]
         ·linarith only[d3x1,d6x0]
         ·linarith only[d5x0,h.q.hr,h.q.he.1,erz,h.q.hc,h.bi,ezr,d3x3,d3x0,h.q.hv.1,h.q.hL,z0x1,d0x1,d6x0,d1x1,bzero,z0x0]
         ·linarith only[h.q.hv.2,h.q.he.1,d3x0,h.limit,erz,h.q.hc,h.bi,d6x0,h.q.hr,h.q.hv.1,h.q.hL,z0x1,d0x1,ut,d1x1,bzero,z0x0]
         ·linarith only[erz,h.q.he.1,ut,ez,h.q.hc,h.bi,h.limit,d6x1,h.q.hv.1,d3x0,h.q.hL,z0x1,d0x1,h.q.hr,d1x1,bzero,z0x0]
         ·linarith only[ezr,h.q.hv.1,d3x3,h.q.hc,h.bi,erz,d6x0,h.q.he.1,d3x0,h.q.hr,h.q.hL,z0x1,d0x1,h.q.hv.2,d1x1,bzero,z0x0]
         ·linarith only[d6x0,erz,h.q.hv.2,h.q.hc,h.bi,h.q.hv.1,h.limit,h.q.he.1,d3x0,ut,h.q.hL,z0x1,d0x1,h.q.hr,d1x1,bzero,z0x0]
         ·linarith only[d6x0,h.q.he.1,h.limit,erz,h.q.hc,h.bi,ut,h.q.hv.2,h.q.hv.1,d3x0,h.q.hL,z0x1,d0x1,h.q.hr,d1x1,bzero,z0x0]
        ·rcases h.zero67plus with d6x0|d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·linarith only[d6x0,d3x0]
         ·linarith only[d3x1,d6x0]
         ·linarith only[d5x0,h.q.hr,d3x3,h.q.he.1,h.q.hc,h.bi,ezr,erz,d3x0,h.q.hv.1,h.q.hL,z0x1,d0x1,d6x0,d1x1,bzero,z0x0]
         ·linarith only[h.q.hr,d3x0,h.q.he.1,h.limit,erz,h.q.hc,h.bi,d6x0,h.q.hv.2,ut,h.q.hL,z0x1,d0x1,h.q.hv.1,d1x1,bzero,z0x0]
         ·linarith only[h.q.hv.1,erz,ez,h.q.hc,h.bi,un,h.q.he.1,ezr,d6x1,d3x0,h.q.hL,z0x1,d0x1,h.limit,d1x1,bzero,z0x0]
         ·linarith only[erz,d6x0,d3x3,h.q.hv.1,re,h.q.hc,h.bi,h.q.hr,d3x0,ut,h.q.hL,z0x1,d0x1,h.q.hv.2,d1x1,bzero,z0x0]
         ·linarith only[h.q.hv.1,erz,ezr,h.q.he.1,h.q.hc,h.bi,un,h.q.hv.2,d6x0,d3x0,h.q.hL,z0x1,d0x1,h.limit,d1x1,bzero,z0x0]
         ·linarith only[d6x0,h.q.he.1,h.limit,erz,h.q.hc,h.bi,ut,h.q.hv.2,h.q.hv.1,d3x0,h.q.hL,z0x1,d0x1,h.q.hr,d1x1,bzero,z0x0]
       ·linarith only[d3x3,d4x0,ez,erz,h.q.hc,h.bi,h.q.hi,d3x0,un,re,h.q.hL,z0x1,d0x1,ezr,d1x1,bzero,z0x0]
      ·linarith only[d3x3,d3x0,ez,h.q.hr,erz,h.q.hc,h.bi,d3x2,h.q.hv.1,h.q.he.1,ut,h.q.hL,z0x1,d0x1,d1x1,bzero,z0x0]
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d4x0,d3x0]
       ·linarith only[d4x0,d3x1]
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·linarith only[d3x0,d5x0]
        ·linarith only[d5x0,d3x1]
        ·linarith only[d3x3,d3x0,ezr,h.q.he.1,h.q.hc,h.bi,hz.hw,d4x0,h.q.hr,erz,h.q.hL,z0x1,d0x1,d5x0,d1x1,bzero,z0x0]
        ·linarith only[h.limit,d5x0,ez,erz,h.q.hv.1,h.q.hc,h.bi,h.q.hr,d3x0,ut,h.q.hL,z0x1,d0x1,h.q.he.1,d1x1,bzero,z0x0]
        ·linarith only[ezr,d5x1,h.q.hr,h.q.hv.1,h.q.hc,h.bi,h.limit,erz,d3x0,h.q.he.1,h.q.hL,z0x1,d0x1,h.q.hv.2,d1x1,bzero,z0x0]
        ·linarith only[d3x3,d5x0,ez,h.q.he.1,re,h.q.hc,h.bi,h.q.hv.1,ezr,d3x0,h.q.hL,z0x1,d0x1,erz,d1x1,bzero,z0x0]
        ·linarith only[d5x0,h.q.he.1,h.q.hr,h.limit,ez,h.q.hc,h.bi,erz,ezr,d3x0,h.q.hL,z0x1,d0x1,h.q.hv.1,d1x1,bzero,z0x0]
        ·linarith only[d5x0,d3x0,erz,h.limit,ez,h.q.hc,h.bi,h.q.he.1,ezr,re,h.q.hL,z0x1,d0x1,h.q.hv.1,d1x1,bzero,z0x0]
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·linarith only[d5x0,d3x0]
        ·linarith only[d3x1,d5x0]
        ·linarith only[d4x1,erz,d4x0,h.q.he.1,h.q.hc,h.bi,h.q.hr,ezr,d3x0,h.q.hv.1,h.q.hL,z0x1,d0x1,d5x0,d1x1,bzero,z0x0]
        ·linarith only[h.q.hv.2,h.limit,erz,h.q.hr,h.q.he.1,h.q.hc,h.bi,ut,d5x0,d3x0,h.q.hv.1,h.q.hL,z0x1,d0x1,d1x1,bzero,z0x0]
        ·linarith only[d5x1,erz,h.q.hr,h.q.he.1,h.q.hc,h.bi,h.limit,ezr,d3x0,h.q.hv.1,h.q.hL,z0x1,d0x1,h.q.hv.2,d1x1,bzero,z0x0]
        ·linarith only[d3x3,d5x0,h.q.hv.1,h.q.hr,h.q.hc,h.bi,erz,h.q.hv.2,d3x0,ut,h.q.hL,z0x1,d0x1,hz.hw,d1x1,bzero,z0x0]
        ·linarith only[d3x0,h.limit,h.q.hv.1,erz,h.q.he.1,h.q.hc,h.bi,h.q.hv.2,d5x0,ezr,h.q.hr,h.q.hL,z0x1,d0x1,d1x1,bzero,z0x0]
        ·linarith only[d5x0,h.q.hr,erz,h.q.hv.1,h.q.hc,h.bi,h.limit,h.q.hv.2,d3x0,ut,h.q.hL,z0x1,d0x1,hz.hw,d1x1,bzero,z0x0]
       ·linarith only[d3x3,d4x0,h.q.hv.1,hz.hw,h.q.hc,h.bi,erz,h.q.hr,d3x0,ut,h.q.hL,z0x1,d0x1,h.q.hv.2,d1x1,bzero,z0x0]
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·linarith only[d5x0,d3x0]
        ·linarith only[d3x1,d5x0]
        ·linarith only[d4x0,h.q.hr,h.q.he.1,erz,h.q.hc,h.bi,ezr,d3x3,d3x0,h.q.hv.1,h.q.hL,z0x1,d0x1,d5x0,d1x1,bzero,z0x0]
        ·linarith only[h.q.hr,h.q.hv.2,h.q.he.1,h.limit,erz,h.q.hc,h.bi,d5x0,h.q.hv.1,d3x0,h.q.hL,z0x1,d0x1,ut,d1x1,bzero,z0x0]
        ·linarith only[ezr,h.q.hr,erz,d5x1,h.q.he.1,h.q.hc,h.bi,h.limit,d3x0,h.q.hv.1,h.q.hL,z0x1,d0x1,h.q.hv.2,d1x1,bzero,z0x0]
        ·linarith only[h.q.hr,erz,d5x0,h.q.hv.2,h.q.hc,h.bi,hz.hw,d3x3,d3x0,ut,h.q.hL,z0x1,d0x1,h.q.hv.1,d1x1,bzero,z0x0]
        ·linarith only[d5x0,h.q.hv.2,hz.hw,h.q.hr,h.q.hc,h.bi,erz,h.limit,d3x0,ut,h.q.hL,z0x1,d0x1,h.q.hv.1,d1x1,bzero,z0x0]
        ·linarith only[d5x0,h.q.hv.2,hz.hw,erz,h.q.hc,h.bi,h.limit,h.q.hr,d3x0,ut,h.q.hL,z0x1,d0x1,h.q.hv.1,d1x1,bzero,z0x0]
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·linarith only[d5x0,d3x0]
        ·linarith only[d3x1,d5x0]
        ·linarith only[d4x0,h.q.hr,h.q.he.1,erz,h.q.hc,h.bi,ezr,d3x3,d3x0,h.q.hv.1,h.q.hL,z0x1,d0x1,d5x0,d1x1,bzero,z0x0]
        ·linarith only[h.q.hr,d3x0,h.q.hv.1,h.limit,h.q.he.1,h.q.hc,h.bi,d5x0,h.q.hv.2,ut,h.q.hL,z0x1,d0x1,erz,d1x1,bzero,z0x0]
        ·linarith only[h.q.he.1,re,ez,erz,h.q.hc,h.bi,h.q.hv.1,d5x1,d3x0,ut,h.q.hL,z0x1,d0x1,h.limit,d1x1,bzero,z0x0]
        ·linarith only[ezr,h.q.hv.1,h.q.he.1,h.q.hv.2,h.q.hc,h.bi,d5x0,d3x3,h.q.hr,d3x0,h.q.hL,z0x1,d0x1,erz,d1x1,bzero,z0x0]
        ·linarith only[erz,ezr,h.q.hv.2,d5x0,h.q.hc,h.bi,h.q.hv.1,h.limit,un,d3x0,h.q.hL,z0x1,d0x1,h.q.he.1,d1x1,bzero,z0x0]
        ·linarith only[d5x0,h.q.hv.2,hz.hw,erz,h.q.hc,h.bi,h.limit,h.q.hr,d3x0,ut,h.q.hL,z0x1,d0x1,h.q.hv.1,d1x1,bzero,z0x0]
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d4x0,d3x0]
       ·linarith only[d4x0,d3x1]
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·linarith only[d5x0,d3x0]
        ·linarith only[d5x0,d3x1]
        ·linarith only[d3x3,h.q.hr,d3x0,h.q.he.1,h.q.hc,h.bi,hz.hw,d4x0,ut,erz,h.q.hL,z0x1,d0x1,d5x0,d1x1,bzero,z0x0]
        ·linarith only[h.limit,d5x0,ez,erz,h.q.hv.1,h.q.hc,h.bi,h.q.hr,d3x0,ut,h.q.hL,z0x1,d0x1,h.q.he.1,d1x1,bzero,z0x0]
        ·linarith only[d5x1,h.q.hr,h.limit,h.q.hc,h.bi,h.q.hv.1,erz,ezr,d3x0,h.q.he.1,h.q.hL,z0x1,d0x1,h.q.hv.2,d1x1,bzero,z0x0]
        ·linarith only[d3x3,d5x0,erz,d3x0,h.q.hv.1,h.q.hc,h.bi,h.q.he.1,ez,re,h.q.hL,z0x1,d0x1,ezr,d1x1,bzero,z0x0]
        ·linarith only[d5x0,h.q.he.1,h.limit,ez,h.q.hc,h.bi,h.q.hr,erz,ezr,d3x0,h.q.hL,z0x1,d0x1,h.q.hv.1,d1x1,bzero,z0x0]
        ·linarith only[d5x0,d3x0,ez,h.limit,h.q.hv.1,h.q.hc,h.bi,h.q.he.1,ezr,re,h.q.hL,z0x1,d0x1,erz,d1x1,bzero,z0x0]
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·linarith only[d5x0,d3x0]
        ·linarith only[d3x1,d5x0]
        ·linarith only[d3x3,d4x1,h.q.hr,h.q.he.1,h.q.hc,h.bi,ezr,erz,d3x0,h.q.hv.1,h.q.hL,z0x1,d0x1,d5x0,d1x1,bzero,z0x0]
        ·linarith only[h.limit,h.q.hv.2,h.q.hr,ut,h.q.hc,h.bi,h.q.he.1,d5x0,d3x0,erz,h.q.hL,z0x1,d0x1,hz.hw,d1x1,bzero,z0x0]
        ·linarith only[d5x1,h.q.he.1,h.q.hr,h.limit,h.q.hc,h.bi,ezr,erz,d3x0,h.q.hv.1,h.q.hL,z0x1,d0x1,h.q.hv.2,d1x1,bzero,z0x0]
        ·linarith only[d3x3,d5x0,h.q.hv.1,h.q.hr,h.q.hc,h.bi,erz,h.q.hv.2,d3x0,ut,h.q.hL,z0x1,d0x1,hz.hw,d1x1,bzero,z0x0]
        ·linarith only[d3x0,erz,h.q.hv.2,h.q.hr,h.q.hc,h.bi,h.q.he.1,h.limit,d5x0,h.q.hv.1,ut,h.q.hL,z0x1,d0x1,d1x1,bzero,z0x0]
        ·linarith only[d5x0,h.q.hv.2,h.q.hr,h.q.hv.1,h.q.hc,h.bi,erz,h.limit,d3x0,ut,h.q.hL,z0x1,d0x1,hz.hw,d1x1,bzero,z0x0]
       ·linarith only[d3x3,d4x0,h.q.hv.1,hz.hw,h.q.hc,h.bi,erz,h.q.hr,d3x0,ut,h.q.hL,z0x1,d0x1,h.q.hv.2,d1x1,bzero,z0x0]
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·linarith only[d5x0,d3x0]
        ·linarith only[d3x1,d5x0]
        ·linarith only[d4x0,erz,h.q.he.1,h.q.hr,h.q.hc,h.bi,ezr,d3x3,d3x0,h.q.hv.1,h.q.hL,z0x1,d0x1,d5x0,d1x1,bzero,z0x0]
        ·linarith only[h.q.hr,h.q.hv.2,h.limit,h.q.he.1,h.q.hc,h.bi,erz,d5x0,h.q.hv.1,d3x0,h.q.hL,z0x1,d0x1,ut,d1x1,bzero,z0x0]
        ·linarith only[erz,d5x1,h.q.he.1,h.q.hr,h.limit,h.q.hc,h.bi,ezr,d3x0,h.q.hv.1,h.q.hL,z0x1,d0x1,h.q.hv.2,d1x1,bzero,z0x0]
        ·linarith only[h.q.hv.1,d5x0,h.q.hr,erz,h.q.hc,h.bi,hz.hw,d3x3,d3x0,ut,h.q.hL,z0x1,d0x1,h.q.hv.2,d1x1,bzero,z0x0]
        ·linarith only[d5x0,h.q.hr,h.q.hv.1,hz.hw,h.q.hc,h.bi,erz,h.limit,d3x0,ut,h.q.hL,z0x1,d0x1,h.q.hv.2,d1x1,bzero,z0x0]
        ·linarith only[d5x0,h.q.hr,hz.hw,h.q.hv.2,h.q.hc,h.bi,erz,h.limit,d3x0,ut,h.q.hL,z0x1,d0x1,h.q.hv.1,d1x1,bzero,z0x0]
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·linarith only[d3x0,d5x0]
        ·linarith only[d5x0,d3x1]
        ·linarith only[d4x0,erz,h.q.he.1,h.q.hr,h.q.hc,h.bi,ezr,d3x3,d3x0,h.q.hv.1,h.q.hL,z0x1,d0x1,d5x0,d1x1,bzero,z0x0]
        ·linarith only[h.q.hr,d3x0,h.q.he.1,h.limit,h.q.hc,h.bi,erz,d5x0,h.q.hv.1,ut,h.q.hL,z0x1,d0x1,h.q.hv.2,d1x1,bzero,z0x0]
        ·linarith only[h.q.he.1,h.q.hv.1,re,ez,h.q.hc,h.bi,ut,erz,d5x1,d3x0,h.q.hL,z0x1,d0x1,h.limit,d1x1,bzero,z0x0]
        ·linarith only[h.q.hr,erz,hz.hw,h.q.hv.1,h.q.hc,h.bi,d5x0,d3x3,d3x0,ut,h.q.hL,z0x1,d0x1,h.q.hv.2,d1x1,bzero,z0x0]
        ·linarith only[h.q.hv.1,h.q.hv.2,d5x0,h.q.he.1,h.q.hc,h.bi,erz,h.limit,d3x0,un,h.q.hL,z0x1,d0x1,ezr,d1x1,bzero,z0x0]
        ·linarith only[d5x0,h.q.hr,h.q.hv.2,hz.hw,h.q.hc,h.bi,erz,h.limit,d3x0,ut,h.q.hL,z0x1,d0x1,h.q.hv.1,d1x1,bzero,z0x0]
    ·rcases h.noGPay with d2x0|⟨d2x0,d2x1⟩|d2x0
     ·linarith only[hz.hw,h.q.he.1,az,d2x0,h.b0,h.q.hv.1,h.q.hv.2,h.so,z0x0]
     ·linarith only[hz.hw,ez,az,h.q.hr,h.q.hc,h.bi,erz,h.q.hv.2,bone,ezr,d2x1,h.q.hL,z0x1,d0x1,d1x2,d2x0,z0x0]
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·linarith only[hz.hw,ez,az,h.q.hr,h.q.hc,h.bi,un,h.q.hv.2,bone,d3x1,h.q.hL,z0x1,d0x1,ezr,d1x2,d3x0,z0x0]
      ·linarith only[h.limit,ez,ezr,d3x0,h.q.hc,h.bi,d3x1,un,re,d2x0,h.q.hL,z0x1,d0x1,h.q.hi,d1x2,bzero,z0x0]
      ·linarith only[erz,h.q.hv.1,h.q.hv.2,h.q.hc,h.bi,hz.hw,h.limit,d3x0,ut,d3x3,h.q.hL,z0x1,d0x1,h.q.hr,d1x2,bzero,z0x0]
      ·linarith only[ezr,ez,erz,h.q.hc,h.bi,h.q.hi,d3x0,un,re,d3x3,h.q.hL,z0x1,d0x1,h.limit,d1x2,bzero,z0x0]
      ·linarith only[d3x0,ez,h.q.hr,erz,h.q.hc,h.bi,d3x2,h.q.hv.1,h.q.he.1,ut,d3x3,h.q.hL,z0x1,d0x1,d1x2,bzero,z0x0]
      ·linarith only[d2x0,ez,h.q.hi,h.q.hc,h.bi,ezr,d3x0,un,re,d3x3,h.q.hL,z0x1,d0x1,h.limit,d1x2,bzero,z0x0]
      ·linarith only[d2x0,ez,h.q.hi,h.q.hc,h.bi,ezr,d3x0,un,re,d3x3,h.q.hL,z0x1,d0x1,h.limit,d1x2,bzero,z0x0]
    ·linarith only[z0x0,d1x0]
    ·linarith only[d1x0,z0x0]
    ·linarith only[d1x0,z0x0]
    ·linarith only[z0x0,d1x0]
   ·rcases jetCost with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[d1x0,z0x0]
    ·linarith only[d1x0,z0x0]
    ·linarith only[hz.hw,ez,ezr,h.q.hc,h.bi,h.q.hv.1,h.q.hv.2,um,bone,rb,h.q.hL,z0x1,d0x2,d1x1,bzero,z0x0]
    ·linarith only[hz.hw,ez,ezr,h.q.hc,h.bi,h.q.hv.1,h.q.hv.2,um,bone,rb,h.q.hL,z0x1,d0x2,d1x2,bzero,z0x0]
    ·linarith only[z0x0,d1x0]
    ·linarith only[d1x0,z0x0]
    ·linarith only[d1x0,z0x0]
    ·linarith only[z0x0,d1x0]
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
     ·rcases jetCost with ⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d0x1,hz.hw,h.q.hr,ur,d0x0,h.q.hc,bone,erz,d1x1,h.q.hv.1,av,h.q.hL,z0x1,d2x1,d3x1,h.bi,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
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
      ·rcases jetCost with ⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2⟩|⟨d4x0,d4x1,d4x2⟩|⟨d4x0,d4x1⟩
       ·linarith only[d4x0,z0x0]
       ·linarith only[d4x0,z0x0]
       ·linarith only[d4x0,z0x0]
       ·linarith only[d4x0,z0x0]
       ·linarith only[d1x1,hz.hw,bone,ur,av,h.q.hc,h.bi,d2x1,erz,d1x0,h.q.hr,h.q.hL,z0x1,d3x1,h.q.hv.1,d4x1,z0x0]
       ·linarith only[d4x0,z0x0]
       ·linarith only[d4x0,z0x0]
       ·linarith only[d4x0,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·rcases jetCost with ⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d0x0,h.limit,ez,ezr,d1x0,h.q.hc,h.bi,d1x1,un,re,h.q.hL,z0x1,d2x1,h.q.hi,d3x1,bzero,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·rcases jetCost with ⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d1x3,erz,h.q.hv.1,h.q.hv.2,h.q.hc,h.bi,hz.hw,h.limit,d1x0,ut,h.q.hL,z0x1,d2x1,h.q.hr,d3x1,bzero,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·rcases jetCost with ⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d1x3,ezr,ez,erz,h.q.hc,h.bi,h.q.hi,d1x0,un,re,h.q.hL,z0x1,d2x1,h.limit,d3x1,bzero,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·rcases jetCost with ⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d1x3,d1x0,ez,h.q.hr,erz,h.q.hc,h.bi,d1x2,h.q.hv.1,h.q.he.1,ut,h.q.hL,z0x1,d2x1,d3x1,bzero,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·rcases jetCost with ⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d1x3,d0x0,ez,h.q.hi,h.q.hc,h.bi,ezr,d1x0,un,re,h.q.hL,z0x1,d2x1,h.limit,d3x1,bzero,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·rcases jetCost with ⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d1x3,d0x0,ez,h.q.hi,h.q.hc,h.bi,ezr,d1x0,un,re,h.q.hL,z0x1,d2x1,h.limit,d3x1,bzero,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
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
     ·rcases jetCost with ⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d0x1,hz.hw,h.q.hr,ur,d0x0,h.q.hc,h.bi,bone,d1x1,h.q.hv.1,av,h.q.hL,z0x1,d2x1,d3x1,erz,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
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
      ·rcases jetCost with ⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2⟩|⟨d4x0,d4x1,d4x2⟩|⟨d4x0,d4x1⟩
       ·linarith only[d4x0,z0x0]
       ·linarith only[d4x0,z0x0]
       ·linarith only[d4x0,z0x0]
       ·linarith only[d4x0,z0x0]
       ·linarith only[d1x1,hz.hw,d1x0,ur,h.q.hv.1,h.q.hc,h.bi,d2x1,erz,h.q.hr,av,h.q.hL,z0x1,d3x1,bone,d4x1,z0x0]
       ·linarith only[d4x0,z0x0]
       ·linarith only[d4x0,z0x0]
       ·linarith only[d4x0,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·rcases jetCost with ⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d0x0,h.limit,ez,ezr,d1x0,h.q.hc,h.bi,d1x1,un,re,h.q.hL,z0x1,d2x1,h.q.hi,d3x1,bzero,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·rcases jetCost with ⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d1x3,erz,h.q.hv.1,h.q.hv.2,h.q.hc,h.bi,hz.hw,h.limit,d1x0,ut,h.q.hL,z0x1,d2x1,h.q.hr,d3x1,bzero,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·rcases jetCost with ⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d1x3,ezr,ez,erz,h.q.hc,h.bi,h.q.hi,d1x0,un,re,h.q.hL,z0x1,d2x1,h.limit,d3x1,bzero,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·rcases jetCost with ⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d1x3,d1x0,ez,h.q.hr,erz,h.q.hc,h.bi,d1x2,h.q.hv.1,h.q.he.1,ut,h.q.hL,z0x1,d2x1,d3x1,bzero,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·rcases jetCost with ⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d1x3,d0x0,ez,h.q.hi,h.q.hc,h.bi,ezr,d1x0,un,re,h.q.hL,z0x1,d2x1,h.limit,d3x1,bzero,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·rcases jetCost with ⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d1x3,d0x0,ez,h.q.hi,h.q.hc,h.bi,ezr,d1x0,un,re,h.q.hL,z0x1,d2x1,h.limit,d3x1,bzero,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
  ·rcases mix with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[d0x0,z0x0]
   ·linarith only[d0x0,z0x0]
   ·linarith only[d0x0,z0x0]
   ·linarith only[d0x0,z0x0]
   ·linarith only[z0x0,d0x0]
   ·rcases jetCost with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[d1x0,z0x0]
    ·linarith only[d1x0,z0x0]
    ·linarith only[d1x0,z0x0]
    ·linarith only[d1x0,z0x0]
    ·linarith only[z0x0,d1x0]
    ·linarith only[ez,kwz,h.q.hc,h.bi,h.q.hi,uk,h.pay.pos,uv,bone,h.q.hL,z0x1,d0x2,kz,d1x2,bzero,z0x0]
    ·linarith only[ez,kwz,h.q.hc,h.bi,h.q.hi,uk,h.pay.pos,uv,bone,h.q.hL,z0x1,d0x2,kz,d1x2,bzero,z0x0]
    ·linarith only[d0x0,d1x0]
   ·rcases jetCost with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[d1x0,z0x0]
    ·linarith only[d1x0,z0x0]
    ·linarith only[d1x0,z0x0]
    ·linarith only[d1x0,z0x0]
    ·linarith only[z0x0,d1x0]
    ·linarith only[ez,kwz,h.q.hc,h.bi,h.q.hi,uk,h.pay.pos,uv,bone,h.q.hL,z0x1,d0x2,kz,d1x2,bzero,z0x0]
    ·linarith only[ez,kwz,h.q.hc,h.bi,h.q.hi,uk,h.pay.pos,uv,bone,h.q.hL,z0x1,d0x2,kz,d1x2,bzero,z0x0]
    ·linarith only[d0x0,d1x0]
   ·rcases jetCost with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[d1x0,d0x0]
    ·linarith only[d1x0,d0x0]
    ·linarith only[d1x0,d0x0]
    ·linarith only[d1x0,d0x0]
    ·linarith only[d1x0,d0x0]
    ·linarith only[d1x0,d0x0]
    ·linarith only[d1x0,d0x0]
    ·linarith only[ez,kwz,h.q.hc,h.bi,h.q.hi,uk,h.pay.pos,uv,bone,h.q.hL,z0x1,d0x1,kz,d1x1,bzero,d0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  simp only[JSpec72,eSpec] at jetCost
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[h.q.hi,d0x0,ie,h.q.hK,h.q.hc,h.bi,h.q.hv.2,h.pay.pos,bone,h.q.hL,z0x1,d1x1,uv,jetCost,bzero,hg]
    ·linarith only[h.so,d1x0,ie,h.q.hi,h.q.hv.2,h.q.hc,h.bi,d0x0,h.pay.pos,uv,bone,h.q.hL,z0x1,d1x2,jetCost,bzero,hg]
    ·linarith only[z0x0,d1x0]
    ·linarith only[z0x0,d1x0]
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[z0x0,d0x0,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hi,av,h.pay.pos,bone,h.q.hv.1,h.q.hL,z0x1,d1x1,jetCost,bzero,hg]
    ·linarith only[h.so,z0x0,h.q.he.1,h.q.hv.1,h.q.hi,h.q.hc,h.b0,av,d0x0,h.pay.pos,bone,un,h.q.hL,z0x1,d1x2,jetCost,bzero,hg]
    ·linarith only[z0x0,d1x0]
    ·linarith only[z0x0,d1x0]
  ·rcases hf with d0x0|d0x0
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[z0x0,d1x0]
    ·linarith only[h.so,z0x0,h.q.hv.2,h.q.hi,h.q.hc,h.bi,ie,d0x0,h.pay.pos,uv,bone,h.q.hL,z0x1,d1x2,jetCost,bzero,hg]
    ·linarith only[z0x0,d1x0]
    ·linarith only[z0x0,d1x0]
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[z0x0,d1x0]
    ·linarith only[h.so,z0x0,h.q.he.1,h.q.hv.1,h.q.hi,h.q.hc,h.b0,av,d0x0,h.pay.pos,bone,un,h.q.hL,z0x1,d1x2,jetCost,bzero,hg]
    ·linarith only[z0x0,d1x0]
    ·linarith only[z0x0,d1x0]
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[d0x0,z0x0]
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[d1x0,z0x0]
    ·linarith only[d1x1,z0x0]
    ·linarith only[h.pay.pos,h.so,ie,her,gr,h.bi,h.q.he.1,h.q.hi,uv,bone,d0x1,z0x2,d1x2,h.q.hc,jetCost,bzero,z0x0]
    ·linarith only[d0x0,d1x0]
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[d1x0,d0x0]
    ·linarith only[d1x1,d0x0]
    ·linarith only[d1x0,d0x0]
    ·linarith only[hw,h.pay.floor,ie,h.q.he.2,her,gr,h.bi,av,cm,h.q.hi,uv,bone,h.q.hL,z0x2,d1x1,jetCost,bzero,d0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[d0x0,z0x0]
   ·linarith only[d0x1,z0x0]
   ·linarith only[d0x0,z0x0]
   ·linarith only[hw,h.pay.floor,ie,av,h.q.he.2,her,gr,h.bi,bone,cm,uv,h.q.hi,h.q.hL,z0x2,d0x1,jetCost,bzero,z0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[d0x0,z0x0]
   ·linarith only[d0x1,z0x0]
   ·linarith only[d0x0,z0x0]
   ·linarith only[hw,h.pay.floor,ie,av,h.q.he.2,her,gr,h.bi,uv,cm,h.q.hi,bone,h.q.hL,z0x1,d0x1,jetCost,bzero,z0x0]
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
   simp only[JSpec72,eSpec] at eqn3
   specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu3 with d0x0|d0x0
    ·rcases nu2 with d1x0|d1x0
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d0x0,h.q.hc,h.b0,h.q.hv.1,av,h.pay.pos,bone,h.q.hi,wax0,wax1,d3x1,lmu3,d2x0,d4x1,bzero,hg]
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hv.1,av,h.pay.pos,bone,h.q.hi,hg,wax1,d3x1,wax0,d2x0,d4x3,bzero,d4x1]
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hv.1,av,h.pay.pos,bone,h.q.hi,hg,wax1,d3x1,wax0,d2x0,d4x3,bzero,d4x1]
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hv.1,av,h.pay.pos,bone,h.q.hi,d4x2,hg,wax1,d3x1,wax0,d2x0,bzero,d4x0]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hv.1,av,h.pay.pos,bone,h.q.hi,hg,wax1,d3x3,wax0,d2x0,d4x1,bzero,d3x1]
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hv.1,av,h.pay.pos,bone,h.q.hi,hg,wax1,d3x3,wax0,d2x0,d4x3,bzero,d3x1]
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hv.1,av,h.pay.pos,bone,h.q.hi,hg,wax1,d3x3,wax0,d2x0,d4x3,bzero,d3x1]
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hv.1,av,h.pay.pos,bone,h.q.hi,d4x2,hg,wax1,d3x3,wax0,d2x0,bzero,d4x0]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hv.1,av,h.pay.pos,bone,h.q.hi,hg,wax1,d3x3,wax0,d2x0,d4x1,bzero,d3x1]
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hv.1,av,h.pay.pos,bone,h.q.hi,hg,wax1,d3x3,wax0,d2x0,d4x3,bzero,d3x1]
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hv.1,av,h.pay.pos,bone,h.q.hi,hg,wax1,d3x3,wax0,d2x0,d4x3,bzero,d3x1]
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hv.1,av,h.pay.pos,bone,h.q.hi,d4x2,hg,wax1,d3x3,wax0,d2x0,bzero,d4x0]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hv.1,av,h.pay.pos,bone,h.q.hi,hg,wax1,d3x0,wax0,d2x0,d4x1,bzero,d3x2]
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hv.1,av,h.pay.pos,bone,h.q.hi,hg,wax1,d3x0,wax0,d2x0,d4x3,bzero,d3x2]
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hv.1,av,h.pay.pos,bone,h.q.hi,hg,wax1,d3x0,wax0,d2x0,d4x3,bzero,d3x2]
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hv.1,av,h.pay.pos,bone,h.q.hi,d4x2,hg,wax1,d3x0,wax0,d2x0,bzero,d3x2]
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[hk,h.q.hi,d2x0,h.q.hc,h.bi,uv,ie,lmu,bone,wax0,wax1,d3x1,h.pay.pos,h.so,d4x1,h.q.he.2,bzero,hg]
        ·linarith only[hk,h.q.hi,d2x0,h.q.hc,h.bi,uv,ie,wax0,bone,hg,wax1,d3x1,h.pay.pos,h.so,d4x3,h.q.he.2,bzero,d4x1]
        ·linarith only[hk,h.q.hi,d2x0,h.q.hc,h.bi,uv,ie,wax0,bone,hg,wax1,d3x1,h.pay.pos,h.so,d4x3,h.q.he.2,bzero,d4x1]
        ·linarith only[hk,h.q.hi,d2x0,h.q.hc,h.bi,uv,ie,wax0,bone,d4x2,hg,wax1,d3x1,h.pay.pos,h.so,h.q.he.2,bzero,d4x0]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[hk,h.q.hi,d2x0,h.q.hc,h.bi,uv,ie,wax0,bone,hg,wax1,d3x3,h.pay.pos,h.so,d4x1,h.q.he.2,bzero,d3x1]
        ·linarith only[hk,h.q.hi,d2x0,h.q.hc,h.bi,uv,ie,wax0,bone,hg,wax1,d3x3,h.pay.pos,h.so,d4x3,h.q.he.2,bzero,d3x1]
        ·linarith only[hk,h.q.hi,d2x0,h.q.hc,h.bi,uv,ie,wax0,bone,hg,wax1,d3x3,h.pay.pos,h.so,d4x3,h.q.he.2,bzero,d3x1]
        ·linarith only[hk,h.q.hi,d2x0,h.q.hc,h.bi,uv,ie,wax0,bone,d4x2,hg,wax1,d3x3,h.pay.pos,h.so,h.q.he.2,bzero,d4x0]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[hk,h.q.hi,d2x0,h.q.hc,h.bi,uv,ie,wax0,bone,hg,wax1,d3x3,h.pay.pos,h.so,d4x1,h.q.he.2,bzero,d3x1]
        ·linarith only[hk,h.q.hi,d2x0,h.q.hc,h.bi,uv,ie,wax0,bone,hg,wax1,d3x3,h.pay.pos,h.so,d4x3,h.q.he.2,bzero,d3x1]
        ·linarith only[hk,h.q.hi,d2x0,h.q.hc,h.bi,uv,ie,wax0,bone,hg,wax1,d3x3,h.pay.pos,h.so,d4x3,h.q.he.2,bzero,d3x1]
        ·linarith only[hk,h.q.hi,d2x0,h.q.hc,h.bi,uv,ie,wax0,bone,d4x2,hg,wax1,d3x3,h.pay.pos,h.so,h.q.he.2,bzero,d4x0]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[hk,h.q.hi,d2x0,h.q.hc,h.bi,uv,ie,wax0,bone,hg,wax1,d3x0,h.pay.pos,h.so,d4x1,h.q.he.2,bzero,d3x2]
        ·linarith only[hk,h.q.hi,d2x0,h.q.hc,h.bi,uv,ie,wax0,bone,hg,wax1,d3x0,h.pay.pos,h.so,d4x3,h.q.he.2,bzero,d3x2]
        ·linarith only[hk,h.q.hi,d2x0,h.q.hc,h.bi,uv,ie,wax0,bone,hg,wax1,d3x0,h.pay.pos,h.so,d4x3,h.q.he.2,bzero,d3x2]
        ·linarith only[hk,h.q.hi,d2x0,h.q.hc,h.bi,uv,ie,wax0,bone,d4x2,hg,wax1,d3x0,h.pay.pos,h.so,h.q.he.2,bzero,d3x2]
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[hk,h.q.hi,d1x0,h.q.hc,h.bi,uv,ie,lmu2,bone,d3x0,wax1,d3x1,h.pay.pos,h.so,d4x1,h.q.he.2,bzero,hg]
        ·linarith only[hk,h.q.hi,d1x0,h.q.hc,h.bi,uv,ie,d3x0,bone,hg,wax1,d3x1,h.pay.pos,h.so,d4x3,h.q.he.2,bzero,d4x1]
        ·linarith only[hk,h.q.hi,d1x0,h.q.hc,h.bi,uv,ie,d3x0,bone,hg,wax1,d3x1,h.pay.pos,h.so,d4x3,h.q.he.2,bzero,d4x1]
        ·linarith only[hk,h.q.hi,d1x0,h.q.hc,h.bi,uv,ie,d3x0,bone,d4x2,hg,wax1,d3x1,h.pay.pos,h.so,h.q.he.2,bzero,d4x0]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,hg,wax1,d3x3,wax0,h.pay.pos,av,d4x1,d2x0,bzero,d3x1]
        ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,hg,wax1,d3x3,wax0,h.pay.pos,av,d4x3,d2x0,bzero,d3x1]
        ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,hg,wax1,d3x3,wax0,h.pay.pos,av,d4x3,d2x0,bzero,d3x1]
        ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,d4x2,hg,wax1,d3x3,wax0,h.pay.pos,av,d2x0,bzero,d4x0]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,hg,wax1,d3x3,wax0,h.pay.pos,av,d4x1,d2x0,bzero,d3x1]
        ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,hg,wax1,d3x3,wax0,h.pay.pos,av,d4x3,d2x0,bzero,d3x1]
        ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,hg,wax1,d3x3,wax0,h.pay.pos,av,d4x3,d2x0,bzero,d3x1]
        ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,d4x2,hg,wax1,d3x3,wax0,h.pay.pos,av,d2x0,bzero,d4x0]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,hg,wax1,d3x0,wax0,h.pay.pos,av,d4x1,d2x0,bzero,d3x2]
        ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,hg,wax1,d3x0,wax0,h.pay.pos,av,d4x3,d2x0,bzero,d3x2]
        ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,hg,wax1,d3x0,wax0,h.pay.pos,av,d4x3,d2x0,bzero,d3x2]
        ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,d4x2,hg,wax1,d3x0,wax0,h.pay.pos,av,d2x0,bzero,d3x2]
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[hk,h.q.hi,d1x0,h.q.hc,h.bi,uv,ie,lmu2,bone,wax0,wax1,d3x1,h.pay.pos,d2x0,h.so,d4x1,h.q.he.2,bzero,hg]
        ·linarith only[hk,h.q.hi,h.q.hc,h.bi,uv,ie,wax0,bone,hg,wax1,d3x1,h.pay.pos,d2x0,h.so,d4x3,h.q.he.2,bzero,d4x1]
        ·linarith only[hk,h.q.hi,h.q.hc,h.bi,uv,ie,wax0,bone,hg,wax1,d3x1,h.pay.pos,d2x0,h.so,d4x3,h.q.he.2,bzero,d4x1]
        ·linarith only[hk,h.q.hi,h.q.hc,h.bi,uv,ie,wax0,bone,d4x2,hg,wax1,d3x1,h.pay.pos,d2x0,h.so,h.q.he.2,bzero,d4x0]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[hk,h.q.hi,h.q.hc,h.bi,uv,ie,wax0,bone,hg,wax1,d3x3,h.pay.pos,d2x0,h.so,d4x1,h.q.he.2,bzero,d3x1]
        ·linarith only[hk,h.q.hi,h.q.hc,h.bi,uv,ie,wax0,bone,hg,wax1,d3x3,h.pay.pos,d2x0,h.so,d4x3,h.q.he.2,bzero,d3x1]
        ·linarith only[hk,h.q.hi,h.q.hc,h.bi,uv,ie,wax0,bone,hg,wax1,d3x3,h.pay.pos,d2x0,h.so,d4x3,h.q.he.2,bzero,d3x1]
        ·linarith only[hk,h.q.hi,h.q.hc,h.bi,uv,ie,wax0,bone,d4x2,hg,wax1,d3x3,h.pay.pos,d2x0,h.so,h.q.he.2,bzero,d4x0]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[hk,h.q.hi,h.q.hc,h.bi,uv,ie,wax0,bone,hg,wax1,d3x3,h.pay.pos,d2x0,h.so,d4x1,h.q.he.2,bzero,d3x1]
        ·linarith only[hk,h.q.hi,h.q.hc,h.bi,uv,ie,wax0,bone,hg,wax1,d3x3,h.pay.pos,d2x0,h.so,d4x3,h.q.he.2,bzero,d3x1]
        ·linarith only[hk,h.q.hi,h.q.hc,h.bi,uv,ie,wax0,bone,hg,wax1,d3x3,h.pay.pos,d2x0,h.so,d4x3,h.q.he.2,bzero,d3x1]
        ·linarith only[hk,h.q.hi,h.q.hc,h.bi,uv,ie,wax0,bone,d4x2,hg,wax1,d3x3,h.pay.pos,d2x0,h.so,h.q.he.2,bzero,d4x0]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[hk,h.q.hi,h.q.hc,h.bi,uv,ie,wax0,bone,hg,wax1,d3x0,h.pay.pos,d2x0,h.so,d4x1,h.q.he.2,bzero,d3x2]
        ·linarith only[hk,h.q.hi,h.q.hc,h.bi,uv,ie,wax0,bone,hg,wax1,d3x0,h.pay.pos,d2x0,h.so,d4x3,h.q.he.2,bzero,d3x2]
        ·linarith only[hk,h.q.hi,h.q.hc,h.bi,uv,ie,wax0,bone,hg,wax1,d3x0,h.pay.pos,d2x0,h.so,d4x3,h.q.he.2,bzero,d3x2]
        ·linarith only[hk,h.q.hi,h.q.hc,h.bi,uv,ie,wax0,bone,d4x2,hg,wax1,d3x0,h.pay.pos,d2x0,h.so,h.q.he.2,bzero,d3x2]
    ·rcases nearDiv53 nuq3 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu2 with d2x0|d2x0
      ·rcases nu with d3x0|d3x0
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hk,h.q.hi,d0x0,h.q.hc,h.bi,uv,ie,lmu3,bone,d5x0,wax1,d4x1,h.q.he.2,h.so,d5x1,h.pay.pos,bzero,hg]
         ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,hg,wax1,d4x1,wax0,d3x0,av,d5x3,h.pay.pos,bzero,d5x1]
         ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,hg,wax1,d4x1,wax0,d3x0,av,d5x3,h.pay.pos,bzero,d5x1]
         ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,d5x2,hg,wax1,d4x1,wax0,d3x0,av,h.pay.pos,bzero,d5x0]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hk,h.q.hi,d0x0,h.q.hc,h.bi,uv,ie,d5x0,bone,hg,wax1,d4x3,h.q.he.2,h.so,d5x1,h.pay.pos,bzero,d4x1]
         ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,hg,wax1,d4x3,wax0,d3x0,av,d5x3,h.pay.pos,bzero,d4x1]
         ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,hg,wax1,d4x3,wax0,d3x0,av,d5x3,h.pay.pos,bzero,d4x1]
         ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,d5x2,hg,wax1,d4x3,wax0,d3x0,av,h.pay.pos,bzero,d5x0]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hk,h.q.hi,d0x0,h.q.hc,h.bi,uv,ie,d5x0,bone,hg,wax1,d4x3,h.q.he.2,h.so,d5x1,h.pay.pos,bzero,d4x1]
         ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,hg,wax1,d4x3,wax0,d3x0,av,d5x3,h.pay.pos,bzero,d4x1]
         ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,hg,wax1,d4x3,wax0,d3x0,av,d5x3,h.pay.pos,bzero,d4x1]
         ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,d5x2,hg,wax1,d4x3,wax0,d3x0,av,h.pay.pos,bzero,d5x0]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hk,h.q.hi,d0x0,h.q.hc,h.bi,uv,ie,d5x0,bone,hg,wax1,d4x0,h.q.he.2,h.so,d5x1,h.pay.pos,bzero,d4x2]
         ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,hg,wax1,d4x0,wax0,d3x0,av,d5x3,h.pay.pos,bzero,d4x2]
         ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,hg,wax1,d4x0,wax0,d3x0,av,d5x3,h.pay.pos,bzero,d4x2]
         ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,d5x2,hg,wax1,d4x0,wax0,d3x0,av,h.pay.pos,bzero,d4x2]
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hk,h.q.hi,d0x0,h.q.hc,h.bi,uv,ie,lmu3,bone,wax0,wax1,d4x1,h.pay.pos,h.q.he.2,h.so,d5x1,d3x0,bzero,hg]
         ·linarith only[hk,h.q.hi,h.q.hc,h.bi,uv,ie,wax0,bone,hg,wax1,d4x1,h.pay.pos,h.q.he.2,h.so,d5x3,d3x0,bzero,d5x1]
         ·linarith only[hk,h.q.hi,h.q.hc,h.bi,uv,ie,wax0,bone,hg,wax1,d4x1,h.pay.pos,h.q.he.2,h.so,d5x3,d3x0,bzero,d5x1]
         ·linarith only[hk,h.q.hi,h.q.hc,h.bi,uv,ie,wax0,bone,d5x2,hg,wax1,d4x1,h.pay.pos,h.q.he.2,h.so,d3x0,bzero,d5x0]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hk,h.q.hi,h.q.hc,h.bi,uv,ie,wax0,bone,hg,wax1,d4x3,h.pay.pos,h.q.he.2,h.so,d5x1,d3x0,bzero,d4x1]
         ·linarith only[hk,h.q.hi,h.q.hc,h.bi,uv,ie,wax0,bone,hg,wax1,d4x3,h.pay.pos,h.q.he.2,h.so,d5x3,d3x0,bzero,d4x1]
         ·linarith only[hk,h.q.hi,h.q.hc,h.bi,uv,ie,wax0,bone,hg,wax1,d4x3,h.pay.pos,h.q.he.2,h.so,d5x3,d3x0,bzero,d4x1]
         ·linarith only[hk,h.q.hi,h.q.hc,h.bi,uv,ie,wax0,bone,d5x2,hg,wax1,d4x3,h.pay.pos,h.q.he.2,h.so,d3x0,bzero,d5x0]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hk,h.q.hi,h.q.hc,h.bi,uv,ie,wax0,bone,hg,wax1,d4x3,h.pay.pos,h.q.he.2,h.so,d5x1,d3x0,bzero,d4x1]
         ·linarith only[hk,h.q.hi,h.q.hc,h.bi,uv,ie,wax0,bone,hg,wax1,d4x3,h.pay.pos,h.q.he.2,h.so,d5x3,d3x0,bzero,d4x1]
         ·linarith only[hk,h.q.hi,h.q.hc,h.bi,uv,ie,wax0,bone,hg,wax1,d4x3,h.pay.pos,h.q.he.2,h.so,d5x3,d3x0,bzero,d4x1]
         ·linarith only[hk,h.q.hi,h.q.hc,h.bi,uv,ie,wax0,bone,d5x2,hg,wax1,d4x3,h.pay.pos,h.q.he.2,h.so,d3x0,bzero,d5x0]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hk,h.q.hi,h.q.hc,h.bi,uv,ie,wax0,bone,hg,wax1,d4x0,h.pay.pos,h.q.he.2,h.so,d5x1,d3x0,bzero,d4x2]
         ·linarith only[hk,h.q.hi,h.q.hc,h.bi,uv,ie,wax0,bone,hg,wax1,d4x0,h.pay.pos,h.q.he.2,h.so,d5x3,d3x0,bzero,d4x2]
         ·linarith only[hk,h.q.hi,h.q.hc,h.bi,uv,ie,wax0,bone,hg,wax1,d4x0,h.pay.pos,h.q.he.2,h.so,d5x3,d3x0,bzero,d4x2]
         ·linarith only[hk,h.q.hi,h.q.hc,h.bi,uv,ie,wax0,bone,d5x2,hg,wax1,d4x0,h.pay.pos,h.q.he.2,h.so,d3x0,bzero,d4x2]
      ·rcases nu with d3x0|d3x0
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hk,h.q.hi,d0x0,h.q.hc,h.bi,uv,ie,lmu3,bone,d4x0,wax1,d4x1,h.q.he.2,h.pay.pos,h.so,d5x1,d2x0,bzero,hg]
         ·linarith only[hk,h.q.hi,h.q.hc,h.bi,uv,ie,d4x0,bone,hg,wax1,d4x1,h.q.he.2,h.pay.pos,h.so,d5x3,d2x0,bzero,d5x1]
         ·linarith only[hk,h.q.hi,h.q.hc,h.bi,uv,ie,d4x0,bone,hg,wax1,d4x1,h.q.he.2,h.pay.pos,h.so,d5x3,d2x0,bzero,d5x1]
         ·linarith only[hk,h.q.hi,h.q.hc,h.bi,uv,ie,d4x0,bone,d5x2,hg,wax1,d4x1,h.q.he.2,h.pay.pos,h.so,d2x0,bzero,d5x0]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hk,h.q.hi,d0x0,h.q.hc,h.bi,uv,ie,d5x0,bone,hg,wax1,d4x3,h.q.he.2,h.pay.pos,h.so,d5x1,bzero,d4x1]
         ·linarith only[h.so,hk,h.q.ha,d3x0,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,hg,wax1,d4x3,wax0,h.pay.pos,av,d5x3,bzero,d4x1]
         ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,hg,d3x0,wax1,d4x3,wax0,h.pay.pos,av,d5x3,bzero,d4x1]
         ·linarith only[h.so,hk,h.q.ha,d3x0,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,d5x2,hg,wax1,d4x3,wax0,h.pay.pos,av,bzero,d5x0]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hk,h.q.hi,d0x0,h.q.hc,h.bi,uv,ie,d5x0,bone,hg,wax1,d4x3,h.q.he.2,h.pay.pos,h.so,d5x1,bzero,d4x1]
         ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,hg,d3x0,wax1,d4x3,wax0,h.pay.pos,av,d5x3,bzero,d4x1]
         ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,hg,d3x0,wax1,d4x3,wax0,h.pay.pos,av,d5x3,bzero,d4x1]
         ·linarith only[h.so,hk,h.q.ha,d3x0,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,d5x2,hg,wax1,d4x3,wax0,h.pay.pos,av,bzero,d5x0]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hk,h.q.hi,d0x0,h.q.hc,h.bi,uv,ie,d5x0,bone,hg,wax1,d4x0,h.q.he.2,h.pay.pos,h.so,d5x1,bzero,d4x2]
         ·linarith only[h.so,hk,h.q.ha,d3x0,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,hg,wax1,d4x0,wax0,h.pay.pos,av,d5x3,bzero,d4x2]
         ·linarith only[h.so,hk,h.q.ha,d3x0,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,hg,wax1,d4x0,wax0,h.pay.pos,av,d5x3,bzero,d4x2]
         ·linarith only[h.so,hk,h.q.ha,d3x0,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,d5x2,hg,wax1,d4x0,wax0,h.pay.pos,av,bzero,d4x2]
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d0x0,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,wax0,wax1,d4x1,lmu3,d3x0,d5x1,bzero,hg]
         ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,hg,wax1,d4x1,wax0,d3x0,d5x3,bzero,d5x1]
         ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,hg,wax1,d4x1,wax0,d3x0,d5x3,bzero,d5x1]
         ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,d5x2,hg,wax1,d4x1,wax0,d3x0,bzero,d5x0]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,hg,wax1,d4x3,wax0,d3x0,d5x1,bzero,d4x1]
         ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,hg,wax1,d4x3,wax0,d3x0,d5x3,bzero,d4x1]
         ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,hg,wax1,d4x3,wax0,d3x0,d5x3,bzero,d4x1]
         ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,d5x2,hg,wax1,d4x3,wax0,d3x0,bzero,d5x0]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,hg,wax1,d4x3,wax0,d3x0,d5x1,bzero,d4x1]
         ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,hg,wax1,d4x3,wax0,d3x0,d5x3,bzero,d4x1]
         ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,hg,wax1,d4x3,wax0,d3x0,d5x3,bzero,d4x1]
         ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,d5x2,hg,wax1,d4x3,wax0,d3x0,bzero,d5x0]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,hg,wax1,d4x0,wax0,d3x0,d5x1,bzero,d4x2]
         ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,hg,wax1,d4x0,wax0,d3x0,d5x3,bzero,d4x2]
         ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,hg,wax1,d4x0,wax0,d3x0,d5x3,bzero,d4x2]
         ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,d5x2,hg,wax1,d4x0,wax0,d3x0,bzero,d4x2]
     ·rcases nu2 with d2x0|d2x0
      ·rcases nu with d3x0|d3x0
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[d5x0,d1x1,hg]
         ·linarith only[d1x1,hg,d5x0]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hv.1,av,h.pay.pos,bone,h.q.hi,d5x2,hg,wax1,d4x1,wax0,d3x0,hk,bzero,d5x0]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[d1x1,hg,d5x0]
         ·linarith only[d1x1,hg,d5x0]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hv.1,av,h.pay.pos,bone,h.q.hi,d5x2,hg,wax1,d4x3,wax0,d3x0,hk,bzero,d5x0]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[d1x1,hg,d5x0]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hv.1,av,h.pay.pos,bone,h.q.hi,d5x2,hg,wax1,d4x3,wax0,d3x0,hk,bzero,d5x0]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hv.1,av,h.pay.pos,bone,h.q.hi,d5x2,hg,wax1,d4x0,wax0,d3x0,hk,bzero,d4x2]
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[d5x0,d1x1,hg]
         ·linarith only[d1x1,hg,d5x0]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[h.q.hi,d3x0,h.q.hc,h.bi,uv,ie,wax0,bone,d5x2,hg,wax1,d4x1,h.pay.pos,h.q.he.2,h.so,hk,bzero,d5x0]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[d1x1,hg,d5x0]
         ·linarith only[d1x1,hg,d5x0]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[h.q.hi,d3x0,h.q.hc,h.bi,uv,ie,wax0,bone,d5x2,hg,wax1,d4x3,h.pay.pos,h.q.he.2,h.so,hk,bzero,d5x0]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[d1x1,hg,d5x0]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[h.q.hi,d3x0,h.q.hc,h.bi,uv,ie,wax0,bone,d5x2,hg,wax1,d4x3,h.pay.pos,h.q.he.2,h.so,hk,bzero,d5x0]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d5x0,d1x1,hg]
         ·linarith only[h.q.hi,d3x0,h.q.hc,h.bi,uv,ie,wax0,bone,d5x2,hg,wax1,d4x0,h.pay.pos,h.q.he.2,h.so,hk,bzero,d4x2]
      ·rcases nu with d3x0|d3x0
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[d5x0,d1x1,hg]
         ·linarith only[d1x1,hg,d5x0]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[h.q.hi,d2x0,h.q.hc,h.bi,uv,ie,d4x0,bone,d5x2,hg,wax1,d4x1,h.q.he.2,h.pay.pos,h.so,hk,bzero,d5x0]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[d1x1,hg,d5x0]
         ·linarith only[d1x1,hg,d5x0]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[h.so,h.q.ha,d3x0,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,d5x2,hg,wax1,d4x3,wax0,h.pay.pos,av,hk,bzero,d5x0]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[d1x1,hg,d5x0]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[h.so,h.q.ha,d3x0,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,d5x2,hg,wax1,d4x3,wax0,h.pay.pos,av,hk,bzero,d5x0]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d5x0,d1x1,hg]
         ·linarith only[h.so,h.q.ha,d3x0,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,d5x2,hg,wax1,d4x0,wax0,h.pay.pos,av,hk,bzero,d4x2]
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[d5x0,d1x1,hg]
         ·linarith only[d1x1,hg,d5x0]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[h.so,h.q.hv.2,h.q.hi,hk,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,d5x2,hg,wax1,d4x1,wax0,d3x0,bzero,d5x0]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[d1x1,hg,d5x0]
         ·linarith only[d1x1,hg,d5x0]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[h.so,h.q.hv.2,h.q.hi,hk,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,d5x2,hg,wax1,d4x3,wax0,d3x0,bzero,d5x0]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[d1x1,hg,d5x0]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[h.so,h.q.hv.2,h.q.hi,hk,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,d5x2,hg,wax1,d4x3,wax0,d3x0,bzero,d5x0]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[h.so,h.q.hv.2,h.q.hi,hk,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,d5x2,hg,wax1,d4x0,wax0,d3x0,bzero,d4x2]
   ·rcases nu3 with d0x0|d0x0
    ·rcases nu2 with d1x0|d1x0
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hv.1,av,h.pay.pos,bone,h.q.hi,wax3,hg,d3x1,d3x0,d4x1,d1x0,bzero,wax1]
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hv.1,av,h.pay.pos,bone,h.q.hi,wax3,hg,d3x1,d3x0,d4x3,d1x0,bzero,wax1]
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hv.1,av,h.pay.pos,bone,h.q.hi,wax3,hg,d3x1,d3x0,d4x3,d1x0,bzero,wax1]
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hv.1,av,h.pay.pos,bone,h.q.hi,d4x2,wax3,hg,d3x1,d3x0,d1x0,bzero,d4x0]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d0x0,h.q.hc,h.b0,h.q.hv.1,av,h.pay.pos,bone,h.q.hi,wax3,hg,d3x3,d4x0,d4x1,bzero,wax1]
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hv.1,av,h.pay.pos,bone,h.q.hi,wax3,wax0,hg,d3x3,d2x0,d4x3,bzero,wax1]
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hv.1,av,h.pay.pos,bone,h.q.hi,wax3,hg,d3x3,wax0,d2x0,d4x3,bzero,wax1]
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hv.1,av,h.pay.pos,bone,h.q.hi,d4x2,wax3,hg,d3x3,wax0,d2x0,bzero,d4x0]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hv.1,av,h.pay.pos,bone,h.q.hi,wax3,d0x0,hg,d3x3,d4x0,d4x1,bzero,wax1]
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hv.1,av,h.pay.pos,bone,h.q.hi,wax3,hg,d3x3,wax0,d2x0,d4x3,bzero,wax1]
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hv.1,av,h.pay.pos,bone,h.q.hi,wax3,hg,d3x3,wax0,d2x0,d4x3,bzero,wax1]
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hv.1,av,h.pay.pos,bone,h.q.hi,d4x2,wax3,hg,d3x3,wax0,d2x0,bzero,d4x0]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d0x0,h.q.hc,h.b0,h.q.hv.1,av,h.pay.pos,bone,h.q.hi,wax3,hg,d3x0,d4x0,d4x1,bzero,d3x2]
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hv.1,av,h.pay.pos,bone,h.q.hi,wax3,hg,d3x0,wax0,d2x0,d4x3,bzero,d3x2]
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hv.1,av,h.pay.pos,bone,h.q.hi,wax3,hg,d3x0,wax0,d2x0,d4x3,bzero,d3x2]
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hv.1,av,h.pay.pos,bone,h.q.hi,d4x2,wax3,hg,d3x0,wax0,d2x0,bzero,d3x2]
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,wax3,hg,d3x1,h.pay.pos,d3x0,av,d4x1,d1x0,bzero,wax1]
        ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,wax3,hg,d3x1,h.pay.pos,d3x0,av,d4x3,d1x0,bzero,wax1]
        ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,wax3,hg,d3x1,h.pay.pos,d3x0,av,d4x3,d1x0,bzero,wax1]
        ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,d4x2,wax3,hg,d3x1,h.pay.pos,d3x0,av,d1x0,bzero,d4x0]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.so,hk,h.q.ha,d0x0,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,wax3,hg,d3x3,h.pay.pos,d4x0,av,d4x1,bzero,wax1]
        ·linarith only[h.so,hk,h.q.hv.2,d2x0,h.q.hc,h.bi,bone,ie,h.q.hi,uv,wax3,wax0,hg,d3x3,h.pay.pos,d4x3,bzero,wax1]
        ·linarith only[h.so,hk,h.q.hv.2,d2x0,h.q.hc,h.bi,bone,ie,h.q.hi,uv,wax3,hg,d3x3,h.pay.pos,wax0,d4x3,bzero,wax1]
        ·linarith only[h.so,hk,h.q.hv.2,d2x0,h.q.hc,h.bi,bone,ie,h.q.hi,uv,d4x2,wax3,hg,d3x3,h.pay.pos,wax0,bzero,d4x0]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,wax3,d0x0,hg,d3x3,h.pay.pos,d4x0,av,d4x1,bzero,wax1]
        ·linarith only[h.so,hk,h.q.hv.2,d2x0,h.q.hc,h.bi,bone,ie,h.q.hi,uv,wax3,hg,d3x3,h.pay.pos,wax0,d4x3,bzero,wax1]
        ·linarith only[h.so,hk,h.q.hv.2,d2x0,h.q.hc,h.bi,bone,ie,h.q.hi,uv,wax3,hg,d3x3,h.pay.pos,wax0,d4x3,bzero,wax1]
        ·linarith only[h.so,hk,h.q.hv.2,d2x0,h.q.hc,h.bi,bone,ie,h.q.hi,uv,d4x2,wax3,hg,d3x3,h.pay.pos,wax0,bzero,d4x0]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.so,hk,h.q.ha,d0x0,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,wax3,hg,d3x0,h.pay.pos,d4x0,av,d4x1,bzero,d3x2]
        ·linarith only[h.so,hk,h.q.hv.2,d2x0,h.q.hc,h.bi,bone,ie,h.q.hi,uv,wax3,hg,d3x0,h.pay.pos,wax0,d4x3,bzero,d3x2]
        ·linarith only[h.so,hk,h.q.hv.2,d2x0,h.q.hc,h.bi,bone,ie,h.q.hi,uv,wax3,hg,d3x0,h.pay.pos,wax0,d4x3,bzero,d3x2]
        ·linarith only[h.so,hk,h.q.hv.2,d2x0,h.q.hc,h.bi,bone,ie,h.q.hi,uv,d4x2,wax3,hg,d3x0,h.pay.pos,wax0,bzero,d3x2]
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[hk,h.q.hi,d1x0,h.q.hc,h.bi,uv,ie,d3x0,bone,wax3,hg,d3x1,h.pay.pos,h.so,d4x1,h.q.he.2,bzero,wax1]
        ·linarith only[hk,h.q.hi,d1x0,h.q.hc,h.bi,uv,ie,d3x0,bone,wax3,hg,d3x1,h.pay.pos,h.so,d4x3,h.q.he.2,bzero,wax1]
        ·linarith only[hk,h.q.hi,d1x0,h.q.hc,h.bi,uv,ie,d3x0,bone,wax3,hg,d3x1,h.pay.pos,h.so,d4x3,h.q.he.2,bzero,wax1]
        ·linarith only[hk,h.q.hi,d1x0,h.q.hc,h.bi,uv,ie,d3x0,bone,d4x2,wax3,hg,d3x1,h.pay.pos,h.so,h.q.he.2,bzero,d4x0]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.so,hk,h.q.ha,d0x0,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,wax3,hg,d3x3,d4x0,h.pay.pos,av,d4x1,bzero,wax1]
        ·linarith only[h.so,hk,h.q.hv.2,d1x0,h.q.hc,h.bi,bone,ie,h.q.hi,uv,wax3,d3x0,hg,d3x3,h.pay.pos,d4x3,bzero,wax1]
        ·linarith only[h.so,hk,h.q.hv.2,d1x0,h.q.hc,h.bi,bone,ie,h.q.hi,uv,wax3,hg,d3x3,d3x0,h.pay.pos,d4x3,bzero,wax1]
        ·linarith only[h.so,hk,h.q.hv.2,d1x0,h.q.hc,h.bi,bone,ie,h.q.hi,uv,d4x2,wax3,hg,d3x3,d3x0,h.pay.pos,bzero,d4x0]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,wax3,d0x0,hg,d3x3,d4x0,h.pay.pos,av,d4x1,bzero,wax1]
        ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,wax3,hg,d3x3,wax0,h.pay.pos,av,d4x3,d2x0,bzero,wax1]
        ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,wax3,hg,d3x3,wax0,h.pay.pos,av,d4x3,d2x0,bzero,wax1]
        ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,d4x2,wax3,hg,d3x3,wax0,h.pay.pos,av,d2x0,bzero,d4x0]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.so,hk,h.q.ha,d0x0,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,wax3,hg,d3x0,d4x0,h.pay.pos,av,d4x1,bzero,d3x2]
        ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,wax3,hg,d3x0,wax0,h.pay.pos,av,d4x3,d2x0,bzero,d3x2]
        ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,wax3,hg,d3x0,wax0,h.pay.pos,av,d4x3,d2x0,bzero,d3x2]
        ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,d4x2,wax3,hg,d3x0,wax0,h.pay.pos,av,d2x0,bzero,d3x2]
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[hk,h.q.hi,d1x0,h.q.hc,h.bi,uv,ie,d3x0,bone,wax3,hg,d3x1,h.pay.pos,h.so,d4x1,h.q.he.2,bzero,wax1]
        ·linarith only[hk,h.q.hi,d1x0,h.q.hc,h.bi,uv,ie,d3x0,bone,wax3,hg,d3x1,h.pay.pos,h.so,d4x3,h.q.he.2,bzero,wax1]
        ·linarith only[hk,h.q.hi,d1x0,h.q.hc,h.bi,uv,ie,d3x0,bone,wax3,hg,d3x1,h.pay.pos,h.so,d4x3,h.q.he.2,bzero,wax1]
        ·linarith only[hk,h.q.hi,d1x0,h.q.hc,h.bi,uv,ie,d3x0,bone,d4x2,wax3,hg,d3x1,h.pay.pos,h.so,h.q.he.2,bzero,d4x0]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.so,hk,h.q.ha,d0x0,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,wax3,hg,d3x3,h.pay.pos,av,d4x1,d4x0,bzero,wax1]
        ·linarith only[h.so,hk,h.q.hv.2,h.q.hc,h.bi,bone,ie,h.q.hi,uv,wax3,wax0,hg,d3x3,h.pay.pos,d2x0,d4x3,bzero,wax1]
        ·linarith only[h.so,hk,h.q.hv.2,h.q.hc,h.bi,bone,ie,h.q.hi,uv,wax3,hg,d3x3,h.pay.pos,d2x0,d4x3,wax0,bzero,wax1]
        ·linarith only[h.so,hk,h.q.hv.2,h.q.hc,h.bi,bone,ie,h.q.hi,uv,d4x2,wax3,hg,d3x3,h.pay.pos,d2x0,wax0,bzero,d4x0]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,wax3,d0x0,hg,d3x3,h.pay.pos,av,d4x1,d4x0,bzero,wax1]
        ·linarith only[h.so,hk,h.q.hv.2,h.q.hc,h.bi,bone,ie,h.q.hi,uv,wax3,hg,d3x3,h.pay.pos,d2x0,d4x3,wax0,bzero,wax1]
        ·linarith only[h.so,hk,h.q.hv.2,h.q.hc,h.bi,bone,ie,h.q.hi,uv,wax3,hg,d3x3,h.pay.pos,d2x0,d4x3,wax0,bzero,wax1]
        ·linarith only[h.so,hk,h.q.hv.2,h.q.hc,h.bi,bone,ie,h.q.hi,uv,d4x2,wax3,hg,d3x3,h.pay.pos,d2x0,wax0,bzero,d4x0]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.so,hk,h.q.ha,d0x0,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,wax3,hg,d3x0,h.pay.pos,av,d4x1,d4x0,bzero,d3x2]
        ·linarith only[h.so,hk,h.q.hv.2,h.q.hc,h.bi,bone,ie,h.q.hi,uv,wax3,hg,d3x0,h.pay.pos,d2x0,d4x3,wax0,bzero,d3x2]
        ·linarith only[h.so,hk,h.q.hv.2,h.q.hc,h.bi,bone,ie,h.q.hi,uv,wax3,hg,d3x0,h.pay.pos,d2x0,d4x3,wax0,bzero,d3x2]
        ·linarith only[h.so,hk,h.q.hv.2,h.q.hc,h.bi,bone,ie,h.q.hi,uv,d4x2,wax3,hg,d3x0,h.pay.pos,d2x0,wax0,bzero,d3x2]
    ·rcases nearDiv53 nuq3 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu2 with d2x0|d2x0
      ·rcases nu with d3x0|d3x0
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hk,h.q.hi,d0x0,h.q.hc,h.bi,uv,ie,d5x0,bone,wax3,hg,d4x1,h.q.he.2,h.so,d5x1,h.pay.pos,bzero,wax1]
         ·linarith only[h.so,hk,h.q.ha,d2x0,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,wax3,hg,d4x1,d4x0,av,d5x3,h.pay.pos,bzero,wax1]
         ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,wax3,d2x0,hg,d4x1,d4x0,av,d5x3,h.pay.pos,bzero,wax1]
         ·linarith only[h.so,hk,h.q.ha,d2x0,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,d5x2,wax3,hg,d4x1,d4x0,av,h.pay.pos,bzero,d5x0]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hk,h.q.hi,d0x0,h.q.hc,h.bi,uv,ie,d5x0,bone,wax3,hg,d4x3,h.q.he.2,h.so,d5x1,h.pay.pos,bzero,wax1]
         ·linarith only[h.so,hk,h.q.hv.2,d0x0,h.q.hc,h.bi,bone,ie,h.q.hi,uv,wax3,d5x0,hg,d4x3,d5x3,h.pay.pos,bzero,wax1]
         ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,wax3,hg,d4x3,wax0,d3x0,av,d5x3,h.pay.pos,bzero,wax1]
         ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,d5x2,wax3,hg,d4x3,wax0,d3x0,av,h.pay.pos,bzero,d5x0]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hk,h.q.hi,d0x0,h.q.hc,h.bi,uv,ie,d5x0,bone,wax3,hg,d4x3,h.q.he.2,h.so,d5x1,h.pay.pos,bzero,wax1]
         ·linarith only[h.so,hk,h.q.hv.2,d0x0,h.q.hc,h.bi,bone,ie,h.q.hi,uv,wax3,hg,d4x3,d5x0,d5x3,h.pay.pos,bzero,wax1]
         ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,wax3,hg,d4x3,wax0,d3x0,av,d5x3,h.pay.pos,bzero,wax1]
         ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,d5x2,wax3,hg,d4x3,wax0,d3x0,av,h.pay.pos,bzero,d5x0]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hk,h.q.hi,d0x0,h.q.hc,h.bi,uv,ie,d5x0,bone,wax3,hg,d4x0,h.q.he.2,h.so,d5x1,h.pay.pos,bzero,d4x2]
         ·linarith only[h.so,hk,h.q.hv.2,d0x0,h.q.hc,h.bi,bone,ie,h.q.hi,uv,wax3,hg,d4x0,d5x0,d5x3,h.pay.pos,bzero,d4x2]
         ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,wax3,hg,d4x0,wax0,d3x0,av,d5x3,h.pay.pos,bzero,d4x2]
         ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,d5x2,wax3,hg,d4x0,wax0,d3x0,av,h.pay.pos,bzero,d4x2]
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hk,h.q.hi,d0x0,h.q.hc,h.bi,uv,ie,d5x0,bone,wax3,hg,d4x1,h.pay.pos,h.q.he.2,h.so,d5x1,bzero,wax1]
         ·linarith only[h.so,hk,h.q.ha,d2x0,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,wax3,hg,d4x1,h.pay.pos,d4x0,av,d5x3,bzero,wax1]
         ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,wax3,d2x0,hg,d4x1,h.pay.pos,d4x0,av,d5x3,bzero,wax1]
         ·linarith only[h.so,hk,h.q.ha,d2x0,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,d5x2,wax3,hg,d4x1,h.pay.pos,d4x0,av,bzero,d5x0]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hk,h.q.hi,d0x0,h.q.hc,h.bi,uv,ie,d5x0,bone,wax3,hg,d4x3,h.pay.pos,h.q.he.2,h.so,d5x1,bzero,wax1]
         ·linarith only[h.so,hk,h.q.hv.2,h.q.hc,h.bi,bone,ie,h.q.hi,uv,wax3,wax0,hg,d4x3,h.pay.pos,d5x3,d3x0,bzero,wax1]
         ·linarith only[h.so,hk,h.q.hv.2,h.q.hc,h.bi,bone,ie,h.q.hi,uv,wax3,hg,d4x3,h.pay.pos,wax0,d5x3,d3x0,bzero,wax1]
         ·linarith only[h.so,hk,h.q.hv.2,h.q.hc,h.bi,bone,ie,h.q.hi,uv,d5x2,wax3,hg,d4x3,h.pay.pos,wax0,d3x0,bzero,d5x0]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hk,h.q.hi,d0x0,h.q.hc,h.bi,uv,ie,d5x0,bone,wax3,hg,d4x3,h.pay.pos,h.q.he.2,h.so,d5x1,bzero,wax1]
         ·linarith only[h.so,hk,h.q.hv.2,h.q.hc,h.bi,bone,ie,h.q.hi,uv,wax3,hg,d4x3,h.pay.pos,wax0,d5x3,d3x0,bzero,wax1]
         ·linarith only[h.so,hk,h.q.hv.2,h.q.hc,h.bi,bone,ie,h.q.hi,uv,wax3,hg,d4x3,h.pay.pos,wax0,d5x3,d3x0,bzero,wax1]
         ·linarith only[h.so,hk,h.q.hv.2,h.q.hc,h.bi,bone,ie,h.q.hi,uv,d5x2,wax3,hg,d4x3,h.pay.pos,wax0,d3x0,bzero,d5x0]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hk,h.q.hi,d0x0,h.q.hc,h.bi,uv,ie,d5x0,bone,wax3,hg,d4x0,h.pay.pos,h.q.he.2,h.so,d5x1,bzero,d4x2]
         ·linarith only[h.so,hk,h.q.hv.2,h.q.hc,h.bi,bone,ie,h.q.hi,uv,wax3,hg,d4x0,h.pay.pos,wax0,d5x3,d3x0,bzero,d4x2]
         ·linarith only[h.so,hk,h.q.hv.2,h.q.hc,h.bi,bone,ie,h.q.hi,uv,wax3,hg,d4x0,h.pay.pos,wax0,d5x3,d3x0,bzero,d4x2]
         ·linarith only[h.so,hk,h.q.hv.2,h.q.hc,h.bi,bone,ie,h.q.hi,uv,d5x2,wax3,hg,d4x0,h.pay.pos,wax0,d3x0,bzero,d4x2]
      ·rcases nu with d3x0|d3x0
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hk,h.q.hi,h.q.hc,h.bi,uv,ie,d4x0,bone,wax3,hg,d4x1,h.q.he.2,h.pay.pos,h.so,d5x1,d2x0,bzero,wax1]
         ·linarith only[hk,h.q.hi,h.q.hc,h.bi,uv,ie,d4x0,bone,wax3,hg,d4x1,h.q.he.2,h.pay.pos,h.so,d5x3,d2x0,bzero,wax1]
         ·linarith only[hk,h.q.hi,h.q.hc,h.bi,uv,ie,d4x0,bone,wax3,hg,d4x1,h.q.he.2,h.pay.pos,h.so,d5x3,d2x0,bzero,wax1]
         ·linarith only[hk,h.q.hi,h.q.hc,h.bi,uv,ie,d4x0,bone,d5x2,wax3,hg,d4x1,h.q.he.2,h.pay.pos,h.so,d2x0,bzero,d5x0]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hk,h.q.hi,d0x0,h.q.hc,h.bi,uv,ie,d5x0,bone,wax3,hg,d4x3,h.q.he.2,h.pay.pos,h.so,d5x1,bzero,wax1]
         ·linarith only[h.so,hk,h.q.hv.2,h.q.hc,h.bi,bone,ie,h.q.hi,uv,wax3,d4x0,hg,d4x3,h.pay.pos,d5x3,d2x0,bzero,wax1]
         ·linarith only[h.so,hk,h.q.hv.2,h.q.hc,h.bi,bone,ie,h.q.hi,uv,wax3,hg,d4x3,d4x0,h.pay.pos,d5x3,d2x0,bzero,wax1]
         ·linarith only[h.so,hk,h.q.hv.2,h.q.hc,h.bi,bone,ie,h.q.hi,uv,d5x2,wax3,hg,d4x3,d4x0,h.pay.pos,d2x0,bzero,d5x0]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hk,h.q.hi,d0x0,h.q.hc,h.bi,uv,ie,d5x0,bone,wax3,hg,d4x3,h.q.he.2,h.pay.pos,h.so,d5x1,bzero,wax1]
         ·linarith only[h.so,hk,h.q.hv.2,d0x0,h.q.hc,h.bi,bone,ie,h.q.hi,uv,wax3,hg,d4x3,d5x0,h.pay.pos,d5x3,bzero,wax1]
         ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,wax3,d3x0,hg,d4x3,wax0,h.pay.pos,av,d5x3,bzero,wax1]
         ·linarith only[h.so,hk,h.q.ha,d3x0,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,d5x2,wax3,hg,d4x3,wax0,h.pay.pos,av,bzero,d5x0]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hk,h.q.hi,d0x0,h.q.hc,h.bi,uv,ie,d5x0,bone,wax3,hg,d4x0,h.q.he.2,h.pay.pos,h.so,d5x1,bzero,d4x2]
         ·linarith only[h.so,hk,h.q.hv.2,d0x0,h.q.hc,h.bi,bone,ie,h.q.hi,uv,wax3,hg,d4x0,d5x0,h.pay.pos,d5x3,bzero,d4x2]
         ·linarith only[h.so,hk,h.q.ha,d3x0,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,wax3,hg,d4x0,wax0,h.pay.pos,av,d5x3,bzero,d4x2]
         ·linarith only[h.so,hk,h.q.ha,d3x0,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,d5x2,wax3,hg,d4x0,wax0,h.pay.pos,av,bzero,d4x2]
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,wax3,hg,d4x1,d4x0,d5x1,d2x0,bzero,wax1]
         ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,wax3,hg,d4x1,d4x0,d5x3,d2x0,bzero,wax1]
         ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,wax3,hg,d4x1,d4x0,d5x3,d2x0,bzero,wax1]
         ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,d5x2,wax3,hg,d4x1,d4x0,d2x0,bzero,d5x0]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d0x0,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,wax3,hg,d4x3,d5x0,d5x1,bzero,wax1]
         ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,wax3,wax0,hg,d4x3,d3x0,d5x3,bzero,wax1]
         ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,wax3,hg,d4x3,wax0,d3x0,d5x3,bzero,wax1]
         ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,d5x2,wax3,hg,d4x3,wax0,d3x0,bzero,d5x0]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,wax3,d0x0,hg,d4x3,d5x0,d5x1,bzero,wax1]
         ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,wax3,hg,d4x3,wax0,d3x0,d5x3,bzero,wax1]
         ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,wax3,hg,d4x3,wax0,d3x0,d5x3,bzero,wax1]
         ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,d5x2,wax3,hg,d4x3,wax0,d3x0,bzero,d5x0]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d0x0,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,wax3,hg,d4x0,d5x0,d5x1,bzero,d4x2]
         ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,wax3,hg,d4x0,wax0,d3x0,d5x3,bzero,d4x2]
         ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,wax3,hg,d4x0,wax0,d3x0,d5x3,bzero,d4x2]
         ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,d5x2,wax3,hg,d4x0,wax0,d3x0,bzero,d4x2]
     ·rcases nu2 with d2x0|d2x0
      ·rcases nu with d3x0|d3x0
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[d1x1,hg,d5x0]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[h.q.he.1,h.so,h.q.ha,d2x0,h.q.hc,h.b0,h.q.hv.1,av,h.pay.pos,bone,h.q.hi,d5x2,wax3,hg,d4x1,d4x0,hk,bzero,d5x0]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[d1x1,hg,d5x0]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hv.1,av,h.pay.pos,bone,h.q.hi,d5x2,wax3,hg,d4x3,wax0,d3x0,hk,bzero,d5x0]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[d1x1,hg,d5x0]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hv.1,av,h.pay.pos,bone,h.q.hi,d5x2,wax3,hg,d4x3,wax0,d3x0,hk,bzero,d5x0]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hv.1,av,h.pay.pos,bone,h.q.hi,d5x2,wax3,hg,d4x0,wax0,d3x0,hk,bzero,d4x2]
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[d1x1,hg,d5x0]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[h.so,h.q.ha,d2x0,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,d5x2,wax3,hg,d4x1,h.pay.pos,d4x0,av,hk,bzero,d5x0]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[d1x1,hg,d5x0]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[h.so,h.q.hv.2,d3x0,h.q.hc,h.bi,bone,ie,h.q.hi,uv,d5x2,wax3,hg,d4x3,h.pay.pos,wax0,hk,bzero,d5x0]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[d1x1,hg,d5x0]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[h.so,h.q.hv.2,d3x0,h.q.hc,h.bi,bone,ie,h.q.hi,uv,d5x2,wax3,hg,d4x3,h.pay.pos,wax0,hk,bzero,d5x0]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d5x0,d1x1,hg]
         ·linarith only[h.so,h.q.hv.2,d3x0,h.q.hc,h.bi,bone,ie,h.q.hi,uv,d5x2,wax3,hg,d4x0,h.pay.pos,wax0,hk,bzero,d4x2]
      ·rcases nu with d3x0|d3x0
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[d1x1,hg,d5x0]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[h.q.hi,d2x0,h.q.hc,h.bi,uv,ie,d4x0,bone,d5x2,wax3,hg,d4x1,h.q.he.2,h.pay.pos,h.so,hk,bzero,d5x0]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[d1x1,hg,d5x0]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[h.so,h.q.hv.2,d2x0,h.q.hc,h.bi,bone,ie,h.q.hi,uv,d5x2,wax3,hg,d4x3,d4x0,h.pay.pos,hk,bzero,d5x0]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[d1x1,hg,d5x0]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[h.so,h.q.ha,d3x0,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,d5x2,wax3,hg,d4x3,wax0,h.pay.pos,av,hk,bzero,d5x0]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d5x0,d1x1,hg]
         ·linarith only[h.so,h.q.ha,d3x0,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,d5x2,wax3,hg,d4x0,wax0,h.pay.pos,av,hk,bzero,d4x2]
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[h.so,h.q.hv.2,h.q.hi,hk,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,d5x2,wax3,hg,d4x1,d4x0,d2x0,bzero,d5x0]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[d1x1,hg,d5x0]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[h.so,h.q.hv.2,h.q.hi,hk,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,d5x2,wax3,hg,d4x3,wax0,d3x0,bzero,d5x0]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[d1x1,hg,d5x0]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[h.so,h.q.hv.2,h.q.hi,hk,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,d5x2,wax3,hg,d4x3,wax0,d3x0,bzero,d5x0]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[d1x1,hg,d5x0]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[h.so,h.q.hv.2,h.q.hi,hk,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,d5x2,wax3,hg,d4x0,wax0,d3x0,bzero,d4x2]
   ·rcases nu3 with d0x0|d0x0
    ·rcases nu2 with d1x0|d1x0
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hv.1,av,h.pay.pos,bone,h.q.hi,hg,wax1,d3x1,d3x0,d4x1,d1x0,bzero,wax3]
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hv.1,av,h.pay.pos,bone,h.q.hi,hg,wax1,d3x1,d3x0,d4x3,d1x0,bzero,wax3]
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hv.1,av,h.pay.pos,bone,h.q.hi,hg,wax1,d3x1,d3x0,d4x3,d1x0,bzero,wax3]
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hv.1,av,h.pay.pos,bone,h.q.hi,d4x2,hg,d4x0,d3x1,d3x0,d1x0,bzero,wax3]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hv.1,av,h.pay.pos,bone,h.q.hi,hg,d0x0,wax1,d3x3,d4x0,d4x1,bzero,wax3]
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hv.1,av,h.pay.pos,bone,h.q.hi,hg,wax1,d3x3,d3x0,d4x3,d1x0,bzero,wax3]
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hv.1,av,h.pay.pos,bone,h.q.hi,hg,wax1,d3x3,d3x0,d4x3,d1x0,bzero,wax3]
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hv.1,av,h.pay.pos,bone,h.q.hi,d4x2,hg,d4x0,d3x3,d3x0,d1x0,bzero,wax3]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hv.1,av,h.pay.pos,bone,h.q.hi,hg,d0x0,wax1,d3x3,d4x0,d4x1,bzero,wax3]
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hv.1,av,h.pay.pos,bone,h.q.hi,hg,d0x0,wax1,d3x3,d4x0,d4x3,bzero,wax3]
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,wax0,h.q.hc,h.b0,h.q.hv.1,av,h.pay.pos,bone,h.q.hi,hg,d0x0,d3x3,lmu3,d2x0,d4x3,bzero,wax3]
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hv.1,av,h.pay.pos,bone,h.q.hi,d4x2,hg,d4x0,d3x3,wax0,d2x0,bzero,wax3]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d0x0,h.q.hc,h.b0,h.q.hv.1,av,h.pay.pos,bone,h.q.hi,hg,d3x2,d3x0,d4x0,d4x1,bzero,wax3]
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d0x0,h.q.hc,h.b0,h.q.hv.1,av,h.pay.pos,bone,h.q.hi,hg,d3x2,d3x0,d4x0,d4x3,bzero,wax3]
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hv.1,av,h.pay.pos,bone,h.q.hi,hg,d3x2,d3x0,wax0,d2x0,d4x3,bzero,wax3]
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hv.1,av,h.pay.pos,bone,h.q.hi,d4x2,hg,d3x2,d3x0,wax0,d2x0,bzero,wax3]
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,hg,wax1,d3x1,h.pay.pos,d3x0,av,d4x1,d1x0,bzero,wax3]
        ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,hg,wax1,d3x1,h.pay.pos,d3x0,av,d4x3,d1x0,bzero,wax3]
        ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,hg,wax1,d3x1,h.pay.pos,d3x0,av,d4x3,d1x0,bzero,wax3]
        ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,d4x2,hg,d4x0,d3x1,h.pay.pos,d3x0,av,d1x0,bzero,wax3]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,hg,d0x0,wax1,d3x3,h.pay.pos,d4x0,av,d4x1,bzero,wax3]
        ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,hg,wax1,d3x3,h.pay.pos,d3x0,av,d4x3,d1x0,bzero,wax3]
        ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,hg,wax1,d3x3,h.pay.pos,d3x0,av,d4x3,d1x0,bzero,wax3]
        ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,d4x2,hg,d4x0,d3x3,h.pay.pos,d3x0,av,d1x0,bzero,wax3]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,hg,d0x0,wax1,d3x3,h.pay.pos,d4x0,av,d4x1,bzero,wax3]
        ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,hg,d0x0,wax1,d3x3,h.pay.pos,d4x0,av,d4x3,bzero,wax3]
        ·linarith only[h.so,hk,h.q.ha,d3x0,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,hg,d0x0,d3x3,h.pay.pos,lmu3,av,d4x3,d1x0,bzero,wax3]
        ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,d4x2,hg,d4x0,d3x3,h.pay.pos,d3x0,av,d1x0,bzero,wax3]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.so,hk,h.q.ha,d0x0,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,hg,d3x2,d3x0,h.pay.pos,d4x0,av,d4x1,bzero,wax3]
        ·linarith only[h.so,hk,h.q.ha,d0x0,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,hg,d3x2,d3x0,h.pay.pos,d4x0,av,d4x3,bzero,wax3]
        ·linarith only[h.so,hk,h.q.ha,d0x0,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,hg,d3x2,d3x0,h.pay.pos,d4x0,av,d4x3,bzero,wax3]
        ·linarith only[h.so,hk,h.q.hv.2,d2x0,h.q.hc,h.bi,bone,ie,h.q.hi,uv,d4x2,hg,d3x2,d3x0,h.pay.pos,wax0,bzero,wax3]
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[hk,h.q.hi,d1x0,h.q.hc,h.bi,uv,ie,d3x0,bone,hg,wax1,d3x1,h.pay.pos,h.so,d4x1,h.q.he.2,bzero,wax3]
        ·linarith only[hk,h.q.hi,d1x0,h.q.hc,h.bi,uv,ie,d3x0,bone,hg,wax1,d3x1,h.pay.pos,h.so,d4x3,h.q.he.2,bzero,wax3]
        ·linarith only[hk,h.q.hi,d1x0,h.q.hc,h.bi,uv,ie,d3x0,bone,hg,wax1,d3x1,h.pay.pos,h.so,d4x3,h.q.he.2,bzero,wax3]
        ·linarith only[hk,h.q.hi,d1x0,h.q.hc,h.bi,uv,ie,d3x0,bone,d4x2,hg,d4x0,d3x1,h.pay.pos,h.so,h.q.he.2,bzero,wax3]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,hg,d0x0,wax1,d3x3,d4x0,h.pay.pos,av,d4x1,bzero,wax3]
        ·linarith only[h.so,hk,h.q.hv.2,d1x0,h.q.hc,h.bi,bone,ie,h.q.hi,uv,hg,wax1,d3x3,d3x0,h.pay.pos,d4x3,bzero,wax3]
        ·linarith only[h.so,hk,h.q.hv.2,d1x0,h.q.hc,h.bi,bone,ie,h.q.hi,uv,hg,wax1,d3x3,d3x0,h.pay.pos,d4x3,bzero,wax3]
        ·linarith only[h.so,hk,h.q.hv.2,d1x0,h.q.hc,h.bi,bone,ie,h.q.hi,uv,d4x2,hg,d4x0,d3x3,d3x0,h.pay.pos,bzero,wax3]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,hg,d0x0,wax1,d3x3,d4x0,h.pay.pos,av,d4x1,bzero,wax3]
        ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,hg,d0x0,wax1,d3x3,d4x0,h.pay.pos,av,d4x3,bzero,wax3]
        ·linarith only[h.so,hk,h.q.ha,wax0,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,hg,d0x0,d3x3,lmu3,h.pay.pos,av,d4x3,d2x0,bzero,wax3]
        ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,d4x2,hg,d4x0,d3x3,wax0,h.pay.pos,av,d2x0,bzero,wax3]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.so,hk,h.q.ha,d0x0,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,hg,d3x2,d3x0,d4x0,h.pay.pos,av,d4x1,bzero,wax3]
        ·linarith only[h.so,hk,h.q.ha,d0x0,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,hg,d3x2,d3x0,d4x0,h.pay.pos,av,d4x3,bzero,wax3]
        ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,hg,d3x2,d3x0,wax0,h.pay.pos,av,d4x3,d2x0,bzero,wax3]
        ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,d4x2,hg,d3x2,d3x0,wax0,h.pay.pos,av,d2x0,bzero,wax3]
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[hk,h.q.hi,d1x0,h.q.hc,h.bi,uv,ie,d3x0,bone,hg,wax1,d3x1,h.pay.pos,h.so,d4x1,h.q.he.2,bzero,wax3]
        ·linarith only[hk,h.q.hi,d1x0,h.q.hc,h.bi,uv,ie,d3x0,bone,hg,wax1,d3x1,h.pay.pos,h.so,d4x3,h.q.he.2,bzero,wax3]
        ·linarith only[hk,h.q.hi,d1x0,h.q.hc,h.bi,uv,ie,d3x0,bone,hg,wax1,d3x1,h.pay.pos,h.so,d4x3,h.q.he.2,bzero,wax3]
        ·linarith only[hk,h.q.hi,d1x0,h.q.hc,h.bi,uv,ie,d3x0,bone,d4x2,hg,d4x0,d3x1,h.pay.pos,h.so,h.q.he.2,bzero,wax3]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,hg,d0x0,wax1,d3x3,h.pay.pos,av,d4x1,d4x0,bzero,wax3]
        ·linarith only[h.so,hk,h.q.hv.2,d1x0,h.q.hc,h.bi,bone,ie,h.q.hi,uv,hg,wax1,d3x3,h.pay.pos,d4x3,d3x0,bzero,wax3]
        ·linarith only[h.so,hk,h.q.hv.2,d1x0,h.q.hc,h.bi,bone,ie,h.q.hi,uv,hg,wax1,d3x3,h.pay.pos,d4x3,d3x0,bzero,wax3]
        ·linarith only[h.so,hk,h.q.hv.2,d1x0,h.q.hc,h.bi,bone,ie,h.q.hi,uv,d4x2,hg,d4x0,d3x3,h.pay.pos,d3x0,bzero,wax3]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,hg,d0x0,wax1,d3x3,h.pay.pos,av,d4x1,d4x0,bzero,wax3]
        ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,hg,d0x0,wax1,d3x3,h.pay.pos,av,d4x3,d4x0,bzero,wax3]
        ·linarith only[h.so,hk,h.q.ha,d4x0,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,hg,d0x0,d3x3,h.pay.pos,av,d4x3,lmu3,bzero,wax3]
        ·linarith only[h.so,hk,h.q.hv.2,h.q.hc,h.bi,bone,ie,h.q.hi,uv,d4x2,hg,d4x0,d3x3,h.pay.pos,d2x0,wax0,bzero,wax3]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.so,hk,h.q.ha,d0x0,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,hg,d3x2,d3x0,h.pay.pos,av,d4x1,d4x0,bzero,wax3]
        ·linarith only[h.so,hk,h.q.ha,d0x0,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,hg,d3x2,d3x0,h.pay.pos,av,d4x3,d4x0,bzero,wax3]
        ·linarith only[h.so,hk,h.q.ha,d0x0,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,hg,d3x2,d3x0,h.pay.pos,av,d4x3,d4x0,bzero,wax3]
        ·linarith only[h.so,hk,h.q.hv.2,h.q.hc,h.bi,bone,ie,h.q.hi,uv,d4x2,hg,d3x2,d3x0,h.pay.pos,d2x0,wax0,bzero,wax3]
    ·rcases nearDiv53 nuq3 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu2 with d2x0|d2x0
      ·rcases nu with d3x0|d3x0
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hk,h.q.hi,d0x0,h.q.hc,h.bi,uv,ie,d5x0,bone,hg,wax1,d4x1,h.q.he.2,h.so,d5x1,h.pay.pos,bzero,wax3]
         ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,hg,d2x0,wax1,d4x1,d4x0,av,d5x3,h.pay.pos,bzero,wax3]
         ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,hg,d2x0,wax1,d4x1,d4x0,av,d5x3,h.pay.pos,bzero,wax3]
         ·linarith only[h.so,hk,h.q.ha,d2x0,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,d5x2,hg,d5x0,d4x1,d4x0,av,h.pay.pos,bzero,wax3]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hk,h.q.hi,d0x0,h.q.hc,h.bi,uv,ie,d5x0,bone,hg,wax1,d4x3,h.q.he.2,h.so,d5x1,h.pay.pos,bzero,wax3]
         ·linarith only[h.so,hk,h.q.hv.2,d0x0,h.q.hc,h.bi,bone,ie,h.q.hi,uv,hg,wax1,d4x3,d5x0,d5x3,h.pay.pos,bzero,wax3]
         ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,hg,d2x0,wax1,d4x3,d4x0,av,d5x3,h.pay.pos,bzero,wax3]
         ·linarith only[h.so,hk,h.q.ha,d2x0,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,d5x2,hg,d5x0,d4x3,d4x0,av,h.pay.pos,bzero,wax3]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hk,h.q.hi,d0x0,h.q.hc,h.bi,uv,ie,d5x0,bone,hg,wax1,d4x3,h.q.he.2,h.so,d5x1,h.pay.pos,bzero,wax3]
         ·linarith only[h.so,hk,h.q.hv.2,d0x0,h.q.hc,h.bi,bone,ie,h.q.hi,uv,hg,wax1,d4x3,d5x0,d5x3,h.pay.pos,bzero,wax3]
         ·linarith only[h.so,hk,h.q.ha,wax0,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,hg,d2x0,d4x3,lmu2,d3x0,av,d5x3,h.pay.pos,bzero,wax3]
         ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,d5x2,hg,d5x0,d4x3,wax0,d3x0,av,h.pay.pos,bzero,wax3]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hk,h.q.hi,d0x0,h.q.hc,h.bi,uv,ie,d5x0,bone,hg,d4x2,d4x0,h.q.he.2,h.so,d5x1,h.pay.pos,bzero,wax3]
         ·linarith only[h.so,hk,h.q.hv.2,d0x0,h.q.hc,h.bi,bone,ie,h.q.hi,uv,hg,d4x2,d4x0,d5x0,d5x3,h.pay.pos,bzero,wax3]
         ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,hg,d4x2,d4x0,wax0,d3x0,av,d5x3,h.pay.pos,bzero,wax3]
         ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,d5x2,hg,d4x2,d4x0,wax0,d3x0,av,h.pay.pos,bzero,wax3]
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hk,h.q.hi,d0x0,h.q.hc,h.bi,uv,ie,d5x0,bone,hg,wax1,d4x1,h.pay.pos,h.q.he.2,h.so,d5x1,bzero,wax3]
         ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,hg,d2x0,wax1,d4x1,h.pay.pos,d4x0,av,d5x3,bzero,wax3]
         ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,hg,d2x0,wax1,d4x1,h.pay.pos,d4x0,av,d5x3,bzero,wax3]
         ·linarith only[h.so,hk,h.q.ha,d2x0,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,d5x2,hg,d5x0,d4x1,h.pay.pos,d4x0,av,bzero,wax3]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hk,h.q.hi,d0x0,h.q.hc,h.bi,uv,ie,d5x0,bone,hg,wax1,d4x3,h.pay.pos,h.q.he.2,h.so,d5x1,bzero,wax3]
         ·linarith only[h.so,hk,h.q.hv.2,d0x0,h.q.hc,h.bi,bone,ie,h.q.hi,uv,hg,wax1,d4x3,h.pay.pos,d5x0,d5x3,bzero,wax3]
         ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,hg,d2x0,wax1,d4x3,h.pay.pos,d4x0,av,d5x3,bzero,wax3]
         ·linarith only[h.so,hk,h.q.ha,d2x0,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,d5x2,hg,d5x0,d4x3,h.pay.pos,d4x0,av,bzero,wax3]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hk,h.q.hi,d0x0,h.q.hc,h.bi,uv,ie,d5x0,bone,hg,wax1,d4x3,h.pay.pos,h.q.he.2,h.so,d5x1,bzero,wax3]
         ·linarith only[h.so,hk,h.q.hv.2,d0x0,h.q.hc,h.bi,bone,ie,h.q.hi,uv,hg,wax1,d4x3,h.pay.pos,d5x0,d5x3,bzero,wax3]
         ·linarith only[h.so,hk,h.q.ha,d4x0,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,hg,d2x0,d4x3,h.pay.pos,lmu2,av,d5x3,bzero,wax3]
         ·linarith only[h.so,hk,h.q.ha,d2x0,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,d5x2,hg,d5x0,d4x3,h.pay.pos,d4x0,av,bzero,wax3]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hk,h.q.hi,d0x0,h.q.hc,h.bi,uv,ie,d5x0,bone,hg,d4x2,d4x0,h.pay.pos,h.q.he.2,h.so,d5x1,bzero,wax3]
         ·linarith only[h.so,hk,h.q.hv.2,d0x0,h.q.hc,h.bi,bone,ie,h.q.hi,uv,hg,d4x2,d4x0,h.pay.pos,d5x0,d5x3,bzero,wax3]
         ·linarith only[h.so,hk,h.q.hv.2,h.q.hc,h.bi,bone,ie,h.q.hi,uv,hg,d4x2,d4x0,h.pay.pos,wax0,d5x3,d3x0,bzero,wax3]
         ·linarith only[h.so,hk,h.q.hv.2,h.q.hc,h.bi,bone,ie,h.q.hi,uv,d5x2,hg,d4x2,d4x0,h.pay.pos,wax0,d3x0,bzero,wax3]
      ·rcases nu with d3x0|d3x0
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hk,h.q.hi,h.q.hc,h.bi,uv,ie,d4x0,bone,hg,wax1,d4x1,h.q.he.2,h.pay.pos,h.so,d5x1,d2x0,bzero,wax3]
         ·linarith only[hk,h.q.hi,h.q.hc,h.bi,uv,ie,d4x0,bone,hg,wax1,d4x1,h.q.he.2,h.pay.pos,h.so,d5x3,d2x0,bzero,wax3]
         ·linarith only[hk,h.q.hi,h.q.hc,h.bi,uv,ie,d4x0,bone,hg,wax1,d4x1,h.q.he.2,h.pay.pos,h.so,d5x3,d2x0,bzero,wax3]
         ·linarith only[hk,h.q.hi,h.q.hc,h.bi,uv,ie,d4x0,bone,d5x2,hg,d5x0,d4x1,h.q.he.2,h.pay.pos,h.so,d2x0,bzero,wax3]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hk,h.q.hi,d0x0,h.q.hc,h.bi,uv,ie,d5x0,bone,hg,wax1,d4x3,h.q.he.2,h.pay.pos,h.so,d5x1,bzero,wax3]
         ·linarith only[h.so,hk,h.q.hv.2,h.q.hc,h.bi,bone,ie,h.q.hi,uv,hg,wax1,d4x3,d4x0,h.pay.pos,d5x3,d2x0,bzero,wax3]
         ·linarith only[h.so,hk,h.q.hv.2,h.q.hc,h.bi,bone,ie,h.q.hi,uv,hg,wax1,d4x3,d4x0,h.pay.pos,d5x3,d2x0,bzero,wax3]
         ·linarith only[h.so,hk,h.q.hv.2,h.q.hc,h.bi,bone,ie,h.q.hi,uv,d5x2,hg,d5x0,d4x3,d4x0,h.pay.pos,d2x0,bzero,wax3]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hk,h.q.hi,d0x0,h.q.hc,h.bi,uv,ie,d5x0,bone,hg,wax1,d4x3,h.q.he.2,h.pay.pos,h.so,d5x1,bzero,wax3]
         ·linarith only[h.so,hk,h.q.hv.2,d0x0,h.q.hc,h.bi,bone,ie,h.q.hi,uv,hg,wax1,d4x3,d5x0,h.pay.pos,d5x3,bzero,wax3]
         ·linarith only[h.so,hk,h.q.ha,wax0,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,hg,d3x0,d4x3,lmu,h.pay.pos,av,d5x3,bzero,wax3]
         ·linarith only[h.so,hk,h.q.ha,d3x0,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,d5x2,hg,d5x0,d4x3,wax0,h.pay.pos,av,bzero,wax3]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hk,h.q.hi,d0x0,h.q.hc,h.bi,uv,ie,d5x0,bone,hg,d4x2,d4x0,h.q.he.2,h.pay.pos,h.so,d5x1,bzero,wax3]
         ·linarith only[h.so,hk,h.q.hv.2,d0x0,h.q.hc,h.bi,bone,ie,h.q.hi,uv,hg,d4x2,d4x0,d5x0,h.pay.pos,d5x3,bzero,wax3]
         ·linarith only[h.so,hk,h.q.ha,d3x0,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,hg,d4x2,d4x0,wax0,h.pay.pos,av,d5x3,bzero,wax3]
         ·linarith only[h.so,hk,h.q.ha,d3x0,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,d5x2,hg,d4x2,d4x0,wax0,h.pay.pos,av,bzero,wax3]
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,hg,wax1,d4x1,d4x0,d5x1,d2x0,bzero,wax3]
         ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,hg,wax1,d4x1,d4x0,d5x3,d2x0,bzero,wax3]
         ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,hg,wax1,d4x1,d4x0,d5x3,d2x0,bzero,wax3]
         ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,d5x2,hg,d5x0,d4x1,d4x0,d2x0,bzero,wax3]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,hg,d0x0,wax1,d4x3,d5x0,d5x1,bzero,wax3]
         ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,hg,wax1,d4x3,d4x0,d5x3,d2x0,bzero,wax3]
         ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,hg,wax1,d4x3,d4x0,d5x3,d2x0,bzero,wax3]
         ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,d5x2,hg,d5x0,d4x3,d4x0,d2x0,bzero,wax3]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,hg,d0x0,wax1,d4x3,d5x0,d5x1,bzero,wax3]
         ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,hg,d0x0,wax1,d4x3,d5x0,d5x3,bzero,wax3]
         ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,wax0,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,hg,d0x0,d4x3,lmu3,d3x0,d5x3,bzero,wax3]
         ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,d5x2,hg,d5x0,d4x3,wax0,d3x0,bzero,wax3]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d0x0,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,hg,d4x2,d4x0,d5x0,d5x1,bzero,wax3]
         ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d0x0,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,hg,d4x2,d4x0,d5x0,d5x3,bzero,wax3]
         ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,hg,d4x2,d4x0,wax0,d3x0,d5x3,bzero,wax3]
         ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,d5x2,hg,d4x2,d4x0,wax0,d3x0,bzero,wax3]
     ·rcases nu2 with d2x0|d2x0
      ·rcases nu with d3x0|d3x0
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[d1x1,hg,d5x0]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[h.q.he.1,h.so,h.q.ha,d2x0,h.q.hc,h.b0,h.q.hv.1,av,h.pay.pos,bone,h.q.hi,d5x2,hg,d5x0,d4x1,d4x0,hk,bzero,wax3]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[d1x1,hg,d5x0]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[h.q.he.1,h.so,h.q.ha,d2x0,h.q.hc,h.b0,h.q.hv.1,av,h.pay.pos,bone,h.q.hi,d5x2,hg,d5x0,d4x3,d4x0,hk,bzero,wax3]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[d1x1,hg,d5x0]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hv.1,av,h.pay.pos,bone,h.q.hi,d5x2,hg,d5x0,d4x3,wax0,d3x0,hk,bzero,wax3]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hv.1,av,h.pay.pos,bone,h.q.hi,d5x2,hg,d4x2,d4x0,wax0,d3x0,hk,bzero,wax3]
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[d1x1,hg,d5x0]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[h.so,h.q.ha,d2x0,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,d5x2,hg,d5x0,d4x1,h.pay.pos,d4x0,av,hk,bzero,wax3]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[d1x1,hg,d5x0]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[h.so,h.q.ha,d2x0,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,d5x2,hg,d5x0,d4x3,h.pay.pos,d4x0,av,hk,bzero,wax3]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[d1x1,hg,d5x0]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[h.so,h.q.ha,d2x0,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,d5x2,hg,d5x0,d4x3,h.pay.pos,d4x0,av,hk,bzero,wax3]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d5x0,d1x1,hg]
         ·linarith only[h.so,h.q.hv.2,d3x0,h.q.hc,h.bi,bone,ie,h.q.hi,uv,d5x2,hg,d4x2,d4x0,h.pay.pos,wax0,hk,bzero,wax3]
      ·rcases nu with d3x0|d3x0
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[d1x1,hg,d5x0]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[h.q.hi,d2x0,h.q.hc,h.bi,uv,ie,d4x0,bone,d5x2,hg,d5x0,d4x1,h.q.he.2,h.pay.pos,h.so,hk,bzero,wax3]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[d1x1,hg,d5x0]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[h.so,h.q.hv.2,d2x0,h.q.hc,h.bi,bone,ie,h.q.hi,uv,d5x2,hg,d5x0,d4x3,d4x0,h.pay.pos,hk,bzero,wax3]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[d1x1,hg,d5x0]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[h.so,h.q.ha,d3x0,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,d5x2,hg,d5x0,d4x3,wax0,h.pay.pos,av,hk,bzero,wax3]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d5x0,d1x1,hg]
         ·linarith only[h.so,h.q.ha,d3x0,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,d5x2,hg,d4x2,d4x0,wax0,h.pay.pos,av,hk,bzero,wax3]
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[d1x1,hg,d5x0]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[h.so,h.q.hv.2,h.q.hi,hk,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,d5x2,hg,d5x0,d4x1,d4x0,d2x0,bzero,wax3]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[d1x1,hg,d5x0]
         ·linarith only[d1x1,hg,d5x0]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[h.so,h.q.hv.2,h.q.hi,hk,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,d5x2,hg,d5x0,d4x3,d4x0,d2x0,bzero,wax3]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[d1x1,hg,d5x0]
         ·linarith only[d1x1,hg,d5x0]
         ·linarith only[d1x1,hg,d5x0]
         ·linarith only[h.so,h.q.hv.2,h.q.hi,hk,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,d5x2,hg,d5x0,d4x3,wax0,d3x0,bzero,wax3]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[d1x1,hg,d5x0]
         ·linarith only[d1x1,hg,d5x0]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[h.so,h.q.hv.2,h.q.hi,hk,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,d5x2,hg,d4x2,d4x0,wax0,d3x0,bzero,wax3]
   ·rcases nu3 with d0x0|d0x0
    ·rcases nu2 with d1x0|d1x0
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hv.1,av,h.pay.pos,bone,h.q.hi,hg,wax0,d3x1,d3x0,d4x1,d1x0,bzero,wax2]
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hv.1,av,h.pay.pos,bone,h.q.hi,hg,wax0,d3x1,d3x0,d4x3,d1x0,bzero,wax2]
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hv.1,av,h.pay.pos,bone,h.q.hi,hg,wax0,d3x1,d3x0,d4x3,d1x0,bzero,wax2]
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hv.1,av,h.pay.pos,bone,h.q.hi,d4x2,hg,wax0,d3x1,d3x0,d1x0,bzero,wax2]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d0x0,h.q.hc,h.b0,h.q.hv.1,av,h.pay.pos,bone,h.q.hi,hg,wax0,d3x3,d4x0,d4x1,bzero,wax2]
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hv.1,av,h.pay.pos,bone,h.q.hi,hg,wax0,d3x3,d3x0,d4x3,d1x0,bzero,wax2]
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hv.1,av,h.pay.pos,bone,h.q.hi,hg,wax0,d3x3,d3x0,d4x3,d1x0,bzero,wax2]
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hv.1,av,h.pay.pos,bone,h.q.hi,d4x2,hg,wax0,d3x3,d3x0,d1x0,bzero,wax2]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d0x0,h.q.hc,h.b0,h.q.hv.1,av,h.pay.pos,bone,h.q.hi,hg,wax0,d3x3,d4x0,d4x1,bzero,wax2]
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d0x0,h.q.hc,h.b0,h.q.hv.1,av,h.pay.pos,bone,h.q.hi,hg,wax0,d3x3,d4x0,d4x3,bzero,wax2]
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hv.1,av,h.pay.pos,bone,h.q.hi,hg,wax0,d3x3,d3x0,d4x3,d1x0,bzero,wax2]
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hv.1,av,h.pay.pos,bone,h.q.hi,d4x2,hg,wax0,d3x3,d3x0,d1x0,bzero,wax2]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d0x0,h.q.hc,h.b0,h.q.hv.1,av,h.pay.pos,bone,h.q.hi,hg,d3x2,wax0,d4x0,d4x1,bzero,wax2]
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d0x0,h.q.hc,h.b0,h.q.hv.1,av,h.pay.pos,bone,h.q.hi,hg,d3x2,wax0,d4x0,d4x3,bzero,wax2]
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d0x0,h.q.hc,h.b0,h.q.hv.1,av,h.pay.pos,bone,h.q.hi,hg,d3x2,wax0,d4x0,d4x3,bzero,wax2]
        ·linarith only[hk,re,h.so,ie,d0x0,g0x0,h.b0,uk,av,h.pay.pos,bone,h.q.hi,d4x2,cm,d3x2,lmu3,h.q.hr,bzero,wax2]
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,hg,wax0,d3x1,h.pay.pos,d3x0,av,d4x1,d1x0,bzero,wax2]
        ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,hg,wax0,d3x1,h.pay.pos,d3x0,av,d4x3,d1x0,bzero,wax2]
        ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,hg,wax0,d3x1,h.pay.pos,d3x0,av,d4x3,d1x0,bzero,wax2]
        ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,d4x2,hg,wax0,d3x1,h.pay.pos,d3x0,av,d1x0,bzero,wax2]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.so,hk,h.q.ha,d0x0,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,hg,wax0,d3x3,h.pay.pos,d4x0,av,d4x1,bzero,wax2]
        ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,hg,wax0,d3x3,h.pay.pos,d3x0,av,d4x3,d1x0,bzero,wax2]
        ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,hg,wax0,d3x3,h.pay.pos,d3x0,av,d4x3,d1x0,bzero,wax2]
        ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,d4x2,hg,wax0,d3x3,h.pay.pos,d3x0,av,d1x0,bzero,wax2]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.so,hk,h.q.ha,d0x0,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,hg,wax0,d3x3,h.pay.pos,d4x0,av,d4x1,bzero,wax2]
        ·linarith only[h.so,hk,h.q.ha,d0x0,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,hg,wax0,d3x3,h.pay.pos,d4x0,av,d4x3,bzero,wax2]
        ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,hg,wax0,d3x3,h.pay.pos,d3x0,av,d4x3,d1x0,bzero,wax2]
        ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,d4x2,hg,wax0,d3x3,h.pay.pos,d3x0,av,d1x0,bzero,wax2]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.so,hk,h.q.ha,d0x0,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,hg,d3x2,wax0,h.pay.pos,d4x0,av,d4x1,bzero,wax2]
        ·linarith only[h.so,hk,h.q.ha,d0x0,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,hg,d3x2,wax0,h.pay.pos,d4x0,av,d4x3,bzero,wax2]
        ·linarith only[h.so,hk,h.q.ha,d0x0,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,hg,d3x2,wax0,h.pay.pos,d4x0,av,d4x3,bzero,wax2]
        ·linarith only[h.so,hk,ie,d0x0,g0x0,h.b0,bone,uk,h.q.hi,re,d4x2,cm,d3x2,h.pay.pos,lmu3,av,h.q.hr,bzero,wax2]
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[hk,h.q.hi,d1x0,h.q.hc,h.bi,uv,ie,d3x0,bone,hg,wax0,d3x1,h.pay.pos,h.so,d4x1,h.q.he.2,bzero,wax2]
        ·linarith only[hk,h.q.hi,d1x0,h.q.hc,h.bi,uv,ie,d3x0,bone,hg,wax0,d3x1,h.pay.pos,h.so,d4x3,h.q.he.2,bzero,wax2]
        ·linarith only[hk,h.q.hi,d1x0,h.q.hc,h.bi,uv,ie,d3x0,bone,hg,wax0,d3x1,h.pay.pos,h.so,d4x3,h.q.he.2,bzero,wax2]
        ·linarith only[hk,h.q.hi,d1x0,h.q.hc,h.bi,uv,ie,d3x0,bone,d4x2,hg,wax0,d3x1,h.pay.pos,h.so,h.q.he.2,bzero,wax2]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.so,hk,h.q.ha,d0x0,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,hg,wax0,d3x3,d4x0,h.pay.pos,av,d4x1,bzero,wax2]
        ·linarith only[h.so,hk,h.q.hv.2,d1x0,h.q.hc,h.bi,bone,ie,h.q.hi,uv,hg,wax0,d3x3,d3x0,h.pay.pos,d4x3,bzero,wax2]
        ·linarith only[h.so,hk,h.q.hv.2,d1x0,h.q.hc,h.bi,bone,ie,h.q.hi,uv,hg,wax0,d3x3,d3x0,h.pay.pos,d4x3,bzero,wax2]
        ·linarith only[h.so,hk,h.q.hv.2,d1x0,h.q.hc,h.bi,bone,ie,h.q.hi,uv,d4x2,hg,wax0,d3x3,d3x0,h.pay.pos,bzero,wax2]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.so,hk,h.q.ha,d0x0,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,hg,wax0,d3x3,d4x0,h.pay.pos,av,d4x1,bzero,wax2]
        ·linarith only[h.so,hk,h.q.ha,d0x0,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,hg,wax0,d3x3,d4x0,h.pay.pos,av,d4x3,bzero,wax2]
        ·linarith only[h.so,hk,h.q.ha,d0x0,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,hg,wax0,d3x3,d4x0,h.pay.pos,av,d4x3,bzero,wax2]
        ·linarith only[h.so,hk,h.q.hv.2,d1x0,h.q.hc,h.bi,bone,ie,h.q.hi,uv,d4x2,hg,wax0,d3x3,d3x0,h.pay.pos,bzero,wax2]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.so,hk,h.q.ha,d0x0,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,hg,d3x2,wax0,d4x0,h.pay.pos,av,d4x1,bzero,wax2]
        ·linarith only[h.so,hk,h.q.ha,d0x0,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,hg,d3x2,wax0,d4x0,h.pay.pos,av,d4x3,bzero,wax2]
        ·linarith only[h.so,hk,h.q.ha,d0x0,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,hg,d3x2,wax0,d4x0,h.pay.pos,av,d4x3,bzero,wax2]
        ·linarith only[h.so,hk,ie,d0x0,g0x0,h.b0,bone,uk,h.q.hi,re,d4x2,cm,d3x2,lmu3,h.pay.pos,av,h.q.hr,bzero,wax2]
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[hk,h.q.hi,d1x0,h.q.hc,h.bi,uv,ie,d3x0,bone,hg,wax0,d3x1,h.pay.pos,h.so,d4x1,h.q.he.2,bzero,wax2]
        ·linarith only[hk,h.q.hi,d1x0,h.q.hc,h.bi,uv,ie,d3x0,bone,hg,wax0,d3x1,h.pay.pos,h.so,d4x3,h.q.he.2,bzero,wax2]
        ·linarith only[hk,h.q.hi,d1x0,h.q.hc,h.bi,uv,ie,d3x0,bone,hg,wax0,d3x1,h.pay.pos,h.so,d4x3,h.q.he.2,bzero,wax2]
        ·linarith only[hk,h.q.hi,d1x0,h.q.hc,h.bi,uv,ie,d3x0,bone,d4x2,hg,wax0,d3x1,h.pay.pos,h.so,h.q.he.2,bzero,wax2]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.so,hk,h.q.ha,d0x0,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,hg,wax0,d3x3,h.pay.pos,av,d4x1,d4x0,bzero,wax2]
        ·linarith only[h.so,hk,h.q.hv.2,d1x0,h.q.hc,h.bi,bone,ie,h.q.hi,uv,hg,wax0,d3x3,h.pay.pos,d4x3,d3x0,bzero,wax2]
        ·linarith only[h.so,hk,h.q.hv.2,d1x0,h.q.hc,h.bi,bone,ie,h.q.hi,uv,hg,wax0,d3x3,h.pay.pos,d4x3,d3x0,bzero,wax2]
        ·linarith only[h.so,hk,h.q.hv.2,d1x0,h.q.hc,h.bi,bone,ie,h.q.hi,uv,d4x2,hg,wax0,d3x3,h.pay.pos,d3x0,bzero,wax2]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.so,hk,h.q.ha,d0x0,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,hg,wax0,d3x3,h.pay.pos,av,d4x1,d4x0,bzero,wax2]
        ·linarith only[h.so,hk,h.q.ha,d0x0,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,hg,wax0,d3x3,h.pay.pos,av,d4x3,d4x0,bzero,wax2]
        ·linarith only[h.so,hk,h.q.ha,d0x0,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,hg,wax0,d3x3,h.pay.pos,av,d4x3,d4x0,bzero,wax2]
        ·linarith only[h.so,hk,h.q.hv.2,d1x0,h.q.hc,h.bi,bone,ie,h.q.hi,uv,d4x2,hg,wax0,d3x3,h.pay.pos,d3x0,bzero,wax2]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.so,hk,h.q.ha,d0x0,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,hg,d3x2,wax0,h.pay.pos,av,d4x1,d4x0,bzero,wax2]
        ·linarith only[h.so,hk,h.q.ha,d0x0,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,hg,d3x2,wax0,h.pay.pos,av,d4x3,d4x0,bzero,wax2]
        ·linarith only[h.so,hk,h.q.ha,d0x0,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,hg,d3x2,wax0,h.pay.pos,av,d4x3,d4x0,bzero,wax2]
        ·linarith only[h.so,hk,ie,d0x0,g0x0,h.b0,bone,uk,h.q.hi,re,d4x2,cm,d3x2,h.pay.pos,av,h.q.hr,lmu3,bzero,wax2]
    ·rcases nu2 with d1x0|d1x0
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[hk,h.q.hi,d0x0,h.q.hc,h.bi,uv,ie,d4x0,bone,hg,wax0,d3x1,h.q.he.2,h.so,d4x1,h.pay.pos,bzero,wax2]
        ·linarith only[h.so,hk,h.q.ha,d1x0,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,hg,wax0,d3x1,d3x0,av,d4x3,h.pay.pos,bzero,wax2]
        ·linarith only[h.so,hk,h.q.ha,d1x0,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,hg,wax0,d3x1,d3x0,av,d4x3,h.pay.pos,bzero,wax2]
        ·linarith only[h.so,hk,h.q.ha,d1x0,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,d4x2,hg,wax0,d3x1,d3x0,av,h.pay.pos,bzero,wax2]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[hk,h.q.hi,d0x0,h.q.hc,h.bi,uv,ie,d4x0,bone,hg,wax0,d3x3,h.q.he.2,h.so,d4x1,h.pay.pos,bzero,wax2]
        ·linarith only[h.so,hk,h.q.hv.2,d0x0,h.q.hc,h.bi,bone,ie,h.q.hi,uv,hg,wax0,d3x3,d4x0,d4x3,h.pay.pos,bzero,wax2]
        ·linarith only[h.so,hk,h.q.ha,d1x0,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,hg,wax0,d3x3,d3x0,av,d4x3,h.pay.pos,bzero,wax2]
        ·linarith only[h.so,hk,h.q.ha,d1x0,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,d4x2,hg,wax0,d3x3,d3x0,av,h.pay.pos,bzero,wax2]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[hk,h.q.hi,d0x0,h.q.hc,h.bi,uv,ie,d4x0,bone,hg,wax0,d3x3,h.q.he.2,h.so,d4x1,h.pay.pos,bzero,wax2]
        ·linarith only[h.so,hk,h.q.hv.2,d0x0,h.q.hc,h.bi,bone,ie,h.q.hi,uv,hg,wax0,d3x3,d4x0,d4x3,h.pay.pos,bzero,wax2]
        ·linarith only[h.so,hk,h.q.ha,d1x0,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,hg,wax0,d3x3,d3x0,av,d4x3,h.pay.pos,bzero,wax2]
        ·linarith only[h.so,hk,h.q.ha,d1x0,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,d4x2,hg,wax0,d3x3,d3x0,av,h.pay.pos,bzero,wax2]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[hk,h.q.hi,d0x0,h.q.hc,h.bi,uv,ie,d4x0,bone,hg,d3x2,wax0,h.q.he.2,h.so,d4x1,h.pay.pos,bzero,wax2]
        ·linarith only[h.so,hk,h.q.hv.2,d0x0,h.q.hc,h.bi,bone,ie,h.q.hi,uv,hg,d3x2,wax0,d4x0,d4x3,h.pay.pos,bzero,wax2]
        ·linarith only[h.so,hk,h.q.hv.2,d0x0,h.q.hc,h.bi,bone,ie,h.q.hi,uv,hg,d3x2,wax0,d4x0,d4x3,h.pay.pos,bzero,wax2]
        ·linarith only[h.so,hk,ie,d1x0,g0x0,h.b0,bone,uk,h.q.hi,re,d4x2,cm,d3x2,lmu2,av,h.q.hr,h.pay.pos,bzero,wax2]
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[hk,h.q.hi,d0x0,h.q.hc,h.bi,uv,ie,d4x0,bone,hg,wax0,d3x1,h.pay.pos,h.q.he.2,h.so,d4x1,bzero,wax2]
        ·linarith only[h.so,hk,h.q.ha,d1x0,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,hg,wax0,d3x1,h.pay.pos,d3x0,av,d4x3,bzero,wax2]
        ·linarith only[h.so,hk,h.q.ha,d1x0,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,hg,wax0,d3x1,h.pay.pos,d3x0,av,d4x3,bzero,wax2]
        ·linarith only[h.so,hk,h.q.ha,d1x0,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,d4x2,hg,wax0,d3x1,h.pay.pos,d3x0,av,bzero,wax2]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[hk,h.q.hi,d0x0,h.q.hc,h.bi,uv,ie,d4x0,bone,hg,wax0,d3x3,h.pay.pos,h.q.he.2,h.so,d4x1,bzero,wax2]
        ·linarith only[h.so,hk,h.q.hv.2,d0x0,h.q.hc,h.bi,bone,ie,h.q.hi,uv,hg,wax0,d3x3,h.pay.pos,d4x0,d4x3,bzero,wax2]
        ·linarith only[h.so,hk,h.q.ha,d1x0,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,hg,wax0,d3x3,h.pay.pos,d3x0,av,d4x3,bzero,wax2]
        ·linarith only[h.so,hk,h.q.ha,d1x0,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,d4x2,hg,wax0,d3x3,h.pay.pos,d3x0,av,bzero,wax2]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[hk,h.q.hi,d0x0,h.q.hc,h.bi,uv,ie,d4x0,bone,hg,wax0,d3x3,h.pay.pos,h.q.he.2,h.so,d4x1,bzero,wax2]
        ·linarith only[h.so,hk,h.q.hv.2,d0x0,h.q.hc,h.bi,bone,ie,h.q.hi,uv,hg,wax0,d3x3,h.pay.pos,d4x0,d4x3,bzero,wax2]
        ·linarith only[h.so,hk,h.q.ha,d1x0,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,hg,wax0,d3x3,h.pay.pos,d3x0,av,d4x3,bzero,wax2]
        ·linarith only[h.so,hk,h.q.ha,d1x0,h.q.hc,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,d4x2,hg,wax0,d3x3,h.pay.pos,d3x0,av,bzero,wax2]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[hk,h.q.hi,d0x0,h.q.hc,h.bi,uv,ie,d4x0,bone,hg,d3x2,wax0,h.pay.pos,h.q.he.2,h.so,d4x1,bzero,wax2]
        ·linarith only[h.so,hk,h.q.hv.2,d0x0,h.q.hc,h.bi,bone,ie,h.q.hi,uv,hg,d3x2,wax0,h.pay.pos,d4x0,d4x3,bzero,wax2]
        ·linarith only[h.so,hk,h.q.hv.2,d0x0,h.q.hc,h.bi,bone,ie,h.q.hi,uv,hg,d3x2,wax0,h.pay.pos,d4x0,d4x3,bzero,wax2]
        ·linarith only[h.so,hk,ie,d1x0,g0x0,h.b0,bone,uk,h.q.hi,re,d4x2,cm,d3x2,h.pay.pos,lmu2,av,h.q.hr,bzero,wax2]
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[hk,h.q.hi,h.q.hc,h.bi,uv,ie,d3x0,bone,hg,wax0,d3x1,h.q.he.2,h.pay.pos,h.so,d4x1,d1x0,bzero,wax2]
        ·linarith only[hk,h.q.hi,h.q.hc,h.bi,uv,ie,d3x0,bone,hg,wax0,d3x1,h.q.he.2,h.pay.pos,h.so,d4x3,d1x0,bzero,wax2]
        ·linarith only[hk,h.q.hi,h.q.hc,h.bi,uv,ie,d3x0,bone,hg,wax0,d3x1,h.q.he.2,h.pay.pos,h.so,d4x3,d1x0,bzero,wax2]
        ·linarith only[hk,h.q.hi,h.q.hc,h.bi,uv,ie,d3x0,bone,d4x2,hg,wax0,d3x1,h.q.he.2,h.pay.pos,h.so,d1x0,bzero,wax2]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[hk,h.q.hi,d0x0,h.q.hc,h.bi,uv,ie,d4x0,bone,hg,wax0,d3x3,h.q.he.2,h.pay.pos,h.so,d4x1,bzero,wax2]
        ·linarith only[h.so,hk,h.q.hv.2,h.q.hc,h.bi,bone,ie,h.q.hi,uv,hg,wax0,d3x3,d3x0,h.pay.pos,d4x3,d1x0,bzero,wax2]
        ·linarith only[h.so,hk,h.q.hv.2,h.q.hc,h.bi,bone,ie,h.q.hi,uv,hg,wax0,d3x3,d3x0,h.pay.pos,d4x3,d1x0,bzero,wax2]
        ·linarith only[h.so,hk,h.q.hv.2,h.q.hc,h.bi,bone,ie,h.q.hi,uv,d4x2,hg,wax0,d3x3,d3x0,h.pay.pos,d1x0,bzero,wax2]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[hk,h.q.hi,d0x0,h.q.hc,h.bi,uv,ie,d4x0,bone,hg,wax0,d3x3,h.q.he.2,h.pay.pos,h.so,d4x1,bzero,wax2]
        ·linarith only[h.so,hk,h.q.hv.2,d0x0,h.q.hc,h.bi,bone,ie,h.q.hi,uv,hg,wax0,d3x3,d4x0,h.pay.pos,d4x3,bzero,wax2]
        ·linarith only[h.so,hk,h.q.hv.2,h.q.hc,h.bi,bone,ie,h.q.hi,uv,hg,wax0,d3x3,d3x0,h.pay.pos,d4x3,d1x0,bzero,wax2]
        ·linarith only[h.so,hk,h.q.hv.2,h.q.hc,h.bi,bone,ie,h.q.hi,uv,d4x2,hg,wax0,d3x3,d3x0,h.pay.pos,d1x0,bzero,wax2]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[hk,h.q.hi,d0x0,h.q.hc,h.bi,uv,ie,d4x0,bone,hg,d3x2,wax0,h.q.he.2,h.pay.pos,h.so,d4x1,bzero,wax2]
        ·linarith only[h.so,hk,h.q.hv.2,d0x0,h.q.hc,h.bi,bone,ie,h.q.hi,uv,hg,d3x2,wax0,d4x0,h.pay.pos,d4x3,bzero,wax2]
        ·linarith only[h.so,hk,h.q.hv.2,d0x0,h.q.hc,h.bi,bone,ie,h.q.hi,uv,hg,d3x2,wax0,d4x0,h.pay.pos,d4x3,bzero,wax2]
        ·linarith only[h.so,hk,ie,d2x0,g0x0,h.b0,bone,uk,h.q.hi,re,d4x2,cm,d3x2,lmu,h.pay.pos,av,h.q.hr,bzero,wax2]
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,hg,wax0,d3x1,d3x0,d4x1,d1x0,bzero,wax2]
        ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,hg,wax0,d3x1,d3x0,d4x3,d1x0,bzero,wax2]
        ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,hg,wax0,d3x1,d3x0,d4x3,d1x0,bzero,wax2]
        ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,d4x2,hg,wax0,d3x1,d3x0,d1x0,bzero,wax2]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d0x0,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,hg,wax0,d3x3,d4x0,d4x1,bzero,wax2]
        ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,hg,wax0,d3x3,d3x0,d4x3,d1x0,bzero,wax2]
        ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,hg,wax0,d3x3,d3x0,d4x3,d1x0,bzero,wax2]
        ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,d4x2,hg,wax0,d3x3,d3x0,d1x0,bzero,wax2]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d0x0,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,hg,wax0,d3x3,d4x0,d4x1,bzero,wax2]
        ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d0x0,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,hg,wax0,d3x3,d4x0,d4x3,bzero,wax2]
        ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,hg,wax0,d3x3,d3x0,d4x3,d1x0,bzero,wax2]
        ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,d4x2,hg,wax0,d3x3,d3x0,d1x0,bzero,wax2]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d0x0,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,hg,d3x2,wax0,d4x0,d4x1,bzero,wax2]
        ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d0x0,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,hg,d3x2,wax0,d4x0,d4x3,bzero,wax2]
        ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d0x0,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,hg,d3x2,wax0,d4x0,d4x3,bzero,wax2]
        ·rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
         ·linarith only[h.so,hk,h.q.hi,g0x0,h.bi,h.q.he.1,ie,h.pay.pos,ur,d5x0,d4x2,cm,d3x2,wax0,rv,bzero,wax2]
         ·linarith only[hk,h.q.hs,h.q.he.1,d5x0,h.q.hi,g0x0,h.bi,h.q.hv.1,h.pay.pos,bone,un,d4x2,cm,d3x2,wax0,rv,wax2]
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y3:=rest3 (by omega)
   simp only[JSpec72,eSpec] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with d0x0|d0x0
   ·rcases nu2 with d1x0|d1x0
    ·rcases nu with d2x0|d2x0
     ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d0x0,av,h.b0,h.q.hv.1,cm,h.pay.pos,bone,h.q.hi,y2,hL,y,lmu3,d2x0,y3,d1x0,bzero,g0x0]
     ·linarith only[cm,hk,d2x0,h.q.ha,d0x0,h.so,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,y,h.pay.pos,h.q.hr,lmu3,y2,av,y3,d1x0,bzero,g0x0]
    ·rcases nu with d2x0|d2x0
     ·linarith only[cm,hk,d1x0,re,d0x0,h.so,h.b0,un,ie,h.q.hi,bone,y2,h.pay.pos,lmu3,h.q.hr,y,av,y3,d2x0,bzero,g0x0]
     ·linarith only[cm,hk,d1x0,ie,d0x0,h.so,h.b0,re,uk,h.q.hi,bone,y2,h.pay.pos,ur,y,d2x0,av,y3,lmu3,bzero,g0x0]
   ·rcases nearDiv53 nuq3 with d1x0|⟨d1x0,d1x1⟩
    ·rcases nu2 with d2x0|d2x0
     ·rcases nu with d3x0|d3x0
      ·linarith only[cm,hk,d0x0,h.q.ha,d2x0,h.so,h.b0,bone,h.q.hv.1,h.q.hi,h.q.he.1,h.pay.pos,lmu2,y,y2,d3x0,av,y3,lmu3,bzero,g0x0]
      ·linarith only[cm,hk,d0x0,h.q.ha,d2x0,h.so,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,y,h.pay.pos,d1x0,lmu2,y2,av,y3,d3x0,bzero,g0x0]
     ·rcases nu with d3x0|d3x0
      ·linarith only[cm,hk,d0x0,h.q.he.2,d3x0,h.so,h.b0,un,ie,h.q.hi,bone,y2,h.pay.pos,lmu,d1x0,y,av,y3,d2x0,bzero,g0x0]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d0x0,ie,h.bi,cm,h.pay.pos,uv,bone,y2,d1x0,y,lmu3,d3x0,y3,d2x0,bzero,g0x0]
    ·rcases nu2 with d2x0|d2x0
     ·rcases nu with d3x0|d3x0
      ·linarith only[d1x0,h.q.he.1,lmu2,h.q.ha,d2x0,av,h.b0,h.q.hv.1,cm,h.pay.pos,bone,h.q.hi,h.so,y,y2,d3x0,y3,hk,bzero,g0x0]
      ·linarith only[cm,h.q.hr,d3x0,h.q.ha,d2x0,h.so,h.b0,bone,lmu2,h.q.hi,h.q.he.1,h.q.hv.1,h.pay.pos,y,y2,av,y3,hk,bzero,g0x0]
     ·rcases nu with d3x0|d3x0
      ·linarith only[cm,h.q.hr,d2x0,h.q.ha,d3x0,h.so,h.b0,re,lmu,h.q.hi,bone,ie,h.pay.pos,y,y2,av,y3,hk,bzero,g0x0]
      ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
       ·linarith only[d4x0,g0x0]
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·rcases splitGap53 h.modT (by decide) (0) with d6x0|d6x0
         ·linarith only[hk,d1x0,h.q.he.1,d5x0,h.q.hs,h.bi,h.q.hr,h.q.hi,h.pay.pos,d6x0,d4x1,y2,ur,y,d3x0,y3,d2x0,bzero,g0x0]
         ·linarith only[hk,d1x0,h.q.he.1,d6x0,d5x0,h.q.hs,h.bi,h.q.hi,h.pay.pos,bone,un,d4x1,y2,h.q.hr,y,d3x0,y3,d2x0,g0x0]
        ·have vr:=hv d5x0
         linarith only[h.so,d1x0,ut,hk,h.bi,h.q.hi,ie,h.pay.pos,d5x0,d5x4,d4x1,y2,rv,y,d3x0,y3,d2x0,bzero,g0x0]
       ·linarith only[h.so,d1x0,h.q.hi,d4x1,h.bi,ie,h.pay.pos,uv,bone,hk,y2,rv,y,d3x0,ur,y3,d2x0,bzero,d4x0]
       ·linarith only[h.so,d1x0,h.q.hi,d4x1,h.bi,ie,h.pay.pos,uv,bone,hk,y2,rv,y,d3x0,ur,y3,d2x0,bzero,d4x0]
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
  ·have extraJ:=mainJ g0x0
   simp only[Main,JSpec72,eSpec] at extraJ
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
    ·rcases extraJ with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
     ·linarith only[d1x0,wax0]
     ·linarith only[d1x0,wax0]
     ·linarith only[hw,h.q.hv.1,bone,av,ie,h.so,h.q.hc,h.b0,h.q.ha,hg,high.eq,h.pay.pos,wax1,wax2,d0x2,d1x2,bzero,wax0]
     ·linarith only[wax0,d1x0]
     ·linarith only[wax0,d1x0]
     ·linarith only[wax0,d1x0]
     ·linarith only[wax0,d1x0]
     ·linarith only[wax0,d1x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
   ·rcases extra with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
    ·linarith only[d0x0,wax0]
    ·linarith only[d0x0,wax0]
    ·linarith only[d0x0,wax0]
    ·rcases extraJ with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
     ·linarith only[d1x0,wax0]
     ·linarith only[d1x0,wax0]
     ·linarith only[d1x0,wax0]
     ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
      ·rcases splitGap53 h.q.hp (by decide) (57) with d3x0|d3x0
       ·rcases step53 k (69) with d4x0|d4x0
        ·linarith only[d4x0,high.eq,h.q.hv.2,h.q.hv.1,h.q.ha,h.so,h.b0,hg,wax0]
        ·rcases step53 i (0) with d5x0|d5x0
         ·linarith only[d5x0,high.eq,la,h.q.hv.1,h.q.ha,h.b0,h.q.he.2,hg,d3x0,wax0]
         ·linarith only[ie,high.eq,la,h.bi,d5x0,h.q.hc,d4x0,h.q.hv.2,hg,h.pay.pos,av,d2x0,h.q.hL,wax1,d0x1,d1x1,bzero,wax0]
       ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
        ·linarith only[d3x0,h.q.hi,h.so,g0x0,h.bi,wax0,h.pay.pos,ie,d2x0,h.q.he.1,h.q.hL,wax1,d0x1,d4x0,d1x1,bzero,cm]
        ·rcases splitGap53 h.q.hp (by decide) (58) with d5x0|d5x0
         ·linarith only[hg,high.eq,d5x0,d4x2,uv,h.q.hc,h.b0,wax0,h.so,h.q.hi,h.q.hv.1,d2x0,h.q.hL,wax1,d0x1,h.pay.pos,d1x1,bzero]
         ·linarith only[h.q.he.1,cm,h.so,d5x0,g0x0,h.bi,wax0,uv,h.q.hi,h.q.hv.1,d2x0,h.q.hL,wax1,d0x1,h.pay.pos,d1x1,bzero]
      ·linarith only[d2x0,high.eq,bone,h.q.hv.1,la,h.q.hi,h.q.hc,h.b0,un,hg,h.pay.pos,h.q.he.1,h.q.hL,wax1,d0x1,d1x1,av,wax0]
     ·linarith only[wax0,d1x0]
     ·linarith only[wax0,d1x0]
     ·linarith only[wax0,d1x0]
     ·linarith only[wax0,d1x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
   ·rcases extra with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
    ·linarith only[d0x0,wax0]
    ·linarith only[d0x0,wax0]
    ·linarith only[d0x0,wax0]
    ·linarith only[d0x0,wax0]
    ·rcases extraJ with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
     ·linarith only[d1x0,wax0]
     ·linarith only[d1x0,wax0]
     ·linarith only[d1x0,wax0]
     ·linarith only[d1x0,wax0]
     ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
      ·rcases step53 r (102) with d3x0|d3x0
       ·rcases splitGap53 h.q.hp (by decide) (50) with d4x0|d4x0
        ·linarith only[h.b0,high.eq,h.q.hv.2,h.q.hv.1,h.q.ha,h.so,d4x0,hg,h.q.he.2,wax0]
        ·linarith only[d3x0,d4x0,high.eq,h.b0,h.q.ha,h.q.hv.1,h.so,hg,ie,wax0]
       ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
        ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
         ·rcases splitGap53 h.q.hp (by decide) (51) with d6x0|d6x0
          ·linarith only[h.q.hi,h.pay.pos,h.so,d4x0,cm,g0x0,h.bi,d5x0,d6x0,d3x0,d2x0,wax1,wax3,d0x3,d1x3,bzero,wax0]
          ·linarith only[cm,h.q.he.1,h.pay.pos,d4x0,h.q.hi,g0x0,h.bi,d5x0,d6x0,d2x0,wax1,wax3,d0x3,h.so,d1x3,bzero,wax0]
         ·rcases splitGap53 h.q.hp (by decide) (51) with d6x0|d6x0
          ·linarith only[h.q.he.2,d5x1,d6x0,d5x3,hg,high.eq,wax0]
          ·linarith only[high.eq,h.pay.floor,d6x0,uv,h.q.hi,g0x0,h.bi,d5x0,ie,cm,d2x0,wax1,wax3,d0x3,d5x1,d1x3,bzero,wax0]
        ·rcases step53 k (77) with d5x0|d5x0
         ·linarith only[h.so,h.q.hv.1,h.pay.pos,um,d5x0,ie,h.q.hc,hg,h.b0,d4x2,high.eq,d2x0,wax1,wax3,d0x3,d1x3,bzero,wax0]
         ·linarith only[h.q.he.1,d5x0,d4x1,d4x2,uv,h.q.hc,h.bi,h.pay.pos,hg,high.eq,d2x0,wax1,wax3,d0x3,h.q.hi,d1x3,bzero,wax0]
      ·linarith only[h.b0,high.eq,h.q.hv.1,la,h.q.hi,h.q.hc,d2x0,h.pay.pos,hg,bone,un,h.q.he.1,wax1,wax3,d0x3,d1x3,av,wax0]
     ·linarith only[wax0,d1x0]
     ·linarith only[wax0,d1x0]
     ·linarith only[wax0,d1x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
   ·rcases extra with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
    ·linarith only[d0x0,wax0]
    ·linarith only[d0x0,wax0]
    ·linarith only[d0x0,wax0]
    ·linarith only[d0x0,wax0]
    ·linarith only[d0x0,wax0]
    ·rcases extraJ with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
     ·linarith only[d1x0,wax0]
     ·linarith only[d1x0,wax0]
     ·linarith only[d1x0,wax0]
     ·linarith only[d1x0,wax0]
     ·linarith only[d1x0,wax0]
     ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
      ·rcases step53 r (89) with d3x0|d3x0
       ·linarith only[h.q.hv.1,h.so,d3x0,h.q.ha,high.eq,h.q.hc,h.b0,h.pay.pos,hg,ie,av,d2x0,h.q.hL,wax2,d0x2,d1x2,bzero,wax0]
       ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
        ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
         ·rcases step53 k (83) with d6x0|d6x0
          ·linarith only[ie,h.pay.pos,h.q.hv.1,d6x0,g0x0,h.b0,cm,d3x0,h.so,d4x0,d2x0,h.q.hL,wax2,d0x2,d1x2,bzero,wax0]
          ·linarith only[h.q.he.1,h.q.hi,d3x0,d4x0,g0x0,h.bi,d5x0,cm,h.pay.pos,d6x0,d2x0,h.q.hL,wax2,d0x2,d1x2,bzero,wax0]
         ·linarith only[ie,high.eq,h.q.hi,h.so,d5x1,h.pay.pos,h.q.hc,av,h.b0,hg,d4x0,d2x0,h.q.hL,wax2,d0x2,d1x2,bzero,wax0]
        ·linarith only[h.q.hi,high.eq,h.so,d4x2,uv,h.q.hc,h.q.he.1,hg,h.b0,h.q.hv.1,d2x0,h.q.hL,wax2,d0x2,h.pay.pos,d1x2,bzero,wax0]
      ·linarith only[h.q.hv.1,h.q.hi,bone,la,high.eq,h.q.hc,h.b0,h.pay.pos,hg,d2x0,un,h.q.he.1,h.q.hL,wax2,d0x2,d1x2,av,wax0]
     ·linarith only[wax0,d1x0]
     ·linarith only[wax0,d1x0]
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
      ·rcases extraJ with ⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2,_⟩|⟨d3x0,d3x1⟩
       ·linarith only[d3x0,wax0]
       ·linarith only[d3x0,wax0]
       ·linarith only[d3x0,wax0]
       ·linarith only[d3x0,wax0]
       ·linarith only[d3x0,wax0]
       ·linarith only[d3x0,wax0]
       ·linarith only[d0x1,cm,high.eq,ie,bone,g0x0,h.bi,lm,d1x1,high.w2,d0x0,av,wax1,wax2,d2x2,d3x2,h.q.hv.1,wax0]
       ·linarith only[wax0,d3x0]
      ·linarith only[wax0,d2x0]
    ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
     ·linarith only[d1x0,wax0]
     ·linarith only[d1x0,wax0]
     ·linarith only[d1x0,wax0]
     ·linarith only[d1x0,wax0]
     ·linarith only[d1x0,wax0]
     ·linarith only[d1x0,wax0]
     ·rcases extraJ with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2,_⟩|⟨d2x0,d2x1⟩
      ·linarith only[d2x0,wax0]
      ·linarith only[d2x0,wax0]
      ·linarith only[d2x0,wax0]
      ·linarith only[d2x0,wax0]
      ·linarith only[d2x0,wax0]
      ·linarith only[d2x0,wax0]
      ·rcases splitGap53 h.q.hp (by decide) (42) with d3x0|d3x0
       ·rcases step53 p (373) with d4x0|d4x0
        ·linarith only[d0x3,h.q.hv.1,h.q.hv.2,d0x1,d4x0,high.eq,g0x0,h.q.he.2,d3x0,wax0]
        ·linarith only[av,d0x2,d3x0,h.q.ha,high.eq,h.q.hc,h.bi,hg,d4x0,h.q.hv.2,d0x0,h.q.hv.1,wax1,wax2,d1x2,d2x2,bzero,wax0]
       ·linarith only[d0x3,high.eq,h.q.hi,d0x2,ie,g0x0,h.bi,d0x1,cm,d0x0,ut,wax1,wax2,d1x2,d3x0,d2x2,bzero,wax0]
      ·linarith only[wax0,d2x0]
     ·linarith only[wax0,d1x0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases extra with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2,_⟩|⟨d2x0,d2x1⟩
      ·linarith only[d2x0,wax0]
      ·linarith only[d2x0,wax0]
      ·linarith only[d2x0,wax0]
      ·linarith only[d2x0,wax0]
      ·linarith only[d2x0,wax0]
      ·linarith only[d2x0,wax0]
      ·rcases extraJ with ⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2,_⟩|⟨d3x0,d3x1⟩
       ·linarith only[d3x0,wax0]
       ·linarith only[d3x0,wax0]
       ·linarith only[d3x0,wax0]
       ·linarith only[d3x0,wax0]
       ·linarith only[d3x0,wax0]
       ·linarith only[d3x0,wax0]
       ·linarith only[d0x3,cm,h.q.ha,lm,g0x0,h.bi,h.q.he.2,d0x1,d1x0,d0x0,ut,wax1,wax2,d2x2,high.eq,d3x2,bzero,wax0]
       ·linarith only[wax0,d3x0]
      ·linarith only[wax0,d2x0]
     ·linarith only[h.q.hi,d0x2,high.w2,h.q.he.2,d1x0,d1x1]
    ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
     ·linarith only[d1x0,wax0]
     ·linarith only[d1x0,wax0]
     ·linarith only[d1x0,wax0]
     ·linarith only[d1x0,wax0]
     ·linarith only[d1x0,wax0]
     ·linarith only[d1x0,wax0]
     ·rcases extraJ with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2,_⟩|⟨d2x0,d2x1⟩
      ·linarith only[d2x0,wax0]
      ·linarith only[d2x0,wax0]
      ·linarith only[d2x0,wax0]
      ·linarith only[d2x0,wax0]
      ·linarith only[d2x0,wax0]
      ·linarith only[d2x0,wax0]
      ·linarith only[d0x3,h.q.hv.1,cm,high.eq,lm,d0x1,g0x0,h.bi,h.q.he.1,d0x0,ut,wax1,wax2,d1x2,ie,d2x2,bzero,wax0]
      ·linarith only[wax0,d2x0]
     ·linarith only[wax0,d1x0]
    ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
     ·linarith only[d1x0,wax0]
     ·linarith only[d1x0,wax0]
     ·linarith only[d1x0,wax0]
     ·linarith only[d1x0,wax0]
     ·linarith only[d1x0,wax0]
     ·linarith only[d1x0,wax0]
     ·rcases extraJ with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2,_⟩|⟨d2x0,d2x1⟩
      ·linarith only[d2x0,wax0]
      ·linarith only[d2x0,wax0]
      ·linarith only[d2x0,wax0]
      ·linarith only[d2x0,wax0]
      ·linarith only[d2x0,wax0]
      ·linarith only[d2x0,wax0]
      ·linarith only[d0x3,h.q.he.1,h.q.hv.1,d0x1,high.eq,g0x0,h.bi,cm,lm,d0x0,ut,wax1,wax2,d1x2,ie,d2x2,bzero,wax0]
      ·linarith only[wax0,d2x0]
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
       ·rcases extraJ with ⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2,_⟩|⟨d3x0,d3x1⟩
        ·linarith only[d3x0,wax0]
        ·linarith only[d3x0,wax0]
        ·linarith only[d3x0,wax0]
        ·linarith only[d3x0,wax0]
        ·linarith only[d3x0,wax0]
        ·linarith only[d3x0,wax0]
        ·linarith only[d3x0,wax0]
        ·linarith only[d0x1,cm,high.eq,ie,bone,g0x0,h.bi,lm,d1x1,high.w2,d0x0,av,h.q.hL,y7,d2x1,d3x1,h.q.hv.1,wax0]
     ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
      ·linarith only[d1x0,wax0]
      ·linarith only[d1x0,wax0]
      ·linarith only[d1x0,wax0]
      ·linarith only[d1x0,wax0]
      ·linarith only[d1x0,wax0]
      ·linarith only[d1x0,wax0]
      ·linarith only[d1x0,wax0]
      ·rcases extraJ with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2,_⟩|⟨d2x0,d2x1⟩
       ·linarith only[d2x0,wax0]
       ·linarith only[d2x0,wax0]
       ·linarith only[d2x0,wax0]
       ·linarith only[d2x0,wax0]
       ·linarith only[d2x0,wax0]
       ·linarith only[d2x0,wax0]
       ·linarith only[d2x0,wax0]
       ·linarith only[d0x3,high.eq,h.q.hv.1,d0x1,lm,h.q.he.1,g0x0,h.bi,cm,d0x0,ut,h.q.hL,y7,d1x1,high.w2,d2x1,bzero,wax0]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases extra with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2,_⟩|⟨d2x0,d2x1⟩
       ·linarith only[d2x0,wax0]
       ·linarith only[d2x0,wax0]
       ·linarith only[d2x0,wax0]
       ·linarith only[d2x0,wax0]
       ·linarith only[d2x0,wax0]
       ·linarith only[d2x0,wax0]
       ·linarith only[d2x0,wax0]
       ·rcases extraJ with ⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2,_⟩|⟨d3x0,d3x1⟩
        ·linarith only[d3x0,wax0]
        ·linarith only[d3x0,wax0]
        ·linarith only[d3x0,wax0]
        ·linarith only[d3x0,wax0]
        ·linarith only[d3x0,wax0]
        ·linarith only[d3x0,wax0]
        ·linarith only[d3x0,wax0]
        ·linarith only[d0x3,cm,h.q.ha,lm,g0x0,h.bi,h.q.he.2,d0x1,d1x0,d0x0,ut,h.q.hL,y7,d2x1,high.eq,d3x1,bzero,wax0]
      ·linarith only[h.q.hi,d0x2,high.w2,h.q.he.2,d1x0,d1x1]
     ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
      ·linarith only[d1x0,wax0]
      ·linarith only[d1x0,wax0]
      ·linarith only[d1x0,wax0]
      ·linarith only[d1x0,wax0]
      ·linarith only[d1x0,wax0]
      ·linarith only[d1x0,wax0]
      ·linarith only[d1x0,wax0]
      ·rcases extraJ with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2,_⟩|⟨d2x0,d2x1⟩
       ·linarith only[d2x0,wax0]
       ·linarith only[d2x0,wax0]
       ·linarith only[d2x0,wax0]
       ·linarith only[d2x0,wax0]
       ·linarith only[d2x0,wax0]
       ·linarith only[d2x0,wax0]
       ·linarith only[d2x0,wax0]
       ·linarith only[d0x3,h.q.hv.1,h.q.he.1,high.eq,lm,g0x0,h.bi,d0x1,cm,d0x0,ut,h.q.hL,y7,d1x1,ie,d2x1,bzero,wax0]
     ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
      ·linarith only[d1x0,wax0]
      ·linarith only[d1x0,wax0]
      ·linarith only[d1x0,wax0]
      ·linarith only[d1x0,wax0]
      ·linarith only[d1x0,wax0]
      ·linarith only[d1x0,wax0]
      ·linarith only[d1x0,wax0]
      ·rcases extraJ with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2,_⟩|⟨d2x0,d2x1⟩
       ·linarith only[d2x0,wax0]
       ·linarith only[d2x0,wax0]
       ·linarith only[d2x0,wax0]
       ·linarith only[d2x0,wax0]
       ·linarith only[d2x0,wax0]
       ·linarith only[d2x0,wax0]
       ·linarith only[d2x0,wax0]
       ·linarith only[d0x3,h.q.hv.1,cm,d0x1,h.q.he.1,g0x0,h.bi,high.eq,lm,d0x0,ut,h.q.hL,y7,d1x1,ie,d2x1,bzero,wax0]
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
       ·rcases extraJ with ⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2,_⟩|⟨d3x0,d3x1⟩
        ·linarith only[d3x0,ge8]
        ·linarith only[d3x0,ge8]
        ·linarith only[d3x0,ge8]
        ·linarith only[d3x0,ge8]
        ·linarith only[d3x0,ge8]
        ·linarith only[d3x0,ge8]
        ·linarith only[d3x0,ge8]
        ·linarith only[d0x1,cm,d0x0,ie,high.eq,g0x0,h.bi,bone,d1x1,high.w2,lm,av,h.q.hL,wax1,d2x1,d3x1,h.q.hv.1,ge8]
     ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
      ·linarith only[d1x0,ge8]
      ·linarith only[d1x0,ge8]
      ·linarith only[d1x0,ge8]
      ·linarith only[d1x0,ge8]
      ·linarith only[d1x0,ge8]
      ·linarith only[d1x0,ge8]
      ·linarith only[d1x0,ge8]
      ·rcases extraJ with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2,_⟩|⟨d2x0,d2x1⟩
       ·linarith only[d2x0,ge8]
       ·linarith only[d2x0,ge8]
       ·linarith only[d2x0,ge8]
       ·linarith only[d2x0,ge8]
       ·linarith only[d2x0,ge8]
       ·linarith only[d2x0,ge8]
       ·linarith only[d2x0,ge8]
       ·linarith only[d0x3,high.eq,high.w2,d0x1,lm,h.q.he.1,g0x0,h.bi,cm,h.q.hv.1,d0x0,ut,h.q.hL,wax1,d1x1,d2x1,bzero,ge8]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases extra with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2,_⟩|⟨d2x0,d2x1⟩
       ·linarith only[d2x0,ge8]
       ·linarith only[d2x0,ge8]
       ·linarith only[d2x0,ge8]
       ·linarith only[d2x0,ge8]
       ·linarith only[d2x0,ge8]
       ·linarith only[d2x0,ge8]
       ·linarith only[d2x0,ge8]
       ·rcases extraJ with ⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2,_⟩|⟨d3x0,d3x1⟩
        ·linarith only[d3x0,ge8]
        ·linarith only[d3x0,ge8]
        ·linarith only[d3x0,ge8]
        ·linarith only[d3x0,ge8]
        ·linarith only[d3x0,ge8]
        ·linarith only[d3x0,ge8]
        ·linarith only[d3x0,ge8]
        ·linarith only[d0x3,h.q.he.2,cm,h.q.ha,g0x0,h.bi,lm,d0x1,d1x0,d0x0,ut,h.q.hL,wax1,d2x1,high.eq,d3x1,bzero,ge8]
      ·linarith only[high.w2,d0x2,h.q.hi,h.q.he.2,d1x0,d1x1]
     ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
      ·linarith only[d1x0,ge8]
      ·linarith only[d1x0,ge8]
      ·linarith only[d1x0,ge8]
      ·linarith only[d1x0,ge8]
      ·linarith only[d1x0,ge8]
      ·linarith only[d1x0,ge8]
      ·linarith only[d1x0,ge8]
      ·rcases extraJ with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2,_⟩|⟨d2x0,d2x1⟩
       ·linarith only[d2x0,ge8]
       ·linarith only[d2x0,ge8]
       ·linarith only[d2x0,ge8]
       ·linarith only[d2x0,ge8]
       ·linarith only[d2x0,ge8]
       ·linarith only[d2x0,ge8]
       ·linarith only[d2x0,ge8]
       ·linarith only[d0x3,lm,h.q.he.1,high.eq,d0x1,g0x0,h.bi,h.q.hv.1,cm,d0x0,ut,h.q.hL,wax1,d1x1,ie,d2x1,bzero,ge8]
     ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
      ·linarith only[d1x0,ge8]
      ·linarith only[d1x0,ge8]
      ·linarith only[d1x0,ge8]
      ·linarith only[d1x0,ge8]
      ·linarith only[d1x0,ge8]
      ·linarith only[d1x0,ge8]
      ·linarith only[d1x0,ge8]
      ·rcases extraJ with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2,_⟩|⟨d2x0,d2x1⟩
       ·linarith only[d2x0,ge8]
       ·linarith only[d2x0,ge8]
       ·linarith only[d2x0,ge8]
       ·linarith only[d2x0,ge8]
       ·linarith only[d2x0,ge8]
       ·linarith only[d2x0,ge8]
       ·linarith only[d2x0,ge8]
       ·linarith only[d0x3,h.q.hv.1,cm,d0x1,h.q.he.1,g0x0,h.bi,high.eq,lm,d0x0,ut,h.q.hL,wax1,d1x1,ie,d2x1,bzero,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[av,high.eq,la,g0x1,h.q.hi,d0x0,h.b0,h.q.he.1,h.so,h.pay.pos,bone,h.q.hv.1,h.q.hL,y,y2,y3,bzero,g0x0]
   ·linarith only[h.so,h.q.hi,av,g0x1,high.eq,la,h.b0,h.pay.pos,g0x0,h.q.he.1,bone,h.q.hv.1,d0x1,y,y2,y3,bzero,d0x0]
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·linarith only[d1x1,g0x1,h.q.hv.1,d1x0,h.q.he.2,lm,high.w2,h.bi,ie,g0x0,bone,av,h.q.hL,y,y2,y3,high.eq,d0x0]
    ·linarith only[d1x3,h.q.he.1,h.q.hv.1,g0x1,lm,high.eq,d1x1,h.bi,g0x0,d1x0,ut,h.q.hL,y,y2,high.w2,y3,bzero,d0x0]
    ·linarith only[d1x3,g0x1,g0x0,high.w5,high.w2,h.q.hv.2,h.bi,h.q.he.2,ut,uv,d1x0,h.q.hL,y,y2,high.eq,y3,bzero,d0x0]
    ·linarith only[d1x3,lm,h.q.hv.1,high.eq,d1x1,g0x0,h.bi,g0x1,ie,h.q.he.1,d1x0,ut,h.q.hL,y,y2,y3,bzero,d0x0]
    ·linarith only[d1x3,g0x1,h.q.he.1,d1x1,ie,high.eq,g0x0,h.bi,h.q.hv.1,lm,d1x0,ut,h.q.hL,y,y2,y3,bzero,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[av,g0x1,la,d0x0,h.q.hi,high.eq,h.b0,h.q.he.1,h.so,h.pay.pos,bone,h.q.hv.1,h.q.hL,y,y2,y3,bzero,g0x0]
   ·linarith only[h.pay.pos,g0x1,h.q.hi,av,la,high.eq,h.q.hv.1,h.b0,h.q.he.1,g0x0,bone,h.so,d0x1,y,y2,y3,bzero,d0x0]
   ·linarith only[d0x0,g0x0,h.q.he.2,lm,ie,high.eq,h.pay.floor,h.bi,h.q.hv.1,cm,high.w2,av,bone,h.q.hL,y,y2,y3,bzero]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,high.eq,h.q.he.1,high.w2,g0x1,lm,h.bi,h.q.hi,h.so,h.pay.pos,bone,un,h.q.hL,y,y2,y3,bzero,g0x0]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
