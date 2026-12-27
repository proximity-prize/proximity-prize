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
theorem G256Solo73x125a0n0:Rules53 .g 256 ⟨615407334101410982655693035520,615407334101410982655693035520,-1018536755694036415753963545600,271170907690022412608420184072,467989777792644424963418173944,-739160685482666837571838358016,-177881106282646314142259892216,0,483417301470452965487436526556,1478321370965333675143676716032,5366300649314266319516547072,7987769357312614808935549952,-250858883624396042863132292334,0,23708667917746600846433715252,1005145856438149363665035781,17000974931566132376266924887⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·linarith only[z0x0,re,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,h.pay.pole.1,h.q.hv.1,z0x1,z0x2,z0x3]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.so,hz.hw,h.q.he.1,az,d0x0,h.b0,h.q.hv.1,h.q.hv.2,z0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[d0x0,d1x0]
    ·linarith only[h.pay.floor,re,h.q.hr,h.q.hv.2,ezr,h.q.hc,erz,d1x1,h.q.hv.1,av,h.q.hL,h.q.hX,z0x1,z0x0]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·linarith only[d1x0,d2x0]
     ·linarith only[d0x0,h.q.he.1,h.q.hv.2,av,h.q.hc,d2x1,erz,ezr,h.q.hr,h.q.hL,h.q.hX,z0x1,h.q.hv.1,z0x0]
    ·linarith only[d0x0,h.limit,ez,ezr,h.q.hv.2,h.q.hc,d1x1,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,h.q.hi,z0x0]
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·linarith only[d2x0,d1x0]
     ·linarith only[d2x0,d1x1]
     ·linarith only[d1x3,ezr,h.q.hv.1,erz,h.q.hc,hz.hw,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,d2x0,z0x0]
     ·linarith only[d2x0,erz,h.limit,h.q.hc,hz.hw,h.q.hv.2,h.q.hv.1,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.q.hr,z0x0]
     ·linarith only[d2x0,erz,h.q.hv.1,h.q.hc,h.pay.pole.1,h.limit,d2x1,ezr,un,h.q.hL,h.q.hX,z0x1,h.q.he.1,z0x0]
     ·linarith only[d2x0,h.pay.pole.1,h.q.hv.1,ezr,d1x2,h.q.hc,erz,h.q.he.1,un,h.q.hL,h.q.hX,z0x1,h.q.hv.2,z0x0]
     ·linarith only[d2x0,h.q.hv.2,h.limit,erz,h.pay.pole.1,h.q.hc,h.q.he.1,ezr,un,h.q.hL,h.q.hX,z0x1,h.q.hv.1,z0x0]
     ·linarith only[d2x0,h.q.hv.2,ezr,h.limit,h.pay.pole.1,h.q.hc,h.q.he.1,erz,un,h.q.hL,h.q.hX,z0x1,h.q.hv.1,z0x0]
    ·rcases h.zero66 with d2x0|d2x0|d2x0|d2x0
     ·linarith only[d2x0,d1x0]
     ·linarith only[d1x1,d2x0]
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d3x0,d1x0]
      ·linarith only[d1x1,d3x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d1x0,d4x0]
       ·linarith only[d1x1,d4x0]
       ·linarith only[h.q.hr,h.q.hv.1,erz,h.q.hc,ezr,d3x0,h.pay.pole.1,h.q.he.1,h.q.hL,h.q.hX,z0x1,d4x0,z0x0]
       ·linarith only[d4x0,erz,ez,h.limit,h.q.hc,h.q.he.1,d1x0,h.q.hv.1,ut,h.q.hL,h.q.hX,z0x1,h.q.hr,z0x0]
       ·linarith only[d4x0,erz,d4x1,h.pay.pole.1,h.q.hc,h.q.he.1,h.limit,ezr,un,h.q.hL,h.q.hX,z0x1,h.q.hv.1,z0x0]
       ·linarith only[d4x0,h.pay.pole.1,h.q.hv.1,d1x3,ezr,h.q.hc,erz,h.q.hr,re,h.q.hL,h.q.hX,z0x1,z0x0]
       ·linarith only[d4x0,h.q.he.1,ez,h.limit,h.q.hc,erz,h.pay.pole.1,ezr,un,h.q.hL,h.q.hX,z0x1,h.q.hv.1,z0x0]
       ·linarith only[d4x0,h.q.he.1,h.limit,h.q.hv.2,h.q.hc,h.q.hv.1,erz,ezr,un,h.q.hL,h.q.hX,z0x1,h.pay.pole.1,z0x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d4x0,d1x0]
       ·linarith only[d1x1,d4x0]
       ·linarith only[d3x1,re,h.q.hr,h.q.hc,ezr,erz,h.pay.pole.1,h.q.hv.1,h.q.hL,h.q.hX,z0x1,d4x0,z0x0]
       ·linarith only[d4x0,h.q.hv.2,ut,h.q.hr,h.limit,h.q.hc,d1x0,erz,h.q.he.1,h.q.hL,h.q.hX,z0x1,h.q.hv.1,z0x0]
       ·linarith only[h.limit,d4x1,d1x0,h.q.hr,h.q.hc,re,erz,h.q.hv.1,ut,h.q.hL,h.q.hX,z0x1,ez,z0x0]
       ·linarith only[d4x0,re,d1x3,h.q.hc,d1x0,erz,ezr,ut,h.q.hL,h.q.hX,z0x1,h.q.hr,z0x0]
       ·linarith only[d4x0,h.q.hv.2,h.q.hr,erz,h.q.hc,h.q.hv.1,h.limit,h.pay.pole.1,ezr,re,h.q.hL,h.q.hX,z0x1,z0x0]
       ·linarith only[d4x0,erz,h.limit,re,h.q.hc,d1x0,h.q.hv.2,h.q.hv.1,ut,h.q.hL,h.q.hX,z0x1,h.q.hr,z0x0]
      ·linarith only[d1x3,d3x0,re,h.q.hc,d1x0,erz,ezr,ut,h.q.hL,h.q.hX,z0x1,h.q.hr,z0x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d4x0,d1x0]
       ·linarith only[d1x1,d4x0]
       ·linarith only[d3x0,h.q.hr,re,erz,h.q.hc,ezr,d1x3,h.pay.pole.1,h.q.hv.1,h.q.hL,h.q.hX,z0x1,d4x0,z0x0]
       ·linarith only[h.q.hv.2,h.q.he.1,h.q.hv.1,h.q.hr,erz,h.q.hc,d4x0,h.limit,ut,h.q.hL,h.q.hX,z0x1,d1x0,z0x0]
       ·linarith only[erz,re,d1x0,ez,h.q.hc,h.limit,d4x1,h.q.hv.1,ut,h.q.hL,h.q.hX,z0x1,h.q.hr,z0x0]
       ·linarith only[ezr,h.q.hv.1,d1x3,h.q.hc,erz,d4x0,h.pay.pole.1,h.q.hr,re,h.q.hL,h.q.hX,z0x1,z0x0]
       ·linarith only[d4x0,erz,h.q.hv.2,h.q.hc,h.q.hv.1,h.limit,h.pay.pole.1,ezr,re,h.q.hL,h.q.hX,z0x1,h.q.hr,z0x0]
       ·linarith only[d4x0,erz,h.limit,re,h.q.hc,d1x0,h.q.hv.2,h.q.hv.1,ut,h.q.hL,h.q.hX,z0x1,h.q.hr,z0x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d4x0,d1x0]
       ·linarith only[d1x1,d4x0]
       ·linarith only[d3x0,h.q.hr,d1x3,re,h.q.hc,ezr,erz,h.pay.pole.1,h.q.hv.1,h.q.hL,h.q.hX,z0x1,d4x0,z0x0]
       ·linarith only[h.q.hr,h.q.hv.2,h.q.he.1,h.limit,erz,h.q.hc,d4x0,h.q.hv.1,ut,h.q.hL,h.q.hX,z0x1,d1x0,z0x0]
       ·linarith only[h.q.hv.1,erz,ez,h.q.hc,h.pay.pole.1,h.q.he.1,ezr,d4x1,un,h.q.hL,h.q.hX,z0x1,h.limit,z0x0]
       ·linarith only[erz,d4x0,d1x3,ezr,re,h.q.hc,h.q.hr,d1x0,ut,h.q.hL,h.q.hX,z0x1,z0x0]
       ·linarith only[h.q.hv.1,erz,ezr,ez,h.q.hc,h.pay.pole.1,h.q.he.1,d4x0,un,h.q.hL,h.q.hX,z0x1,h.limit,z0x0]
       ·linarith only[d4x0,erz,h.limit,re,h.q.hc,d1x0,h.q.hv.2,h.q.hv.1,ut,h.q.hL,h.q.hX,z0x1,h.q.hr,z0x0]
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d3x0,d1x0]
      ·linarith only[d1x1,d3x0]
      ·linarith only[h.q.hi,erz,h.q.hr,h.q.hv.1,d1x2,h.q.hc,d2x0,d3x0,d1x0,ut,h.q.hL,h.q.hX,z0x1,z0x0]
      ·linarith only[h.pay.pole.1,d3x1,d2x0,h.q.hv.1,h.q.hr,h.q.hc,ezr,re,h.q.hL,h.q.hX,z0x1,erz,z0x0]
      ·linarith only[d1x3,d3x0,h.q.hv.1,h.q.hc,h.pay.pole.1,h.q.he.1,ezr,re,h.q.hL,h.q.hX,z0x1,erz,z0x0]
      ·linarith only[d3x0,d2x0,ezr,h.q.hv.1,h.q.hc,d1x3,h.q.he.1,h.pay.pole.1,re,h.q.hL,h.q.hX,z0x1,erz,z0x0]
      ·linarith only[d3x0,d2x0,h.pay.pole.1,d1x2,h.q.hv.1,h.q.hc,h.q.hr,ezr,re,h.q.hL,h.q.hX,z0x1,erz,z0x0]
    ·linarith only[d1x3,d1x0,ez,re,erz,h.q.hc,d1x2,h.q.hv.1,h.q.he.1,ut,h.q.hL,h.q.hX,z0x1,z0x0]
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·linarith only[d2x0,d1x0]
     ·linarith only[d2x0,d1x1]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d3x0,d1x0]
      ·linarith only[d3x0,d1x1]
      ·linarith only[h.q.hr,h.q.hv.1,ezr,h.q.hc,hz.hw,d2x0,erz,ut,h.q.hL,h.q.hX,z0x1,d3x0,z0x0]
      ·linarith only[h.limit,d3x0,ez,erz,h.q.hc,h.q.hv.1,h.q.hr,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.q.he.1,z0x0]
      ·linarith only[ezr,d3x1,h.limit,h.q.hv.1,h.q.hc,erz,h.q.he.1,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,h.q.hv.2,z0x0]
      ·linarith only[d1x3,d3x0,h.q.he.1,h.q.hv.2,h.pay.pole.1,h.q.hc,h.q.hv.1,ezr,re,h.q.hL,h.q.hX,z0x1,erz,z0x0]
      ·linarith only[d3x0,h.q.hv.1,ez,h.limit,erz,h.q.hc,h.q.he.1,ezr,re,h.q.hL,h.q.hX,z0x1,h.pay.pole.1,z0x0]
      ·linarith only[d3x0,h.q.hv.1,ez,h.limit,erz,h.q.hc,h.q.he.1,ezr,re,h.q.hL,h.q.hX,z0x1,h.pay.pole.1,z0x0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d3x0,d1x0]
      ·linarith only[d1x1,d3x0]
      ·linarith only[d2x1,erz,re,h.q.hc,h.q.hr,ezr,h.pay.pole.1,h.q.hv.1,h.q.hL,h.q.hX,z0x1,d3x0,z0x0]
      ·linarith only[h.q.hv.2,ezr,erz,h.limit,h.q.he.1,h.q.hc,ut,d3x0,h.q.hr,h.q.hv.1,h.q.hL,h.q.hX,z0x1,z0x0]
      ·linarith only[d3x1,erz,h.limit,re,h.q.hc,h.q.hr,ezr,h.pay.pole.1,h.q.hv.1,h.q.hL,h.q.hX,z0x1,h.q.hv.2,z0x0]
      ·linarith only[d1x3,d3x0,h.q.hv.1,h.q.hr,h.q.hc,erz,h.q.hv.2,d1x0,ut,h.q.hL,h.q.hX,z0x1,re,z0x0]
      ·linarith only[ezr,h.limit,h.q.hv.1,erz,h.q.he.1,h.q.hc,h.q.hv.2,d3x0,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,z0x0]
      ·linarith only[d3x0,h.limit,h.q.hr,h.q.hv.1,h.q.hc,erz,h.q.hv.2,d1x0,ut,h.q.hL,h.q.hX,z0x1,re,z0x0]
     ·linarith only[d1x3,d2x0,h.q.hv.1,h.q.hv.2,h.q.hc,erz,h.q.hr,re,d1x0,ut,h.q.hL,h.q.hX,z0x1,z0x0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d3x0,d1x0]
      ·linarith only[d1x1,d3x0]
      ·linarith only[d2x0,h.q.hr,re,erz,h.q.hc,ezr,d1x3,h.pay.pole.1,h.q.hv.1,h.q.hL,h.q.hX,z0x1,d3x0,z0x0]
      ·linarith only[h.q.hr,h.q.hv.2,h.q.he.1,h.limit,erz,h.q.hc,d3x0,h.q.hv.1,ut,h.q.hL,h.q.hX,z0x1,d1x0,z0x0]
      ·linarith only[ezr,h.limit,erz,d3x1,re,h.q.hc,h.q.hr,h.pay.pole.1,h.q.hv.1,h.q.hL,h.q.hX,z0x1,h.q.hv.2,z0x0]
      ·linarith only[h.q.hr,re,d3x0,h.q.hv.1,h.q.hc,erz,d1x3,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.q.hv.2,z0x0]
      ·linarith only[d3x0,h.q.hv.2,h.q.hv.1,h.q.hr,h.q.hc,erz,h.limit,re,d1x0,ut,h.q.hL,h.q.hX,z0x1,z0x0]
      ·linarith only[d3x0,h.q.hv.2,h.limit,h.q.hv.1,h.q.hc,erz,h.q.hr,re,d1x0,ut,h.q.hL,h.q.hX,z0x1,z0x0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d3x0,d1x0]
      ·linarith only[d3x0,d1x1]
      ·linarith only[d2x0,h.q.hr,re,ezr,h.q.hc,d1x3,erz,h.pay.pole.1,h.q.hv.1,h.q.hL,h.q.hX,z0x1,d3x0,z0x0]
      ·linarith only[h.q.hr,h.q.hv.2,h.q.he.1,h.limit,erz,h.q.hc,d3x0,h.q.hv.1,ut,h.q.hL,h.q.hX,z0x1,d1x0,z0x0]
      ·linarith only[h.q.he.1,re,ez,h.q.hv.1,h.q.hc,erz,d3x1,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.limit,z0x0]
      ·linarith only[ezr,d3x0,h.q.he.1,h.q.hv.1,h.q.hc,d1x3,h.q.hv.2,h.q.hr,ut,h.q.hL,h.q.hX,z0x1,erz,z0x0]
      ·linarith only[erz,h.q.he.1,h.q.hv.1,d3x0,h.q.hc,h.limit,h.q.hv.2,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,ezr,z0x0]
      ·linarith only[d3x0,h.q.hv.2,h.limit,h.q.hv.1,h.q.hc,erz,h.q.hr,re,d1x0,ut,h.q.hL,h.q.hX,z0x1,z0x0]
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·linarith only[d2x0,d1x0]
     ·linarith only[d2x0,d1x1]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d3x0,d1x0]
      ·linarith only[d3x0,d1x1]
      ·linarith only[h.q.hr,h.q.hv.1,ezr,h.q.hc,hz.hw,d2x0,ut,erz,h.q.hL,h.q.hX,z0x1,d3x0,z0x0]
      ·linarith only[h.limit,d3x0,ez,erz,h.q.hc,h.q.hv.1,h.q.hr,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.q.he.1,z0x0]
      ·linarith only[h.q.hv.2,d3x1,h.limit,h.q.hc,h.q.hv.1,h.q.he.1,ezr,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,erz,z0x0]
      ·linarith only[d1x3,d3x0,ez,erz,h.q.hv.1,h.q.hc,h.q.he.1,h.pay.pole.1,re,h.q.hL,h.q.hX,z0x1,ezr,z0x0]
      ·linarith only[d3x0,h.q.hv.1,h.limit,h.pay.pole.1,h.q.hc,ez,h.q.he.1,ezr,re,h.q.hL,h.q.hX,z0x1,erz,z0x0]
      ·linarith only[d3x0,h.q.hv.1,ez,h.limit,h.pay.pole.1,h.q.hc,h.q.he.1,ezr,re,h.q.hL,h.q.hX,z0x1,erz,z0x0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d3x0,d1x0]
      ·linarith only[d1x1,d3x0]
      ·linarith only[d2x1,re,h.q.hr,h.q.hc,ezr,erz,h.pay.pole.1,h.q.hv.1,h.q.hL,h.q.hX,z0x1,d3x0,z0x0]
      ·linarith only[h.limit,h.q.hv.2,h.q.hr,ut,h.q.hc,h.q.hv.1,d3x0,d1x0,erz,h.q.hL,h.q.hX,z0x1,hz.hw,z0x0]
      ·linarith only[d3x1,re,h.limit,h.q.hr,h.q.hc,ezr,erz,h.pay.pole.1,h.q.hv.1,h.q.hL,h.q.hX,z0x1,h.q.hv.2,z0x0]
      ·linarith only[d1x3,h.q.hv.1,h.q.hr,h.q.hc,erz,h.q.hv.2,d3x0,d1x0,ut,h.q.hL,h.q.hX,z0x1,re,z0x0]
      ·linarith only[h.q.hv.1,erz,re,h.q.hr,h.q.hc,ez,h.limit,d3x0,d1x0,ut,h.q.hL,h.q.hX,z0x1,z0x0]
      ·linarith only[d3x0,erz,h.q.hv.1,h.q.hr,h.q.hc,h.limit,h.q.hv.2,d1x0,ut,h.q.hL,h.q.hX,z0x1,re,z0x0]
     ·linarith only[d1x3,d2x0,re,h.q.hv.2,h.q.hc,erz,h.q.hr,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.q.hv.1,z0x0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d3x0,d1x0]
      ·linarith only[d1x1,d3x0]
      ·linarith only[d2x0,erz,re,h.q.hr,h.q.hc,ezr,d1x3,h.pay.pole.1,h.q.hv.1,h.q.hL,h.q.hX,z0x1,d3x0,z0x0]
      ·linarith only[h.q.hr,h.q.hv.2,h.limit,d1x0,h.q.hc,h.q.he.1,d3x0,h.q.hv.1,ut,h.q.hL,h.q.hX,z0x1,erz,z0x0]
      ·linarith only[erz,d3x1,re,h.limit,h.q.hr,h.q.hc,ezr,h.pay.pole.1,h.q.hv.1,h.q.hL,h.q.hX,z0x1,h.q.hv.2,z0x0]
      ·linarith only[h.q.hv.2,d3x0,re,h.q.hr,erz,h.q.hc,d1x3,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.q.hv.1,z0x0]
      ·linarith only[d3x0,h.q.hr,re,h.q.hv.2,h.q.hc,erz,h.limit,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.q.hv.1,z0x0]
      ·linarith only[d3x0,erz,re,h.q.hr,h.q.hc,h.limit,h.q.hv.2,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.q.hv.1,z0x0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d3x0,d1x0]
      ·linarith only[d3x0,d1x1]
      ·linarith only[d2x0,ezr,re,h.q.hr,h.q.hc,d1x3,erz,h.pay.pole.1,h.q.hv.1,h.q.hL,h.q.hX,z0x1,d3x0,z0x0]
      ·linarith only[h.q.hr,h.q.hv.2,h.q.he.1,h.limit,h.q.hc,erz,d3x0,h.q.hv.1,ut,h.q.hL,h.q.hX,z0x1,d1x0,z0x0]
      ·linarith only[h.q.he.1,h.q.hv.1,re,ez,h.q.hc,h.limit,d3x1,d1x0,ut,h.q.hL,h.q.hX,z0x1,erz,z0x0]
      ·linarith only[h.q.hv.2,erz,re,d3x0,h.q.hc,d1x3,h.q.hr,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.q.hv.1,z0x0]
      ·linarith only[h.q.he.1,erz,d3x0,ez,h.q.hc,h.limit,h.q.hv.1,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,ezr,z0x0]
      ·linarith only[d3x0,erz,h.q.hv.1,h.q.hv.2,h.q.hc,h.limit,h.q.hr,d1x0,ut,h.q.hL,h.q.hX,z0x1,re,z0x0]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.so,hz.hw,az,d0x0,h.b0,h.q.hv.1,h.q.hv.2,h.q.he.1,z0x0]
   ·linarith only[d0x1,h.q.ha,h.q.hv.1,re,h.q.hr,h.q.hc,erz,h.q.hv.2,h.pay.floor,ezr,h.q.hL,h.q.hX,z0x1,z0x0]
   ·linarith only[d0x0,h.q.hr,ez,az,hz.hw,h.q.hc,erz,h.q.hv.1,ut,h.q.hL,h.q.hX,z0x1,ezr,z0x0]
  ·linarith only[rb,hz.hw,h.q.hr,az,h.pay.floor,h.q.hc,erz,h.q.hv.1,ezr,h.q.hL,h.q.hX,z0x1,ez,z0x0]
  ·linarith only[h.q.he.2,ez,kwz,h.q.hc,h.q.hi,uk,h.pay.pos,ut,h.q.hL,h.q.hX,z0x1,kz,z0x0]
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
    ·rcases splitGap53 h.q.hp (by decide) (255) with d2x0|d2x0
     ·linarith only[d0x0,d1x0,h.q.hv.1,h.pay.floor,d2x0,h.q.hc,av,h.q.hv.2,lf,h.q.hK,ut,h.q.hL,h.q.hX,z0x1,hg]
     ·rcases splitMultiple53 hb0 (by decide) (-49) with d3x0|d3x0
      ·linarith only[cm,d2x0,uk,h.q.hK,ie,h.q.hc,h.q.hi,lf,uv,d0x0,h.q.hL,h.q.hX,z0x1,d3x0]
      ·linarith only[av,cm,d0x0,ie,h.q.hc,h.pay.floor,h.q.hi,d3x0,h.q.hK,ut,h.q.hL,h.q.hX,z0x1,d2x0]
    ·linarith only[z0x0,d1x0,ie,h.so,h.q.ha,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.pay.pos,av,ut,h.q.hL,h.q.hX,z0x1,hg]
   ·rcases hf with d1x0|d1x0
    ·linarith only[ie,d1x0,d0x2,h.q.hK,d0x1,h.pay.floor,h.q.hc,h.q.he.1,h.pay.pos,h.q.ha,h.q.hL,h.q.hX,z0x1,uk,hg]
    ·linarith only[h.q.he.1,d1x0,h.so,z0x0,h.q.hv.1,d0x0,h.q.hc,h.b0,av,ie,h.pay.pos,un,h.q.hL,h.q.hX,z0x1,hg]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.so,z0x0,h.q.hi,h.q.hc,h.b0,ie,d0x0,h.pay.pos,h.q.he.1,ut,h.q.hL,h.q.hX,z0x1,um,hg]
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·rcases step53 r (281) with d2x0|d2x0
     ·linarith only[h.q.hv.1,z0x0,ie,h.so,h.q.ha,h.q.hc,h.b0,av,d0x0,h.pay.pos,h.pay.pole.1,d2x0,h.q.hL,d1x0,z0x1,hg]
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases step53 k (115) with d4x0|d4x0
       ·linarith only[z0x0,ie,d4x0,cm,h.so,h.q.hc,h.b0,h.q.hv.1,h.pay.pos,d3x0,ut,h.q.hL,d1x0,z0x1,d2x0]
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·linarith only[cm,z0x0,d5x0,h.q.hi,ie,d2x0,d4x0,h.q.hc,h.pay.pos,d3x0,ut,h.q.hL,d1x0,z0x1]
        ·linarith only[hg,z0x0,d5x0,h.q.hi,h.so,h.q.hc,h.b0,d5x1,d0x0,h.pay.pos,d3x0,ut,h.q.hL,d1x0,z0x1,ie]
      ·linarith only[hg,z0x0,h.q.he.1,d3x2,d3x1,h.so,h.q.hc,h.b0,uv,d0x0,h.pay.pos,ie,h.q.hL,d1x0,z0x1,h.q.hv.1]
    ·linarith only[h.q.hv.1,z0x0,cm,ie,h.q.ha,d0x0,h.b0,h.so,h.q.he.1,h.pay.pos,av,ut,h.q.hL,h.q.hX,z0x1,d1x0]
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[d0x0,z0x0]
   ·linarith only[h.pay.pos,h.so,ie,her,h.q.hc,h.b0,h.q.he.1,cm,h.q.hi,ut,d0x1,h.q.hX,z0x2,um,z0x0]
   ·linarith only[hw,h.pay.floor,ie,her,h.q.hc,cm,h.q.hi,av,ut,h.q.hL,h.q.hX,z0x2,um,d0x0]
  ·linarith only[hw,h.pay.floor,ie,her,h.q.hc,ut,cm,av,h.q.hi,h.q.hL,h.q.hX,z0x2,um,z0x0]
  ·linarith only[hw,h.pay.floor,ie,her,h.q.hc,av,cm,h.q.hi,ut,h.q.hL,h.q.hX,z0x1,um,z0x0]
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
    ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d0x0,h.q.hc,h.b0,ie,h.q.hv.1,h.pay.pos,av,ut,wax0,hX,wax1,lmu,hg]
    ·linarith only[h.so,hk,h.q.hi,d0x0,h.q.hc,h.b0,ie,h.pay.pos,h.q.he.1,ut,wax0,hX,wax1,lmu,um,hg]
   ·rcases nu with d0x0|d0x0
    ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d0x0,h.q.hc,h.b0,ie,h.q.hv.1,h.pay.pos,av,ut,wax3,wax0,hg,xmu,wax1]
    ·linarith only[h.so,hk,h.q.hi,d0x0,h.q.hc,h.b0,ie,h.pay.pos,h.q.he.1,ut,wax3,wax0,hg,xmu,um,wax1]
   ·rcases nu with d0x0|d0x0
    ·linarith only[hk,h.q.he.1,h.so,h.q.ha,wax0,h.q.hc,h.b0,ie,h.q.hv.1,h.pay.pos,av,ut,hg,d0x0,xmu,lmu,wax3]
    ·linarith only[h.so,hk,h.q.hi,wax0,h.q.hc,h.b0,ie,h.pay.pos,h.q.he.1,ut,hg,d0x0,xmu,lmu,um,wax3]
   ·linarith only[h.q.hr,h.q.he.1,ur,ie,h.q.hc,h.b0,h.so,h.q.hi,h.pay.pos,hk,ut,wax1,cm,wax0,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d0x0,h.q.hv.1,h.b0,ie,cm,h.pay.pos,av,ut,y,hX,hL,lmu,g0x0]
   ·linarith only[h.so,hk,h.q.hi,d0x0,ie,h.b0,h.q.hs,cm,h.pay.pos,ur,ut,y,rv,xmu,lmu,g0x0]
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
    ·rcases splitGap53 h.q.hp (by decide) (114) with d1x0|d1x0
     ·linarith only[d1x0,high.eq,h.q.he.2,h.q.hv.1,h.q.ha,h.so,h.b0,hg,h.q.hv.2,wax0]
     ·linarith only[d1x0,high.eq,h.so,h.q.ha,d0x0,h.b0,wax0,hg,h.q.hv.1,ie]
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases splitGap53 h.q.hp (by decide) (115) with d2x0|d2x0
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·linarith only[d2x0,h.pay.pos,d1x0,d0x0,wax0,h.q.hc,h.b0,d3x0,h.so,cm,ut,h.q.hL,h.q.hX,wax1,h.q.hi]
       ·linarith only[d2x0,wax0,h.q.he.2,d3x3,d3x1,hg,high.eq]
      ·rcases step53 k (141) with d3x0|d3x0
       ·linarith only[d2x0,cm,h.pay.pos,d1x0,d3x0,ie,h.q.hc,h.b0,h.so,ut,h.q.hL,h.q.hX,wax1,h.q.hv.1,wax0]
       ·linarith only[d2x0,h.q.he.1,d3x0,h.pay.pos,h.q.hi,h.q.hc,wax0,cm,ut,h.q.hL,h.q.hX,wax1,d1x0,ie]
     ·rcases step53 k (141) with d2x0|d2x0
      ·rcases step53 e (0) with d3x0|d3x0
       ·linarith only[h.so,h.q.hv.1,ie,d2x0,h.b0,hg,d1x2,high.eq,d3x0,wax0]
       ·linarith only[hg,h.q.hv.1,d1x1,h.q.hv.2,h.so,h.q.hc,h.b0,d3x0,d1x2,high.eq,um,h.q.hL,h.q.hX,wax1,h.pay.pos,wax0]
      ·rcases h.fix with d3x0|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[d1x1,d3x0]
       ·rcases h.cash67 with d4x0|⟨d4x0,d4x1⟩
        ·linarith only[d4x0,d1x1]
        ·rcases step53 r (232) with d5x0|d5x0
         ·linarith only[d5x0,d1x2,d2x0,hg,high.eq,wax0]
         ·linarith only[h.pay.pos,h.q.hi,d2x0,high.eq,uv,cm,h.q.hc,h.q.he.1,d4x1,d5x0,h.q.hL,h.q.hX,wax1,d1x0,wax0]
   ·linarith only[h.b0,high.eq,h.so,h.q.he.1,h.q.hv.1,h.q.hc,ie,h.pay.pos,hg,av,h.pay.pole.1,un,wax1,wax2,wax3,wax0]
   ·rcases splitGap53 h.q.hp (by decide) (89) with d0x0|d0x0
    ·rcases step53 k (165) with d1x0|d1x0
     ·linarith only[high.eq,h.q.hv.1,h.q.hv.2,h.q.ha,h.so,h.b0,hg,d1x0,wax0]
     ·linarith only[la,h.b0,av,d1x0,high.eq,h.q.hc,h.q.ha,h.pay.pos,hg,d0x0,h.pay.pole.1,un,h.q.hL,wax1,wax2,wax0]
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases h.highCash64 high with ⟨d2x0,d2x1⟩|d2x0|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
      ·rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
       ·linarith only[d2x0,d1x0,d3x0]
       ·rcases step53 k (166) with d4x0|d4x0
        ·linarith only[d1x0,h.b0,h.so,d0x0,h.q.hc,cm,d3x0,h.q.hv.1,h.pay.pos,d4x0,h.q.hL,wax1,wax2,ie,wax0]
        ·linarith only[d0x0,d1x0,h.q.hc,d3x0,d4x0,h.q.he.1,h.pay.pos,cm,h.q.hi,h.q.hL,wax1,wax2,ie,wax0]
      ·linarith only[ie,high.eq,d0x0,h.pay.pos,h.q.he.1,cm,g0x0,d1x0,h.q.hi,ut,h.q.hL,wax1,wax2,d2x0,wax0]
      ·linarith only[ut,high.eq,d1x0,h.so,ie,h.q.hc,h.b0,hg,h.pay.pos,h.q.hv.1,d2x1,h.q.hL,wax1,wax2,h.q.he.1,wax0]
      ·linarith only[h.pay.floor,h.q.he.2,high.eq,h.so,h.q.hv.2,h.q.hc,h.b0,d2x2,hg,d1x0,ut,h.q.hL,wax1,wax2,h.q.hv.1,wax0]
     ·linarith only[h.b0,high.eq,h.so,h.pay.pos,d1x2,ie,h.q.hc,h.q.he.1,hg,d1x1,h.q.hv.1,h.q.hL,wax1,wax2,uv,wax0]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·linarith only[d0x0,d1x0]
     ·rcases splitGap53 h.q.hp (by decide) (85) with d2x0|d2x0
      ·rcases splitGap53 h.modT (by decide) (87) with d3x0|d3x0
       ·rcases step53 r (170) with d4x0|d4x0
        ·linarith only[ie,hg,h.q.ha,h.q.hv.1,h.q.hv.2,lm,d4x0]
        ·linarith only[h.pay.floor,cm,d4x0,high.w2,d2x0,g0x0,d3x0,d1x1,lm,high.eq,av,wax1,h.q.hX,wax2,wax0]
       ·rcases step53 r (170) with d4x0|d4x0
        ·linarith only[hg,h.q.hv.2,h.q.hv.1,d4x0,h.q.ha,lm,ie]
        ·linarith only[cm,d2x0,high.w2,high.eq,lm,h.q.hc,ie,d1x1,d4x0,av,h.pay.floor,wax1,h.q.hX,wax2,wax0]
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·rcases step53 k (213) with d4x0|d4x0
        ·linarith only[h.q.hv.1,cm,high.eq,ie,g0x0,d2x0,d1x1,h.pay.floor,d4x0,d3x0,wax1,h.q.hX,wax2,lm,wax0]
        ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d6x0|d6x0
          ·linarith only[h.pay.floor,h.q.hi,d6x0,h.q.he.1,ay,high.eq,g0x0,ie,d1x1,wax0,d3x0,wax1,h.q.hX,wax2,d2x0,cm]
          ·rcases step53 T (347) with d7x0|d7x0
           ·linarith only[d7x0,h.q.hi,wax0,ya,high.eq,h.q.hc,d5x0,d1x1,d6x0,d4x0,d3x0,wax1,h.q.hX,wax2,h.q.he.1,cm]
           ·linarith only[d4x0,d7x0,cm,d2x0,high.eq,h.q.hc,d5x0,h.q.he.1,h.pay.floor,h.q.hi,wax1,h.q.hX,wax2,d3x0,wax0]
         ·linarith only[d0x0,d5x4]
       ·rcases step53 k (213) with d4x0|d4x0
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
         ·linarith only[h.q.hv.1,high.eq,d2x0,ay,lm,g0x0,d5x0,d4x0,ie,wax0]
         ·rcases step53 r (172) with d6x0|d6x0
          ·linarith only[h.q.hv.1,ie,lm,d6x0,d5x0,hg,d2x0,ya]
          ·linarith only[h.q.hv.1,cm,high.eq,high.w5,h.pay.floor,g0x0,d1x1,d6x0,d4x0,um,wax1,h.q.hX,wax2,ie,wax0]
        ·rcases step53 r (172) with d5x0|d5x0
         ·linarith only[d4x0,d3x2,high.eq,d5x0,wax0,hg]
         ·rcases splitGap53 h.q.hp (by decide) (86) with d6x0|d6x0
          ·linarith only[h.pay.floor,d6x0,wax0,cm,uv,h.q.hi,d1x1,h.q.hc,d4x0,d3x0,wax1,h.q.hX,wax2,d5x0,high.eq]
          ·linarith only[h.pay.floor,h.q.hi,wax0,h.q.he.1,high.eq,d6x0,uv,d1x1,d4x0,h.q.hc,d3x0,wax1,h.q.hX,wax2,cm]
    ·rcases splitGap53 h.q.hp (by decide) (85) with d1x0|d1x0
     ·rcases step53 r (170) with d2x0|d2x0
      ·linarith only[h.q.hv.1,h.q.hv.2,d0x1,d2x0,lm,hg,high.eq,h.q.ha]
      ·linarith only[d0x3,high.eq,d2x0,d0x2,ie,cm,g0x0,high.w2,d0x0,ut,wax1,h.q.hX,wax2,d1x0,wax0]
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
       ·linarith only[d0x0,d3x0]
       ·linarith only[d0x3,high.eq,h.q.he.1,h.q.hi,ie,g0x0,cm,d1x0,d0x0,ut,wax1,h.q.hX,wax2,d3x0,wax0]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
        ·linarith only[d3x1,ay,d4x0]
        ·rcases step53 p (829) with d5x0|d5x0
         ·linarith only[d3x3,high.eq,d2x0,d5x0,ie,d1x0,g0x0,d0x1,cm,d0x0,ut,wax1,h.q.hX,wax2,wax0]
         ·linarith only[d0x1,high.eq,d2x0,h.q.he.1,h.q.hc,d3x1,d5x0,h.q.hi,d0x0,ut,wax1,h.q.hX,wax2,cm,wax0]
       ·linarith only[d3x3,d2x0,d0x1,h.q.hi,high.eq,g0x0,cm,d3x2,d0x0,ut,wax1,h.q.hX,wax2,d1x0,wax0]
      ·linarith only[d0x3,ie,d2x0,high.eq,g0x0,h.q.hi,cm,d1x0,uv,ut,wax1,h.q.hX,wax2,d2x1,wax0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 k (213) with d2x0|d2x0
      ·linarith only[lm,d1x0,g0x0,h.q.he.2,d0x1,d2x0,high.eq,wax0]
      ·linarith only[d0x3,high.eq,d0x2,hg,h.q.hc,d2x0,d0x1,d1x0,d0x0,ut,wax1,h.q.hX,wax2,h.q.hi,wax0]
     ·linarith only[h.q.hi,d0x2,high.w2,h.q.he.2,d1x0,d1x1]
    ·linarith only[d0x3,h.q.hi,h.q.he.1,high.eq,lm,g0x0,d0x1,cm,d0x0,ut,wax1,h.q.hX,wax2,ie,wax0]
    ·linarith only[d0x3,h.q.he.1,cm,d0x1,high.eq,g0x0,h.q.hi,lm,d0x0,ut,wax1,h.q.hX,wax2,ie,wax0]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·linarith only[d0x0,d1x0]
      ·rcases splitGap53 h.q.hp (by decide) (85) with d2x0|d2x0
       ·linarith only[h.q.hv.1,cm,av,high.w2,d2x0,h.q.hc,h.pay.floor,d1x1,lm,ie,un,h.q.hL,h.q.hX,y7,wax0]
       ·linarith only[h.pay.floor,cm,d2x0,high.eq,g0x0,h.q.hi,d1x1,av,ie,h.q.he.1,h.q.hL,h.q.hX,y7,lm,wax0]
     ·linarith only[d0x3,high.eq,h.q.hi,d0x1,h.q.he.1,g0x0,cm,h.q.hv.1,d0x0,ut,h.q.hL,h.q.hX,y7,high.w2,wax0]
     ·linarith only[d0x3,h.q.hi,cm,d0x1,high.w2,g0x0,ie,d0x0,lm,ut,h.q.hL,h.q.hX,y7,high.eq,wax0]
     ·linarith only[d0x3,h.q.hi,h.q.he.1,high.eq,lm,g0x0,d0x1,cm,d0x0,ut,h.q.hL,h.q.hX,y7,ie,wax0]
     ·linarith only[d0x3,h.q.hi,cm,d0x1,h.q.he.1,g0x0,high.eq,lm,d0x0,ut,h.q.hL,h.q.hX,y7,ie,wax0]
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·linarith only[d0x0,d1x0]
      ·linarith only[h.pay.floor,cm,h.q.he.1,ie,high.eq,g0x0,h.q.hi,d1x1,high.w2,av,lm,h.q.hL,h.q.hX,wax1,ge8]
     ·linarith only[d0x3,high.eq,h.q.hv.1,d0x1,h.q.he.1,g0x0,cm,h.q.hi,high.w2,av,ut,h.q.hL,h.q.hX,wax1,ge8]
     ·linarith only[d0x3,ie,cm,d0x1,h.q.hi,g0x0,high.w2,d0x0,lm,ut,h.q.hL,h.q.hX,wax1,high.eq,ge8]
     ·linarith only[d0x3,lm,h.q.he.1,high.eq,d0x1,g0x0,h.q.hi,cm,d0x0,ut,h.q.hL,h.q.hX,wax1,ie,ge8]
     ·linarith only[d0x3,h.q.hi,cm,d0x1,h.q.he.1,g0x0,high.eq,lm,d0x0,ut,h.q.hL,h.q.hX,wax1,ie,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hi,high.eq,h.q.he.1,g0x1,h.q.ha,lm,h.b0,ie,h.so,h.pay.pos,av,ut,h.q.hL,h.q.hX,y,g0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hi,g0x1,h.q.he.1,h.q.ha,lm,high.eq,h.b0,ie,h.so,h.pay.pos,av,ut,h.q.hL,h.q.hX,y,g0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hi,high.eq,h.q.he.1,h.q.ha,g0x1,lm,h.b0,ie,h.so,h.pay.pos,av,ut,h.q.hL,h.q.hX,y,g0x0]
