import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false

set_option linter.all false
section
set_option linter.all false
set_option maxHeartbeats 8000000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower
end ProximityPrize.SubmissionBinaryLower
end
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem cashF256x68p3adbdd4aa1:Rules53 .f 256 ⟨1566444763,1231609945,-1696843493,363079448,1029570447,-1392633895,-115391810,0,248892663,2245028980,28255695,41628075,-713334192,100,54046862,21477819,14423976⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -256 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[t0,ezr,h.so,erz,ue,h.q.hi,h.pay.pole.1,h.cz,l0,x0,y0,un,h.q.hc,h.pay.pos,h.bi]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[d0x0,h.so,h.q.hv.2,h.b0,h.q.hv.1,h.q.he.1,t0,az,hz.hw]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·rcases splitGap53 h.modT (by decide) (130) with d2x0|d2x0
     ·rcases step53 k (63) with d3x0|d3x0
      ·linarith only[ezr,av,erz,h.q.hL,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,t0,h.q.hX,y0,d1x1,d2x0,h.bi,d3x0]
      ·linarith only[h.pay.floor,ezr,d3x0,erz,ue,h.q.hL,h.cz,h.q.ha,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,y0,ur,d1x1,h.bi]
     ·linarith only[h.pay.floor,ezr,ez,erz,h.q.hL,h.cz,h.q.ha,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,t0,h.q.hX,y0,d2x0,h.bi]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·linarith only[ezr,ez,erz,h.q.hL,h.cz,h.q.hv.1,h.q.hr,h.q.hc,t0,h.q.hX,y0,d2x1,d0x0,az,h.bi,hz.hw]
    ·linarith only[ezr,ez,h.q.hL,h.pay.pole.1,h.cz,h.q.hv.1,un,h.q.hc,t0,h.q.hX,y0,d0x0,h.bi,h.limit,d1x1,h.q.he.2]
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exfalso;linarith only[d2x0,d1x0]
     ·exfalso;linarith only[d1x1,d2x0]
     ·linarith only[ez,d1x2,erz,h.q.hL,h.cz,h.q.hv.1,h.q.hr,h.q.hc,t0,h.q.hX,y0,ut,d1x3,h.bi,d1x0,d2x0]
     ·linarith only[ez,erz,h.q.hL,d2x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,t0,h.q.hX,y0,ut,h.bi,d1x0,h.limit]
     ·linarith only[ezr,erz,h.q.hL,d2x1,d2x0,h.pay.pole.1,h.cz,h.q.hv.1,h.q.hr,un,h.q.hc,t0,h.q.hX,y0,h.bi,h.limit]
     ·linarith only[h.q.hv.2,d1x2,erz,h.q.hL,d2x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,t0,h.q.hX,y0,ut,h.bi,d1x0]
     ·linarith only[ezr,h.q.hv.2,erz,h.q.hL,d2x0,h.pay.pole.1,h.cz,h.q.hv.1,un,h.q.he.1,h.q.hc,t0,h.q.hX,y0,h.bi,h.limit]
     ·linarith only[ezr,h.q.hv.2,erz,h.q.hL,d2x0,h.pay.pole.1,h.cz,h.q.hv.1,un,h.q.he.1,h.q.hc,t0,h.q.hX,y0,h.bi,h.limit]
    ·rcases h.zero66 with d2x0|d2x0|d2x0|d2x0
     ·exfalso;linarith only[d2x0,d1x0]
     ·exfalso;linarith only[d1x1,d2x0]
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d1x0]
      ·exfalso;linarith only[d1x1,d3x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d1x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[erz,h.q.hL,d3x0,h.cz,h.q.hr,h.q.he.1,h.q.hc,t0,h.q.hX,y0,ut,d1x3,h.bi,d1x0,d4x0,hz.hw]
       ·linarith only[h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hr,h.q.he.1,h.q.hc,t0,h.q.hX,y0,ut,h.bi,d1x0,h.limit,hz.hw]
       ·linarith only[ezr,erz,h.q.hL,d4x1,d4x0,h.pay.pole.1,h.cz,h.q.hr,un,h.q.hc,t0,h.q.hX,y0,h.bi,h.limit,d2x0]
       ·linarith only[ezr,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hr,h.q.hc,t0,h.q.hX,y0,ut,d1x3,h.bi,d1x0,d2x0]
       ·linarith only[h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,t0,h.q.hX,y0,ut,h.bi,d1x0,h.limit,d2x0]
       ·linarith only[h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,t0,h.q.hX,y0,ut,h.bi,d1x0,h.limit,d2x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d1x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[ezr,erz,h.q.hL,d3x1,h.cz,h.q.hr,h.q.hc,t0,h.q.hX,y0,ut,d1x3,h.bi,d1x0,d4x0,d2x0]
       ·linarith only[h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hr,h.q.he.1,h.q.hc,t0,h.q.hX,y0,ut,h.bi,d1x0,h.limit,hz.hw]
       ·linarith only[h.q.hv.2,erz,h.q.hL,d4x1,d4x0,h.cz,h.q.hr,h.q.hc,t0,h.q.hX,y0,ut,h.bi,d1x0,h.limit,d2x0]
       ·linarith only[ezr,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hr,h.q.hc,t0,h.q.hX,y0,ut,d1x3,h.bi,d1x0,d2x0]
       ·linarith only[h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,t0,h.q.hX,y0,ut,h.bi,d1x0,h.limit,d2x0]
       ·linarith only[h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,t0,h.q.hX,y0,ut,h.bi,d1x0,h.limit,d2x0]
      ·linarith only[ezr,h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hr,h.q.hc,t0,h.q.hX,y0,ut,d1x3,h.bi,d1x0,d2x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d1x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[ezr,erz,h.q.hL,d3x0,h.cz,h.q.hr,h.q.hc,t0,h.q.hX,y0,ut,d1x3,h.bi,d1x0,d4x0,d2x0]
       ·linarith only[h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,t0,h.q.hX,y0,ut,h.bi,d1x0,h.limit]
       ·linarith only[h.q.hv.2,erz,h.q.hL,d4x1,d4x0,h.cz,h.q.hr,h.q.hc,t0,h.q.hX,y0,ut,h.bi,d1x0,h.limit,d2x0]
       ·linarith only[ezr,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hr,h.q.hc,t0,h.q.hX,y0,ut,d1x3,h.bi,d1x0,d2x0]
       ·linarith only[h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,t0,h.q.hX,y0,ut,h.bi,d1x0,h.limit,d2x0]
       ·linarith only[h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,t0,h.q.hX,y0,ut,h.bi,d1x0,h.limit,d2x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d1x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[ezr,erz,h.q.hL,d3x0,h.cz,h.q.hr,h.q.hc,t0,h.q.hX,y0,ut,d1x3,h.bi,d1x0,d4x0,d2x0]
       ·linarith only[h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,t0,h.q.hX,y0,ut,h.bi,d1x0,h.limit]
       ·linarith only[h.q.hv.2,erz,h.q.hL,d4x1,d4x0,h.cz,h.q.hr,h.q.hc,t0,h.q.hX,y0,ut,h.bi,d1x0,h.limit,d2x0]
       ·linarith only[ezr,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hr,h.q.hc,t0,h.q.hX,y0,ut,d1x3,h.bi,d1x0,d2x0]
       ·linarith only[h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,t0,h.q.hX,y0,ut,h.bi,d1x0,h.limit,d2x0]
       ·linarith only[h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,t0,h.q.hX,y0,ut,h.bi,d1x0,h.limit,d2x0]
     ·linarith only[ezr,erz,ue,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,un,h.q.hc,t0,h.q.hX,y0,d1x3,h.bi,d2x0,h.q.he.2]
    ·linarith only[ez,d1x2,erz,h.q.hL,h.cz,h.q.hv.1,h.q.hr,h.q.hc,t0,h.q.hX,y0,ut,d1x3,h.bi,d1x0,re]
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exfalso;linarith only[d2x0,d1x0]
     ·exfalso;linarith only[d1x1,d2x0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d1x0]
      ·exfalso;linarith only[d1x1,d3x0]
      ·linarith only[erz,h.q.hL,d2x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,t0,h.q.hX,y0,ut,d1x3,h.bi,d1x0,d3x0]
      ·linarith only[ez,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,t0,h.q.hX,y0,ut,h.bi,d1x0,h.limit]
      ·linarith only[ez,erz,h.q.hL,d3x1,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,t0,h.q.hX,y0,ut,h.bi,d1x0,h.limit]
      ·linarith only[ezr,ez,erz,h.q.hL,d3x0,h.pay.pole.1,h.cz,un,h.q.he.1,h.q.hc,t0,h.q.hX,y0,d1x3,h.bi,hz.hw]
      ·linarith only[ezr,ez,erz,h.q.hL,d3x0,h.pay.pole.1,h.cz,h.q.hv.1,un,h.q.he.1,h.q.hc,t0,h.q.hX,y0,h.bi,h.limit]
      ·linarith only[ezr,ez,erz,h.q.hL,d3x0,h.pay.pole.1,h.cz,un,h.q.he.1,h.q.hc,t0,h.q.hX,y0,h.bi,h.limit,hz.hw]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d1x0]
      ·exfalso;linarith only[d1x1,d3x0]
      ·linarith only[ezr,erz,h.q.hL,d2x1,d2x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,t0,h.q.hX,y0,ut,h.bi,d1x0,d3x0]
      ·linarith only[ez,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,t0,h.q.hX,y0,ut,h.bi,d1x0,h.limit]
      ·linarith only[ez,erz,h.q.hL,d3x1,d3x0,h.cz,h.q.hr,h.q.he.1,h.q.hc,t0,h.q.hX,y0,ut,h.bi,d1x0,h.limit]
      ·linarith only[ez,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,t0,h.q.hX,y0,ut,d1x3,h.bi,d1x0]
      ·linarith only[ez,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,t0,h.q.hX,y0,ut,h.bi,d1x0,h.limit]
      ·linarith only[ez,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,t0,h.q.hX,y0,ut,h.bi,d1x0,h.limit]
     ·linarith only[h.q.hv.2,erz,h.q.hL,d2x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,t0,h.q.hX,y0,ut,d1x3,h.bi,d1x0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d1x0]
      ·exfalso;linarith only[d1x1,d3x0]
      ·linarith only[ezr,erz,h.q.hL,d2x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,t0,h.q.hX,y0,ut,d1x3,h.bi,d1x0,d3x0]
      ·linarith only[ezr,ez,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.he.1,h.q.hc,t0,h.q.hX,y0,ut,h.bi,d1x0,h.limit]
      ·linarith only[ez,erz,h.q.hL,d3x1,d3x0,h.cz,h.q.hr,h.q.he.1,h.q.hc,t0,h.q.hX,y0,ut,h.bi,d1x0,h.limit]
      ·linarith only[h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,t0,h.q.hX,y0,ut,d1x3,h.bi,d1x0]
      ·linarith only[ez,h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,t0,h.q.hX,y0,ut,h.bi,d1x0,h.limit]
      ·linarith only[ez,h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,t0,h.q.hX,y0,ut,h.bi,d1x0,h.limit]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d1x0]
      ·exfalso;linarith only[d1x1,d3x0]
      ·linarith only[ezr,erz,h.q.hL,d2x0,h.cz,h.q.hr,h.q.hc,t0,h.q.hX,y0,ut,d1x3,h.bi,d1x0,d3x0,re]
      ·linarith only[ezr,ez,erz,h.q.hL,d3x0,h.cz,h.q.he.1,h.q.hc,t0,h.q.hX,y0,ut,h.bi,d1x0,h.limit,hz.hw]
      ·linarith only[ez,erz,h.q.hL,d3x1,d3x0,h.cz,h.q.hr,h.q.he.1,h.q.hc,t0,h.q.hX,y0,ut,h.bi,d1x0,h.limit]
      ·linarith only[h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,t0,h.q.hX,y0,ut,d1x3,h.bi,d1x0]
      ·linarith only[ez,h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,t0,h.q.hX,y0,ut,h.bi,d1x0,h.limit]
      ·linarith only[ez,h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,t0,h.q.hX,y0,ut,h.bi,d1x0,h.limit]
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exfalso;linarith only[d2x0,d1x0]
     ·exfalso;linarith only[d1x1,d2x0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d1x0]
      ·exfalso;linarith only[d1x1,d3x0]
      ·linarith only[erz,h.q.hL,d2x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,t0,h.q.hX,y0,ut,d1x3,h.bi,d1x0,d3x0]
      ·linarith only[ez,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,t0,h.q.hX,y0,ut,h.bi,d1x0,h.limit]
      ·linarith only[ezr,erz,h.q.hL,d3x1,d3x0,h.pay.pole.1,h.cz,h.q.hv.1,h.q.hr,un,h.q.hc,t0,h.q.hX,y0,h.bi,h.limit]
      ·linarith only[ez,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,t0,h.q.hX,y0,ut,d1x3,h.bi,d1x0]
      ·linarith only[ez,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,t0,h.q.hX,y0,ut,h.bi,d1x0,h.limit]
      ·linarith only[ezr,ez,erz,h.q.hL,d3x0,h.pay.pole.1,h.cz,un,h.q.he.1,h.q.hc,t0,h.q.hX,y0,h.bi,h.limit,hz.hw]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d1x0]
      ·exfalso;linarith only[d1x1,d3x0]
      ·linarith only[ezr,erz,h.q.hL,d2x1,h.cz,h.q.hv.1,h.q.hr,h.q.hc,t0,h.q.hX,y0,ut,d1x3,h.bi,d1x0,d3x0]
      ·linarith only[h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hr,h.q.he.1,h.q.hc,t0,h.q.hX,y0,ut,h.bi,d1x0,h.limit,hz.hw]
      ·linarith only[ez,erz,h.q.hL,d3x1,d3x0,h.cz,h.q.hr,h.q.he.1,h.q.hc,t0,h.q.hX,y0,ut,h.bi,d1x0,h.limit]
      ·linarith only[ez,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,t0,h.q.hX,y0,ut,d1x3,h.bi,d1x0]
      ·linarith only[ez,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,t0,h.q.hX,y0,ut,h.bi,d1x0,h.limit]
      ·linarith only[ez,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,t0,h.q.hX,y0,ut,h.bi,d1x0,h.limit]
     ·linarith only[h.q.hv.2,erz,h.q.hL,d2x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,t0,h.q.hX,y0,ut,d1x3,h.bi,d1x0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d1x0]
      ·exfalso;linarith only[d1x1,d3x0]
      ·linarith only[ezr,erz,h.q.hL,d2x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,t0,h.q.hX,y0,ut,d1x3,h.bi,d1x0,d3x0]
      ·linarith only[ez,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,t0,h.q.hX,y0,ut,h.bi,d1x0,h.limit]
      ·linarith only[ez,erz,h.q.hL,d3x1,d3x0,h.cz,h.q.hr,h.q.he.1,h.q.hc,t0,h.q.hX,y0,ut,h.bi,d1x0,h.limit]
      ·linarith only[h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,t0,h.q.hX,y0,ut,d1x3,h.bi,d1x0]
      ·linarith only[ez,h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,t0,h.q.hX,y0,ut,h.bi,d1x0,h.limit]
      ·linarith only[ez,h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,t0,h.q.hX,y0,ut,h.bi,d1x0,h.limit]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d1x0]
      ·exfalso;linarith only[d1x1,d3x0]
      ·linarith only[ezr,erz,h.q.hL,d2x0,h.cz,h.q.hr,h.q.hc,t0,h.q.hX,y0,ut,d1x3,h.bi,d1x0,d3x0,re]
      ·linarith only[ezr,ez,erz,h.q.hL,d3x0,h.cz,h.q.he.1,h.q.hc,t0,h.q.hX,y0,ut,h.bi,d1x0,h.limit,hz.hw]
      ·linarith only[ez,erz,h.q.hL,d3x1,d3x0,h.cz,h.q.hr,h.q.he.1,h.q.hc,t0,h.q.hX,y0,ut,h.bi,d1x0,h.limit]
      ·linarith only[h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,t0,h.q.hX,y0,ut,d1x3,h.bi,d1x0]
      ·linarith only[ez,h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,t0,h.q.hX,y0,ut,h.bi,d1x0,h.limit]
      ·linarith only[ez,h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,t0,h.q.hX,y0,ut,h.bi,d1x0,h.limit]
  ·have tf:4*(k-r+w)≤ -256:=by omega
   rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases splitGap53 h.q.hp (by decide) (31) with d1x0|d1x0
    ·exfalso;linarith only[ez,kwz,h.q.hv.1,tf,d1x0]
    ·rcases splitMultiple53 hb0 (by decide) (-2) with d2x0|d2x0
     ·linarith only[ez,h.q.hL,kwz,h.q.hi,h.cz,h.q.hc,h.pay.pos,h.q.hX,y0,kz,ut,d2x0,h.bi,d0x0,h.q.he.2]
     ·rcases h.neg hz with d3x0|⟨d3x0,d3x1⟩
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·linarith only[h.so,h.q.hL,h.q.hi,h.cz,h.q.hc,h.pay.pos,h.q.hX,y0,d1x0,ut,d2x0,h.bi,d0x0,d4x0,h.q.he.2]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        linarith only[d4x0,ve,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,d3x0,h.q.hc,h.pay.pos,d4x3,h.q.hX,y0,tf,h.bi,d4x5]
      ·linarith only[ez,h.q.hL,h.q.hi,h.cz,h.q.hc,h.pay.pos,h.q.hX,y0,d1x0,ut,d2x0,h.bi,d0x0,d3x1,d3x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases splitGap53 h.q.hp (by decide) (31) with d3x0|d3x0
      ·exfalso;linarith only[ez,kwz,h.q.hv.1,tf,d3x0]
      ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
       ·exfalso;linarith only[d0x0,d4x0,d2x0]
       ·rcases splitMultiple53 hb0 (by decide) (-2) with d5x0|d5x0
        ·linarith only[ez,h.q.hL,kwz,h.cz,h.q.hc,h.pay.pos,h.q.hX,y0,d4x0,d5x0,h.q.hK,h.bi,d0x1,d2x0,h.q.he.2]
        ·linarith only[h.so,h.q.hL,h.q.hi,h.cz,h.q.hc,h.pay.pos,h.q.hX,y0,d3x0,d5x0,d4x0,h.bi,d0x1,d2x0,h.q.he.2]
     ·rcases splitGap53 h.q.hp (by decide) (31) with d3x0|d3x0
      ·exfalso;linarith only[ez,kwz,h.q.hv.1,tf,d3x0]
      ·rcases step53 T (15) with d4x0|d4x0
       ·rcases h.neg hz with d5x0|⟨d5x0,d5x1⟩
        ·rcases step53 T (10) with d6x0|d6x0
         ·linarith only[h.q.hL,h.q.hi,h.cz,d5x0,h.q.hc,d2x0,d2x2,h.q.hX,y0,tf,d1x1,h.bi,d6x0,d0x1,uk,h.q.he.2]
         ·rcases splitGap53 h.modT (by decide) (2) with d7x0|d7x0
          ·exfalso;linarith only[d6x0,d7x0,um]
          ·linarith only[ez,h.q.hL,h.cz,d5x0,h.q.hc,h.pay.pos,d2x0,h.q.hX,y0,d7x0,tf,h.bi,d0x1,uk,h.q.he.2]
        ·rcases splitGap53 h.modT (by decide) (3) with d6x0|d6x0
         ·rcases splitMultiple53 hb0 (by decide) (-2) with d7x0|d7x0
          ·linarith only[h.q.hL,kwz,h.q.hi,h.cz,h.q.hc,d2x2,h.q.hX,y0,d7x0,d1x1,d6x0,h.bi,d0x1,um,h.q.he.2,d5x0]
          ·linarith only[h.q.hL,kwz,h.q.hi,h.cz,h.q.hc,d2x2,h.q.hX,y0,d3x0,d7x0,d1x1,d6x0,h.bi,d0x1,um,d5x0]
         ·exfalso;linarith only[d2x0,d6x0,d4x0]
       ·rcases splitGap53 h.modT (by decide) (3) with d5x0|d5x0
        ·exfalso;linarith only[d4x0,d5x0,um]
        ·rcases splitMultiple53 hb0 (by decide) (-2) with d6x0|d6x0
         ·linarith only[ez,h.q.hL,kwz,h.cz,h.q.hc,h.pay.pos,h.q.hX,y0,d5x0,d6x0,h.bi,d0x1,uk,um,h.q.he.2]
         ·linarith only[h.q.hL,h.q.hi,h.cz,h.q.hc,h.pay.pos,h.q.hX,y0,d3x0,d6x0,d5x0,h.bi,d0x1,uk,um,h.q.he.2]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases hf with d1x0|d1x0
    ·rcases more (by omega) with d2x0|d2x0
     ·linarith only[h.so,ie,d2x0,h.q.hL,h.q.hi,h.cz,h.q.ha,h.q.he.1,h.pay.pos,hg,h.q.hX,ut,z0x1,d1x0,cm,h.bi,d0x0]
     ·linarith only[h.so,ie,uv,h.q.hL,h.q.hi,h.cz,h.pay.pos,hg,h.q.hX,ut,z0x0,d2x0,z0x1,cm,h.bi,d0x0]
    ·rcases more (by omega) with d2x0|d2x0
     ·linarith only[h.so,ie,d2x0,h.q.hL,h.q.hi,h.b0,h.cz,h.q.ha,h.q.he.1,h.pay.pos,hg,h.q.hX,ut,z0x0,z0x1,cm,d0x0]
     ·linarith only[h.so,ie,uv,h.q.hL,h.q.hi,h.cz,h.pay.pos,hg,h.q.hX,ut,z0x0,d2x0,z0x1,cm,h.bi,d0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·rcases hf with d2x0|d2x0
     ·rcases more (by omega) with d3x0|d3x0
      ·linarith only[h.so,d3x0,av,h.q.hL,h.q.hi,h.cz,h.q.ha,h.q.he.1,h.pay.pos,d0x0,hg,h.q.hX,z0x1,d2x0,cm,h.bi,d0x1]
      ·linarith only[h.so,ie,h.q.hL,h.cz,h.q.he.1,h.pay.pos,d0x0,hg,h.q.hX,z0x0,d3x0,z0x1,cm,h.bi,d0x1,um]
     ·rcases more (by omega) with d3x0|d3x0
      ·linarith only[h.so,d3x0,av,h.q.hL,h.q.hi,h.b0,h.cz,h.q.ha,h.q.hv.1,h.q.he.1,h.pay.pos,d0x0,hg,h.q.hX,z0x0,z0x1,cm]
      ·linarith only[h.so,ie,h.q.hL,h.cz,h.q.he.1,h.pay.pos,d0x0,hg,h.q.hX,z0x0,d3x0,z0x1,cm,h.bi,d0x1,um]
  ·linarith only[her,h.so,ie,h.q.hL,z0x0,h.q.hi,h.cz,h.pay.pos,hg,z0x1,h.q.hX,ut,cm,h.bi,gr,um]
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
    ·linarith only[hk,h.so,av,hX,h.q.hi,h.b0,h.pay.pole.1,h.cz,hL,h.q.ha,h.q.hv.1,h.q.he.1,h.q.hc,h.pay.pos,hg,wax1,d0x0,wax0]
    ·linarith only[hk,h.so,ie,uv,hX,h.q.hi,h.cz,hL,h.q.hc,h.pay.pos,hg,wax1,ut,d0x0,h.bi,wax0,um]
   ·rcases nu with d0x0|d0x0
    ·linarith only[hk,h.so,av,h.q.hi,h.b0,h.pay.pole.1,h.cz,wax2,h.q.ha,h.q.hv.1,h.q.he.1,h.q.hc,h.pay.pos,hg,wax3,wax1,d0x0,wax0]
    ·linarith only[hk,h.so,ie,uv,h.q.hi,h.cz,wax2,h.q.hc,h.pay.pos,hg,wax3,wax1,ut,d0x0,h.bi,wax0,um]
   ·rcases nu with d0x0|d0x0
    ·linarith only[hk,h.so,av,h.q.hi,h.b0,h.pay.pole.1,h.cz,h.q.ha,h.q.hv.1,h.q.he.1,h.q.hc,h.pay.pos,hg,wax2,wax1,d0x0,wax3,wax0]
    ·linarith only[hk,h.so,ie,uv,h.q.hi,h.cz,h.q.hc,h.pay.pos,hg,wax2,wax1,ut,wax3,d0x0,h.bi,wax0,um]
   ·linarith only[g0x0,hk,h.so,ie,h.q.hi,h.pay.pole.1,h.cz,un,h.q.hc,h.pay.pos,rv,ur,wax1,wax2,wax0,h.bi]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[y,h.so,ie,av,h.q.hi,h.pay.pole.1,h.cz,h.q.ha,h.q.he.1,h.pay.pos,g0x0,ur,hs,d0x0,cm,lmu,xmu,h.bi]
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[hk,y,h.so,ie,uv,h.q.hi,h.cz,h.pay.pos,g0x0,ut,d0x0,cm,lmu,xmu,h.bi,d1x0,um]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d2x0,g0x0]
     ·linarith only[hk,d2x1,y,h.so,ie,h.q.hi,h.pay.pole.1,h.cz,un,h.pay.pos,g0x0,rv,ur,d1x0,d1x1,xmu,h.bi]
     ·linarith only[d2x0,hk,y,h.so,ie,h.q.hi,h.pay.pole.1,h.cz,un,h.pay.pos,d2x1,rv,ur,d1x0,d1x1,xmu,h.bi]
     ·linarith only[hk,y,h.so,ie,ue,h.q.hi,h.pay.pole.1,h.cz,h.q.he.1,h.pay.pos,ut,d2x1,d1x0,d0x0,cm,xmu,h.bi]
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
   ·exfalso;linarith only[wax0,high.eq,h.so,h.q.hv.2,hw,h.b0,h.q.hv.1,h.q.ha,hg]
   ·exfalso;linarith only[wax0,high.eq,h.so,h.q.hv.2,hw,h.b0,h.q.hv.1,h.q.ha,hg]
   ·linarith only[wax0,high.eq,h.so,ie,av,hw,h.b0,h.pay.pole.1,h.cz,wax1,h.q.ha,h.q.hv.1,h.q.hc,h.pay.pos,hg,h.q.hX,wax2]
   ·linarith only[wax0,high.eq,h.so,av,h.q.hL,h.q.hi,h.b0,h.pay.pole.1,h.cz,h.q.ha,h.q.hv.1,h.q.he.1,h.q.hc,h.pay.pos,hg,wax1,h.q.hX]
   ·linarith only[wax0,high.eq,h.so,av,wax2,h.q.hi,h.b0,h.pay.pole.1,h.cz,wax1,h.q.ha,h.q.hv.1,h.q.he.1,h.q.hc,h.pay.pos,hg,wax3]
   ·rcases splitGap53 h.q.hp (by decide) (89) with d0x0|d0x0
    ·rcases step53 k (165) with d1x0|d1x0
     ·exfalso;linarith only[wax0,high.eq,h.so,h.q.hv.2,h.b0,h.q.hv.1,h.q.ha,hg,d1x0]
     ·linarith only[wax0,high.eq,d1x0,av,la,h.q.hL,h.b0,h.pay.pole.1,h.cz,wax1,h.q.ha,h.q.hv.1,h.q.hc,h.pay.pos,hg,wax2,d0x0]
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases h.highCash64 high with ⟨d2x0,d2x1⟩|d2x0|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
      ·rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
       ·exfalso;linarith only[d2x0,d3x0,d1x0]
       ·linarith only[wax0,g0x0,h.so,ie,h.q.hL,h.q.hi,h.cz,wax1,h.q.he.1,h.q.hc,h.pay.pos,wax2,d0x0,d3x0,h.bi,d1x0]
      ·linarith only[wax0,g0x0,high.eq,ie,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,wax1,h.q.he.1,h.q.hc,h.pay.pos,wax2,d0x0,h.bi,d2x0,d1x0]
      ·linarith only[wax0,high.eq,h.so,ie,h.q.hL,h.q.hi,h.b0,h.pay.pole.1,h.cz,wax1,h.q.he.1,h.q.hc,h.pay.pos,d2x1,hg,wax2,d1x0]
      ·linarith only[wax0,high.eq,h.pay.floor,h.so,h.q.hv.2,h.q.hL,h.b0,h.pay.pole.1,h.cz,wax1,h.q.hv.1,h.q.hc,hg,wax2,d2x2,d1x0,h.q.he.2]
     ·linarith only[wax0,high.eq,h.so,uv,h.q.hL,h.q.hi,h.b0,h.cz,wax1,h.q.he.1,h.q.hc,h.pay.pos,d1x1,hg,d1x2,wax2,um]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exfalso;linarith only[d0x0,d1x0]
     ·rcases splitGap53 h.q.hp (by decide) (85) with d2x0|d2x0
      ·rcases splitGap53 h.modT (by decide) (87) with d3x0|d3x0
       ·rcases step53 r (170) with d4x0|d4x0
        ·exfalso;linarith only[lm,h.q.hv.2,ie,h.q.hv.1,h.q.ha,hg,d4x0]
        ·linarith only[wax0,g0x0,high.eq,lm,h.pay.floor,d4x0,av,h.cz,wax1,h.q.hc,wax2,h.q.hX,d1x1,d3x0,d2x0,h.bi,high.w2]
       ·rcases step53 w (341) with d4x0|d4x0
        ·linarith only[wax0,high.eq,h.pay.floor,av,h.q.hi,h.cz,wax1,h.q.hv.1,un,h.q.hc,hg,wax2,h.q.hX,d3x0,d2x0,h.bi,d4x0]
        ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
         ·rcases h.uCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
          ·rcases splitGap53 h.modT (by decide) (88) with d7x0|d7x0
           ·linarith only[wax0,g0x0,high.eq,lm,d4x0,ie,h.cz,wax1,h.q.hc,wax2,h.q.hX,d1x1,d7x0,d2x0,h.bi,d5x0,d6x0]
           ·linarith only[wax0,g0x0,high.eq,lm,h.pay.floor,d4x0,ie,h.cz,wax1,h.q.hc,wax2,h.q.hX,d7x0,d2x0,h.bi,d5x0,d6x0]
          ·exfalso;linarith only[lm,h.q.hv.2,h.q.hv.1,hg,d6x2,d2x0,h.q.he.2]
         ·exfalso;linarith only[un,d3x0,d5x4]
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·rcases step53 p (304) with d4x0|d4x0
        ·rcases step53 T (340) with d5x0|d5x0
         ·rcases step53 k (213) with d6x0|d6x0
          ·exfalso;linarith only[wax0,high.eq,g0x0,lm,ie,h.q.hv.1,un,high.w5,d1x1,d6x0,d4x0,d5x0]
          ·linarith only[wax0,g0x0,high.eq,h.pay.floor,d6x0,ie,h.cz,wax1,h.q.hc,wax2,h.q.hX,high.w5,d1x1,h.bi,d5x0,d3x0,d4x0]
         ·rcases step53 k (213) with d6x0|d6x0
          ·linarith only[wax0,g0x0,high.eq,h.pay.floor,ie,h.cz,wax1,h.q.hv.1,h.q.hc,wax2,h.q.hX,d2x0,high.w5,d1x1,h.bi,d6x0,d3x0]
          ·linarith only[wax0,g0x0,high.eq,h.pay.floor,d6x0,h.q.hv.2,ie,h.cz,wax1,h.q.hc,wax2,h.q.hX,d2x0,d1x1,h.bi,d3x0,d4x0]
        ·rcases step53 k (213) with d5x0|d5x0
         ·linarith only[wax0,g0x0,high.eq,d4x0,ie,h.cz,wax1,h.q.hv.1,h.q.hc,wax2,h.q.hX,d2x0,high.w5,d1x1,h.bi,d5x0,d3x0]
         ·linarith only[wax0,g0x0,high.eq,h.pay.floor,d5x0,ie,h.q.hi,h.cz,wax1,h.q.hc,wax2,h.q.hX,d2x0,d1x1,h.bi,d3x0,high.w2]
       ·rcases step53 k (213) with d4x0|d4x0
        ·linarith only[wax0,g0x0,high.eq,h.pay.floor,ie,h.cz,wax1,h.q.hv.1,h.q.hc,wax2,h.q.hX,d2x0,high.w5,d1x1,h.bi,d4x0,um]
        ·linarith only[wax0,g0x0,high.eq,h.pay.floor,d4x0,uv,h.q.hi,h.cz,wax1,h.q.he.1,h.q.hc,d3x0,d3x2,wax2,h.q.hX,d1x1,h.bi]
    ·rcases splitGap53 h.q.hp (by decide) (85) with d1x0|d1x0
     ·rcases step53 r (170) with d2x0|d2x0
      ·exfalso;linarith only[high.eq,lm,h.q.hv.2,d0x1,h.q.hv.1,h.q.ha,hg,d2x0]
      ·linarith only[wax0,g0x0,high.eq,d2x0,h.q.hv.2,h.cz,wax1,h.q.hc,wax2,h.q.hX,ut,d0x2,d0x3,d1x0,h.bi,d0x0,high.w2]
     ·linarith only[wax0,g0x0,high.eq,ie,d0x1,h.q.hi,h.cz,wax1,h.q.hc,wax2,h.q.hX,d1x0,ut,d0x2,d0x3,h.bi,d0x0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·linarith only[wax0,g0x0,high.eq,lm,h.q.hi,h.cz,wax1,h.q.ha,h.q.hc,d0x1,wax2,h.q.hX,ut,d0x3,h.bi,d0x0,d1x0]
     ·exfalso;linarith only[d1x0,d1x1,h.q.hi,d0x2,h.q.he.2,high.w2]
    ·linarith only[wax0,g0x0,high.eq,lm,ie,h.cz,wax1,h.q.hv.1,h.q.he.1,h.q.hc,wax2,h.q.hX,ut,d0x1,d0x3,h.bi,d0x0]
    ·linarith only[wax0,g0x0,high.eq,lm,ie,h.cz,wax1,h.q.hv.1,h.q.he.1,h.q.hc,wax2,h.q.hX,ut,d0x1,d0x3,h.bi,d0x0]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[g0x0,high.eq,lm,h.pay.floor,ie,av,h.q.hL,h.pay.pole.1,h.cz,h.q.hv.1,h.q.he.1,h.q.hc,h.q.hX,y7,wax0,h.bi,high.w2]
    ·linarith only[g0x0,high.eq,lm,h.pay.floor,ie,av,h.q.hL,h.pay.pole.1,h.cz,h.q.hv.1,h.q.he.1,h.q.hc,wax1,h.q.hX,ge8,h.bi,high.w2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[g0x0,high.eq,g0x1,lm,h.so,av,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,un,h.q.he.1,h.pay.pos,h.q.hX,y,h.bi,high.w2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[g0x0,high.eq,lm,h.so,av,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,un,h.q.he.1,h.pay.pos,h.q.hX,y,g0x1,h.bi,high.w2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[high.eq,h.so,av,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,h.q.ha,h.q.hv.1,h.q.he.1,h.pay.pos,h.q.hX,y,g0x0,g0x1,h.bi,high.w2]
theorem cashP512x68p46387853e5:Rules53 .p 512 ⟨1731242079,1176648334,-1644847786,389837557,960025521,-1349847078,-337864643,0,88595797,5000,27477753,41094374,-465315356,3345678127,19233006,36643033,46410039⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·linarith only[z0x0,ezr,h.so,erz,h.q.hi,h.pay.pole.1,h.cz,z0x1,z0x2,z0x3,h.q.hv.1,h.q.hc,h.pay.pos,h.bi,re]
  ·linarith only[z0x0,ezr,h.so,erz,h.q.hi,h.pay.pole.1,z0x1,z0x2,h.q.hv.1,h.q.hc,h.pay.pos,z0x3,z0x4,h.bi,re]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[z0x0,d0x0,h.so,h.q.hv.2,h.b0,h.q.hv.1,h.q.he.1,az,hz.hw]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·linarith only[z0x0,h.pay.floor,ezr,h.q.hv.2,av,erz,h.q.hL,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,d1x1,h.bi]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·linarith only[z0x0,ezr,h.q.hv.2,av,erz,h.q.hL,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,d2x1,d0x0,h.bi]
    ·linarith only[z0x0,ezr,ez,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,un,h.q.hc,h.q.hX,z0x1,d0x0,h.bi,h.limit,d1x1,h.q.he.2]
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exfalso;linarith only[d2x0,d1x0]
     ·exfalso;linarith only[d1x1,d2x0]
     ·linarith only[z0x0,ez,d1x2,erz,h.q.hL,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,d1x0,d2x0]
     ·linarith only[z0x0,ez,erz,h.q.hL,d2x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,h.limit]
     ·linarith only[z0x0,ezr,ez,erz,h.q.hL,d2x1,h.pay.pole.1,h.cz,un,h.q.he.1,h.q.hc,h.q.hX,z0x1,h.bi,h.limit,hz.hw]
     ·linarith only[z0x0,ez,d1x2,erz,h.q.hL,d2x0,h.cz,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,hz.hw]
     ·linarith only[z0x0,ezr,ez,erz,h.q.hL,d2x0,h.pay.pole.1,h.cz,un,h.q.he.1,h.q.hc,h.q.hX,z0x1,h.bi,h.limit,hz.hw]
     ·linarith only[z0x0,ezr,ez,erz,h.q.hL,d2x0,h.pay.pole.1,h.cz,un,h.q.he.1,h.q.hc,h.q.hX,z0x1,h.bi,h.limit,hz.hw]
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exfalso;linarith only[d2x0,d1x0]
     ·exfalso;linarith only[d1x1,d2x0]
     ·linarith only[z0x0,ezr,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,h.q.hv.1,h.q.hr,un,h.q.hc,h.q.hX,z0x1,d1x3,h.bi,d2x0,hz.hw]
     ·linarith only[z0x0,ez,erz,h.q.hL,d2x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,h.limit]
     ·linarith only[z0x0,ezr,h.q.hv.2,erz,h.q.hL,d2x0,h.pay.pole.1,h.cz,h.q.hv.1,un,h.q.he.1,h.q.hc,h.q.hX,z0x1,h.bi,h.limit]
     ·linarith only[z0x0,ezr,h.q.hv.2,erz,h.q.hL,d2x0,h.pay.pole.1,h.cz,h.q.hv.1,un,h.q.he.1,h.q.hc,h.q.hX,z0x1,d1x3,h.bi]
     ·linarith only[z0x0,ezr,h.q.hv.2,erz,h.q.hL,d2x0,h.pay.pole.1,h.cz,h.q.hv.1,un,h.q.he.1,h.q.hc,h.q.hX,z0x1,h.bi,h.limit]
     ·linarith only[z0x0,ez,erz,h.q.hL,d2x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,h.limit]
    ·linarith only[z0x0,ezr,ez,d1x2,erz,h.q.hL,h.cz,h.q.hv.1,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,d1x0,hz.hw]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d1x0]
      ·exfalso;linarith only[d1x1,d3x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d1x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[z0x0,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,d1x0,d4x0]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,h.limit]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x1,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,h.limit]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,d1x0]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,h.limit]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,h.limit]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d1x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[z0x0,erz,h.q.hL,d3x1,h.cz,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,d1x0,d4x0,d2x0,re]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,h.limit]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x1,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,h.limit]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,d1x0]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,h.limit]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,h.limit]
      ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,d1x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d1x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[z0x0,erz,h.q.hL,d3x0,h.cz,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,d1x0,d4x0,d2x0,re]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,h.limit]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x1,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,h.limit]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,d1x0]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,h.limit]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,h.limit]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d1x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[z0x0,erz,h.q.hL,d3x0,h.cz,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,d1x0,d4x0,d2x0,re]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,h.limit]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x1,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,h.limit]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,d1x0]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,h.limit]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,h.limit]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      linarith only[z0x0,d2x1,d2x0,ve,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,h.q.hc,vr,h.q.hX,z0x1,d0x0,d1x3,h.bi,d2x5]
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exfalso;linarith only[d2x0,d1x0]
     ·exfalso;linarith only[d1x1,d2x0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d1x0]
      ·exfalso;linarith only[d1x1,d3x0]
      ·linarith only[z0x0,ezr,erz,h.q.hL,d2x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,d1x0,d3x0]
      ·linarith only[z0x0,ez,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,h.limit]
      ·linarith only[z0x0,ez,erz,h.q.hL,d3x1,d3x0,h.cz,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,h.limit]
      ·linarith only[z0x0,ez,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,d1x0]
      ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,h.limit]
      ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,h.limit]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d1x0]
      ·exfalso;linarith only[d1x1,d3x0]
      ·linarith only[z0x0,ezr,h.q.hL,d2x1,h.pay.pole.1,h.cz,h.q.hv.1,h.q.hr,un,h.q.hc,h.q.hX,z0x1,d1x3,h.bi,d3x0,hz.hw]
      ·linarith only[z0x0,ez,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,h.limit]
      ·linarith only[z0x0,ezr,h.q.hv.2,erz,h.q.hL,d3x1,h.pay.pole.1,h.cz,h.q.hv.1,un,h.q.he.1,h.q.hc,h.q.hX,z0x1,h.bi,h.limit]
      ·linarith only[z0x0,ezr,h.q.hv.2,erz,h.q.hL,d3x0,h.pay.pole.1,h.cz,h.q.hv.1,un,h.q.he.1,h.q.hc,h.q.hX,z0x1,d1x3,h.bi]
      ·linarith only[z0x0,ezr,h.q.hv.2,erz,h.q.hL,d3x0,h.pay.pole.1,h.cz,h.q.hv.1,un,h.q.he.1,h.q.hc,h.q.hX,z0x1,h.bi,h.limit]
      ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,h.limit]
     ·linarith only[z0x0,ezr,h.q.hv.2,erz,h.q.hL,d2x0,h.pay.pole.1,h.cz,h.q.hv.1,un,h.q.he.1,h.q.hc,h.q.hX,z0x1,d1x3,h.bi]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d1x0]
      ·exfalso;linarith only[d1x1,d3x0]
      ·linarith only[z0x0,ezr,h.q.hL,d2x0,h.pay.pole.1,h.cz,h.q.hv.1,h.q.hr,un,h.q.hc,h.q.hX,z0x1,d1x3,h.bi,d3x0,hz.hw]
      ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,h.limit]
      ·linarith only[z0x0,ezr,h.q.hv.2,erz,h.q.hL,d3x1,h.pay.pole.1,h.cz,h.q.hv.1,un,h.q.he.1,h.q.hc,h.q.hX,z0x1,h.bi,h.limit]
      ·linarith only[z0x0,ezr,h.q.hv.2,erz,h.q.hL,d3x0,h.pay.pole.1,h.cz,h.q.hv.1,un,h.q.he.1,h.q.hc,h.q.hX,z0x1,d1x3,h.bi]
      ·linarith only[z0x0,ezr,h.q.hv.2,erz,h.q.hL,d3x0,h.pay.pole.1,h.cz,h.q.hv.1,un,h.q.he.1,h.q.hc,h.q.hX,z0x1,h.bi,h.limit]
      ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,h.limit]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d1x0]
      ·exfalso;linarith only[d1x1,d3x0]
      ·linarith only[z0x0,ezr,erz,h.q.hL,d2x0,h.pay.pole.1,h.cz,h.q.hv.1,h.q.hr,un,h.q.hc,h.q.hX,z0x1,d1x3,h.bi,d3x0]
      ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,h.limit]
      ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d3x1,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,h.limit]
      ·linarith only[z0x0,ez,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,d1x0]
      ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,h.limit]
      ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,h.limit]
  ·linarith only[z0x0,h.pay.floor,ezr,ez,h.q.hv.2,av,erz,h.q.hL,h.q.hc,z0x1,h.q.hX,z0x2,rb,h.bi,re,hz.hw]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[d0x0,h.so,h.q.hv.2,h.b0,h.q.hv.1,h.q.he.1,z0x0,az,hz.hw]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·linarith only[h.pay.floor,ezr,h.q.hv.2,av,erz,h.q.hL,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,z0x0,d1x1,h.bi]
   ·linarith only[ezr,ez,av,erz,h.q.hL,h.pay.pole.1,h.cz,h.q.hv.1,h.q.hc,h.q.hX,z0x1,z0x0,ut,d0x0,h.bi,hz.hw]
  ·linarith only[z0x0,ez,h.so,h.q.hL,z0x1,kwz,h.q.hi,h.cz,h.q.hc,h.pay.pos,z0x2,kz,ut,h.bi,uk]
  ·linarith only[z0x0,ez,h.so,h.q.hL,kwz,h.q.hi,h.q.hc,h.pay.pos,z0x1,h.q.hX,z0x2,kz,ut,h.bi,uk]
  ·linarith only[ez,z0x1,h.so,h.q.hL,kwz,h.q.hi,h.cz,h.q.hc,h.pay.pos,h.q.hX,kz,ut,z0x0,h.bi,uk]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·linarith only[z0x1,h.so,h.q.hv.2,uv,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,h.pay.pos,hg,h.q.hX,h.q.hK,d0x0,cm,h.bi,h.q.he.2]
   ·linarith only[z0x1,d0x0,h.so,av,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,h.q.ha,h.q.hv.1,h.pay.pos,hg,h.q.hX,z0x0,cm,h.bi,h.q.he.2]
  ·linarith only[her,h.so,uv,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,un,h.pay.pos,h.q.hX,z0x2,z0x1,cm,h.bi,gr,h.q.he.2]
  ·rcases hf with d0x0|d0x0
   ·linarith only[z0x0,h.so,h.q.hv.2,uv,h.cz,z0x1,h.pay.pos,hg,h.q.hX,z0x2,ut,d0x0,cm,h.bi,um,h.q.he.2]
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases step53 k (256) with d4x0|d4x0
       ·linarith only[z0x0,d2x0,her,h.so,h.pay.pole.1,h.cz,z0x1,h.q.hv.1,h.q.hc,h.pay.pos,h.q.hX,z0x2,h.bi,d4x0,d3x0,ef]
       ·linarith only[z0x0,d2x0,d4x0,her,h.q.hi,h.pay.pole.1,h.cz,z0x1,h.q.hc,h.pay.pos,h.q.hX,z0x2,h.bi,d1x0,d3x0,h.q.he.2]
      ·rcases splitGap53 h.q.hp (by decide) (256) with d4x0|d4x0
       ·exfalso;linarith only[d0x0,d3x2,hg,d4x0,h.q.he.2,hw]
       ·linarith only[z0x0,d2x0,h.q.hi,h.cz,z0x1,h.q.hc,h.pay.pos,d3x1,h.q.hX,z0x2,d4x0,h.bi,d1x0,um,h.q.he.2,ef]
     ·linarith only[z0x0,d2x0,d2x1,d0x0,h.so,av,h.q.hi,h.pay.pole.1,h.cz,z0x1,h.q.ha,h.q.hv.1,h.pay.pos,h.q.hX,z0x2,h.bi,h.q.he.2]
     ·linarith only[z0x0,d2x0,d0x0,h.so,av,h.q.hi,h.pay.pole.1,h.cz,z0x1,h.q.ha,h.q.hv.1,h.pay.pos,h.q.hX,z0x2,d2x1,h.bi,h.q.he.2]
     ·linarith only[z0x0,d0x0,h.so,av,h.q.hi,h.pay.pole.1,h.cz,z0x1,h.q.ha,h.q.hv.1,h.pay.pos,h.q.hX,z0x2,d2x0,d2x1,h.bi,h.q.he.2]
    ·rcases step53 r (513) with d2x0|d2x0
     ·exfalso;linarith only[z0x0,d1x1,d0x0,d1x3,hg,d2x0]
     ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
      ·rcases splitGap53 h.q.hp (by decide) (256) with d4x0|d4x0
       ·exfalso;linarith only[d2x0,d4x0,h.q.he.2]
       ·linarith only[z0x0,d3x0,d1x0,h.so,h.q.hi,h.pay.pole.1,h.cz,z0x1,h.q.hc,h.pay.pos,h.q.hX,z0x2,d4x0,h.bi,d1x5,h.q.he.2]
      ·linarith only[z0x0,d3x0,d1x1,d1x0,d3x1,d0x0,h.so,h.q.hi,h.pay.pole.1,h.cz,z0x1,h.pay.pos,h.q.hX,z0x2,h.bi,d1x5,h.q.he.2]
      ·linarith only[z0x0,d3x0,d1x1,d1x0,d0x0,h.so,h.q.hi,h.pay.pole.1,h.cz,z0x1,h.pay.pos,h.q.hX,z0x2,d3x1,h.bi,d1x5,h.q.he.2]
      ·linarith only[z0x0,d1x1,d1x0,d0x0,h.so,h.q.hi,h.pay.pole.1,h.cz,z0x1,h.pay.pos,h.q.hX,z0x2,d3x0,d3x1,h.bi,d1x5,h.q.he.2]
  ·linarith only[h.pay.floor,her,h.q.hv.2,av,uv,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,h.q.hX,z0x1,z0x0,cm,h.bi,gr,h.q.he.2,hw]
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
    ·linarith only[h.so,av,hX,h.q.hi,h.pay.pole.1,h.cz,hL,h.q.ha,h.q.hv.1,h.q.hc,h.pay.pos,hg,wax1,hs,d0x0,h.bi,wax0,h.q.he.2]
    ·linarith only[hk,h.so,h.q.hv.2,uv,hX,h.cz,hL,h.q.hc,h.pay.pos,hg,wax1,ut,d0x0,h.bi,wax0,um,h.q.he.2]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.so,av,h.q.hi,h.pay.pole.1,h.cz,wax2,h.q.ha,h.q.hv.1,h.q.hc,h.pay.pos,hg,wax3,wax1,hs,d0x0,h.bi,wax0,h.q.he.2]
    ·linarith only[hk,h.so,h.q.hv.2,uv,h.cz,wax2,h.q.hc,h.pay.pos,hg,wax3,wax1,ut,d0x0,h.bi,wax0,um,h.q.he.2]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.so,av,h.q.hi,h.pay.pole.1,h.cz,h.q.ha,h.q.hv.1,h.q.hc,h.pay.pos,hg,wax2,wax1,hs,d0x0,wax3,h.bi,wax0,h.q.he.2]
    ·linarith only[hk,h.so,h.q.hv.2,uv,h.cz,h.q.hc,h.pay.pos,hg,wax2,wax1,ut,wax3,d0x0,h.bi,wax0,um,h.q.he.2]
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases step53 w (0) with d1x0|d1x0
     ·linarith only[g0x0,hk,ue,h.q.hi,h.pay.pole.1,h.cz,h.q.hc,h.pay.pos,wax1,wax0,wax2,h.bi,d0x0,uk,re,d1x0]
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases step53 i (0) with d3x0|d3x0
       ·rcases step53 k (0) with d4x0|d4x0
        ·exfalso;linarith only[d1x0,h.so,h.b0,h.q.hv.1,d3x0,d4x0]
        ·linarith only[g0x0,hk,d4x0,d1x0,h.q.hi,h.pay.pole.1,h.cz,h.q.hc,h.pay.pos,wax1,wax0,wax2,h.bi,d0x0,d2x0,h.q.he.2]
       ·linarith only[g0x0,hk,d3x0,h.so,h.pay.pole.1,h.cz,h.q.hc,h.pay.pos,wax1,wax0,wax2,h.bi,d0x0,d2x0,h.q.he.2,re]
      ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
       ·exfalso;linarith only[d2x1,d3x0]
       ·linarith only[g0x0,hk,h.q.hv.2,h.cz,h.q.hc,h.pay.pos,d2x0,d2x2,ur,wax1,wax0,wax2,d3x1,h.bi,d0x0,uk,h.q.he.2]
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·exfalso;linarith only[vr,d1x0,h.q.he.2]
     ·linarith only[g0x0,d0x0,h.so,h.q.hi,h.pay.pole.1,h.cz,h.q.hc,h.pay.pos,d1x0,wax1,hs,wax0,wax2,h.bi,d0x5,h.q.he.2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[y,h.so,av,h.q.hi,h.pay.pole.1,h.cz,hL,h.q.ha,h.q.hv.1,h.pay.pos,g0x0,hs,d0x0,cm,lmu,xmu,h.bi,h.q.he.2]
   ·linarith only[y,h.so,uv,ue,h.q.hi,h.cz,h.pay.pos,g0x0,rv,ut,hs,d0x0,cm,lmu,xmu,h.bi,h.q.he.2]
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
   ·exfalso;linarith only[wax0,high.eq,h.so,h.q.hv.2,hw,h.b0,h.q.hv.1,h.q.ha,hg]
   ·exfalso;linarith only[wax0,high.eq,h.so,h.q.hv.2,hw,h.b0,h.q.hv.1,h.q.ha,hg]
   ·rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases step53 r (511) with d1x0|d1x0
     ·exfalso;linarith only[wax0,high.eq,h.so,h.q.hv.2,h.b0,h.q.hv.1,h.q.ha,hg,d1x0]
     ·rcases splitGap53 h.q.hp (by decide) (255) with d2x0|d2x0
      ·exfalso;linarith only[d1x0,d2x0,h.q.he.2]
      ·exfalso;linarith only[wax0,h.so,h.q.hv.2,ie,hw,h.b0,h.q.hv.1,d2x0]
    ·exfalso;linarith only[wax0,high.eq,h.so,h.q.hv.2,hw,h.b0,h.q.hv.1,d0x2,hg]
   ·linarith only[wax0,high.eq,h.so,av,la,h.q.hL,h.q.hi,h.b0,h.cz,h.q.hv.1,h.q.hc,h.pay.pos,hg,h.q.hX,wax1,ut,h.q.he.2]
   ·rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases splitGap53 h.q.hp (by decide) (204) with d1x0|d1x0
     ·linarith only[wax0,high.eq,h.so,wax2,h.b0,h.pay.pole.1,h.cz,wax1,h.q.ha,h.q.hv.1,h.q.hc,h.pay.pos,hg,wax3,d1x0,d0x0,h.q.he.2]
     ·linarith only[wax0,g0x0,h.so,uv,wax2,h.q.hi,h.pay.pole.1,h.cz,wax1,un,h.q.hc,h.pay.pos,wax3,d1x0,h.bi,h.q.he.2]
    ·linarith only[wax0,high.eq,h.so,wax2,h.q.hi,h.cz,wax1,h.q.hv.1,h.q.hc,h.pay.pos,d0x1,d0x2,hg,wax3,h.bi,um,h.q.he.2]
   ·rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases step53 r (358) with d1x0|d1x0
     ·rcases splitGap53 h.q.hp (by decide) (178) with d2x0|d2x0
      ·exfalso;linarith only[wax0,high.eq,h.so,h.q.hv.2,h.b0,h.q.hv.1,h.q.ha,hg,d2x0,h.q.he.2]
      ·exfalso;linarith only[wax0,high.eq,h.so,ie,h.b0,h.q.hv.1,h.q.ha,hg,d2x0,d1x0]
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·linarith only[wax0,g0x0,d1x0,h.so,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,wax1,h.q.hc,h.pay.pos,wax2,h.bi,d2x0,d0x0,h.q.he.2]
      ·linarith only[wax0,d2x1,d2x0,high.eq,h.so,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,wax1,h.q.hc,h.pay.pos,hg,wax2,h.bi,d0x0,h.q.he.2]
    ·linarith only[wax0,high.eq,h.so,h.q.hL,h.q.hi,h.cz,wax1,h.q.hv.1,h.q.hc,h.pay.pos,d0x1,d0x2,hg,wax2,h.bi,um,h.q.he.2]
   ·linarith only[wax0,g0x0,high.eq,lm,h.pay.floor,h.q.hv.2,av,h.pay.pole.1,h.cz,wax1,h.q.hv.1,h.q.hc,h.q.hX,wax2,h.bi,h.q.he.2,high.w2]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exfalso;linarith only[d0x0,d1x0]
      ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
       ·rcases splitGap53 h.modT (by decide) (430) with d3x0|d3x0
        ·linarith only[g0x0,high.eq,lm,h.pay.floor,av,h.q.hL,h.cz,h.q.ha,h.q.hc,h.q.hX,wax1,wax0,d1x1,d3x0,h.bi,d2x0,h.q.he.2]
        ·linarith only[g0x0,high.eq,lm,h.pay.floor,h.q.hv.2,av,h.q.hL,h.cz,h.q.hv.1,h.q.hc,h.q.hX,wax1,d3x0,wax0,h.bi,h.q.he.2,high.w2]
       ·exfalso;linarith only[d0x0,d2x4]
     ·rcases step53 p (4213) with d1x0|d1x0
      ·linarith only[g0x0,high.eq,h.q.hv.2,h.q.hL,d0x1,h.cz,h.q.hv.1,h.q.hc,h.q.hX,wax1,ut,wax0,d0x2,d0x3,h.bi,d0x0,d1x0]
      ·linarith only[g0x0,high.eq,d1x0,av,h.q.hL,h.pay.pole.1,h.cz,h.q.ha,un,h.q.hc,h.q.hX,wax1,wax0,d0x2,h.bi,h.q.he.2,high.w2]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·linarith only[g0x0,high.eq,lm,h.q.hL,h.cz,h.q.ha,h.q.hc,d0x1,h.q.hX,wax1,ut,wax0,d0x3,h.bi,d0x0,d1x0,h.q.he.2]
      ·exfalso;linarith only[d1x0,d1x1,h.q.hi,d0x2,h.q.he.2,high.w2]
     ·linarith only[g0x0,high.eq,lm,h.q.hv.2,ie,h.q.hL,h.cz,h.q.hv.1,h.q.hc,h.q.hX,wax1,ut,wax0,d0x1,d0x3,h.bi,d0x0]
     ·linarith only[g0x0,high.eq,lm,ie,h.q.hL,h.cz,h.q.hv.1,h.q.hc,h.q.hX,wax1,ut,wax0,d0x1,d0x3,h.bi,d0x0,h.q.he.2]
    ·linarith only[g0x0,high.eq,lm,h.pay.floor,h.q.hv.2,av,h.q.hL,h.pay.pole.1,h.cz,h.q.hv.1,h.q.hc,h.q.hX,wax1,ge8,h.bi,h.q.he.2,high.w2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[g0x0,high.eq,g0x1,h.so,av,la,h.q.hL,h.q.hi,h.b0,h.cz,h.q.hv.1,h.pay.pos,h.q.hX,y,ut,d0x0,h.q.he.2]
   ·linarith only[d0x0,g0x0,high.eq,g0x1,h.so,av,la,h.q.hi,h.b0,h.cz,d0x1,h.q.hv.1,h.pay.pos,h.q.hX,y,ut,h.q.he.2]
   ·linarith only[g0x0,high.eq,g0x1,lm,h.pay.floor,h.q.hv.2,av,h.q.hL,h.pay.pole.1,h.cz,h.q.hv.1,h.q.hX,y,d0x0,h.bi,h.q.he.2,high.w2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[g0x0,high.eq,h.so,av,la,h.q.hL,h.q.hi,h.b0,h.cz,h.q.hv.1,h.pay.pos,h.q.hX,y,g0x1,ut,d0x0,h.q.he.2]
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases splitGap53 h.q.hp (by decide) (511) with d3x0|d3x0
      ·exfalso;linarith only[g0x0,lm,h.q.hv.2,h.q.hv.1,h.q.ha,d3x0,h.q.he.2]
      ·rcases h.highCash64 high with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
        ·exfalso;linarith only[d4x0,d5x0,d2x0]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d6x0|d6x0
         ·rcases step53 r (1024) with d7x0|d7x0
          ·linarith only[d0x0,g0x0,d0x2,h.q.hi,h.cz,d0x1,h.q.hv.1,h.pay.pos,y,d3x0,g0x1,d5x0,h.bi,d7x0,d2x0,high.w2]
          ·linarith only[d0x0,g0x0,high.eq,d7x0,d0x2,h.q.hi,h.cz,d0x1,h.pay.pos,y,g0x1,d5x0,d6x0,h.bi,ay,d1x0,d2x0,h.q.he.2]
         ·rcases step53 k (1024) with d7x0|d7x0
          ·linarith only[d0x0,g0x0,high.eq,lm,h.so,d0x2,h.cz,d0x1,h.q.hv.1,h.pay.pos,y,d6x0,g0x1,d5x0,ya,d7x0,d2x0,h.q.he.2]
          ·linarith only[d0x0,g0x0,high.eq,d7x0,d0x2,h.q.hi,h.cz,d0x1,h.pay.pos,y,d6x0,g0x1,d5x0,ya,h.bi,d1x0,d2x0,h.q.he.2]
       ·rcases h.mains60 high with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
        ·rcases splitGap53 h.modT (by decide) (0) with d6x0|d6x0
         ·exfalso;linarith only[d5x0,d6x0,d2x0]
         ·rcases step53 r (1024) with d7x0|d7x0
          ·linarith only[d0x0,g0x0,d0x2,h.q.hi,h.cz,d0x1,h.q.hv.1,h.pay.pos,y,d3x0,g0x1,d6x0,h.bi,d7x0,d2x0,high.w2]
          ·linarith only[d0x0,g0x0,high.eq,d7x0,d0x2,h.q.hi,h.cz,d0x1,h.pay.pos,y,g0x1,d6x0,h.bi,d4x0,d1x0,d2x0,h.q.he.2]
        ·rcases step53 r (1024) with d6x0|d6x0
         ·linarith only[d0x0,g0x0,d0x2,h.q.hi,h.pay.pole.1,h.cz,d0x1,h.q.hv.1,h.pay.pos,y,d3x0,g0x1,h.bi,d6x0,d2x0,high.w2]
         ·linarith only[d0x0,g0x0,high.eq,d6x0,d0x2,h.q.hi,h.pay.pole.1,h.cz,d0x1,h.pay.pos,y,g0x1,h.bi,d4x0,d1x0,d2x0,h.q.he.2]
        ·rcases step53 k (1024) with d6x0|d6x0
         ·exfalso;linarith only[d0x0,high.eq,g0x0,h.so,h.b0,h.q.hv.1,d5x1,d3x0,d6x0,d4x0]
         ·linarith only[d0x0,g0x0,d6x0,d0x2,h.q.hi,h.pay.pole.1,h.cz,d0x1,h.pay.pos,y,d3x0,g0x1,h.bi,d1x0,d2x0,h.q.he.2]
        ·exfalso;linarith only[high.eq,lm,ie,h.q.hv.1,d5x1,d4x0]
        ·exfalso;linarith only[high.eq,lm,ie,h.q.hv.1,d5x1,d4x0]
       ·linarith only[d0x0,g0x0,high.eq,h.q.hv.2,ie,d0x2,h.pay.pole.1,h.cz,d0x1,h.pay.pos,d4x1,y,g0x1,d4x2,h.bi,d1x0,d2x0]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·exfalso;linarith only[d4x1,d5x0,ay]
        ·rcases step53 k (1024) with d6x0|d6x0
         ·rcases step53 i (0) with d7x0|d7x0
          ·exfalso;linarith only[d0x0,high.eq,g0x0,h.so,h.b0,h.q.hv.1,d4x1,d7x0,d6x0]
          ·linarith only[d0x0,g0x0,d7x0,h.so,d0x2,h.pay.pole.1,h.cz,d0x1,h.pay.pos,y,d3x0,g0x1,h.bi,d1x0,d2x0,h.q.he.2]
         ·linarith only[d0x0,g0x0,high.eq,d6x0,d0x2,h.q.hi,h.pay.pole.1,h.cz,d0x1,h.pay.pos,d4x1,y,g0x1,h.bi,d1x0,d2x0,h.q.he.2]
     ·rcases splitGap53 h.q.hp (by decide) (512) with d3x0|d3x0
      ·exfalso;linarith only[g0x0,lm,h.q.hv.2,h.q.hv.1,d2x2,d3x0,h.q.he.2]
      ·linarith only[d0x0,g0x0,h.so,d0x2,h.q.hi,h.cz,d0x1,h.pay.pos,d2x1,y,d3x0,g0x1,h.bi,d1x0,um,h.q.he.2]
    ·rcases splitGap53 h.q.hp (by decide) (512) with d2x0|d2x0
     ·exfalso;linarith only[d1x0,high.eq,g0x0,d1x1,h.q.hv.2,d2x0,h.q.he.2,high.w2]
     ·linarith only[d0x0,g0x0,d1x1,d1x0,high.eq,h.pay.floor,ie,d0x2,h.q.hi,h.pay.pole.1,h.cz,d0x1,y,d2x0,g0x1,h.bi,d1x5]
   ·linarith only[g0x0,high.eq,lm,h.pay.floor,h.q.hv.2,av,h.q.hL,h.pay.pole.1,h.cz,h.q.hv.1,h.q.hX,y,d0x0,g0x1,h.bi,h.q.he.2,high.w2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[high.eq,lm,h.so,av,la,h.q.hL,h.q.hi,h.cz,h.pay.pos,h.q.hX,y,ut,g0x1,cm,h.bi,h.q.he.2,high.w2]
theorem cashP64x68paa323b16d4:Rules53 .p 64 ⟨1046053521,344636632,-428701581,204871876,499203123,-704058999,-184621741,0,46488901,531315192,15729169,28317604,-232726524,54667214,9874632,8961198,27725067⟩:=by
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
   ·linarith only[z0x0,ezr,ez,h.so,erz,h.cz,z0x1,z0x2,z0x3,h.q.hv.1,h.q.hc,h.pay.pos,d0x0,h.bi,re]
   ·rcases step53 r (0) with d1x0|d1x0
    ·linarith only[z0x0,h.so,h.q.hi,h.cz,z0x1,z0x2,z0x3,h.q.hv.1,h.q.hc,h.pay.pos,ut,h.bi,d0x0,d1x0,re]
    ·linarith only[z0x0,ez,d1x0,erz,h.cz,z0x1,z0x2,z0x3,h.q.hv.1,h.q.hc,h.pay.pos,ut,h.bi,d0x0,h.q.he.2]
   ·linarith only[z0x0,ez,d0x1,d0x2,erz,h.cz,z0x1,z0x2,z0x3,h.q.hv.1,h.q.hc,h.pay.pos,ut,h.bi,d0x0,h.q.he.2]
   ·linarith only[z0x0,ez,d0x1,d0x2,erz,h.q.hi,h.cz,z0x1,z0x2,z0x3,h.q.hv.1,h.q.hc,h.pay.pos,ut,h.bi,d0x0]
   ·linarith only[z0x0,ez,d0x1,d0x2,erz,h.q.hi,h.cz,z0x1,z0x2,z0x3,h.q.hv.1,h.q.hc,h.pay.pos,ut,h.bi,d0x0]
   ·linarith only[z0x0,ez,d0x1,d0x2,erz,h.cz,z0x1,z0x2,z0x3,h.q.hv.1,h.q.hc,h.pay.pos,ut,d0x3,h.bi,d0x0]
   ·linarith only[z0x0,ez,h.so,d0x1,d0x2,erz,h.cz,z0x1,z0x2,z0x3,h.q.hv.1,h.q.hc,ut,d0x3,h.bi,d0x0]
  ·linarith only[z0x0,ezr,ez,h.so,erz,h.pay.pole.1,z0x1,z0x2,h.q.hv.1,h.q.hc,h.pay.pos,z0x3,z0x4,h.bi,re]
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·linarith only[z0x0,d1x0,h.q.hv.2,erz,h.q.hL,h.cz,h.q.hv.1,h.q.he.1,h.q.hc,h.pay.pos,h.q.hX,z0x1,ut,az,h.bi,d0x0]
    ·exfalso;linarith only[d1x0,d0x0]
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·exfalso;linarith only[d2x0,d0x0]
     ·linarith only[z0x0,ez,h.q.hv.2,h.q.hL,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,d1x0,h.bi,d0x0,h.limit,d2x1]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d0x0]
      ·exfalso;linarith only[d2x1,d3x0]
      ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,d2x3,h.bi,d0x0,d3x0]
      ·linarith only[z0x0,h.pay.floor,ez,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d0x0,h.limit]
      ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,d0x0,h.limit,re]
      ·linarith only[z0x0,h.q.hv.2,d2x2,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d0x0]
      ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d0x0,h.limit]
      ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d0x0,h.limit]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d0x0]
      ·exfalso;linarith only[d2x1,d3x0]
      ·linarith only[z0x0,ez,erz,h.q.hL,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,d2x3,h.bi,d0x0,d3x0,re]
      ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,d2x3,h.bi,d0x0,h.limit]
      ·linarith only[z0x0,ez,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,d0x0,h.limit,hz.hw]
      ·linarith only[z0x0,ez,h.q.hv.2,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,d2x3,h.bi,d0x0,hz.hw]
      ·linarith only[z0x0,ez,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d0x0,h.limit,hz.hw]
      ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d0x0,h.limit]
     ·linarith only[z0x0,ez,h.q.hv.2,d2x2,erz,h.q.hL,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,d2x3,h.bi,d0x0]
     ·rcases h.neg hz with d3x0|⟨d3x0,d3x1⟩
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d0x0]
       ·exfalso;linarith only[d2x1,d4x0]
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exfalso;linarith only[d5x0,d0x0]
        ·exfalso;linarith only[d2x1,d5x0]
        ·linarith only[z0x0,ezr,erz,h.q.hL,d4x0,h.pay.pole.1,h.cz,h.q.hr,un,h.q.hc,h.q.hX,z0x1,d2x3,h.bi,d5x0,re]
        ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d5x0,h.cz,h.q.hv.1,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,d2x3,h.bi,d0x0,h.limit]
        ·linarith only[z0x0,ez,erz,h.q.hL,d5x1,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d0x0,h.limit]
        ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d5x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,d2x3,h.bi,d0x0]
        ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d5x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d0x0,h.limit]
        ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d5x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d0x0,h.limit]
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exfalso;linarith only[d5x0,d0x0]
        ·exfalso;linarith only[d2x1,d5x0]
        ·linarith only[z0x0,ezr,erz,h.q.hL,d4x0,h.pay.pole.1,h.cz,h.q.hr,un,h.q.hc,h.q.hX,z0x1,d2x3,h.bi,d5x0,re]
        ·linarith only[z0x0,ez,erz,h.q.hL,d5x0,d4x0,h.cz,h.q.hv.1,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d0x0,h.limit]
        ·linarith only[z0x0,ez,h.q.hv.2,erz,h.q.hL,d5x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,d0x0,h.limit]
        ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d5x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,d2x3,h.bi,d0x0]
        ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d5x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,d0x0,h.limit,hz.hw]
        ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d5x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d0x0,h.limit]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,d2x3,h.bi,d0x0]
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exfalso;linarith only[d5x0,d0x0]
        ·exfalso;linarith only[d2x1,d5x0]
        ·linarith only[z0x0,ezr,erz,h.q.hL,d4x0,h.pay.pole.1,h.cz,h.q.hr,un,h.q.hc,h.q.hX,z0x1,d2x3,h.bi,d5x0,re]
        ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d5x0,d4x0,h.cz,h.q.hv.1,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d0x0,h.limit]
        ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d5x1,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,d0x0,h.limit,hz.hw]
        ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d5x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,d2x3,h.bi,d0x0]
        ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d5x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,d0x0,h.limit,hz.hw]
        ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d5x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d0x0,h.limit]
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exfalso;linarith only[d5x0,d0x0]
        ·exfalso;linarith only[d2x1,d5x0]
        ·linarith only[z0x0,ezr,erz,h.q.hL,d4x0,h.pay.pole.1,h.cz,h.q.hr,un,h.q.hc,h.q.hX,z0x1,d2x3,h.bi,d5x0,re]
        ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d5x0,d4x0,h.cz,h.q.hv.1,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d0x0,h.limit]
        ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d5x1,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d0x0,h.limit]
        ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d5x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,d2x3,h.bi,d0x0]
        ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d5x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d0x0,h.limit]
        ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d5x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d0x0,h.limit]
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d0x0]
       ·exfalso;linarith only[d2x1,d4x0]
       ·linarith only[z0x0,ezr,h.q.hL,d4x0,h.q.hi,h.pay.pole.1,h.cz,h.q.hv.1,h.q.hr,un,h.q.hc,h.q.hX,z0x1,h.bi,h.limit,d3x0]
       ·linarith only[z0x0,ezr,ez,h.q.hL,d4x1,h.pay.pole.1,h.cz,h.q.hr,un,h.q.hc,h.q.hX,z0x1,h.bi,h.limit,re,d3x0]
       ·linarith only[z0x0,ezr,ue,h.q.hL,d4x0,h.pay.pole.1,h.cz,h.q.ha,h.q.hr,un,h.q.hc,h.q.hX,z0x1,h.bi,re,d3x0]
       ·linarith only[z0x0,ezr,ez,h.q.hL,d4x0,h.pay.pole.1,h.cz,h.q.hr,un,h.q.hc,h.q.hX,z0x1,h.bi,h.limit,re,d3x0]
       ·linarith only[z0x0,ezr,ez,h.q.hL,d4x0,h.pay.pole.1,h.cz,h.q.hr,un,h.q.hc,h.q.hX,z0x1,h.bi,h.limit,re,d3x0]
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d0x0]
      ·exfalso;linarith only[d2x1,d3x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d0x0]
       ·exfalso;linarith only[d2x1,d4x0]
       ·linarith only[z0x0,ezr,d2x2,erz,h.q.hL,h.pay.pole.1,h.cz,h.q.hv.1,h.q.hr,un,h.q.hc,h.q.hX,z0x1,d2x3,h.bi,d4x0]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,d2x3,h.bi,d0x0,h.limit]
       ·linarith only[z0x0,ez,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d0x0,h.limit]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,d2x3,h.bi,d0x0]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d0x0,h.limit]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d0x0,h.limit]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d0x0]
       ·exfalso;linarith only[d2x1,d4x0]
       ·linarith only[z0x0,ezr,ez,erz,h.q.hL,h.pay.pole.1,h.cz,h.q.hv.1,h.q.hr,un,h.q.hc,h.q.hX,z0x1,d2x3,h.bi,d4x0]
       ·linarith only[z0x0,ez,erz,h.q.hL,d4x0,d3x0,h.cz,h.q.hv.1,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d0x0,h.limit]
       ·linarith only[z0x0,ez,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,d0x0,h.limit]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,d2x3,h.bi,d0x0]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,d0x0,h.limit,hz.hw]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d0x0,h.limit]
      ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,d2x3,h.bi,d0x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d0x0]
       ·exfalso;linarith only[d2x1,d4x0]
       ·linarith only[z0x0,ezr,ez,erz,h.q.hL,h.cz,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,d2x3,h.bi,d0x0,d4x0,re]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,d3x0,h.cz,h.q.hv.1,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d0x0,h.limit]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x1,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,d0x0,h.limit,hz.hw]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,d2x3,h.bi,d0x0]
       ·linarith only[z0x0,ez,h.q.hv.2,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,d0x0,h.limit,hz.hw]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d0x0,h.limit]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d0x0]
       ·exfalso;linarith only[d2x1,d4x0]
       ·linarith only[z0x0,ezr,ez,erz,h.q.hL,h.cz,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,d2x3,h.bi,d0x0,d4x0,re]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,d3x0,h.cz,h.q.hv.1,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d0x0,h.limit]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x1,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d0x0,h.limit]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,d2x3,h.bi,d0x0]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d0x0,h.limit]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d0x0,h.limit]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·linarith only[z0x0,h.pay.floor,ezr,h.q.hv.2,av,erz,h.q.hL,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,d1x1,h.bi]
  ·linarith only[z0x0,h.pay.floor,ezr,ez,av,erz,h.q.hL,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,z0x1,h.q.hX,z0x2,rb,h.bi]
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exfalso;linarith only[d1x0,h.so,h.q.hv.2,h.b0,h.q.hv.1,h.q.he.1,z0x0,az,hz.hw]
    ·exfalso;linarith only[d1x0,d0x0]
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·exfalso;linarith only[d2x0,d0x0]
     ·linarith only[ez,h.q.hv.2,h.q.hL,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,z0x0,ut,d1x0,h.bi,d0x0,h.limit,d2x1]
     ·linarith only[h.q.hv.2,erz,h.q.hL,h.cz,h.q.hv.1,h.q.he.1,h.q.hc,h.q.hX,z0x1,z0x0,ut,d1x0,d2x3,h.bi,d0x0,h.limit]
     ·linarith only[ez,erz,h.q.hL,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,z0x0,ut,d2x3,h.bi,d0x0,h.limit,hz.hw]
     ·linarith only[ez,h.q.hv.2,d2x2,erz,h.q.hL,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,z0x0,ut,d2x3,h.bi,d0x0]
     ·linarith only[ezr,ez,h.q.hL,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,z0x0,ut,d1x0,d2x3,h.bi,d0x0,h.limit]
     ·linarith only[ez,h.q.hv.2,erz,h.q.hL,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,z0x0,ut,d2x3,h.bi,d0x0,h.limit]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·linarith only[h.pay.floor,ezr,h.q.hv.2,av,erz,h.q.hL,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,z0x0,d1x1,h.bi]
  ·linarith only[z0x0,ez,h.q.hL,z0x1,kwz,h.pay.pole.1,h.cz,un,h.q.hc,h.pay.pos,z0x2,kz,h.bi,uk,h.q.he.2]
  ·linarith only[z0x0,ez,h.q.hL,kwz,h.pay.pole.1,un,h.q.hc,h.pay.pos,z0x1,h.q.hX,z0x2,kz,h.bi,uk,h.q.he.2]
  ·rcases splitGap53 h.q.hp (by decide) (15) with d0x0|d0x0
   ·exfalso;linarith only[ez,kwz,h.q.hv.1,z0x0,d0x0]
   ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases splitMultiple53 hb0 (by decide) (-3) with d2x0|d2x0
     ·linarith only[ez,z0x1,h.so,h.q.hL,kwz,h.pay.pole.1,h.cz,h.q.hv.1,h.q.hc,h.pay.pos,h.q.hX,d2x0,h.bi,d1x0,h.q.he.2]
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
       ·exfalso;linarith only[d3x0,d4x0,d1x0]
       ·rcases step53 w (0) with d5x0|d5x0
        ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
         ·linarith only[z0x1,h.q.hL,kwz,h.q.hi,h.cz,h.q.hc,h.pay.pos,h.q.hX,d0x0,d4x0,d2x0,h.bi,d6x0,d1x0,d5x0]
         ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d6x0
          exfalso;linarith only[d3x0,d6x4]
        ·linarith only[ez,d5x0,z0x1,h.so,h.q.hL,h.cz,h.q.hv.1,h.q.hc,h.pay.pos,h.q.hX,d4x0,z0x0,h.bi,d1x0,h.q.he.2]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·rcases step53 w (0) with d6x0|d6x0
         ·linarith only[z0x1,h.q.hL,kwz,h.q.hi,h.pay.pole.1,h.cz,h.q.hc,h.pay.pos,h.q.hX,d0x0,d2x0,h.bi,d5x0,d1x0,d6x0]
         ·linarith only[ez,d6x0,z0x1,h.so,h.q.hv.2,h.q.hL,h.pay.pole.1,h.cz,h.q.hv.1,h.q.hc,h.pay.pos,h.q.hX,z0x0,d4x0,ay,d3x1,d1x0]
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d5x0
         linarith only[d5x0,ve,z0x1,h.q.hv.2,h.q.hL,h.pay.pole.1,h.cz,h.q.hc,h.pay.pos,h.q.hX,d0x0,kz,z0x0,h.bi,d1x0]
       ·rcases step53 w (0) with d5x0|d5x0
        ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
         ·linarith only[z0x1,h.q.hL,kwz,h.q.hi,h.pay.pole.1,h.cz,h.q.hc,h.pay.pos,h.q.hX,d0x0,d2x0,h.bi,d6x0,d1x0,d5x0]
         ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d6x0
          exfalso;linarith only[d6x1,d4x0,ya]
        ·rcases step53 k (0) with d6x0|d6x0
         ·linarith only[ez,d5x0,z0x1,h.so,h.q.hL,h.pay.pole.1,h.cz,h.q.hv.1,h.q.hc,h.pay.pos,h.q.hX,z0x0,h.bi,d6x0,d1x0]
         ·linarith only[ez,d6x0,d5x0,z0x1,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,h.q.hc,h.pay.pos,h.q.hX,z0x0,h.bi,d1x0,h.q.he.2]
      ·linarith only[h.pay.floor,ez,z0x1,h.so,d3x1,d3x2,h.q.hL,h.pay.pole.1,h.cz,h.q.hv.1,h.q.hc,h.q.hX,z0x0,h.bi,d1x0,h.q.he.2]
      ·linarith only[ez,z0x1,h.so,d3x1,d3x2,h.q.hL,h.pay.pole.1,h.cz,h.q.hv.1,h.q.hc,h.q.hX,z0x0,d3x3,h.bi,d1x0,h.q.he.2]
      ·linarith only[h.pay.floor,ez,z0x1,h.so,d3x1,d3x2,h.q.hL,h.pay.pole.1,h.cz,h.q.hv.1,h.q.hc,h.q.hX,z0x0,h.bi,d1x0,h.q.he.2]
      ·linarith only[ez,z0x1,h.so,d3x1,d3x2,h.q.hL,h.pay.pole.1,h.cz,h.q.hv.1,h.q.hc,h.q.hX,z0x0,d3x3,h.bi,d1x0,h.q.he.2]
      ·linarith only[ez,z0x1,h.so,d3x1,d3x2,h.q.hL,h.pay.pole.1,h.cz,h.q.hv.1,h.q.hc,h.q.hX,z0x0,d3x3,h.bi,d1x0,h.q.he.2]
    ·rcases h.fix with d2x0|⟨d2x0,d2x1,d2x2⟩
     ·exfalso;linarith only[d1x1,d2x0]
     ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
      ·exfalso;linarith only[d1x1,d3x0]
      ·rcases step53 T (10) with d4x0|d4x0
       ·linarith only[ez,z0x1,h.q.hL,h.cz,h.q.hc,h.pay.pos,d1x0,d1x2,h.q.hX,z0x0,d3x1,h.bi,d4x0,d2x1,uk,h.q.he.2]
       ·rcases splitGap53 h.modT (by decide) (2) with d5x0|d5x0
        ·exfalso;linarith only[d4x0,d5x0,um]
        ·linarith only[ez,z0x1,h.q.hL,h.cz,h.q.hc,h.pay.pos,d1x0,h.q.hX,d0x0,d5x0,z0x0,h.bi,d2x1,uk,h.q.he.2]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·linarith only[z0x1,h.so,h.q.hv.2,h.q.hL,h.cz,h.q.hv.1,h.pay.pos,hg,h.q.hX,ut,d0x0,cm,h.bi,uk,um,h.q.he.2]
   ·linarith only[z0x1,d0x0,h.so,h.q.hv.2,av,h.q.hL,h.pay.pole.1,h.cz,h.q.ha,h.q.hv.1,h.pay.pos,hg,h.q.hX,z0x0,cm,h.bi,h.q.he.2]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.so,h.q.hv.2,h.q.hL,h.cz,h.q.hv.1,h.pay.pos,hg,h.q.hX,z0x2,ut,z0x1,d0x0,cm,h.bi,um,h.q.he.2]
   ·linarith only[d0x0,h.so,h.q.hv.2,av,h.q.hL,h.pay.pole.1,h.cz,h.q.ha,h.q.hv.1,h.pay.pos,hg,h.q.hX,z0x2,z0x1,cm,h.bi,h.q.he.2]
  ·rcases hf with d0x0|d0x0
   ·linarith only[z0x0,h.so,h.q.hv.2,h.cz,z0x1,h.q.hv.1,h.pay.pos,hg,h.q.hX,z0x2,ut,d0x0,cm,h.bi,um,h.q.he.2]
   ·linarith only[z0x0,her,d0x0,ie,av,h.pay.pole.1,h.cz,z0x1,h.q.hv.1,h.q.he.1,h.pay.pos,hg,h.q.hX,z0x2,cm,h.bi,ef]
  ·linarith only[h.pay.floor,her,h.q.hv.2,av,uv,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,h.q.hX,z0x1,z0x0,cm,h.bi,gr,h.q.he.2,hw]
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
    ·linarith only[hk,h.so,h.q.hv.2,av,hX,h.pay.pole.1,h.cz,hL,h.q.ha,h.q.hv.1,h.q.hc,h.pay.pos,hg,wax1,d0x0,h.bi,wax0,h.q.he.2]
    ·linarith only[hk,h.so,h.q.hv.2,hX,h.cz,hL,h.q.hv.1,h.q.hc,h.pay.pos,hg,wax1,ut,d0x0,h.bi,wax0,um,h.q.he.2]
   ·rcases nu with d0x0|d0x0
    ·linarith only[hk,h.so,h.q.hv.2,av,h.pay.pole.1,h.cz,wax2,h.q.ha,h.q.hv.1,h.q.hc,h.pay.pos,hg,wax3,wax1,d0x0,h.bi,wax0,h.q.he.2]
    ·linarith only[hk,h.so,h.q.hv.2,h.cz,wax2,h.q.hv.1,h.q.hc,h.pay.pos,hg,wax3,wax1,ut,d0x0,h.bi,wax0,um,h.q.he.2]
   ·rcases nu with d0x0|d0x0
    ·linarith only[hk,h.so,h.q.hv.2,av,h.pay.pole.1,h.cz,h.q.ha,h.q.hv.1,h.q.hc,h.pay.pos,hg,wax2,wax1,d0x0,wax3,h.bi,wax0,h.q.he.2]
    ·linarith only[hk,h.so,h.q.hv.2,h.cz,h.q.hv.1,h.q.hc,h.pay.pos,hg,wax2,wax1,ut,wax3,d0x0,h.bi,wax0,um,h.q.he.2]
   ·linarith only[g0x0,h.so,ie,h.pay.pole.1,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.pay.pos,ur,wax1,hs,wax0,wax2,h.bi,re]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[hk,y,h.so,ie,av,hX,h.pay.pole.1,h.cz,h.q.ha,h.q.hv.1,h.pay.pos,g0x0,d0x0,cm,lmu,xmu,h.bi,h.q.he.2]
   ·linarith only[hk,y,h.so,h.q.hv.2,ie,ue,h.cz,h.pay.pos,g0x0,ut,d0x0,cm,lmu,xmu,h.bi,uk,re]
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
   ·exfalso;linarith only[wax0,high.eq,h.so,h.q.hv.2,hw,h.b0,h.q.hv.1,h.q.ha,hg]
   ·exfalso;linarith only[wax0,high.eq,h.so,h.q.hv.2,hw,h.b0,h.q.hv.1,h.q.ha,hg]
   ·linarith only[wax0,high.eq,h.so,h.q.hv.2,ie,av,hw,la,h.cz,wax1,h.q.hv.1,h.q.hc,h.pay.pos,hg,h.q.hX,wax2,ut]
   ·linarith only[wax0,high.eq,h.so,h.q.hv.2,ie,av,la,h.q.hL,h.cz,h.q.hv.1,h.q.hc,h.pay.pos,hg,h.q.hX,wax1,ut,h.bi]
   ·linarith only[wax0,high.eq,h.so,h.q.hv.2,ie,av,la,wax2,h.cz,wax1,h.q.hv.1,h.q.hc,h.pay.pos,hg,wax3,ut,h.bi]
   ·rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases step53 r (44) with d1x0|d1x0
     ·exfalso;linarith only[wax0,high.eq,h.so,h.q.hv.2,h.b0,h.q.hv.1,h.q.ha,hg,d1x0]
     ·linarith only[wax0,high.eq,d1x0,h.so,la,h.q.hL,h.pay.pole.1,h.cz,wax1,h.q.hv.1,h.q.hc,h.pay.pos,hg,wax2,h.bi,d0x0,h.q.he.2]
    ·linarith only[wax0,high.eq,h.so,h.q.hv.2,h.q.hL,h.cz,wax1,h.q.hv.1,h.q.hc,h.pay.pos,d0x1,d0x2,hg,wax2,h.bi,um,h.q.he.2]
   ·linarith only[wax0,g0x0,high.eq,lm,h.pay.floor,h.q.hv.2,ie,av,h.pay.pole.1,h.cz,wax1,h.q.hv.1,h.q.hc,h.q.hX,wax2,h.bi,high.w2]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exfalso;linarith only[d0x0,d1x0]
      ·linarith only[g0x0,high.eq,lm,h.pay.floor,h.q.hv.2,ie,av,h.q.hL,h.cz,h.q.hv.1,h.q.hc,h.q.hX,wax1,wax0,d1x1,h.bi,high.w2]
     ·rcases splitGap53 h.q.hp (by decide) (20) with d1x0|d1x0
      ·exfalso;linarith only[lm,h.q.hv.2,h.q.hv.1,h.q.ha,hg,d1x0,h.q.he.2]
      ·linarith only[g0x0,high.eq,ie,h.q.hL,d0x1,h.cz,h.q.hc,h.q.hX,wax1,d1x0,ut,wax0,d0x2,d0x3,h.bi,d0x0,high.w2]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·linarith only[g0x0,high.eq,lm,h.q.hL,h.cz,h.q.hc,d0x1,h.q.hX,wax1,ut,high.w5,wax0,d0x3,h.bi,d0x0,d1x0,h.q.he.2]
      ·exfalso;linarith only[d1x0,d1x1,h.q.hi,d0x2,h.q.he.2,high.w2]
     ·linarith only[g0x0,high.eq,lm,h.q.hv.2,ie,h.q.hL,h.cz,h.q.hv.1,h.q.hc,h.q.hX,wax1,ut,wax0,d0x1,d0x3,h.bi,d0x0]
     ·linarith only[g0x0,high.eq,lm,h.q.hv.2,ie,h.q.hL,h.cz,h.q.hv.1,h.q.hc,h.q.hX,wax1,ut,wax0,d0x1,d0x3,h.bi,d0x0]
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·linarith only[g0x0,high.eq,lm,h.pay.floor,d0x1,h.q.hv.2,ie,av,h.q.hL,h.cz,h.q.hv.1,h.q.hc,h.q.hX,wax1,ge8,h.bi,high.w2]
     ·linarith only[g0x0,high.eq,h.q.hv.2,h.q.hL,d0x1,h.cz,h.q.ha,h.q.hc,h.q.hX,wax1,ut,ge8,d0x2,d0x3,h.bi,d0x0,h.q.he.2]
     ·linarith only[g0x0,high.eq,lm,h.q.hv.2,h.q.hL,h.cz,h.q.hc,d0x1,h.q.hX,wax1,ut,high.w5,ge8,d0x3,h.bi,d0x0,h.q.he.2]
     ·linarith only[g0x0,high.eq,lm,h.q.hv.2,ie,h.q.hL,h.cz,h.q.hv.1,h.q.hc,h.q.hX,wax1,ut,ge8,d0x1,d0x3,h.bi,d0x0]
     ·linarith only[g0x0,high.eq,lm,h.q.hv.2,ie,h.q.hL,h.cz,h.q.hv.1,h.q.hc,h.q.hX,wax1,ut,ge8,d0x1,d0x3,h.bi,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[g0x0,high.eq,g0x1,h.so,h.q.hv.2,ie,av,la,h.q.hL,h.cz,h.q.hv.1,h.pay.pos,h.q.hX,y,ut,d0x0,h.bi]
   ·linarith only[d0x0,g0x0,high.eq,g0x1,h.so,h.q.hv.2,ie,av,la,h.cz,d0x1,h.q.hv.1,h.pay.pos,h.q.hX,y,ut,h.bi]
   ·linarith only[g0x0,high.eq,g0x1,lm,h.q.hv.2,av,h.q.hL,h.pay.pole.1,h.cz,h.q.ha,h.pay.pos,h.q.hX,y,d0x0,h.bi,h.q.he.2,high.w2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[g0x0,high.eq,h.so,h.q.hv.2,ie,av,la,h.q.hL,h.cz,h.q.hv.1,h.pay.pos,h.q.hX,y,g0x1,ut,d0x0,h.bi]
   ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases splitGap53 h.q.hp (by decide) (63) with d2x0|d2x0
     ·exfalso;linarith only[g0x0,lm,h.q.hv.2,h.q.hv.1,h.q.ha,d2x0,h.q.he.2]
     ·linarith only[g0x0,high.eq,lm,h.so,ie,d0x2,h.pay.pole.1,h.cz,d0x1,h.q.ha,h.q.he.1,h.pay.pos,y,d2x0,g0x1,h.bi,d1x0]
    ·linarith only[d0x0,g0x0,high.eq,h.so,h.q.hv.2,d0x2,h.cz,d0x1,h.q.hv.1,h.pay.pos,d1x1,d1x2,y,g0x1,h.bi,um,h.q.he.2]
   ·linarith only[g0x0,high.eq,lm,h.pay.floor,h.q.hv.2,ie,av,h.q.hL,h.pay.pole.1,h.cz,h.q.hv.1,h.q.hX,y,d0x0,g0x1,h.bi,high.w2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[high.eq,lm,h.q.hv.2,ie,av,la,h.q.hL,h.cz,h.q.hv.1,h.pay.pos,h.q.hX,y,ut,g0x1,cm,h.bi,high.w2]
theorem cashF64x68p25939a5650:Rules53 .f 64 ⟨1640108357,1207042374,-1740671180,389589183,983935214,-1373508397,-121789568,0,266501138,1379376942,27907958,80638273,-695535570,100,48419587,15050780,15223696⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -64 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[t0,ezr,h.so,erz,ue,h.q.hi,h.pay.pole.1,h.cz,l0,x0,y0,un,h.q.hc,h.pay.pos,h.bi]
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·linarith only[d1x0,h.q.hv.2,erz,h.q.hL,h.cz,h.q.hv.1,h.q.he.1,h.q.hc,h.pay.pos,t0,h.q.hX,y0,ut,az,h.bi,d0x0]
    ·exfalso;linarith only[d1x0,d0x0]
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·exfalso;linarith only[d2x0,d0x0]
     ·linarith only[ezr,ez,h.q.hL,h.pay.pole.1,h.cz,h.q.hv.1,un,h.q.hc,t0,h.q.hX,y0,d1x0,h.bi,h.limit,d2x1,h.q.he.2]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d0x0]
      ·exfalso;linarith only[d2x1,d3x0]
      ·linarith only[h.q.hv.2,erz,h.q.hL,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,t0,h.q.hX,y0,ut,d2x3,h.bi,d0x0,d3x0]
      ·linarith only[ez,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,t0,h.q.hX,y0,ut,h.bi,d0x0,h.limit]
      ·linarith only[ezr,h.q.hv.2,erz,h.q.hL,d3x0,h.pay.pole.1,h.cz,h.q.hv.1,h.q.hr,un,h.q.hc,t0,h.q.hX,y0,h.bi,h.limit]
      ·linarith only[h.q.hv.2,d2x2,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,t0,h.q.hX,y0,ut,h.bi,d0x0]
      ·linarith only[ezr,h.q.hv.2,erz,h.q.hL,d3x0,h.pay.pole.1,h.cz,h.q.hv.1,un,h.q.he.1,h.q.hc,t0,h.q.hX,y0,h.bi,h.limit]
      ·linarith only[ezr,h.q.hv.2,erz,h.q.hL,d3x0,h.pay.pole.1,h.cz,h.q.hv.1,un,h.q.he.1,h.q.hc,t0,h.q.hX,y0,h.bi,h.limit]
     ·rcases h.zero66 with d3x0|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d0x0]
      ·exfalso;linarith only[d2x1,d3x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d0x0]
       ·exfalso;linarith only[d2x1,d4x0]
       ·rcases h.zero67 with d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exfalso;linarith only[d5x0,d0x0]
        ·exfalso;linarith only[d2x1,d5x0]
        ·linarith only[erz,h.q.hL,d5x0,h.cz,h.q.hr,h.q.he.1,h.q.hc,t0,h.q.hX,y0,ut,d2x3,h.bi,d0x0,d4x0,hz.hw]
        ·linarith only[ezr,erz,h.q.hL,d5x1,h.cz,h.q.hr,h.q.hc,t0,h.q.hX,y0,ut,d2x3,h.bi,d0x0,d4x0,d3x0]
        ·linarith only[ezr,erz,h.q.hL,d5x0,h.cz,h.q.hr,h.q.hc,t0,h.q.hX,y0,ut,d2x3,h.bi,d0x0,d4x0,d3x0]
        ·linarith only[ezr,erz,h.q.hL,d5x0,h.cz,h.q.hr,h.q.hc,t0,h.q.hX,y0,ut,d2x3,h.bi,d0x0,d4x0,d3x0]
        ·linarith only[ezr,erz,h.q.hL,d5x0,h.cz,h.q.hr,h.q.hc,t0,h.q.hX,y0,ut,d2x3,h.bi,d0x0,d4x0,d3x0]
       ·linarith only[h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hr,h.q.he.1,h.q.hc,t0,h.q.hX,y0,ut,h.bi,d0x0,h.limit,hz.hw]
       ·linarith only[h.q.hv.2,erz,h.q.hL,d4x1,d4x0,h.cz,h.q.hr,h.q.hc,t0,h.q.hX,y0,ut,h.bi,d0x0,h.limit,d3x0]
       ·linarith only[h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,t0,h.q.hX,y0,ut,d2x3,h.bi,d0x0,d3x0]
       ·linarith only[h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,t0,h.q.hX,y0,ut,h.bi,d0x0,h.limit,d3x0]
       ·linarith only[h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,t0,h.q.hX,y0,ut,h.bi,d0x0,h.limit,d3x0]
      ·linarith only[ezr,erz,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,h.q.hv.1,un,h.q.hc,t0,h.q.hX,y0,d2x3,h.bi,d3x0,h.q.he.2]
     ·linarith only[ez,d2x2,erz,h.q.hL,h.cz,h.q.hv.1,h.q.hr,h.q.hc,t0,h.q.hX,y0,ut,d2x3,h.bi,d0x0,re]
     ·rcases h.neg hz with d3x0|⟨d3x0,d3x1⟩
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases h.zero67 with d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exfalso;linarith only[d5x0,d0x0]
        ·exfalso;linarith only[d2x1,d5x0]
        ·rcases h.zero67plus with d6x0|d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·exfalso;linarith only[d6x0,d0x0]
         ·exfalso;linarith only[d2x1,d6x0]
         ·linarith only[erz,h.q.hL,d5x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,t0,h.q.hX,y0,ut,d2x3,h.bi,d0x0,d6x0]
         ·linarith only[h.q.hv.2,erz,h.q.hL,d6x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,t0,h.q.hX,y0,ut,h.bi,d0x0,h.limit]
         ·linarith only[h.q.hv.2,erz,h.q.hL,d6x1,h.cz,h.q.hv.1,h.q.hr,h.q.hc,t0,h.q.hX,y0,ut,h.bi,d0x0,h.limit,re]
         ·linarith only[h.q.hv.2,erz,h.q.hL,d6x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,t0,h.q.hX,y0,ut,d2x3,h.bi,d0x0]
         ·linarith only[ez,erz,h.q.hL,d6x0,h.cz,h.q.hv.1,h.q.he.1,h.q.hc,t0,h.q.hX,y0,ut,h.bi,d0x0,h.limit,re]
         ·linarith only[ez,erz,h.q.hL,d6x0,h.cz,h.q.hc,t0,h.q.hX,y0,ut,h.bi,d0x0,h.limit,d4x0,re,hz.hw]
        ·rcases h.zero67plus with d6x0|d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·exfalso;linarith only[d6x0,d0x0]
         ·exfalso;linarith only[d2x1,d6x0]
         ·linarith only[erz,h.q.hL,d5x1,d5x0,h.cz,h.q.hr,h.q.hc,t0,h.q.hX,y0,ut,h.bi,d0x0,d6x0,d4x0,re]
         ·linarith only[h.q.hv.2,erz,h.q.hL,d6x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,t0,h.q.hX,y0,ut,h.bi,d0x0,h.limit]
         ·linarith only[ez,erz,h.q.hL,d6x1,d6x0,h.cz,h.q.hr,h.q.hc,t0,h.q.hX,y0,ut,h.bi,d0x0,h.limit,d4x0]
         ·linarith only[h.q.hv.2,erz,h.q.hL,d6x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,t0,h.q.hX,y0,ut,d2x3,h.bi,d0x0,hz.hw]
         ·linarith only[ez,erz,h.q.hL,d6x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,t0,h.q.hX,y0,ut,h.bi,d0x0,h.limit]
         ·linarith only[ez,h.q.hv.2,erz,h.q.hL,d6x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,t0,h.q.hX,y0,ut,h.bi,d0x0,h.limit]
        ·linarith only[h.q.hv.2,erz,h.q.hL,d5x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,t0,h.q.hX,y0,ut,d2x3,h.bi,d0x0]
        ·rcases h.zero67plus with d6x0|d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·exfalso;linarith only[d6x0,d0x0]
         ·exfalso;linarith only[d2x1,d6x0]
         ·linarith only[erz,h.q.hL,d5x0,h.cz,h.q.hr,h.q.hc,t0,h.q.hX,y0,ut,d2x3,h.bi,d0x0,d6x0,d4x0,re]
         ·linarith only[ez,erz,h.q.hL,d6x0,h.cz,h.q.hv.1,h.q.he.1,h.q.hc,t0,h.q.hX,y0,ut,h.bi,d0x0,h.limit,re]
         ·linarith only[ez,erz,h.q.hL,d6x1,d6x0,h.cz,h.q.hr,h.q.hc,t0,h.q.hX,y0,ut,h.bi,d0x0,h.limit,d4x0]
         ·linarith only[h.q.hv.2,erz,h.q.hL,d6x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,t0,h.q.hX,y0,ut,d2x3,h.bi,d0x0]
         ·linarith only[ez,h.q.hv.2,erz,h.q.hL,d6x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,t0,h.q.hX,y0,ut,h.bi,d0x0,h.limit]
         ·linarith only[ez,h.q.hv.2,erz,h.q.hL,d6x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,t0,h.q.hX,y0,ut,h.bi,d0x0,h.limit]
        ·rcases h.zero67plus with d6x0|d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·exfalso;linarith only[d6x0,d0x0]
         ·exfalso;linarith only[d2x1,d6x0]
         ·linarith only[erz,h.q.hL,d5x0,h.cz,h.q.hr,h.q.hc,t0,h.q.hX,y0,ut,d2x3,h.bi,d0x0,d6x0,d4x0,re]
         ·linarith only[ez,erz,h.q.hL,d6x0,h.cz,h.q.hc,t0,h.q.hX,y0,ut,h.bi,d0x0,h.limit,d4x0,re,hz.hw]
         ·linarith only[ez,erz,h.q.hL,d6x1,d6x0,h.cz,h.q.hr,h.q.hc,t0,h.q.hX,y0,ut,h.bi,d0x0,h.limit,d4x0]
         ·linarith only[h.q.hv.2,erz,h.q.hL,d6x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,t0,h.q.hX,y0,ut,d2x3,h.bi,d0x0]
         ·linarith only[ez,h.q.hv.2,erz,h.q.hL,d6x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,t0,h.q.hX,y0,ut,h.bi,d0x0,h.limit]
         ·linarith only[ez,h.q.hv.2,erz,h.q.hL,d6x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,t0,h.q.hX,y0,ut,h.bi,d0x0,h.limit]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        linarith only[d4x1,d4x0,ve,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,d3x0,h.q.hc,vr,t0,h.q.hX,y0,d2x3,h.bi,d4x5]
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d0x0]
       ·exfalso;linarith only[d2x1,d4x0]
       ·linarith only[ezr,h.q.hL,d4x0,h.q.hi,h.pay.pole.1,h.cz,h.q.hr,un,h.q.he.1,h.q.hc,t0,h.q.hX,y0,h.bi,h.limit,d3x0]
       ·linarith only[ezr,ue,h.q.hL,d4x1,h.pay.pole.1,h.cz,h.q.hr,un,h.q.he.1,h.q.hc,t0,h.q.hX,y0,h.bi,h.limit,d3x0]
       ·linarith only[ezr,h.q.hL,d4x0,h.q.hi,h.pay.pole.1,h.cz,h.q.ha,h.q.hr,un,h.q.he.1,h.q.hc,t0,h.q.hX,y0,h.bi,d3x0]
       ·linarith only[ezr,ue,h.q.hL,d4x0,h.pay.pole.1,h.cz,h.q.hr,un,h.q.he.1,h.q.hc,t0,h.q.hX,y0,h.bi,h.limit,d3x0]
       ·linarith only[ezr,ue,h.q.hL,d4x0,h.pay.pole.1,h.cz,h.q.hr,un,h.q.he.1,h.q.hc,t0,h.q.hX,y0,h.bi,h.limit,d3x0]
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d0x0]
      ·exfalso;linarith only[d2x1,d3x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d0x0]
       ·exfalso;linarith only[d2x1,d4x0]
       ·linarith only[erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,t0,h.q.hX,y0,ut,d2x3,h.bi,d0x0,d4x0]
       ·linarith only[ez,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,t0,h.q.hX,y0,ut,h.bi,d0x0,h.limit]
       ·linarith only[ezr,ez,erz,h.q.hL,d4x0,h.pay.pole.1,h.cz,h.q.hv.1,h.q.hr,un,h.q.hc,t0,h.q.hX,y0,h.bi,h.limit]
       ·linarith only[ez,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,t0,h.q.hX,y0,ut,d2x3,h.bi,d0x0]
       ·linarith only[h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,t0,h.q.hX,y0,ut,h.bi,d0x0,h.limit,re]
       ·linarith only[ezr,ez,erz,h.q.hL,d4x0,h.pay.pole.1,h.cz,un,h.q.he.1,h.q.hc,t0,h.q.hX,y0,h.bi,h.limit,hz.hw]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d0x0]
       ·exfalso;linarith only[d2x1,d4x0]
       ·linarith only[ezr,erz,h.q.hL,d3x1,h.pay.pole.1,h.cz,h.q.hv.1,h.q.hr,h.q.hc,t0,h.q.hX,y0,ut,d2x3,h.bi,d4x0]
       ·linarith only[ez,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,t0,h.q.hX,y0,ut,h.bi,d0x0,h.limit]
       ·linarith only[ez,h.q.hv.2,erz,h.q.hL,d4x1,h.cz,h.q.hv.1,h.q.hr,h.q.hc,t0,h.q.hX,y0,ut,h.bi,d0x0,h.limit]
       ·linarith only[h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,t0,h.q.hX,y0,ut,d2x3,h.bi,d0x0,hz.hw]
       ·linarith only[ez,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,t0,h.q.hX,y0,ut,h.bi,d0x0,h.limit]
       ·linarith only[ez,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,t0,h.q.hX,y0,ut,h.bi,d0x0,h.limit]
      ·linarith only[ez,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,t0,h.q.hX,y0,ut,d2x3,h.bi,d0x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d0x0]
       ·exfalso;linarith only[d2x1,d4x0]
       ·linarith only[ezr,erz,h.q.hL,d3x0,h.cz,h.q.hr,h.q.hc,t0,h.q.hX,y0,ut,d2x3,h.bi,d0x0,d4x0,re]
       ·linarith only[ez,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,t0,h.q.hX,y0,ut,h.bi,d0x0,h.limit]
       ·linarith only[ez,h.q.hv.2,erz,h.q.hL,d4x1,h.cz,h.q.hv.1,h.q.hr,h.q.hc,t0,h.q.hX,y0,ut,h.bi,d0x0,h.limit]
       ·linarith only[h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,t0,h.q.hX,y0,ut,d2x3,h.bi,d0x0]
       ·linarith only[ez,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,t0,h.q.hX,y0,ut,h.bi,d0x0,h.limit]
       ·linarith only[ez,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,t0,h.q.hX,y0,ut,h.bi,d0x0,h.limit]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d0x0]
       ·exfalso;linarith only[d2x1,d4x0]
       ·linarith only[ezr,erz,h.q.hL,d3x0,h.cz,h.q.hr,h.q.hc,t0,h.q.hX,y0,ut,d2x3,h.bi,d0x0,d4x0,re]
       ·linarith only[ezr,ez,erz,h.q.hL,d4x0,h.cz,h.q.he.1,h.q.hc,t0,h.q.hX,y0,ut,h.bi,d0x0,h.limit,hz.hw]
       ·linarith only[ez,h.q.hv.2,erz,h.q.hL,d4x1,h.cz,h.q.hv.1,h.q.hr,h.q.hc,t0,h.q.hX,y0,ut,h.bi,d0x0,h.limit]
       ·linarith only[h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,t0,h.q.hX,y0,ut,d2x3,h.bi,d0x0]
       ·linarith only[ez,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,t0,h.q.hX,y0,ut,h.bi,d0x0,h.limit]
       ·linarith only[ez,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,t0,h.q.hX,y0,ut,h.bi,d0x0,h.limit]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·linarith only[h.pay.floor,ezr,av,erz,h.q.hL,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,t0,h.q.hX,y0,ur,d1x1,h.bi]
  ·have tf:4*(k-r+w)≤ -64:=by omega
   rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases h.fix with d1x0|⟨d1x0,d1x1,d1x2⟩
    ·rcases splitGap53 h.q.hp (by decide) (7) with d2x0|d2x0
     ·exfalso;linarith only[ez,kwz,h.q.hv.1,tf,d2x0]
     ·rcases splitMultiple53 hb0 (by decide) (-2) with d3x0|d3x0
      ·linarith only[ez,h.so,h.q.hL,kwz,h.cz,h.q.hc,h.pay.pos,h.q.hX,y0,ut,d3x0,h.bi,d1x0,d0x0,h.q.he.2]
      ·rcases h.zeros60 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·exfalso;linarith only[d4x0,d1x0]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·rcases step53 r (16) with d6x0|d6x0
         ·linarith only[h.so,h.q.hL,h.q.hi,h.cz,h.q.hc,h.pay.pos,h.q.hX,y0,d2x0,ut,d3x0,h.bi,d1x0,d0x0,d6x0]
         ·linarith only[d6x0,h.q.hL,h.q.hi,h.cz,h.q.hc,h.pay.pos,h.q.hX,y0,ut,d3x0,d5x0,h.bi,d1x0,ay,d0x0,d4x1,h.q.he.2]
        ·rcases step53 w (0) with d6x0|d6x0
         ·linarith only[h.q.hL,kwz,h.q.hi,h.cz,h.q.hc,h.pay.pos,h.q.hX,y0,d2x0,ut,d3x0,h.bi,d1x0,d0x0,d6x0]
         ·linarith only[ez,d6x0,h.so,h.q.hL,h.b0,h.cz,h.q.hv.1,h.q.hc,h.pay.pos,h.q.hX,y0,ut,tf,d1x0,h.q.he.2]
       ·linarith only[h.so,d4x1,d4x2,h.q.hL,h.q.hi,h.cz,h.q.hc,h.pay.pos,h.q.hX,y0,ut,tf,h.bi,d1x0,d0x0,h.q.he.2]
       ·linarith only[h.so,d4x1,d4x2,h.q.hL,h.q.hi,h.cz,h.q.hc,h.q.hX,y0,ut,tf,d4x3,h.bi,d1x0,d0x0,h.q.he.2]
       ·linarith only[h.so,d4x1,d4x2,h.q.hL,h.q.hi,h.cz,h.q.hc,h.pay.pos,h.q.hX,y0,ut,tf,h.bi,d1x0,d0x0,h.q.he.2]
       ·linarith only[h.so,d4x1,d4x2,h.q.hL,h.q.hi,h.cz,h.q.hc,h.q.hX,y0,ut,tf,d4x3,h.bi,d1x0,d0x0,h.q.he.2]
       ·linarith only[h.so,d4x1,d4x2,h.q.hL,h.q.hi,h.cz,h.q.hc,h.q.hX,y0,ut,tf,d4x3,h.bi,d1x0,d0x0,h.q.he.2]
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases splitGap53 h.q.hp (by decide) (7) with d3x0|d3x0
      ·exfalso;linarith only[ez,kwz,h.q.hv.1,tf,d3x0]
      ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
       ·exfalso;linarith only[d1x0,d4x0,d2x0]
       ·rcases splitMultiple53 hb0 (by decide) (-2) with d5x0|d5x0
        ·linarith only[ez,h.q.hL,kwz,h.cz,h.q.hc,h.pay.pos,h.q.hX,y0,d4x0,d5x0,h.q.hK,h.bi,d0x0,d2x0,h.q.he.2]
        ·rcases step53 w (0) with d6x0|d6x0
         ·linarith only[h.q.hL,kwz,h.q.hi,h.cz,h.q.hc,h.pay.pos,h.q.hX,y0,d3x0,d4x0,d5x0,h.bi,d0x0,d2x0,d6x0]
         ·linarith only[ez,d6x0,h.so,h.q.hL,h.b0,h.cz,h.q.hv.1,h.q.hc,h.pay.pos,h.q.hX,y0,d4x0,tf,d2x0,h.q.he.2]
     ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
      ·exfalso;linarith only[d1x0,d3x0]
      ·rcases splitGap53 h.q.hp (by decide) (7) with d4x0|d4x0
       ·exfalso;linarith only[ez,kwz,h.q.hv.1,tf,d4x0]
       ·rcases step53 T (15) with d5x0|d5x0
        ·rcases h.neg hz with d6x0|⟨d6x0,d6x1⟩
         ·rcases step53 T (10) with d7x0|d7x0
          ·linarith only[h.q.hL,h.q.hi,h.cz,d6x0,h.q.hc,d2x0,d2x2,h.q.hX,y0,tf,d3x1,h.bi,d7x0,d0x0,uk,h.q.he.2]
          ·linarith only[ez,d7x0,h.q.hL,h.cz,d6x0,h.q.hc,h.pay.pos,d2x0,h.q.hX,y0,tf,h.bi,d0x0,uk,h.q.he.2]
         ·rcases splitGap53 h.modT (by decide) (3) with d7x0|d7x0
          ·rcases splitMultiple53 hb0 (by decide) (-2) with d8x0|d8x0
           ·linarith only[h.q.hL,kwz,h.q.hi,h.cz,h.q.hc,d2x2,h.q.hX,y0,d8x0,d3x1,d7x0,h.bi,d0x0,um,h.q.he.2,d6x0]
           ·linarith only[h.q.hL,kwz,h.q.hi,h.cz,h.q.hc,d2x2,h.q.hX,y0,d4x0,d8x0,d3x1,d7x0,h.bi,d0x0,um,d6x0]
          ·exfalso;linarith only[d2x0,d7x0,d5x0]
        ·rcases splitGap53 h.modT (by decide) (3) with d6x0|d6x0
         ·exfalso;linarith only[d5x0,d6x0,um]
         ·linarith only[h.q.hL,kwz,h.q.hi,h.cz,h.q.hc,h.pay.pos,h.q.hX,y0,d4x0,d6x0,h.bi,d0x0,uk,um,h.q.he.2]
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d0x0
    rcases h.neg hz with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[d0x0,ve,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,d1x0,h.q.hc,h.pay.pos,d0x3,h.q.hX,y0,tf,h.bi,d0x5]
    ·linarith only[d0x0,ve,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,h.q.hc,h.pay.pos,h.q.hX,y0,kz,tf,h.bi,d1x1,d0x5]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases hf with d1x0|d1x0
    ·rcases more (by omega) with d2x0|d2x0
     ·linarith only[h.so,ie,d2x0,av,uv,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,un,h.pay.pos,hg,h.q.hX,z0x1,d1x0,cm,h.bi]
     ·linarith only[h.so,h.q.hv.2,ie,uv,h.q.hL,h.pay.pole.1,h.cz,un,h.pay.pos,hg,h.q.hX,z0x0,d2x0,z0x1,cm,h.bi]
    ·rcases more (by omega) with d2x0|d2x0
     ·linarith only[h.so,d2x0,av,h.q.hL,h.q.hi,h.cz,h.q.ha,h.q.he.1,h.pay.pos,hg,h.q.hX,ut,z0x0,z0x1,cm,h.bi,d0x0]
     ·linarith only[h.so,h.q.hv.2,ie,uv,h.q.hL,h.pay.pole.1,h.cz,un,h.pay.pos,hg,h.q.hX,z0x0,d2x0,z0x1,cm,h.bi]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·rcases hf with d2x0|d2x0
     ·rcases more (by omega) with d3x0|d3x0
      ·linarith only[h.so,d3x0,av,h.q.hL,h.q.hi,h.cz,h.q.ha,h.q.he.1,h.pay.pos,d0x0,hg,h.q.hX,z0x1,d2x0,cm,h.bi,d0x1]
      ·linarith only[h.so,ie,av,h.q.hL,h.cz,h.q.hv.1,h.pay.pos,d0x0,hg,h.q.hX,z0x0,d1x1,d3x0,z0x1,cm,h.bi,um]
     ·rcases more (by omega) with d3x0|d3x0
      ·linarith only[h.so,d3x0,av,h.q.hL,h.q.hi,h.cz,h.q.ha,h.q.hv.1,h.q.he.1,h.pay.pos,d0x0,hg,h.q.hX,z0x0,z0x1,cm,h.bi]
      ·linarith only[h.so,ie,av,h.q.hL,h.cz,h.q.hv.1,h.pay.pos,d0x0,hg,h.q.hX,z0x0,d1x1,d3x0,z0x1,cm,h.bi,um]
  ·linarith only[her,h.so,ie,uv,h.q.hL,z0x0,h.q.hi,h.cz,h.pay.pos,hg,z0x1,h.q.hX,ut,cm,h.bi,gr]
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
    ·linarith only[hk,h.so,av,hX,h.q.hi,h.pay.pole.1,h.cz,hL,h.q.ha,h.q.hv.1,h.q.he.1,h.q.hc,h.pay.pos,hg,wax1,d0x0,h.bi,wax0]
    ·linarith only[hk,h.so,h.q.hv.2,ie,uv,hX,h.pay.pole.1,h.cz,hL,un,h.q.hc,h.pay.pos,hg,wax1,d0x0,h.bi,wax0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[hk,h.so,av,h.q.hi,h.pay.pole.1,h.cz,wax2,h.q.ha,h.q.hv.1,h.q.he.1,h.q.hc,h.pay.pos,hg,wax3,wax1,d0x0,h.bi,wax0]
    ·linarith only[hk,h.so,h.q.hv.2,ie,uv,h.pay.pole.1,h.cz,wax2,un,h.q.hc,h.pay.pos,hg,wax3,wax1,d0x0,h.bi,wax0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[hk,h.so,av,h.q.hi,h.pay.pole.1,h.cz,h.q.ha,h.q.hv.1,h.q.he.1,h.q.hc,h.pay.pos,hg,wax2,wax1,d0x0,wax3,h.bi,wax0]
    ·linarith only[hk,h.so,h.q.hv.2,ie,uv,h.pay.pole.1,h.cz,un,h.q.hc,h.pay.pos,hg,wax2,wax1,wax3,d0x0,h.bi,wax0]
   ·linarith only[g0x0,hk,h.so,h.q.hi,h.cz,h.q.hr,h.q.he.1,h.q.hc,h.pay.pos,rv,ur,ut,wax1,wax2,wax0,h.bi]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[hk,y,h.so,av,h.q.hi,h.pay.pole.1,h.cz,h.q.ha,h.q.hr,un,h.q.he.1,h.pay.pos,g0x0,d0x0,cm,lmu,xmu,h.bi]
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[hk,y,h.so,h.q.hv.2,ie,uv,h.pay.pole.1,h.cz,un,h.pay.pos,g0x0,d0x0,cm,lmu,xmu,h.bi,d1x0]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d2x0,g0x0]
     ·linarith only[hk,d2x1,y,h.so,h.q.hi,h.cz,h.q.hr,h.q.he.1,h.pay.pos,g0x0,rv,ur,ut,d1x0,d1x1,xmu,h.bi]
     ·linarith only[d2x0,hk,y,h.so,h.q.hi,h.cz,h.q.hr,h.q.he.1,h.pay.pos,d2x1,rv,ur,ut,d1x0,d1x1,xmu,h.bi]
     ·linarith only[hk,y,h.so,h.q.hi,h.cz,h.q.he.1,h.pay.pos,rv,ur,ut,d2x1,d1x0,d1x1,d0x0,cm,xmu,h.bi]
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
   ·exfalso;linarith only[wax0,high.eq,h.so,h.q.hv.2,hw,h.b0,h.q.hv.1,h.q.ha,hg]
   ·exfalso;linarith only[wax0,high.eq,h.so,h.q.hv.2,hw,h.b0,h.q.hv.1,h.q.ha,hg]
   ·linarith only[wax0,high.eq,h.so,ie,av,hw,h.b0,h.pay.pole.1,h.cz,wax1,h.q.ha,h.q.hv.1,h.q.hc,h.pay.pos,hg,h.q.hX,wax2]
   ·rcases step53 r (57) with d0x0|d0x0
    ·linarith only[wax0,high.eq,h.so,ie,av,h.q.hL,h.b0,h.pay.pole.1,h.cz,h.q.ha,h.q.hv.1,h.q.hc,h.pay.pos,hg,wax1,h.q.hX,d0x0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·linarith only[wax0,g0x0,d0x0,h.so,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,h.q.he.1,h.q.hc,h.pay.pos,wax1,h.q.hX,h.bi,d1x0,d2x0]
      ·linarith only[wax0,high.eq,h.so,h.q.hL,h.q.hi,h.cz,h.q.he.1,h.q.hc,h.pay.pos,d2x1,d2x2,hg,wax1,h.q.hX,h.bi,d1x0,um]
     ·linarith only[wax0,d1x1,d1x0,high.eq,h.so,ie,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,h.q.hc,h.pay.pos,hg,wax1,h.q.hX,h.bi,d1x5]
   ·linarith only[wax0,high.eq,h.so,av,wax2,h.q.hi,h.pay.pole.1,h.cz,wax1,h.q.ha,h.q.hv.1,h.q.he.1,h.q.hc,h.pay.pos,hg,wax3,h.bi]
   ·rcases splitGap53 h.q.hp (by decide) (22) with d0x0|d0x0
    ·rcases step53 r (44) with d1x0|d1x0
     ·exfalso;linarith only[wax0,high.eq,h.so,h.q.hv.2,h.b0,h.q.hv.1,h.q.ha,hg,d1x0]
     ·linarith only[wax0,high.eq,d1x0,av,la,h.q.hL,h.b0,h.cz,wax1,h.q.ha,h.q.hv.1,h.q.hc,h.pay.pos,hg,wax2,ut,d0x0]
    ·linarith only[wax0,g0x0,high.eq,h.so,ie,av,h.q.hL,h.q.hi,h.cz,wax1,h.q.he.1,h.q.hc,h.pay.pos,wax2,d0x0,ut,h.bi]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exfalso;linarith only[d0x0,d1x0]
     ·linarith only[wax0,g0x0,high.eq,lm,h.pay.floor,ie,av,uv,h.q.hi,h.cz,wax1,h.q.hc,wax2,h.q.hX,d1x1,h.bi,high.w2]
    ·rcases splitGap53 h.q.hp (by decide) (20) with d1x0|d1x0
     ·exfalso;linarith only[lm,h.q.hv.2,h.q.hv.1,h.q.ha,hg,d1x0,h.q.he.2]
     ·rcases step53 r (42) with d2x0|d2x0
      ·exfalso;linarith only[high.eq,d0x1,h.q.ha,hg,d1x0,d2x0]
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·rcases step53 p (185) with d4x0|d4x0
        ·rcases splitGap53 h.q.hp (by decide) (21) with d5x0|d5x0
         ·rcases step53 p (158) with d6x0|d6x0
          ·exfalso;linarith only[wax0,high.eq,g0x0,h.q.hv.2,d0x1,h.q.hv.1,d0x3,d5x0,h.q.he.2,d6x0]
          ·rcases step53 k (53) with d7x0|d7x0
           ·linarith only[wax0,g0x0,high.eq,d6x0,d2x0,h.cz,wax1,h.q.hc,wax2,h.q.hX,ut,d0x2,d5x0,h.bi,d0x0,d3x0,d7x0]
           ·linarith only[wax0,g0x0,d7x0,h.cz,wax1,h.q.ha,h.q.hc,wax2,h.q.hX,ut,d0x3,d5x0,h.bi,d0x0,d3x0,h.q.he.2,d4x0]
         ·linarith only[wax0,g0x0,high.eq,d0x1,h.q.hi,h.cz,wax1,h.q.he.1,h.q.hc,wax2,h.q.hX,d5x0,ut,d0x3,h.bi,d0x0,d3x0]
        ·rcases splitGap53 h.q.hp (by decide) (21) with d5x0|d5x0
         ·linarith only[wax0,g0x0,high.eq,d4x0,d2x0,h.cz,wax1,h.q.hc,wax2,h.q.hX,ut,d0x2,d0x3,d5x0,h.bi,d0x0,d3x0]
         ·linarith only[wax0,g0x0,high.eq,d4x0,d0x1,h.q.hi,h.cz,wax1,h.q.he.1,h.q.hc,wax2,h.q.hX,d5x0,ut,h.bi,d0x0,d3x0]
       ·linarith only[wax0,g0x0,d3x1,d3x0,high.eq,h.q.hv.2,ie,h.pay.pole.1,h.cz,wax1,h.q.hc,wax2,h.q.hX,d0x3,h.bi,d3x5,high.w2]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 b (0) with d2x0|d2x0
      ·rcases step53 i (0) with d3x0|d3x0
       ·rcases step53 k (53) with d4x0|d4x0
        ·exfalso;linarith only[wax0,high.eq,g0x0,lm,d0x1,d3x0,d1x0,d4x0]
        ·linarith only[wax0,g0x0,high.eq,d4x0,h.q.hi,h.cz,wax1,h.q.ha,h.q.hc,wax2,h.q.hX,ut,d0x3,d2x0,d0x0,d1x0,h.q.he.2]
       ·exfalso;linarith only[d3x0,d0x1,d1x0,h.q.he.2]
      ·exfalso;linarith only[d2x0,d0x1,h.bi,d1x0,h.q.he.2]
     ·exfalso;linarith only[d1x0,d1x1,h.q.hi,d0x2,h.q.he.2,high.w2]
    ·linarith only[wax0,g0x0,high.eq,lm,ie,h.cz,wax1,h.q.hv.1,h.q.he.1,h.q.hc,wax2,h.q.hX,ut,d0x1,d0x3,h.bi,d0x0]
    ·linarith only[wax0,g0x0,high.eq,lm,ie,h.cz,wax1,h.q.hv.1,h.q.he.1,h.q.hc,wax2,h.q.hX,ut,d0x1,d0x3,h.bi,d0x0]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[g0x0,high.eq,lm,h.pay.floor,h.q.hv.2,ie,av,h.q.hL,h.pay.pole.1,h.cz,h.q.hv.1,h.q.hc,h.q.hX,y7,wax0,h.bi,high.w2]
    ·linarith only[g0x0,high.eq,lm,h.pay.floor,h.q.hv.2,ie,av,h.q.hL,h.pay.pole.1,h.cz,h.q.hv.1,h.q.hc,wax1,h.q.hX,ge8,h.bi,high.w2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[g0x0,high.eq,g0x1,h.so,av,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,h.q.ha,h.q.hv.1,h.q.he.1,h.pay.pos,h.q.hX,y,h.bi,high.w2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[g0x0,high.eq,h.so,av,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,h.q.ha,h.q.hv.1,h.q.he.1,h.pay.pos,h.q.hX,y,g0x1,h.bi,high.w2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[high.eq,lm,h.so,av,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,h.q.ha,h.q.he.1,h.pay.pos,h.q.hX,y,g0x0,g0x1,h.bi,high.w2]
theorem cashA512x68p9fc0872810:Rules53 .a 512 ⟨1575128074,1228713971,-1694103795,490793641,899601780,-1390379421,0,0,393908558,5000,28214704,42004858,-826227739,197970351,55032830,37058930,32995042⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·linarith only[z0x0,ezr,h.so,erz,ue,h.q.hi,h.cz,z0x1,z0x2,z0x3,un,h.q.hc,h.pay.pos,h.pay.pole.1,h.bi]
  ·linarith only[z0x0,ezr,h.so,erz,ue,h.q.hi,z0x1,z0x2,un,h.q.hc,h.pay.pos,h.pay.pole.1,z0x3,z0x4,h.bi]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[z0x0,d0x0,h.so,h.q.hv.2,h.b0,h.q.hv.1,h.q.he.1,az,hz.hw]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·rcases splitGap53 h.modT (by decide) (258) with d2x0|d2x0
     ·linarith only[z0x0,h.pay.floor,ezr,erz,h.q.hL,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,d1x1,az,d2x0,h.bi,hz.hw]
     ·linarith only[z0x0,h.pay.floor,ezr,ez,erz,h.q.hL,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,d2x0,az,h.bi,hz.hw]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·linarith only[z0x0,ezr,ez,av,erz,h.q.hL,h.cz,h.q.ha,h.q.hv.1,h.q.hc,h.q.hX,z0x1,d2x1,d0x0,h.bi,hz.hw]
    ·linarith only[z0x0,ezr,ez,h.q.hL,h.cz,h.q.hv.1,un,h.q.hc,h.pay.pole.1,h.q.hX,z0x1,d0x0,h.bi,h.limit,d1x1,h.q.he.2]
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exfalso;linarith only[d2x0,d1x0]
     ·exfalso;linarith only[d1x1,d2x0]
     ·linarith only[z0x0,ez,d1x2,erz,h.q.hL,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,d2x0,d1x0]
     ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d2x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,d1x0]
     ·linarith only[z0x0,ezr,h.q.hv.2,erz,h.q.hL,d2x1,h.cz,h.q.hv.1,un,h.q.he.1,h.q.hc,h.pay.pole.1,h.q.hX,z0x1,h.bi,h.limit]
     ·linarith only[z0x0,h.q.hv.2,d1x2,erz,h.q.hL,d2x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0]
     ·linarith only[z0x0,ezr,h.q.hv.2,erz,h.q.hL,d2x0,h.cz,h.q.hv.1,un,h.q.he.1,h.q.hc,h.pay.pole.1,h.q.hX,z0x1,h.bi,h.limit]
     ·linarith only[z0x0,ezr,h.q.hv.2,erz,h.q.hL,d2x0,h.cz,h.q.hv.1,un,h.q.he.1,h.q.hc,h.pay.pole.1,h.q.hX,z0x1,h.bi,h.limit]
    ·rcases h.zero66 with d2x0|d2x0|d2x0|d2x0
     ·exfalso;linarith only[d2x0,d1x0]
     ·exfalso;linarith only[d1x1,d2x0]
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d1x0]
      ·exfalso;linarith only[d1x1,d3x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d1x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[z0x0,erz,h.q.hL,d3x0,h.cz,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,hz.hw,d4x0,d1x0]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,hz.hw,d1x0]
       ·linarith only[z0x0,ezr,erz,h.q.hL,d4x1,d4x0,h.cz,h.q.hr,un,h.q.hc,h.pay.pole.1,h.q.hX,z0x1,h.bi,h.limit,d2x0]
       ·linarith only[z0x0,ezr,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,d2x0,d1x0]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,d2x0,d1x0]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,d2x0,d1x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d1x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[z0x0,ezr,erz,h.q.hL,d3x1,h.cz,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,d4x0,d2x0,d1x0]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,hz.hw,d1x0]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x1,d4x0,h.cz,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,d2x0,d1x0]
       ·linarith only[z0x0,ezr,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,d2x0,d1x0]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,d2x0,d1x0]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,hz.hw,d2x0,d1x0]
      ·linarith only[z0x0,ezr,h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,d2x0,d1x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d1x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[z0x0,ezr,erz,h.q.hL,d3x0,h.cz,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,d4x0,d2x0,d1x0]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,hz.hw,d1x0]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x1,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,d2x0,d1x0]
       ·linarith only[z0x0,ezr,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,d2x0,d1x0]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,d2x0,d1x0]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,d2x0,d1x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d1x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[z0x0,ezr,erz,h.q.hL,d3x0,h.cz,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,d4x0,d2x0,d1x0]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,d1x0]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x1,h.cz,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,hz.hw,d2x0,d1x0]
       ·linarith only[z0x0,ezr,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,d2x0,d1x0]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,d2x0,d1x0]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,d2x0,d1x0]
     ·linarith only[z0x0,ezr,erz,h.q.hL,h.q.hi,h.cz,h.q.hv.1,un,h.q.hc,h.pay.pole.1,h.q.hX,z0x1,d1x3,h.bi,d2x0,h.q.he.2]
    ·linarith only[z0x0,ezr,ez,d1x2,erz,h.q.hL,h.cz,h.q.hv.1,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,hz.hw,d1x0]
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exfalso;linarith only[d2x0,d1x0]
     ·exfalso;linarith only[d1x1,d2x0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d1x0]
      ·exfalso;linarith only[d1x1,d3x0]
      ·linarith only[z0x0,erz,h.q.hL,d2x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,d3x0,d1x0]
      ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,d1x0]
      ·linarith only[z0x0,ezr,erz,h.q.hL,d3x1,d3x0,h.cz,h.q.hv.1,h.q.hr,un,h.q.hc,h.pay.pole.1,h.q.hX,z0x1,h.bi,h.limit]
      ·linarith only[z0x0,ez,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,d1x0]
      ·linarith only[z0x0,ez,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,d1x0]
      ·linarith only[z0x0,ez,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,d1x0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d1x0]
      ·exfalso;linarith only[d1x1,d3x0]
      ·linarith only[z0x0,ezr,erz,h.q.hL,d2x1,d2x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,d3x0,d1x0]
      ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,hz.hw,d1x0]
      ·linarith only[z0x0,ez,erz,h.q.hL,d3x1,d3x0,h.cz,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,d1x0]
      ·linarith only[z0x0,ez,erz,h.q.hL,d3x0,h.cz,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,hz.hw,d1x0]
      ·linarith only[z0x0,ez,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,d1x0]
      ·linarith only[z0x0,ez,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,d1x0]
     ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d2x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,hz.hw,d1x0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d1x0]
      ·exfalso;linarith only[d1x1,d3x0]
      ·linarith only[z0x0,ezr,erz,h.q.hL,d2x0,h.cz,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,d3x0,re,d1x0]
      ·linarith only[z0x0,ez,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,d1x0]
      ·linarith only[z0x0,ez,erz,h.q.hL,d3x1,d3x0,h.cz,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,d1x0]
      ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,d1x0]
      ·linarith only[z0x0,ez,h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,d1x0]
      ·linarith only[z0x0,ez,h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,d1x0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d1x0]
      ·exfalso;linarith only[d1x1,d3x0]
      ·linarith only[z0x0,ezr,erz,h.q.hL,d2x0,h.cz,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,d3x0,re,d1x0]
      ·linarith only[z0x0,ez,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,d1x0]
      ·linarith only[z0x0,ez,erz,h.q.hL,d3x1,d3x0,h.cz,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,d1x0]
      ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,d1x0]
      ·linarith only[z0x0,ez,h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,d1x0]
      ·linarith only[z0x0,ez,h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,d1x0]
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exfalso;linarith only[d2x0,d1x0]
     ·exfalso;linarith only[d1x1,d2x0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d1x0]
      ·exfalso;linarith only[d1x1,d3x0]
      ·linarith only[z0x0,erz,h.q.hL,d2x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,d3x0,d1x0]
      ·linarith only[z0x0,ez,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,d1x0]
      ·linarith only[z0x0,ezr,erz,h.q.hL,d3x1,d3x0,h.cz,h.q.hv.1,h.q.hr,un,h.q.hc,h.pay.pole.1,h.q.hX,z0x1,h.bi,h.limit]
      ·linarith only[z0x0,ez,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,d1x0]
      ·linarith only[z0x0,ez,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,d1x0]
      ·linarith only[z0x0,ez,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,d1x0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d1x0]
      ·exfalso;linarith only[d1x1,d3x0]
      ·linarith only[z0x0,ezr,erz,h.q.hL,d2x1,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,d3x0,d1x0]
      ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,d1x0]
      ·linarith only[z0x0,ez,erz,h.q.hL,d3x1,d3x0,h.cz,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,d1x0]
      ·linarith only[z0x0,ez,erz,h.q.hL,d3x0,h.cz,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,hz.hw,d1x0]
      ·linarith only[z0x0,ez,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,d1x0]
      ·linarith only[z0x0,ez,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,d1x0]
     ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d2x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,hz.hw,d1x0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d1x0]
      ·exfalso;linarith only[d1x1,d3x0]
      ·linarith only[z0x0,ezr,erz,h.q.hL,d2x0,h.cz,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,d3x0,re,d1x0]
      ·linarith only[z0x0,ez,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,d1x0]
      ·linarith only[z0x0,ez,erz,h.q.hL,d3x1,d3x0,h.cz,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,d1x0]
      ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,hz.hw,d1x0]
      ·linarith only[z0x0,ez,h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,d1x0]
      ·linarith only[z0x0,ez,h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,d1x0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d1x0]
      ·exfalso;linarith only[d1x1,d3x0]
      ·linarith only[z0x0,ezr,erz,h.q.hL,d2x0,h.cz,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,d3x0,re,d1x0]
      ·linarith only[z0x0,ez,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,d1x0]
      ·linarith only[z0x0,ez,erz,h.q.hL,d3x1,d3x0,h.cz,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,d1x0]
      ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,d1x0]
      ·linarith only[z0x0,ez,h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,d1x0]
      ·linarith only[z0x0,ez,h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,d1x0]
  ·linarith only[z0x0,h.pay.floor,ezr,ez,erz,h.q.hL,h.q.hr,h.q.hc,z0x1,h.q.hX,z0x2,az,rb,h.bi,hz.hw,re]
  ·linarith only[h.pay.floor,ezr,ez,av,erz,h.q.hL,h.cz,h.q.hr,h.q.hc,h.q.hX,z0x1,z0x0,rb,h.bi,hz.hw,re]
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases splitGap53 h.q.hp (by decide) (63) with d1x0|d1x0
    ·exfalso;linarith only[z0x0,ez,kwz,h.q.hv.1,d1x0]
    ·rcases h.neg hz with d2x0|⟨d2x0,d2x1⟩
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·linarith only[z0x0,h.so,h.q.hL,z0x1,h.q.hi,h.cz,h.q.hc,h.pay.pos,z0x2,d1x0,ut,h.bi,d3x0,h.q.he.2,d0x0]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       linarith only[z0x0,d3x0,ve,h.q.hL,z0x1,h.q.hi,h.cz,d2x0,h.q.hc,h.pay.pos,h.pay.pole.1,d3x3,z0x2,h.bi,d3x5]
     ·linarith only[z0x0,ez,h.q.hL,z0x1,h.q.hi,h.cz,h.q.hc,h.pay.pos,z0x2,d1x0,ut,h.bi,d2x0,d2x1,d0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases splitGap53 h.q.hp (by decide) (63) with d3x0|d3x0
      ·exfalso;linarith only[z0x0,ez,kwz,h.q.hv.1,d3x0]
      ·linarith only[z0x0,h.so,h.q.hL,z0x1,h.q.hi,h.cz,h.q.hc,h.pay.pos,d0x0,z0x2,d3x0,h.bi,d0x1,d2x0,h.q.he.2]
     ·rcases splitGap53 h.q.hp (by decide) (63) with d3x0|d3x0
      ·exfalso;linarith only[z0x0,ez,kwz,h.q.hv.1,d3x0]
      ·rcases step53 T (10) with d4x0|d4x0
       ·linarith only[z0x0,h.q.hL,z0x1,h.q.hi,h.cz,h.q.hc,d2x0,d2x2,z0x2,d3x0,d1x1,h.bi,d0x1,uk,h.q.he.2,d4x0]
       ·rcases splitGap53 h.modT (by decide) (2) with d5x0|d5x0
        ·exfalso;linarith only[d4x0,d5x0,um]
        ·linarith only[h.q.hL,z0x1,h.q.hi,h.cz,h.q.hc,h.pay.pos,z0x2,d3x0,d5x0,h.bi,d0x1,uk,um,h.q.he.2]
  ·linarith only[z0x0,ez,uv,h.q.hL,kwz,h.q.hi,h.q.hc,h.pay.pos,z0x1,h.q.hX,z0x2,ut,h.bi,uk,um]
  ·linarith only[ez,z0x1,uv,h.q.hL,kwz,h.q.hi,h.cz,h.q.hc,h.pay.pos,h.q.hX,ut,z0x0,h.bi,uk,um]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·linarith only[z0x1,h.q.hv.2,uv,h.q.hL,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,hg,h.q.hX,d0x0,cm,h.bi,uk,h.q.he.2]
   ·linarith only[z0x1,d0x0,h.so,av,h.q.hL,h.q.hi,h.b0,h.cz,h.q.ha,h.q.hv.1,h.pay.pos,h.pay.pole.1,hg,h.q.hX,z0x0,cm,h.q.he.2]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.so,h.q.hv.2,uv,h.q.hL,z0x0,h.cz,h.pay.pos,h.pay.pole.1,hg,h.q.hX,z0x2,ut,d0x0,cm,h.bi,h.q.he.2]
   ·linarith only[d0x0,h.so,av,h.q.hL,h.q.hi,h.b0,h.cz,h.q.ha,h.q.hv.1,h.pay.pos,h.pay.pole.1,hg,h.q.hX,z0x2,z0x1,cm,h.q.he.2]
  ·linarith only[z0x0,her,h.so,h.q.hv.2,uv,h.q.hi,h.cz,z0x1,h.pay.pos,h.pay.pole.1,h.q.hX,z0x2,cm,h.bi,gr,h.q.he.2]
  ·linarith only[h.pay.floor,her,h.q.hv.2,av,uv,h.q.hL,h.q.hi,h.cz,h.pay.pole.1,h.q.hX,z0x1,z0x0,cm,h.bi,gr,hw,h.q.he.2]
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
    ·linarith only[hk,h.so,av,hX,h.q.hi,h.b0,h.cz,hL,h.q.ha,h.q.hv.1,h.q.hc,h.pay.pos,h.pay.pole.1,hg,wax1,d0x0,wax0,h.q.he.2]
    ·linarith only[hk,h.so,ie,uv,hX,h.q.hi,h.cz,hL,h.q.hc,h.pay.pos,hg,wax1,ut,d0x0,h.bi,wax0,h.q.he.2]
   ·rcases nu with d0x0|d0x0
    ·linarith only[hk,h.so,av,h.q.hi,h.b0,h.cz,wax2,h.q.ha,h.q.hv.1,h.q.hc,h.pay.pos,h.pay.pole.1,hg,wax3,wax1,d0x0,wax0,h.q.he.2]
    ·linarith only[hk,h.so,ie,uv,h.q.hi,h.cz,wax2,h.q.hc,h.pay.pos,hg,wax3,wax1,ut,d0x0,h.bi,wax0,h.q.he.2]
   ·rcases nu with d0x0|d0x0
    ·linarith only[hk,h.so,av,h.q.hi,h.b0,h.cz,h.q.ha,h.q.hv.1,h.q.hc,h.pay.pos,h.pay.pole.1,hg,wax2,wax1,d0x0,wax3,wax0,h.q.he.2]
    ·linarith only[hk,h.so,ie,uv,h.q.hi,h.cz,h.q.hc,h.pay.pos,hg,wax2,wax1,ut,wax3,d0x0,h.bi,wax0,h.q.he.2]
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases step53 w (0) with d1x0|d1x0
     ·linarith only[g0x0,hk,ue,h.q.hi,h.cz,h.q.hc,h.pay.pos,h.pay.pole.1,wax2,ur,wax1,wax0,h.bi,d1x0,d0x0,re]
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·linarith only[g0x0,hk,d1x0,h.so,h.cz,h.q.hv.1,h.q.hc,h.pay.pos,h.pay.pole.1,wax2,wax1,hs,wax0,d2x0,h.q.he.2,re]
      ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
       ·exfalso;linarith only[d2x1,d3x0]
       ·linarith only[g0x0,hk,h.q.hv.2,h.cz,h.q.hc,h.pay.pos,d2x0,d2x2,wax2,ur,wax1,wax0,d3x1,h.bi,d0x0,uk,h.q.he.2]
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·exfalso;linarith only[vr,d1x0,h.q.he.2]
     ·linarith only[g0x0,d0x0,hk,h.so,h.q.hi,h.cz,h.q.hc,h.pay.pos,h.pay.pole.1,wax2,d1x0,wax1,wax0,h.bi,d0x5,h.q.he.2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[hk,y,h.so,av,ue,h.q.hi,h.cz,h.q.ha,h.q.hv.1,h.pay.pos,h.pay.pole.1,g0x0,hs,d0x0,cm,lmu,xmu,h.q.he.2]
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[hk,y,h.so,ie,uv,h.q.hi,h.cz,h.pay.pos,g0x0,ut,d0x0,cm,lmu,xmu,h.bi,d1x0,h.q.he.2]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d2x0,g0x0]
     ·linarith only[hk,d2x1,y,h.so,uv,ue,h.q.hi,h.cz,h.pay.pos,g0x0,rv,ut,d1x0,d1x1,xmu,h.bi,h.q.he.2]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 w (0) with d4x0|d4x0
       ·linarith only[d2x0,hk,y,ue,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,d2x1,ur,d1x0,d1x1,xmu,h.bi,d4x0,d3x0,re]
       ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
        ·linarith only[d2x0,hk,d4x0,y,h.so,h.cz,h.q.hv.1,h.pay.pos,h.pay.pole.1,d2x1,hs,d1x0,d1x1,xmu,d5x0,h.q.he.2,re]
        ·rcases h.cash67 with d6x0|⟨d6x0,d6x1⟩
         ·exfalso;linarith only[d5x1,d6x0]
         ·linarith only[d2x0,hk,y,h.q.hv.2,h.cz,h.pay.pos,d5x0,d5x2,d2x1,ur,d1x0,d1x1,d6x1,xmu,h.bi,d3x0,uk,h.q.he.2]
      ·have vr:=hv d3x0
       rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
       ·exfalso;linarith only[vr,d4x0,h.q.he.2]
       ·linarith only[d2x0,d3x0,hk,y,h.so,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,d4x0,d2x1,d1x0,d1x1,xmu,h.bi,d3x5,h.q.he.2]
     ·linarith only[hk,y,h.so,uv,ue,h.q.hi,h.cz,h.pay.pos,rv,ut,d2x1,d1x0,d1x1,cm,xmu,h.bi,h.q.he.2]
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
   ·exfalso;linarith only[wax0,high.eq,h.so,h.q.hv.2,hw,h.b0,h.q.hv.1,h.q.ha,hg]
   ·exfalso;linarith only[wax0,high.eq,h.so,h.q.hv.2,hw,h.b0,h.q.hv.1,h.q.ha,hg]
   ·linarith only[wax0,high.eq,h.so,av,hw,la,h.b0,h.cz,wax1,h.q.hv.1,h.q.hc,h.pay.pos,hg,h.q.hX,wax2,ut,h.q.he.2]
   ·linarith only[wax0,high.eq,h.so,av,la,h.q.hL,h.q.hi,h.b0,h.cz,h.q.hv.1,h.q.hc,h.pay.pos,hg,h.q.hX,wax1,ut,h.q.he.2]
   ·linarith only[wax0,high.eq,h.so,av,la,wax2,h.q.hi,h.b0,h.cz,wax1,h.q.hv.1,h.q.hc,h.pay.pos,hg,ut,wax3,h.q.he.2]
   ·rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases step53 r (358) with d1x0|d1x0
     ·rcases splitGap53 h.q.hp (by decide) (178) with d2x0|d2x0
      ·exfalso;linarith only[wax0,high.eq,h.so,h.q.hv.2,h.b0,h.q.hv.1,h.q.ha,hg,d2x0,h.q.he.2]
      ·exfalso;linarith only[wax0,high.eq,h.so,ie,h.b0,h.q.hv.1,h.q.ha,hg,d2x0,d1x0]
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·linarith only[wax0,g0x0,high.eq,d1x0,h.so,la,h.q.hL,h.q.hi,h.cz,wax1,h.q.hc,h.pay.pos,h.pay.pole.1,wax2,d2x0,d0x0,h.q.he.2]
      ·rcases splitGap53 h.q.hp (by decide) (179) with d3x0|d3x0
       ·exfalso;linarith only[wax0,high.eq,d2x1,d2x3,hg,d3x0,h.q.he.2]
       ·linarith only[wax0,g0x0,high.eq,d2x1,d2x0,h.pay.floor,ie,h.q.hL,h.q.hi,h.cz,wax1,h.q.hc,h.pay.pole.1,wax2,d3x0,h.bi,d0x0]
    ·linarith only[wax0,high.eq,h.so,uv,h.q.hL,h.q.hi,h.b0,h.cz,wax1,h.q.hc,h.pay.pos,d0x1,d0x2,hg,wax2,um,h.q.he.2]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exfalso;linarith only[d0x0,d1x0]
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases splitGap53 h.modT (by decide) (174) with d3x0|d3x0
       ·linarith only[wax0,g0x0,high.eq,lm,h.pay.floor,av,h.cz,wax1,h.q.ha,h.q.hc,h.q.hX,wax2,d1x1,d3x0,h.bi,d2x0,h.q.he.2]
       ·linarith only[wax0,g0x0,high.eq,lm,h.pay.floor,h.q.hv.2,av,h.cz,wax1,h.q.hv.1,h.q.hc,h.q.hX,wax2,d3x0,h.bi,high.w2,h.q.he.2]
      ·exfalso;linarith only[d0x0,d2x4]
    ·rcases step53 p (1653) with d1x0|d1x0
     ·linarith only[wax0,g0x0,high.eq,h.q.hv.2,d0x1,h.cz,wax1,h.q.hv.1,h.q.hc,h.q.hX,wax2,ut,d0x2,d0x3,h.bi,d1x0,d0x0]
     ·linarith only[wax0,g0x0,high.eq,d1x0,av,h.cz,wax1,un,h.q.hc,h.pay.pole.1,h.q.hX,wax2,d0x2,d0x3,h.bi,high.w2,h.q.he.2]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·linarith only[wax0,g0x0,high.eq,lm,h.cz,wax1,h.q.ha,h.q.hc,d0x1,h.q.hX,wax2,ut,d0x3,h.bi,d1x0,h.q.he.2,d0x0]
     ·exfalso;linarith only[d1x0,d1x1,h.q.hi,d0x2,h.q.he.2,high.w2]
    ·linarith only[wax0,g0x0,high.eq,lm,ie,h.cz,wax1,h.q.hv.1,h.q.hc,h.q.hX,wax2,ut,d0x1,d0x3,h.bi,h.q.he.2,d0x0]
    ·linarith only[wax0,g0x0,high.eq,lm,ie,h.cz,wax1,h.q.hv.1,h.q.hc,h.q.hX,wax2,ut,d0x1,d0x3,h.bi,h.q.he.2,d0x0]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[g0x0,high.eq,lm,h.pay.floor,ie,av,h.q.hL,h.cz,h.q.ha,h.q.hc,h.pay.pole.1,h.q.hX,wax1,wax0,h.bi,high.w2,h.q.he.2]
    ·linarith only[g0x0,high.eq,lm,h.pay.floor,ie,av,h.q.hL,h.cz,h.q.ha,h.q.hc,h.pay.pole.1,h.q.hX,wax1,ge8,h.bi,high.w2,h.q.he.2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[g0x0,high.eq,g0x1,lm,av,la,h.q.hL,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,h.q.hX,y,ut,high.w2,h.q.he.2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[g0x0,high.eq,lm,av,la,h.q.hL,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,h.q.hX,y,g0x1,ut,high.w2,h.q.he.2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[high.eq,lm,av,la,h.q.hL,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,h.q.hX,y,ut,g0x0,g0x1,high.w2,h.q.he.2]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
