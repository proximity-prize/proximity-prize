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
theorem cashF1024x68p90f6fabd81:Rules53 .f 1024 ⟨1507417512,1251296145,-1715467362,342288099,1065687217,-718932668,-45326947,0,338442508,300850424,28534339,42612462,-795262416,4394152,57799392,0,18802362⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -1024 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[ezr,erz,ue,h.q.hi,h.pay.pole.1,h.cz,l0,y0,un,h.q.hc,h.pay.pos,kz,ur,h.bi]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[d0x0,h.so,h.q.hv.2,h.b0,h.q.hv.1,h.q.he.1,t0,az,hz.hw]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·rcases splitGap53 h.modT (by decide) (514) with d2x0|d2x0
     ·rcases step53 w (0) with d3x0|d3x0
      ·rcases step53 T (2049) with d4x0|d4x0
       ·rcases splitGap53 h.modT (by decide) (512) with d5x0|d5x0
        ·linarith only[ezr,h.q.hL,h.q.hi,h.cz,h.q.ha,h.q.hr,un,h.q.he.1,h.q.hc,t0,y0,d1x1,d5x0,h.bi,d3x0]
        ·exfalso;linarith only[un,d5x0,d4x0]
       ·rcases splitGap53 h.modT (by decide) (512) with d5x0|d5x0
        ·linarith only[ezr,d4x0,av,h.q.hL,h.q.hi,h.cz,h.q.hv.1,h.q.he.1,h.q.hc,t0,y0,d1x1,d5x0,h.bi,d3x0]
        ·linarith only[h.pay.floor,ezr,h.q.hL,h.q.hi,h.cz,h.q.ha,h.q.hr,un,h.q.he.1,h.q.hc,y0,d5x0,d1x1,h.bi,d3x0]
      ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
       ·linarith only[ezr,d3x0,erz,h.q.hL,h.cz,h.q.he.1,h.q.hc,t0,y0,d1x1,az,d2x0,h.bi,d4x0,hz.hw]
       ·linarith only[h.pay.floor,ezr,h.q.hv.2,h.q.hL,h.cz,h.q.hv.1,h.q.he.1,h.q.hc,d4x0,t0,y0,d1x1,az,h.bi,hz.hw]
     ·linarith only[h.pay.floor,ezr,h.q.hv.2,erz,h.q.hL,h.cz,h.q.hr,h.q.he.1,h.q.hc,y0,d2x0,d1x1,az,h.bi,hz.hw]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·linarith only[ezr,h.q.hv.2,av,erz,h.q.hL,h.cz,h.q.hr,h.q.he.1,h.q.hc,t0,y0,d2x1,d0x0,h.bi,hz.hw]
    ·linarith only[ezr,ez,h.q.hL,h.pay.pole.1,h.cz,h.q.hr,un,h.q.he.1,h.q.hc,t0,y0,d0x0,h.bi,h.limit,d1x1]
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exfalso;linarith only[d2x0,d1x0]
     ·exfalso;linarith only[d1x1,d2x0]
     ·linarith only[ezr,d1x2,erz,h.q.hL,h.pay.pole.1,h.cz,un,h.q.he.1,h.q.hc,t0,y0,d1x3,h.bi,d2x0,hz.hw]
     ·linarith only[h.q.hv.2,erz,h.q.hL,d2x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,t0,y0,ut,h.bi,d1x0,h.limit]
     ·linarith only[ezr,erz,h.q.hL,d2x1,d2x0,h.pay.pole.1,h.cz,h.q.hr,un,h.q.he.1,h.q.hc,t0,y0,h.bi,h.limit]
     ·linarith only[h.q.hv.2,d1x2,erz,h.q.hL,d2x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,t0,y0,ut,h.bi,d1x0]
     ·linarith only[ezr,h.q.hv.2,erz,h.q.hL,d2x0,h.cz,h.q.hr,h.q.he.1,h.q.hc,t0,y0,ut,h.bi,d1x0,h.limit]
     ·linarith only[ezr,h.q.hv.2,erz,h.q.hL,d2x0,h.cz,h.q.hr,h.q.he.1,h.q.hc,t0,y0,ut,h.bi,d1x0,h.limit]
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exfalso;linarith only[d2x0,d1x0]
     ·exfalso;linarith only[d1x1,d2x0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d1x0]
      ·exfalso;linarith only[d1x1,d3x0]
      ·linarith only[erz,h.q.hL,d2x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,t0,y0,ut,d1x3,h.bi,d1x0,d3x0]
      ·linarith only[h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,t0,y0,ut,h.bi,d1x0,h.limit]
      ·linarith only[ezr,erz,h.q.hL,d3x1,d3x0,h.pay.pole.1,h.cz,h.q.hr,un,h.q.he.1,h.q.hc,t0,y0,h.bi,h.limit]
      ·linarith only[ezr,ez,h.q.hL,d3x0,h.pay.pole.1,h.cz,h.q.hr,un,h.q.he.1,h.q.hc,t0,y0,d1x3,h.bi,hz.hw]
      ·linarith only[ezr,h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hr,h.q.he.1,h.q.hc,t0,y0,ut,h.bi,d1x0,h.limit]
      ·linarith only[ezr,h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hr,h.q.he.1,h.q.hc,t0,y0,ut,h.bi,d1x0,h.limit]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d1x0]
      ·exfalso;linarith only[d1x1,d3x0]
      ·linarith only[ezr,erz,h.q.hL,d2x1,h.cz,h.q.hr,h.q.he.1,h.q.hc,t0,y0,ut,d1x3,h.bi,d1x0,d3x0]
      ·linarith only[h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,t0,y0,ut,h.bi,d1x0,h.limit]
      ·linarith only[ezr,ez,erz,h.q.hL,d3x1,h.cz,h.q.hr,h.q.he.1,h.q.hc,t0,y0,ut,h.bi,d1x0,h.limit]
      ·linarith only[ezr,ez,erz,h.q.hL,d3x0,h.cz,h.q.hr,h.q.he.1,h.q.hc,t0,y0,ut,d1x3,h.bi,d1x0]
      ·linarith only[ezr,ez,erz,h.q.hL,d3x0,h.cz,h.q.hr,h.q.he.1,h.q.hc,t0,y0,ut,h.bi,d1x0,h.limit]
      ·linarith only[ezr,ez,erz,h.q.hL,d3x0,h.cz,h.q.hr,h.q.he.1,h.q.hc,t0,y0,ut,h.bi,d1x0,h.limit]
     ·linarith only[ezr,ez,erz,h.q.hL,d2x0,h.cz,h.q.hr,h.q.he.1,h.q.hc,t0,y0,ut,d1x3,h.bi,d1x0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d1x0]
      ·exfalso;linarith only[d1x1,d3x0]
      ·linarith only[ezr,erz,h.q.hL,d2x0,h.cz,h.q.hr,h.q.he.1,h.q.hc,t0,y0,ut,d1x3,h.bi,d1x0,d3x0]
      ·linarith only[h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,t0,y0,ut,h.bi,d1x0,h.limit]
      ·linarith only[ezr,ez,erz,h.q.hL,d3x1,h.cz,h.q.hr,h.q.he.1,h.q.hc,t0,y0,ut,h.bi,d1x0,h.limit]
      ·linarith only[ezr,ez,erz,h.q.hL,d3x0,h.cz,h.q.hr,h.q.he.1,h.q.hc,t0,y0,ut,d1x3,h.bi,d1x0]
      ·linarith only[ezr,ez,erz,h.q.hL,d3x0,h.cz,h.q.hr,h.q.he.1,h.q.hc,t0,y0,ut,h.bi,d1x0,h.limit]
      ·linarith only[ezr,ez,erz,h.q.hL,d3x0,h.cz,h.q.hr,h.q.he.1,h.q.hc,t0,y0,ut,h.bi,d1x0,h.limit]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d1x0]
      ·exfalso;linarith only[d1x1,d3x0]
      ·linarith only[ezr,erz,h.q.hL,d2x0,h.cz,h.q.hr,h.q.he.1,h.q.hc,t0,y0,ut,d1x3,h.bi,d1x0,d3x0]
      ·linarith only[h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hr,h.q.he.1,h.q.hc,t0,y0,ut,h.bi,d1x0,h.limit,hz.hw]
      ·linarith only[ezr,ez,erz,h.q.hL,d3x1,h.cz,h.q.hr,h.q.he.1,h.q.hc,t0,y0,ut,h.bi,d1x0,h.limit]
      ·linarith only[ezr,h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hr,h.q.he.1,h.q.hc,t0,y0,ut,d1x3,h.bi,d1x0]
      ·linarith only[ezr,ez,erz,h.q.hL,d3x0,h.cz,h.q.hr,h.q.he.1,h.q.hc,t0,y0,ut,h.bi,d1x0,h.limit]
      ·linarith only[ezr,ez,erz,h.q.hL,d3x0,h.cz,h.q.hr,h.q.he.1,h.q.hc,t0,y0,ut,h.bi,d1x0,h.limit]
    ·linarith only[h.q.hv.2,d1x2,erz,h.q.hL,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,t0,y0,ut,d1x3,h.bi,d1x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d1x0]
      ·exfalso;linarith only[d1x1,d3x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d1x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,t0,y0,ut,d1x3,h.bi,d1x0,d4x0]
       ·linarith only[h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,t0,y0,ut,h.bi,d1x0,h.limit]
       ·linarith only[h.q.hL,d4x1,d4x0,h.cz,h.q.hr,h.q.hc,t0,y0,ut,h.bi,d1x0,h.limit,d2x0,re,hz.hw]
       ·linarith only[h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hr,h.q.he.1,h.q.hc,t0,y0,ut,d1x3,h.bi,d1x0,d2x0]
       ·linarith only[h.q.hv.2,h.q.hL,d4x0,h.cz,h.q.hr,h.q.hc,t0,y0,ut,h.bi,d1x0,h.limit,d2x0,re,hz.hw]
       ·linarith only[h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hr,h.q.he.1,h.q.hc,t0,y0,ut,h.bi,d1x0,h.limit,d2x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d1x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[erz,h.q.hL,d3x1,h.cz,h.q.hr,h.q.he.1,h.q.hc,t0,y0,ut,d1x3,h.bi,d1x0,d4x0,d2x0]
       ·linarith only[h.q.hv.2,h.q.hL,d4x0,h.cz,h.q.hr,h.q.hc,t0,y0,ut,h.bi,d1x0,h.limit,d2x0,re,hz.hw]
       ·linarith only[h.q.hv.2,erz,h.q.hL,d4x1,h.cz,h.q.hr,h.q.he.1,h.q.hc,t0,y0,ut,h.bi,d1x0,h.limit,d2x0]
       ·linarith only[h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hr,h.q.he.1,h.q.hc,t0,y0,ut,d1x3,h.bi,d1x0,d2x0]
       ·linarith only[h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hr,h.q.he.1,h.q.hc,t0,y0,ut,h.bi,d1x0,h.limit,d2x0]
       ·linarith only[h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hr,h.q.he.1,h.q.hc,t0,y0,ut,h.bi,d1x0,h.limit,d2x0]
      ·linarith only[h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hr,h.q.he.1,h.q.hc,t0,y0,ut,d1x3,h.bi,d1x0,d2x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d1x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[erz,h.q.hL,d3x0,h.cz,h.q.hr,h.q.he.1,h.q.hc,t0,y0,ut,d1x3,h.bi,d1x0,d4x0,d2x0]
       ·linarith only[h.q.hv.2,h.q.hL,d4x0,h.cz,h.q.hr,h.q.hc,t0,y0,ut,h.bi,d1x0,h.limit,d2x0,re,hz.hw]
       ·linarith only[h.q.hv.2,erz,h.q.hL,d4x1,h.cz,h.q.hr,h.q.he.1,h.q.hc,t0,y0,ut,h.bi,d1x0,h.limit,d2x0]
       ·linarith only[h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hr,h.q.he.1,h.q.hc,t0,y0,ut,d1x3,h.bi,d1x0,d2x0]
       ·linarith only[h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hr,h.q.he.1,h.q.hc,t0,y0,ut,h.bi,d1x0,h.limit,d2x0]
       ·linarith only[h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hr,h.q.he.1,h.q.hc,t0,y0,ut,h.bi,d1x0,h.limit,d2x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d1x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[erz,h.q.hL,d3x0,h.cz,h.q.hr,h.q.he.1,h.q.hc,t0,y0,ut,d1x3,h.bi,d1x0,d4x0,d2x0]
       ·linarith only[h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,t0,y0,ut,h.bi,d1x0,h.limit]
       ·linarith only[h.q.hv.2,erz,h.q.hL,d4x1,h.cz,h.q.hr,h.q.he.1,h.q.hc,t0,y0,ut,h.bi,d1x0,h.limit,d2x0]
       ·linarith only[h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hr,h.q.he.1,h.q.hc,t0,y0,ut,d1x3,h.bi,d1x0,d2x0]
       ·linarith only[h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hr,h.q.he.1,h.q.hc,t0,y0,ut,h.bi,d1x0,h.limit,d2x0]
       ·linarith only[h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hr,h.q.he.1,h.q.hc,t0,y0,ut,h.bi,d1x0,h.limit,d2x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d1x0]
      ·exfalso;linarith only[d1x1,d3x0]
      ·linarith only[d2x1,d2x0,ve,h.q.hL,d3x0,h.q.hi,h.pay.pole.1,h.cz,h.q.hc,t0,vr,y0,d1x3,h.bi,d2x5]
      ·linarith only[d2x1,d2x0,ve,h.q.hL,d3x1,h.q.hi,h.pay.pole.1,h.cz,h.q.hc,t0,vr,y0,d1x3,h.bi,d2x5]
      ·linarith only[d2x1,d2x0,ve,h.q.hL,d3x0,h.q.hi,h.pay.pole.1,h.cz,h.q.hc,t0,vr,y0,d1x3,h.bi,d2x5]
      ·linarith only[d2x1,d2x0,ve,h.q.hL,d3x0,h.q.hi,h.pay.pole.1,h.cz,h.q.hc,t0,vr,y0,d1x3,h.bi,d2x5]
      ·linarith only[d2x1,d2x0,ve,h.q.hL,d3x0,h.q.hi,h.pay.pole.1,h.cz,h.q.hc,t0,vr,y0,d1x3,h.bi,d2x5]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d1x0]
      ·exfalso;linarith only[d1x1,d3x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d1x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,t0,y0,ut,d1x3,h.bi,d1x0,d4x0]
       ·linarith only[h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,t0,y0,ut,h.bi,d1x0,h.limit]
       ·linarith only[erz,h.q.hL,d4x1,d4x0,h.cz,h.q.hr,h.q.he.1,h.q.hc,t0,y0,ut,h.bi,d1x0,h.limit,d2x0]
       ·linarith only[h.q.hv.2,h.q.hL,d4x0,h.cz,h.q.hr,h.q.hc,t0,y0,ut,d1x3,h.bi,d1x0,d2x0,re,hz.hw]
       ·linarith only[h.q.hv.2,h.q.hL,d4x0,h.cz,h.q.hr,h.q.hc,t0,y0,ut,h.bi,d1x0,h.limit,d2x0,re,hz.hw]
       ·linarith only[h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hr,h.q.he.1,h.q.hc,t0,y0,ut,h.bi,d1x0,h.limit,d2x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d1x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[erz,h.q.hL,d3x1,h.cz,h.q.hr,h.q.he.1,h.q.hc,t0,y0,ut,d1x3,h.bi,d1x0,d4x0,d2x0]
       ·linarith only[h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,t0,y0,ut,h.bi,d1x0,h.limit]
       ·linarith only[h.q.hv.2,erz,h.q.hL,d4x1,h.cz,h.q.hr,h.q.he.1,h.q.hc,t0,y0,ut,h.bi,d1x0,h.limit,d2x0]
       ·linarith only[h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,t0,y0,ut,d1x3,h.bi,d1x0]
       ·linarith only[h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hr,h.q.he.1,h.q.hc,t0,y0,ut,h.bi,d1x0,h.limit,d2x0]
       ·linarith only[h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hr,h.q.he.1,h.q.hc,t0,y0,ut,h.bi,d1x0,h.limit,d2x0]
      ·linarith only[h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,t0,y0,ut,d1x3,h.bi,d1x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d1x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[erz,h.q.hL,d3x0,h.cz,h.q.hr,h.q.he.1,h.q.hc,t0,y0,ut,d1x3,h.bi,d1x0,d4x0,d2x0]
       ·linarith only[h.q.hv.2,h.q.hL,d4x0,h.cz,h.q.hr,h.q.hc,t0,y0,ut,h.bi,d1x0,h.limit,d2x0,re,hz.hw]
       ·linarith only[h.q.hv.2,erz,h.q.hL,d4x1,h.cz,h.q.hr,h.q.he.1,h.q.hc,t0,y0,ut,h.bi,d1x0,h.limit,d2x0]
       ·linarith only[h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,t0,y0,ut,d1x3,h.bi,d1x0]
       ·linarith only[h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hr,h.q.he.1,h.q.hc,t0,y0,ut,h.bi,d1x0,h.limit,d2x0]
       ·linarith only[h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hr,h.q.he.1,h.q.hc,t0,y0,ut,h.bi,d1x0,h.limit,d2x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d1x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[erz,h.q.hL,d3x0,h.cz,h.q.hr,h.q.he.1,h.q.hc,t0,y0,ut,d1x3,h.bi,d1x0,d4x0,d2x0]
       ·linarith only[h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,t0,y0,ut,h.bi,d1x0,h.limit]
       ·linarith only[h.q.hv.2,erz,h.q.hL,d4x1,h.cz,h.q.hr,h.q.he.1,h.q.hc,t0,y0,ut,h.bi,d1x0,h.limit,d2x0]
       ·linarith only[h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,t0,y0,ut,d1x3,h.bi,d1x0]
       ·linarith only[h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hr,h.q.he.1,h.q.hc,t0,y0,ut,h.bi,d1x0,h.limit,d2x0]
       ·linarith only[h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hr,h.q.he.1,h.q.hc,t0,y0,ut,h.bi,d1x0,h.limit,d2x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d1x0]
      ·exfalso;linarith only[d1x1,d3x0]
      ·linarith only[d2x1,d2x0,ve,h.q.hL,d3x0,h.q.hi,h.pay.pole.1,h.cz,h.q.hc,t0,vr,y0,d1x3,h.bi,d2x5]
      ·linarith only[d2x1,d2x0,ve,h.q.hL,d3x1,h.q.hi,h.pay.pole.1,h.cz,h.q.hc,t0,vr,y0,d1x3,h.bi,d2x5]
      ·linarith only[d2x1,d2x0,ve,h.q.hL,d3x0,h.q.hi,h.pay.pole.1,h.cz,h.q.hc,t0,vr,y0,d1x3,h.bi,d2x5]
      ·linarith only[d2x1,d2x0,ve,h.q.hL,d3x0,h.q.hi,h.pay.pole.1,h.cz,h.q.hc,t0,vr,y0,d1x3,h.bi,d2x5]
      ·linarith only[d2x1,d2x0,ve,h.q.hL,d3x0,h.q.hi,h.pay.pole.1,h.cz,h.q.hc,t0,vr,y0,d1x3,h.bi,d2x5]
  ·have tf:4*(k-r+w)≤ -1024:=by omega
   linarith only[ez,uv,h.q.hL,kwz,h.q.hi,h.cz,h.q.hc,h.pay.pos,y0,kz,ut,tf,h.bi,uk]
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
     ·linarith only[h.so,d2x0,av,h.q.hL,h.q.hi,h.b0,h.pay.pole.1,h.cz,h.q.ha,un,h.pay.pos,hg,z0x1,d1x0,cm,h.q.he.2]
     ·linarith only[h.so,ie,uv,h.q.hL,h.pay.pole.1,h.cz,un,h.pay.pos,hg,z0x0,d2x0,z0x1,cm,h.bi,h.q.he.2]
    ·rcases more (by omega) with d2x0|d2x0
     ·linarith only[h.so,d2x0,av,h.q.hL,h.q.hi,h.b0,h.cz,h.q.ha,h.pay.pos,hg,ut,z0x0,z0x1,cm,d0x0,h.q.he.2]
     ·linarith only[h.so,ie,uv,h.q.hL,h.pay.pole.1,h.cz,un,h.pay.pos,hg,z0x0,d2x0,z0x1,cm,h.bi,h.q.he.2]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·rcases hf with d2x0|d2x0
     ·rcases more (by omega) with d3x0|d3x0
      ·linarith only[h.so,d3x0,av,h.q.hL,h.q.hi,h.b0,h.cz,h.q.ha,h.pay.pos,hg,d0x0,z0x1,d2x0,cm,d0x1,h.q.he.2]
      ·linarith only[h.so,h.q.hv.2,av,h.q.hL,h.cz,h.pay.pos,hg,d0x0,z0x0,d1x1,d3x0,z0x1,cm,d0x1,um,h.q.he.2]
     ·rcases more (by omega) with d3x0|d3x0
      ·linarith only[h.so,d3x0,av,h.q.hL,h.q.hi,h.b0,h.cz,h.q.ha,h.q.hv.1,h.pay.pos,hg,d0x0,z0x0,z0x1,cm,h.q.he.2]
      ·linarith only[h.so,h.q.hv.2,av,h.q.hL,h.cz,h.pay.pos,hg,d0x0,z0x0,d1x1,d3x0,z0x1,cm,d0x1,um,h.q.he.2]
  ·linarith only[her,h.so,ie,uv,h.q.hL,z0x0,h.q.hi,h.cz,h.pay.pos,hg,z0x1,ut,cm,h.bi,gr]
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
    ·linarith only[hk,h.so,av,h.q.hi,h.pay.pole.1,h.cz,hL,h.q.ha,h.q.hv.1,h.q.hc,h.pay.pos,hg,wax1,hs,d0x0,wax0,h.q.he.2]
    ·linarith only[hk,h.so,h.q.hv.2,uv,h.q.hi,h.pay.pole.1,h.cz,hL,h.q.hc,h.pay.pos,hg,wax1,d0x0,h.bi,wax0,h.q.he.2]
   ·rcases nu with d0x0|d0x0
    ·linarith only[hk,h.so,av,h.q.hi,h.pay.pole.1,h.cz,h.q.ha,h.q.hv.1,h.q.hc,h.pay.pos,hg,wax3,wax1,hs,d0x0,wax0,h.q.he.2]
    ·linarith only[hk,h.so,h.q.hv.2,uv,h.q.hi,h.pay.pole.1,h.cz,h.q.hc,h.pay.pos,hg,wax3,wax1,d0x0,h.bi,wax0,h.q.he.2]
   ·rcases nu with d0x0|d0x0
    ·linarith only[hk,h.so,av,h.q.hi,h.pay.pole.1,h.cz,h.q.ha,h.q.hv.1,h.q.hc,h.pay.pos,hg,wax1,hs,d0x0,wax3,wax0,h.q.he.2]
    ·linarith only[hk,h.so,h.q.hv.2,uv,h.q.hi,h.pay.pole.1,h.cz,h.q.hc,h.pay.pos,hg,wax1,wax3,d0x0,h.bi,wax0,h.q.he.2]
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·linarith only[g0x0,ue,h.q.hi,h.pay.pole.1,h.cz,h.q.hr,h.q.hc,h.pay.pos,ur,wax2,wax0,h.q.hs,h.bi,d0x0,uk]
    ·have vr:=hv d0x0
     linarith only[g0x0,d0x0,hk,h.so,h.q.hi,h.pay.pole.1,h.cz,h.q.hc,h.pay.pos,vr,wax2,wax0,h.bi,d0x5,h.q.he.2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[hk,y,h.so,av,ue,h.q.hi,h.pay.pole.1,h.cz,h.q.ha,un,h.pay.pos,g0x0,hs,d0x0,cm,lmu,h.q.he.2]
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[hk,y,h.so,h.q.hv.2,uv,h.q.hi,h.pay.pole.1,h.cz,h.pay.pos,g0x0,d0x0,cm,lmu,h.bi,d1x0,h.q.he.2]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d2x0,g0x0]
     ·linarith only[hk,d2x1,y,h.so,uv,ue,h.q.hi,h.cz,h.pay.pos,g0x0,rv,ur,ut,d1x0,d1x1,h.bi]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·linarith only[d2x0,y,ue,h.q.hi,h.pay.pole.1,h.cz,h.q.hr,h.pay.pos,d2x1,ur,d1x0,d1x1,h.q.hs,h.bi,d3x0,uk]
      ·have vr:=hv d3x0
       linarith only[d2x0,d3x0,hk,y,h.so,h.q.hi,h.pay.pole.1,h.cz,h.pay.pos,vr,d2x1,d1x0,d1x1,h.bi,d3x5,h.q.he.2]
     ·linarith only[hk,y,h.so,uv,ue,h.q.hi,h.cz,h.pay.pos,rv,ur,ut,d2x1,d1x0,d1x1,cm,h.bi]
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
   ·linarith only[wax0,high.eq,av,hw,la,h.b0,h.pay.pole.1,h.cz,wax1,h.q.hv.1,h.q.hc,h.pay.pos,hg,wax2,ut,h.q.he.2]
   ·rcases splitGap53 h.q.hp (by decide) (460) with d0x0|d0x0
    ·linarith only[wax0,high.eq,av,la,h.q.hL,h.b0,h.pay.pole.1,h.cz,h.q.ha,h.q.hv.1,h.q.hc,h.pay.pos,hg,wax1,d0x0,h.q.he.2]
    ·linarith only[wax0,high.eq,h.so,av,h.q.hL,h.q.hi,h.b0,h.pay.pole.1,h.cz,un,h.q.hc,h.pay.pos,hg,wax1,d0x0,h.q.he.2]
   ·linarith only[wax0,high.eq,av,la,h.q.hi,h.b0,h.pay.pole.1,h.cz,wax1,h.q.hv.1,h.q.hc,h.pay.pos,hg,wax3,ut,h.q.he.2]
   ·linarith only[wax0,high.eq,av,la,h.q.hL,h.q.hi,h.b0,h.pay.pole.1,h.cz,h.q.hv.1,h.q.hc,h.pay.pos,hg,wax2,ut,h.q.he.2]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exfalso;linarith only[d0x0,d1x0]
     ·linarith only[wax0,g0x0,high.eq,lm,h.pay.floor,h.q.hv.2,ie,av,uv,h.cz,wax1,h.q.hc,wax2,d1x1,h.bi,high.w2]
    ·linarith only[wax0,g0x0,high.eq,h.q.hv.2,h.cz,wax1,h.q.hv.1,h.q.hc,wax2,ut,d0x2,d0x3,h.bi,d0x0,h.q.he.2,high.w2]
    ·linarith only[wax0,g0x0,high.eq,lm,ie,h.cz,wax1,h.q.hc,wax2,ut,high.w5,d0x3,h.bi,d0x0,h.q.he.2,high.w2]
    ·linarith only[wax0,g0x0,high.eq,lm,h.q.hv.2,ie,h.cz,wax1,h.q.hv.1,h.q.hc,wax2,ut,d0x1,d0x3,h.bi,d0x0]
    ·linarith only[wax0,g0x0,high.eq,lm,h.q.hv.2,ie,h.cz,wax1,h.q.hv.1,h.q.hc,wax2,ut,d0x1,d0x3,h.bi,d0x0]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[g0x0,high.eq,lm,h.pay.floor,h.q.hv.2,av,h.q.hL,h.pay.pole.1,h.cz,h.q.hv.1,h.q.hc,y7,wax0,h.bi,h.q.he.2,high.w2]
    ·linarith only[g0x0,high.eq,lm,h.pay.floor,h.q.hv.2,av,h.q.hL,h.pay.pole.1,h.cz,h.q.hv.1,h.q.hc,wax1,ge8,h.bi,h.q.he.2,high.w2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[g0x0,high.eq,g0x1,lm,av,la,h.q.hL,h.q.hi,h.b0,h.pay.pole.1,h.cz,h.pay.pos,y,ut,h.q.he.2,high.w2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[g0x0,high.eq,lm,av,la,h.q.hL,h.q.hi,h.b0,h.pay.pole.1,h.cz,h.pay.pos,y,g0x1,ut,h.q.he.2,high.w2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[high.eq,lm,av,la,h.q.hL,h.q.hi,h.b0,h.pay.pole.1,h.cz,h.pay.pos,y,ut,g0x0,g0x1,h.q.he.2,high.w2]
theorem cashA128x68p7fe7469eb5:Rules53 .a 128 ⟨1630545684,1210231624,-1676618815,492780433,883226749,-1375991182,0,0,405588424,1075365550,27953100,82737355,-817905366,202265692,54364509,31596451,33710932⟩:=by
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
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·exfalso;linarith only[d1x0,d0x0]
    ·linarith only[z0x0,ezr,ez,h.q.hv.2,h.q.hL,h.cz,h.q.hv.1,h.q.hc,h.q.hX,z0x1,ut,rb,h.bi,h.limit,d1x1,d0x0]
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exfalso;linarith only[d2x0,d0x0]
     ·exfalso;linarith only[d1x1,d2x0]
     ·linarith only[z0x0,ez,d1x2,erz,h.q.hL,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,d2x0,d0x0]
     ·linarith only[z0x0,ez,erz,h.q.hL,d2x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,d0x0]
     ·linarith only[z0x0,ezr,h.q.hv.2,erz,h.q.hL,d2x1,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,d0x0]
     ·linarith only[z0x0,h.q.hv.2,d1x2,erz,h.q.hL,d2x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d0x0]
     ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d2x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,re,d0x0]
     ·linarith only[z0x0,ezr,h.q.hv.2,erz,h.q.hL,d2x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,d0x0]
    ·rcases h.zero66 with d2x0|d2x0|d2x0|d2x0
     ·exfalso;linarith only[d2x0,d0x0]
     ·exfalso;linarith only[d1x1,d2x0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d0x0]
      ·exfalso;linarith only[d1x1,d3x0]
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d0x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[z0x0,erz,h.q.hL,d4x0,h.cz,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,hz.hw,d3x0,d0x0]
       ·linarith only[z0x0,ezr,erz,h.q.hL,d4x1,h.cz,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,d3x0,d2x0,d0x0]
       ·linarith only[z0x0,ezr,erz,h.q.hL,d4x0,h.cz,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,d3x0,d2x0,d0x0]
       ·linarith only[z0x0,ezr,erz,h.q.hL,d4x0,h.cz,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,d3x0,d2x0,d0x0]
       ·linarith only[z0x0,ezr,erz,h.q.hL,d4x0,h.cz,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,d3x0,d2x0,d0x0]
      ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,d0x0]
      ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d3x1,d3x0,h.cz,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,d2x0,d0x0]
      ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,d2x0,d0x0]
      ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,d2x0,d0x0]
      ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,d2x0,d0x0]
     ·linarith only[z0x0,ezr,erz,h.q.hL,h.q.hi,h.cz,h.q.hv.1,un,h.q.hc,h.pay.pole.1,h.q.hX,z0x1,d1x3,h.bi,d2x0,h.q.he.2]
    ·linarith only[z0x0,ezr,ez,d1x2,erz,h.q.hL,h.cz,h.q.hv.1,h.q.hc,h.pay.pole.1,h.q.hX,z0x1,ut,d1x3,h.bi,hz.hw]
    ·rcases h.noGPay with d2x0|⟨d2x0,d2x1⟩|d2x0
     ·exfalso;linarith only[z0x0,d2x0,h.so,h.q.hv.2,h.b0,h.q.hv.1,h.q.he.1,az,hz.hw]
     ·exfalso;linarith only[d2x0,d0x0]
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d0x0]
      ·exfalso;linarith only[d1x1,d3x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d0x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[z0x0,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,d4x0,d0x0]
       ·linarith only[z0x0,ez,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,d0x0]
       ·linarith only[z0x0,ez,erz,h.q.hL,d4x1,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,d0x0]
       ·linarith only[z0x0,ez,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,d0x0]
       ·linarith only[z0x0,ez,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,d0x0]
       ·linarith only[z0x0,ez,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,d0x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d0x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[z0x0,ezr,erz,h.q.hL,d3x1,d3x0,h.cz,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,d4x0,re,d0x0]
       ·linarith only[z0x0,ez,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,d0x0]
       ·linarith only[z0x0,ez,h.q.hv.2,erz,h.q.hL,d4x1,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,d0x0]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,hz.hw,d0x0]
       ·linarith only[z0x0,ez,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,d0x0]
       ·linarith only[z0x0,ez,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,d0x0]
      ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,hz.hw,d0x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d0x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[z0x0,ezr,erz,h.q.hL,d3x0,h.cz,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,d4x0,re,d0x0]
       ·linarith only[z0x0,ez,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,d0x0]
       ·linarith only[z0x0,ez,h.q.hv.2,erz,h.q.hL,d4x1,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,d0x0]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,hz.hw,d0x0]
       ·linarith only[z0x0,ez,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,d0x0]
       ·linarith only[z0x0,ez,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,d0x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d0x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[z0x0,ezr,erz,h.q.hL,d3x0,h.cz,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,d4x0,re,d0x0]
       ·linarith only[z0x0,ez,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,d0x0]
       ·linarith only[z0x0,ez,h.q.hv.2,erz,h.q.hL,d4x1,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,d0x0]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,hz.hw,d0x0]
       ·linarith only[z0x0,ez,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,d0x0]
       ·linarith only[z0x0,ez,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,d0x0]
    ·rcases h.noGPay with d2x0|⟨d2x0,d2x1⟩|d2x0
     ·exfalso;linarith only[z0x0,d2x0,h.so,h.q.hv.2,h.b0,h.q.hv.1,h.q.he.1,az,hz.hw]
     ·exfalso;linarith only[d2x0,d0x0]
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d0x0]
      ·exfalso;linarith only[d1x1,d3x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d0x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[z0x0,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,d4x0,d0x0]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,d0x0]
       ·linarith only[z0x0,ezr,ez,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,un,h.q.hc,h.pay.pole.1,h.q.hX,z0x1,h.bi,h.limit]
       ·linarith only[z0x0,ez,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,d0x0]
       ·linarith only[z0x0,ez,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,d0x0]
       ·linarith only[z0x0,ez,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,d0x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d0x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[z0x0,ezr,erz,h.q.hL,d3x1,h.cz,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,d4x0,re,d0x0]
       ·linarith only[z0x0,ez,erz,h.q.hL,d4x0,h.cz,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,hz.hw,d0x0]
       ·linarith only[z0x0,ezr,ez,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,un,h.q.hc,h.pay.pole.1,h.q.hX,z0x1,h.bi,h.limit,hz.hw]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,hz.hw,d0x0]
       ·linarith only[z0x0,ezr,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,un,h.q.hc,h.pay.pole.1,h.q.hX,z0x1,h.bi,h.limit,hz.hw]
       ·linarith only[z0x0,ez,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,d0x0]
      ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,hz.hw,d0x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d0x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[z0x0,ezr,erz,h.q.hL,d3x0,h.cz,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,d4x0,re,d0x0]
       ·linarith only[z0x0,ez,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,d0x0]
       ·linarith only[z0x0,ezr,h.q.hv.2,erz,h.q.hL,d4x1,h.cz,h.q.hv.1,un,h.q.hc,h.pay.pole.1,h.q.hX,z0x1,h.bi,h.limit,hz.hw]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,hz.hw,d0x0]
       ·linarith only[z0x0,ezr,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,un,h.q.hc,h.pay.pole.1,h.q.hX,z0x1,h.bi,h.limit,hz.hw]
       ·linarith only[z0x0,ez,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,d0x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d0x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[z0x0,ezr,erz,h.q.hL,d3x0,h.cz,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,d4x0,re,d0x0]
       ·linarith only[z0x0,ez,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,d0x0]
       ·linarith only[z0x0,ez,h.q.hv.2,erz,h.q.hL,d4x1,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,d0x0]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,hz.hw,d0x0]
       ·linarith only[z0x0,ez,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,d0x0]
       ·linarith only[z0x0,ez,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,d0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·linarith only[z0x0,h.pay.floor,ezr,av,erz,h.q.hL,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ur,d1x1,h.bi]
  ·linarith only[z0x0,h.pay.floor,ezr,ez,h.q.hv.2,h.q.hL,h.q.hv.1,h.q.hc,z0x1,h.q.hX,z0x2,az,rb,h.bi,hz.hw,re]
  ·linarith only[h.pay.floor,ezr,ez,h.q.hv.2,h.q.hL,h.cz,h.q.hv.1,h.q.hc,h.q.hX,z0x1,z0x0,az,rb,h.bi,hz.hw,re]
  ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases h.fix with d1x0|⟨d1x0,d1x1,d1x2⟩
    ·rcases splitGap53 h.q.hp (by decide) (15) with d2x0|d2x0
     ·exfalso;linarith only[z0x0,ez,kwz,h.q.hv.1,d2x0]
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·exfalso;linarith only[d3x0,d1x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
       ·rcases step53 w (0) with d5x0|d5x0
        ·linarith only[z0x0,h.q.hL,z0x1,kwz,h.q.hi,h.cz,h.q.hc,h.pay.pos,z0x2,d2x0,ut,h.bi,d5x0,d0x0,d1x0]
        ·linarith only[ez,d5x0,h.so,h.q.hL,z0x1,h.b0,h.cz,h.q.hv.1,h.q.hc,h.pay.pos,z0x2,d2x0,ut,d4x0,ay,d3x1,d1x0]
       ·rcases step53 w (0) with d5x0|d5x0
        ·linarith only[z0x0,h.q.hL,z0x1,kwz,h.q.hi,h.cz,h.q.hc,h.pay.pos,z0x2,d2x0,ut,h.bi,d5x0,d0x0,d1x0]
        ·linarith only[z0x0,ez,d5x0,h.so,h.q.hL,z0x1,h.b0,h.cz,h.q.hv.1,h.q.hc,h.pay.pos,z0x2,ut,h.q.he.2,d1x0]
      ·linarith only[z0x0,h.pay.floor,ez,h.so,d3x1,d3x2,h.q.hL,z0x1,h.cz,h.q.hc,z0x2,ut,h.bi,d0x0,h.q.he.2,d1x0]
      ·linarith only[z0x0,h.so,d3x1,d3x2,h.q.hL,z0x1,h.q.hi,h.cz,h.q.hc,z0x2,ut,d3x3,h.bi,d0x0,h.q.he.2,d1x0]
      ·linarith only[z0x0,h.pay.floor,ez,h.so,d3x1,d3x2,h.q.hL,z0x1,h.cz,h.q.hc,z0x2,ut,h.bi,d0x0,h.q.he.2,d1x0]
      ·linarith only[z0x0,h.so,d3x1,d3x2,h.q.hL,z0x1,h.q.hi,h.cz,h.q.hc,z0x2,ut,d3x3,h.bi,d0x0,h.q.he.2,d1x0]
      ·linarith only[z0x0,h.so,d3x1,d3x2,h.q.hL,z0x1,h.q.hi,h.cz,h.q.hc,z0x2,ut,d3x3,h.bi,d0x0,h.q.he.2,d1x0]
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases splitGap53 h.q.hp (by decide) (15) with d3x0|d3x0
      ·exfalso;linarith only[z0x0,ez,kwz,h.q.hv.1,d3x0]
      ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
       ·exfalso;linarith only[d1x0,d4x0,d2x0]
       ·linarith only[z0x0,h.so,h.q.hL,z0x1,h.q.hi,h.cz,h.q.hc,h.pay.pos,z0x2,d3x0,d4x0,h.bi,d0x0,d2x0,h.q.he.2]
     ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
      ·exfalso;linarith only[d1x0,d3x0]
      ·rcases splitGap53 h.q.hp (by decide) (15) with d4x0|d4x0
       ·exfalso;linarith only[z0x0,ez,kwz,h.q.hv.1,d4x0]
       ·rcases step53 T (10) with d5x0|d5x0
        ·linarith only[z0x0,h.q.hL,z0x1,h.q.hi,h.cz,h.q.hc,d2x0,d2x2,z0x2,d4x0,d3x1,h.bi,d0x0,uk,h.q.he.2,d5x0]
        ·linarith only[d5x0,h.q.hL,z0x1,h.q.hi,h.cz,h.q.hc,h.pay.pos,z0x2,d4x0,h.bi,d0x0,uk,um,h.q.he.2]
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d0x0
    rcases h.neg hz with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[z0x0,d0x0,ve,h.q.hL,z0x1,h.q.hi,h.cz,d1x0,h.q.hc,h.pay.pos,h.pay.pole.1,d0x3,z0x2,h.bi,d0x5]
    ·linarith only[z0x0,d0x0,ve,h.q.hL,z0x1,h.q.hi,h.cz,h.q.hc,h.pay.pos,h.pay.pole.1,z0x2,kz,h.bi,d1x1,d0x5]
  ·linarith only[z0x0,ez,uv,h.q.hL,kwz,h.q.hi,h.q.hc,h.pay.pos,z0x1,h.q.hX,z0x2,kz,ut,h.bi,uk]
  ·linarith only[ez,z0x1,uv,h.q.hL,kwz,h.q.hi,h.cz,h.q.hc,h.pay.pos,h.q.hX,kz,ut,z0x0,h.bi,uk]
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
   ·linarith only[z0x1,d0x0,h.so,av,h.q.hL,h.q.hi,h.cz,h.q.ha,h.q.hv.1,h.pay.pos,h.pay.pole.1,hg,h.q.hX,z0x0,cm,h.bi,h.q.he.2]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.so,h.q.hv.2,uv,h.q.hL,z0x0,h.cz,h.pay.pos,h.pay.pole.1,hg,h.q.hX,z0x2,ut,d0x0,cm,h.bi,h.q.he.2]
   ·linarith only[d0x0,h.so,av,h.q.hL,h.q.hi,h.cz,h.q.ha,h.q.hv.1,h.pay.pos,h.pay.pole.1,hg,h.q.hX,z0x2,z0x1,cm,h.bi,h.q.he.2]
  ·linarith only[z0x0,her,h.so,ie,uv,h.q.hi,h.cz,z0x1,h.pay.pos,hg,h.q.hX,z0x2,ut,cm,h.bi,gr]
  ·linarith only[h.pay.floor,her,ie,av,uv,h.q.hL,h.q.hi,h.cz,h.pay.pole.1,h.q.hX,z0x1,z0x0,cm,h.bi,gr,hw,h.q.he.2]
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
    ·linarith only[hk,h.so,av,hX,h.q.hi,h.cz,hL,h.q.ha,h.q.hv.1,h.q.hc,h.pay.pos,h.pay.pole.1,hg,wax1,d0x0,h.bi,wax0,h.q.he.2]
    ·linarith only[hk,h.so,h.q.hv.2,uv,hX,h.cz,hL,h.q.hc,h.pay.pos,h.pay.pole.1,hg,wax1,ut,d0x0,h.bi,wax0,h.q.he.2]
   ·rcases nu with d0x0|d0x0
    ·linarith only[hk,h.so,av,h.q.hi,h.cz,wax2,h.q.ha,h.q.hv.1,h.q.hc,h.pay.pos,h.pay.pole.1,hg,wax3,wax1,d0x0,h.bi,wax0,h.q.he.2]
    ·linarith only[hk,h.so,h.q.hv.2,uv,h.cz,wax2,h.q.hc,h.pay.pos,h.pay.pole.1,hg,wax3,wax1,ut,d0x0,h.bi,wax0,h.q.he.2]
   ·rcases nu with d0x0|d0x0
    ·linarith only[hk,h.so,av,h.q.hi,h.cz,h.q.ha,h.q.hv.1,h.q.hc,h.pay.pos,h.pay.pole.1,hg,wax2,wax1,d0x0,wax3,h.bi,wax0,h.q.he.2]
    ·linarith only[hk,h.so,h.q.hv.2,uv,h.cz,h.q.hc,h.pay.pos,h.pay.pole.1,hg,wax2,wax1,ut,wax3,d0x0,h.bi,wax0,h.q.he.2]
   ·linarith only[g0x0,hk,h.so,ue,h.q.hi,h.cz,h.q.hc,h.pay.pos,h.pay.pole.1,wax2,rv,ur,ut,wax1,wax0,h.bi]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[y,h.so,av,ue,h.q.hi,h.cz,h.q.ha,h.q.hv.1,h.pay.pos,h.pay.pole.1,g0x0,hs,d0x0,cm,lmu,xmu,h.bi,h.q.he.2]
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[hk,y,h.so,h.q.hv.2,uv,h.cz,h.pay.pos,h.pay.pole.1,g0x0,ut,d0x0,cm,lmu,xmu,h.bi,d1x0,h.q.he.2]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d2x0,g0x0]
     ·linarith only[hk,d2x1,y,h.so,ue,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,g0x0,rv,ur,ut,d1x0,d1x1,xmu,h.bi]
     ·linarith only[d2x0,hk,y,h.so,ue,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,d2x1,rv,ur,ut,d1x0,d1x1,xmu,h.bi]
     ·linarith only[hk,y,h.so,ue,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,rv,ur,ut,d2x1,d1x0,d1x1,cm,xmu,h.bi]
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
   ·linarith only[wax0,high.eq,h.so,ie,av,hw,la,h.b0,h.cz,wax1,h.q.hv.1,h.q.hc,h.pay.pos,h.pay.pole.1,hg,h.q.hX,wax2]
   ·linarith only[wax0,high.eq,h.so,av,la,h.q.hL,h.q.hi,h.b0,h.cz,h.q.hv.1,h.q.he.1,h.q.hc,h.pay.pos,h.pay.pole.1,hg,h.q.hX,wax1]
   ·linarith only[wax0,high.eq,h.so,av,la,wax2,h.q.hi,h.b0,h.cz,wax1,h.q.hv.1,h.q.he.1,h.q.hc,h.pay.pos,h.pay.pole.1,hg,wax3]
   ·rcases step53 r (89) with d0x0|d0x0
    ·linarith only[wax0,high.eq,ie,av,la,h.q.hL,h.b0,h.cz,wax1,h.q.hv.1,un,h.q.hc,h.pay.pos,h.pay.pole.1,hg,wax2,d0x0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·linarith only[g0x0,high.eq,d0x0,la,h.q.hL,h.q.hi,h.b0,h.cz,wax1,h.q.hc,h.pay.pos,h.pay.pole.1,wax2,d1x0,d2x0,h.q.he.2]
      ·linarith only[wax0,high.eq,h.so,h.q.hL,h.q.hi,h.cz,wax1,h.q.hc,h.pay.pos,hg,d2x1,d2x2,wax2,h.bi,d1x0,um,h.q.he.2]
     ·linarith only[wax0,high.eq,d1x1,d1x0,h.so,h.q.hL,h.q.hi,h.cz,wax1,h.q.hc,h.pay.pos,h.pay.pole.1,hg,wax2,h.bi,d1x5,h.q.he.2]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exfalso;linarith only[d0x0,d1x0]
     ·linarith only[wax0,g0x0,high.eq,lm,h.pay.floor,ie,av,uv,h.q.hi,h.cz,wax1,h.q.hc,h.q.hX,wax2,d1x1,h.bi,high.w2]
    ·rcases step53 p (373) with d1x0|d1x0
     ·linarith only[wax0,g0x0,high.eq,h.q.hv.2,d0x1,h.cz,wax1,h.q.hv.1,h.q.hc,h.q.hX,wax2,ut,d0x3,h.bi,h.q.he.2,d1x0,d0x0]
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases step53 b (0) with d3x0|d3x0
       ·linarith only[wax0,g0x0,high.eq,lm,d1x0,h.cz,wax1,h.q.ha,h.q.hc,h.q.hX,wax2,ut,d0x3,d3x0,high.w2,d2x0,d0x0]
       ·linarith only[wax0,g0x0,high.eq,lm,d3x0,d1x0,ie,h.cz,wax1,h.q.ha,h.q.hc,h.q.hX,wax2,ut,h.bi,d2x0,d0x0]
      ·linarith only[wax0,g0x0,high.eq,d2x1,d2x0,h.q.hv.2,h.cz,wax1,h.q.hc,h.pay.pole.1,h.q.hX,wax2,d0x3,h.bi,high.w2,d2x5,h.q.he.2]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·linarith only[wax0,g0x0,high.eq,lm,h.cz,wax1,h.q.ha,h.q.hc,d0x1,h.q.hX,wax2,ut,d0x3,h.bi,d1x0,h.q.he.2,d0x0]
     ·exfalso;linarith only[d1x0,d1x1,h.q.hi,d0x2,h.q.he.2,high.w2]
    ·linarith only[wax0,g0x0,high.eq,lm,h.q.hv.2,ie,h.cz,wax1,h.q.hv.1,h.q.hc,h.q.hX,wax2,ut,d0x1,d0x3,h.bi,d0x0]
    ·linarith only[wax0,g0x0,high.eq,lm,h.q.hv.2,ie,h.cz,wax1,h.q.hv.1,h.q.hc,h.q.hX,wax2,ut,d0x1,d0x3,h.bi,d0x0]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[g0x0,high.eq,lm,h.pay.floor,h.q.hv.2,av,h.q.hL,h.cz,h.q.hv.1,h.q.hc,h.q.hX,wax1,ut,wax0,h.bi,high.w2,h.q.he.2]
    ·linarith only[g0x0,high.eq,lm,h.pay.floor,h.q.hv.2,av,h.q.hL,h.cz,h.q.hv.1,h.q.hc,h.q.hX,wax1,ut,ge8,h.bi,high.w2,h.q.he.2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[g0x0,high.eq,g0x1,lm,av,la,h.q.hL,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,h.q.hX,y,ut,high.w2,h.q.he.2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[g0x0,high.eq,lm,av,la,h.q.hL,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,h.q.hX,y,g0x1,ut,high.w2,h.q.he.2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[high.eq,lm,av,la,h.q.hL,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,h.q.hX,y,ut,g0x0,g0x1,high.w2,h.q.he.2]
theorem cashE64x68p7e9c8d0cf3:EvenRules53 64 ⟨466400316,20939660,-568547085,192647041,260892369,-437385501,-273752075,2399376,93980740,923095711,10209092,10122906,6000,0,0,0,0⟩:=by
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
    ·linarith only[d0x0,ezr,ez,h.so,av,h.q.hc,h.pay.pos,h.q.hv.1,d1x0,az,d2x0,h.bi,ay]
    ·rcases step53 r (0) with d3x0|d3x0
     ·rcases step53 k (-1) with d4x0|d4x0
      ·linarith only[d0x0,ez,h.so,yn,h.q.hc,h.pay.pos,h.q.hv.1,h.q.hr,un,h.q.he.1,d2x0,d4x0]
      ·linarith only[d0x0,ezr,d4x0,yn,h.q.hi,h.q.hc,h.pay.pos,un,d2x0,h.bi,d3x0,re]
     ·rcases step53 e (0) with d4x0|d4x0
      ·rcases splitGap53 h.q.hp (by decide) (0) with d5x0|d5x0
       ·exfalso;linarith only[d3x0,d5x0,d4x0]
       ·linarith only[d0x0,h.so,h.q.hv.2,h.q.hc,h.pay.pos,h.q.hv.1,un,d5x0,d2x0,az,h.bi,d4x0,ay]
      ·linarith only[d0x0,ez,d4x0,h.so,erz,h.q.hc,h.pay.pos,h.q.hv.1,un,d2x0,az,h.bi,ay]
   ·rcases step53 r (0) with d2x0|d2x0
    ·rcases step53 k (-1) with d3x0|d3x0
     ·linarith only[d0x0,ez,h.so,h.pay.pole.1,h.q.hc,h.pay.pos,h.q.hv.1,h.q.hr,un,h.q.he.1,d3x0,d1x1,ay]
     ·linarith only[d0x0,ezr,d3x0,yn,h.q.hi,h.pay.pole.1,h.q.hc,h.pay.pos,un,h.bi,d2x0,re]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
     ·linarith only[d0x0,ez,d2x0,erz,h.pay.pole.1,h.q.hc,h.pay.pos,h.q.hv.1,un,d3x0,h.bi,d1x1,ay]
     ·rcases step53 e (0) with d4x0|d4x0
      ·rcases splitGap53 h.q.hp (by decide) (0) with d5x0|d5x0
       ·exfalso;linarith only[d2x0,d5x0,d4x0]
       ·linarith only[d0x0,h.so,h.q.hv.2,h.pay.pole.1,h.q.hc,h.pay.pos,h.q.hv.1,un,d5x0,h.bi,d1x1,d4x0,ay]
      ·linarith only[d0x0,ez,d4x0,h.so,erz,h.pay.pole.1,h.q.hc,h.pay.pos,h.q.hv.1,un,h.bi,d1x1,ay]
   ·rcases step53 k (0) with d2x0|d2x0
    ·linarith only[d0x0,ez,h.so,d1x1,d1x2,h.pay.pole.1,h.q.hc,h.pay.pos,h.q.hv.1,un,h.bi,d2x0,ay]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·linarith only[d0x0,ez,d2x0,erz,h.pay.pole.1,h.q.hc,h.pay.pos,un,az,d3x0,h.bi,h.q.he.2,ay]
     ·linarith only[d0x0,ez,d2x0,h.so,d1x1,h.pay.pole.1,h.q.hc,h.pay.pos,un,d3x0,ya,h.bi,h.q.he.2]
   ·rcases step53 k (0) with d2x0|d2x0
    ·linarith only[d0x0,ez,h.so,d1x1,d1x2,h.pay.pole.1,h.q.hc,h.pay.pos,h.q.hv.1,un,h.bi,d2x0,ay]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·linarith only[d0x0,ez,d2x0,erz,h.pay.pole.1,h.q.hc,h.pay.pos,un,az,d3x0,h.bi,h.q.he.2,ay]
     ·linarith only[d0x0,ez,d2x0,h.so,erz,h.pay.pole.1,h.q.hc,h.pay.pos,un,d3x0,h.bi,h.q.he.2]
   ·rcases step53 k (0) with d2x0|d2x0
    ·linarith only[d0x0,ez,h.so,d1x1,d1x2,h.pay.pole.1,h.q.hc,h.pay.pos,h.q.hv.1,un,h.bi,d2x0,ay]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·linarith only[d0x0,ez,d2x0,erz,h.pay.pole.1,h.q.hc,h.pay.pos,un,az,d3x0,h.bi,h.q.he.2,ay]
     ·linarith only[d0x0,ez,d2x0,h.so,d1x1,h.pay.pole.1,h.q.hc,h.pay.pos,un,d3x0,ya,h.bi,h.q.he.2]
   ·rcases step53 k (0) with d2x0|d2x0
    ·linarith only[d0x0,ez,h.so,d1x1,d1x2,h.pay.pole.1,h.q.hc,h.pay.pos,h.q.hv.1,un,h.bi,d2x0,ay]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·linarith only[d0x0,ez,d2x0,h.so,d1x1,erz,h.pay.pole.1,h.q.hc,un,d1x3,d3x0,h.bi,ay]
     ·linarith only[d0x0,ez,d2x0,h.so,erz,h.pay.pole.1,h.q.hc,h.pay.pos,un,d3x0,h.bi,h.q.he.2]
   ·rcases step53 a (2) with d2x0|d2x0
    ·linarith only[d0x0,ez,h.so,d1x1,d1x2,erz,h.pay.pole.1,h.q.hc,un,d1x3,h.bi,ay,d2x0]
    ·rcases step53 k (0) with d3x0|d3x0
     ·linarith only[d0x0,ez,d2x0,h.so,d1x1,h.pay.pole.1,h.q.hc,h.pay.pos,h.q.hv.1,un,h.bi,d3x0,ay]
     ·linarith only[d0x0,ez,d3x0,h.so,d1x1,h.pay.pole.1,h.q.hc,h.pay.pos,h.q.hv.1,un,d1x3,h.bi,ay]
  ·linarith only[h.pay.floor,h.so,h.q.hv.2,erz,h.pay.pole.1,h.q.hc,h.q.hv.1,un,h.q.he.1,d0x0,az,h.bi,ay]
  ·linarith only[ez,h.so,kwz,yn,h.pay.pole.1,h.q.hc,h.pay.pos,h.q.hv.1,un,d0x0,h.bi,h.q.he.2]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  linarith only[h.so,ie,yn,h.pay.pole.1,h.q.hc,h.pay.pos,h.q.hv.1,h.q.hr,un,h.q.he.1,hg,h.bi,hw]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases splitGap53 h.q.hp (by decide) (21) with d0x0|d0x0
  ·rcases step53 k (42) with d1x0|d1x0
   ·rcases h.mains60 high.toHigh53 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
    ·rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
     ·exfalso;linarith only[lm,h.q.hv.2,av,h.q.hv.1,d2x0,hg,d0x0,d3x0,h.q.he.2]
     ·rcases splitMultiple53 hb0 (by decide) (2) with d4x0|d4x0
      ·exfalso;linarith only[high.eq,h.so,h.q.hv.2,h.b0,h.q.hv.1,h.q.ha,hg,d4x0,d0x0,h.q.he.2]
      ·exfalso;linarith only[lm,h.q.hv.2,h.q.hv.1,h.q.ha,high.w5,d4x0,d0x0,d1x0,h.q.he.2]
    ·rcases step53 e (0) with d3x0|d3x0
     ·exfalso;linarith only[high.eq,d2x1,h.q.ha,hg,d0x0,d3x0]
     ·rcases splitMultiple53 hb0 (by decide) (2) with d4x0|d4x0
      ·exfalso;linarith only[high.eq,h.so,h.q.hv.2,h.b0,h.q.hv.1,h.q.ha,hg,d4x0,d0x0,h.q.he.2]
      ·exfalso;linarith only[d2x1,h.q.ha,d4x0,d0x0,d1x0,h.q.he.2]
    ·rcases step53 w (85) with d3x0|d3x0
     ·exfalso;linarith only[high.eq,la,h.b0,h.q.hv.1,h.q.ha,hg,d2x2,d1x0,h.q.he.2,d3x0]
     ·exfalso;linarith only[d3x0,h.so,h.b0,h.q.hv.1,d2x1,d1x0,h.q.he.2]
    ·exfalso;linarith only[high.eq,lm,h.q.hv.2,ie,h.q.hv.1,hg,d2x1,d0x0]
    ·exfalso;linarith only[high.eq,lm,h.q.hv.2,ie,h.q.hv.1,hg,d2x1,d0x0]
   ·rcases step53 r (42) with d2x0|d2x0
    ·exfalso;linarith only[lm,h.q.hv.2,ie,h.q.hv.1,h.q.ha,hg,d2x0]
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·rcases h.highCash64 high.toHigh53 with ⟨d5x0,d5x1⟩|d5x0|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
       ·rcases h.cash67 with d6x0|⟨d6x0,d6x1⟩
        ·exfalso;linarith only[d5x0,d6x0]
        ·rcases splitGap53 h.modT (by decide) (1) with d7x0|d7x0
         ·rcases splitMultiple53 hb0 (by decide) (2) with d8x0|d8x0
          ·exfalso;linarith only[high.eq,d1x0,h.q.ha,hg,d8x0,d0x0,h.q.he.2]
          ·linarith only[d3x0,high.eq,lm,d2x0,h.q.hv.2,h.q.hc,un,d8x0,d6x1,d7x0,d0x0,h.bi,d4x0,ay]
         ·rcases splitMultiple53 hb0 (by decide) (2) with d8x0|d8x0
          ·exfalso;linarith only[high.eq,d1x0,h.q.ha,hg,d8x0,d0x0,h.q.he.2]
          ·rcases step53 T (99) with d9x0|d9x0
           ·rcases step53 p (15) with d10x0|d10x0
            ·exfalso;linarith only[d3x0,high.eq,lm,d2x0,ie,h.q.hv.1,un,d8x0,d6x1,d0x0,d9x0,d10x0]
            ·rcases step53 k (52) with d11x0|d11x0
             ·exfalso;linarith only[high.eq,d3x0,lm,h.q.hv.2,ie,h.q.hv.1,d8x0,d11x0]
             ·linarith only[d3x0,high.eq,lm,h.pay.floor,d2x0,d11x0,h.q.hc,un,d6x1,d0x0,h.bi,d9x0,d4x0,ay]
           ·rcases step53 k (52) with d10x0|d10x0
            ·exfalso;linarith only[high.eq,d3x0,lm,h.q.hv.2,ie,h.q.hv.1,d8x0,d10x0]
            ·rcases splitGap53 h.modT (by decide) (25) with d11x0|d11x0
             ·linarith only[d3x0,high.eq,lm,h.pay.floor,d2x0,d10x0,h.q.hc,un,d6x1,d11x0,d0x0,h.bi,d4x0,ay]
             ·linarith only[d3x0,high.eq,lm,h.pay.floor,d2x0,d10x0,h.q.hv.2,h.q.hc,h.q.hv.1,un,d11x0,d0x0,h.bi,ay]
       ·rcases h.mains60 high.toHigh53 with ⟨d6x0,d6x1⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
        ·rcases h.cash67 with d7x0|⟨d7x0,d7x1⟩
         ·exfalso;linarith only[d6x0,d7x0]
         ·rcases step53 T (3) with d8x0|d8x0
          ·rcases step53 b (0) with d9x0|d9x0
           ·rcases splitGap53 h.modT (by decide) (0) with d10x0|d10x0
            ·exfalso;linarith only[av,h.q.hv.1,d6x0,d10x0,d5x0]
            ·exfalso;linarith only[un,d10x0,d8x0]
           ·rcases splitMultiple53 hb0 (by decide) (2) with d10x0|d10x0
            ·exfalso;linarith only[high.eq,d1x0,h.q.ha,hg,d10x0,d0x0,h.q.he.2]
            ·linarith only[d3x0,high.eq,d9x0,d2x0,yn,h.q.hc,un,d10x0,d7x1,d0x0,h.bi,d8x0,d4x0,d5x0]
          ·rcases splitMultiple53 hb0 (by decide) (2) with d9x0|d9x0
           ·exfalso;linarith only[high.eq,d1x0,h.q.ha,hg,d9x0,d0x0,h.q.he.2]
           ·linarith only[d3x0,high.eq,h.pay.floor,d2x0,h.q.hv.2,yn,h.q.hc,un,d9x0,d7x1,d0x0,h.bi,d4x0,d5x0]
        ·rcases splitMultiple53 hb0 (by decide) (2) with d7x0|d7x0
         ·exfalso;linarith only[high.eq,d1x0,h.q.ha,hg,d7x0,d0x0,h.q.he.2]
         ·linarith only[d3x0,high.eq,d2x0,h.q.hv.2,yn,h.pay.pole.1,h.q.hc,un,d7x0,d6x3,d0x0,h.bi,d4x0,d5x0]
        ·rcases step53 b (0) with d7x0|d7x0
         ·rcases splitMultiple53 hb0 (by decide) (2) with d8x0|d8x0
          ·exfalso;linarith only[high.eq,d1x0,h.q.hi,hg,d8x0,d6x2,d4x0,h.q.he.2,d5x0]
          ·linarith only[d3x0,high.eq,lm,yn,h.pay.pole.1,h.q.hc,un,d6x1,d8x0,d6x3,d0x0,d7x0,d4x0,h.q.he.2]
         ·exfalso;linarith only[d7x0,d6x1,h.bi,d4x0,h.q.he.2]
        ·exfalso;linarith only[high.eq,d3x0,d2x0,d6x1,d0x0,d5x0]
        ·exfalso;linarith only[high.eq,d3x0,d2x0,d6x1,d0x0,d5x0]
       ·exfalso;linarith only[high.eq,h.q.hv.2,h.q.hv.1,d5x1,hg,d5x2,d0x0,h.q.he.2]
       ·exfalso;linarith only[lm,h.q.hv.2,h.q.hv.1,d5x1,hg,d0x0,h.q.he.2]
      ·exfalso;linarith only[d4x0,high.eq,d4x1,h.q.hv.2,hg,d0x0,h.q.he.2,high.w2]
     ·exfalso;linarith only[d3x0,lm,h.q.hv.2,h.q.hv.1,h.q.ha,d0x0,h.q.he.2]
     ·exfalso;linarith only[d3x0,lm,h.q.hv.2,h.q.hv.1,h.q.ha,d0x0,h.q.he.2]
     ·exfalso;linarith only[lm,h.q.hv.2,h.q.hv.1,h.q.ha,d3x0,d0x0,h.q.he.2]
  ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
   ·rcases splitMultiple53 hb0 (by decide) (2) with d2x0|d2x0
    ·rcases splitGap53 h.q.hp (by decide) (25) with d3x0|d3x0
     ·linarith only[high.eq,h.so,ie,la,yn,h.pay.pole.1,h.q.hc,h.pay.pos,h.q.hv.1,un,h.q.ha,hg,d2x0,d3x0]
     ·rcases h.highCash64 high.toHigh53 with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
      ·rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
       ·linarith only[high.eq,h.so,ie,av,h.q.hc,h.pay.pos,h.q.hv.1,h.q.he.1,d4x0,hg,d2x0,d5x0,h.bi,ay]
       ·rcases step53 k (38) with d6x0|d6x0
        ·linarith only[h.so,ie,yn,h.q.hc,h.pay.pos,h.q.hv.1,un,h.q.he.1,hg,d3x0,d5x0,h.bi,d6x0]
        ·linarith only[d1x0,high.eq,d6x0,h.so,ie,h.q.hi,h.q.hc,h.pay.pos,un,d3x0,d2x0,d5x0,h.bi,ay]
      ·rcases step53 k (38) with d5x0|d5x0
       ·linarith only[h.so,ie,yn,h.q.hc,h.pay.pos,h.q.hv.1,un,h.q.he.1,hg,d3x0,ut,h.bi,d5x0]
       ·linarith only[d1x0,high.eq,d5x0,ie,yn,h.q.hi,h.pay.pole.1,h.q.hc,h.pay.pos,un,d3x0,d2x0,h.bi,d4x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
       ·exfalso;linarith only[d4x1,d5x0,ay]
       ·rcases step53 r (52) with d6x0|d6x0
        ·exfalso;linarith only[high.eq,h.so,ie,h.b0,h.q.hv.1,d4x1,hg,d3x0,d2x0,d6x0]
        ·rcases splitGap53 h.q.hp (by decide) (26) with d7x0|d7x0
         ·linarith only[d1x0,high.eq,d6x0,h.so,h.q.hv.2,h.pay.pole.1,h.q.hc,h.pay.pos,h.q.hv.1,un,d2x0,d7x0,h.bi,ay]
         ·linarith only[d1x0,high.eq,h.so,ie,h.pay.pole.1,h.q.hc,h.pay.pos,h.q.hv.1,un,h.q.he.1,d7x0,d2x0,h.bi,ay]
      ·linarith only[high.eq,h.pay.floor,h.so,ie,h.b0,h.pay.pole.1,h.q.hc,h.q.hv.1,un,hg,d2x0,d4x2,h.q.he.2,ay]
    ·rcases h.mains60 high.toHigh53 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·rcases h.cash67 with d4x0|⟨d4x0,d4x1⟩
      ·exfalso;linarith only[d3x0,d4x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·rcases step53 k (53) with d6x0|d6x0
        ·exfalso;linarith only[high.eq,d1x0,lm,ie,h.q.hv.1,d0x0,d2x0,d5x0,d6x0,ay]
        ·linarith only[d1x0,high.eq,lm,h.pay.floor,d6x0,ie,h.q.hi,h.q.hc,un,h.q.he.1,d4x1,d5x0,h.bi,ay]
       ·rcases splitGap53 h.q.hp (by decide) (22) with d6x0|d6x0
        ·rcases splitGap53 h.modT (by decide) (22) with d7x0|d7x0
         ·rcases step53 r (44) with d8x0|d8x0
          ·exfalso;linarith only[lm,ie,h.q.hv.1,hg,d5x0,d0x0,ya,d8x0]
          ·linarith only[d1x0,high.eq,d8x0,ie,h.q.hc,un,d5x0,high.w5,d2x0,d4x1,d7x0,d6x0,h.bi,high.w2]
         ·rcases step53 p (23) with d8x0|d8x0
          ·rcases step53 a (4) with d9x0|d9x0
           ·exfalso;linarith only[high.eq,d1x0,h.pay.floor,h.q.hv.2,ie,h.q.hv.1,d0x0,d2x0,d9x0,d8x0]
           ·rcases step53 p (13) with d10x0|d10x0
            ·rcases step53 T (96) with d11x0|d11x0
             ·exfalso;linarith only[d1x0,high.eq,h.pay.floor,ie,h.q.hv.1,un,d0x0,high.w5,d2x0,d4x1,d11x0,d10x0]
             ·rcases splitGap53 h.modT (by decide) (24) with d12x0|d12x0
              ·exfalso;linarith only[d1x0,high.eq,h.pay.floor,d9x0,d11x0,ie,h.q.hv.1,high.w5,d2x0,d4x1,d12x0,d10x0]
              ·rcases step53 p (10) with d13x0|d13x0
               ·exfalso;linarith only[high.eq,d1x0,h.pay.floor,h.q.hv.2,ie,h.q.hv.1,d0x0,high.w5,d2x0,d13x0]
               ·rcases step53 k (52) with d14x0|d14x0
                ·exfalso;linarith only[d1x0,h.q.hv.2,ie,h.q.hv.1,d0x0,high.w5,d2x0,d14x0]
                ·rcases step53 w (88) with d15x0|d15x0
                 ·linarith only[high.eq,h.pay.floor,d9x0,d14x0,h.q.hv.2,ie,h.q.hc,un,hg,d5x0,d12x0,h.bi,d10x0,d15x0]
                 ·exfalso;linarith only[d1x0,d15x0,h.q.hv.2,h.q.hv.1,high.w5,d6x0,h.q.he.2]
            ·rcases step53 T (95) with d11x0|d11x0
             ·rcases splitGap53 h.modT (by decide) (23) with d12x0|d12x0
              ·exfalso;linarith only[d1x0,high.eq,d9x0,ie,h.q.hv.1,un,high.w5,d2x0,d4x1,d6x0,d12x0,d8x0]
              ·exfalso;linarith only[un,d12x0,d11x0]
             ·rcases step53 k (52) with d12x0|d12x0
              ·exfalso;linarith only[d1x0,h.q.hv.2,ie,h.q.hv.1,d0x0,high.w5,d2x0,d12x0]
              ·rcases h.vCases with d13x0|⟨d13x0,d13x1,d13x2,d13x3,d13x4,d13x5⟩
               ·rcases splitGap53 h.modT (by decide) (24) with d14x0|d14x0
                ·rcases step53 r (44) with d15x0|d15x0
                 ·exfalso;linarith only[lm,d9x0,ie,h.q.hv.1,hg,d0x0,d15x0]
                 ·rcases step53 p (17) with d16x0|d16x0
                  ·exfalso;linarith only[high.eq,d1x0,h.pay.floor,d15x0,d12x0,un,high.w5,d4x1,d6x0,d14x0,d16x0]
                  ·rcases step53 b (0) with d17x0|d17x0
                   ·linarith only[d1x0,high.eq,h.pay.floor,d16x0,d15x0,d12x0,d11x0,un,high.w5,cm,d6x0,d17x0,d13x0,ay]
                   ·rcases step53 w (88) with d18x0|d18x0
                    ·exfalso;linarith only[d17x0,d9x0,d15x0,d12x0,un,d4x1,d6x0,d14x0,h.bi,d18x0,d8x0]
                    ·exfalso;linarith only[d1x0,d18x0,h.q.hv.2,h.q.hv.1,high.w5,d6x0,h.q.he.2]
                ·rcases step53 p (15) with d15x0|d15x0
                 ·rcases step53 w (88) with d16x0|d16x0
                  ·linarith only[high.eq,h.pay.floor,d10x0,d9x0,d12x0,h.q.hc,un,hg,d5x0,d14x0,d6x0,h.bi,d13x0,d16x0]
                  ·exfalso;linarith only[d1x0,d16x0,h.q.hv.2,h.q.hv.1,high.w5,d6x0,h.q.he.2]
                 ·rcases step53 r (44) with d16x0|d16x0
                  ·exfalso;linarith only[lm,d9x0,ie,h.q.hv.1,hg,d0x0,d16x0]
                  ·rcases step53 w (88) with d17x0|d17x0
                   ·linarith only[h.pay.floor,d15x0,d9x0,d16x0,d12x0,h.q.hc,un,hg,d5x0,d14x0,d6x0,h.bi,d13x0,d17x0]
                   ·exfalso;linarith only[d1x0,d17x0,h.q.hv.2,h.q.hv.1,high.w5,d6x0,h.q.he.2]
               ·exfalso;linarith only[d11x0,d13x4]
          ·rcases step53 r (44) with d9x0|d9x0
           ·exfalso;linarith only[lm,ie,h.q.hv.1,hg,d5x0,d0x0,ya,d9x0]
           ·rcases h.vCases with d10x0|⟨d10x0,d10x1,d10x2,d10x3,d10x4,d10x5⟩
            ·rcases splitGap53 h.modT (by decide) (23) with d11x0|d11x0
             ·rcases step53 k (52) with d12x0|d12x0
              ·exfalso;linarith only[d1x0,d9x0,h.q.hv.2,ie,h.q.hv.1,high.w5,d2x0,d12x0]
              ·linarith only[d1x0,high.eq,d9x0,d12x0,h.q.hc,un,d5x0,high.w5,d2x0,d4x1,d11x0,d6x0,h.bi,d10x0]
             ·rcases step53 k (52) with d12x0|d12x0
              ·exfalso;linarith only[d1x0,d9x0,h.q.hv.2,ie,h.q.hv.1,high.w5,d2x0,d12x0]
              ·linarith only[d1x0,high.eq,d8x0,d9x0,d12x0,h.q.hv.2,h.q.hc,un,d11x0,high.w5,d6x0,h.bi,d10x0,ay]
            ·exfalso;linarith only[un,d7x0,d10x4]
        ·rcases step53 p (47) with d7x0|d7x0
         ·rcases step53 a (6) with d8x0|d8x0
          ·linarith only[d1x0,high.eq,h.pay.floor,ie,h.q.hc,h.q.hv.1,un,d6x0,d2x0,d4x1,h.bi,d7x0,ay,d8x0]
          ·rcases step53 T (83) with d9x0|d9x0
           ·exfalso;linarith only[d1x0,high.eq,h.pay.floor,d8x0,ie,h.q.hv.1,un,high.w5,d2x0,d4x1,d9x0,d7x0]
           ·rcases step53 p (45) with d10x0|d10x0
            ·rcases step53 k (53) with d11x0|d11x0
             ·exfalso;linarith only[d1x0,h.q.hv.2,ie,h.q.hv.1,d6x0,high.w5,d2x0,d11x0]
             ·linarith only[d1x0,high.eq,h.pay.floor,d11x0,ie,h.q.hc,h.q.hv.1,un,high.w5,d2x0,d4x1,h.bi,d10x0,ay]
            ·rcases step53 k (53) with d11x0|d11x0
             ·exfalso;linarith only[d1x0,h.q.hv.2,ie,h.q.hv.1,d6x0,high.w5,d2x0,d11x0]
             ·linarith only[d1x0,high.eq,h.pay.floor,d11x0,d9x0,ie,h.q.hc,h.q.hv.1,un,high.w5,d4x1,h.bi,d7x0,ay]
         ·rcases step53 k (53) with d8x0|d8x0
          ·exfalso;linarith only[d1x0,h.q.hv.2,ie,h.q.hv.1,d6x0,high.w5,d2x0,d8x0]
          ·linarith only[d1x0,high.eq,h.pay.floor,d8x0,ie,h.q.hi,h.q.hc,un,h.q.he.1,d6x0,high.w5,d4x1,h.bi,ay]
     ·linarith only[d1x0,high.eq,ie,d3x1,h.q.hi,h.pay.pole.1,h.q.hc,un,d0x0,d2x0,d3x2,d3x3,h.bi,ay]
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·rcases h.highCash64 high.toHigh53 with ⟨d5x0,d5x1⟩|d5x0|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
       ·exfalso;linarith only[d5x0,d3x0]
       ·exfalso;linarith only[high.eq,d1x0,h.q.hi,d3x1,d0x0,d3x2,d4x0,d5x0]
       ·linarith only[d1x0,high.eq,h.q.hi,h.pay.pole.1,h.q.hc,un,d3x1,d0x0,d2x0,d5x2,d5x3,h.bi,d4x0,ay]
       ·rcases step53 b (0) with d6x0|d6x0
        ·rcases step53 a (18) with d7x0|d7x0
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (8) with d8x0|d8x0
          ·rcases splitGap53 h.q.hp (by decide) (25) with d9x0|d9x0
           ·rcases step53 a (14) with d10x0|d10x0
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (6) with d11x0|d11x0
             ·rcases splitGap53 h.q.hp (by decide) (24) with d12x0|d12x0
              ·rcases step53 k (54) with d13x0|d13x0
               ·rcases step53 i (0) with d14x0|d14x0
                ·linarith only[d1x0,high.eq,h.pay.pole.1,h.q.hc,un,d3x1,high.w5,d2x0,d5x3,d14x0,d6x0,d4x0,d13x0,ay]
                ·exfalso;linarith only[d14x0,d3x1,d4x0,h.q.he.2]
               ·linarith only[d1x0,high.eq,d13x0,h.q.hi,h.pay.pole.1,h.q.hc,un,d3x1,high.w5,d5x3,d12x0,d6x0,d4x0,ay]
              ·linarith only[d1x0,high.eq,h.q.hi,h.pay.pole.1,h.q.hc,un,d3x1,d12x0,d2x0,d5x3,d11x0,d6x0,d4x0,ay]
             ·rcases step53 r (50) with d12x0|d12x0
              ·exfalso;linarith only[high.eq,d3x1,hg,d11x0,high.w5,ya,d4x0,d12x0,h.q.he.2]
              ·linarith only[d1x0,high.eq,d12x0,h.q.hi,h.pay.pole.1,h.q.hc,un,d11x0,d2x0,d5x3,d9x0,d6x0,d4x0,d10x0]
            ·rcases step53 k (54) with d11x0|d11x0
             ·exfalso;linarith only[high.eq,d1x0,d10x0,d3x1,high.w5,d2x0,d4x0,d11x0,h.q.he.2]
             ·rcases step53 i (0) with d12x0|d12x0
              ·rcases step53 p (74) with d13x0|d13x0
               ·exfalso;linarith only[high.eq,d1x0,d11x0,high.w5,d5x3,d9x0,d12x0,d4x0,h.q.he.2,d13x0]
               ·linarith only[high.eq,d10x0,d11x0,d13x0,h.pay.pole.1,h.q.hc,un,hg,high.w5,d9x0,d12x0,d6x0,d4x0,ay]
              ·exfalso;linarith only[d12x0,d3x1,d4x0,h.q.he.2]
           ·linarith only[d1x0,high.eq,h.q.hi,h.pay.pole.1,h.q.hc,un,d3x1,d9x0,d2x0,d5x3,d8x0,d6x0,d4x0,ay]
          ·rcases step53 w (93) with d9x0|d9x0
           ·linarith only[high.eq,h.q.hi,h.pay.pole.1,h.q.hc,un,d3x1,hg,d8x0,d2x0,d5x3,ya,d6x0,d4x0,d9x0]
           ·exfalso;linarith only[high.eq,d1x0,d9x0,d3x1,high.w5,d4x0,h.q.he.2,d7x0]
         ·rcases step53 p (52) with d8x0|d8x0
          ·rcases step53 e (0) with d9x0|d9x0
           ·exfalso;linarith only[h.q.hi,d3x1,d4x0,d9x0]
           ·rcases step53 i (0) with d10x0|d10x0
            ·exfalso;linarith only[high.eq,d1x0,h.pay.floor,d9x0,d7x0,high.w5,d2x0,d10x0,d8x0]
            ·exfalso;linarith only[d10x0,d3x1,d4x0,h.q.he.2]
          ·rcases step53 e (0) with d9x0|d9x0
           ·exfalso;linarith only[h.q.hi,d3x1,d4x0,d9x0]
           ·rcases step53 i (0) with d10x0|d10x0
            ·rcases step53 p (54) with d11x0|d11x0
             ·exfalso;linarith only[high.eq,d1x0,h.pay.floor,d9x0,d7x0,high.w5,d2x0,d10x0,d11x0]
             ·rcases step53 k (55) with d12x0|d12x0
              ·exfalso;linarith only[high.eq,d1x0,d9x0,d7x0,high.w5,d2x0,d10x0,d12x0]
              ·linarith only[d1x0,high.eq,h.pay.floor,d9x0,d7x0,d12x0,h.pay.pole.1,h.q.hc,un,high.w5,d10x0,d6x0,d4x0,ay]
            ·exfalso;linarith only[d10x0,d3x1,d4x0,h.q.he.2]
        ·exfalso;linarith only[d6x0,d3x1,h.bi,d4x0,h.q.he.2]
      ·exfalso;linarith only[d4x0,high.eq,d4x1,d1x0,h.q.hi,d0x0,d3x2,high.w2]
     ·linarith only[d1x0,high.eq,lm,ie,h.pay.pole.1,h.q.hc,h.q.hv.1,un,h.q.he.1,high.w5,d2x0,d3x3,h.bi,ay]
     ·linarith only[d1x0,high.eq,lm,ie,h.pay.pole.1,h.q.hc,h.q.hv.1,un,h.q.he.1,high.w5,d2x0,d3x3,h.bi,ay]
   ·linarith only[d1x1,d1x0,high.eq,lm,h.so,ie,yn,h.pay.pole.1,h.pay.pos,h.q.hv.1,un,h.q.he.1,h.bi,high.w2]
   ·linarith only[d1x0,high.eq,lm,h.so,ie,yn,h.pay.pole.1,h.pay.pos,h.q.hv.1,un,h.q.he.1,d1x1,h.bi,high.w2]
   ·linarith only[high.eq,lm,h.so,ie,yn,h.pay.pole.1,h.pay.pos,h.q.hv.1,un,h.q.he.1,d1x1,cm,h.bi,high.w2]
theorem cashP32x68p95578096ce:Rules53 .p 32 ⟨1911556461,1807671952,-1698183330,461997758,940991410,1402973168,-414035670,0,156487125,5000,25524905,37608918,-450570322,100,29357377,25780519,42634210⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·linarith only[ezr,erz,kwz,h.q.hi,h.pay.pole.1,h.cz,z0x1,z0x2,z0x3,h.q.he.1,h.q.hc,h.pay.pos,ur,h.bi,uk]
  ·linarith only[ezr,erz,kwz,h.q.hi,h.pay.pole.1,z0x1,z0x2,h.q.he.1,h.q.hc,h.pay.pos,z0x3,z0x4,ur,h.bi,uk]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·linarith only[z0x0,d0x0,ezr,erz,h.q.hL,h.cz,h.q.ha,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.pay.pos,h.q.hX,z0x1,d2x1,h.bi]
    ·linarith only[z0x0,d0x0,h.so,h.q.hv.2,h.q.hL,h.cz,h.q.hv.1,h.q.he.1,h.q.hc,h.pay.pos,h.q.hX,z0x1,ut,d1x0,h.limit,d1x1]
    ·linarith only[z0x0,d0x0,erz,h.q.hL,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,d1x0,h.limit]
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exfalso;linarith only[d2x0,d1x0]
     ·exfalso;linarith only[d1x1,d2x0]
     ·linarith only[z0x0,d0x0,erz,h.q.hL,d2x0,h.cz,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,h.limit,hz.hw]
     ·linarith only[z0x0,d0x0,erz,h.q.hL,d2x1,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,h.limit]
     ·linarith only[z0x0,d0x0,erz,h.q.hL,d2x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,d1x0]
     ·linarith only[z0x0,d0x0,erz,h.q.hL,d2x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,h.limit]
     ·linarith only[z0x0,d0x0,erz,h.q.hL,d2x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,h.limit]
    ·linarith only[z0x0,d0x0,d1x2,erz,h.q.hL,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,d1x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d1x0]
      ·exfalso;linarith only[d1x1,d3x0]
      ·linarith only[z0x0,d0x0,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,h.limit]
      ·linarith only[z0x0,d0x0,erz,h.q.hL,d3x1,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,h.limit]
      ·linarith only[z0x0,d0x0,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,d1x0]
      ·linarith only[z0x0,d0x0,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,h.limit]
      ·linarith only[z0x0,d0x0,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,h.limit]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exfalso;linarith only[z0x0,d2x0,d0x0,h.q.hv.2,d1x2,h.q.he.1,vr,vw]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d1x0]
      ·exfalso;linarith only[d1x1,d3x0]
      ·linarith only[z0x0,d0x0,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,h.limit]
      ·linarith only[z0x0,d0x0,erz,h.q.hL,d3x1,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,h.limit]
      ·linarith only[z0x0,d0x0,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,d1x0]
      ·linarith only[z0x0,d0x0,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,h.limit]
      ·linarith only[z0x0,d0x0,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,h.limit]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exfalso;linarith only[z0x0,d2x0,d0x0,h.q.hv.2,d1x2,h.q.he.1,vr,vw]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·linarith only[z0x0,h.pay.floor,av,erz,h.q.hL,h.q.hi,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ur,d1x1,h.bi]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·linarith only[z0x0,ezr,h.q.hv.2,av,erz,h.q.hL,h.cz,h.q.hv.1,h.q.he.1,h.q.hc,h.q.hX,z0x1,d2x1,d0x0,az,h.bi]
    ·linarith only[z0x0,ezr,h.q.hv.2,uv,h.q.hL,h.pay.pole.1,h.cz,un,h.q.he.1,h.q.hc,h.q.hX,z0x1,d0x0,h.bi,h.limit,d1x1]
    ·linarith only[z0x0,erz,h.q.hL,h.q.hi,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,d1x0,h.limit]
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exfalso;linarith only[d2x0,d1x0]
     ·exfalso;linarith only[d1x1,d2x0]
     ·linarith only[z0x0,erz,h.q.hL,d2x0,h.q.hi,h.cz,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,h.limit,hz.hw]
     ·linarith only[z0x0,erz,h.q.hL,d2x1,h.q.hi,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,h.limit]
     ·linarith only[z0x0,erz,h.q.hL,d2x0,h.q.hi,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,d1x0]
     ·linarith only[z0x0,erz,h.q.hL,d2x0,h.q.hi,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,h.limit]
     ·linarith only[z0x0,erz,h.q.hL,d2x0,h.q.hi,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,h.limit]
    ·linarith only[z0x0,d1x2,erz,h.q.hL,h.cz,h.q.ha,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,d1x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d1x0]
      ·exfalso;linarith only[d1x1,d3x0]
      ·linarith only[z0x0,erz,h.q.hL,d3x0,h.q.hi,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,h.limit]
      ·linarith only[z0x0,erz,h.q.hL,d3x1,h.q.hi,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,h.limit]
      ·linarith only[z0x0,erz,h.q.hL,d3x0,h.q.hi,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,d1x0]
      ·linarith only[z0x0,erz,h.q.hL,d3x0,h.q.hi,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,h.limit]
      ·linarith only[z0x0,erz,h.q.hL,d3x0,h.q.hi,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,h.limit]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      linarith only[z0x0,d2x1,d2x0,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,h.q.he.1,h.q.hc,vr,h.q.hX,z0x1,d1x3,h.bi,d2x5,vw]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d1x0]
      ·exfalso;linarith only[d1x1,d3x0]
      ·linarith only[z0x0,erz,h.q.hL,d3x0,h.q.hi,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,h.limit]
      ·linarith only[z0x0,erz,h.q.hL,d3x1,h.q.hi,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,h.limit]
      ·linarith only[z0x0,erz,h.q.hL,d3x0,h.q.hi,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,d1x0]
      ·linarith only[z0x0,erz,h.q.hL,d3x0,h.q.hi,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,h.limit]
      ·linarith only[z0x0,erz,h.q.hL,d3x0,h.q.hi,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,h.limit]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      linarith only[z0x0,d2x1,d2x0,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,h.q.he.1,h.q.hc,vr,h.q.hX,z0x1,d1x3,h.bi,d2x5,vw]
  ·linarith only[z0x0,h.pay.floor,ezr,av,erz,h.q.hL,h.pay.pole.1,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.pay.pos,z0x1,h.q.hX,z0x2,h.bi]
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·linarith only[d1x0,h.q.hv.2,erz,h.q.hL,h.cz,h.q.hv.1,h.q.he.1,h.q.hc,h.pay.pos,h.q.hX,z0x1,z0x0,ut,az,h.bi,d0x0]
    ·exfalso;linarith only[d1x0,d0x0]
    ·linarith only[h.q.hv.2,erz,h.q.hL,h.cz,h.q.ha,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,z0x0,ut,d1x0,h.bi,d0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·linarith only[h.pay.floor,ezr,erz,h.q.hL,h.q.hi,h.cz,h.q.ha,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,z0x0,d1x1,h.bi]
  ·linarith only[z0x0,uv,h.q.hL,z0x1,kwz,h.q.hi,h.cz,h.q.he.1,h.q.hc,h.pay.pos,z0x2,kz,ut,h.bi,uk]
  ·linarith only[z0x0,uv,h.q.hL,kwz,h.q.hi,h.q.he.1,h.q.hc,h.pay.pos,z0x1,h.q.hX,z0x2,kz,ut,h.bi,uk]
  ·linarith only[z0x1,uv,h.q.hL,kwz,h.q.hi,h.cz,h.q.he.1,h.q.hc,h.pay.pos,h.q.hX,kz,ut,z0x0,h.bi,uk]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·linarith only[z0x1,h.so,ie,h.q.hL,h.q.hi,h.b0,h.cz,h.q.he.1,h.pay.pos,hg,h.q.hX,ut,d0x0,cm,uk,um]
   ·linarith only[z0x1,d0x0,h.so,av,h.q.hL,h.q.hi,h.b0,h.pay.pole.1,h.cz,h.q.ha,h.q.hv.1,h.q.he.1,h.pay.pos,hg,h.q.hX,z0x0,cm]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.so,ie,h.q.hL,h.q.hi,h.b0,h.cz,h.q.he.1,h.pay.pos,hg,h.q.hX,z0x2,ut,z0x1,d0x0,cm,um]
   ·linarith only[d0x0,h.so,av,h.q.hL,h.q.hi,h.b0,h.pay.pole.1,h.cz,h.q.ha,h.q.hv.1,h.q.he.1,h.pay.pos,hg,h.q.hX,z0x2,z0x1,cm]
  ·rcases hf with d0x0|d0x0
   ·linarith only[z0x0,h.so,ie,h.q.hi,h.b0,h.cz,z0x1,h.q.he.1,h.pay.pos,hg,h.q.hX,z0x2,ut,d0x0,cm,um]
   ·linarith only[z0x0,d0x0,h.so,av,h.q.hi,h.b0,h.pay.pole.1,h.cz,z0x1,h.q.ha,h.q.he.1,h.pay.pos,hg,h.q.hX,z0x2,cm,hw]
  ·linarith only[h.pay.floor,ie,av,uv,h.q.hL,h.q.hi,h.cz,hg,h.q.hX,z0x1,ut,z0x0,cm,h.bi,gr,um,hw]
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
    ·linarith only[h.so,av,hX,h.q.hi,h.b0,h.pay.pole.1,h.cz,hL,h.q.ha,h.q.hv.1,h.q.he.1,h.q.hc,h.pay.pos,hg,wax1,hs,d0x0,wax0]
    ·linarith only[h.so,ie,hX,h.q.hi,h.b0,h.cz,hL,h.q.he.1,h.q.hc,h.pay.pos,hg,wax1,ut,hs,d0x0,wax0,um]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.so,av,h.q.hi,h.b0,h.pay.pole.1,h.cz,wax2,h.q.ha,h.q.hv.1,h.q.he.1,h.q.hc,h.pay.pos,hg,wax3,wax1,hs,d0x0,wax0]
    ·linarith only[h.so,ie,h.q.hi,h.b0,h.cz,wax2,h.q.he.1,h.q.hc,h.pay.pos,hg,wax3,wax1,ut,hs,d0x0,wax0,um]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.so,av,h.q.hi,h.b0,h.pay.pole.1,h.cz,h.q.ha,h.q.hv.1,h.q.he.1,h.q.hc,h.pay.pos,hg,wax2,wax1,hs,d0x0,wax3,wax0]
    ·linarith only[h.so,ie,h.q.hi,h.b0,h.cz,h.q.he.1,h.q.hc,h.pay.pos,hg,wax2,wax1,ut,hs,wax3,d0x0,wax0,um]
   ·linarith only[g0x0,h.so,ie,ue,h.q.hi,h.b0,h.pay.pole.1,h.cz,un,h.q.he.1,h.q.hc,h.pay.pos,wax1,hs,wax0,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[y,h.so,av,hX,h.q.hi,h.b0,h.pay.pole.1,h.cz,h.q.ha,h.q.hv.1,h.q.he.1,h.pay.pos,g0x0,hs,d0x0,cm,lmu,xmu]
   ·linarith only[y,ie,h.q.hi,h.pay.pole.1,h.cz,h.q.hr,h.q.he.1,h.pay.pos,g0x0,ur,hs,d0x0,cm,lmu,xmu,h.bi,uk]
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
   ·rcases splitGap53 h.q.hp (by decide) (14) with d0x0|d0x0
    ·linarith only[wax0,high.eq,h.so,ie,av,h.q.hL,h.b0,h.pay.pole.1,h.cz,h.q.ha,h.q.hv.1,h.q.hc,h.pay.pos,hg,h.q.hX,wax1,d0x0]
    ·linarith only[wax0,g0x0,high.eq,h.so,ie,av,h.q.hL,h.q.hi,h.b0,h.cz,h.q.he.1,h.q.hc,h.pay.pos,h.q.hX,wax1,d0x0,ut]
   ·rcases step53 r (25) with d0x0|d0x0
    ·linarith only[wax0,high.eq,h.so,ie,av,wax2,h.b0,h.pay.pole.1,h.cz,wax1,h.q.ha,h.q.hv.1,h.q.hc,h.pay.pos,hg,wax3,d0x0]
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases step53 a (0) with d2x0|d2x0
      ·linarith only[wax0,g0x0,high.eq,d0x0,av,wax2,h.q.hi,h.pay.pole.1,h.cz,wax1,un,h.q.he.1,h.q.hc,h.pay.pos,wax3,h.bi,d2x0]
      ·rcases step53 k (19) with d3x0|d3x0
       ·linarith only[wax0,g0x0,d0x0,h.so,ie,wax2,h.b0,h.pay.pole.1,h.cz,wax1,h.q.hv.1,h.q.hc,h.pay.pos,wax3,d3x0,d1x0]
       ·linarith only[wax0,high.eq,d2x0,d3x0,h.so,ie,wax2,h.q.hi,h.pay.pole.1,h.cz,wax1,h.q.hc,h.pay.pos,hg,wax3,h.bi,d1x0]
     ·linarith only[wax0,high.eq,h.so,wax2,h.q.hi,h.b0,h.cz,wax1,h.q.hv.1,h.q.he.1,h.q.hc,h.pay.pos,d1x1,d1x2,hg,wax3,um]
   ·rcases step53 r (22) with d0x0|d0x0
    ·rcases splitGap53 h.q.hp (by decide) (10) with d1x0|d1x0
     ·exfalso;linarith only[wax0,high.eq,h.so,h.q.hv.2,h.b0,h.q.hv.1,h.q.ha,hg,d1x0,h.q.he.2]
     ·exfalso;linarith only[wax0,high.eq,h.so,ie,h.b0,h.q.hv.1,h.q.ha,hg,d1x0,d0x0]
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases splitGap53 h.q.hp (by decide) (11) with d2x0|d2x0
      ·linarith only[wax0,high.eq,d0x0,h.so,la,h.q.hL,h.q.hi,h.b0,h.pay.pole.1,h.cz,wax1,h.q.hc,h.pay.pos,hg,wax2,d2x0,d1x0]
      ·rcases step53 w (42) with d3x0|d3x0
       ·linarith only[wax0,g0x0,ie,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,wax1,h.q.he.1,h.q.hc,h.pay.pos,wax2,d2x0,h.bi,d1x0,d3x0]
       ·rcases step53 k (21) with d4x0|d4x0
        ·linarith only[wax0,g0x0,h.so,ie,h.q.hL,h.b0,h.pay.pole.1,h.cz,wax1,h.q.hv.1,h.q.hc,h.pay.pos,wax2,d2x0,d4x0,d1x0]
        ·linarith only[wax0,g0x0,d4x0,d3x0,h.so,ie,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,wax1,h.q.hc,h.pay.pos,wax2,h.bi,d1x0]
     ·rcases step53 k (21) with d2x0|d2x0
      ·rcases step53 e (0) with d3x0|d3x0
       ·exfalso;linarith only[wax0,high.eq,h.so,ie,h.b0,h.q.hv.1,d1x2,hg,d2x0,d3x0]
       ·linarith only[wax0,high.eq,d3x0,h.so,h.q.hL,h.b0,h.cz,wax1,h.q.hv.1,h.q.hc,h.pay.pos,d1x1,d1x2,hg,wax2,d2x0,um]
      ·rcases h.fix with d3x0|⟨d3x0,d3x1,d3x2⟩
       ·exfalso;linarith only[d1x1,d3x0]
       ·rcases h.cash67 with d4x0|⟨d4x0,d4x1⟩
        ·exfalso;linarith only[d1x1,d4x0]
        ·rcases step53 r (24) with d5x0|d5x0
         ·exfalso;linarith only[wax0,high.eq,d2x0,d1x2,hg,d5x0]
         ·linarith only[wax0,g0x0,high.eq,d2x0,d5x0,h.q.hL,h.q.hi,h.cz,wax1,h.q.he.1,h.q.hc,h.pay.pos,wax2,d4x1,h.bi,d3x1,um]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exfalso;linarith only[d0x0,d1x0]
     ·linarith only[wax0,g0x0,high.eq,lm,h.pay.floor,ie,av,h.q.hi,h.cz,wax1,h.q.he.1,h.q.hc,h.q.hX,wax2,d1x1,h.bi,high.w2]
    ·linarith only[wax0,g0x0,high.eq,d0x1,h.q.hi,h.cz,wax1,h.q.hv.1,h.q.he.1,h.q.hc,h.q.hX,wax2,ut,d0x3,h.bi,d0x0,high.w2]
    ·linarith only[wax0,g0x0,lm,ie,h.q.hi,h.cz,wax1,h.q.hc,d0x1,h.q.hX,wax2,ut,high.w5,d0x3,h.bi,d0x0,high.w2]
    ·linarith only[wax0,g0x0,high.eq,lm,ie,h.q.hi,h.cz,wax1,h.q.he.1,h.q.hc,h.q.hX,wax2,ut,d0x1,d0x3,h.bi,d0x0]
    ·linarith only[wax0,g0x0,high.eq,lm,ie,h.q.hi,h.cz,wax1,h.q.he.1,h.q.hc,h.q.hX,wax2,ut,d0x1,d0x3,h.bi,d0x0]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exfalso;linarith only[d0x0,d1x0]
      ·rcases splitGap53 h.q.hp (by decide) (10) with d2x0|d2x0
       ·linarith only[g0x0,lm,h.pay.floor,av,h.q.hL,h.cz,h.q.ha,h.q.hv.1,h.q.hc,h.q.hX,wax1,wax0,d1x1,d2x0,h.bi,h.q.he.2,high.w2]
       ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
        ·rcases splitGap53 h.modT (by decide) (26) with d4x0|d4x0
         ·rcases step53 k (34) with d5x0|d5x0
          ·linarith only[g0x0,high.eq,ie,h.q.hL,h.cz,h.q.hv.1,h.q.hc,h.q.hX,wax1,d2x0,high.w5,wax0,d1x1,d4x0,h.bi,d5x0,d3x0]
          ·linarith only[eq7,g0x0,high.eq,d5x0,ie,h.q.hL,h.q.hi,h.cz,h.q.he.1,h.q.hc,h.q.hX,wax1,d2x0,d1x1,d4x0,h.bi,d3x0]
         ·rcases step53 k (34) with d5x0|d5x0
          ·linarith only[g0x0,high.eq,h.pay.floor,ie,h.q.hL,h.cz,h.q.hv.1,h.q.hc,h.q.hX,wax1,d2x0,high.w5,wax0,d1x1,h.bi,d5x0,d3x0]
          ·rcases step53 T (110) with d6x0|d6x0
           ·rcases splitGap53 h.modT (by decide) (27) with d7x0|d7x0
            ·linarith only[eq7,g0x0,high.eq,d5x0,ie,h.q.hL,h.q.hi,h.cz,h.q.he.1,h.q.hc,h.q.hX,wax1,d2x0,d1x1,d7x0,h.bi,d3x0]
            ·exfalso;linarith only[un,d7x0,d6x0]
           ·rcases splitGap53 h.modT (by decide) (27) with d7x0|d7x0
            ·exfalso;linarith only[d6x0,d7x0,d3x0]
            ·linarith only[eq7,g0x0,high.eq,h.pay.floor,d5x0,ie,h.q.hL,h.q.hi,h.cz,h.q.he.1,h.q.hc,h.q.hX,wax1,d2x0,d7x0,h.bi,d3x0]
        ·rcases splitGap53 h.q.hp (by decide) (11) with d4x0|d4x0
         ·linarith only[g0x0,high.eq,lm,h.pay.floor,ie,uv,h.q.hL,h.cz,h.q.hc,d3x0,d3x2,h.q.hX,wax1,wax0,d1x1,d4x0,h.bi]
         ·rcases splitGap53 h.modT (by decide) (26) with d5x0|d5x0
          ·linarith only[g0x0,high.eq,uv,h.q.hL,h.q.hi,h.cz,h.q.he.1,h.q.hc,d3x0,h.q.hX,wax1,d4x0,high.w5,wax0,d1x1,d5x0,h.bi]
          ·linarith only[g0x0,high.eq,h.pay.floor,ie,uv,h.q.hL,h.cz,h.q.he.1,h.q.hc,d3x0,h.q.hX,wax1,d4x0,d5x0,high.w5,wax0,h.bi]
     ·rcases splitGap53 h.q.hp (by decide) (10) with d1x0|d1x0
      ·linarith only[g0x0,high.eq,ie,h.q.hL,h.cz,h.q.ha,h.q.hv.1,h.q.hc,h.q.hX,wax1,ut,wax0,d0x3,d1x0,h.bi,d0x0,high.w2]
      ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
       ·rcases step53 p (239) with d3x0|d3x0
        ·linarith only[g0x0,high.eq,ie,h.q.hL,d0x1,h.cz,h.q.hc,h.q.hX,wax1,d1x0,ut,wax0,d0x3,h.bi,d0x0,d2x0,d3x0]
        ·linarith only[g0x0,high.eq,d3x0,h.q.hL,d0x1,h.q.hi,h.cz,h.q.he.1,h.q.hc,h.q.hX,wax1,d1x0,ut,wax0,h.bi,d0x0,d2x0]
       ·linarith only[g0x0,d2x1,d2x0,high.eq,ie,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,h.q.hc,h.q.hX,wax1,d1x0,wax0,d0x3,h.bi,d2x5]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·linarith only[g0x0,high.eq,lm,h.q.hL,h.q.hi,h.cz,h.q.ha,h.q.hc,d0x1,h.q.hX,wax1,ut,wax0,d0x3,h.bi,d0x0,d1x0]
      ·exfalso;linarith only[d1x0,d1x1,h.q.hi,d0x2,h.q.he.2,high.w2]
     ·linarith only[g0x0,high.eq,lm,ie,h.q.hL,h.q.hi,h.cz,h.q.he.1,h.q.hc,h.q.hX,wax1,ut,wax0,d0x1,d0x3,h.bi,d0x0]
     ·linarith only[g0x0,high.eq,lm,ie,h.q.hL,h.q.hi,h.cz,h.q.he.1,h.q.hc,h.q.hX,wax1,ut,wax0,d0x1,d0x3,h.bi,d0x0]
    ·linarith only[g0x0,high.eq,lm,h.pay.floor,ie,av,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,h.q.he.1,h.q.hc,h.q.hX,wax1,ge8,h.bi,high.w2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[g0x0,high.eq,g0x1,lm,h.so,av,h.q.hL,h.q.hi,h.b0,h.pay.pole.1,h.cz,h.q.ha,h.q.he.1,h.pay.pos,h.q.hX,y,high.w2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[g0x0,high.eq,h.so,av,h.q.hL,h.q.hi,h.b0,h.pay.pole.1,h.cz,h.q.ha,h.q.hv.1,h.q.he.1,h.pay.pos,h.q.hX,y,g0x1,d0x0]
   ·linarith only[g0x0,high.eq,lm,h.so,av,d0x2,h.q.hi,h.b0,h.pay.pole.1,h.cz,d0x1,h.q.ha,h.q.he.1,h.pay.pos,y,g0x1,high.w2]
   ·linarith only[g0x0,high.eq,lm,h.pay.floor,ie,av,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,h.q.he.1,h.q.hX,y,d0x0,g0x1,h.bi,high.w2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[high.eq,lm,h.so,av,h.q.hL,h.q.hi,h.b0,h.pay.pole.1,h.cz,h.q.ha,h.q.he.1,h.pay.pos,h.q.hX,y,g0x1,cm,high.w2]
theorem cashG32x68pf2cd2723a3:MixRules62 .skip 32 ⟨1897938076,1812213825,-1702480109,397649944,1008875006,-1406508949,-459617478,0,143788392,1272423880,25589192,36738154,-378631432,100,0,37028755,29727907⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·linarith only[z0x0,erz,ue,kwz,h.q.hi,h.pay.pole.1,h.cz,z0x2,z0x3,h.q.hv.1,h.q.hc,h.pay.pos,h.bi,uk]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·linarith only[z0x0,d0x0,ezr,av,erz,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.pay.pos,h.q.hX,z0x1,d2x1,h.bi]
    ·linarith only[z0x0,d0x0,ez,h.so,h.cz,h.q.hv.1,h.q.he.1,h.q.hc,h.pay.pos,h.q.hX,z0x1,ut,d1x0,h.limit,d1x1]
    ·linarith only[z0x0,d0x0,erz,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,d1x0,h.limit]
    ·rcases h.zero66 with d2x0|d2x0|d2x0|d2x0
     ·exfalso;linarith only[d2x0,d1x0]
     ·exfalso;linarith only[d1x1,d2x0]
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d1x0]
      ·exfalso;linarith only[d1x1,d3x0]
      ·linarith only[z0x0,d0x0,erz,d3x0,h.cz,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,h.limit,hz.hw]
      ·linarith only[z0x0,d0x0,erz,d3x1,h.cz,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,h.limit,d2x0,hz.hw]
      ·linarith only[z0x0,d0x0,erz,d3x0,h.cz,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,d1x0,d2x0,hz.hw]
      ·linarith only[z0x0,d0x0,erz,d3x0,h.cz,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,h.limit,d2x0,hz.hw]
      ·linarith only[z0x0,d0x0,erz,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,h.limit]
     ·linarith only[z0x0,d0x0,ez,h.q.hv.2,d1x2,erz,h.cz,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,d1x0,d2x0]
    ·linarith only[z0x0,d0x0,ezr,d1x2,erz,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,d1x0]
    ·rcases h.zero66 with d2x0|d2x0|d2x0|d2x0
     ·exfalso;linarith only[d2x0,d1x0]
     ·exfalso;linarith only[d1x1,d2x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d1x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[z0x0,d0x0,erz,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,h.limit]
       ·linarith only[z0x0,d0x0,erz,d4x1,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,h.limit]
       ·linarith only[z0x0,d0x0,erz,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,d1x0]
       ·linarith only[z0x0,d0x0,erz,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,h.limit]
       ·linarith only[z0x0,d0x0,erz,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,h.limit]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       exfalso;linarith only[z0x0,d3x0,d0x0,h.q.hv.2,d1x2,h.q.he.1,vr,vw]
     ·linarith only[z0x0,d0x0,ez,h.q.hv.2,d1x2,erz,h.cz,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,d1x0,d2x0]
    ·rcases h.zero66 with d2x0|d2x0|d2x0|d2x0
     ·exfalso;linarith only[d2x0,d1x0]
     ·exfalso;linarith only[d1x1,d2x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d1x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[z0x0,d0x0,erz,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,h.limit]
       ·linarith only[z0x0,d0x0,erz,d4x1,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,h.limit]
       ·linarith only[z0x0,d0x0,erz,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,d1x0]
       ·linarith only[z0x0,d0x0,erz,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,h.limit]
       ·linarith only[z0x0,d0x0,erz,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,h.limit]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       exfalso;linarith only[z0x0,d3x0,d0x0,h.q.hv.2,d1x2,h.q.he.1,vr,vw]
     ·linarith only[z0x0,d0x0,ez,d1x2,erz,h.cz,h.q.hv.1,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,d1x0,d2x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·linarith only[z0x0,h.pay.floor,ezr,av,erz,h.q.hi,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,d1x1,h.bi]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·linarith only[z0x0,ezr,av,erz,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ur,d2x1,d0x0,h.bi]
    ·linarith only[z0x0,ezr,ez,uv,h.q.hi,h.pay.pole.1,h.cz,un,h.q.hc,h.q.hX,z0x1,d0x0,h.bi,h.limit,d1x1]
    ·linarith only[z0x0,erz,h.q.hi,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,d1x0,h.limit]
    ·rcases h.zero66 with d2x0|d2x0|d2x0|d2x0
     ·exfalso;linarith only[d2x0,d1x0]
     ·exfalso;linarith only[d1x1,d2x0]
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d1x0]
      ·exfalso;linarith only[d1x1,d3x0]
      ·linarith only[z0x0,erz,d3x0,h.q.hi,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,h.limit]
      ·linarith only[z0x0,erz,d3x1,h.q.hi,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,h.limit]
      ·linarith only[z0x0,erz,d3x0,h.q.hi,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,d1x0]
      ·linarith only[z0x0,erz,d3x0,h.q.hi,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,h.limit]
      ·linarith only[z0x0,erz,d3x0,h.q.hi,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,h.limit]
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d1x0]
      ·exfalso;linarith only[d1x1,d3x0]
      ·linarith only[z0x0,erz,d3x0,h.q.hi,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,d2x0]
      ·linarith only[z0x0,erz,d3x1,h.q.hi,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,d2x0]
      ·linarith only[z0x0,erz,ue,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,d1x0]
      ·linarith only[z0x0,erz,d3x0,h.q.hi,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,d2x0]
      ·linarith only[z0x0,erz,d3x0,h.q.hi,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,d2x0]
    ·linarith only[z0x0,d1x2,erz,ue,h.cz,h.q.ha,h.q.hv.1,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,d1x0,re]
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exfalso;linarith only[d2x0,d1x0]
     ·exfalso;linarith only[d1x1,d2x0]
     ·linarith only[z0x0,erz,d2x0,h.q.hi,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,h.limit]
     ·linarith only[z0x0,erz,d2x1,h.q.hi,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,h.limit]
     ·linarith only[z0x0,erz,d2x0,h.q.hi,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,d1x0]
     ·linarith only[z0x0,erz,d2x0,h.q.hi,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,h.limit]
     ·linarith only[z0x0,erz,d2x0,h.q.hi,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,h.limit]
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exfalso;linarith only[d2x0,d1x0]
     ·exfalso;linarith only[d1x1,d2x0]
     ·linarith only[z0x0,erz,d2x0,h.q.hi,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,h.limit]
     ·linarith only[z0x0,erz,d2x1,h.q.hi,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,h.limit]
     ·linarith only[z0x0,erz,d2x0,h.q.hi,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,d1x0]
     ·linarith only[z0x0,erz,d2x0,h.q.hi,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,h.limit]
     ·linarith only[z0x0,erz,d2x0,h.q.hi,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,h.limit]
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·linarith only[z0x0,d1x0,h.q.hv.2,erz,h.cz,h.q.hv.1,h.q.he.1,h.q.hc,h.pay.pos,h.q.hX,z0x1,ut,az,h.bi,d0x0]
    ·exfalso;linarith only[d1x0,d0x0]
    ·linarith only[z0x0,h.q.hv.2,erz,h.cz,h.q.ha,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,d1x0,h.bi,d0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·linarith only[z0x0,h.pay.floor,ezr,erz,h.cz,h.q.ha,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ur,d1x1,h.bi]
  ·linarith only[h.pay.floor,ezr,ez,av,erz,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,z0x1,h.q.hX,z0x0,rb,h.bi]
  ·linarith only[ez,kwz,h.q.hi,h.pay.pole.1,h.cz,h.q.hc,h.pay.pos,h.q.hX,kz,z0x1,z0x0,h.bi,uk,h.q.he.2]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·linarith only[z0x1,h.so,h.q.hv.2,uv,h.q.hi,h.b0,h.pay.pole.1,h.cz,h.pay.pos,hg,h.q.hX,d0x0,cm,uk,h.q.he.2]
   ·linarith only[z0x1,d0x0,h.so,av,h.q.hi,h.b0,h.pay.pole.1,h.cz,h.q.ha,h.q.hv.1,h.pay.pos,hg,h.q.hX,z0x0,cm,h.q.he.2]
  ·rcases h.far1 hg more z0x0 with d0x0|d0x0
   ·linarith only[z0x0,her,h.so,ie,uv,h.q.hi,h.b0,h.cz,d0x0,h.pay.pos,hg,z0x1,ut,cm,gr]
   ·linarith only[z0x0,h.so,h.q.hv.2,uv,h.q.hi,h.b0,h.pay.pole.1,h.cz,h.pay.pos,z0x1,h.q.hX,d0x0,cm,gr,h.q.he.2]
  ·linarith only[her,ie,uv,h.q.hi,h.b0,h.cz,h.pay.pos,hg,h.q.hX,z0x0,ut,z0x2,cm,gr,ef]
  ·linarith only[h.pay.floor,her,h.q.hv.2,ie,av,uv,h.q.hi,h.pay.pole.1,h.cz,h.q.hX,z0x2,z0x0,cm,h.bi,gr,hw]
  ·linarith only[h.pay.floor,her,h.q.hv.2,ie,av,uv,h.q.hi,h.pay.pole.1,h.cz,z0x1,h.q.hX,z0x0,cm,h.bi,gr,hw]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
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
    ·linarith only[h.so,av,hX,h.q.hi,h.b0,h.pay.pole.1,h.cz,h.q.ha,h.q.hv.1,h.q.hc,h.pay.pos,hg,wax1,hs,d0x0,wax0,h.q.he.2]
    ·linarith only[h.so,h.q.hv.2,uv,hX,h.q.hi,h.b0,h.pay.pole.1,h.cz,h.q.hc,h.pay.pos,hg,wax1,hs,d0x0,wax0,h.q.he.2]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.so,av,h.q.hi,h.b0,h.pay.pole.1,h.cz,wax2,h.q.ha,h.q.hv.1,h.q.hc,h.pay.pos,hg,wax3,hs,d0x0,wax0,h.q.he.2]
    ·linarith only[h.so,h.q.hv.2,uv,h.q.hi,h.b0,h.pay.pole.1,h.cz,wax2,h.q.hc,h.pay.pos,hg,wax3,hs,d0x0,wax0,h.q.he.2]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.so,av,h.q.hi,h.b0,h.pay.pole.1,h.cz,h.q.ha,h.q.hv.1,h.q.hc,h.pay.pos,hg,wax2,hs,d0x0,wax3,wax0,h.q.he.2]
    ·linarith only[h.so,h.q.hv.2,uv,h.q.hi,h.b0,h.pay.pole.1,h.cz,h.q.hc,h.pay.pos,hg,wax2,hs,wax3,d0x0,wax0,h.q.he.2]
   ·linarith only[g0x0,ue,h.q.hi,h.pay.pole.1,h.cz,h.q.hc,h.pay.pos,rv,ur,wax1,hs,wax2,h.q.hs,h.bi,uk]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[y,h.so,av,hX,h.q.hi,h.b0,h.pay.pole.1,h.cz,h.q.ha,h.q.hv.1,h.pay.pos,g0x0,hs,d0x0,cm,xmu,h.q.he.2]
   ·linarith only[y,h.so,uv,ue,h.q.hi,h.b0,h.cz,h.pay.pos,g0x0,rv,ur,ut,hs,d0x0,cm,xmu]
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
  ·have extra:=mainY g0x0
   simp only[Main,TSpec62,skipSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[wax0,high.eq,h.so,h.q.hv.2,hw,h.b0,h.q.hv.1,h.q.ha,hg]
   ·exfalso;linarith only[wax0,high.eq,h.so,h.q.hv.2,hw,h.b0,h.q.hv.1,h.q.ha,hg]
   ·linarith only[wax0,high.eq,h.so,ie,av,hw,la,h.b0,h.pay.pole.1,h.cz,h.q.hv.1,h.q.hc,h.pay.pos,hg,h.q.hX,wax2]
   ·rcases splitGap53 h.q.hp (by decide) (14) with d0x0|d0x0
    ·rcases step53 r (28) with d1x0|d1x0
     ·exfalso;linarith only[wax0,high.eq,h.so,h.q.hv.2,h.b0,h.q.hv.1,h.q.ha,hg,d1x0]
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·linarith only[wax0,high.eq,d1x0,la,h.q.hi,h.b0,h.pay.pole.1,h.cz,h.q.hv.1,h.q.hc,h.pay.pos,hg,h.q.hX,wax1,d0x0,d2x0]
      ·exfalso;linarith only[wax0,high.eq,h.so,h.q.hv.2,h.b0,h.q.hv.1,d2x2,hg,d0x0,h.q.he.2]
    ·linarith only[wax0,g0x0,high.eq,h.so,ie,av,h.q.hi,h.b0,h.cz,h.q.he.1,h.q.hc,h.pay.pos,h.q.hX,wax1,d0x0,ut]
   ·rcases step53 r (25) with d0x0|d0x0
    ·linarith only[wax0,high.eq,h.so,av,la,wax2,h.b0,h.pay.pole.1,h.cz,h.q.hv.1,un,h.q.hc,h.pay.pos,hg,wax3,d0x0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases splitGap53 h.q.hp (by decide) (12) with d3x0|d3x0
       ·exfalso;linarith only[d0x0,d3x0,h.q.he.2]
       ·rcases step53 a (0) with d4x0|d4x0
        ·linarith only[wax0,g0x0,high.eq,d0x0,wax2,h.q.hi,h.pay.pole.1,h.cz,h.q.hc,h.pay.pos,wax3,d3x0,h.bi,d4x0,d1x0,d2x0]
        ·linarith only[wax0,high.eq,d4x0,h.so,wax2,h.q.hi,h.b0,h.pay.pole.1,h.cz,h.q.hv.1,h.q.hc,h.pay.pos,hg,wax3,d3x0,d2x0]
      ·linarith only[wax0,high.eq,h.so,wax2,h.q.hi,h.b0,h.cz,h.q.hv.1,h.q.hc,h.pay.pos,d2x1,d2x2,hg,wax3,um,h.q.he.2]
     ·linarith only[wax0,d1x1,d1x0,high.eq,h.so,wax2,h.q.hi,h.b0,h.pay.pole.1,h.cz,h.q.hc,h.pay.pos,hg,wax3,d1x5,h.q.he.2]
   ·rcases step53 r (22) with d0x0|d0x0
    ·rcases splitGap53 h.q.hp (by decide) (10) with d1x0|d1x0
     ·exfalso;linarith only[wax0,high.eq,h.so,h.q.hv.2,h.b0,h.q.hv.1,h.q.ha,hg,d1x0,h.q.he.2]
     ·exfalso;linarith only[wax0,high.eq,h.so,ie,h.b0,h.q.hv.1,h.q.ha,hg,d1x0,d0x0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·linarith only[wax0,g0x0,d0x0,h.so,h.q.hi,h.b0,h.pay.pole.1,h.cz,wax1,h.q.hc,h.pay.pos,wax2,d1x0,d2x0,h.q.he.2]
      ·linarith only[wax0,high.eq,h.so,h.q.hi,h.b0,h.cz,wax1,h.q.hv.1,h.q.hc,h.pay.pos,d2x1,d2x2,hg,wax2,um,h.q.he.2]
     ·linarith only[wax0,d1x1,d1x0,high.eq,h.so,h.q.hi,h.b0,h.pay.pole.1,h.cz,wax1,h.q.hc,h.pay.pos,hg,wax2,d1x5,h.q.he.2]
   ·clear * - wax0 extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exfalso;linarith only[d0x0,d1x0]
      ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
       ·rcases splitGap53 h.q.hp (by decide) (10) with d3x0|d3x0
        ·rcases splitGap53 h.modT (by decide) (30) with d4x0|d4x0
         ·linarith only[lm,av,h.cz,h.q.ha,h.q.hv.1,h.q.hc,hg,h.q.hX,y7,wax0,d1x1,d4x0,d3x0,h.bi,h.q.he.2,high.w2]
         ·linarith only[g0x0,high.eq,lm,h.pay.floor,h.q.hv.2,ie,av,h.cz,h.q.hc,h.q.hX,y7,d4x0,wax0,h.bi,d2x0,high.w2]
        ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
         ·rcases splitGap53 h.modT (by decide) (26) with d5x0|d5x0
          ·rcases step53 k (34) with d6x0|d6x0
           ·linarith only[g0x0,high.eq,ie,h.cz,h.q.hv.1,h.q.hc,h.q.hX,y7,d3x0,high.w5,wax0,d1x1,d5x0,h.bi,d6x0,d4x0]
           ·linarith only[eq7,g0x0,high.eq,d6x0,h.q.hi,h.cz,h.q.he.1,h.q.hc,h.q.hX,y7,d3x0,d1x1,d5x0,h.bi,d2x0,d4x0]
          ·rcases step53 k (34) with d6x0|d6x0
           ·linarith only[g0x0,high.eq,h.pay.floor,ie,h.cz,h.q.hv.1,h.q.hc,h.q.hX,y7,d3x0,high.w5,wax0,d1x1,h.bi,d6x0,d4x0]
           ·linarith only[eq7,g0x0,high.eq,h.pay.floor,d6x0,h.q.hi,h.cz,h.q.he.1,h.q.hc,h.q.hX,y7,d3x0,d1x1,h.bi,d2x0,d4x0]
         ·rcases splitGap53 h.q.hp (by decide) (11) with d5x0|d5x0
          ·rcases step53 T (116) with d6x0|d6x0
           ·rcases splitGap53 h.modT (by decide) (28) with d7x0|d7x0
            ·linarith only[g0x0,high.eq,lm,h.pay.floor,h.cz,h.q.hc,d4x2,h.q.hX,y7,wax0,d1x1,d7x0,d5x0,h.bi,d2x0,um]
            ·exfalso;linarith only[d4x0,d7x0,d6x0]
           ·rcases step53 r (22) with d7x0|d7x0
            ·exfalso;linarith only[lm,ie,h.q.hv.1,d4x2,hg,d3x0,d7x0]
            ·linarith only[g0x0,high.eq,lm,h.pay.floor,d6x0,d7x0,h.cz,h.q.hc,h.q.hX,y7,wax0,d1x1,d5x0,h.bi,d2x0,um]
          ·linarith only[g0x0,high.eq,h.pay.floor,h.q.hi,h.cz,h.q.he.1,h.q.hc,h.q.hX,y7,d5x0,high.w5,wax0,d1x1,h.bi,d2x0,um]
       ·exfalso;linarith only[d0x0,d2x4]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases splitGap53 h.q.hp (by decide) (10) with d2x0|d2x0
       ·rcases step53 p (213) with d3x0|d3x0
        ·exfalso;linarith only[high.eq,g0x0,h.q.hv.2,d0x1,h.q.hv.1,wax0,d0x3,d2x0,h.q.he.2,d3x0]
        ·linarith only[high.eq,d3x0,h.cz,h.q.ha,h.q.hv.1,h.q.hc,hg,h.q.hX,y7,ut,wax0,d2x0,h.bi,d0x0,h.q.he.2,high.w2]
       ·linarith only[g0x0,high.eq,d0x1,h.q.hi,h.cz,h.q.he.1,h.q.hc,h.q.hX,y7,d2x0,ut,wax0,d0x3,h.bi,d0x0,d1x0]
      ·linarith only[g0x0,d1x1,d1x0,high.eq,h.q.hi,h.pay.pole.1,h.cz,h.q.hc,h.q.hX,y7,wax0,d0x3,h.bi,d1x5,h.q.he.2,high.w2]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases step53 r (21) with d2x0|d2x0
       ·exfalso;linarith only[lm,h.q.ha,d0x1,hg,d1x0,d2x0,h.q.he.2]
       ·rcases splitGap53 h.q.hp (by decide) (10) with d3x0|d3x0
        ·exfalso;linarith only[d2x0,d3x0,h.q.he.2]
        ·linarith only[g0x0,high.eq,lm,h.q.hi,h.cz,h.q.hc,h.q.hX,y7,d3x0,ut,high.w5,wax0,d0x3,h.bi,d0x0,d1x0]
      ·exfalso;linarith only[d1x0,d1x1,h.q.hi,d0x2,h.q.he.2,high.w2]
     ·linarith only[g0x0,high.eq,lm,ie,h.q.hi,h.cz,h.q.he.1,h.q.hc,h.q.hX,y7,ut,wax0,d0x1,d0x3,h.bi,d0x0]
     ·linarith only[g0x0,high.eq,lm,ie,h.q.hi,h.cz,h.q.he.1,h.q.hc,h.q.hX,y7,ut,wax0,d0x1,d0x3,h.bi,d0x0]
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exfalso;linarith only[d0x0,d1x0]
      ·linarith only[g0x0,high.eq,lm,h.pay.floor,ie,av,uv,h.q.hi,h.cz,h.q.hc,wax1,h.q.hX,ge8,d1x1,h.bi,high.w2]
     ·linarith only[g0x0,high.eq,lm,d0x1,h.q.hi,h.cz,h.q.hc,wax1,h.q.hX,ut,ge8,d0x2,d0x3,h.bi,d0x0,high.w2]
     ·linarith only[g0x0,high.eq,uv,h.q.hi,h.pay.pole.1,h.cz,un,h.q.hc,wax1,h.q.hX,high.w5,ge8,d0x3,h.bi,h.q.he.2,high.w2]
     ·linarith only[g0x0,high.eq,lm,ie,h.q.hi,h.cz,h.q.he.1,h.q.hc,wax1,h.q.hX,ut,ge8,d0x1,d0x3,h.bi,d0x0]
     ·linarith only[g0x0,high.eq,lm,ie,h.q.hi,h.cz,h.q.he.1,h.q.hc,wax1,h.q.hX,ut,ge8,d0x1,d0x3,h.bi,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[g0x0,g0x1,lm,h.so,av,la,h.q.hi,h.b0,h.pay.pole.1,h.cz,h.q.hv.1,h.q.he.1,h.pay.pos,h.q.hX,y,high.w2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[g0x0,high.eq,h.so,av,la,h.q.hi,h.b0,h.pay.pole.1,h.cz,h.q.hv.1,h.q.he.1,h.pay.pos,h.q.hX,y,g0x1,d0x0]
   ·linarith only[d0x0,g0x0,high.eq,lm,h.so,av,d0x2,h.q.hi,h.b0,h.pay.pole.1,h.cz,h.q.he.1,h.pay.pos,y,g0x1,high.w2]
   ·linarith only[g0x0,high.eq,lm,h.pay.floor,ie,av,uv,h.cz,h.q.hX,y,d0x0,g0x1,ut,h.bi,h.q.he.2,high.w2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[high.eq,lm,h.so,av,la,h.q.hi,h.b0,h.pay.pole.1,h.cz,h.q.he.1,h.pay.pos,h.q.hX,y,g0x1,cm,high.w2]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
