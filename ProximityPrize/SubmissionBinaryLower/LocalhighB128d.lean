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
private theorem geFarhighB128d {k r w a G i xT H:ℤ}
  (m:(G=H → 4*(k-r+w)=H → 0≤xT) ∧ (k-r+w<0 → a+2*G≤k+2*w ∨ 2*G+r-i≤2*k+2*w)):
  0≤4*(k-r+w) ∨ a+2*G≤k+2*w ∨ 2*G+r-i≤2*k+2*w:=by
 by_cases n:k-r+w<0
 ·exact .inr (m.2 n)
 left
 omega
theorem highB128d:JRulesB72 .d .psi 128 ⟨290631746584563062160654508032,249465784567798023151261992192,-293972794298503648383920979968,68187208048181997219282672888,170512708890880909559808271112,-238699916939062906779090944000,-39017498956758899767110927112,0,6072325790927405406766949256,291440917090134506959959022592,5609758061115358066505011200,-39899836561663779142719078400,-103690414301963516090121347246,13794096100168256850427398226,10328590168319477066426411072,477653972436115512198369760,0⟩ 9754374739189724941777731778 1208421638119455818577101505:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero hdz
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  simp only[Zero,JSpec72,dSpec] at jetCost
  have cashZ : 128≤z ∨ 4*(k-r+w)≤ -3*128 ∨ (4*(k-r+w)= -2*128 ∧ 4*128≤yJ) ∨ (4*(k-r+w)= -128 ∧ 2*128≤yJ) ∨ 0≤4*(k-r+w):=by
    by_cases hz72:z=0
    ·have hh:=jzero rfl hz72
     clear * - hh hb0
     omega
    have hpz:=h.cz
    clear * - hpz hdz hz72
    omega
  simp only[Zero,TSpec62,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases mix with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases jetCost with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
     ·linarith only[z0x0,ue,h.q.hv.1,erz,h.q.hi,h.q.hc,h.bi,ezr,h.pay.pos,d2x0,h.cz,z0x1,z0x2,d0x3,d1x3,bzero]
     ·linarith only[z0x0,re,erz,ezr,h.q.hc,h.bi,h.q.hi,h.pay.pos,bone,un,h.cz,z0x1,z0x2,d0x3,d1x3,d2x0]
    ·linarith only[z0x0,ue,erz,h.q.hi,h.q.hc,h.bi,ezr,h.pay.pos,re,bone,z0x1,z0x2,d0x3,d1x4,bzero,d1x3]
    ·linarith only[z0x0,d1x0]
    ·linarith only[z0x0,d1x0]
    ·linarith only[z0x0,d1x0]
    ·linarith only[z0x0,d1x0]
    ·linarith only[z0x0,d1x0]
    ·linarith only[z0x0,d1x0]
   ·rcases jetCost with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[z0x0,ue,erz,h.q.hi,h.q.hc,h.bi,ezr,h.pay.pos,re,bone,z0x1,z0x2,d0x4,d1x3,bzero,d0x3]
    ·linarith only[z0x0,ue,erz,h.q.hi,h.q.hc,h.bi,ezr,h.pay.pos,re,bone,z0x1,z0x2,d0x4,d1x4,bzero,d0x3]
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
     ·linarith only[d2x1,hz.hw,ez,az,h.q.hr,h.q.hc,h.bi,erz,h.q.hv.2,bone,ezr,h.cz,h.q.hL,h.q.hX,d0x1,d1x1,h.pay.floor,z0x0]
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·linarith only[d3x1,hz.hw,ez,az,h.q.hr,h.q.hc,h.bi,erz,h.q.hv.2,bone,h.cz,h.q.hL,h.q.hX,d0x1,ezr,d1x1,d2x0,z0x0]
      ·linarith only[d2x0,h.limit,ez,ezr,d3x0,h.q.hc,h.bi,d3x1,un,re,h.cz,h.q.hL,h.q.hX,d0x1,h.q.hi,d1x1,bzero,z0x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d4x0,d3x0]
       ·linarith only[d4x0,d3x1]
       ·linarith only[d3x3,ezr,h.q.hv.1,erz,h.q.hc,h.bi,hz.hw,d3x2,d3x0,un,h.cz,h.q.hL,h.q.hX,d0x1,d4x0,d1x1,bzero,z0x0]
       ·linarith only[d4x0,erz,h.q.hv.2,h.q.hc,h.bi,hz.hw,h.q.hr,h.q.he.1,d3x0,ut,h.cz,h.q.hL,h.q.hX,d0x1,h.limit,d1x1,bzero,z0x0]
       ·linarith only[d4x0,un,erz,h.q.hc,h.bi,ezr,h.limit,h.q.hv.2,d3x0,h.q.hr,h.cz,h.q.hL,h.q.hX,d0x1,h.q.hv.1,d1x1,bzero,z0x0]
       ·linarith only[d4x0,h.q.hv.2,h.q.hv.1,ezr,d3x0,h.q.hc,h.bi,erz,h.q.he.1,d3x2,ut,h.cz,h.q.hL,h.q.hX,d0x1,d1x1,bzero,z0x0]
       ·linarith only[d4x0,h.q.hr,d3x0,h.q.hc,h.bi,h.q.he.1,erz,h.q.hv.1,ezr,h.q.hv.2,h.cz,h.q.hL,h.q.hX,d0x1,h.limit,d1x1,bzero,z0x0]
       ·linarith only[d4x0,d3x0,h.limit,erz,h.q.hv.2,h.q.hc,h.bi,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.q.hL,h.q.hX,d0x1,ezr,d1x1,bzero,z0x0]
      ·rcases h.zero66 with d4x0|d4x0|d4x0|d4x0
       ·linarith only[d4x0,d3x0]
       ·linarith only[d3x1,d4x0]
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·linarith only[d5x0,d3x0]
        ·linarith only[d3x1,d5x0]
        ·rcases h.zero67 with d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·linarith only[d6x0,d3x0]
         ·linarith only[d6x0,d3x1]
         ·linarith only[d3x3,h.q.hr,h.q.he.1,erz,h.q.hc,h.bi,ezr,d6x0,d3x0,h.q.hv.1,h.cz,h.q.hL,h.q.hX,d0x1,d5x0,d1x1,bzero,z0x0]
         ·linarith only[d3x3,d6x1,h.q.he.1,h.q.hr,h.q.hc,h.bi,ezr,erz,d3x0,h.q.hv.1,h.cz,h.q.hL,h.q.hX,d0x1,d5x0,d1x1,bzero,z0x0]
         ·linarith only[d3x3,d6x0,h.q.he.1,h.q.hr,h.q.hc,h.bi,ezr,erz,d3x0,h.q.hv.1,h.cz,h.q.hL,h.q.hX,d0x1,d5x0,d1x1,bzero,z0x0]
         ·linarith only[d6x0,h.q.hr,h.q.he.1,erz,h.q.hc,h.bi,ezr,d3x3,d3x0,h.q.hv.1,h.cz,h.q.hL,h.q.hX,d0x1,d5x0,d1x1,bzero,z0x0]
         ·linarith only[d6x0,h.q.hr,d3x3,h.q.he.1,h.q.hc,h.bi,ezr,erz,d3x0,h.q.hv.1,h.cz,h.q.hL,h.q.hX,d0x1,d5x0,d1x1,bzero,z0x0]
        ·linarith only[d5x0,erz,ez,h.q.hr,h.q.he.1,h.q.hc,h.bi,h.q.hv.1,d3x0,ut,h.cz,h.q.hL,h.q.hX,d0x1,h.limit,d1x1,bzero,z0x0]
        ·linarith only[h.limit,d5x1,ut,h.q.hr,h.q.hc,h.bi,h.q.he.1,erz,h.q.hv.1,d3x0,h.cz,h.q.hL,h.q.hX,d0x1,ez,d1x1,bzero,z0x0]
        ·linarith only[d5x0,h.q.he.1,d3x3,h.q.hc,h.bi,d3x0,h.q.hv.2,erz,h.q.hv.1,ut,h.cz,h.q.hL,h.q.hX,d0x1,h.q.hr,d1x1,bzero,z0x0]
        ·linarith only[d5x0,erz,h.q.hv.2,h.q.hc,h.bi,h.q.hv.1,h.limit,h.q.he.1,d3x0,ut,h.cz,h.q.hL,h.q.hX,d0x1,h.q.hr,d1x1,bzero,z0x0]
        ·linarith only[d5x0,h.q.he.1,h.limit,erz,h.q.hc,h.bi,ut,h.q.hv.2,h.q.hv.1,d3x0,h.cz,h.q.hL,h.q.hX,d0x1,h.q.hr,d1x1,bzero,z0x0]
       ·linarith only[d3x3,d4x0,ez,erz,h.q.hc,h.bi,h.q.hi,d3x0,un,re,h.cz,h.q.hL,h.q.hX,d0x1,ezr,d1x1,bzero,z0x0]
      ·linarith only[d3x3,h.q.hv.2,h.q.hv.1,erz,h.q.hc,h.bi,d3x2,ez,d3x0,ut,h.cz,h.q.hL,h.q.hX,d0x1,h.q.hr,d1x1,bzero,z0x0]
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d4x0,d3x0]
       ·linarith only[d4x0,d3x1]
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·linarith only[d3x0,d5x0]
        ·linarith only[d5x0,d3x1]
        ·linarith only[d3x3,h.q.hr,d3x0,h.q.he.1,h.q.hc,h.bi,hz.hw,d4x0,ut,erz,h.cz,h.q.hL,h.q.hX,d0x1,d5x0,d1x1,bzero,z0x0]
        ·linarith only[h.limit,d5x0,ez,erz,h.q.hv.1,h.q.hc,h.bi,h.q.hr,d3x0,ut,h.cz,h.q.hL,h.q.hX,d0x1,h.q.he.1,d1x1,bzero,z0x0]
        ·linarith only[ezr,d5x1,h.q.hr,h.q.hv.1,h.q.hc,h.bi,h.limit,erz,d3x0,h.q.he.1,h.cz,h.q.hL,h.q.hX,d0x1,h.q.hv.2,d1x1,bzero,z0x0]
        ·linarith only[d3x3,d5x0,ez,h.q.he.1,re,h.q.hc,h.bi,h.q.hv.1,ezr,d3x0,h.cz,h.q.hL,h.q.hX,d0x1,erz,d1x1,bzero,z0x0]
        ·linarith only[d5x0,h.q.he.1,h.q.hr,h.limit,ez,h.q.hc,h.bi,erz,ezr,d3x0,h.cz,h.q.hL,h.q.hX,d0x1,h.q.hv.1,d1x1,bzero,z0x0]
        ·linarith only[d5x0,d3x0,erz,h.limit,ez,h.q.hc,h.bi,h.q.he.1,ezr,re,h.cz,h.q.hL,h.q.hX,d0x1,h.q.hv.1,d1x1,bzero,z0x0]
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·linarith only[d5x0,d3x0]
        ·linarith only[d3x1,d5x0]
        ·linarith only[d4x1,erz,d4x0,h.q.he.1,h.q.hc,h.bi,h.q.hr,ezr,d3x0,h.q.hv.1,h.cz,h.q.hL,h.q.hX,d0x1,d5x0,d1x1,bzero,z0x0]
        ·linarith only[h.q.hv.2,h.limit,erz,h.q.hr,h.q.he.1,h.q.hc,h.bi,ut,d5x0,d3x0,h.q.hv.1,h.cz,h.q.hL,h.q.hX,d0x1,d1x1,bzero,z0x0]
        ·linarith only[d5x1,erz,h.q.hr,h.q.he.1,h.q.hc,h.bi,h.limit,ezr,d3x0,h.q.hv.1,h.cz,h.q.hL,h.q.hX,d0x1,h.q.hv.2,d1x1,bzero,z0x0]
        ·linarith only[d3x3,d5x0,h.q.hv.1,h.q.hr,h.q.hc,h.bi,erz,h.q.hv.2,d3x0,ut,h.cz,h.q.hL,h.q.hX,d0x1,hz.hw,d1x1,bzero,z0x0]
        ·linarith only[d3x0,h.limit,h.q.hv.1,erz,h.q.he.1,h.q.hc,h.bi,h.q.hv.2,d5x0,ezr,h.q.hr,h.cz,h.q.hL,h.q.hX,d0x1,d1x1,bzero,z0x0]
        ·linarith only[d5x0,h.q.hr,erz,h.q.hv.1,h.q.hc,h.bi,h.limit,h.q.hv.2,d3x0,ut,h.cz,h.q.hL,h.q.hX,d0x1,hz.hw,d1x1,bzero,z0x0]
       ·linarith only[d3x3,d4x0,h.q.hv.1,hz.hw,h.q.hc,h.bi,erz,h.q.hr,d3x0,ut,h.cz,h.q.hL,h.q.hX,d0x1,h.q.hv.2,d1x1,bzero,z0x0]
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·linarith only[d5x0,d3x0]
        ·linarith only[d3x1,d5x0]
        ·linarith only[d4x0,h.q.hr,h.q.he.1,erz,h.q.hc,h.bi,ezr,d3x3,d3x0,h.q.hv.1,h.cz,h.q.hL,h.q.hX,d0x1,d5x0,d1x1,bzero,z0x0]
        ·linarith only[h.q.hr,h.q.hv.2,h.q.he.1,h.limit,erz,h.q.hc,h.bi,d5x0,h.q.hv.1,d3x0,h.cz,h.q.hL,h.q.hX,d0x1,ut,d1x1,bzero,z0x0]
        ·linarith only[ezr,h.q.hr,erz,d5x1,h.q.he.1,h.q.hc,h.bi,h.limit,d3x0,h.q.hv.1,h.cz,h.q.hL,h.q.hX,d0x1,h.q.hv.2,d1x1,bzero,z0x0]
        ·linarith only[h.q.hr,erz,d5x0,h.q.hv.2,h.q.hc,h.bi,hz.hw,d3x3,d3x0,ut,h.cz,h.q.hL,h.q.hX,d0x1,h.q.hv.1,d1x1,bzero,z0x0]
        ·linarith only[d5x0,h.q.hr,hz.hw,h.q.hv.2,h.q.hc,h.bi,erz,h.limit,d3x0,ut,h.cz,h.q.hL,h.q.hX,d0x1,h.q.hv.1,d1x1,bzero,z0x0]
        ·linarith only[d5x0,h.q.hr,hz.hw,erz,h.q.hc,h.bi,h.limit,h.q.hv.2,d3x0,ut,h.cz,h.q.hL,h.q.hX,d0x1,h.q.hv.1,d1x1,bzero,z0x0]
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·linarith only[d5x0,d3x0]
        ·linarith only[d3x1,d5x0]
        ·linarith only[d4x0,h.q.hr,h.q.he.1,erz,h.q.hc,h.bi,ezr,d3x3,d3x0,h.q.hv.1,h.cz,h.q.hL,h.q.hX,d0x1,d5x0,d1x1,bzero,z0x0]
        ·linarith only[h.q.hr,d3x0,h.q.hv.1,h.limit,h.q.he.1,h.q.hc,h.bi,d5x0,h.q.hv.2,ut,h.cz,h.q.hL,h.q.hX,d0x1,erz,d1x1,bzero,z0x0]
        ·linarith only[h.q.he.1,re,ez,erz,h.q.hc,h.bi,h.q.hv.1,d5x1,d3x0,ut,h.cz,h.q.hL,h.q.hX,d0x1,h.limit,d1x1,bzero,z0x0]
        ·linarith only[ezr,h.q.hv.1,h.q.he.1,h.q.hv.2,h.q.hc,h.bi,d5x0,d3x3,h.q.hr,d3x0,h.cz,h.q.hL,h.q.hX,d0x1,erz,d1x1,bzero,z0x0]
        ·linarith only[erz,ezr,h.q.hv.2,d5x0,h.q.hc,h.bi,h.q.hv.1,h.limit,un,d3x0,h.cz,h.q.hL,h.q.hX,d0x1,h.q.he.1,d1x1,bzero,z0x0]
        ·linarith only[d5x0,h.q.hr,hz.hw,erz,h.q.hc,h.bi,h.limit,h.q.hv.2,d3x0,ut,h.cz,h.q.hL,h.q.hX,d0x1,h.q.hv.1,d1x1,bzero,z0x0]
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d4x0,d3x0]
       ·linarith only[d4x0,d3x1]
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·linarith only[d5x0,d3x0]
        ·linarith only[d5x0,d3x1]
        ·linarith only[d3x3,h.q.hr,d3x0,h.q.he.1,h.q.hc,h.bi,hz.hw,d4x0,ut,erz,h.cz,h.q.hL,h.q.hX,d0x1,d5x0,d1x1,bzero,z0x0]
        ·linarith only[h.limit,d5x0,ez,erz,h.q.hv.1,h.q.hc,h.bi,h.q.hr,d3x0,ut,h.cz,h.q.hL,h.q.hX,d0x1,h.q.he.1,d1x1,bzero,z0x0]
        ·linarith only[h.q.hv.2,d5x1,h.q.hr,h.q.hc,h.bi,h.q.hv.1,erz,ezr,d3x0,h.limit,h.cz,h.q.hL,h.q.hX,d0x1,h.q.he.1,d1x1,bzero,z0x0]
        ·linarith only[d3x3,d5x0,erz,d3x0,h.q.hv.1,h.q.hc,h.bi,h.q.he.1,ez,re,h.cz,h.q.hL,h.q.hX,d0x1,ezr,d1x1,bzero,z0x0]
        ·linarith only[d5x0,h.q.he.1,h.limit,ez,h.q.hc,h.bi,h.q.hr,erz,ezr,d3x0,h.cz,h.q.hL,h.q.hX,d0x1,h.q.hv.1,d1x1,bzero,z0x0]
        ·linarith only[d5x0,d3x0,ez,h.limit,h.q.hv.1,h.q.hc,h.bi,h.q.he.1,ezr,re,h.cz,h.q.hL,h.q.hX,d0x1,erz,d1x1,bzero,z0x0]
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·linarith only[d5x0,d3x0]
        ·linarith only[d3x1,d5x0]
        ·linarith only[d3x3,d4x1,h.q.hr,h.q.he.1,h.q.hc,h.bi,ezr,erz,d3x0,h.q.hv.1,h.cz,h.q.hL,h.q.hX,d0x1,d5x0,d1x1,bzero,z0x0]
        ·linarith only[h.limit,h.q.hv.2,h.q.hr,ut,h.q.hc,h.bi,h.q.he.1,d5x0,d3x0,erz,h.cz,h.q.hL,h.q.hX,d0x1,hz.hw,d1x1,bzero,z0x0]
        ·linarith only[d5x1,h.q.he.1,h.q.hr,h.limit,h.q.hc,h.bi,ezr,erz,d3x0,h.q.hv.1,h.cz,h.q.hL,h.q.hX,d0x1,h.q.hv.2,d1x1,bzero,z0x0]
        ·linarith only[d3x3,d5x0,h.q.hv.1,h.q.hr,h.q.hc,h.bi,erz,h.q.hv.2,d3x0,ut,h.cz,h.q.hL,h.q.hX,d0x1,hz.hw,d1x1,bzero,z0x0]
        ·linarith only[d3x0,erz,h.q.hv.2,h.q.hr,h.q.hc,h.bi,h.q.he.1,h.limit,d5x0,h.q.hv.1,ut,h.cz,h.q.hL,h.q.hX,d0x1,d1x1,bzero,z0x0]
        ·linarith only[d5x0,h.q.hv.2,h.q.hr,h.q.hv.1,h.q.hc,h.bi,erz,h.limit,d3x0,ut,h.cz,h.q.hL,h.q.hX,d0x1,hz.hw,d1x1,bzero,z0x0]
       ·linarith only[d3x3,d4x0,h.q.hv.1,hz.hw,h.q.hc,h.bi,erz,h.q.hv.2,d3x0,ut,h.cz,h.q.hL,h.q.hX,d0x1,h.q.hr,d1x1,bzero,z0x0]
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·linarith only[d5x0,d3x0]
        ·linarith only[d3x1,d5x0]
        ·linarith only[d4x0,erz,h.q.he.1,h.q.hr,h.q.hc,h.bi,ezr,d3x3,d3x0,h.q.hv.1,h.cz,h.q.hL,h.q.hX,d0x1,d5x0,d1x1,bzero,z0x0]
        ·linarith only[h.q.hr,h.q.hv.2,h.limit,h.q.he.1,h.q.hc,h.bi,erz,d5x0,h.q.hv.1,d3x0,h.cz,h.q.hL,h.q.hX,d0x1,ut,d1x1,bzero,z0x0]
        ·linarith only[erz,d5x1,h.q.he.1,h.q.hr,h.limit,h.q.hc,h.bi,ezr,d3x0,h.q.hv.1,h.cz,h.q.hL,h.q.hX,d0x1,h.q.hv.2,d1x1,bzero,z0x0]
        ·linarith only[h.q.hv.1,d5x0,h.q.hv.2,erz,h.q.hc,h.bi,hz.hw,d3x3,d3x0,ut,h.cz,h.q.hL,h.q.hX,d0x1,h.q.hr,d1x1,bzero,z0x0]
        ·linarith only[d5x0,h.q.hv.2,h.q.hv.1,hz.hw,h.q.hc,h.bi,erz,h.limit,d3x0,ut,h.cz,h.q.hL,h.q.hX,d0x1,h.q.hr,d1x1,bzero,z0x0]
        ·linarith only[d5x0,h.q.hv.2,hz.hw,h.q.hr,h.q.hc,h.bi,erz,h.limit,d3x0,ut,h.cz,h.q.hL,h.q.hX,d0x1,h.q.hv.1,d1x1,bzero,z0x0]
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·linarith only[d3x0,d5x0]
        ·linarith only[d5x0,d3x1]
        ·linarith only[d4x0,erz,h.q.he.1,h.q.hr,h.q.hc,h.bi,ezr,d3x3,d3x0,h.q.hv.1,h.cz,h.q.hL,h.q.hX,d0x1,d5x0,d1x1,bzero,z0x0]
        ·linarith only[h.q.hr,d3x0,h.q.he.1,h.limit,h.q.hc,h.bi,erz,d5x0,h.q.hv.1,ut,h.cz,h.q.hL,h.q.hX,d0x1,h.q.hv.2,d1x1,bzero,z0x0]
        ·linarith only[h.q.he.1,h.q.hv.1,re,ez,h.q.hc,h.bi,ut,erz,d5x1,d3x0,h.cz,h.q.hL,h.q.hX,d0x1,h.limit,d1x1,bzero,z0x0]
        ·linarith only[h.q.hv.2,erz,hz.hw,h.q.hv.1,h.q.hc,h.bi,d5x0,d3x3,d3x0,ut,h.cz,h.q.hL,h.q.hX,d0x1,h.q.hr,d1x1,bzero,z0x0]
        ·linarith only[h.q.hv.1,h.q.hv.2,d5x0,h.q.he.1,h.q.hc,h.bi,erz,h.limit,d3x0,un,h.cz,h.q.hL,h.q.hX,d0x1,ezr,d1x1,bzero,z0x0]
        ·linarith only[d5x0,h.q.hv.2,h.q.hr,hz.hw,h.q.hc,h.bi,erz,h.limit,d3x0,ut,h.cz,h.q.hL,h.q.hX,d0x1,h.q.hv.1,d1x1,bzero,z0x0]
    ·linarith only[d1x1,hz.hw,ez,ezr,h.q.hc,h.bi,h.q.hv.1,h.q.hv.2,um,bone,rb,h.q.hL,h.q.hX,d0x1,d1x2,bzero,z0x0]
    ·linarith only[z0x0,d1x0]
    ·linarith only[d1x0,z0x0]
    ·linarith only[d1x0,z0x0]
    ·linarith only[z0x0,d1x0]
   ·rcases jetCost with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[d1x0,z0x0]
    ·linarith only[d1x0,z0x0]
    ·linarith only[d0x1,hz.hw,ez,ezr,h.q.hc,h.bi,h.q.hv.1,h.q.hv.2,um,bone,rb,h.q.hL,h.q.hX,d0x2,d1x1,bzero,z0x0]
    ·linarith only[d0x1,hz.hw,ez,ezr,h.q.hc,h.bi,h.q.hv.1,h.q.hv.2,um,bone,rb,h.q.hL,h.q.hX,d0x2,d1x2,bzero,z0x0]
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
      ·linarith only[d0x1,hz.hw,h.q.hr,az,d0x0,h.q.hc,bone,erz,d1x1,h.q.hv.1,av,h.cz,h.q.hL,h.q.hX,d2x1,d3x1,h.bi,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
   ·rcases mix with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[d1x0,z0x0]
    ·linarith only[d1x0,z0x0]
    ·linarith only[d1x0,z0x0]
    ·linarith only[d1x0,z0x0]
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
      ·linarith only[d2x0,d3x0]
      ·rcases jetCost with ⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2⟩|⟨d4x0,d4x1,d4x2⟩|⟨d4x0,d4x1⟩
       ·linarith only[d4x0,z0x0]
       ·linarith only[d4x0,z0x0]
       ·linarith only[d4x0,z0x0]
       ·linarith only[d4x0,z0x0]
       ·linarith only[d2x1,hz.hw,bone,az,av,h.q.hc,h.bi,d3x1,erz,d2x0,h.q.hr,h.cz,h.q.hL,h.q.hX,d1x1,h.q.hv.1,d4x1,z0x0]
       ·linarith only[d4x0,z0x0]
       ·linarith only[d4x0,z0x0]
       ·linarith only[d4x0,z0x0]
     ·rcases jetCost with ⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d0x0,h.limit,ez,ezr,d2x0,h.q.hc,h.bi,d2x1,un,re,h.cz,h.q.hL,h.q.hX,d1x1,h.q.hi,d3x1,bzero,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
     ·rcases jetCost with ⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d2x3,erz,h.q.hv.1,h.q.hv.2,h.q.hc,h.bi,hz.hw,h.limit,d2x0,ut,h.cz,h.q.hL,h.q.hX,d1x1,h.q.hr,d3x1,bzero,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
     ·rcases jetCost with ⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d2x3,ezr,ez,erz,h.q.hc,h.bi,h.q.hi,d2x0,un,re,h.cz,h.q.hL,h.q.hX,d1x1,h.limit,d3x1,bzero,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
     ·rcases jetCost with ⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d2x3,h.q.hv.2,h.q.hv.1,erz,h.q.hc,h.bi,d2x2,ez,d2x0,ut,h.cz,h.q.hL,h.q.hX,d1x1,h.q.hr,d3x1,bzero,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
     ·rcases jetCost with ⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d2x3,d0x0,ez,h.q.hi,h.q.hc,h.bi,ezr,d2x0,un,re,h.cz,h.q.hL,h.q.hX,d1x1,h.limit,d3x1,bzero,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
     ·rcases jetCost with ⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d2x3,d0x0,ez,h.q.hi,h.q.hc,h.bi,ezr,d2x0,un,h.q.he.2,h.cz,h.q.hL,h.q.hX,d1x1,h.limit,d3x1,bzero,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
    ·linarith only[d1x0,z0x0]
    ·linarith only[d1x0,z0x0]
    ·linarith only[d1x0,z0x0]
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
      ·linarith only[d0x1,hz.hw,h.q.hr,az,d0x0,h.q.hc,h.bi,bone,d1x1,h.q.hv.1,av,h.cz,h.q.hL,h.q.hX,d2x1,d3x1,erz,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
   ·rcases mix with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[d1x0,z0x0]
    ·linarith only[d1x0,z0x0]
    ·linarith only[d1x0,z0x0]
    ·linarith only[d1x0,z0x0]
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
      ·linarith only[d2x0,d3x0]
      ·rcases jetCost with ⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2⟩|⟨d4x0,d4x1,d4x2⟩|⟨d4x0,d4x1⟩
       ·linarith only[d4x0,z0x0]
       ·linarith only[d4x0,z0x0]
       ·linarith only[d4x0,z0x0]
       ·linarith only[d4x0,z0x0]
       ·linarith only[d2x1,hz.hw,d2x0,az,h.q.hv.1,h.q.hc,h.bi,d3x1,erz,h.q.hr,av,h.cz,h.q.hL,h.q.hX,d1x1,bone,d4x1,z0x0]
       ·linarith only[d4x0,z0x0]
       ·linarith only[d4x0,z0x0]
       ·linarith only[d4x0,z0x0]
     ·rcases jetCost with ⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d0x0,h.limit,ez,ezr,d2x0,h.q.hc,h.bi,d2x1,un,re,h.cz,h.q.hL,h.q.hX,d1x1,h.q.hi,d3x1,bzero,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
     ·rcases jetCost with ⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d2x3,erz,h.q.hv.1,h.q.hv.2,h.q.hc,h.bi,hz.hw,h.limit,d2x0,ut,h.cz,h.q.hL,h.q.hX,d1x1,h.q.hr,d3x1,bzero,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
     ·rcases jetCost with ⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d2x3,ezr,ez,erz,h.q.hc,h.bi,h.q.hi,d2x0,un,re,h.cz,h.q.hL,h.q.hX,d1x1,h.limit,d3x1,bzero,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
     ·rcases jetCost with ⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d2x3,h.q.hv.2,h.q.hv.1,erz,h.q.hc,h.bi,d2x2,ez,d2x0,ut,h.cz,h.q.hL,h.q.hX,d1x1,h.q.hr,d3x1,bzero,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
     ·rcases jetCost with ⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d2x3,d0x0,ez,h.q.hi,h.q.hc,h.bi,ezr,d2x0,un,re,h.cz,h.q.hL,h.q.hX,d1x1,h.limit,d3x1,bzero,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
     ·rcases jetCost with ⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d2x3,d0x0,ez,h.q.hi,h.q.hc,h.bi,ezr,d2x0,un,h.q.he.2,h.cz,h.q.hL,h.q.hX,d1x1,h.limit,d3x1,bzero,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
      ·linarith only[d3x0,z0x0]
    ·linarith only[d1x0,z0x0]
    ·linarith only[d1x0,z0x0]
    ·linarith only[d1x0,z0x0]
  ·rcases cashZ with d0x0|d0x0|⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|d0x0
   ·rcases mix with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[d1x0,z0x0]
    ·linarith only[d1x0,z0x0]
    ·linarith only[d1x0,z0x0]
    ·linarith only[d1x0,z0x0]
    ·linarith only[z0x0,d1x0]
    ·rcases jetCost with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[d0x0,ez,kwz,h.q.hc,h.bi,h.q.hi,uk,h.pay.pos,uv,bone,h.q.hL,d1x1,d1x2,kz,d2x2,bzero,z0x0]
     ·linarith only[d0x0,ez,kwz,h.q.hc,h.bi,h.q.hi,uk,h.pay.pos,uv,bone,h.q.hL,d1x1,d1x2,kz,d2x2,bzero,z0x0]
     ·linarith only[d1x0,d2x0]
    ·rcases jetCost with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x0,z0x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[d0x0,ez,kwz,h.q.hc,h.bi,h.q.hi,uk,h.pay.pos,uv,bone,h.q.hL,d2x1,d1x2,kz,d2x2,bzero,z0x0]
     ·linarith only[d0x0,ez,kwz,h.q.hc,h.bi,h.q.hi,uk,h.pay.pos,uv,bone,h.q.hL,h.q.hX,d1x2,kz,d2x2,bzero,z0x0]
     ·linarith only[d1x0,d2x0]
    ·rcases jetCost with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[d2x0,d1x0]
     ·linarith only[d2x0,d1x0]
     ·linarith only[d2x0,d1x0]
     ·linarith only[d2x0,d1x0]
     ·linarith only[d2x0,d1x0]
     ·linarith only[d2x0,d1x0]
     ·linarith only[d2x0,d1x0]
     ·linarith only[ez,d0x0,h.q.hc,h.bi,h.q.hi,uk,h.pay.pos,uv,bone,kwz,h.q.hL,h.q.hX,d1x1,kz,d2x1,bzero,d1x0]
   ·rcases mix with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[d1x0,d0x0]
    ·linarith only[d1x0,d0x0]
    ·linarith only[d1x0,d0x0]
    ·linarith only[d1x0,d0x0]
    ·linarith only[d1x0,d0x0]
    ·linarith only[d1x0,d0x0]
    ·linarith only[d1x0,d0x0]
    ·rcases jetCost with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[d2x0,d0x0]
     ·linarith only[d2x0,d0x0]
     ·linarith only[d2x0,d0x0]
     ·linarith only[d2x0,d0x0]
     ·linarith only[d2x0,d0x0]
     ·linarith only[d2x0,d0x0]
     ·linarith only[d2x0,d0x0]
     ·linarith only[ez,kwz,h.q.hc,h.bi,h.q.hi,uk,h.pay.pos,uv,bone,h.cz,h.q.hL,h.q.hX,d1x1,kz,d2x1,bzero,d0x0]
   ·rcases mix with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[d1x0,d0x0]
    ·linarith only[d1x0,d0x0]
    ·linarith only[d1x0,d0x0]
    ·linarith only[d1x0,d0x0]
    ·linarith only[d1x0,d0x0]
    ·linarith only[d1x0,d0x0]
    ·linarith only[d1x0,d0x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.fix with d3x0|⟨d3x0,d3x1,d3x2⟩
      ·rcases splitGap53 h.q.hp (by decide) (31) with d4x0|d4x0
       ·linarith only[kwz,d4x0,h.q.hv.1,ez,d0x0]
       ·linarith only[d3x0,d4x0,d2x0,h.q.hc,h.bi,h.so,h.q.hi,h.pay.pos,ut,h.cz,h.q.hL,h.q.hX,d1x1,h.q.he.2,d0x0,bzero,d0x1]
      ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
       ·rcases splitGap53 h.q.hp (by decide) (31) with d5x0|d5x0
        ·linarith only[kwz,h.q.hv.1,d5x0,ez,d0x0]
        ·rcases splitGap53 h.modT (by decide) (0) with d6x0|d6x0
         ·linarith only[d3x0,d4x0,d6x0]
         ·linarith only[d6x0,un,d5x0,d2x0,h.q.hc,h.bi,h.so,h.q.hi,h.pay.pos,bone,h.cz,h.q.hL,h.q.hX,d1x1,h.q.he.2,d0x0,d0x1]
       ·linarith only[d4x2,h.q.he.1,kwz,d3x2,h.q.hc,h.bi,bone,uk,h.pay.pos,ez,h.cz,h.q.hL,h.q.hX,d1x1,d4x0,d0x0,d2x0,d0x1]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      linarith only[d2x4,ez,kwz,h.q.hi,h.q.hc,h.bi,kz,h.pay.pos,uv,h.cz,h.q.hL,h.q.hX,d1x1,d2x0,d0x0,bzero,d0x1]
   ·rcases mix with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[d1x0,z0x0]
    ·linarith only[d1x0,z0x0]
    ·linarith only[d1x0,z0x0]
    ·linarith only[d1x0,z0x0]
    ·linarith only[z0x0,d1x0]
    ·linarith only[ez,kwz,h.q.hc,h.bi,h.q.hi,uk,h.pay.pos,uv,bone,h.cz,h.q.hL,d1x1,d1x2,kz,z0x0,bzero,d0x1]
    ·linarith only[d1x1,ez,kwz,h.q.hc,h.bi,h.q.hi,uk,h.pay.pos,uv,bone,h.q.hL,h.q.hX,d1x2,kz,z0x0,bzero,d0x1]
    ·linarith only[d0x0,d1x0]
   ·linarith only[d0x0,z0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  simp only[JSpec72,dSpec] at jetCost
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·rcases geFarhighB128d more with d1x0|d1x0|d1x0
    ·rcases costs53 mix hp with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[h.so,d1x0,ie,h.q.hi,h.q.hc,h.bi,d0x0,h.pay.pos,uv,bone,h.cz,h.q.hL,h.q.hX,d2x1,h.q.he.1,jetCost,bzero,hg]
     ·linarith only[h.so,z0x0,ie,h.q.hi,h.q.hc,h.bi,d0x0,h.pay.pos,uv,bone,h.cz,h.q.hL,h.q.hX,d2x2,h.q.he.1,jetCost,bzero,hg]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
    ·rcases costs53 mix hp with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[d1x0,h.so,d0x0,h.q.hi,av,h.q.hc,h.b0,ie,h.pay.pos,uv,bone,h.cz,h.q.hL,h.q.hX,d2x1,h.q.he.1,jetCost,bzero,hg]
     ·linarith only[h.so,z0x0,ie,d0x0,h.q.hi,h.q.hc,h.bi,h.pay.pos,uv,bone,h.cz,h.q.hL,h.q.hX,d2x2,h.q.he.1,jetCost,bzero,hg]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
    ·rcases costs53 mix hp with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[h.so,d1x0,ie,h.q.hi,h.q.hc,h.bi,d0x0,h.pay.pos,uv,bone,h.cz,h.q.hL,h.q.hX,d2x1,h.q.he.1,jetCost,bzero,hg]
     ·linarith only[h.so,z0x0,ie,h.q.hi,h.q.hc,h.bi,d1x0,h.pay.pos,uv,bone,h.cz,h.q.hL,h.q.hX,d2x2,h.q.he.1,jetCost,bzero,hg]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[z0x0,d0x0,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hi,h.q.hv.1,h.pay.pos,av,bone,h.cz,h.q.hL,h.q.hX,d1x1,jetCost,bzero,hg]
    ·linarith only[h.so,z0x0,h.q.hv.1,h.q.he.1,h.q.hi,h.q.hc,h.b0,av,d0x0,h.pay.pos,bone,un,h.cz,h.q.hL,h.q.hX,d1x2,jetCost,bzero,hg]
    ·linarith only[z0x0,d1x0]
    ·linarith only[z0x0,d1x0]
  ·rcases hf with d0x0|d0x0
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[z0x0,d1x0]
    ·linarith only[h.so,z0x0,h.q.hi,h.q.hc,h.bi,ie,d0x0,h.pay.pos,uv,bone,h.cz,h.q.hL,h.q.hX,d1x2,h.q.he.1,jetCost,bzero,hg]
    ·linarith only[z0x0,d1x0]
    ·linarith only[z0x0,d1x0]
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[z0x0,d1x0]
    ·linarith only[h.so,z0x0,h.q.hv.1,h.q.he.1,h.q.hi,h.q.hc,h.b0,av,d0x0,h.pay.pos,bone,un,h.cz,h.q.hL,h.q.hX,d1x2,jetCost,bzero,hg]
    ·linarith only[z0x0,d1x0]
    ·linarith only[z0x0,d1x0]
  ·rcases hf with d0x0|d0x0
   ·rcases id hp with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·linarith only[d1x0,z0x0]
    ·rcases costs53 mix hp with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x1,z0x0]
     ·linarith only[h.pay.pos,h.so,d0x0,ie,h.q.hi,h.q.hc,h.bi,hg,uv,bone,h.cz,d1x1,h.q.hX,d2x2,h.q.he.1,jetCost,bzero,d1x0]
     ·linarith only[d1x0,d2x0]
    ·rcases costs53 mix hp with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[d2x0,d1x0]
     ·linarith only[d2x1,d1x0]
     ·linarith only[d2x0,d1x0]
     ·linarith only[h.pay.pos,h.so,d0x0,ie,h.q.hi,h.q.hc,h.bi,hg,uv,bone,h.cz,h.q.hL,h.q.hX,d2x1,h.q.he.1,jetCost,bzero,ef]
   ·rcases id hp with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·linarith only[d1x0,z0x0]
    ·rcases costs53 mix hp with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[d2x0,z0x0]
     ·linarith only[d2x1,z0x0]
     ·rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
      ·linarith only[h.pay.pos,h.so,d0x0,av,h.q.hv.1,h.q.hi,h.q.hc,h.b0,h.q.he.1,hg,d3x0,un,h.cz,d1x1,h.q.hX,d2x2,jetCost,bzero,d1x0]
      ·linarith only[d3x0,h.so,d0x0,bone,h.q.hv.1,h.q.hi,h.q.hc,h.b0,h.q.he.1,hg,un,h.pay.pos,h.cz,d1x1,h.q.hX,d2x2,jetCost,av,d1x0]
     ·linarith only[d1x0,d2x0]
    ·rcases costs53 mix hp with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[d2x0,d1x0]
     ·linarith only[d2x1,d1x0]
     ·linarith only[d2x0,d1x0]
     ·linarith only[h.pay.floor,d0x0,av,ie,h.q.hi,hw,h.bi,her,cm,h.q.he.2,un,bone,h.cz,h.q.hL,h.q.hX,d2x1,jetCost,bzero,d1x0]
  ·rcases hf with d0x0|d0x0
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[d1x0,z0x0]
    ·linarith only[d1x1,z0x0]
    ·linarith only[d1x0,z0x0]
    ·linarith only[hw,h.pay.floor,ie,av,h.q.hi,h.q.hc,h.bi,d0x0,hg,h.q.hv.2,uv,bone,h.cz,h.q.hL,h.q.hX,d1x1,jetCost,bzero,z0x0]
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[d1x0,z0x0]
    ·linarith only[d1x1,z0x0]
    ·linarith only[d1x0,z0x0]
    ·linarith only[h.pay.floor,d0x0,av,ie,her,h.q.he.2,h.bi,hw,cm,h.q.hi,bone,un,h.cz,h.q.hL,h.q.hX,d1x1,jetCost,bzero,z0x0]
  ·rcases hf with d0x0|d0x0
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[d1x0,z0x0]
    ·linarith only[d1x1,z0x0]
    ·linarith only[d1x0,z0x0]
    ·linarith only[hw,h.pay.floor,ie,av,h.q.hi,h.q.hc,h.bi,d0x0,hg,h.q.hv.2,uv,bone,h.cz,h.q.hL,h.q.hX,d1x1,jetCost,bzero,z0x0]
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[d1x0,z0x0]
    ·linarith only[d1x1,z0x0]
    ·linarith only[d1x0,z0x0]
    ·linarith only[z0x0,h.pay.floor,ie,un,hw,her,h.q.he.2,h.bi,av,cm,d0x0,h.q.hi,bone,h.cz,h.q.hL,h.q.hX,d1x1,jetCost,bzero]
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
   simp only[JSpec72,dSpec] at eqn3
   specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu3 with d0x0|d0x0
    ·rcases nu2 with d1x0|d1x0
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d0x0,h.q.hc,h.b0,h.q.hi,h.q.hv.1,h.pay.pos,av,bone,h.cz,wax0,hX,d3x1,lmu3,d2x0,hg,bzero,d4x1]
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hi,h.q.hv.1,h.pay.pos,av,bone,h.cz,d4x3,d4x2,d3x1,wax0,d2x0,hg,bzero,d4x1]
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d4x2,h.q.hc,h.b0,h.q.hi,h.q.hv.1,h.pay.pos,av,bone,h.cz,d4x3,d3x1,wax0,d2x0,hg,bzero,d4x1]
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hi,h.q.hv.1,h.pay.pos,av,bone,h.cz,d4x1,d4x2,d3x1,wax0,d2x0,hg,bzero,d4x0]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hi,h.q.hv.1,h.pay.pos,av,bone,h.cz,d4x1,d3x2,d3x3,wax0,d2x0,hg,bzero,d3x1]
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hi,h.q.hv.1,h.pay.pos,av,bone,h.cz,d4x3,d3x2,d3x3,wax0,d2x0,hg,bzero,d3x1]
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d4x2,h.q.hc,h.b0,h.q.hi,h.q.hv.1,h.pay.pos,av,bone,h.cz,d4x3,d3x3,wax0,d2x0,hg,bzero,d3x1]
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hi,h.q.hv.1,h.pay.pos,av,bone,h.cz,d4x1,d4x2,d3x3,wax0,d2x0,hg,bzero,d4x0]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d3x2,h.q.hc,h.b0,h.q.hi,h.q.hv.1,h.pay.pos,av,bone,h.cz,d4x1,d3x3,wax0,d2x0,hg,bzero,d3x1]
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d3x2,h.q.hc,h.b0,h.q.hi,h.q.hv.1,h.pay.pos,av,bone,h.cz,d4x3,d3x3,wax0,d2x0,hg,bzero,d3x1]
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d3x2,h.q.hc,h.b0,h.q.hi,h.q.hv.1,h.pay.pos,av,bone,h.cz,d4x3,d3x3,wax0,d2x0,hg,bzero,d3x1]
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hi,h.q.hv.1,h.pay.pos,av,bone,h.cz,d4x1,d4x2,d3x3,wax0,d2x0,hg,bzero,d4x0]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hi,h.q.hv.1,h.pay.pos,av,bone,h.cz,d3x1,d4x1,d3x0,wax0,d2x0,hg,bzero,d3x2]
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hi,h.q.hv.1,h.pay.pos,av,bone,h.cz,d3x1,d4x3,d3x0,wax0,d2x0,hg,bzero,d3x2]
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hi,h.q.hv.1,h.pay.pos,av,bone,h.cz,d3x1,d4x3,d3x0,wax0,d2x0,hg,bzero,d3x2]
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hi,h.q.hv.1,h.pay.pos,av,bone,h.cz,d3x1,d4x2,d3x0,wax0,d2x0,hg,bzero,d3x2]
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[hk,h.q.hi,d2x0,h.q.hc,h.bi,uv,ie,lmu,bone,h.cz,wax0,hX,d3x1,h.pay.pos,h.so,hg,h.q.he.1,bzero,d4x1]
        ·linarith only[hk,h.q.hi,d2x0,h.q.hc,h.bi,uv,ie,wax0,bone,h.cz,d4x3,d4x2,d3x1,h.pay.pos,h.so,hg,h.q.he.1,bzero,d4x1]
        ·linarith only[hk,h.q.hi,d2x0,d4x2,h.q.hc,h.bi,uv,ie,wax0,bone,h.cz,d4x3,d3x1,h.pay.pos,h.so,hg,h.q.he.1,bzero,d4x1]
        ·linarith only[hk,h.q.hi,d2x0,h.q.hc,h.bi,uv,ie,wax0,bone,h.cz,d4x1,d4x2,d3x1,h.pay.pos,h.so,hg,h.q.he.1,bzero,d4x0]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[hk,h.q.hi,d2x0,h.q.hc,h.bi,uv,ie,wax0,bone,h.cz,d4x1,d3x2,d3x3,h.pay.pos,h.so,hg,h.q.he.1,bzero,d3x1]
        ·linarith only[hk,h.q.hi,d2x0,h.q.hc,h.bi,uv,ie,wax0,bone,h.cz,d4x3,d3x2,d3x3,h.pay.pos,h.so,hg,h.q.he.1,bzero,d3x1]
        ·linarith only[hk,h.q.hi,d2x0,d4x2,h.q.hc,h.bi,uv,ie,wax0,bone,h.cz,d4x3,d3x3,h.pay.pos,h.so,hg,h.q.he.1,bzero,d3x1]
        ·linarith only[hk,h.q.hi,d2x0,h.q.hc,h.bi,uv,ie,wax0,bone,h.cz,d4x1,d4x2,d3x3,h.pay.pos,h.so,hg,h.q.he.1,bzero,d4x0]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[hk,h.q.hi,d2x0,d3x2,h.q.hc,h.bi,uv,ie,wax0,bone,h.cz,d4x1,d3x3,h.pay.pos,h.so,hg,h.q.he.1,bzero,d3x1]
        ·linarith only[hk,h.q.hi,d2x0,d3x2,h.q.hc,h.bi,uv,ie,wax0,bone,h.cz,d4x3,d3x3,h.pay.pos,h.so,hg,h.q.he.1,bzero,d3x1]
        ·linarith only[hk,h.q.hi,d2x0,d3x2,h.q.hc,h.bi,uv,ie,wax0,bone,h.cz,d4x3,d3x3,h.pay.pos,h.so,hg,h.q.he.1,bzero,d3x1]
        ·linarith only[hk,h.q.hi,d2x0,h.q.hc,h.bi,uv,ie,wax0,bone,h.cz,d4x1,d4x2,d3x3,h.pay.pos,h.so,hg,h.q.he.1,bzero,d4x0]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[hk,h.q.hi,d2x0,h.q.hc,h.bi,uv,ie,wax0,bone,h.cz,d3x1,d4x1,d3x0,h.pay.pos,h.so,hg,h.q.he.1,bzero,d3x2]
        ·linarith only[hk,h.q.hi,d2x0,h.q.hc,h.bi,uv,ie,wax0,bone,h.cz,d3x1,d4x3,d3x0,h.pay.pos,h.so,hg,h.q.he.1,bzero,d3x2]
        ·linarith only[hk,h.q.hi,d2x0,h.q.hc,h.bi,uv,ie,wax0,bone,h.cz,d3x1,d4x3,d3x0,h.pay.pos,h.so,hg,h.q.he.1,bzero,d3x2]
        ·linarith only[hk,h.q.hi,d2x0,h.q.hc,h.bi,uv,ie,wax0,bone,h.cz,d3x1,d4x2,d3x0,h.pay.pos,h.so,hg,h.q.he.1,bzero,d3x2]
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[hk,h.q.hi,d1x0,h.q.hc,h.bi,uv,ie,lmu2,bone,h.cz,d3x0,hX,d3x1,h.pay.pos,h.so,hg,h.q.he.1,bzero,d4x1]
        ·linarith only[hk,h.q.hi,d1x0,h.q.hc,h.bi,uv,ie,d3x0,bone,h.cz,d4x3,d4x2,d3x1,h.pay.pos,h.so,hg,h.q.he.1,bzero,d4x1]
        ·linarith only[hk,h.q.hi,d1x0,d4x2,h.q.hc,h.bi,uv,ie,d3x0,bone,h.cz,d4x3,d3x1,h.pay.pos,h.so,hg,h.q.he.1,bzero,d4x1]
        ·linarith only[hk,h.q.hi,d1x0,h.q.hc,h.bi,uv,ie,d3x0,bone,h.cz,d4x1,d4x2,d3x1,h.pay.pos,h.so,hg,h.q.he.1,bzero,d4x0]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d4x1,d3x2,d3x3,wax0,h.pay.pos,av,hg,d2x0,bzero,d3x1]
        ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d4x3,d3x2,d3x3,wax0,h.pay.pos,av,hg,d2x0,bzero,d3x1]
        ·linarith only[h.so,hk,h.q.ha,d4x2,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d4x3,d3x3,wax0,h.pay.pos,av,hg,d2x0,bzero,d3x1]
        ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d4x1,d4x2,d3x3,wax0,h.pay.pos,av,hg,d2x0,bzero,d4x0]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.so,hk,h.q.ha,d3x2,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d4x1,d3x3,wax0,h.pay.pos,av,hg,d2x0,bzero,d3x1]
        ·linarith only[h.so,hk,h.q.ha,d3x2,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d4x3,d3x3,wax0,h.pay.pos,av,hg,d2x0,bzero,d3x1]
        ·linarith only[h.so,hk,h.q.ha,d3x2,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d4x3,d3x3,wax0,h.pay.pos,av,hg,d2x0,bzero,d3x1]
        ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d4x1,d4x2,d3x3,wax0,h.pay.pos,av,hg,d2x0,bzero,d4x0]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d3x1,d4x1,d3x0,wax0,h.pay.pos,av,hg,d2x0,bzero,d3x2]
        ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d3x1,d4x3,d3x0,wax0,h.pay.pos,av,hg,d2x0,bzero,d3x2]
        ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d3x1,d4x3,d3x0,wax0,h.pay.pos,av,hg,d2x0,bzero,d3x2]
        ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d3x1,d4x2,d3x0,wax0,h.pay.pos,av,hg,d2x0,bzero,d3x2]
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[hk,h.q.hi,d1x0,h.q.hc,h.bi,uv,ie,lmu2,bone,h.cz,wax0,hX,d3x1,h.pay.pos,d2x0,h.so,hg,h.q.he.1,bzero,d4x1]
        ·linarith only[hk,h.q.hi,h.q.hc,h.bi,uv,ie,wax0,bone,h.cz,d4x3,d4x2,d3x1,h.pay.pos,d2x0,h.so,hg,h.q.he.1,bzero,d4x1]
        ·linarith only[hk,h.q.hi,d4x2,h.q.hc,h.bi,uv,ie,wax0,bone,h.cz,d4x3,d3x1,h.pay.pos,d2x0,h.so,hg,h.q.he.1,bzero,d4x1]
        ·linarith only[hk,h.q.hi,h.q.hc,h.bi,uv,ie,wax0,bone,h.cz,d4x1,d4x2,d3x1,h.pay.pos,d2x0,h.so,hg,h.q.he.1,bzero,d4x0]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[hk,h.q.hi,h.q.hc,h.bi,uv,ie,wax0,bone,h.cz,d4x1,d3x2,d3x3,h.pay.pos,d2x0,h.so,hg,h.q.he.1,bzero,d3x1]
        ·linarith only[hk,h.q.hi,h.q.hc,h.bi,uv,ie,wax0,bone,h.cz,d4x3,d3x2,d3x3,h.pay.pos,d2x0,h.so,hg,h.q.he.1,bzero,d3x1]
        ·linarith only[hk,h.q.hi,d4x2,h.q.hc,h.bi,uv,ie,wax0,bone,h.cz,d4x3,d3x3,h.pay.pos,d2x0,h.so,hg,h.q.he.1,bzero,d3x1]
        ·linarith only[hk,h.q.hi,h.q.hc,h.bi,uv,ie,wax0,bone,h.cz,d4x1,d4x2,d3x3,h.pay.pos,d2x0,h.so,hg,h.q.he.1,bzero,d4x0]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[hk,h.q.hi,d3x2,h.q.hc,h.bi,uv,ie,wax0,bone,h.cz,d4x1,d3x3,h.pay.pos,d2x0,h.so,hg,h.q.he.1,bzero,d3x1]
        ·linarith only[hk,h.q.hi,d3x2,h.q.hc,h.bi,uv,ie,wax0,bone,h.cz,d4x3,d3x3,h.pay.pos,d2x0,h.so,hg,h.q.he.1,bzero,d3x1]
        ·linarith only[hk,h.q.hi,d3x2,h.q.hc,h.bi,uv,ie,wax0,bone,h.cz,d4x3,d3x3,h.pay.pos,d2x0,h.so,hg,h.q.he.1,bzero,d3x1]
        ·linarith only[hk,h.q.hi,h.q.hc,h.bi,uv,ie,wax0,bone,h.cz,d4x1,d4x2,d3x3,h.pay.pos,d2x0,h.so,hg,h.q.he.1,bzero,d4x0]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[hk,h.q.hi,h.q.hc,h.bi,uv,ie,wax0,bone,h.cz,d3x1,d4x1,d3x0,h.pay.pos,d2x0,h.so,hg,h.q.he.1,bzero,d3x2]
        ·linarith only[hk,h.q.hi,h.q.hc,h.bi,uv,ie,wax0,bone,h.cz,d3x1,d4x3,d3x0,h.pay.pos,d2x0,h.so,hg,h.q.he.1,bzero,d3x2]
        ·linarith only[hk,h.q.hi,h.q.hc,h.bi,uv,ie,wax0,bone,h.cz,d3x1,d4x3,d3x0,h.pay.pos,d2x0,h.so,hg,h.q.he.1,bzero,d3x2]
        ·linarith only[hk,h.q.hi,h.q.hc,h.bi,uv,ie,wax0,bone,h.cz,d3x1,d4x2,d3x0,h.pay.pos,d2x0,h.so,hg,h.q.he.1,bzero,d3x2]
    ·rcases nearDiv53 nuq3 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu2 with d2x0|d2x0
      ·rcases nu with d3x0|d3x0
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hk,h.q.hi,d0x0,h.q.hc,h.bi,uv,ie,lmu3,bone,h.cz,d5x0,hX,d4x1,h.q.he.1,h.so,hg,h.pay.pos,bzero,d5x1]
         ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d5x3,d5x2,d4x1,wax0,d3x0,av,hg,h.pay.pos,bzero,d5x1]
         ·linarith only[h.so,hk,h.q.ha,d5x2,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d5x3,d4x1,wax0,d3x0,av,hg,h.pay.pos,bzero,d5x1]
         ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d5x1,d5x2,d4x1,wax0,d3x0,av,hg,h.pay.pos,bzero,d5x0]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hk,h.q.hi,d0x0,h.q.hc,h.bi,uv,ie,d5x0,bone,h.cz,d5x1,d4x2,d4x3,h.q.he.1,h.so,hg,h.pay.pos,bzero,d4x1]
         ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d5x3,d4x2,d4x3,wax0,d3x0,av,hg,h.pay.pos,bzero,d4x1]
         ·linarith only[h.so,hk,h.q.ha,d5x2,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d5x3,d4x3,wax0,d3x0,av,hg,h.pay.pos,bzero,d4x1]
         ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d5x1,d5x2,d4x3,wax0,d3x0,av,hg,h.pay.pos,bzero,d5x0]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hk,h.q.hi,d0x0,d4x2,h.q.hc,h.bi,uv,ie,d5x0,bone,h.cz,d5x1,d4x3,h.q.he.1,h.so,hg,h.pay.pos,bzero,d4x1]
         ·linarith only[h.so,hk,h.q.ha,d4x2,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d5x3,d4x3,wax0,d3x0,av,hg,h.pay.pos,bzero,d4x1]
         ·linarith only[h.so,hk,h.q.ha,d4x2,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d5x3,d4x3,wax0,d3x0,av,hg,h.pay.pos,bzero,d4x1]
         ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d5x1,d5x2,d4x3,wax0,d3x0,av,hg,h.pay.pos,bzero,d5x0]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hk,h.q.hi,d0x0,h.q.hc,h.bi,uv,ie,d5x0,bone,h.cz,d4x1,d5x1,d4x0,h.q.he.1,h.so,hg,h.pay.pos,bzero,d4x2]
         ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d4x1,d5x3,d4x0,wax0,d3x0,av,hg,h.pay.pos,bzero,d4x2]
         ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d4x1,d5x3,d4x0,wax0,d3x0,av,hg,h.pay.pos,bzero,d4x2]
         ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d4x1,d5x2,d4x0,wax0,d3x0,av,hg,h.pay.pos,bzero,d4x2]
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hk,h.q.hi,d0x0,h.q.hc,h.bi,uv,ie,lmu3,bone,h.cz,wax0,hX,d4x1,h.pay.pos,h.q.he.1,h.so,hg,d3x0,bzero,d5x1]
         ·linarith only[hk,h.q.hi,h.q.hc,h.bi,uv,ie,wax0,bone,h.cz,d5x3,d5x2,d4x1,h.pay.pos,h.q.he.1,h.so,hg,d3x0,bzero,d5x1]
         ·linarith only[hk,h.q.hi,d5x2,h.q.hc,h.bi,uv,ie,wax0,bone,h.cz,d5x3,d4x1,h.pay.pos,h.q.he.1,h.so,hg,d3x0,bzero,d5x1]
         ·linarith only[hk,h.q.hi,h.q.hc,h.bi,uv,ie,wax0,bone,h.cz,d5x1,d5x2,d4x1,h.pay.pos,h.q.he.1,h.so,hg,d3x0,bzero,d5x0]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hk,h.q.hi,h.q.hc,h.bi,uv,ie,wax0,bone,h.cz,d5x1,d4x2,d4x3,h.pay.pos,h.q.he.1,h.so,hg,d3x0,bzero,d4x1]
         ·linarith only[hk,h.q.hi,h.q.hc,h.bi,uv,ie,wax0,bone,h.cz,d5x3,d4x2,d4x3,h.pay.pos,h.q.he.1,h.so,hg,d3x0,bzero,d4x1]
         ·linarith only[hk,h.q.hi,d5x2,h.q.hc,h.bi,uv,ie,wax0,bone,h.cz,d5x3,d4x3,h.pay.pos,h.q.he.1,h.so,hg,d3x0,bzero,d4x1]
         ·linarith only[hk,h.q.hi,h.q.hc,h.bi,uv,ie,wax0,bone,h.cz,d5x1,d5x2,d4x3,h.pay.pos,h.q.he.1,h.so,hg,d3x0,bzero,d5x0]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hk,h.q.hi,d4x2,h.q.hc,h.bi,uv,ie,wax0,bone,h.cz,d5x1,d4x3,h.pay.pos,h.q.he.1,h.so,hg,d3x0,bzero,d4x1]
         ·linarith only[hk,h.q.hi,d4x2,h.q.hc,h.bi,uv,ie,wax0,bone,h.cz,d5x3,d4x3,h.pay.pos,h.q.he.1,h.so,hg,d3x0,bzero,d4x1]
         ·linarith only[hk,h.q.hi,d4x2,h.q.hc,h.bi,uv,ie,wax0,bone,h.cz,d5x3,d4x3,h.pay.pos,h.q.he.1,h.so,hg,d3x0,bzero,d4x1]
         ·linarith only[hk,h.q.hi,h.q.hc,h.bi,uv,ie,wax0,bone,h.cz,d5x1,d5x2,d4x3,h.pay.pos,h.q.he.1,h.so,hg,d3x0,bzero,d5x0]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hk,h.q.hi,h.q.hc,h.bi,uv,ie,wax0,bone,h.cz,d4x1,d5x1,d4x0,h.pay.pos,h.q.he.1,h.so,hg,d3x0,bzero,d4x2]
         ·linarith only[hk,h.q.hi,h.q.hc,h.bi,uv,ie,wax0,bone,h.cz,d4x1,d5x3,d4x0,h.pay.pos,h.q.he.1,h.so,hg,d3x0,bzero,d4x2]
         ·linarith only[hk,h.q.hi,h.q.hc,h.bi,uv,ie,wax0,bone,h.cz,d4x1,d5x3,d4x0,h.pay.pos,h.q.he.1,h.so,hg,d3x0,bzero,d4x2]
         ·linarith only[hk,h.q.hi,h.q.hc,h.bi,uv,ie,wax0,bone,h.cz,d4x1,d5x2,d4x0,h.pay.pos,h.q.he.1,h.so,hg,d3x0,bzero,d4x2]
      ·rcases nu with d3x0|d3x0
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hk,h.q.hi,d0x0,h.q.hc,h.bi,uv,ie,lmu3,bone,h.cz,d4x0,hX,d4x1,h.q.he.1,h.pay.pos,h.so,hg,d2x0,bzero,d5x1]
         ·linarith only[hk,h.q.hi,h.q.hc,h.bi,uv,ie,d4x0,bone,h.cz,d5x3,d5x2,d4x1,h.q.he.1,h.pay.pos,h.so,hg,d2x0,bzero,d5x1]
         ·linarith only[hk,h.q.hi,d5x2,h.q.hc,h.bi,uv,ie,d4x0,bone,h.cz,d5x3,d4x1,h.q.he.1,h.pay.pos,h.so,hg,d2x0,bzero,d5x1]
         ·linarith only[hk,h.q.hi,h.q.hc,h.bi,uv,ie,d4x0,bone,h.cz,d5x1,d5x2,d4x1,h.q.he.1,h.pay.pos,h.so,hg,d2x0,bzero,d5x0]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hk,h.q.hi,d0x0,h.q.hc,h.bi,uv,ie,d5x0,bone,h.cz,d5x1,d4x2,d4x3,h.q.he.1,h.pay.pos,h.so,hg,bzero,d4x1]
         ·linarith only[h.so,hk,h.q.ha,d3x0,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d5x3,d4x2,d4x3,wax0,h.pay.pos,av,hg,bzero,d4x1]
         ·linarith only[h.so,hk,h.q.ha,d5x2,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d5x3,d3x0,d4x3,wax0,h.pay.pos,av,hg,bzero,d4x1]
         ·linarith only[h.so,hk,h.q.ha,d3x0,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d5x1,d5x2,d4x3,wax0,h.pay.pos,av,hg,bzero,d5x0]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hk,h.q.hi,d0x0,d4x2,h.q.hc,h.bi,uv,ie,d5x0,bone,h.cz,d5x1,d4x3,h.q.he.1,h.pay.pos,h.so,hg,bzero,d4x1]
         ·linarith only[h.so,hk,h.q.ha,d4x2,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d5x3,d3x0,d4x3,wax0,h.pay.pos,av,hg,bzero,d4x1]
         ·linarith only[h.so,hk,h.q.ha,d4x2,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d5x3,d3x0,d4x3,wax0,h.pay.pos,av,hg,bzero,d4x1]
         ·linarith only[h.so,hk,h.q.ha,d3x0,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d5x1,d5x2,d4x3,wax0,h.pay.pos,av,hg,bzero,d5x0]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hk,h.q.hi,d0x0,h.q.hc,h.bi,uv,ie,d5x0,bone,h.cz,d4x1,d5x1,d4x0,h.q.he.1,h.pay.pos,h.so,hg,bzero,d4x2]
         ·linarith only[h.so,hk,h.q.ha,d3x0,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d4x1,d5x3,d4x0,wax0,h.pay.pos,av,hg,bzero,d4x2]
         ·linarith only[h.so,hk,h.q.ha,d3x0,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d4x1,d5x3,d4x0,wax0,h.pay.pos,av,hg,bzero,d4x2]
         ·linarith only[h.so,hk,h.q.ha,d3x0,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d4x1,d5x2,d4x0,wax0,h.pay.pos,av,hg,bzero,d4x2]
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[h.so,hk,h.q.hi,d0x0,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,h.cz,wax0,hX,d4x1,lmu3,d3x0,h.q.he.1,hg,bzero,d5x1]
         ·linarith only[h.so,hk,h.q.hi,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,h.cz,d5x3,d5x2,d4x1,wax0,d3x0,h.q.he.1,hg,bzero,d5x1]
         ·linarith only[h.so,hk,h.q.hi,d5x2,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,h.cz,d5x3,d4x1,wax0,d3x0,h.q.he.1,hg,bzero,d5x1]
         ·linarith only[h.so,hk,h.q.hi,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,h.cz,d5x1,d5x2,d4x1,wax0,d3x0,h.q.he.1,hg,bzero,d5x0]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[h.so,hk,h.q.hi,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,h.cz,d5x1,d4x2,d4x3,wax0,d3x0,h.q.he.1,hg,bzero,d4x1]
         ·linarith only[h.so,hk,h.q.hi,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,h.cz,d5x3,d4x2,d4x3,wax0,d3x0,h.q.he.1,hg,bzero,d4x1]
         ·linarith only[h.so,hk,h.q.hi,d5x2,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,h.cz,d5x3,d4x3,wax0,d3x0,h.q.he.1,hg,bzero,d4x1]
         ·linarith only[h.so,hk,h.q.hi,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,h.cz,d5x1,d5x2,d4x3,wax0,d3x0,h.q.he.1,hg,bzero,d5x0]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[h.so,hk,h.q.hi,d4x2,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,h.cz,d5x1,d4x3,wax0,d3x0,h.q.he.1,hg,bzero,d4x1]
         ·linarith only[h.so,hk,h.q.hi,d4x2,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,h.cz,d5x3,d4x3,wax0,d3x0,h.q.he.1,hg,bzero,d4x1]
         ·linarith only[h.so,hk,h.q.hi,d4x2,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,h.cz,d5x3,d4x3,wax0,d3x0,h.q.he.1,hg,bzero,d4x1]
         ·linarith only[h.so,hk,h.q.hi,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,h.cz,d5x1,d5x2,d4x3,wax0,d3x0,h.q.he.1,hg,bzero,d5x0]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[h.so,hk,h.q.hi,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,h.cz,d4x1,d5x1,d4x0,wax0,d3x0,h.q.he.1,hg,bzero,d4x2]
         ·linarith only[h.so,hk,h.q.hi,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,h.cz,d4x1,d5x3,d4x0,wax0,d3x0,h.q.he.1,hg,bzero,d4x2]
         ·linarith only[h.so,hk,h.q.hi,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,h.cz,d4x1,d5x3,d4x0,wax0,d3x0,h.q.he.1,hg,bzero,d4x2]
         ·linarith only[h.so,hk,h.q.hi,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,h.cz,d4x1,d5x2,d4x0,wax0,d3x0,h.q.he.1,hg,bzero,d4x2]
     ·rcases nu2 with d2x0|d2x0
      ·rcases nu with d3x0|d3x0
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[d5x0,d1x1,hg]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hi,h.q.hv.1,h.pay.pos,av,bone,h.cz,d5x1,d5x2,d4x1,wax0,d3x0,hg,hk,bzero,d5x0]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[d1x1,hg,d5x0]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hi,h.q.hv.1,h.pay.pos,av,bone,h.cz,d5x1,d5x2,d4x3,wax0,d3x0,hg,hk,bzero,d5x0]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[d1x1,hg,d5x0]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hi,h.q.hv.1,h.pay.pos,av,bone,h.cz,d5x1,d5x2,d4x3,wax0,d3x0,hg,hk,bzero,d5x0]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hi,h.q.hv.1,h.pay.pos,av,bone,h.cz,d4x1,d5x2,d4x0,wax0,d3x0,hg,hk,bzero,d4x2]
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[d5x0,d1x1,hg]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[h.q.hi,d3x0,h.q.hc,h.bi,uv,ie,wax0,bone,h.cz,d5x1,d5x2,d4x1,h.pay.pos,h.q.he.1,h.so,hg,hk,bzero,d5x0]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[d1x1,hg,d5x0]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[h.q.hi,d3x0,h.q.hc,h.bi,uv,ie,wax0,bone,h.cz,d5x1,d5x2,d4x3,h.pay.pos,h.q.he.1,h.so,hg,hk,bzero,d5x0]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[d1x1,hg,d5x0]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[h.q.hi,d3x0,h.q.hc,h.bi,uv,ie,wax0,bone,h.cz,d5x1,d5x2,d4x3,h.pay.pos,h.q.he.1,h.so,hg,hk,bzero,d5x0]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d5x0,d1x1,hg]
         ·linarith only[h.q.hi,d3x0,h.q.hc,h.bi,uv,ie,wax0,bone,h.cz,d4x1,d5x2,d4x0,h.pay.pos,h.q.he.1,h.so,hg,hk,bzero,d4x2]
      ·rcases nu with d3x0|d3x0
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[d5x0,d1x1,hg]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[h.q.hi,d2x0,h.q.hc,h.bi,uv,ie,d4x0,bone,h.cz,d5x1,d5x2,d4x1,h.q.he.1,h.pay.pos,h.so,hg,hk,bzero,d5x0]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[d1x1,hg,d5x0]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[h.so,h.q.ha,d3x0,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d5x1,d5x2,d4x3,wax0,h.pay.pos,av,hg,hk,bzero,d5x0]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[d1x1,hg,d5x0]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[h.so,h.q.ha,d3x0,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d5x1,d5x2,d4x3,wax0,h.pay.pos,av,hg,hk,bzero,d5x0]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d5x0,d1x1,hg]
         ·linarith only[h.so,h.q.ha,d3x0,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d4x1,d5x2,d4x0,wax0,h.pay.pos,av,hg,hk,bzero,d4x2]
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[d5x0,d1x1,hg]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[h.so,h.q.hi,hk,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,h.cz,d5x1,d5x2,d4x1,wax0,d3x0,h.q.he.1,hg,bzero,d5x0]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[d1x1,hg,d5x0]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[h.so,h.q.hi,hk,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,h.cz,d5x1,d5x2,d4x3,wax0,d3x0,h.q.he.1,hg,bzero,d5x0]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[d1x1,hg,d5x0]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[h.so,h.q.hi,hk,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,h.cz,d5x1,d5x2,d4x3,wax0,d3x0,h.q.he.1,hg,bzero,d5x0]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[h.so,h.q.hi,hk,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,h.cz,d4x1,d5x2,d4x0,wax0,d3x0,h.q.he.1,hg,bzero,d4x2]
   ·rcases nu3 with d0x0|d0x0
    ·rcases nu2 with d1x0|d1x0
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hi,h.q.hv.1,h.pay.pos,av,bone,h.cz,wax2,d4x1,d3x1,d3x0,hg,d1x0,bzero,wax1]
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hi,h.q.hv.1,h.pay.pos,av,bone,h.cz,wax2,d4x3,d3x1,d3x0,hg,d1x0,bzero,wax1]
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d4x2,h.q.hc,h.b0,h.q.hi,h.q.hv.1,h.pay.pos,av,bone,h.cz,d4x3,d3x1,d3x0,hg,d1x0,bzero,wax1]
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hi,h.q.hv.1,h.pay.pos,av,bone,h.cz,d4x1,d4x2,d3x1,d3x0,hg,d1x0,bzero,d4x0]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d0x0,h.q.hc,h.b0,h.q.hi,h.q.hv.1,h.pay.pos,av,bone,h.cz,wax2,d4x1,d3x3,d4x0,hg,bzero,wax1]
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d0x0,h.q.hc,h.b0,h.q.hi,h.q.hv.1,h.pay.pos,av,bone,h.cz,wax0,d4x3,d3x3,xmu3,d2x0,hg,bzero,wax1]
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d4x2,h.q.hc,h.b0,h.q.hi,h.q.hv.1,h.pay.pos,av,bone,h.cz,d4x3,d3x3,wax0,d2x0,hg,bzero,wax1]
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hi,h.q.hv.1,h.pay.pos,av,bone,h.cz,d4x1,d4x2,d3x3,wax0,d2x0,hg,bzero,d4x0]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d3x2,h.q.hc,h.b0,h.q.hi,h.q.hv.1,h.pay.pos,av,bone,h.cz,d0x0,d4x1,d3x3,d4x0,hg,bzero,wax1]
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d3x2,h.q.hc,h.b0,h.q.hi,h.q.hv.1,h.pay.pos,av,bone,h.cz,d4x3,d3x3,wax0,d2x0,hg,bzero,wax1]
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d3x2,h.q.hc,h.b0,h.q.hi,h.q.hv.1,h.pay.pos,av,bone,h.cz,d4x3,d3x3,wax0,d2x0,hg,bzero,wax1]
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hi,h.q.hv.1,h.pay.pos,av,bone,h.cz,d4x1,d4x2,d3x3,wax0,d2x0,hg,bzero,d4x0]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d0x0,h.q.hc,h.b0,h.q.hi,h.q.hv.1,h.pay.pos,av,bone,h.cz,d3x1,d4x1,d3x0,d4x0,hg,bzero,d3x2]
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hi,h.q.hv.1,h.pay.pos,av,bone,h.cz,d3x1,d4x3,d3x0,wax0,d2x0,hg,bzero,d3x2]
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hi,h.q.hv.1,h.pay.pos,av,bone,h.cz,d3x1,d4x3,d3x0,wax0,d2x0,hg,bzero,d3x2]
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hi,h.q.hv.1,h.pay.pos,av,bone,h.cz,d3x1,d4x2,d3x0,wax0,d2x0,hg,bzero,d3x2]
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,wax2,d4x1,d3x1,h.pay.pos,d3x0,av,hg,d1x0,bzero,wax1]
        ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,wax2,d4x3,d3x1,h.pay.pos,d3x0,av,hg,d1x0,bzero,wax1]
        ·linarith only[h.so,hk,h.q.ha,d4x2,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d4x3,d3x1,h.pay.pos,d3x0,av,hg,d1x0,bzero,wax1]
        ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d4x1,d4x2,d3x1,h.pay.pos,d3x0,av,hg,d1x0,bzero,d4x0]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.so,hk,h.q.ha,d0x0,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,wax2,d4x1,d3x3,h.pay.pos,d4x0,av,hg,bzero,wax1]
        ·linarith only[h.so,hk,h.q.he.1,d2x0,h.q.hc,h.bi,uv,ie,h.q.hi,bone,h.cz,wax0,d4x3,d3x3,h.pay.pos,xmu,hg,bzero,wax1]
        ·linarith only[h.so,hk,h.q.he.1,d2x0,d4x2,h.q.hc,h.bi,uv,ie,h.q.hi,bone,h.cz,d4x3,d3x3,h.pay.pos,wax0,hg,bzero,wax1]
        ·linarith only[h.so,hk,h.q.he.1,d2x0,h.q.hc,h.bi,uv,ie,h.q.hi,bone,h.cz,d4x1,d4x2,d3x3,h.pay.pos,wax0,hg,bzero,d4x0]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.so,hk,h.q.ha,d3x2,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d0x0,d4x1,d3x3,h.pay.pos,d4x0,av,hg,bzero,wax1]
        ·linarith only[h.so,hk,h.q.he.1,d2x0,d3x2,h.q.hc,h.bi,uv,ie,h.q.hi,bone,h.cz,d4x3,d3x3,h.pay.pos,wax0,hg,bzero,wax1]
        ·linarith only[h.so,hk,h.q.he.1,d2x0,d3x2,h.q.hc,h.bi,uv,ie,h.q.hi,bone,h.cz,d4x3,d3x3,h.pay.pos,wax0,hg,bzero,wax1]
        ·linarith only[h.so,hk,h.q.he.1,d2x0,h.q.hc,h.bi,uv,ie,h.q.hi,bone,h.cz,d4x1,d4x2,d3x3,h.pay.pos,wax0,hg,bzero,d4x0]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.so,hk,h.q.ha,d0x0,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d3x1,d4x1,d3x0,h.pay.pos,d4x0,av,hg,bzero,d3x2]
        ·linarith only[h.so,hk,h.q.he.1,d2x0,h.q.hc,h.bi,uv,ie,h.q.hi,bone,h.cz,d3x1,d4x3,d3x0,h.pay.pos,wax0,hg,bzero,d3x2]
        ·linarith only[h.so,hk,h.q.he.1,d2x0,h.q.hc,h.bi,uv,ie,h.q.hi,bone,h.cz,d3x1,d4x3,d3x0,h.pay.pos,wax0,hg,bzero,d3x2]
        ·linarith only[h.so,hk,h.q.he.1,d2x0,h.q.hc,h.bi,uv,ie,h.q.hi,bone,h.cz,d3x1,d4x2,d3x0,h.pay.pos,wax0,hg,bzero,d3x2]
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[hk,h.q.hi,d1x0,h.q.hc,h.bi,uv,ie,d3x0,bone,h.cz,wax2,d4x1,d3x1,h.pay.pos,h.so,hg,h.q.he.1,bzero,wax1]
        ·linarith only[hk,h.q.hi,d1x0,h.q.hc,h.bi,uv,ie,d3x0,bone,h.cz,wax2,d4x3,d3x1,h.pay.pos,h.so,hg,h.q.he.1,bzero,wax1]
        ·linarith only[hk,h.q.hi,d1x0,d4x2,h.q.hc,h.bi,uv,ie,d3x0,bone,h.cz,d4x3,d3x1,h.pay.pos,h.so,hg,h.q.he.1,bzero,wax1]
        ·linarith only[hk,h.q.hi,d1x0,h.q.hc,h.bi,uv,ie,d3x0,bone,h.cz,d4x1,d4x2,d3x1,h.pay.pos,h.so,hg,h.q.he.1,bzero,d4x0]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.so,hk,h.q.ha,d0x0,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,wax2,d4x1,d3x3,d4x0,h.pay.pos,av,hg,bzero,wax1]
        ·linarith only[h.so,hk,h.q.he.1,d1x0,h.q.hc,h.bi,uv,ie,h.q.hi,bone,h.cz,d3x0,d4x3,d3x3,xmu2,h.pay.pos,hg,bzero,wax1]
        ·linarith only[h.so,hk,h.q.he.1,d1x0,d4x2,h.q.hc,h.bi,uv,ie,h.q.hi,bone,h.cz,d4x3,d3x3,d3x0,h.pay.pos,hg,bzero,wax1]
        ·linarith only[h.so,hk,h.q.he.1,d1x0,h.q.hc,h.bi,uv,ie,h.q.hi,bone,h.cz,d4x1,d4x2,d3x3,d3x0,h.pay.pos,hg,bzero,d4x0]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.so,hk,h.q.ha,d3x2,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d0x0,d4x1,d3x3,d4x0,h.pay.pos,av,hg,bzero,wax1]
        ·linarith only[h.so,hk,h.q.ha,d3x2,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d4x3,d3x3,wax0,h.pay.pos,av,hg,d2x0,bzero,wax1]
        ·linarith only[h.so,hk,h.q.ha,d3x2,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d4x3,d3x3,wax0,h.pay.pos,av,hg,d2x0,bzero,wax1]
        ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d4x1,d4x2,d3x3,wax0,h.pay.pos,av,hg,d2x0,bzero,d4x0]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.so,hk,h.q.ha,d0x0,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d3x1,d4x1,d3x0,d4x0,h.pay.pos,av,hg,bzero,d3x2]
        ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d3x1,d4x3,d3x0,wax0,h.pay.pos,av,hg,d2x0,bzero,d3x2]
        ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d3x1,d4x3,d3x0,wax0,h.pay.pos,av,hg,d2x0,bzero,d3x2]
        ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d3x1,d4x2,d3x0,wax0,h.pay.pos,av,hg,d2x0,bzero,d3x2]
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[hk,h.q.hi,d1x0,h.q.hc,h.bi,uv,ie,d3x0,bone,h.cz,wax2,d4x1,d3x1,h.pay.pos,h.so,hg,h.q.he.1,bzero,wax1]
        ·linarith only[hk,h.q.hi,d1x0,h.q.hc,h.bi,uv,ie,d3x0,bone,h.cz,wax2,d4x3,d3x1,h.pay.pos,h.so,hg,h.q.he.1,bzero,wax1]
        ·linarith only[hk,h.q.hi,d1x0,d4x2,h.q.hc,h.bi,uv,ie,d3x0,bone,h.cz,d4x3,d3x1,h.pay.pos,h.so,hg,h.q.he.1,bzero,wax1]
        ·linarith only[hk,h.q.hi,d1x0,h.q.hc,h.bi,uv,ie,d3x0,bone,h.cz,d4x1,d4x2,d3x1,h.pay.pos,h.so,hg,h.q.he.1,bzero,d4x0]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.so,hk,h.q.ha,d0x0,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,wax2,d4x1,d3x3,h.pay.pos,av,hg,d4x0,bzero,wax1]
        ·linarith only[h.so,hk,h.q.he.1,d1x0,h.q.hc,h.bi,uv,ie,h.q.hi,bone,h.cz,wax0,d4x3,d3x3,h.pay.pos,d2x0,hg,xmu2,bzero,wax1]
        ·linarith only[h.so,hk,h.q.he.1,d4x2,h.q.hc,h.bi,uv,ie,h.q.hi,bone,h.cz,d4x3,d3x3,h.pay.pos,d2x0,hg,wax0,bzero,wax1]
        ·linarith only[h.so,hk,h.q.he.1,h.q.hc,h.bi,uv,ie,h.q.hi,bone,h.cz,d4x1,d4x2,d3x3,h.pay.pos,d2x0,hg,wax0,bzero,d4x0]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.so,hk,h.q.ha,d3x2,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d0x0,d4x1,d3x3,h.pay.pos,av,hg,d4x0,bzero,wax1]
        ·linarith only[h.so,hk,h.q.he.1,d3x2,h.q.hc,h.bi,uv,ie,h.q.hi,bone,h.cz,d4x3,d3x3,h.pay.pos,d2x0,hg,wax0,bzero,wax1]
        ·linarith only[h.so,hk,h.q.he.1,d3x2,h.q.hc,h.bi,uv,ie,h.q.hi,bone,h.cz,d4x3,d3x3,h.pay.pos,d2x0,hg,wax0,bzero,wax1]
        ·linarith only[h.so,hk,h.q.he.1,h.q.hc,h.bi,uv,ie,h.q.hi,bone,h.cz,d4x1,d4x2,d3x3,h.pay.pos,d2x0,hg,wax0,bzero,d4x0]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.so,hk,h.q.ha,d0x0,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d3x1,d4x1,d3x0,h.pay.pos,av,hg,d4x0,bzero,d3x2]
        ·linarith only[h.so,hk,h.q.he.1,h.q.hc,h.bi,uv,ie,h.q.hi,bone,h.cz,d3x1,d4x3,d3x0,h.pay.pos,d2x0,hg,wax0,bzero,d3x2]
        ·linarith only[h.so,hk,h.q.he.1,h.q.hc,h.bi,uv,ie,h.q.hi,bone,h.cz,d3x1,d4x3,d3x0,h.pay.pos,d2x0,hg,wax0,bzero,d3x2]
        ·linarith only[h.so,hk,h.q.he.1,h.q.hc,h.bi,uv,ie,h.q.hi,bone,h.cz,d3x1,d4x2,d3x0,h.pay.pos,d2x0,hg,wax0,bzero,d3x2]
    ·rcases nearDiv53 nuq3 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu2 with d2x0|d2x0
      ·rcases nearDiv53 nuq2 with d3x0|⟨d3x0,d3x1⟩
       ·rcases nu with d4x0|d4x0
        ·rcases eqn2 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·rcases eqn3 with ⟨d6x0,d6x1⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2⟩
          ·linarith only[hk,h.q.hi,d0x0,h.q.hc,h.bi,uv,ie,d6x0,bone,h.cz,wax2,d6x1,d5x1,h.q.he.1,h.so,hg,h.pay.pos,bzero,wax1]
          ·linarith only[h.so,hk,h.q.ha,d2x0,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,wax2,d6x3,d5x1,d5x0,av,hg,h.pay.pos,bzero,wax1]
          ·linarith only[h.so,hk,h.q.ha,d6x2,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d2x0,d6x3,d5x1,d5x0,av,hg,h.pay.pos,bzero,wax1]
          ·linarith only[h.so,hk,h.q.ha,d2x0,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d6x1,d6x2,d5x1,d5x0,av,hg,h.pay.pos,bzero,d6x0]
         ·rcases eqn3 with ⟨d6x0,d6x1⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2⟩
          ·linarith only[hk,h.q.hi,d0x0,h.q.hc,h.bi,uv,ie,d6x0,bone,h.cz,wax2,d6x1,d5x3,h.q.he.1,h.so,hg,h.pay.pos,bzero,wax1]
          ·linarith only[h.so,hk,h.q.he.1,d0x0,h.q.hc,h.bi,uv,ie,h.q.hi,bone,h.cz,d6x0,d6x3,d5x3,xmu3,hg,h.pay.pos,bzero,wax1]
          ·linarith only[h.so,hk,h.q.ha,d6x2,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d6x3,d5x3,wax0,d4x0,av,hg,h.pay.pos,bzero,wax1]
          ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d6x1,d6x2,d5x3,wax0,d4x0,av,hg,h.pay.pos,bzero,d6x0]
         ·rcases eqn3 with ⟨d6x0,d6x1⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2⟩
          ·linarith only[hk,h.q.hi,d0x0,d5x2,h.q.hc,h.bi,uv,ie,d6x0,bone,h.cz,d6x1,d5x3,h.q.he.1,h.so,hg,h.pay.pos,bzero,wax1]
          ·linarith only[h.so,hk,h.q.he.1,d0x0,d5x2,h.q.hc,h.bi,uv,ie,h.q.hi,bone,h.cz,d6x3,d5x3,d6x0,hg,h.pay.pos,bzero,wax1]
          ·linarith only[h.so,hk,h.q.ha,d5x2,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d6x3,d5x3,wax0,d4x0,av,hg,h.pay.pos,bzero,wax1]
          ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d6x1,d6x2,d5x3,wax0,d4x0,av,hg,h.pay.pos,bzero,d6x0]
         ·rcases eqn3 with ⟨d6x0,d6x1⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2⟩
          ·linarith only[hk,h.q.hi,d0x0,h.q.hc,h.bi,uv,ie,d6x0,bone,h.cz,d5x1,d6x1,d5x0,h.q.he.1,h.so,hg,h.pay.pos,bzero,d5x2]
          ·linarith only[h.so,hk,h.q.he.1,d0x0,h.q.hc,h.bi,uv,ie,h.q.hi,bone,h.cz,d5x1,d6x3,d5x0,d6x0,hg,h.pay.pos,bzero,d5x2]
          ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d5x1,d6x3,d5x0,wax0,d4x0,av,hg,h.pay.pos,bzero,d5x2]
          ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d5x1,d6x2,d5x0,wax0,d4x0,av,hg,h.pay.pos,bzero,d5x2]
        ·rcases eqn2 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·rcases eqn3 with ⟨d6x0,d6x1⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2⟩
          ·linarith only[hk,h.q.hi,d0x0,h.q.hc,h.bi,uv,ie,d6x0,bone,h.cz,wax2,d6x1,d5x1,h.pay.pos,h.q.he.1,h.so,hg,bzero,wax1]
          ·linarith only[h.so,hk,h.q.ha,d2x0,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,wax2,d6x3,d5x1,h.pay.pos,d5x0,av,hg,bzero,wax1]
          ·linarith only[h.so,hk,h.q.ha,d6x2,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d2x0,d6x3,d5x1,h.pay.pos,d5x0,av,hg,bzero,wax1]
          ·linarith only[h.so,hk,h.q.ha,d2x0,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d6x1,d6x2,d5x1,h.pay.pos,d5x0,av,hg,bzero,d6x0]
         ·rcases eqn3 with ⟨d6x0,d6x1⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2⟩
          ·linarith only[hk,h.q.hi,d0x0,h.q.hc,h.bi,uv,ie,d6x0,bone,h.cz,wax2,d6x1,d5x3,h.pay.pos,h.q.he.1,h.so,hg,bzero,wax1]
          ·linarith only[h.so,hk,h.q.he.1,d0x0,h.q.hc,h.bi,uv,ie,h.q.hi,bone,h.cz,wax0,d6x3,d5x3,h.pay.pos,xmu3,hg,d4x0,bzero,wax1]
          ·linarith only[h.so,hk,h.q.he.1,d6x2,h.q.hc,h.bi,uv,ie,h.q.hi,bone,h.cz,d6x3,d5x3,h.pay.pos,wax0,hg,d4x0,bzero,wax1]
          ·linarith only[h.so,hk,h.q.he.1,h.q.hc,h.bi,uv,ie,h.q.hi,bone,h.cz,d6x1,d6x2,d5x3,h.pay.pos,wax0,hg,d4x0,bzero,d6x0]
         ·rcases eqn3 with ⟨d6x0,d6x1⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2⟩
          ·linarith only[hk,h.q.hi,d0x0,d5x2,h.q.hc,h.bi,uv,ie,d6x0,bone,h.cz,d6x1,d5x3,h.pay.pos,h.q.he.1,h.so,hg,bzero,wax1]
          ·linarith only[h.so,hk,h.q.he.1,d5x2,h.q.hc,h.bi,uv,ie,h.q.hi,bone,h.cz,d6x3,d5x3,h.pay.pos,wax0,hg,d4x0,bzero,wax1]
          ·linarith only[h.so,hk,h.q.he.1,d5x2,h.q.hc,h.bi,uv,ie,h.q.hi,bone,h.cz,d6x3,d5x3,h.pay.pos,wax0,hg,d4x0,bzero,wax1]
          ·linarith only[h.so,hk,h.q.he.1,h.q.hc,h.bi,uv,ie,h.q.hi,bone,h.cz,d6x1,d6x2,d5x3,h.pay.pos,wax0,hg,d4x0,bzero,d6x0]
         ·rcases eqn3 with ⟨d6x0,d6x1⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2⟩
          ·linarith only[hk,h.q.hi,d0x0,h.q.hc,h.bi,uv,ie,d6x0,bone,h.cz,d5x1,d6x1,d5x0,h.pay.pos,h.q.he.1,h.so,hg,bzero,d5x2]
          ·linarith only[h.so,hk,h.q.he.1,h.q.hc,h.bi,uv,ie,h.q.hi,bone,h.cz,d5x1,d6x3,d5x0,h.pay.pos,wax0,hg,d4x0,bzero,d5x2]
          ·linarith only[h.so,hk,h.q.he.1,h.q.hc,h.bi,uv,ie,h.q.hi,bone,h.cz,d5x1,d6x3,d5x0,h.pay.pos,wax0,hg,d4x0,bzero,d5x2]
          ·linarith only[h.so,hk,h.q.he.1,h.q.hc,h.bi,uv,ie,h.q.hi,bone,h.cz,d5x1,d6x2,d5x0,h.pay.pos,wax0,hg,d4x0,bzero,d5x2]
       ·rcases nu with d4x0|d4x0
        ·rcases eqn2 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[d3x1,hg,d5x0]
         ·linarith only[d3x1,d5x0,hg]
         ·linarith only[d3x1,d5x0,hg]
         ·rcases eqn3 with ⟨d6x0,d6x1⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2⟩
          ·linarith only[h.q.he.1,hk,uv,h.q.hc,h.bi,h.pay.pos,ie,h.q.hi,bone,h.cz,d5x1,d6x1,d5x0,d0x0,h.so,hg,d6x0,bzero,d5x2]
          ·linarith only[h.q.he.1,h.q.hi,hk,uv,h.q.hc,h.bi,ie,d6x0,bone,h.cz,d5x1,d6x3,d5x0,d0x0,h.so,hg,h.pay.pos,bzero,d5x2]
          ·linarith only[h.so,hk,h.q.ha,h.q.he.1,h.q.hc,h.b0,wax0,h.q.hv.1,h.q.hi,bone,h.cz,d5x1,d6x3,d5x0,d4x0,av,hg,h.pay.pos,bzero,d5x2]
          ·linarith only[h.so,hk,h.q.ha,h.q.he.1,h.q.hc,h.b0,wax0,h.q.hv.1,h.q.hi,bone,h.cz,d5x1,d6x2,d5x0,d4x0,av,hg,h.pay.pos,bzero,d5x2]
        ·rcases eqn2 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[d3x1,hg,d5x0]
         ·linarith only[d3x1,d5x0,hg]
         ·linarith only[d3x1,hg,d5x0]
         ·rcases eqn3 with ⟨d6x0,d6x1⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2⟩
          ·linarith only[h.q.he.1,hk,h.pay.pos,h.q.hc,h.bi,uv,ie,h.q.hi,bone,h.cz,d5x1,d6x1,d5x0,d6x0,d0x0,h.so,hg,bzero,d5x2]
          ·linarith only[h.q.he.1,hk,h.pay.pos,h.q.hc,h.bi,uv,ie,h.q.hi,bone,h.cz,d5x1,d6x3,d5x0,wax0,h.so,hg,d4x0,bzero,d5x2]
          ·linarith only[h.q.he.1,hk,h.pay.pos,h.q.hc,h.bi,uv,ie,h.q.hi,bone,h.cz,d5x1,d6x3,d5x0,wax0,h.so,hg,d4x0,bzero,d5x2]
          ·linarith only[h.q.he.1,hk,h.pay.pos,h.q.hc,h.bi,uv,ie,h.q.hi,bone,h.cz,d5x1,d6x2,d5x0,wax0,h.so,hg,d4x0,bzero,d5x2]
      ·rcases nu with d3x0|d3x0
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hk,h.q.hi,h.q.hc,h.bi,uv,ie,d4x0,bone,h.cz,wax2,d5x1,d4x1,h.q.he.1,h.pay.pos,h.so,hg,d2x0,bzero,wax1]
         ·linarith only[hk,h.q.hi,h.q.hc,h.bi,uv,ie,d4x0,bone,h.cz,wax2,d5x3,d4x1,h.q.he.1,h.pay.pos,h.so,hg,d2x0,bzero,wax1]
         ·linarith only[hk,h.q.hi,d5x2,h.q.hc,h.bi,uv,ie,d4x0,bone,h.cz,d5x3,d4x1,h.q.he.1,h.pay.pos,h.so,hg,d2x0,bzero,wax1]
         ·linarith only[hk,h.q.hi,h.q.hc,h.bi,uv,ie,d4x0,bone,h.cz,d5x1,d5x2,d4x1,h.q.he.1,h.pay.pos,h.so,hg,d2x0,bzero,d5x0]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hk,h.q.hi,d0x0,h.q.hc,h.bi,uv,ie,d5x0,bone,h.cz,wax2,d5x1,d4x3,h.q.he.1,h.pay.pos,h.so,hg,bzero,wax1]
         ·linarith only[h.so,hk,h.q.he.1,d0x0,h.q.hc,h.bi,uv,ie,h.q.hi,bone,h.cz,d4x0,d5x3,d4x3,xmu3,h.pay.pos,hg,d2x0,bzero,wax1]
         ·linarith only[h.so,hk,h.q.he.1,d5x2,h.q.hc,h.bi,uv,ie,h.q.hi,bone,h.cz,d5x3,d4x3,d4x0,h.pay.pos,hg,d2x0,bzero,wax1]
         ·linarith only[h.so,hk,h.q.he.1,h.q.hc,h.bi,uv,ie,h.q.hi,bone,h.cz,d5x1,d5x2,d4x3,d4x0,h.pay.pos,hg,d2x0,bzero,d5x0]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hk,h.q.hi,d0x0,d4x2,h.q.hc,h.bi,uv,ie,d5x0,bone,h.cz,d5x1,d4x3,h.q.he.1,h.pay.pos,h.so,hg,bzero,wax1]
         ·linarith only[h.so,hk,h.q.he.1,d0x0,d4x2,h.q.hc,h.bi,uv,ie,h.q.hi,bone,h.cz,d5x3,d4x3,d5x0,h.pay.pos,hg,bzero,wax1]
         ·linarith only[h.so,hk,h.q.ha,d4x2,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d3x0,d5x3,d4x3,wax0,h.pay.pos,av,hg,bzero,wax1]
         ·linarith only[h.so,hk,h.q.ha,d3x0,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d5x1,d5x2,d4x3,wax0,h.pay.pos,av,hg,bzero,d5x0]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hk,h.q.hi,d0x0,h.q.hc,h.bi,uv,ie,d5x0,bone,h.cz,d4x1,d5x1,d4x0,h.q.he.1,h.pay.pos,h.so,hg,bzero,d4x2]
         ·linarith only[h.so,hk,h.q.he.1,d0x0,h.q.hc,h.bi,uv,ie,h.q.hi,bone,h.cz,d4x1,d5x3,d4x0,d5x0,h.pay.pos,hg,bzero,d4x2]
         ·linarith only[h.so,hk,h.q.ha,d3x0,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d4x1,d5x3,d4x0,wax0,h.pay.pos,av,hg,bzero,d4x2]
         ·linarith only[h.so,hk,h.q.ha,d3x0,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d4x1,d5x2,d4x0,wax0,h.pay.pos,av,hg,bzero,d4x2]
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[h.so,hk,h.q.hi,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,h.cz,wax2,d5x1,d4x1,d4x0,h.q.he.1,hg,d2x0,bzero,wax1]
         ·linarith only[h.so,hk,h.q.hi,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,h.cz,wax2,d5x3,d4x1,d4x0,h.q.he.1,hg,d2x0,bzero,wax1]
         ·linarith only[h.so,hk,h.q.hi,d5x2,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,h.cz,d5x3,d4x1,d4x0,h.q.he.1,hg,d2x0,bzero,wax1]
         ·linarith only[h.so,hk,h.q.hi,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,h.cz,d5x1,d5x2,d4x1,d4x0,h.q.he.1,hg,d2x0,bzero,d5x0]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[h.so,hk,h.q.hi,d0x0,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,h.cz,wax2,d5x1,d4x3,d5x0,h.q.he.1,hg,bzero,wax1]
         ·linarith only[h.so,hk,h.q.hi,d0x0,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,h.cz,wax0,d5x3,d4x3,xmu3,d3x0,h.q.he.1,hg,bzero,wax1]
         ·linarith only[h.so,hk,h.q.hi,d5x2,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,h.cz,d5x3,d4x3,wax0,d3x0,h.q.he.1,hg,bzero,wax1]
         ·linarith only[h.so,hk,h.q.hi,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,h.cz,d5x1,d5x2,d4x3,wax0,d3x0,h.q.he.1,hg,bzero,d5x0]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[h.so,hk,h.q.hi,d4x2,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,h.cz,d0x0,d5x1,d4x3,d5x0,h.q.he.1,hg,bzero,wax1]
         ·linarith only[h.so,hk,h.q.hi,d4x2,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,h.cz,d5x3,d4x3,wax0,d3x0,h.q.he.1,hg,bzero,wax1]
         ·linarith only[h.so,hk,h.q.hi,d4x2,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,h.cz,d5x3,d4x3,wax0,d3x0,h.q.he.1,hg,bzero,wax1]
         ·linarith only[h.so,hk,h.q.hi,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,h.cz,d5x1,d5x2,d4x3,wax0,d3x0,h.q.he.1,hg,bzero,d5x0]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[h.so,hk,h.q.hi,d0x0,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,h.cz,d4x1,d5x1,d4x0,d5x0,h.q.he.1,hg,bzero,d4x2]
         ·linarith only[h.so,hk,h.q.hi,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,h.cz,d4x1,d5x3,d4x0,wax0,d3x0,h.q.he.1,hg,bzero,d4x2]
         ·linarith only[h.so,hk,h.q.hi,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,h.cz,d4x1,d5x3,d4x0,wax0,d3x0,h.q.he.1,hg,bzero,d4x2]
         ·linarith only[h.so,hk,h.q.hi,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,h.cz,d4x1,d5x2,d4x0,wax0,d3x0,h.q.he.1,hg,bzero,d4x2]
     ·rcases nu2 with d2x0|d2x0
      ·rcases nu with d3x0|d3x0
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[d1x1,hg,d5x0]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[h.q.he.1,h.so,h.q.ha,d2x0,h.q.hc,h.b0,h.q.hi,h.q.hv.1,h.pay.pos,av,bone,h.cz,d5x1,d5x2,d4x1,d4x0,hg,hk,bzero,d5x0]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[d1x1,hg,d5x0]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hi,h.q.hv.1,h.pay.pos,av,bone,h.cz,d5x1,d5x2,d4x3,wax0,d3x0,hg,hk,bzero,d5x0]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[d1x1,hg,d5x0]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hi,h.q.hv.1,h.pay.pos,av,bone,h.cz,d5x1,d5x2,d4x3,wax0,d3x0,hg,hk,bzero,d5x0]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hi,h.q.hv.1,h.pay.pos,av,bone,h.cz,d4x1,d5x2,d4x0,wax0,d3x0,hg,hk,bzero,d4x2]
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[d1x1,hg,d5x0]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[h.so,h.q.ha,d2x0,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d5x1,d5x2,d4x1,h.pay.pos,d4x0,av,hg,hk,bzero,d5x0]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[d1x1,hg,d5x0]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[h.so,h.q.he.1,d3x0,h.q.hc,h.bi,uv,ie,h.q.hi,bone,h.cz,d5x1,d5x2,d4x3,h.pay.pos,wax0,hg,hk,bzero,d5x0]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[d1x1,hg,d5x0]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[h.so,h.q.he.1,d3x0,h.q.hc,h.bi,uv,ie,h.q.hi,bone,h.cz,d5x1,d5x2,d4x3,h.pay.pos,wax0,hg,hk,bzero,d5x0]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d5x0,d1x1,hg]
         ·linarith only[h.so,h.q.he.1,d3x0,h.q.hc,h.bi,uv,ie,h.q.hi,bone,h.cz,d4x1,d5x2,d4x0,h.pay.pos,wax0,hg,hk,bzero,d4x2]
      ·rcases nu with d3x0|d3x0
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[d1x1,hg,d5x0]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[h.q.hi,d2x0,h.q.hc,h.bi,uv,ie,d4x0,bone,h.cz,d5x1,d5x2,d4x1,h.q.he.1,h.pay.pos,h.so,hg,hk,bzero,d5x0]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[d1x1,hg,d5x0]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[h.so,h.q.he.1,d2x0,h.q.hc,h.bi,uv,ie,h.q.hi,bone,h.cz,d5x1,d5x2,d4x3,d4x0,h.pay.pos,hg,hk,bzero,d5x0]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[d1x1,hg,d5x0]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[h.so,h.q.ha,d3x0,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d5x1,d5x2,d4x3,wax0,h.pay.pos,av,hg,hk,bzero,d5x0]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d5x0,d1x1,hg]
         ·linarith only[h.so,h.q.ha,d3x0,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d4x1,d5x2,d4x0,wax0,h.pay.pos,av,hg,hk,bzero,d4x2]
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[h.so,h.q.hi,hk,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,h.cz,d5x1,d5x2,d4x1,d4x0,h.q.he.1,hg,d2x0,bzero,d5x0]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[d1x1,hg,d5x0]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[h.so,h.q.hi,hk,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,h.cz,d5x1,d5x2,d4x3,wax0,d3x0,h.q.he.1,hg,bzero,d5x0]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[d1x1,hg,d5x0]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[h.so,h.q.hi,hk,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,h.cz,d5x1,d5x2,d4x3,wax0,d3x0,h.q.he.1,hg,bzero,d5x0]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[h.so,h.q.hi,hk,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,h.cz,d4x1,d5x2,d4x0,wax0,d3x0,h.q.he.1,hg,bzero,d4x2]
   ·rcases nu3 with d0x0|d0x0
    ·rcases nu2 with d1x0|d1x0
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,wax2,h.q.hc,h.b0,h.q.hi,h.q.hv.1,h.pay.pos,av,bone,h.cz,d4x1,wax1,d3x1,d3x0,hg,d1x0,bzero]
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,wax2,h.q.hc,h.b0,h.q.hi,h.q.hv.1,h.pay.pos,av,bone,h.cz,d4x3,wax1,d3x1,d3x0,hg,d1x0,bzero]
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,wax2,h.q.hc,h.b0,h.q.hi,h.q.hv.1,h.pay.pos,av,bone,h.cz,d4x3,wax1,d3x1,d3x0,hg,d1x0,bzero]
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hi,h.q.hv.1,h.pay.pos,av,bone,h.cz,d4x1,d4x2,d4x0,d3x1,d3x0,hg,d1x0,bzero]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,wax2,h.q.hc,h.b0,h.q.hi,h.q.hv.1,h.pay.pos,av,bone,h.cz,d4x1,d0x0,wax1,d3x3,d4x0,hg,bzero]
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,wax2,h.q.hc,h.b0,h.q.hi,h.q.hv.1,h.pay.pos,av,bone,h.cz,d4x3,wax1,d3x3,d3x0,hg,d1x0,bzero]
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,wax2,h.q.hc,h.b0,h.q.hi,h.q.hv.1,h.pay.pos,av,bone,h.cz,d4x3,wax1,d3x3,d3x0,hg,d1x0,bzero]
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hi,h.q.hv.1,h.pay.pos,av,bone,h.cz,d4x1,d4x2,d4x0,d3x3,d3x0,hg,d1x0,bzero]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,wax2,h.q.hc,h.b0,h.q.hi,h.q.hv.1,h.pay.pos,av,bone,h.cz,d4x1,d0x0,wax1,d3x3,d4x0,hg,bzero]
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,wax2,h.q.hc,h.b0,h.q.hi,h.q.hv.1,h.pay.pos,av,bone,h.cz,d4x3,d0x0,wax1,d3x3,d4x0,hg,bzero]
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,wax0,h.q.hc,h.b0,h.q.hi,h.q.hv.1,h.pay.pos,av,bone,h.cz,d4x3,d0x0,xmu3,d3x3,lmu3,d2x0,hg,bzero]
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hi,h.q.hv.1,h.pay.pos,av,bone,h.cz,d4x1,d4x2,d4x0,d3x3,wax0,d2x0,hg,bzero]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d0x0,h.q.hc,h.b0,h.q.hi,h.q.hv.1,h.pay.pos,av,bone,h.cz,d3x1,d4x1,d3x2,d3x0,d4x0,hg,bzero]
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d0x0,h.q.hc,h.b0,h.q.hi,h.q.hv.1,h.pay.pos,av,bone,h.cz,d3x1,d4x3,d3x2,d3x0,d4x0,hg,bzero]
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hi,h.q.hv.1,h.pay.pos,av,bone,h.cz,d3x1,d4x3,d3x2,d3x0,wax0,d2x0,hg,bzero]
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hi,h.q.hv.1,h.pay.pos,av,bone,h.cz,d3x1,d4x2,d3x2,d3x0,wax0,d2x0,hg,bzero]
      ·rcases nearDiv53 nuq3 with d3x0|⟨d3x0,d3x1⟩
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[h.so,hk,h.q.ha,wax2,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d5x1,wax1,d4x1,h.pay.pos,d4x0,av,hg,d1x0,bzero]
         ·linarith only[h.so,hk,h.q.ha,wax2,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d5x3,wax1,d4x1,h.pay.pos,d4x0,av,hg,d1x0,bzero]
         ·linarith only[h.so,hk,h.q.ha,wax2,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d5x3,wax1,d4x1,h.pay.pos,d4x0,av,hg,d1x0,bzero]
         ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d5x1,d5x2,d5x0,d4x1,h.pay.pos,d4x0,av,hg,d1x0,bzero]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[h.so,hk,h.q.ha,wax2,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d5x1,d0x0,wax1,d4x3,h.pay.pos,d5x0,av,hg,bzero]
         ·linarith only[h.so,hk,h.q.ha,wax2,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d5x3,wax1,d4x3,h.pay.pos,d4x0,av,hg,d1x0,bzero]
         ·linarith only[h.so,hk,h.q.ha,wax2,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d5x3,wax1,d4x3,h.pay.pos,d4x0,av,hg,d1x0,bzero]
         ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d5x1,d5x2,d5x0,d4x3,h.pay.pos,d4x0,av,hg,d1x0,bzero]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[h.so,hk,h.q.ha,wax2,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d5x1,d0x0,wax1,d4x3,h.pay.pos,d5x0,av,hg,bzero]
         ·linarith only[h.so,hk,h.q.ha,wax2,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d5x3,d0x0,wax1,d4x3,h.pay.pos,d5x0,av,hg,bzero]
         ·linarith only[h.so,hk,h.q.ha,d3x0,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d5x3,d0x0,xmu3,d4x3,h.pay.pos,lmu3,av,hg,bzero]
         ·linarith only[h.so,hk,h.q.ha,d0x0,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d5x1,d5x2,d5x0,d4x3,h.pay.pos,d3x0,av,cm,bzero]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[h.so,hk,h.q.ha,d0x0,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d4x1,d5x1,d4x2,d4x0,h.pay.pos,d5x0,av,hg,bzero]
         ·linarith only[h.so,hk,h.q.ha,d0x0,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d4x1,d5x3,d4x2,d4x0,h.pay.pos,d5x0,av,hg,bzero]
         ·linarith only[h.so,hk,h.q.ha,d0x0,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d4x1,d5x3,d4x2,d4x0,h.pay.pos,d3x0,av,cm,bzero]
         ·linarith only[h.so,hk,h.q.ha,d0x0,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d4x1,d5x2,d4x2,d4x0,h.pay.pos,d3x0,av,cm,bzero]
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[d3x1,d5x0,hg]
         ·linarith only[d3x1,d5x0,hg]
         ·linarith only[d3x1,d5x0,hg]
         ·linarith only[h.so,hk,h.q.ha,h.q.hv.1,h.q.hc,h.b0,h.q.he.1,d4x0,h.q.hi,bone,h.cz,d5x1,d5x2,d5x0,d4x1,h.pay.pos,av,hg,d1x0,bzero]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[d3x1,d5x0,hg]
         ·linarith only[d3x1,d5x0,hg]
         ·linarith only[d3x1,d5x0,hg]
         ·linarith only[h.so,hk,h.q.ha,h.q.he.1,h.q.hc,h.b0,d4x0,h.q.hv.1,h.q.hi,bone,h.cz,d5x1,d5x2,d5x0,d4x3,h.pay.pos,av,hg,d1x0,bzero]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[d3x1,d5x0,hg]
         ·linarith only[d3x1,d5x0,hg]
         ·linarith only[d3x1,d5x0,hg]
         ·linarith only[h.so,hk,h.q.ha,av,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d5x1,d5x2,d5x0,d4x3,h.pay.pos,d4x0,hg,d1x0,bzero]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[d3x1,d5x0,hg]
         ·linarith only[d3x1,d5x0,hg]
         ·linarith only[d3x1,d5x0,hg]
         ·linarith only[h.so,wax0,h.q.he.1,hk,h.q.hc,h.bi,uv,ie,h.q.hi,bone,h.cz,d4x1,d5x2,d4x2,d4x0,h.pay.pos,d2x0,hg,bzero]
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[hk,h.q.hi,d1x0,wax2,h.q.hc,h.bi,uv,ie,d3x0,bone,h.cz,d4x1,wax1,d3x1,h.pay.pos,h.so,hg,h.q.he.1,bzero]
        ·linarith only[hk,h.q.hi,d1x0,wax2,h.q.hc,h.bi,uv,ie,d3x0,bone,h.cz,d4x3,wax1,d3x1,h.pay.pos,h.so,hg,h.q.he.1,bzero]
        ·linarith only[hk,h.q.hi,d1x0,wax2,h.q.hc,h.bi,uv,ie,d3x0,bone,h.cz,d4x3,wax1,d3x1,h.pay.pos,h.so,hg,h.q.he.1,bzero]
        ·linarith only[hk,h.q.hi,d1x0,h.q.hc,h.bi,uv,ie,d3x0,bone,h.cz,d4x1,d4x2,d4x0,d3x1,h.pay.pos,h.so,hg,h.q.he.1,bzero]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.so,hk,h.q.ha,wax2,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d4x1,d0x0,wax1,d3x3,d4x0,h.pay.pos,av,hg,bzero]
        ·linarith only[h.so,hk,h.q.he.1,d1x0,wax2,h.q.hc,h.bi,uv,ie,h.q.hi,bone,h.cz,d4x3,wax1,d3x3,d3x0,h.pay.pos,hg,bzero]
        ·linarith only[h.so,hk,h.q.he.1,d1x0,wax2,h.q.hc,h.bi,uv,ie,h.q.hi,bone,h.cz,d4x3,wax1,d3x3,d3x0,h.pay.pos,hg,bzero]
        ·linarith only[h.so,hk,h.q.he.1,d1x0,h.q.hc,h.bi,uv,ie,h.q.hi,bone,h.cz,d4x1,d4x2,d4x0,d3x3,d3x0,h.pay.pos,hg,bzero]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.so,hk,h.q.ha,wax2,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d4x1,d0x0,wax1,d3x3,d4x0,h.pay.pos,av,hg,bzero]
        ·linarith only[h.so,hk,h.q.ha,wax2,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d4x3,d0x0,wax1,d3x3,d4x0,h.pay.pos,av,hg,bzero]
        ·linarith only[h.so,hk,h.q.ha,wax0,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d4x3,d0x0,xmu3,d3x3,lmu3,h.pay.pos,av,hg,d2x0,bzero]
        ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d4x1,d4x2,d4x0,d3x3,wax0,h.pay.pos,av,hg,d2x0,bzero]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.so,hk,h.q.ha,d0x0,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d3x1,d4x1,d3x2,d3x0,d4x0,h.pay.pos,av,hg,bzero]
        ·linarith only[h.so,hk,h.q.ha,d0x0,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d3x1,d4x3,d3x2,d3x0,d4x0,h.pay.pos,av,hg,bzero]
        ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d3x1,d4x3,d3x2,d3x0,wax0,h.pay.pos,av,hg,d2x0,bzero]
        ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d3x1,d4x2,d3x2,d3x0,wax0,h.pay.pos,av,hg,d2x0,bzero]
      ·rcases nearDiv53 nuq3 with d3x0|⟨d3x0,d3x1⟩
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hk,h.q.hi,d1x0,wax2,h.q.hc,h.bi,uv,ie,d4x0,bone,h.cz,d5x1,wax1,d4x1,h.pay.pos,h.so,hg,h.q.he.1,bzero]
         ·linarith only[hk,h.q.hi,d1x0,wax2,h.q.hc,h.bi,uv,ie,d4x0,bone,h.cz,d5x3,wax1,d4x1,h.pay.pos,h.so,hg,h.q.he.1,bzero]
         ·linarith only[hk,h.q.hi,d1x0,wax2,h.q.hc,h.bi,uv,ie,d4x0,bone,h.cz,d5x3,wax1,d4x1,h.pay.pos,h.so,hg,h.q.he.1,bzero]
         ·linarith only[hk,h.q.hi,d1x0,h.q.hc,h.bi,uv,ie,d4x0,bone,h.cz,d5x1,d5x2,d5x0,d4x1,h.pay.pos,h.so,hg,h.q.he.1,bzero]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[h.so,hk,h.q.ha,wax2,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d5x1,d0x0,wax1,d4x3,h.pay.pos,av,hg,d5x0,bzero]
         ·linarith only[h.so,hk,h.q.he.1,d1x0,wax2,h.q.hc,h.bi,uv,ie,h.q.hi,bone,h.cz,d5x3,wax1,d4x3,h.pay.pos,hg,d4x0,bzero]
         ·linarith only[h.so,hk,h.q.he.1,d1x0,wax2,h.q.hc,h.bi,uv,ie,h.q.hi,bone,h.cz,d5x3,wax1,d4x3,h.pay.pos,hg,d4x0,bzero]
         ·linarith only[h.so,hk,h.q.he.1,d1x0,h.q.hc,h.bi,uv,ie,h.q.hi,bone,h.cz,d5x1,d5x2,d5x0,d4x3,h.pay.pos,hg,d4x0,bzero]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[h.so,hk,h.q.ha,wax2,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d5x1,d0x0,wax1,d4x3,h.pay.pos,av,hg,d5x0,bzero]
         ·linarith only[h.so,hk,h.q.ha,wax2,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d5x3,d0x0,wax1,d4x3,h.pay.pos,av,hg,d5x0,bzero]
         ·linarith only[h.so,hk,h.q.ha,d3x0,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d5x3,d0x0,xmu3,d4x3,h.pay.pos,av,hg,lmu3,bzero]
         ·linarith only[h.so,hk,h.q.ha,d0x0,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d5x1,d5x2,d5x0,d4x3,h.pay.pos,av,cm,d3x0,bzero]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[h.so,hk,h.q.ha,d0x0,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d4x1,d5x1,d4x2,d4x0,h.pay.pos,av,hg,d5x0,bzero]
         ·linarith only[h.so,hk,h.q.ha,d0x0,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d4x1,d5x3,d4x2,d4x0,h.pay.pos,av,hg,d5x0,bzero]
         ·linarith only[h.so,hk,h.q.ha,d0x0,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d4x1,d5x3,d4x2,d4x0,h.pay.pos,av,cm,d3x0,bzero]
         ·linarith only[h.so,hk,h.q.ha,d0x0,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d4x1,d5x2,d4x2,d4x0,h.pay.pos,av,cm,d3x0,bzero]
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[d3x1,d5x0,hg]
         ·linarith only[d3x1,d5x0,hg]
         ·linarith only[d3x1,d5x0,hg]
         ·linarith only[h.q.he.1,hk,h.pay.pos,h.q.hc,h.bi,uv,ie,h.q.hi,bone,h.cz,d5x1,d5x2,d5x0,d4x1,d4x0,h.so,hg,d1x0,bzero]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[d3x1,d5x0,hg]
         ·linarith only[d3x1,d5x0,hg]
         ·linarith only[d3x1,d5x0,hg]
         ·linarith only[h.q.he.1,hk,h.pay.pos,h.q.hc,h.bi,uv,ie,h.q.hi,bone,h.cz,d5x1,d5x2,d5x0,d4x3,d4x0,h.so,hg,d1x0,bzero]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[d3x1,d5x0,hg]
         ·linarith only[d3x1,d5x0,hg]
         ·linarith only[d3x1,d5x0,hg]
         ·linarith only[h.so,wax0,h.q.he.1,hk,h.q.hc,h.bi,uv,ie,h.q.hi,bone,h.cz,d5x1,d5x2,d5x0,d4x3,h.pay.pos,d2x0,hg,bzero]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[d3x1,d5x0,hg]
         ·linarith only[d3x1,d5x0,hg]
         ·linarith only[d3x1,d5x0,hg]
         ·linarith only[h.so,wax0,h.q.he.1,hk,h.q.hc,h.bi,uv,ie,h.q.hi,bone,h.cz,d4x1,d5x2,d4x2,d4x0,h.pay.pos,d2x0,hg,bzero]
    ·rcases nearDiv53 nuq3 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu2 with d2x0|d2x0
      ·rcases nearDiv53 nuq2 with d3x0|⟨d3x0,d3x1⟩
       ·rcases nu with d4x0|d4x0
        ·rcases eqn2 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·rcases eqn3 with ⟨d6x0,d6x1⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2⟩
          ·linarith only[hk,h.q.hi,d0x0,wax2,h.q.hc,h.bi,uv,ie,d6x0,bone,h.cz,d6x1,wax1,d5x1,h.q.he.1,h.so,hg,h.pay.pos,bzero]
          ·linarith only[h.so,hk,h.q.ha,wax2,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d6x3,d2x0,wax1,d5x1,d5x0,av,hg,h.pay.pos,bzero]
          ·linarith only[h.so,hk,h.q.ha,wax2,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d6x3,d2x0,wax1,d5x1,d5x0,av,hg,h.pay.pos,bzero]
          ·linarith only[h.so,hk,h.q.ha,d2x0,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d6x1,d6x2,d6x0,d5x1,d5x0,av,hg,h.pay.pos,bzero]
         ·rcases eqn3 with ⟨d6x0,d6x1⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2⟩
          ·linarith only[hk,h.q.hi,d0x0,wax2,h.q.hc,h.bi,uv,ie,d6x0,bone,h.cz,d6x1,wax1,d5x3,h.q.he.1,h.so,hg,h.pay.pos,bzero]
          ·linarith only[h.so,hk,h.q.he.1,d0x0,wax2,h.q.hc,h.bi,uv,ie,h.q.hi,bone,h.cz,d6x3,wax1,d5x3,d6x0,hg,h.pay.pos,bzero]
          ·linarith only[h.so,hk,h.q.ha,wax2,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d6x3,d2x0,wax1,d5x3,d5x0,av,hg,h.pay.pos,bzero]
          ·linarith only[h.so,hk,h.q.ha,d2x0,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d6x1,d6x2,d6x0,d5x3,d5x0,av,hg,h.pay.pos,bzero]
         ·rcases eqn3 with ⟨d6x0,d6x1⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2⟩
          ·linarith only[hk,h.q.hi,d0x0,wax2,h.q.hc,h.bi,uv,ie,d6x0,bone,h.cz,d6x1,wax1,d5x3,h.q.he.1,h.so,hg,h.pay.pos,bzero]
          ·linarith only[h.so,hk,h.q.he.1,d0x0,wax2,h.q.hc,h.bi,uv,ie,h.q.hi,bone,h.cz,d6x3,wax1,d5x3,d6x0,hg,h.pay.pos,bzero]
          ·linarith only[h.so,hk,h.q.ha,wax0,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d6x3,d2x0,xmu2,d5x3,lmu2,d4x0,av,hg,h.pay.pos,bzero]
          ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d6x1,d6x2,d6x0,d5x3,wax0,d4x0,av,hg,h.pay.pos,bzero]
         ·rcases eqn3 with ⟨d6x0,d6x1⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2⟩
          ·linarith only[hk,h.q.hi,d0x0,h.q.hc,h.bi,uv,ie,d6x0,bone,h.cz,d5x1,d6x1,d5x2,d5x0,h.q.he.1,h.so,hg,h.pay.pos,bzero]
          ·linarith only[h.so,hk,h.q.he.1,d0x0,h.q.hc,h.bi,uv,ie,h.q.hi,bone,h.cz,d5x1,d6x3,d5x2,d5x0,d6x0,hg,h.pay.pos,bzero]
          ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d5x1,d6x3,d5x2,d5x0,wax0,d4x0,av,hg,h.pay.pos,bzero]
          ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d5x1,d6x2,d5x2,d5x0,wax0,d4x0,av,hg,h.pay.pos,bzero]
        ·rcases eqn2 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·rcases eqn3 with ⟨d6x0,d6x1⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2⟩
          ·linarith only[hk,h.q.hi,d0x0,wax2,h.q.hc,h.bi,uv,ie,d6x0,bone,h.cz,d6x1,wax1,d5x1,h.pay.pos,h.q.he.1,h.so,hg,bzero]
          ·linarith only[h.so,hk,h.q.ha,wax2,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d6x3,d2x0,wax1,d5x1,h.pay.pos,d5x0,av,hg,bzero]
          ·linarith only[h.so,hk,h.q.ha,wax2,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d6x3,d2x0,wax1,d5x1,h.pay.pos,d5x0,av,hg,bzero]
          ·linarith only[h.so,hk,h.q.ha,d2x0,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d6x1,d6x2,d6x0,d5x1,h.pay.pos,d5x0,av,hg,bzero]
         ·rcases eqn3 with ⟨d6x0,d6x1⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2⟩
          ·linarith only[hk,h.q.hi,d0x0,wax2,h.q.hc,h.bi,uv,ie,d6x0,bone,h.cz,d6x1,wax1,d5x3,h.pay.pos,h.q.he.1,h.so,hg,bzero]
          ·linarith only[h.so,hk,h.q.he.1,d0x0,wax2,h.q.hc,h.bi,uv,ie,h.q.hi,bone,h.cz,d6x3,wax1,d5x3,h.pay.pos,d6x0,hg,bzero]
          ·linarith only[h.so,hk,h.q.ha,wax2,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d6x3,d2x0,wax1,d5x3,h.pay.pos,d5x0,av,hg,bzero]
          ·linarith only[h.so,hk,h.q.ha,d2x0,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d6x1,d6x2,d6x0,d5x3,h.pay.pos,d5x0,av,hg,bzero]
         ·rcases eqn3 with ⟨d6x0,d6x1⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2⟩
          ·linarith only[hk,h.q.hi,d0x0,wax2,h.q.hc,h.bi,uv,ie,d6x0,bone,h.cz,d6x1,wax1,d5x3,h.pay.pos,h.q.he.1,h.so,hg,bzero]
          ·linarith only[h.so,hk,h.q.he.1,d0x0,wax2,h.q.hc,h.bi,uv,ie,h.q.hi,bone,h.cz,d6x3,wax1,d5x3,h.pay.pos,d6x0,hg,bzero]
          ·linarith only[h.so,hk,h.q.ha,d3x0,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d6x3,d2x0,xmu2,d5x3,h.pay.pos,lmu2,av,hg,bzero]
          ·linarith only[h.so,hk,h.q.ha,d2x0,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d6x1,d6x2,d6x0,d5x3,h.pay.pos,d3x0,av,cm,bzero]
         ·rcases eqn3 with ⟨d6x0,d6x1⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2⟩
          ·linarith only[hk,h.q.hi,d0x0,h.q.hc,h.bi,uv,ie,d6x0,bone,h.cz,d5x1,d6x1,d5x2,d5x0,h.pay.pos,h.q.he.1,h.so,hg,bzero]
          ·linarith only[h.so,hk,h.q.he.1,d0x0,h.q.hc,h.bi,uv,ie,h.q.hi,bone,h.cz,d5x1,d6x3,d5x2,d5x0,h.pay.pos,d6x0,hg,bzero]
          ·linarith only[h.so,hk,h.q.ha,d2x0,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d5x1,d6x3,d5x2,d5x0,h.pay.pos,d3x0,av,cm,bzero]
          ·linarith only[h.so,hk,h.q.ha,d2x0,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d5x1,d6x2,d5x2,d5x0,h.pay.pos,d3x0,av,cm,bzero]
       ·rcases nu with d4x0|d4x0
        ·rcases eqn2 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[d3x1,hg,d5x0]
         ·linarith only[d3x1,d5x0,hg]
         ·linarith only[d3x1,hg,d5x0]
         ·rcases eqn3 with ⟨d6x0,d6x1⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2⟩
          ·linarith only[h.q.he.1,hk,h.so,h.q.hc,h.bi,uv,ie,h.q.hi,bone,h.cz,d5x1,d6x1,d5x2,d5x0,d0x0,h.pay.pos,hg,d6x0,bzero]
          ·linarith only[h.q.hi,hk,h.so,h.q.hc,h.bi,uv,ie,d6x0,bone,h.cz,d5x1,d6x3,d5x2,d5x0,d0x0,h.q.he.1,hg,h.pay.pos,bzero]
          ·linarith only[h.so,hk,h.q.ha,av,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d5x1,d6x3,d5x2,d5x0,d4x0,wax0,hg,h.pay.pos,bzero]
          ·linarith only[h.so,hk,h.q.ha,av,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d5x1,d6x2,d5x2,d5x0,d4x0,wax0,hg,h.pay.pos,bzero]
        ·rcases eqn2 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[d3x1,hg,d5x0]
         ·linarith only[d3x1,d5x0,hg]
         ·linarith only[d3x1,hg,d5x0]
         ·rcases eqn3 with ⟨d6x0,d6x1⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2⟩
          ·linarith only[h.q.he.1,hk,h.pay.pos,h.q.hc,h.bi,uv,ie,h.q.hi,bone,h.cz,d5x1,d6x1,d5x2,d5x0,d6x0,d0x0,h.so,hg,bzero]
          ·linarith only[h.q.he.1,hk,h.pay.pos,h.q.hc,h.bi,uv,ie,h.q.hi,bone,h.cz,d5x1,d6x3,d5x2,d5x0,d6x0,d0x0,h.so,hg,bzero]
          ·linarith only[h.so,wax0,h.q.he.1,hk,h.q.hc,h.bi,uv,ie,h.q.hi,bone,h.cz,d5x1,d6x3,d5x2,d5x0,h.pay.pos,hg,d4x0,bzero]
          ·linarith only[h.so,wax0,h.q.he.1,hk,h.q.hc,h.bi,uv,ie,h.q.hi,bone,h.cz,d5x1,d6x2,d5x2,d5x0,h.pay.pos,hg,d4x0,bzero]
      ·rcases nu with d3x0|d3x0
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hk,h.q.hi,wax2,h.q.hc,h.bi,uv,ie,d4x0,bone,h.cz,d5x1,wax1,d4x1,h.q.he.1,h.pay.pos,h.so,hg,d2x0,bzero]
         ·linarith only[hk,h.q.hi,wax2,h.q.hc,h.bi,uv,ie,d4x0,bone,h.cz,d5x3,wax1,d4x1,h.q.he.1,h.pay.pos,h.so,hg,d2x0,bzero]
         ·linarith only[hk,h.q.hi,wax2,h.q.hc,h.bi,uv,ie,d4x0,bone,h.cz,d5x3,wax1,d4x1,h.q.he.1,h.pay.pos,h.so,hg,d2x0,bzero]
         ·linarith only[hk,h.q.hi,h.q.hc,h.bi,uv,ie,d4x0,bone,h.cz,d5x1,d5x2,d5x0,d4x1,h.q.he.1,h.pay.pos,h.so,hg,d2x0,bzero]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hk,h.q.hi,d0x0,wax2,h.q.hc,h.bi,uv,ie,d5x0,bone,h.cz,d5x1,wax1,d4x3,h.q.he.1,h.pay.pos,h.so,hg,bzero]
         ·linarith only[h.so,hk,h.q.he.1,wax2,h.q.hc,h.bi,uv,ie,h.q.hi,bone,h.cz,d5x3,wax1,d4x3,d4x0,h.pay.pos,hg,d2x0,bzero]
         ·linarith only[h.so,hk,h.q.he.1,wax2,h.q.hc,h.bi,uv,ie,h.q.hi,bone,h.cz,d5x3,wax1,d4x3,d4x0,h.pay.pos,hg,d2x0,bzero]
         ·linarith only[h.so,hk,h.q.he.1,h.q.hc,h.bi,uv,ie,h.q.hi,bone,h.cz,d5x1,d5x2,d5x0,d4x3,d4x0,h.pay.pos,hg,d2x0,bzero]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hk,h.q.hi,d0x0,wax2,h.q.hc,h.bi,uv,ie,d5x0,bone,h.cz,d5x1,wax1,d4x3,h.q.he.1,h.pay.pos,h.so,hg,bzero]
         ·linarith only[h.so,hk,h.q.he.1,d0x0,wax2,h.q.hc,h.bi,uv,ie,h.q.hi,bone,h.cz,d5x3,wax1,d4x3,d5x0,h.pay.pos,hg,bzero]
         ·linarith only[h.so,hk,h.q.ha,wax0,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d5x3,d3x0,xmu,d4x3,lmu,h.pay.pos,av,hg,bzero]
         ·linarith only[h.so,hk,h.q.ha,d3x0,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d5x1,d5x2,d5x0,d4x3,wax0,h.pay.pos,av,hg,bzero]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hk,h.q.hi,d0x0,h.q.hc,h.bi,uv,ie,d5x0,bone,h.cz,d4x1,d5x1,d4x2,d4x0,h.q.he.1,h.pay.pos,h.so,hg,bzero]
         ·linarith only[h.so,hk,h.q.he.1,d0x0,h.q.hc,h.bi,uv,ie,h.q.hi,bone,h.cz,d4x1,d5x3,d4x2,d4x0,d5x0,h.pay.pos,hg,bzero]
         ·linarith only[h.so,hk,h.q.ha,d3x0,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d4x1,d5x3,d4x2,d4x0,wax0,h.pay.pos,av,hg,bzero]
         ·linarith only[h.so,hk,h.q.ha,d3x0,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d4x1,d5x2,d4x2,d4x0,wax0,h.pay.pos,av,hg,bzero]
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[h.so,hk,h.q.hi,wax2,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,h.cz,d5x1,wax1,d4x1,d4x0,h.q.he.1,hg,d2x0,bzero]
         ·linarith only[h.so,hk,h.q.hi,wax2,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,h.cz,d5x3,wax1,d4x1,d4x0,h.q.he.1,hg,d2x0,bzero]
         ·linarith only[h.so,hk,h.q.hi,wax2,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,h.cz,d5x3,wax1,d4x1,d4x0,h.q.he.1,hg,d2x0,bzero]
         ·linarith only[h.so,hk,h.q.hi,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,h.cz,d5x1,d5x2,d5x0,d4x1,d4x0,h.q.he.1,hg,d2x0,bzero]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[h.so,hk,h.q.hi,wax2,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,h.cz,d5x1,d0x0,wax1,d4x3,d5x0,h.q.he.1,hg,bzero]
         ·linarith only[h.so,hk,h.q.hi,wax2,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,h.cz,d5x3,wax1,d4x3,d4x0,h.q.he.1,hg,d2x0,bzero]
         ·linarith only[h.so,hk,h.q.hi,wax2,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,h.cz,d5x3,wax1,d4x3,d4x0,h.q.he.1,hg,d2x0,bzero]
         ·linarith only[h.so,hk,h.q.hi,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,h.cz,d5x1,d5x2,d5x0,d4x3,d4x0,h.q.he.1,hg,d2x0,bzero]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[h.so,hk,h.q.hi,wax2,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,h.cz,d5x1,d0x0,wax1,d4x3,d5x0,h.q.he.1,hg,bzero]
         ·linarith only[h.so,hk,h.q.hi,wax2,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,h.cz,d5x3,d0x0,wax1,d4x3,d5x0,h.q.he.1,hg,bzero]
         ·linarith only[h.so,hk,h.q.hi,wax0,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,h.cz,d5x3,d0x0,xmu3,d4x3,lmu3,d3x0,h.q.he.1,hg,bzero]
         ·linarith only[h.so,hk,h.q.hi,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,h.cz,d5x1,d5x2,d5x0,d4x3,wax0,d3x0,h.q.he.1,hg,bzero]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[h.so,hk,h.q.hi,d0x0,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,h.cz,d4x1,d5x1,d4x2,d4x0,d5x0,h.q.he.1,hg,bzero]
         ·linarith only[h.so,hk,h.q.hi,d0x0,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,h.cz,d4x1,d5x3,d4x2,d4x0,d5x0,h.q.he.1,hg,bzero]
         ·linarith only[h.so,hk,h.q.hi,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,h.cz,d4x1,d5x3,d4x2,d4x0,wax0,d3x0,h.q.he.1,hg,bzero]
         ·linarith only[h.so,hk,h.q.hi,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,h.cz,d4x1,d5x2,d4x2,d4x0,wax0,d3x0,h.q.he.1,hg,bzero]
     ·rcases nu2 with d2x0|d2x0
      ·rcases nu with d3x0|d3x0
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[h.q.he.1,h.so,h.q.ha,d2x0,h.q.hc,h.b0,h.q.hi,h.q.hv.1,h.pay.pos,av,bone,h.cz,d5x1,d5x2,d5x0,d4x1,d4x0,hg,hk,bzero]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[h.q.he.1,h.so,h.q.ha,d2x0,h.q.hc,h.b0,h.q.hi,h.q.hv.1,h.pay.pos,av,bone,h.cz,d5x1,d5x2,d5x0,d4x3,d4x0,hg,hk,bzero]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hi,h.q.hv.1,h.pay.pos,av,bone,h.cz,d5x1,d5x2,d5x0,d4x3,wax0,d3x0,hg,hk,bzero]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hi,h.q.hv.1,h.pay.pos,av,bone,h.cz,d4x1,d5x2,d4x2,d4x0,wax0,d3x0,hg,hk,bzero]
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[h.so,h.q.ha,d2x0,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d5x1,d5x2,d5x0,d4x1,h.pay.pos,d4x0,av,hg,hk,bzero]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[h.so,h.q.ha,d2x0,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d5x1,d5x2,d5x0,d4x3,h.pay.pos,d4x0,av,hg,hk,bzero]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[h.so,h.q.ha,d2x0,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d5x1,d5x2,d5x0,d4x3,h.pay.pos,d4x0,av,hg,hk,bzero]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d5x0,d1x1,hg]
         ·linarith only[h.so,h.q.he.1,d3x0,h.q.hc,h.bi,uv,ie,h.q.hi,bone,h.cz,d4x1,d5x2,d4x2,d4x0,h.pay.pos,wax0,hg,hk,bzero]
      ·rcases nu with d3x0|d3x0
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[h.q.hi,d2x0,h.q.hc,h.bi,uv,ie,d4x0,bone,h.cz,d5x1,d5x2,d5x0,d4x1,h.q.he.1,h.pay.pos,h.so,hg,hk,bzero]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[h.so,h.q.he.1,d2x0,h.q.hc,h.bi,uv,ie,h.q.hi,bone,h.cz,d5x1,d5x2,d5x0,d4x3,d4x0,h.pay.pos,hg,hk,bzero]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[h.so,h.q.ha,d3x0,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d5x1,d5x2,d5x0,d4x3,wax0,h.pay.pos,av,hg,hk,bzero]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d5x0,d1x1,hg]
         ·linarith only[h.so,h.q.ha,d3x0,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,d4x1,d5x2,d4x2,d4x0,wax0,h.pay.pos,av,hg,hk,bzero]
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[h.so,h.q.hi,hk,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,h.cz,d5x1,d5x2,d5x0,d4x1,d4x0,h.q.he.1,hg,d2x0,bzero]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[h.so,h.q.hi,hk,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,h.cz,d5x1,d5x2,d5x0,d4x3,d4x0,h.q.he.1,hg,d2x0,bzero]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[h.so,h.q.hi,hk,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,h.cz,d5x1,d5x2,d5x0,d4x3,wax0,d3x0,h.q.he.1,hg,bzero]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[d1x1,d5x0,hg]
         ·linarith only[h.so,h.q.hi,hk,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,h.cz,d4x1,d5x2,d4x2,d4x0,wax0,d3x0,h.q.he.1,hg,bzero]
   ·rcases nu3 with d0x0|d0x0
    ·rcases nu2 with d1x0|d1x0
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hi,h.q.hv.1,h.pay.pos,av,bone,h.cz,wax1,d4x1,wax0,d3x1,d3x0,hg,d1x0,bzero]
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hi,h.q.hv.1,h.pay.pos,av,bone,h.cz,wax1,d4x3,wax0,d3x1,d3x0,hg,d1x0,bzero]
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hi,h.q.hv.1,h.pay.pos,av,bone,h.cz,wax1,d4x3,wax0,d3x1,d3x0,hg,d1x0,bzero]
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hi,h.q.hv.1,h.pay.pos,av,bone,h.cz,wax1,d4x2,wax0,d3x1,d3x0,hg,d1x0,bzero]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d0x0,h.q.hc,h.b0,h.q.hi,h.q.hv.1,h.pay.pos,av,bone,h.cz,wax1,d4x1,wax0,d3x3,d4x0,hg,bzero]
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hi,h.q.hv.1,h.pay.pos,av,bone,h.cz,wax1,d4x3,wax0,d3x3,d3x0,hg,d1x0,bzero]
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hi,h.q.hv.1,h.pay.pos,av,bone,h.cz,wax1,d4x3,wax0,d3x3,d3x0,hg,d1x0,bzero]
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hi,h.q.hv.1,h.pay.pos,av,bone,h.cz,wax1,d4x2,wax0,d3x3,d3x0,hg,d1x0,bzero]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d0x0,h.q.hc,h.b0,h.q.hi,h.q.hv.1,h.pay.pos,av,bone,h.cz,wax1,d4x1,wax0,d3x3,d4x0,hg,bzero]
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d0x0,h.q.hc,h.b0,h.q.hi,h.q.hv.1,h.pay.pos,av,bone,h.cz,wax1,d4x3,wax0,d3x3,d4x0,hg,bzero]
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hi,h.q.hv.1,h.pay.pos,av,bone,h.cz,wax1,d4x3,wax0,d3x3,d3x0,hg,d1x0,bzero]
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hi,h.q.hv.1,h.pay.pos,av,bone,h.cz,wax1,d4x2,wax0,d3x3,d3x0,hg,d1x0,bzero]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d0x0,h.q.hc,h.b0,h.q.hi,h.q.hv.1,h.pay.pos,av,bone,h.cz,wax1,d4x1,d3x2,wax0,d4x0,hg,bzero]
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d0x0,h.q.hc,h.b0,h.q.hi,h.q.hv.1,h.pay.pos,av,bone,h.cz,wax1,d4x3,d3x2,wax0,d4x0,hg,bzero]
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d0x0,h.q.hc,h.b0,h.q.hi,h.q.hv.1,h.pay.pos,av,bone,h.cz,wax1,d4x3,d3x2,wax0,d4x0,hg,bzero]
        ·linarith only[hk,h.q.he.1,h.so,ie,d0x0,g0x0,h.b0,h.q.hi,uk,h.pay.pos,av,bone,h.cz,h.q.hr,d4x2,d3x2,xmu3,lmu3,cm,bzero]
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,wax1,d4x1,wax0,d3x1,h.pay.pos,d3x0,av,hg,d1x0,bzero]
        ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,wax1,d4x3,wax0,d3x1,h.pay.pos,d3x0,av,hg,d1x0,bzero]
        ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,wax1,d4x3,wax0,d3x1,h.pay.pos,d3x0,av,hg,d1x0,bzero]
        ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,wax1,d4x2,wax0,d3x1,h.pay.pos,d3x0,av,hg,d1x0,bzero]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.so,hk,h.q.ha,d0x0,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,wax1,d4x1,wax0,d3x3,h.pay.pos,d4x0,av,hg,bzero]
        ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,wax1,d4x3,wax0,d3x3,h.pay.pos,d3x0,av,hg,d1x0,bzero]
        ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,wax1,d4x3,wax0,d3x3,h.pay.pos,d3x0,av,hg,d1x0,bzero]
        ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,wax1,d4x2,wax0,d3x3,h.pay.pos,d3x0,av,hg,d1x0,bzero]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.so,hk,h.q.ha,d0x0,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,wax1,d4x1,wax0,d3x3,h.pay.pos,d4x0,av,hg,bzero]
        ·linarith only[h.so,hk,h.q.ha,d0x0,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,wax1,d4x3,wax0,d3x3,h.pay.pos,d4x0,av,hg,bzero]
        ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,wax1,d4x3,wax0,d3x3,h.pay.pos,d3x0,av,hg,d1x0,bzero]
        ·linarith only[h.so,hk,h.q.ha,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,wax1,d4x2,wax0,d3x3,h.pay.pos,d3x0,av,hg,d1x0,bzero]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.so,hk,h.q.ha,d0x0,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,wax1,d4x1,d3x2,wax0,h.pay.pos,d4x0,av,hg,bzero]
        ·linarith only[h.so,hk,h.q.ha,d0x0,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,wax1,d4x3,d3x2,wax0,h.pay.pos,d4x0,av,hg,bzero]
        ·linarith only[h.so,hk,h.q.ha,d0x0,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,wax1,d4x3,d3x2,wax0,h.pay.pos,d4x0,av,hg,bzero]
        ·linarith only[h.so,hk,ie,d0x0,g0x0,h.b0,h.q.he.1,uk,h.q.hi,bone,h.cz,h.q.hr,d4x2,d3x2,xmu3,h.pay.pos,lmu3,av,cm,bzero]
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[hk,h.q.hi,d1x0,h.q.hc,h.bi,uv,ie,d3x0,bone,h.cz,wax1,d4x1,wax0,d3x1,h.pay.pos,h.so,hg,h.q.he.1,bzero]
        ·linarith only[hk,h.q.hi,d1x0,h.q.hc,h.bi,uv,ie,d3x0,bone,h.cz,wax1,d4x3,wax0,d3x1,h.pay.pos,h.so,hg,h.q.he.1,bzero]
        ·linarith only[hk,h.q.hi,d1x0,h.q.hc,h.bi,uv,ie,d3x0,bone,h.cz,wax1,d4x3,wax0,d3x1,h.pay.pos,h.so,hg,h.q.he.1,bzero]
        ·linarith only[hk,h.q.hi,d1x0,h.q.hc,h.bi,uv,ie,d3x0,bone,h.cz,wax1,d4x2,wax0,d3x1,h.pay.pos,h.so,hg,h.q.he.1,bzero]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.so,hk,h.q.ha,d0x0,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,wax1,d4x1,wax0,d3x3,d4x0,h.pay.pos,av,hg,bzero]
        ·linarith only[h.so,hk,h.q.he.1,d1x0,h.q.hc,h.bi,uv,ie,h.q.hi,bone,h.cz,wax1,d4x3,wax0,d3x3,d3x0,h.pay.pos,hg,bzero]
        ·linarith only[h.so,hk,h.q.he.1,d1x0,h.q.hc,h.bi,uv,ie,h.q.hi,bone,h.cz,wax1,d4x3,wax0,d3x3,d3x0,h.pay.pos,hg,bzero]
        ·linarith only[h.so,hk,h.q.he.1,d1x0,h.q.hc,h.bi,uv,ie,h.q.hi,bone,h.cz,wax1,d4x2,wax0,d3x3,d3x0,h.pay.pos,hg,bzero]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.so,hk,h.q.ha,d0x0,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,wax1,d4x1,wax0,d3x3,d4x0,h.pay.pos,av,hg,bzero]
        ·linarith only[h.so,hk,h.q.ha,d0x0,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,wax1,d4x3,wax0,d3x3,d4x0,h.pay.pos,av,hg,bzero]
        ·linarith only[h.so,hk,h.q.ha,d0x0,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,wax1,d4x3,wax0,d3x3,d4x0,h.pay.pos,av,hg,bzero]
        ·linarith only[h.so,hk,h.q.he.1,d1x0,h.q.hc,h.bi,uv,ie,h.q.hi,bone,h.cz,wax1,d4x2,wax0,d3x3,d3x0,h.pay.pos,hg,bzero]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.so,hk,h.q.ha,d0x0,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,wax1,d4x1,d3x2,wax0,d4x0,h.pay.pos,av,hg,bzero]
        ·linarith only[h.so,hk,h.q.ha,d0x0,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,wax1,d4x3,d3x2,wax0,d4x0,h.pay.pos,av,hg,bzero]
        ·linarith only[h.so,hk,h.q.ha,d0x0,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,wax1,d4x3,d3x2,wax0,d4x0,h.pay.pos,av,hg,bzero]
        ·linarith only[h.so,hk,ie,d0x0,g0x0,h.b0,h.q.he.1,uk,h.q.hi,bone,h.cz,h.q.hr,d4x2,d3x2,xmu3,lmu3,h.pay.pos,av,cm,bzero]
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[hk,h.q.hi,d1x0,h.q.hc,h.bi,uv,ie,d3x0,bone,h.cz,wax1,d4x1,wax0,d3x1,h.pay.pos,h.so,hg,h.q.he.1,bzero]
        ·linarith only[hk,h.q.hi,d1x0,h.q.hc,h.bi,uv,ie,d3x0,bone,h.cz,wax1,d4x3,wax0,d3x1,h.pay.pos,h.so,hg,h.q.he.1,bzero]
        ·linarith only[hk,h.q.hi,d1x0,h.q.hc,h.bi,uv,ie,d3x0,bone,h.cz,wax1,d4x3,wax0,d3x1,h.pay.pos,h.so,hg,h.q.he.1,bzero]
        ·linarith only[hk,h.q.hi,d1x0,h.q.hc,h.bi,uv,ie,d3x0,bone,h.cz,wax1,d4x2,wax0,d3x1,h.pay.pos,h.so,hg,h.q.he.1,bzero]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.so,hk,h.q.ha,d0x0,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,wax1,d4x1,wax0,d3x3,h.pay.pos,av,hg,d4x0,bzero]
        ·linarith only[h.so,hk,h.q.he.1,d1x0,h.q.hc,h.bi,uv,ie,h.q.hi,bone,h.cz,wax1,d4x3,wax0,d3x3,h.pay.pos,hg,d3x0,bzero]
        ·linarith only[h.so,hk,h.q.he.1,d1x0,h.q.hc,h.bi,uv,ie,h.q.hi,bone,h.cz,wax1,d4x3,wax0,d3x3,h.pay.pos,hg,d3x0,bzero]
        ·linarith only[h.so,hk,h.q.he.1,d1x0,h.q.hc,h.bi,uv,ie,h.q.hi,bone,h.cz,wax1,d4x2,wax0,d3x3,h.pay.pos,hg,d3x0,bzero]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.so,hk,h.q.ha,d0x0,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,wax1,d4x1,wax0,d3x3,h.pay.pos,av,hg,d4x0,bzero]
        ·linarith only[h.so,hk,h.q.ha,d0x0,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,wax1,d4x3,wax0,d3x3,h.pay.pos,av,hg,d4x0,bzero]
        ·linarith only[h.so,hk,h.q.ha,d0x0,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,wax1,d4x3,wax0,d3x3,h.pay.pos,av,hg,d4x0,bzero]
        ·linarith only[h.so,hk,h.q.he.1,d1x0,h.q.hc,h.bi,uv,ie,h.q.hi,bone,h.cz,wax1,d4x2,wax0,d3x3,h.pay.pos,hg,d3x0,bzero]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.so,hk,h.q.ha,d0x0,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,wax1,d4x1,d3x2,wax0,h.pay.pos,av,hg,d4x0,bzero]
        ·linarith only[h.so,hk,h.q.ha,d0x0,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,wax1,d4x3,d3x2,wax0,h.pay.pos,av,hg,d4x0,bzero]
        ·linarith only[h.so,hk,h.q.ha,d0x0,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,wax1,d4x3,d3x2,wax0,h.pay.pos,av,hg,d4x0,bzero]
        ·linarith only[h.so,hk,ie,d0x0,g0x0,h.b0,h.q.he.1,uk,h.q.hi,bone,h.cz,h.q.hr,d4x2,d3x2,xmu3,h.pay.pos,av,cm,lmu3,bzero]
    ·rcases nu2 with d1x0|d1x0
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[hk,h.q.hi,d0x0,h.q.hc,h.bi,uv,ie,d4x0,bone,h.cz,wax1,d4x1,wax0,d3x1,h.q.he.1,h.so,hg,h.pay.pos,bzero]
        ·linarith only[h.so,hk,h.q.ha,d1x0,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,wax1,d4x3,wax0,d3x1,d3x0,av,hg,h.pay.pos,bzero]
        ·linarith only[h.so,hk,h.q.ha,d1x0,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,wax1,d4x3,wax0,d3x1,d3x0,av,hg,h.pay.pos,bzero]
        ·linarith only[h.so,hk,h.q.ha,d1x0,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,wax1,d4x2,wax0,d3x1,d3x0,av,hg,h.pay.pos,bzero]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[hk,h.q.hi,d0x0,h.q.hc,h.bi,uv,ie,d4x0,bone,h.cz,wax1,d4x1,wax0,d3x3,h.q.he.1,h.so,hg,h.pay.pos,bzero]
        ·linarith only[h.so,hk,h.q.he.1,d0x0,h.q.hc,h.bi,uv,ie,h.q.hi,bone,h.cz,wax1,d4x3,wax0,d3x3,d4x0,hg,h.pay.pos,bzero]
        ·linarith only[h.so,hk,h.q.ha,d1x0,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,wax1,d4x3,wax0,d3x3,d3x0,av,hg,h.pay.pos,bzero]
        ·linarith only[h.so,hk,h.q.ha,d1x0,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,wax1,d4x2,wax0,d3x3,d3x0,av,hg,h.pay.pos,bzero]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[hk,h.q.hi,d0x0,h.q.hc,h.bi,uv,ie,d4x0,bone,h.cz,wax1,d4x1,wax0,d3x3,h.q.he.1,h.so,hg,h.pay.pos,bzero]
        ·linarith only[h.so,hk,h.q.he.1,d0x0,h.q.hc,h.bi,uv,ie,h.q.hi,bone,h.cz,wax1,d4x3,wax0,d3x3,d4x0,hg,h.pay.pos,bzero]
        ·linarith only[h.so,hk,h.q.ha,d1x0,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,wax1,d4x3,wax0,d3x3,d3x0,av,hg,h.pay.pos,bzero]
        ·linarith only[h.so,hk,h.q.ha,d1x0,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,wax1,d4x2,wax0,d3x3,d3x0,av,hg,h.pay.pos,bzero]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[hk,h.q.hi,d0x0,h.q.hc,h.bi,uv,ie,d4x0,bone,h.cz,wax1,d4x1,d3x2,wax0,h.q.he.1,h.so,hg,h.pay.pos,bzero]
        ·linarith only[h.so,hk,h.q.he.1,d0x0,h.q.hc,h.bi,uv,ie,h.q.hi,bone,h.cz,wax1,d4x3,d3x2,wax0,d4x0,hg,h.pay.pos,bzero]
        ·linarith only[h.so,hk,h.q.he.1,d0x0,h.q.hc,h.bi,uv,ie,h.q.hi,bone,h.cz,wax1,d4x3,d3x2,wax0,d4x0,hg,h.pay.pos,bzero]
        ·linarith only[h.so,hk,ie,d1x0,g0x0,h.b0,h.q.he.1,uk,h.q.hi,bone,h.cz,h.q.hr,d4x2,d3x2,xmu2,lmu2,av,cm,h.pay.pos,bzero]
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[hk,h.q.hi,d0x0,h.q.hc,h.bi,uv,ie,d4x0,bone,h.cz,wax1,d4x1,wax0,d3x1,h.pay.pos,h.q.he.1,h.so,hg,bzero]
        ·linarith only[h.so,hk,h.q.ha,d1x0,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,wax1,d4x3,wax0,d3x1,h.pay.pos,d3x0,av,hg,bzero]
        ·linarith only[h.so,hk,h.q.ha,d1x0,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,wax1,d4x3,wax0,d3x1,h.pay.pos,d3x0,av,hg,bzero]
        ·linarith only[h.so,hk,h.q.ha,d1x0,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,wax1,d4x2,wax0,d3x1,h.pay.pos,d3x0,av,hg,bzero]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[hk,h.q.hi,d0x0,h.q.hc,h.bi,uv,ie,d4x0,bone,h.cz,wax1,d4x1,wax0,d3x3,h.pay.pos,h.q.he.1,h.so,hg,bzero]
        ·linarith only[h.so,hk,h.q.he.1,d0x0,h.q.hc,h.bi,uv,ie,h.q.hi,bone,h.cz,wax1,d4x3,wax0,d3x3,h.pay.pos,d4x0,hg,bzero]
        ·linarith only[h.so,hk,h.q.ha,d1x0,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,wax1,d4x3,wax0,d3x3,h.pay.pos,d3x0,av,hg,bzero]
        ·linarith only[h.so,hk,h.q.ha,d1x0,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,wax1,d4x2,wax0,d3x3,h.pay.pos,d3x0,av,hg,bzero]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[hk,h.q.hi,d0x0,h.q.hc,h.bi,uv,ie,d4x0,bone,h.cz,wax1,d4x1,wax0,d3x3,h.pay.pos,h.q.he.1,h.so,hg,bzero]
        ·linarith only[h.so,hk,h.q.he.1,d0x0,h.q.hc,h.bi,uv,ie,h.q.hi,bone,h.cz,wax1,d4x3,wax0,d3x3,h.pay.pos,d4x0,hg,bzero]
        ·linarith only[h.so,hk,h.q.ha,d1x0,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,wax1,d4x3,wax0,d3x3,h.pay.pos,d3x0,av,hg,bzero]
        ·linarith only[h.so,hk,h.q.ha,d1x0,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,wax1,d4x2,wax0,d3x3,h.pay.pos,d3x0,av,hg,bzero]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[hk,h.q.hi,d0x0,h.q.hc,h.bi,uv,ie,d4x0,bone,h.cz,wax1,d4x1,d3x2,wax0,h.pay.pos,h.q.he.1,h.so,hg,bzero]
        ·linarith only[h.so,hk,h.q.he.1,d0x0,h.q.hc,h.bi,uv,ie,h.q.hi,bone,h.cz,wax1,d4x3,d3x2,wax0,h.pay.pos,d4x0,hg,bzero]
        ·linarith only[h.so,hk,h.q.he.1,d0x0,h.q.hc,h.bi,uv,ie,h.q.hi,bone,h.cz,wax1,d4x3,d3x2,wax0,h.pay.pos,d4x0,hg,bzero]
        ·linarith only[h.so,hk,ie,d1x0,g0x0,h.b0,h.q.he.1,uk,h.q.hi,bone,h.cz,h.q.hr,d4x2,d3x2,xmu2,h.pay.pos,lmu2,av,cm,bzero]
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[hk,h.q.hi,h.q.hc,h.bi,uv,ie,d3x0,bone,h.cz,wax1,d4x1,wax0,d3x1,h.q.he.1,h.pay.pos,h.so,hg,d1x0,bzero]
        ·linarith only[hk,h.q.hi,h.q.hc,h.bi,uv,ie,d3x0,bone,h.cz,wax1,d4x3,wax0,d3x1,h.q.he.1,h.pay.pos,h.so,hg,d1x0,bzero]
        ·linarith only[hk,h.q.hi,h.q.hc,h.bi,uv,ie,d3x0,bone,h.cz,wax1,d4x3,wax0,d3x1,h.q.he.1,h.pay.pos,h.so,hg,d1x0,bzero]
        ·linarith only[hk,h.q.hi,h.q.hc,h.bi,uv,ie,d3x0,bone,h.cz,wax1,d4x2,wax0,d3x1,h.q.he.1,h.pay.pos,h.so,hg,d1x0,bzero]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[hk,h.q.hi,d0x0,h.q.hc,h.bi,uv,ie,d4x0,bone,h.cz,wax1,d4x1,wax0,d3x3,h.q.he.1,h.pay.pos,h.so,hg,bzero]
        ·linarith only[h.so,hk,h.q.he.1,h.q.hc,h.bi,uv,ie,h.q.hi,bone,h.cz,wax1,d4x3,wax0,d3x3,d3x0,h.pay.pos,hg,d1x0,bzero]
        ·linarith only[h.so,hk,h.q.he.1,h.q.hc,h.bi,uv,ie,h.q.hi,bone,h.cz,wax1,d4x3,wax0,d3x3,d3x0,h.pay.pos,hg,d1x0,bzero]
        ·linarith only[h.so,hk,h.q.he.1,h.q.hc,h.bi,uv,ie,h.q.hi,bone,h.cz,wax1,d4x2,wax0,d3x3,d3x0,h.pay.pos,hg,d1x0,bzero]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[hk,h.q.hi,d0x0,h.q.hc,h.bi,uv,ie,d4x0,bone,h.cz,wax1,d4x1,wax0,d3x3,h.q.he.1,h.pay.pos,h.so,hg,bzero]
        ·linarith only[h.so,hk,h.q.he.1,d0x0,h.q.hc,h.bi,uv,ie,h.q.hi,bone,h.cz,wax1,d4x3,wax0,d3x3,d4x0,h.pay.pos,hg,bzero]
        ·linarith only[h.so,hk,h.q.he.1,h.q.hc,h.bi,uv,ie,h.q.hi,bone,h.cz,wax1,d4x3,wax0,d3x3,d3x0,h.pay.pos,hg,d1x0,bzero]
        ·linarith only[h.so,hk,h.q.he.1,h.q.hc,h.bi,uv,ie,h.q.hi,bone,h.cz,wax1,d4x2,wax0,d3x3,d3x0,h.pay.pos,hg,d1x0,bzero]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[hk,h.q.hi,d0x0,h.q.hc,h.bi,uv,ie,d4x0,bone,h.cz,wax1,d4x1,d3x2,wax0,h.q.he.1,h.pay.pos,h.so,hg,bzero]
        ·linarith only[h.so,hk,h.q.he.1,d0x0,h.q.hc,h.bi,uv,ie,h.q.hi,bone,h.cz,wax1,d4x3,d3x2,wax0,d4x0,h.pay.pos,hg,bzero]
        ·linarith only[h.so,hk,h.q.he.1,d0x0,h.q.hc,h.bi,uv,ie,h.q.hi,bone,h.cz,wax1,d4x3,d3x2,wax0,d4x0,h.pay.pos,hg,bzero]
        ·linarith only[h.so,hk,ie,d2x0,g0x0,h.b0,h.q.he.1,uk,h.q.hi,bone,h.cz,h.q.hr,d4x2,d3x2,xmu,lmu,h.pay.pos,av,cm,bzero]
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.so,hk,h.q.hi,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,h.cz,wax1,d4x1,wax0,d3x1,d3x0,h.q.he.1,hg,d1x0,bzero]
        ·linarith only[h.so,hk,h.q.hi,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,h.cz,wax1,d4x3,wax0,d3x1,d3x0,h.q.he.1,hg,d1x0,bzero]
        ·linarith only[h.so,hk,h.q.hi,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,h.cz,wax1,d4x3,wax0,d3x1,d3x0,h.q.he.1,hg,d1x0,bzero]
        ·linarith only[h.so,hk,h.q.hi,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,h.cz,wax1,d4x2,wax0,d3x1,d3x0,h.q.he.1,hg,d1x0,bzero]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.so,hk,h.q.hi,d0x0,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,h.cz,wax1,d4x1,wax0,d3x3,d4x0,h.q.he.1,hg,bzero]
        ·linarith only[h.so,hk,h.q.hi,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,h.cz,wax1,d4x3,wax0,d3x3,d3x0,h.q.he.1,hg,d1x0,bzero]
        ·linarith only[h.so,hk,h.q.hi,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,h.cz,wax1,d4x3,wax0,d3x3,d3x0,h.q.he.1,hg,d1x0,bzero]
        ·linarith only[h.so,hk,h.q.hi,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,h.cz,wax1,d4x2,wax0,d3x3,d3x0,h.q.he.1,hg,d1x0,bzero]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.so,hk,h.q.hi,d0x0,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,h.cz,wax1,d4x1,wax0,d3x3,d4x0,h.q.he.1,hg,bzero]
        ·linarith only[h.so,hk,h.q.hi,d0x0,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,h.cz,wax1,d4x3,wax0,d3x3,d4x0,h.q.he.1,hg,bzero]
        ·linarith only[h.so,hk,h.q.hi,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,h.cz,wax1,d4x3,wax0,d3x3,d3x0,h.q.he.1,hg,d1x0,bzero]
        ·linarith only[h.so,hk,h.q.hi,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,h.cz,wax1,d4x2,wax0,d3x3,d3x0,h.q.he.1,hg,d1x0,bzero]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.so,hk,h.q.hi,d0x0,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,h.cz,wax1,d4x1,d3x2,wax0,d4x0,h.q.he.1,hg,bzero]
        ·linarith only[h.so,hk,h.q.hi,d0x0,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,h.cz,wax1,d4x3,d3x2,wax0,d4x0,h.q.he.1,hg,bzero]
        ·linarith only[h.so,hk,h.q.hi,d0x0,h.q.hc,h.bi,ie,h.pay.pos,uv,bone,h.cz,wax1,d4x3,d3x2,wax0,d4x0,h.q.he.1,hg,bzero]
        ·rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
         ·linarith only[h.so,hk,h.q.hi,g0x0,h.bi,h.q.he.1,ie,h.pay.pos,ur,d5x0,h.cz,wax1,d4x2,d3x2,wax0,rv,cm,bzero]
         ·linarith only[hk,h.q.hs,h.q.he.1,d5x0,h.q.hi,g0x0,h.bi,h.q.hv.1,h.pay.pos,bone,un,h.cz,wax1,d4x2,d3x2,wax0,rv,cm]
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y3:=rest3 (by omega)
   simp only[JSpec72,dSpec] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with d0x0|d0x0
   ·rcases nu2 with d1x0|d1x0
    ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d0x0,h.q.hv.1,h.b0,h.q.hi,cm,h.pay.pos,av,bone,h.cz,y2,hX,hL,lmu3,y3,d1x0,bzero,g0x0]
    ·linarith only[cm,hk,d1x0,ie,d0x0,h.so,h.b0,h.q.he.1,uk,h.q.hi,bone,h.cz,y2,h.pay.pos,h.q.hr,xmu3,av,y3,lmu3,bzero,g0x0]
   ·rcases nearDiv53 nuq3 with d1x0|⟨d1x0,d1x1⟩
    ·rcases nu2 with d2x0|d2x0
     ·linarith only[cm,hk,d0x0,h.q.ha,d2x0,h.so,h.b0,h.q.he.1,h.q.hv.1,h.q.hi,bone,h.cz,xmu3,h.pay.pos,lmu2,y2,av,y3,lmu3,bzero,g0x0]
     ·linarith only[h.so,hk,h.q.hi,d0x0,ie,h.bi,cm,h.pay.pos,uv,bone,h.cz,y2,d1x0,xmu3,lmu3,h.q.he.1,y3,d2x0,bzero,g0x0]
    ·rcases nu2 with d2x0|d2x0
     ·linarith only[d1x0,h.q.he.1,lmu2,h.q.ha,d2x0,h.q.hv.1,h.b0,h.q.hi,cm,h.pay.pos,av,bone,h.cz,h.so,xmu2,y2,y3,hk,bzero,g0x0]
     ·linarith only[h.so,d1x0,h.q.hi,xmu3,ie,h.bi,h.q.he.1,cm,h.pay.pos,bone,h.cz,d1x1,hk,rv,y2,ur,y3,d2x0,bzero,g0x0]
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
   simp only[Main,JSpec72,dSpec] at extraJ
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
     ·linarith only[hw,h.q.hv.1,bone,av,ie,h.so,h.q.hc,h.b0,h.q.ha,hg,high.eq,h.pay.pos,h.cz,wax1,h.q.hX,d0x2,d1x2,bzero,wax0]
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
   ·rcases extraJ with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
    ·linarith only[d0x0,wax0]
    ·linarith only[d0x0,wax0]
    ·linarith only[d0x0,wax0]
    ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
     ·linarith only[d1x0,wax0]
     ·linarith only[d1x0,wax0]
     ·linarith only[d1x0,wax0]
     ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
      ·rcases splitGap53 h.q.hp (by decide) (57) with d3x0|d3x0
       ·rcases step53 k (69) with d4x0|d4x0
        ·linarith only[d4x0,high.eq,h.q.hv.2,h.q.hv.1,h.q.ha,h.so,h.b0,hg,wax0]
        ·rcases step53 i (0) with d5x0|d5x0
         ·linarith only[d5x0,high.eq,la,h.q.hv.1,h.q.ha,h.b0,h.q.he.2,hg,d3x0,wax0]
         ·linarith only[ie,high.eq,d3x0,h.bi,d5x0,h.q.hc,d4x0,h.q.he.2,hg,h.pay.pos,av,d2x0,h.cz,h.q.hL,h.q.hX,d1x1,wax0,bzero,d0x1]
       ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
        ·rcases h.highCash64 high with ⟨d5x0,d5x1⟩|d5x0|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
         ·linarith only[d5x0,d4x0,d2x0]
         ·linarith only[d3x0,high.eq,h.q.hi,d5x0,g0x0,h.bi,wax0,h.pay.pos,ie,d2x0,h.q.he.1,h.cz,h.q.hL,h.q.hX,d1x1,d4x0,cm,bzero,d0x1]
         ·linarith only[wax0,d5x1,h.so,ie,h.q.hc,h.b0,high.eq,hg,h.pay.pos,h.q.hi,d2x0,h.cz,h.q.hL,h.q.hX,d1x1,h.q.he.1,d4x0,bzero,d0x1]
         ·linarith only[h.q.hv.2,high.eq,h.so,h.q.he.2,hw,h.b0,d5x2,hg,h.q.hv.1,wax0]
        ·rcases splitGap53 h.q.hp (by decide) (58) with d5x0|d5x0
         ·linarith only[hg,high.eq,d5x0,d4x2,uv,h.q.hc,h.b0,wax0,h.so,h.q.hi,h.q.hv.1,d2x0,h.cz,h.q.hL,h.q.hX,d1x1,h.pay.pos,bzero,d0x1]
         ·linarith only[d5x0,cm,h.so,h.q.he.1,g0x0,h.bi,wax0,uv,h.q.hi,h.q.hv.1,d2x0,h.cz,h.q.hL,h.q.hX,d1x1,h.pay.pos,bzero,d0x1]
      ·rcases splitGap53 h.q.hp (by decide) (57) with d3x0|d3x0
       ·linarith only[d2x0,high.eq,bone,h.b0,h.so,h.q.hc,h.q.ha,h.q.hv.1,hg,h.pay.pos,la,d3x0,h.cz,h.q.hL,h.q.hX,d1x1,wax0,un,d0x1]
       ·linarith only[d2x0,d3x0,h.q.hi,bone,g0x0,h.bi,wax0,h.pay.pos,ie,h.q.he.1,h.cz,h.q.hL,h.q.hX,d1x1,h.so,cm,un,d0x1]
     ·linarith only[wax0,d1x0]
     ·linarith only[wax0,d1x0]
     ·linarith only[wax0,d1x0]
     ·linarith only[wax0,d1x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
   ·rcases extraJ with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
    ·linarith only[d0x0,wax0]
    ·linarith only[d0x0,wax0]
    ·linarith only[d0x0,wax0]
    ·linarith only[d0x0,wax0]
    ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
     ·linarith only[d1x0,wax0]
     ·linarith only[d1x0,wax0]
     ·linarith only[d1x0,wax0]
     ·linarith only[d1x0,wax0]
     ·linarith only[h.b0,high.eq,h.so,h.q.he.1,h.q.hi,h.q.hc,h.q.hv.1,h.pay.pos,d0x3,av,bone,un,h.cz,wax1,wax2,d1x3,hg,bzero,wax0]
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
       ·linarith only[h.q.hv.1,h.so,d3x0,h.q.ha,high.eq,h.q.hc,h.b0,h.pay.pos,hg,ie,av,d2x0,h.cz,h.q.hL,wax1,d0x2,d1x2,bzero,wax0]
       ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
        ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
         ·rcases step53 k (83) with d6x0|d6x0
          ·linarith only[ie,h.pay.pos,h.q.hv.1,d6x0,g0x0,h.b0,cm,d3x0,h.so,d4x0,d2x0,h.cz,h.q.hL,wax1,d0x2,d1x2,bzero,wax0]
          ·linarith only[h.q.he.1,h.q.hi,d3x0,d4x0,g0x0,h.bi,d5x0,cm,h.pay.pos,d6x0,d2x0,h.cz,h.q.hL,wax1,d0x2,d1x2,bzero,wax0]
         ·linarith only[ie,high.eq,h.q.hi,h.so,d5x1,h.pay.pos,h.q.hc,d5x0,h.b0,hg,d4x0,d2x0,h.cz,h.q.hL,wax1,d0x2,d1x2,bzero,wax0]
        ·rcases step53 r (91) with d5x0|d5x0
         ·linarith only[high.eq,h.so,d4x2,h.q.hv.1,h.q.hc,d5x0,ie,hg,h.b0,um,d2x0,h.cz,h.q.hL,wax1,d0x2,h.pay.pos,d1x2,bzero,wax0]
         ·linarith only[d5x0,h.q.hv.1,h.so,uv,g0x0,cm,h.q.hi,h.q.he.1,h.bi,d2x0,h.cz,h.q.hL,wax1,d0x2,h.pay.pos,d1x2,bzero,wax0]
      ·rcases step53 r (89) with d3x0|d3x0
       ·linarith only[h.q.hv.1,h.so,bone,h.q.ha,high.eq,h.q.hc,h.b0,h.pay.pos,hg,d2x0,un,ie,h.cz,h.q.hL,wax1,d0x2,d1x2,d3x0,wax0]
       ·linarith only[ie,high.eq,d3x0,h.so,bone,av,g0x0,h.b0,cm,d2x0,un,h.pay.pos,h.cz,h.q.hL,wax1,d0x2,d1x2,h.q.hi,wax0]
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
       ·linarith only[d0x1,cm,high.eq,ie,bone,g0x0,h.bi,lm,d1x1,high.w2,h.q.he.1,av,h.cz,wax1,h.q.hX,d2x2,d3x2,h.q.hv.1,wax0]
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
        ·linarith only[av,d0x2,d3x0,h.q.ha,high.eq,h.q.hc,h.bi,hg,d4x0,h.q.hv.2,d0x0,h.q.hv.1,h.cz,wax1,h.q.hX,d1x2,d2x2,bzero,wax0]
       ·linarith only[d0x3,high.eq,h.q.hi,d0x2,ie,g0x0,h.bi,d0x1,cm,d0x0,ut,h.cz,wax1,h.q.hX,d1x2,d3x0,d2x2,bzero,wax0]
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
       ·linarith only[d0x3,cm,h.q.ha,lm,g0x0,h.bi,h.q.he.2,d0x1,d1x0,d0x0,ut,h.cz,wax1,h.q.hX,d2x2,high.eq,d3x2,bzero,wax0]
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
      ·linarith only[d0x3,h.q.hv.1,cm,high.eq,lm,d0x1,g0x0,h.bi,h.q.he.1,d0x0,ut,h.cz,wax1,h.q.hX,d1x2,ie,d2x2,bzero,wax0]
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
      ·linarith only[d0x3,h.q.he.1,h.q.hv.1,d0x1,high.eq,g0x0,h.bi,cm,lm,d0x0,ut,h.cz,wax1,h.q.hX,d1x2,ie,d2x2,bzero,wax0]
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
        ·linarith only[d0x1,cm,high.eq,ie,bone,g0x0,h.bi,lm,d1x1,high.w2,h.q.he.1,av,h.cz,h.q.hL,h.q.hX,d2x1,d3x1,h.q.hv.1,wax0]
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
       ·linarith only[d0x3,high.eq,h.q.hv.1,d0x1,lm,h.q.he.1,g0x0,h.bi,cm,d0x0,ut,h.cz,h.q.hL,h.q.hX,d1x1,high.w2,d2x1,bzero,wax0]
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
        ·linarith only[d0x3,cm,h.q.ha,lm,g0x0,h.bi,h.q.he.2,d0x1,d1x0,d0x0,ut,h.cz,h.q.hL,h.q.hX,d2x1,high.eq,d3x1,bzero,wax0]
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
       ·linarith only[d0x3,h.q.hv.1,h.q.he.1,high.eq,lm,g0x0,h.bi,d0x1,cm,d0x0,ut,h.cz,h.q.hL,h.q.hX,d1x1,ie,d2x1,bzero,wax0]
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
       ·linarith only[d0x3,h.q.hv.1,cm,d0x1,h.q.he.1,g0x0,h.bi,high.eq,lm,d0x0,ut,h.cz,h.q.hL,h.q.hX,d1x1,ie,d2x1,bzero,wax0]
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
        ·linarith only[d0x1,cm,h.q.he.1,ie,high.eq,g0x0,h.bi,bone,d1x1,high.w2,lm,av,h.cz,h.q.hL,h.q.hX,d2x1,d3x1,h.q.hv.1,ge8]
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
       ·linarith only[d0x3,high.eq,high.w2,d0x1,lm,h.q.he.1,g0x0,h.bi,cm,h.q.hv.1,d0x0,ut,h.cz,h.q.hL,h.q.hX,d1x1,d2x1,bzero,ge8]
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
        ·linarith only[d0x3,h.q.he.2,cm,h.q.ha,g0x0,h.bi,lm,d0x1,d1x0,d0x0,ut,h.cz,h.q.hL,h.q.hX,d2x1,high.eq,d3x1,bzero,ge8]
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
       ·linarith only[d0x3,lm,h.q.he.1,high.eq,d0x1,g0x0,h.bi,h.q.hv.1,cm,d0x0,ut,h.cz,h.q.hL,h.q.hX,d1x1,ie,d2x1,bzero,ge8]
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
       ·linarith only[d0x3,h.q.hv.1,cm,d0x1,h.q.he.1,g0x0,h.bi,high.eq,lm,d0x0,ut,h.cz,h.q.hL,h.q.hX,d1x1,ie,d2x1,bzero,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.hv.1,high.eq,la,g0x1,h.q.hi,d0x0,h.b0,h.q.he.1,h.so,h.pay.pos,av,bone,h.cz,h.q.hL,h.q.hX,y2,y3,bzero,g0x0]
   ·linarith only[h.so,h.q.hi,av,g0x1,high.eq,h.q.he.1,h.b0,h.pay.pos,g0x0,h.q.hv.1,bone,un,h.cz,d0x1,h.q.hX,y2,y3,bzero,d0x0]
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·linarith only[d1x1,g0x1,h.q.hv.1,h.pay.floor,h.q.he.1,lm,high.w2,h.bi,ie,g0x0,bone,av,h.cz,h.q.hL,h.q.hX,y2,y3,high.eq,d0x0]
    ·rcases splitGap53 h.q.hp (by decide) (85) with d2x0|d2x0
     ·rcases step53 r (170) with d3x0|d3x0
      ·linarith only[h.q.hv.1,h.q.hv.2,d3x0,lm,d1x1,g0x0,high.eq,h.q.ha]
      ·linarith only[d1x3,high.eq,d3x0,g0x1,ie,g0x0,d1x2,h.bi,high.w2,d1x0,ut,h.cz,h.q.hL,h.q.hX,y2,d2x0,y3,bzero,d0x0]
     ·linarith only[d1x3,d1x1,h.q.hi,g0x1,d2x0,d1x2,h.bi,g0x0,high.eq,d1x0,ut,h.cz,h.q.hL,h.q.hX,y2,ie,y3,bzero,d0x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·linarith only[d1x3,g0x1,g0x0,h.q.ha,lm,h.bi,h.q.he.2,d1x1,d2x0,d1x0,ut,h.cz,h.q.hL,h.q.hX,y2,high.eq,y3,bzero,d0x0]
     ·linarith only[d2x0,d1x2,h.q.hi,h.q.he.2,high.w2,d2x1]
    ·linarith only[d1x3,lm,h.q.hv.1,high.eq,d1x1,g0x0,h.bi,g0x1,ie,h.q.he.1,d1x0,ut,h.cz,h.q.hL,h.q.hX,y2,y3,bzero,d0x0]
    ·linarith only[d1x3,g0x1,h.q.he.1,d1x1,ie,high.eq,g0x0,h.bi,h.q.hv.1,lm,d1x0,ut,h.cz,h.q.hL,h.q.hX,y2,y3,bzero,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[h.q.hv.1,g0x1,la,d0x0,h.q.hi,high.eq,h.b0,h.q.he.1,h.so,h.pay.pos,av,bone,h.cz,h.q.hL,h.q.hX,y2,y3,bzero,g0x0]
   ·rcases splitGap53 h.modT (by decide) (0) with d1x0|d1x0
    ·linarith only[h.pay.pos,g0x1,h.q.hi,av,h.q.he.1,high.eq,high.w2,h.b0,h.q.hv.1,g0x0,d1x0,h.so,h.cz,d0x1,d0x2,y2,y3,bzero,d0x0]
    ·linarith only[d1x0,g0x1,h.q.hi,av,h.q.he.1,high.eq,high.w2,h.bi,bone,h.so,un,h.pay.pos,h.cz,d0x1,d0x2,y2,y3,h.q.hv.1,g0x0]
   ·linarith only[d0x0,g0x0,h.q.he.2,lm,ie,high.eq,h.pay.floor,h.bi,h.q.hv.1,cm,high.w2,av,bone,h.cz,h.q.hL,h.q.hX,y2,y3,bzero]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,high.eq,h.q.he.1,h.q.hi,g0x1,lm,h.bi,ie,h.so,h.pay.pos,bone,un,h.cz,h.q.hL,h.q.hX,y2,y3,bzero,g0x0]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
