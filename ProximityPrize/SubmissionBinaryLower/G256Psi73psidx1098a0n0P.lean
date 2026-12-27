import ProximityPrize.SubmissionBinaryLower.WidePrice73
import ProximityPrize.SubmissionBinaryLower.BandChoice73
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false

set_option linter.all false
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
private theorem geFarG256Psi73psidx1098a0n0P {k r w a G i xT H:ℤ}
  (m:(G=H → 4*(k-r+w)=H → 0≤xT) ∧ (k-r+w<0 → a+2*G≤k+2*w ∨ 2*G+r-i≤2*k+2*w)):
  0≤4*(k-r+w) ∨ a+2*G≤k+2*w ∨ 2*G+r-i≤2*k+2*w:=by
 by_cases n:k-r+w<0
 ·exact .inr (m.2 n)
 left
 omega
theorem G256Psi73psidx1098a0n0P:JRulesB72 .d .psi 256 ⟨118583215751424,118583215751424,-179518456319232,31634859647800,71770716032200,-103405575680000,-18960130144712,0,2481229291594,128923466526720,1888561832192,-5700258203520,-42396406547704,1658929512561,4041199346005,0,245398450376⟩ 4003837185050 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero hdz ps73
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  have cashZ : 256≤z ∨ 4*(k-r+w)≤ -3*256 ∨ (4*(k-r+w)= -2*256 ∧ 4*256≤yJ ∧ -4*256≤yW) ∨ (4*(k-r+w)= -256 ∧ 2*256≤yJ) ∨ 0≤4*(k-r+w):=by
    by_cases hz72:z=0
    ·have hh:=jzero rfl hz72
     have hh73:=ps73 rfl hz72
     clear * - hh hb0 hh73
     omega
    have hpz:=h.cz
    clear * - hpz hdz hz72
    omega
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·have mixZ:=pickZero73_0 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
   ·rcases splitGap53 h.modT (by decide) (0) with d1x0|d1x0
    ·linarith only[z0x0,re,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,d1x0,un,h.cz,z0x1,z0x3,d0x3,bzero]
    ·linarith only[z0x0,re,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,bone,un,h.cz,z0x1,z0x3,d0x3,d1x0]
   ·linarith only[z0x0,re,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,bone,un,z0x1,z0x3,d0x4,bzero,d0x3]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[h.so,hz.hw,h.q.he.1,az,d0x0,h.b0,h.q.hv.1,h.q.hv.2,z0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·have mixZ:=pickZero73_1 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·linarith only[d0x1,hz.hw,h.q.hr,ur,d0x0,h.q.hc,bone,erz,d1x1,h.q.hv.1,av,h.cz,h.q.hL,z0x1,d2x1,z0x0]
     ·linarith only[d2x1,hz.hw,h.q.hr,ur,d0x0,h.q.hc,bone,erz,d1x1,h.q.hv.1,av,d0x1,h.q.hL,z0x1,d2x2,z0x0]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·have mixZ:=pickZero73_1 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·linarith only[d1x1,hz.hw,bone,ur,av,h.q.hc,d2x1,erz,d1x0,h.q.hr,h.cz,h.q.hL,z0x1,d3x1,h.q.hv.1,z0x0]
      ·linarith only[d3x1,hz.hw,bone,ur,av,h.q.hc,d2x1,erz,d1x0,h.q.hr,d1x1,h.q.hL,z0x1,d3x2,h.q.hv.1,z0x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·have mixZ:=pickZero73_1 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·linarith only[d0x0,h.limit,ez,re,h.q.he.2,h.q.hc,d1x1,d1x0,ut,h.cz,h.q.hL,z0x1,d3x1,d2x0,bzero,z0x0]
      ·linarith only[d3x1,h.limit,ez,re,h.q.he.2,h.q.hc,d1x1,d1x0,ut,d0x0,h.q.hL,z0x1,d3x2,d2x0,bzero,z0x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      have mixZ:=pickZero73_1 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·linarith only[d0x0,h.q.hi,ez,vr,h.q.hv.2,h.q.hc,d1x1,uv,d1x0,h.cz,h.q.hL,z0x1,d3x1,d2x1,bzero,z0x0]
      ·linarith only[d3x1,h.q.hi,ez,vr,h.q.hv.2,h.q.hc,d1x1,uv,d1x0,d0x0,h.q.hL,z0x1,d3x2,d2x1,bzero,z0x0]
    ·have mixZ:=pickZero73_1 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·linarith only[d1x3,erz,h.q.he.1,h.q.hr,h.q.hc,hz.hw,h.limit,d1x0,ut,h.cz,h.q.hL,z0x1,d2x1,bzero,z0x0]
     ·linarith only[d2x1,erz,h.q.he.1,h.q.hr,h.q.hc,hz.hw,h.limit,d1x0,ut,d1x3,h.q.hL,z0x1,d2x2,bzero,z0x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·have mixZ:=pickZero73_1 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·rcases h.zero66 with d4x0|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d1x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·rcases h.zero67 with d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exfalso;linarith only[d5x0,d1x0]
        ·exfalso;linarith only[d1x1,d5x0]
        ·linarith only[h.q.hr,h.limit,h.q.he.1,h.q.hc,h.q.hv.1,d5x0,erz,d1x0,ut,h.cz,h.q.hL,z0x1,d3x1,bzero,z0x0]
        ·linarith only[h.limit,d5x1,h.q.hr,erz,h.q.hc,ezr,h.q.he.1,d1x0,ut,h.cz,h.q.hL,z0x1,d3x1,bzero,z0x0]
        ·linarith only[d1x3,d5x0,h.q.he.1,h.q.hr,h.q.hc,ezr,av,erz,d1x0,ut,h.cz,h.q.hL,z0x1,d3x1,bzero,z0x0]
        ·linarith only[d5x0,erz,h.q.hc,ezr,h.limit,h.q.he.1,d1x0,ut,h.cz,h.q.hL,z0x1,d3x1,h.q.hr,bzero,z0x0]
        ·linarith only[d5x0,erz,h.limit,h.q.he.1,h.q.hc,ezr,h.q.hr,d1x0,ut,h.cz,h.q.hL,z0x1,d3x1,bzero,z0x0]
       ·rcases h.zero67 with d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exfalso;linarith only[d5x0,d1x0]
        ·exfalso;linarith only[d1x1,d5x0]
        ·linarith only[h.q.hi,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d4x0,d5x0,d1x0,ut,h.cz,h.q.hL,z0x1,d3x1,erz,bzero,z0x0]
        ·linarith only[re,h.q.he.1,h.q.hi,d4x0,erz,h.q.hc,d2x0,d5x0,d1x0,ut,h.cz,h.q.hL,z0x1,d3x1,bzero,z0x0]
        ·linarith only[d1x3,d5x0,d4x0,h.q.he.1,h.q.hc,av,erz,ezr,d1x0,un,h.cz,h.q.hL,z0x1,d3x1,bzero,z0x0]
        ·linarith only[d5x0,d4x0,erz,h.q.he.1,h.q.hc,av,h.q.hi,ezr,d1x0,h.q.hr,h.cz,h.q.hL,z0x1,d3x1,bzero,z0x0]
        ·linarith only[d5x0,d4x0,h.q.hi,erz,h.q.hr,h.q.hc,d2x0,d1x2,d1x0,ut,h.cz,h.q.hL,z0x1,d3x1,bzero,z0x0]
      ·linarith only[d3x1,re,h.q.hi,erz,h.q.hc,d2x0,h.q.he.2,d1x0,ut,d1x3,h.q.hL,z0x1,d3x2,h.limit,bzero,z0x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      have mixZ:=pickZero73_1 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·linarith only[d1x3,vr,ez,erz,h.q.hc,h.q.hi,ut,uv,d1x0,h.cz,h.q.hL,z0x1,d3x1,d2x1,bzero,z0x0]
      ·linarith only[d3x1,vr,ez,erz,h.q.hc,h.q.hi,ut,uv,d1x0,d1x3,h.q.hL,z0x1,d3x2,d2x1,bzero,z0x0]
    ·have mixZ:=pickZero73_1 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·linarith only[d1x3,ut,ezr,erz,h.q.hc,d1x2,h.q.hv.1,d1x0,h.cz,h.q.hL,z0x1,d2x1,bzero,z0x0]
     ·linarith only[d2x1,ut,ezr,erz,h.q.hc,d1x2,h.q.hv.1,d1x0,d1x3,h.q.hL,z0x1,d2x2,bzero,z0x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·have mixZ:=pickZero73_1 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d1x0]
       ·exfalso;linarith only[d4x0,d1x1]
       ·linarith only[h.limit,h.q.hv.1,h.q.hr,h.q.hc,d4x0,h.q.he.1,d1x0,ut,h.cz,h.q.hL,z0x1,d3x1,erz,bzero,z0x0]
       ·linarith only[d4x1,erz,h.q.hr,h.q.he.1,h.q.hc,h.limit,ezr,d1x0,h.q.hv.1,h.cz,h.q.hL,z0x1,d3x1,bzero,z0x0]
       ·linarith only[d1x3,d4x0,h.q.he.1,h.q.hr,h.q.hc,erz,h.q.hi,ezr,d1x0,ut,h.cz,h.q.hL,z0x1,d3x1,bzero,z0x0]
       ·linarith only[d4x0,h.q.he.1,h.q.hr,h.q.hc,erz,h.limit,ezr,d1x0,ut,h.cz,h.q.hL,z0x1,d3x1,bzero,z0x0]
       ·linarith only[d4x0,h.q.he.1,erz,h.q.hc,h.limit,h.q.hr,ezr,d1x0,ut,h.cz,h.q.hL,z0x1,d3x1,bzero,z0x0]
      ·linarith only[d3x1,d0x0,h.q.hi,d2x0,h.q.hc,re,h.q.he.2,d1x0,ut,d1x3,h.q.hL,z0x1,d3x2,h.limit,bzero,z0x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      have mixZ:=pickZero73_1 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·linarith only[d1x3,d0x0,ez,h.q.hi,h.q.hc,vr,h.q.hv.2,uv,d1x0,h.cz,h.q.hL,z0x1,d3x1,d2x1,bzero,z0x0]
      ·linarith only[d3x1,d0x0,ez,h.q.hi,h.q.hc,vr,h.q.hv.2,uv,d1x0,d1x3,h.q.hL,z0x1,d3x2,d2x1,bzero,z0x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·have mixZ:=pickZero73_1 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d1x0]
       ·exfalso;linarith only[d4x0,d1x1]
       ·linarith only[h.q.hv.1,h.q.hr,h.q.hc,h.limit,d4x0,h.q.he.1,d1x0,ut,h.cz,h.q.hL,z0x1,d3x1,erz,bzero,z0x0]
       ·linarith only[d4x1,h.q.he.1,h.q.hr,h.limit,h.q.hc,ezr,erz,d1x0,h.q.hv.1,h.cz,h.q.hL,z0x1,d3x1,bzero,z0x0]
       ·linarith only[d1x3,d4x0,ezr,h.q.hc,erz,h.q.hr,d1x0,ut,h.cz,h.q.hL,z0x1,d3x1,h.q.he.1,bzero,z0x0]
       ·linarith only[d4x0,h.q.hr,d2x0,h.limit,h.q.hc,erz,d1x0,ut,h.cz,h.q.hL,z0x1,d3x1,re,bzero,z0x0]
       ·linarith only[d4x0,erz,h.q.he.1,h.limit,h.q.hc,h.q.hr,d1x0,ut,h.cz,h.q.hL,z0x1,d3x1,ezr,bzero,z0x0]
      ·linarith only[d3x1,erz,d2x0,h.q.hc,re,h.q.he.2,d1x0,ut,d1x3,h.q.hL,z0x1,d3x2,h.limit,bzero,z0x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      have mixZ:=pickZero73_1 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·linarith only[d1x3,erz,ez,h.q.hi,h.q.hc,vr,h.q.hv.2,uv,d1x0,h.cz,h.q.hL,z0x1,d3x1,d2x1,bzero,z0x0]
      ·linarith only[d3x1,erz,ez,h.q.hi,h.q.hc,vr,h.q.hv.2,uv,d1x0,d1x3,h.q.hL,z0x1,d3x2,d2x1,bzero,z0x0]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[h.so,hz.hw,az,d0x0,h.b0,h.q.hv.1,h.q.hv.2,h.q.he.1,z0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·linarith only[d0x1,hz.hw,h.q.hr,ur,av,h.q.hc,bone,d1x1,h.q.hv.1,d0x0,h.cz,h.q.hL,z0x1,d2x1,erz,z0x0]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·linarith only[d1x1,hz.hw,d1x0,ur,h.q.hv.1,h.q.hc,d2x1,erz,h.q.hr,av,h.cz,h.q.hL,z0x1,d3x1,bone,z0x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·linarith only[d0x0,h.limit,ez,re,h.q.he.2,h.q.hc,d1x1,d1x0,ut,h.cz,h.q.hL,z0x1,d3x1,d2x0,bzero,z0x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      have mixZ:=pickZero73_2 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·linarith only[d0x0,h.q.hi,ez,vr,h.q.hv.2,h.q.hc,d1x1,uv,d1x0,h.cz,h.q.hL,z0x1,d3x1,d2x1,bzero,z0x0]
    ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·linarith only[d1x3,erz,h.q.he.1,h.q.hr,h.q.hc,hz.hw,h.limit,d1x0,ut,h.cz,h.q.hL,z0x1,d2x1,bzero,z0x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·linarith only[d1x3,re,h.q.hi,erz,h.q.hc,d2x0,h.q.he.2,d1x0,ut,h.cz,h.q.hL,z0x1,d3x1,h.limit,bzero,z0x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      have mixZ:=pickZero73_2 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·linarith only[d1x3,vr,ez,erz,h.q.hc,h.q.hi,ut,uv,d1x0,h.cz,h.q.hL,z0x1,d3x1,d2x1,bzero,z0x0]
    ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·linarith only[d1x3,ut,ezr,erz,h.q.hc,d1x2,h.q.hv.1,d1x0,h.cz,h.q.hL,z0x1,d2x1,bzero,z0x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·linarith only[d1x3,d0x0,h.q.hi,d2x0,h.q.hc,re,h.q.he.2,d1x0,ut,h.cz,h.q.hL,z0x1,d3x1,h.limit,bzero,z0x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      have mixZ:=pickZero73_2 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·linarith only[d1x3,d0x0,ez,h.q.hi,h.q.hc,vr,h.q.hv.2,uv,d1x0,h.cz,h.q.hL,z0x1,d3x1,d2x1,bzero,z0x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·linarith only[d1x3,erz,d2x0,h.q.hc,re,h.q.he.2,d1x0,ut,h.cz,h.q.hL,z0x1,d3x1,h.limit,bzero,z0x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      have mixZ:=pickZero73_2 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·linarith only[d1x3,erz,ez,h.q.hi,h.q.hc,vr,h.q.hv.2,uv,d1x0,h.cz,h.q.hL,z0x1,d3x1,d2x1,bzero,z0x0]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[h.so,hz.hw,az,d0x0,h.b0,h.q.hv.1,h.q.hv.2,h.q.he.1,z0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·linarith only[d0x1,hz.hw,h.q.hr,ur,av,h.q.hc,bone,d1x1,h.q.hv.1,d0x0,h.cz,h.q.hL,z0x1,d2x1,erz,z0x0]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·linarith only[d1x1,hz.hw,d1x0,ur,h.q.hv.1,h.q.hc,d2x1,erz,h.q.hr,av,h.cz,h.q.hL,z0x1,d3x1,bone,z0x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·linarith only[d0x0,h.limit,ez,re,h.q.he.2,h.q.hc,d1x1,d1x0,ut,h.cz,h.q.hL,z0x1,d3x1,d2x0,bzero,z0x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      have mixZ:=pickZero73_3 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·linarith only[d0x0,h.q.hi,ez,vr,h.q.hv.2,h.q.hc,d1x1,uv,d1x0,h.cz,h.q.hL,z0x1,d3x1,d2x1,bzero,z0x0]
    ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·linarith only[d1x3,erz,h.q.he.1,h.q.hr,h.q.hc,hz.hw,h.limit,d1x0,ut,h.cz,h.q.hL,z0x1,d2x1,bzero,z0x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·linarith only[d1x3,re,h.q.hi,erz,h.q.hc,d2x0,h.q.he.2,d1x0,ut,h.cz,h.q.hL,z0x1,d3x1,h.limit,bzero,z0x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      have mixZ:=pickZero73_3 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·linarith only[d1x3,vr,ez,erz,h.q.hc,h.q.hi,ut,uv,d1x0,h.cz,h.q.hL,z0x1,d3x1,d2x1,bzero,z0x0]
    ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·linarith only[d1x3,ut,ezr,erz,h.q.hc,d1x2,h.q.hv.1,d1x0,h.cz,h.q.hL,z0x1,d2x1,bzero,z0x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·linarith only[d1x3,d0x0,h.q.hi,d2x0,h.q.hc,re,h.q.he.2,d1x0,ut,h.cz,h.q.hL,z0x1,d3x1,h.limit,bzero,z0x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      have mixZ:=pickZero73_3 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·linarith only[d1x3,d0x0,ez,h.q.hi,h.q.hc,vr,h.q.hv.2,uv,d1x0,h.cz,h.q.hL,z0x1,d3x1,d2x1,bzero,z0x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·linarith only[d1x3,erz,d2x0,h.q.hc,re,h.q.he.2,d1x0,ut,h.cz,h.q.hL,z0x1,d3x1,h.limit,bzero,z0x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      have mixZ:=pickZero73_3 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·linarith only[d1x3,erz,ez,h.q.hi,h.q.hc,vr,h.q.hv.2,uv,d1x0,h.cz,h.q.hL,z0x1,d3x1,d2x1,bzero,z0x0]
  ·rcases cashZ with d0x0|d0x0|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|d0x0
   ·have mixZ:=pickZero73_4 (by decide) z0x0 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[d0x0,ez,kwz,h.q.hc,h.q.hi,kz,h.pay.pos,uk,bone,h.q.hL,z0x1,d1x2,uv,bzero,z0x0]
    ·linarith only[d0x0,ez,kwz,h.q.hc,h.q.hi,kz,h.pay.pos,uk,bone,h.q.hL,z0x1,d1x2,uv,bzero,z0x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.fix with d3x0|⟨d3x0,d3x1,d3x2⟩
      ·rcases splitGap53 h.q.hp (by decide) (63) with d4x0|d4x0
       ·exfalso;linarith only[kwz,d4x0,h.q.hv.1,ez,d1x0]
       ·rcases splitMultiple53 hb0 (by decide) (-3) with d5x0|d5x0
        ·linarith only[h.q.he.2,d0x0,ut,h.q.hc,h.q.hi,h.q.hK,h.pay.pos,d3x0,d2x0,kwz,h.q.hL,z0x1,d1x1,bzero,d5x0]
        ·rcases h.zeros60 with ⟨d6x0,d6x1⟩|⟨d6x0,d6x1⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩
         ·exfalso;linarith only[d6x0,d3x0]
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d7x0|d7x0
          ·rcases step53 r (128) with d8x0|d8x0
           ·linarith only[d3x0,d8x0,d0x0,d2x0,h.q.hc,h.q.hK,h.q.hi,h.pay.pos,ut,d4x0,h.q.hL,z0x1,d1x1,bzero]
           ·linarith only[d2x0,h.q.he.2,d0x0,ay,h.q.hc,d6x1,h.q.hi,h.pay.pos,d3x0,ut,d8x0,h.q.hL,z0x1,d1x1,d7x0,bzero,d5x0]
          ·rcases step53 k (0) with d8x0|d8x0
           ·rcases step53 r (128) with d9x0|d9x0
            ·linarith only[d2x0,d0x0,d9x0,h.q.hc,d3x0,h.q.hi,h.pay.pos,uk,ut,d4x0,h.q.hL,z0x1,d1x1,bzero]
            ·linarith only[d8x0,h.so,ez,d0x0,h.q.hv.1,h.q.hc,h.b0,h.pay.pos,d3x0,ut,d9x0,h.q.hL,z0x1,d1x1,bzero,d5x0]
           ·linarith only[d2x0,ez,d0x0,h.q.hi,h.q.hc,d8x0,h.pay.pos,d3x0,ut,d4x0,h.q.hL,z0x1,d1x1,bzero]
         ·linarith only[ez,h.q.hi,h.so,d0x0,h.q.hc,h.b0,d6x2,h.pay.floor,d3x0,ut,d6x1,h.q.hL,z0x1,d1x1,h.q.he.2,bzero,d1x0]
         ·linarith only[d6x3,h.q.hi,h.so,d0x0,h.q.hc,h.b0,d6x2,d2x0,d3x0,ut,d6x1,h.q.hL,z0x1,d1x1,h.q.he.2,bzero,d1x0]
         ·linarith only[ez,h.q.hi,h.so,d0x0,h.q.hc,h.b0,d6x2,h.pay.floor,d3x0,ut,d6x1,h.q.hL,z0x1,d1x1,h.q.he.2,bzero,d1x0]
         ·linarith only[h.q.he.2,d2x0,h.so,d0x0,h.q.hc,h.b0,d6x3,d6x2,d3x0,ut,d6x1,h.q.hL,z0x1,d1x1,h.q.hi,bzero,d1x0]
         ·linarith only[h.q.he.2,h.q.hi,h.so,d0x0,h.q.hc,h.b0,d6x3,d6x2,d3x0,ut,d6x1,h.q.hL,z0x1,d1x1,ez,bzero,d1x0]
      ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
       ·rcases splitGap53 h.q.hp (by decide) (63) with d5x0|d5x0
        ·exfalso;linarith only[kwz,h.q.hv.1,d5x0,ez,d1x0]
        ·rcases splitGap53 h.modT (by decide) (0) with d6x0|d6x0
         ·exfalso;linarith only[d3x0,d4x0,d6x0]
         ·linarith only[d6x0,un,h.q.hK,d0x0,d2x0,h.q.hc,h.q.hi,h.pay.pos,bone,d5x0,h.q.hL,z0x1,d1x1,h.q.he.2]
       ·rcases splitGap53 h.q.hp (by decide) (63) with d5x0|d5x0
        ·exfalso;linarith only[kwz,ez,d5x0,h.q.hv.1,d1x0]
        ·linarith only[d4x2,d5x0,d0x0,bone,h.q.hc,d4x4,d3x2,ut,d2x0,ez,h.q.hL,z0x1,d1x1,um,h.q.he.2,d1x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases h.neg hz with d3x0|⟨d3x0,d3x1⟩
      ·linarith only[d3x0,ez,d0x0,h.q.hi,h.q.hc,h.b0,h.so,h.pay.pos,uv,d2x4,h.q.hL,z0x1,d1x1,d2x0,bzero,d1x0]
      ·rcases splitGap53 h.q.hp (by decide) (64) with d4x0|d4x0
       ·exfalso;linarith only[d2x0,d3x1,ve,d4x0,d1x0]
       ·linarith only[ez,d2x4,d0x0,h.q.hi,h.q.hc,ut,h.pay.pos,uv,d4x0,h.q.hL,z0x1,d1x1,bzero,kz]
   ·have mixZ:=pickZero73_4 (by decide) z0x0 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d1x0,d0x0]
    ·exfalso;linarith only[d1x0,d0x0]
    ·linarith only[ez,kwz,h.q.hc,h.q.hi,kz,h.pay.pos,uk,bone,h.cz,h.q.hL,z0x1,d1x1,uv,bzero,d0x0]
   ·linarith only[ez,kwz,h.q.hc,h.q.hi,kz,h.pay.pos,uk,bone,h.cz,h.q.hL,z0x1,d0x2,uv,d0x0,bzero]
   ·have mixZ:=pickZero73_4 (by decide) z0x0 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[ez,kwz,h.q.hc,h.q.hi,kz,h.pay.pos,uk,bone,h.cz,h.q.hL,z0x1,d1x2,uv,z0x0,bzero]
    ·linarith only[d1x1,ez,kwz,h.q.hc,h.q.hi,kz,h.pay.pos,uk,bone,h.q.hL,z0x1,d1x2,uv,z0x0,bzero]
    ·exfalso;linarith only[d0x0,d1x0]
   ·exfalso;linarith only[d0x0,z0x0]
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
   ·rcases geFarG256Psi73psidx1098a0n0P more with d1x0|d1x0|d1x0
    ·rcases costs53 mix hp with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[h.so,d1x0,ie,h.q.hi,h.q.hv.2,h.q.hc,h.b0,d0x0,h.pay.pos,uv,bone,h.cz,h.q.hL,z0x1,d2x1,bzero,hg]
     ·linarith only[h.so,d1x0,ie,h.q.hi,h.q.hv.2,h.q.hc,h.b0,d0x0,h.pay.pos,uv,bone,h.cz,h.q.hL,z0x1,d2x2,bzero,hg]
     ·exfalso;linarith only[z0x0,d2x0]
     ·exfalso;linarith only[z0x0,d2x0]
    ·rcases costs53 mix hp with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[d1x0,h.so,d0x0,h.q.hi,av,h.q.hc,h.b0,ie,h.q.hv.2,h.pay.pos,uv,bone,h.cz,h.q.hL,z0x1,d2x1,bzero,hg]
     ·linarith only[h.so,d2x0,ie,d0x0,h.q.hi,h.q.hv.2,h.q.hc,h.b0,h.pay.pos,uv,bone,h.cz,h.q.hL,z0x1,d2x2,bzero,hg]
     ·exfalso;linarith only[z0x0,d2x0]
     ·exfalso;linarith only[z0x0,d2x0]
    ·rcases costs53 mix hp with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[h.so,d1x0,h.q.hv.2,h.q.hi,h.q.hc,h.b0,ie,d0x0,h.pay.pos,uv,bone,h.cz,h.q.hL,z0x1,d2x1,bzero,hg]
     ·linarith only[h.so,z0x0,ie,h.q.hi,h.q.hv.2,h.q.hc,h.b0,d1x0,h.pay.pos,uv,bone,h.cz,h.q.hL,z0x1,d2x2,bzero,hg]
     ·exfalso;linarith only[z0x0,d2x0]
     ·exfalso;linarith only[z0x0,d2x0]
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[z0x0,d0x0,ie,h.so,h.q.hi,h.q.hc,h.b0,h.q.he.1,av,h.pay.pos,bone,un,h.cz,h.q.hL,z0x1,d1x1,bzero,hg]
    ·linarith only[h.so,z0x0,ie,h.q.he.1,h.q.hi,h.q.hc,h.b0,av,d0x0,h.pay.pos,bone,un,h.cz,h.q.hL,z0x1,d1x2,bzero,hg]
    ·exfalso;linarith only[z0x0,d1x0]
    ·exfalso;linarith only[z0x0,d1x0]
  ·rcases hf with d0x0|d0x0
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[z0x0,d1x0]
    ·linarith only[h.so,z0x0,h.q.hv.2,h.q.hi,h.q.hc,h.b0,ie,d0x0,h.pay.pos,uv,bone,h.cz,h.q.hL,z0x1,d1x2,bzero,hg]
    ·exfalso;linarith only[z0x0,d1x0]
    ·exfalso;linarith only[z0x0,d1x0]
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[z0x0,d1x0]
    ·linarith only[h.so,z0x0,ie,h.q.he.1,h.q.hi,h.q.hc,h.b0,av,d0x0,h.pay.pos,bone,un,h.cz,h.q.hL,z0x1,d1x2,bzero,hg]
    ·exfalso;linarith only[z0x0,d1x0]
    ·exfalso;linarith only[z0x0,d1x0]
  ·rcases hf with d0x0|d0x0
   ·rcases id hp with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exfalso;linarith only[d1x0,z0x0]
    ·rcases costs53 mix hp with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d2x0,z0x0]
     ·exfalso;linarith only[d2x1,z0x0]
     ·linarith only[h.pay.pos,h.so,d0x0,ie,h.q.hi,h.q.hc,h.b0,hg,h.q.hv.2,uv,bone,h.cz,d1x1,z0x2,d2x2,bzero,z0x0]
     ·exfalso;linarith only[d1x0,d2x0]
    ·rcases costs53 mix hp with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d2x0,d1x0]
     ·exfalso;linarith only[d2x1,d1x0]
     ·exfalso;linarith only[d2x0,d1x0]
     ·linarith only[h.pay.pos,h.so,d0x0,ie,h.q.hi,h.q.hc,h.b0,hg,h.q.hv.2,uv,bone,h.cz,h.q.hL,z0x2,d2x1,bzero,d1x0]
   ·rcases id hp with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exfalso;linarith only[d1x0,z0x0]
    ·rcases costs53 mix hp with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d2x0,z0x0]
     ·exfalso;linarith only[d2x1,z0x0]
     ·rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
      ·linarith only[h.pay.pos,h.so,d0x0,av,ie,h.q.hi,h.q.hc,h.b0,h.q.he.1,hg,d3x0,un,h.cz,d1x1,z0x2,d2x2,bzero,d1x0]
      ·linarith only[d3x0,h.so,d0x0,bone,ie,h.q.hi,h.q.hc,h.b0,h.q.he.1,hg,un,h.pay.pos,h.cz,d1x1,z0x2,d2x2,av,d1x0]
     ·exfalso;linarith only[d1x0,d2x0]
    ·rcases costs53 mix hp with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d2x0,d1x0]
     ·exfalso;linarith only[d2x1,d1x0]
     ·exfalso;linarith only[d2x0,d1x0]
     ·linarith only[h.pay.floor,d0x0,av,ie,h.q.hi,hw,her,cm,h.q.he.2,bone,un,h.cz,h.q.hL,z0x2,d2x1,bzero,d1x0]
  ·rcases hf with d0x0|d0x0
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d1x0,z0x0]
    ·exfalso;linarith only[d1x1,z0x0]
    ·exfalso;linarith only[d1x0,z0x0]
    ·linarith only[hw,h.pay.floor,ie,av,h.q.hi,h.q.hc,d0x0,hg,h.q.hv.2,uv,bone,h.cz,h.q.hL,z0x2,d1x1,bzero,z0x0]
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d1x0,z0x0]
    ·exfalso;linarith only[d1x1,z0x0]
    ·exfalso;linarith only[d1x0,z0x0]
    ·linarith only[h.pay.floor,d0x0,av,ie,her,h.q.he.2,hw,cm,h.q.hi,bone,un,h.cz,h.q.hL,z0x2,d1x1,bzero,z0x0]
  ·rcases hf with d0x0|d0x0
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d1x0,z0x0]
    ·exfalso;linarith only[d1x1,z0x0]
    ·exfalso;linarith only[d1x0,z0x0]
    ·linarith only[hw,h.pay.floor,ie,av,h.q.hi,h.q.hc,d0x0,hg,h.q.hv.2,uv,bone,h.cz,h.q.hL,z0x1,d1x1,bzero,z0x0]
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d1x0,z0x0]
    ·exfalso;linarith only[d1x1,z0x0]
    ·exfalso;linarith only[d1x0,z0x0]
    ·linarith only[z0x0,h.pay.floor,ie,bone,d0x0,her,h.q.he.2,av,cm,hw,h.q.hi,un,h.cz,h.q.hL,z0x1,d1x1,bzero]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  rcases h.step hg with g0x0|g0x0
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) g0x0 cost mix jetCost (by decide) (by decide) (by decide)
   simp only[TSpec62,psiSpec,JSpec72,dSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     have d2x0:=d0x0
     obtain ⟨d3x0,d3x1⟩:=mixCell
     linarith only[hk,h.q.he.1,h.so,h.q.hi,d0x0,h.q.hc,h.b0,ie,av,h.pay.pos,bone,un,h.cz,wax0,wax1,d3x1,lmu,bzero,hg]
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      have d3x0:=d0x0
      obtain ⟨d4x0,d4x1⟩:=mixCell
      linarith only[h.so,hk,h.q.hv.2,h.q.hi,d0x0,h.q.hc,h.b0,ie,h.pay.pos,uv,bone,h.cz,wax0,wax1,d4x1,lmu,bzero,hg]
     ·have d2x0:=d0x0
      have d3x0:=d0x0
      obtain ⟨d4x0,d4x1⟩:=mixCell
      linarith only[h.so,d1x0,h.q.hv.2,h.q.hi,hk,h.q.hc,h.b0,h.pay.pos,uv,bone,h.cz,ie,wax1,d4x1,wax0,d3x0,bzero,hg]
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     have d2x0:=d0x0
     obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
     linarith only[hk,h.q.he.1,h.so,h.q.hi,h.q.hc,h.b0,ie,av,h.pay.pos,bone,un,h.cz,wax3,wax0,hg,d3x3,d2x0,bzero,wax1]
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      have d3x0:=d0x0
      obtain ⟨d4x0,d4x1,d4x2,d4x3⟩:=mixCell
      linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,ie,h.pay.pos,uv,bone,h.cz,wax3,wax0,hg,d4x3,d3x0,bzero,wax1]
     ·have d2x0:=d0x0
      have d3x0:=d0x0
      obtain ⟨d4x0,d4x1,d4x2,d4x3⟩:=mixCell
      linarith only[h.so,h.q.hv.2,h.q.hi,hk,h.q.hc,h.b0,ie,h.pay.pos,uv,bone,h.cz,wax3,wax0,hg,d4x3,d1x0,d3x0,bzero]
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     have d2x0:=d0x0
     obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
     linarith only[hk,h.q.he.1,h.so,h.q.hi,wax0,h.q.hc,h.b0,ie,av,h.pay.pos,bone,un,h.cz,hg,d0x0,d3x3,lmu,bzero,wax3]
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      have d3x0:=d0x0
      obtain ⟨d4x0,d4x1,d4x2,d4x3⟩:=mixCell
      linarith only[h.so,hk,h.q.hv.2,h.q.hi,wax0,h.q.hc,h.b0,ie,h.pay.pos,uv,bone,h.cz,hg,d0x0,d4x3,lmu,bzero,wax3]
     ·have d2x0:=d0x0
      have d3x0:=d0x0
      obtain ⟨d4x0,d4x1,d4x2,d4x3⟩:=mixCell
      linarith only[h.so,h.q.hv.2,h.q.hi,wax0,h.q.hc,h.b0,ie,h.pay.pos,uv,bone,h.cz,hg,hk,d4x3,d1x0,d3x0,bzero,wax3]
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     have d2x0:=d0x0
     obtain ⟨d3x0,d3x1,d3x2⟩:=mixCell
     linarith only[hk,re,h.so,h.q.hi,d0x0,g0x0,h.b0,ie,av,h.pay.pos,bone,uk,h.cz,rv,cm,d3x2,lmu,bzero,wax2]
    ·have d1x0:=d0x0
     have d2x0:=d0x0
     obtain ⟨d3x0,d3x1,d3x2⟩:=mixCell
     obtain ⟨d4x0,d4x1,d4x2⟩:=jetCell
     rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
     ·rcases splitGap53 h.modT (by decide) (0) with d6x0|d6x0
      ·linarith only[hk,h.q.hs,h.q.he.1,d5x0,g0x0,h.q.hr,h.q.hi,h.pay.pos,d6x0,h.cz,d3x2,wax0,ur,cm,bzero,wax2]
      ·linarith only[hk,h.q.hs,h.q.he.1,d6x0,d5x0,g0x0,h.q.hi,h.pay.pos,bone,un,h.cz,d3x2,wax0,h.q.hr,cm,wax2]
     ·have vr:=hv d5x0
      linarith only[h.so,hk,g0x0,h.b0,h.q.hi,ie,h.pay.pos,uv,d5x4,h.cz,d3x2,wax0,rv,d5x0,cm,bzero,wax2]
  ·obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
   obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y3:=rest3 (by omega)
   simp only[JSpec72,dSpec] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with d0x0|d0x0
   ·rcases nu2 with d1x0|d1x0
    ·rcases nu with d2x0|d2x0
     ·linarith only[hk,h.q.he.1,h.so,h.q.hi,d0x0,av,h.b0,ie,cm,h.pay.pos,bone,un,h.cz,y2,y,hL,lmu3,d2x0,d1x0,bzero,g0x0]
     ·linarith only[cm,hk,d2x0,h.q.he.1,d0x0,h.so,h.b0,bone,ie,h.q.hi,un,h.cz,y,h.pay.pos,lmu3,lmu,y2,av,d1x0,bzero,g0x0]
    ·rcases nu with d2x0|d2x0
     ·linarith only[cm,hk,d1x0,h.q.he.1,d0x0,h.so,h.b0,bone,ie,h.q.hi,un,h.cz,y2,h.pay.pos,lmu3,rv,y,av,d2x0,bzero,g0x0]
     ·linarith only[cm,hk,ur,d1x0,d0x0,h.so,h.b0,bone,ie,h.q.hi,uv,h.cz,y2,h.pay.pos,rv,y,d2x0,av,lmu3,bzero,g0x0]
   ·rcases nearDiv53 nuq3 with d1x0|⟨d1x0,d1x1⟩
    ·rcases nu2 with d2x0|d2x0
     ·rcases nu with d3x0|d3x0
      ·linarith only[cm,hk,d0x0,h.q.he.1,d2x0,h.so,h.b0,h.q.hi,ie,bone,un,h.cz,h.pay.pos,lmu2,y,y2,d3x0,av,lmu3,bzero,g0x0]
      ·linarith only[cm,hk,d0x0,h.q.he.1,d2x0,h.so,h.b0,bone,ie,h.q.hi,un,h.cz,y,h.pay.pos,lmu2,lmu3,y2,av,d3x0,bzero,g0x0]
     ·rcases nu with d3x0|d3x0
      ·linarith only[cm,hk,h.q.hv.2,d0x0,d3x0,h.so,h.b0,bone,ie,h.q.hi,un,h.cz,y2,h.pay.pos,lmu,d1x0,y,av,d2x0,bzero,g0x0]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d0x0,ie,h.b0,cm,h.pay.pos,uv,bone,h.cz,y2,d1x0,y,lmu3,d3x0,d2x0,bzero,g0x0]
    ·rcases nu2 with d2x0|d2x0
     ·rcases nu with d3x0|d3x0
      ·linarith only[d1x0,h.q.he.1,lmu2,h.q.hi,d2x0,av,h.b0,ie,cm,h.pay.pos,bone,un,h.cz,h.so,y,y2,d3x0,hk,bzero,g0x0]
      ·linarith only[cm,d1x0,d3x0,h.q.he.1,d2x0,h.so,h.b0,bone,lmu2,h.q.hi,un,h.cz,ie,h.pay.pos,y,y2,av,hk,bzero,g0x0]
     ·rcases nu with d3x0|d3x0
      ·linarith only[cm,rv,d2x0,h.q.he.1,d3x0,h.so,h.b0,bone,lmu,h.q.hi,un,h.cz,ie,h.pay.pos,y,y2,av,hk,bzero,g0x0]
      ·linarith only[h.so,d1x0,h.q.hi,ie,h.b0,cm,h.pay.pos,uv,bone,h.cz,hk,y2,rv,y,d3x0,ur,d2x0,bzero,g0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog ps73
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
  ·have fresh73:4*(k-r+w)≤2*256 ∨ 4*(k-r+w)=3*256 ∧ -3*256≤yW ∨ 4*256≤4*(k-r+w):=by
     have hh73:=ps73 rfl rfl g0x0
     clear * - hh73 hb0
     omega
   have oneAll:=mainBands73 (by decide) (one g0x0) (mainY g0x0) (mainJ g0x0)
   simp only[JSpec72,dSpec,TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at oneAll
   rcases oneAll with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩
   ·exfalso;linarith only[hw,high.eq,h.b0,h.q.hv.2,h.q.hv.1,h.so,h.q.ha,wax0,hg]
   ·exfalso;linarith only[h.q.hv.1,h.q.ha,h.q.hv.2,wax0,h.b0,hw,h.so,high.eq,hg]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    linarith only[hw,av,h.q.hv.1,bone,ie,h.so,h.q.hc,h.b0,h.q.ha,hg,high.eq,h.pay.pos,h.cz,wax1,wax2,d0x2,bzero,wax0]
   ·rcases fresh73 with d0x0|⟨d0x0,d0x1⟩|d0x0
    ·exfalso;linarith only[d0x0,wax0]
    ·linarith only[ie,high.eq,av,h.so,h.q.he.1,h.q.hi,h.q.hc,h.b0,h.pay.pos,hg,bone,un,h.cz,h.q.hL,wax1,d0x1,bzero,wax0]
    ·exfalso;linarith only[wax0,d0x0]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=jetCell
    obtain ⟨d1x0,d1x1,d1x2,d1x3⟩:=mixCell
    linarith only[h.b0,high.eq,h.so,h.q.he.1,h.q.hi,h.q.hc,ie,h.pay.pos,av,bone,un,h.cz,wax1,wax3,d1x3,hg,bzero,wax0]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    rcases splitGap53 h.modT (by decide) (0) with d1x0|d1x0
    ·rcases splitGap53 h.q.hp (by decide) (89) with d2x0|d2x0
     ·rcases step53 k (165) with d3x0|d3x0
      ·exfalso;linarith only[high.eq,h.q.hv.1,h.q.hv.2,h.q.ha,h.so,h.b0,hg,d3x0,wax0]
      ·rcases step53 i (0) with d4x0|d4x0
       ·exfalso;linarith only[la,h.b0,d4x0,h.q.he.2,high.eq,h.q.ha,hg,d2x0,h.q.hv.1,wax0]
       ·linarith only[h.pay.pos,d4x0,ie,high.eq,h.q.hc,d3x0,h.q.ha,hg,h.q.hv.2,av,d1x0,h.cz,h.q.hL,wax2,d0x2,bzero,wax0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
       ·rcases h.highCash64 high with ⟨d5x0,d5x1⟩|d5x0|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
        ·exfalso;linarith only[d5x0,d4x0,d1x0]
        ·linarith only[high.eq,d2x0,h.pay.pos,h.q.he.1,h.q.hi,g0x0,d4x0,cm,d3x0,d1x0,h.cz,h.q.hL,wax2,d0x2,d5x0,bzero,wax0]
        ·linarith only[d1x0,high.eq,h.q.he.1,h.so,h.q.hi,h.q.hc,h.b0,hg,h.pay.pos,d4x0,d5x1,h.cz,h.q.hL,wax2,d0x2,d3x0,bzero,wax0]
        ·linarith only[h.pay.floor,h.q.he.2,high.eq,h.so,h.q.hv.2,h.q.hc,h.b0,d5x2,hg,d4x0,d1x0,h.cz,h.q.hL,wax2,d0x2,h.q.hv.1,bzero,wax0]
       ·rcases splitGap53 h.q.hp (by decide) (90) with d5x0|d5x0
        ·linarith only[h.b0,high.eq,h.pay.pos,d4x2,h.q.hi,h.q.hc,h.so,d5x0,hg,um,d1x0,h.cz,h.q.hL,wax2,d0x2,d3x0,bzero,wax0]
        ·linarith only[h.pay.pos,d5x0,h.so,d3x0,g0x0,h.q.he.1,um,h.b0,h.q.hi,d1x0,h.cz,h.q.hL,wax2,d0x2,cm,bzero,wax0]
      ·linarith only[cm,high.eq,d2x0,h.pay.pos,ie,g0x0,d3x1,h.q.hi,uv,d1x0,h.cz,h.q.hL,wax2,d0x2,d3x0,bzero,wax0]
    ·rcases splitGap53 h.q.hp (by decide) (89) with d2x0|d2x0
     ·linarith only[la,h.b0,bone,h.so,high.eq,h.q.hc,h.q.ha,h.pay.pos,hg,d1x0,un,d2x0,h.cz,h.q.hL,wax2,d0x2,av,wax0]
     ·linarith only[ie,d2x0,h.pay.pos,h.q.he.2,cm,g0x0,h.b0,un,d1x0,bone,h.cz,h.q.hL,wax2,d0x2,h.so,h.q.hi,wax0]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exfalso;linarith only[d0x0,d1x0]
     ·obtain ⟨d2x0,d2x1,d2x2,_⟩:=mixCell
      linarith only[d0x1,cm,high.eq,ie,bone,g0x0,lm,d0x0,high.w2,av,h.cz,wax1,wax2,d2x2,uv,h.q.hi,wax0]
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=mixCell
     rcases splitGap53 h.q.hp (by decide) (85) with d2x0|d2x0
     ·rcases step53 r (170) with d3x0|d3x0
      ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,d0x1,d3x0,lm,hg,high.eq,h.q.ha]
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases step53 p (798) with d5x0|d5x0
        ·exfalso;linarith only[d0x3,high.eq,h.q.hv.2,h.q.hv.1,g0x0,d0x1,h.q.he.2,d5x0,d2x0,wax0]
        ·rcases step53 k (213) with d6x0|d6x0
         ·linarith only[high.eq,d2x0,d6x0,h.q.hv.2,d3x0,g0x0,cm,d5x0,d0x2,d0x0,ut,h.cz,wax1,wax2,d1x2,bzero,wax0]
         ·rcases step53 p (834) with d7x0|d7x0
          ·linarith only[d0x3,d2x0,d7x0,av,h.q.he.2,hg,h.q.hc,d6x0,high.eq,d0x0,un,h.cz,wax1,wax2,d1x2,bzero,wax0]
          ·linarith only[high.eq,d2x0,av,h.q.ha,d0x2,g0x0,cm,d7x0,d3x0,d0x0,d4x0,h.cz,wax1,wax2,d1x2,bzero,wax0]
       ·exfalso;linarith only[high.eq,d4x0,d4x1,high.w2,hg,h.q.hv.2,d2x0,h.q.he.2]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·linarith only[d0x3,high.eq,d3x0,h.q.he.1,h.q.hi,g0x0,d0x1,cm,d0x0,ut,h.cz,wax1,wax2,d1x2,d2x0,bzero,wax0]
      ·linarith only[d0x3,ie,d3x0,high.eq,g0x0,h.q.hi,cm,d2x0,uv,d0x0,h.cz,wax1,wax2,d1x2,d3x1,bzero,wax0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·obtain ⟨d2x0,d2x1,d2x2,_⟩:=mixCell
      rcases step53 k (213) with d3x0|d3x0
      ·exfalso;linarith only[lm,d1x0,g0x0,h.q.he.2,d0x1,d3x0,high.eq,wax0]
      ·rcases step53 p (834) with d4x0|d4x0
       ·rcases step53 a (0) with d5x0|d5x0
        ·exfalso;linarith only[d0x3,d3x0,high.eq,d5x0,d0x2,g0x0,d1x0,h.q.he.2,wax0,d4x0]
        ·linarith only[d0x3,high.eq,h.q.he.2,d5x0,cm,g0x0,d3x0,d1x0,d0x0,ut,h.cz,wax1,wax2,d2x2,h.q.hi,bzero,wax0]
       ·linarith only[d3x0,hg,d4x0,h.q.hi,d0x2,h.q.hc,av,h.q.ha,high.eq,d0x0,d1x0,h.cz,wax1,wax2,d2x2,bzero,wax0]
     ·exfalso;linarith only[h.q.hi,d0x2,high.w2,h.q.he.2,d1x0,d1x1]
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=mixCell
     linarith only[d0x3,h.q.hi,h.q.he.1,high.eq,lm,g0x0,d0x1,cm,d0x0,ut,h.cz,wax1,wax2,d1x2,ie,bzero,wax0]
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=mixCell
     linarith only[d0x3,h.q.he.1,cm,d0x1,high.eq,g0x0,h.q.hi,lm,d0x0,ut,h.cz,wax1,wax2,d1x2,ie,bzero,wax0]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exfalso;linarith only[d0x0,d1x0]
      ·obtain ⟨d2x0,d2x1⟩:=mixCell
       linarith only[d0x1,cm,ie,high.eq,g0x0,bone,d0x0,high.w2,lm,av,h.cz,h.q.hL,y7,d2x1,uv,h.q.hi,wax0]
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      rcases splitGap53 h.q.hp (by decide) (85) with d2x0|d2x0
      ·linarith only[d0x3,high.eq,high.w2,lm,h.q.hv.1,g0x0,cm,d0x0,ut,h.cz,h.q.hL,y7,d1x1,d2x0,bzero,wax0]
      ·linarith only[d0x3,d0x1,h.q.hi,cm,d0x2,g0x0,ie,high.eq,d0x0,ut,h.cz,h.q.hL,y7,d1x1,d2x0,bzero,wax0]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·obtain ⟨d2x0,d2x1⟩:=mixCell
       linarith only[d0x3,cm,h.q.ha,lm,g0x0,h.q.hi,d0x1,d1x0,d0x0,ut,h.cz,h.q.hL,y7,d2x1,high.eq,bzero,wax0]
      ·exfalso;linarith only[h.q.hi,d0x2,high.w2,h.q.he.2,d1x0,d1x1]
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      linarith only[d0x3,h.q.hi,h.q.he.1,high.eq,lm,g0x0,d0x1,cm,d0x0,ut,h.cz,h.q.hL,y7,d1x1,ie,bzero,wax0]
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      linarith only[d0x3,h.q.hi,cm,d0x1,h.q.he.1,g0x0,high.eq,lm,d0x0,ut,h.cz,h.q.hL,y7,d1x1,ie,bzero,wax0]
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exfalso;linarith only[d0x0,d1x0]
      ·obtain ⟨d2x0,d2x1⟩:=mixCell
       linarith only[d0x1,cm,ie,high.eq,g0x0,bone,d0x0,high.w2,av,lm,h.cz,h.q.hL,wax1,d2x1,uv,h.q.hi,ge8]
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      linarith only[d0x3,high.eq,d0x1,lm,h.q.he.1,g0x0,cm,h.q.hi,high.w2,d0x0,ut,h.cz,h.q.hL,wax1,d1x1,bzero,ge8]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·obtain ⟨d2x0,d2x1⟩:=mixCell
       linarith only[d0x3,h.q.hi,cm,h.q.ha,g0x0,lm,d0x1,d1x0,d0x0,ut,h.cz,h.q.hL,wax1,d2x1,high.eq,bzero,ge8]
      ·exfalso;linarith only[high.w2,d0x2,h.q.hi,h.q.he.2,d1x0,d1x1]
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      linarith only[d0x3,lm,h.q.he.1,high.eq,d0x1,g0x0,h.q.hi,cm,d0x0,ut,h.cz,h.q.hL,wax1,d1x1,ie,bzero,ge8]
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      linarith only[d0x3,h.q.hi,cm,d0x1,h.q.he.1,g0x0,high.eq,lm,d0x0,ut,h.cz,h.q.hL,wax1,d1x1,ie,bzero,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[av,high.eq,h.q.he.1,g0x1,h.q.hi,d0x0,h.b0,ie,h.so,h.pay.pos,bone,un,h.cz,h.q.hL,y,y2,bzero,g0x0]
   ·linarith only[h.so,h.q.hi,av,g0x1,high.eq,h.q.he.1,h.b0,h.pay.pos,g0x0,ie,bone,un,h.cz,d0x1,y,y2,bzero,d0x0]
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·linarith only[d1x1,g0x1,high.w2,lm,av,ie,g0x0,high.eq,bone,h.q.hi,h.cz,h.q.hL,y,y2,uv,d1x0,d0x0]
    ·linarith only[d1x3,h.q.he.1,h.q.hi,g0x1,lm,high.eq,d1x1,g0x0,d1x0,ut,h.cz,h.q.hL,y,y2,high.w2,bzero,d0x0]
    ·linarith only[d1x3,g0x1,g0x0,high.w5,high.w2,h.q.hi,ie,ut,uv,d1x0,h.cz,h.q.hL,y,y2,high.eq,bzero,d0x0]
    ·linarith only[d1x3,h.q.hi,g0x0,high.eq,lm,d1x1,h.q.he.1,g0x1,d1x0,ut,h.cz,h.q.hL,y,y2,ie,bzero,d0x0]
    ·linarith only[d1x3,g0x1,h.q.hi,d1x1,high.eq,h.q.he.1,g0x0,lm,d1x0,ut,h.cz,h.q.hL,y,y2,ie,bzero,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[av,g0x1,h.q.he.1,d0x0,h.q.hi,high.eq,h.b0,ie,h.so,h.pay.pos,bone,un,h.cz,h.q.hL,y,y2,bzero,g0x0]
   ·rcases splitGap53 h.modT (by decide) (0) with d1x0|d1x0
    ·linarith only[h.pay.pos,g0x1,h.q.hi,av,h.q.he.1,high.eq,high.w2,h.b0,h.q.hv.1,g0x0,d1x0,h.so,h.cz,d0x1,y,y2,bzero,h.q.ha]
    ·linarith only[d1x0,g0x1,h.q.hi,av,h.q.he.1,high.eq,high.w2,h.b0,bone,h.so,un,h.pay.pos,h.cz,d0x1,y,y2,h.q.hv.1,g0x0]
   ·linarith only[d0x0,g0x0,h.q.hi,lm,high.eq,ie,h.pay.floor,cm,high.w2,av,bone,h.cz,h.q.hL,y,y2,uv,bzero]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,high.eq,h.q.he.1,high.w2,g0x1,lm,h.b0,h.q.hi,h.so,h.pay.pos,bone,un,h.cz,h.q.hL,y,y2,bzero,g0x0]
