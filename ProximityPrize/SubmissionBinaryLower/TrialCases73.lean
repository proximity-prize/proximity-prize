import ProximityPrize.SubmissionBinaryLower.Narrow73
import ProximityPrize.SubmissionBinaryLower.FarkasCore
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
theorem trialCases73aux:MixRules62 .aux 32 ⟨2495732048,2495732048,-6722017600,1800908220,1560100580,-3361008800,-694823828,0,157869042,2947171680,0,0,-1228346944,134703474,105031525,68781715,29457446⟩ 22450579:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,auxSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases (Narrow73.zero0 mix z0x0 (by decide)) with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
   ·linarith only[z0x0,erz,ezr,h.q.hc,un,h.cz,z0x1,z0x2,z0x3,d0x3]
   ·linarith only[z0x0,erz,ezr,h.q.hc,un,z0x1,z0x2,z0x3,d0x4,d0x3]
  ·rcases (Narrow73.zero1 mix z0x0 (by decide)) with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩
   ·linarith only[erz,h.q.hc,ezr,un,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,z0x0]
   ·linarith only[d0x1,erz,h.q.hc,ezr,un,h.q.hL,h.q.hX,z0x1,d0x2,z0x0]
  ·rcases (Narrow73.zero2 mix z0x0 (by decide)) with ⟨d0x0,d0x1⟩
   ·linarith only[un,h.q.hc,erz,ezr,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,z0x0]
  ·rcases (Narrow73.zero3 mix z0x0 (by decide)) with ⟨d0x0,d0x1⟩
   ·linarith only[un,h.q.hc,erz,ezr,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,z0x0]
  ·rcases (Narrow73.zero4 mix z0x0 (by decide)) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases splitGap53 h.q.hp (by decide) (3) with d2x0|d2x0
     ·exfalso;linarith only[d2x0,h.q.hv.1,kwz,ez,z0x0]
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases h.zeros60 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
        ·exfalso;linarith only[d5x0,d3x0,d4x0]
        ·rcases step53 k (0) with d6x0|d6x0
         ·rcases step53 r (8) with d7x0|d7x0
          ·linarith only[d2x0,kz,h.q.hc,d1x0,uk,d7x0,h.cz,h.q.hL,d0x1,z0x1,d0x2,z0x0]
          ·linarith only[d3x0,h.so,ez,d7x0,h.q.hc,h.b0,h.q.hv.1,d6x0,h.cz,h.q.hL,d0x1,z0x1,d0x2,d0x0]
         ·linarith only[h.q.hi,h.q.he.2,d2x0,h.q.hc,d1x0,d3x0,d6x0,h.cz,h.q.hL,d0x1,z0x1,d0x2,z0x0]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·linarith only[h.so,ay,d2x0,d1x0,h.q.hc,h.b0,h.q.hi,d3x0,d4x1,h.cz,h.q.hL,d0x1,z0x1,d0x2,d5x0,d0x0]
        ·rcases step53 k (0) with d6x0|d6x0
         ·rcases step53 r (8) with d7x0|d7x0
          ·linarith only[d2x0,d7x0,h.q.hc,d1x0,uk,h.cz,h.q.hL,d0x1,z0x1,d0x2,kz,z0x0]
          ·linarith only[h.q.hv.1,h.so,ez,d7x0,h.q.hc,h.b0,d6x0,d3x0,h.cz,h.q.hL,d0x1,z0x1,d0x2,d0x0]
         ·linarith only[h.q.hi,d2x0,h.q.hc,d6x0,d1x0,d3x0,h.cz,h.q.hL,d0x1,z0x1,d0x2,ez,z0x0]
       ·linarith only[h.q.he.2,d4x1,h.q.hc,h.b0,d4x2,h.so,d3x0,h.cz,h.q.hL,d0x1,z0x1,d0x2,d1x0,z0x0]
       ·linarith only[d4x1,h.q.he.2,h.so,h.q.hc,h.b0,d4x2,d3x0,h.cz,h.q.hL,d0x1,z0x1,d0x2,d1x0,z0x0]
       ·linarith only[h.q.he.2,d4x1,h.q.hc,h.b0,d4x2,h.so,d3x0,h.cz,h.q.hL,d0x1,z0x1,d0x2,d1x0,z0x0]
       ·linarith only[h.q.he.2,h.so,d4x1,h.q.hc,h.b0,d4x2,d3x0,h.cz,h.q.hL,d0x1,z0x1,d0x2,d1x0,z0x0]
       ·linarith only[h.q.he.2,h.so,d4x1,h.q.hc,h.b0,d4x2,d3x0,h.cz,h.q.hL,d0x1,z0x1,d0x2,d1x0,z0x0]
      ·linarith only[h.q.he.2,d2x0,h.q.hc,d3x4,d1x0,h.cz,h.q.hL,d0x1,z0x1,d0x2,um,z0x0]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     rcases h.neg hz with d2x0|⟨d2x0,d2x1⟩
     ·linarith only[d2x0,h.so,ez,h.q.hi,h.q.hc,h.b0,uv,d1x0,h.cz,h.q.hL,d0x1,z0x1,d0x2,z0x0]
     ·linarith only[kz,ez,d2x1,h.q.hi,h.q.hc,uv,d1x0,h.cz,h.q.hL,d0x1,z0x1,d0x2,z0x0]
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases splitGap53 h.q.hp (by decide) (3) with d2x0|d2x0
     ·exfalso;linarith only[h.q.hv.1,kwz,ez,d2x0,z0x0]
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·linarith only[d0x1,h.so,d2x0,d1x0,h.q.hc,h.b0,d3x0,h.q.hL,h.q.hX,z0x1,d0x2,h.q.he.2,d0x0]
      ·linarith only[d0x1,h.q.he.2,d2x0,h.q.hc,d3x4,d1x0,h.q.hL,h.q.hX,z0x1,d0x2,um,z0x0]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     linarith only[d0x1,kz,ez,h.q.hi,h.q.hc,uv,kwz,d1x0,h.q.hL,h.q.hX,z0x1,d0x2,z0x0]
   ·linarith only[ez,kwz,h.q.hc,h.q.hi,kz,uk,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,uv,d0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.q.hK,d1x0,h.q.he.2,h.q.hi,h.so,h.q.hc,h.b0,h.q.hv.2,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,uv,hg]
    ·linarith only[z0x0,d1x0,h.q.he.2,h.so,h.q.hc,h.b0,h.q.hv.2,av,un,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,hg]
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.so,d0x0,h.q.he.2,h.q.hi,h.q.hv.2,h.q.hc,h.b0,d1x0,uv,h.cz,h.q.hL,h.q.hX,z0x1,d0x2,hg]
    ·linarith only[h.so,z0x0,h.q.he.2,h.q.hv.2,h.q.hc,h.b0,av,d1x0,un,h.cz,h.q.hL,h.q.hX,z0x1,d0x2,hg]
   ·exfalso;linarith only[z0x0,d0x0]
   ·exfalso;linarith only[z0x0,d0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exfalso;linarith only[z0x0,d0x0]
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·rcases hf with d2x0|d2x0
     ·linarith only[h.so,z0x0,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,d2x0,uv,h.cz,h.q.hL,d1x0,z0x1,d0x2,hg]
     ·linarith only[h.so,z0x0,h.q.he.2,h.q.hv.2,h.q.hc,h.b0,av,d2x0,un,h.cz,h.q.hL,d1x0,z0x1,d0x2,hg]
    ·linarith only[h.so,z0x0,h.q.hv.2,h.q.hi,gr,h.q.he.2,h.b0,cm,uv,h.cz,h.q.hL,h.q.hX,z0x1,d0x2,d1x0]
   ·exfalso;linarith only[z0x0,d0x0]
   ·exfalso;linarith only[z0x0,d0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exfalso;linarith only[d0x0,z0x0]
   ·exfalso;linarith only[d0x1,z0x0]
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.so,d1x0,h.q.he.2,h.q.hi,h.q.hc,h.b0,hg,h.q.hv.2,uv,h.cz,d0x1,h.q.hX,z0x2,d0x2,z0x0]
    ·rcases step53 r (33) with d2x0|d2x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·linarith only[d1x0,ie,cm,z0x0,h.so,h.b0,d3x0,her,ef,av,h.cz,d0x1,h.q.hX,z0x2,d0x2,h.q.ha]
      ·exfalso;linarith only[d3x3,d1x0,d3x1,d0x0,hg,d2x0]
     ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·linarith only[cm,h.so,d4x0,d3x0,h.b0,ef,d2x0,h.cz,d0x1,h.q.hX,z0x2,d0x2,um,z0x0]
       ·rcases splitGap53 h.q.hp (by decide) (16) with d5x0|d5x0
        ·exfalso;linarith only[d5x0,h.q.he.2,d2x0]
        ·linarith only[h.q.he.2,cm,ie,h.q.hi,h.so,d3x0,h.b0,d5x0,uv,h.cz,d0x1,h.q.hX,z0x2,d0x2,z0x0]
      ·linarith only[d3x0,h.so,av,d3x1,h.q.hv.2,h.b0,h.q.he.2,d1x0,un,h.cz,d0x1,h.q.hX,z0x2,d0x2,d0x0]
      ·linarith only[d1x0,d3x1,h.q.hv.2,d0x0,h.so,h.b0,av,h.q.he.2,un,h.cz,d0x1,h.q.hX,z0x2,d0x2,d3x0]
      ·linarith only[av,d0x0,h.q.he.2,d3x1,d1x0,h.b0,h.so,h.q.hv.2,un,h.cz,d0x1,h.q.hX,z0x2,d0x2,d3x0]
   ·linarith only[hw,ef,ie,h.q.he.2,gr,h.b0,cm,h.q.hi,uv,h.cz,h.q.hL,h.q.hX,z0x2,d0x1,d0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exfalso;linarith only[d0x0,z0x0]
   ·exfalso;linarith only[d0x1,z0x0]
   ·exfalso;linarith only[d0x0,z0x0]
   ·linarith only[hw,ef,ie,h.q.he.2,gr,h.b0,cm,uv,h.q.hi,h.cz,h.q.hL,h.q.hX,z0x2,d0x1,z0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exfalso;linarith only[d0x0,z0x0]
   ·exfalso;linarith only[d0x1,z0x0]
   ·exfalso;linarith only[d0x0,z0x0]
   ·linarith only[hw,ef,ie,h.q.he.2,gr,h.b0,uv,cm,h.q.hi,h.cz,h.q.hL,h.q.hX,z0x1,d0x1,z0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn2 g0x0
   simp only[TSpec62,auxSpec] at eqn2
   specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases eqn2 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩
    ·rcases nu2 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,d1x0,h.q.hc,h.b0,h.q.he.2,av,un,h.cz,d0x0,hX,wax1,d0x1,lmu2,hg]
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d1x0,h.q.hc,h.b0,h.q.he.2,uv,h.cz,d0x0,hX,wax1,d0x1,lmu2,hg]
    ·rcases nu2 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,d1x0,h.q.hc,h.b0,h.q.he.2,av,un,h.cz,hg,d0x0,wax1,d0x3,xmu2,d0x1]
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d1x0,h.q.hc,h.b0,h.q.he.2,uv,h.cz,hg,d0x0,wax1,d0x3,xmu2,d0x1]
    ·rcases nu2 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,d0x0,h.q.hc,h.b0,h.q.he.2,av,un,h.cz,hg,d1x0,wax1,xmu2,lmu2,d0x3]
     ·rcases nu with d2x0|d2x0
      ·linarith only[h.so,hk,h.q.hv.2,d0x2,h.q.hc,h.b0,av,h.q.he.2,un,h.cz,hg,d2x0,wax1,d0x1,wax0,d0x3]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d0x2,h.q.hc,h.b0,h.q.he.2,uv,h.cz,hg,wax1,d0x1,wax0,d2x0,d0x3]
    ·rcases nu2 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,rv,d1x0,h.q.hc,h.b0,h.q.he.2,av,un,h.cz,hg,wax1,xmu2,lmu2,d0x2]
     ·rcases nu with d2x0|d2x0
      ·linarith only[h.so,hk,h.q.hv.2,d2x0,h.q.hc,h.b0,av,h.q.he.2,un,h.cz,d0x1,hg,wax1,d0x0,wax0,d0x2]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,uv,h.cz,d0x1,hg,wax1,d0x0,wax0,d2x0,d0x2]
   ·rcases eqn2 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩
    ·rcases nu2 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,d1x0,h.q.hc,h.b0,h.q.he.2,av,un,h.cz,wax3,wax2,hg,d0x1,d0x0,wax1]
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d1x0,h.q.hc,h.b0,h.q.he.2,uv,h.cz,wax3,wax2,hg,d0x1,d0x0,wax1]
    ·rcases nu2 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,d1x0,h.q.hc,h.b0,h.q.he.2,av,un,h.cz,wax3,d0x0,hg,d0x3,xmu2,wax1]
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d1x0,h.q.hc,h.b0,h.q.he.2,uv,h.cz,wax3,d0x0,hg,d0x3,xmu2,wax1]
    ·rcases nu2 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,d0x0,h.q.hc,h.b0,h.q.he.2,av,un,h.cz,wax3,d1x0,hg,xmu2,lmu2,d0x3]
     ·rcases nu with d2x0|d2x0
      ·linarith only[h.so,hk,h.q.hv.2,d0x2,h.q.hc,h.b0,av,h.q.he.2,un,h.cz,wax3,d2x0,hg,wax1,wax0,d0x3]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d0x2,h.q.hc,h.b0,h.q.he.2,uv,h.cz,wax3,hg,wax1,wax0,d2x0,d0x3]
    ·rcases nu2 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,rv,d1x0,h.q.hc,h.b0,h.q.he.2,av,un,h.cz,wax3,hg,xmu2,lmu2,d0x2]
     ·rcases nu with d2x0|d2x0
      ·linarith only[h.so,hk,h.q.hv.2,d2x0,h.q.hc,h.b0,av,h.q.he.2,un,h.cz,d0x1,wax3,hg,d0x0,wax0,d0x2]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,uv,h.cz,d0x1,wax3,hg,d0x0,wax0,d2x0,d0x2]
   ·rcases eqn2 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩
    ·rcases nu2 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,wax2,h.q.hc,h.b0,h.q.he.2,av,un,h.cz,hg,d1x0,wax1,d0x1,d0x0,wax3]
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,wax2,h.q.hc,h.b0,h.q.he.2,uv,h.cz,hg,d1x0,wax1,d0x1,d0x0,wax3]
    ·rcases nu2 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,wax2,h.q.hc,h.b0,h.q.he.2,av,un,h.cz,hg,d1x0,wax1,d0x3,d0x0,wax3]
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,wax2,h.q.hc,h.b0,h.q.he.2,uv,h.cz,hg,d1x0,wax1,d0x3,d0x0,wax3]
    ·rcases nu2 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,d0x0,h.q.hc,h.b0,h.q.he.2,av,un,h.cz,hg,d1x0,d0x3,xmu2,lmu2,wax3]
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d0x0,h.q.hc,h.b0,h.q.he.2,uv,h.cz,hg,d1x0,d0x3,xmu2,lmu2,wax3]
    ·rcases nu2 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,rv,d1x0,h.q.hc,h.b0,h.q.he.2,av,un,h.cz,hg,xmu2,wax3,lmu2,d0x2]
     ·rcases nu with d2x0|d2x0
      ·linarith only[h.so,hk,h.q.hv.2,d2x0,h.q.hc,h.b0,av,h.q.he.2,un,h.cz,d0x1,hg,d0x0,wax3,wax0,d0x2]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,uv,h.cz,d0x1,hg,d0x0,wax3,wax0,d2x0,d0x2]
   ·rcases eqn2 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩
    ·rcases nu2 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,d1x0,h.q.hc,h.b0,h.q.he.2,av,un,h.cz,wax1,hg,wax0,d0x1,d0x0,wax2]
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d1x0,h.q.hc,h.b0,h.q.he.2,uv,h.cz,wax1,hg,wax0,d0x1,d0x0,wax2]
    ·rcases nu2 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,d1x0,h.q.hc,h.b0,h.q.he.2,av,un,h.cz,wax1,hg,wax0,d0x3,d0x0,wax2]
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d1x0,h.q.hc,h.b0,h.q.he.2,uv,h.cz,wax1,hg,wax0,d0x3,d0x0,wax2]
    ·rcases nu2 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,d1x0,h.q.hc,h.b0,h.q.he.2,av,un,h.cz,wax1,d0x3,wax0,hg,d0x0,wax2]
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d1x0,h.q.hc,h.b0,h.q.he.2,uv,h.cz,wax1,d0x3,wax0,hg,d0x0,wax2]
    ·rcases nu2 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,rv,d1x0,h.q.hc,h.b0,h.q.he.2,av,un,h.cz,hg,xmu2,wax2,lmu2,d0x2]
     ·rcases nu with d2x0|d2x0
      ·linarith only[h.so,hk,h.q.hv.2,d2x0,h.q.hc,h.b0,av,h.q.he.2,un,h.cz,rv,hg,xmu,wax2,lmu,d0x2]
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·linarith only[ie,h.q.hs,re,d3x0,g0x0,uk,ur,h.cz,wax1,cm,wax0,wax2,h.q.hr,d0x2]
       ·have vr:=hv d3x0
        rcases nearDiv53 nuq2 with d4x0|⟨d4x0,d4x1⟩
        ·linarith only[h.so,hk,h.q.hv.2,d1x0,g0x0,h.b0,h.q.hi,h.q.he.2,uv,h.cz,wax1,cm,wax0,wax2,d4x0,d0x2]
        ·rcases nearDiv53 nuq with d5x0|⟨d5x0,d5x1⟩
         ·linarith only[h.so,h.q.hv.2,hk,g0x0,h.b0,h.q.hi,h.q.he.2,uv,h.cz,wax1,cm,wax0,wax2,d5x0,d2x0,d0x2]
         ·rcases splitGap53 h.q.hp (by decide) (0) with d6x0|d6x0
          ·exfalso;linarith only[vr,h.q.he.2,d6x0]
          ·linarith only[d6x0,ie,h.q.hi,g0x0,h.b0,h.so,uv,h.cz,wax1,cm,wax0,wax2,hk,h.q.he.2,d0x2]
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·linarith only[hk,h.q.hv.2,h.so,d0x0,av,h.b0,h.q.he.2,cm,un,h.cz,y,hX,xmu2,y2,lmu2,d1x0,g0x0]
    ·linarith only[cm,hk,h.q.hv.2,d1x0,d0x0,h.so,h.b0,h.q.hi,h.q.he.2,un,h.cz,y,rv,lmu2,xmu2,y2,av,g0x0]
   ·rcases nu with d1x0|d1x0
    ·linarith only[cm,hk,h.q.hv.2,d0x0,d1x0,h.so,h.b0,h.q.hi,h.q.he.2,un,h.cz,xmu2,y2,lmu,y,xmu,av,g0x0]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d2x0,g0x0]
     ·rcases nearDiv53 nuq2 with d3x0|⟨d3x0,d3x1⟩
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d0x0,h.q.he.2,h.b0,d2x1,uv,h.cz,y,y2,xmu2,d3x0,lmu2,d1x0,g0x0]
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·linarith only[ur,d3x0,d4x0,y2,h.q.hs,h.b0,re,uk,h.cz,d3x1,d2x1,h.so,xmu2,y,d1x0,ie,g0x0]
       ·have vr:=hv d4x0
        rcases nearDiv53 nuq with d5x0|⟨d5x0,d5x1⟩
        ·linarith only[h.so,d3x0,h.q.hv.2,y2,hk,h.b0,h.q.hi,h.q.he.2,uv,h.cz,d3x1,d2x1,d5x0,xmu2,y,d1x0,g0x0]
        ·rcases splitGap53 h.q.hp (by decide) (0) with d6x0|d6x0
         ·exfalso;linarith only[vr,h.q.he.2,d6x0]
         ·linarith only[d3x0,d6x0,ie,h.q.hi,d5x1,hk,h.b0,h.so,uv,h.cz,d3x1,d2x1,y2,xmu2,y,h.q.he.2,g0x0]
     ·rcases nearDiv53 nuq2 with d3x0|⟨d3x0,d3x1⟩
      ·linarith only[h.so,d2x1,h.q.hv.2,h.q.hi,d0x0,hk,h.b0,h.q.he.2,uv,h.cz,y,y2,xmu2,d3x0,lmu2,d1x0,d2x0]
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·linarith only[ur,d3x0,d4x0,d2x1,y2,h.b0,re,uk,h.cz,d3x1,h.q.hs,h.so,xmu2,y,d1x0,ie,d2x0]
       ·have vr:=hv d4x0
        rcases nearDiv53 nuq with d5x0|⟨d5x0,d5x1⟩
        ·linarith only[h.so,d3x0,h.q.hv.2,d2x1,y2,h.b0,h.q.hi,h.q.he.2,uv,h.cz,d3x1,hk,d5x0,xmu2,y,d1x0,d2x0]
        ·rcases splitGap53 h.q.hp (by decide) (0) with d6x0|d6x0
         ·exfalso;linarith only[vr,h.q.he.2,d6x0]
         ·linarith only[d3x0,d6x0,ie,h.q.hi,d5x1,y2,h.b0,h.so,uv,h.cz,d3x1,hk,d2x1,xmu2,y,h.q.he.2,d2x0]
     ·linarith only[h.so,hk,h.q.hv.2,d2x1,d0x0,h.b0,h.q.he.2,uv,h.cz,y,y2,xmu2,rv,lmu2,d1x0,re]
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
   simp only[Main,TSpec62,auxSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[hw,high.eq,h.b0,h.q.hv.2,h.q.hv.1,h.so,h.q.ha,wax0,hg]
   ·exfalso;linarith only[h.q.hv.1,hw,h.q.hv.2,h.q.ha,h.so,h.b0,wax0,high.eq,hg]
   ·rcases (Narrow73.main2 extra wax0 (by decide)) with ⟨d0x0,d0x1,d0x2⟩
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 r (31) with d2x0|d2x0
      ·exfalso;linarith only[h.so,high.eq,h.q.hv.1,h.q.ha,h.b0,hg,d2x0,h.q.hv.2,wax0]
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·rcases splitGap53 h.q.hp (by decide) (15) with d4x0|d4x0
        ·exfalso;linarith only[d4x0,h.q.he.2,d2x0]
        ·exfalso;linarith only[h.q.hv.1,h.so,ie,h.b0,d4x0,hw,h.q.hv.2,wax0]
       ·exfalso;linarith only[h.so,h.b0,h.q.hv.2,d3x2,high.eq,hg,h.q.hv.1,hw,wax0]
     ·exfalso;linarith only[d1x3,high.eq,d1x1,hg,hw,wax0]
   ·rcases (Narrow73.main3 extra wax0 (by decide)) with ⟨d0x0,d0x1⟩
    ·rcases splitGap53 h.q.hp (by decide) (14) with d1x0|d1x0
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases splitGap53 h.q.hp (by decide) (13) with d3x0|d3x0
       ·exfalso;linarith only[d3x0,high.eq,h.q.hv.2,h.q.hv.1,h.q.ha,h.so,h.b0,h.q.he.2,hg,wax0]
       ·rcases step53 r (28) with d4x0|d4x0
        ·exfalso;linarith only[h.q.hv.1,high.eq,d3x0,h.q.ha,ie,h.so,hg,d4x0,h.b0,wax0]
        ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
         ·rcases step53 k (17) with d6x0|d6x0
          ·rcases step53 i (0) with d7x0|d7x0
           ·exfalso;linarith only[d7x0,h.q.hv.1,h.so,d6x0,d4x0,h.b0,wax0]
           ·rcases h.highCash64 high with ⟨d8x0,d8x1⟩|d8x0|⟨d8x0,d8x1,d8x2,d8x3⟩|⟨d8x0,d8x1,d8x2,d8x3⟩
            ·rcases splitGap53 h.modT (by decide) (0) with d9x0|d9x0
             ·exfalso;linarith only[d9x0,d5x0,d8x0]
             ·rcases step53 k (16) with d10x0|d10x0
              ·exfalso;linarith only[h.q.hv.2,d10x0,h.q.hv.1,h.b0,d4x0,h.so,wax0]
              ·linarith only[d7x0,d10x0,cm,g0x0,h.q.hv.2,d4x0,d5x0,d3x0,h.cz,h.q.hL,h.q.hX,wax1,d0x1,wax0]
            ·linarith only[h.q.hv.2,d7x0,d5x0,cm,d4x0,g0x0,d3x0,high.eq,h.cz,h.q.hL,h.q.hX,wax1,d0x1,d8x0,wax0]
            ·exfalso;linarith only[h.q.hv.1,high.eq,h.q.he.2,d8x1,h.q.hv.2,h.b0,h.so,hg,d1x0,wax0]
            ·exfalso;linarith only[h.q.hv.1,high.eq,h.so,h.q.he.2,h.b0,d8x2,hg,d1x0,wax0]
          ·linarith only[h.q.hi,h.q.hc,av,d1x0,la,h.b0,d2x0,d6x0,wax0,high.eq,h.cz,h.q.hL,h.q.hX,wax1,d0x1,h.q.he.2]
         ·exfalso;linarith only[d1x0,h.so,wax0,h.q.hv.2,h.b0,h.q.hv.1,d5x2,hg,high.eq,h.q.he.2]
      ·exfalso;linarith only[high.eq,d2x1,d2x3,d1x0,hg,h.q.he.2,wax0]
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·linarith only[d1x0,h.q.he.1,high.eq,ie,wax0,g0x0,h.b0,d2x0,av,h.cz,h.q.hL,h.q.hX,wax1,d0x1,h.so,cm]
      ·linarith only[d2x0,ie,high.eq,h.q.hi,d1x0,g0x0,wax0,uv,h.cz,h.q.hL,h.q.hX,wax1,d0x1,d2x1,cm]
   ·rcases (Narrow73.main4 extra wax0 (by decide)) with ⟨d0x0,d0x1,d0x2,d0x3⟩
    ·linarith only[av,high.eq,h.b0,h.so,h.q.hv.2,h.q.hc,h.q.he.2,d0x3,un,h.cz,wax1,wax2,wax3,hg,wax0]
   ·rcases (Narrow73.main5 extra wax0 (by decide)) with ⟨d0x0,d0x1,d0x2⟩
    ·rcases splitGap53 h.q.hp (by decide) (11) with d1x0|d1x0
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases splitGap53 h.q.hp (by decide) (10) with d3x0|d3x0
       ·exfalso;linarith only[h.q.hv.2,h.q.hv.1,d3x0,h.q.ha,high.eq,h.q.he.2,h.b0,hg,h.so,wax0]
       ·rcases step53 k (20) with d4x0|d4x0
        ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
         ·linarith only[ie,h.q.hv.1,d4x0,h.b0,g0x0,h.so,cm,d3x0,d5x0,h.cz,h.q.hL,wax1,wax2,d0x2,wax0]
         ·exfalso;linarith only[h.so,high.eq,d1x0,d5x2,h.q.hv.2,h.b0,hg,h.q.he.2,h.q.hv.1,wax0]
        ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
         ·rcases step53 r (22) with d6x0|d6x0
          ·exfalso;linarith only[hg,high.eq,d4x0,h.q.ha,d6x0,wax0]
          ·linarith only[wax0,h.so,d6x0,g0x0,h.b0,d2x0,cm,d3x0,d5x0,h.cz,h.q.hL,wax1,wax2,d0x2]
         ·exfalso;linarith only[d1x0,high.eq,h.q.he.2,d5x2,hg,d4x0,wax0]
      ·exfalso;linarith only[d1x0,d2x1,high.eq,d2x3,h.q.he.2,hg,wax0]
     ·linarith only[d1x0,h.so,h.q.hi,h.q.hv.2,g0x0,h.b0,ie,cm,uv,h.cz,h.q.hL,wax1,wax2,d0x2,wax0]
   ·rcases (Narrow73.main6 extra wax0 (by decide)) with ⟨d0x0,d0x1,d0x2,_⟩
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
       ·exfalso;linarith only[d2x0,d3x0]
       ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
        ·linarith only[cm,d2x0,high.eq,g0x0,ie,h.q.he.1,av,d1x0,d4x0,h.cz,wax1,h.q.hX,wax2,d0x2,lm,wax0]
        ·rcases splitGap53 h.q.hp (by decide) (10) with d5x0|d5x0
         ·linarith only[h.q.hc,av,high.w2,h.q.hv.1,h.q.hv.2,lm,h.q.ha,d5x0,h.q.he.2,h.cz,wax1,h.q.hX,wax2,d0x2,wax0]
         ·linarith only[d5x0,av,d1x0,ie,high.eq,g0x0,lm,h.q.hi,cm,h.cz,wax1,h.q.hX,wax2,d0x2,wax0]
      ·rcases splitGap53 h.q.hp (by decide) (10) with d3x0|d3x0
       ·linarith only[av,h.q.hv.2,d2x1,d3x0,lm,h.q.hc,hg,h.q.he.2,un,h.cz,wax1,h.q.hX,wax2,d0x2,wax0]
       ·linarith only[high.eq,h.q.he.1,d1x0,d3x0,g0x0,cm,h.q.hi,d2x0,ut,h.cz,wax1,h.q.hX,wax2,d0x2,d2x1,wax0]
      ·linarith only[high.eq,cm,h.q.ha,g0x0,h.q.he.2,d2x1,lm,d2x0,ut,h.cz,wax1,h.q.hX,wax2,d0x2,d1x0,wax0]
      ·linarith only[h.q.hi,d2x1,high.eq,ie,g0x0,lm,cm,d1x0,d2x0,ut,h.cz,wax1,h.q.hX,wax2,d0x2,wax0]
      ·linarith only[h.q.hi,cm,d1x0,high.eq,g0x0,ie,d2x1,lm,d2x0,ut,h.cz,wax1,h.q.hX,wax2,d0x2,wax0]
     ·linarith only[d1x0,h.q.hi,high.eq,g0x0,h.q.he.2,cm,high.w2,uv,h.cz,wax1,h.q.hX,wax2,d0x2,d1x1,wax0]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases extra with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
     ·exfalso;linarith only[d0x0,wax0]
     ·exfalso;linarith only[d0x0,wax0]
     ·exfalso;linarith only[d0x0,wax0]
     ·exfalso;linarith only[d0x0,wax0]
     ·exfalso;linarith only[d0x0,wax0]
     ·exfalso;linarith only[d0x0,wax0]
     ·exfalso;linarith only[d0x0,wax0]
     ·linarith only[h.q.hi,h.q.he.2,ie,g0x0,cm,high.w2,uv,h.cz,h.q.hL,h.q.hX,y7,d0x1,high.w5,wax0]
    ·rcases (Narrow73.main7 extra wax0 (by decide)) with ⟨d0x0,d0x1⟩
     ·linarith only[ge8,h.q.he.2,h.q.hi,ie,g0x0,cm,high.w2,uv,h.cz,h.q.hL,h.q.hX,wax1,d0x1,high.w5]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[av,high.eq,h.q.hv.2,g0x1,high.w2,h.b0,h.q.he.2,h.so,un,h.cz,h.q.hL,h.q.hX,y,y2,g0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[av,g0x1,h.q.hv.2,high.w2,high.eq,h.b0,h.q.he.2,h.so,un,h.cz,h.q.hL,h.q.hX,y,y2,g0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[av,high.eq,h.q.hv.2,high.w2,g0x1,h.b0,h.q.he.2,h.so,un,h.cz,h.q.hL,h.q.hX,y,y2,g0x0]
theorem trialCases73jpsie:JRules72 .e .psi 32 ⟨2289481344,2289481344,-6292660160,1451261700,1695068380,-3146330080,-838219644,0,56720072,2527961344,0,6443684003840,-952910768,0,98322815,0,30634288⟩ 39368898 11924382:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,JSpec72,eSpec] at jetCost
  simp only[Zero,TSpec62,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases (Narrow73.zero0 mix z0x0 (by decide)) with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
   ·rcases (Narrow73.zero0 jetCost z0x0 (by decide)) with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·linarith only[z0x0,erz,ezr,h.q.hc,h.pay.pole.1,un,z0x1,z0x3,d0x3,d1x3]
    ·linarith only[z0x0,erz,ezr,h.q.hc,h.pay.pole.1,un,z0x1,z0x3,d0x3,d1x4]
   ·rcases (Narrow73.zero0 jetCost z0x0 (by decide)) with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·linarith only[z0x0,erz,ezr,h.q.hc,h.pay.pole.1,un,z0x1,z0x3,d0x4,d1x3]
    ·linarith only[z0x0,erz,ezr,h.q.hc,h.pay.pole.1,un,z0x1,z0x3,d0x4,d1x4]
  ·rcases (Narrow73.zero1 mix z0x0 (by decide)) with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩
   ·rcases (Narrow73.zero1 jetCost z0x0 (by decide)) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·linarith only[erz,h.q.hc,ezr,h.pay.pole.1,un,h.q.hL,z0x1,d0x1,d1x1,z0x0]
    ·linarith only[erz,h.q.hc,ezr,h.pay.pole.1,un,h.q.hL,z0x1,d0x1,d1x2,z0x0]
   ·rcases (Narrow73.zero1 jetCost z0x0 (by decide)) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·linarith only[erz,h.q.hc,ezr,h.pay.pole.1,un,h.q.hL,z0x1,d0x2,d1x1,z0x0]
    ·linarith only[erz,h.q.hc,ezr,h.pay.pole.1,un,h.q.hL,z0x1,d0x2,d1x2,z0x0]
  ·rcases (Narrow73.zero2 mix z0x0 (by decide)) with ⟨d0x0,d0x1⟩
   ·rcases (Narrow73.zero2 jetCost z0x0 (by decide)) with ⟨d1x0,d1x1⟩
    ·linarith only[ezr,h.q.hc,erz,h.pay.pole.1,un,h.q.hL,z0x1,d0x1,d1x1,z0x0]
  ·rcases (Narrow73.zero3 mix z0x0 (by decide)) with ⟨d0x0,d0x1⟩
   ·rcases (Narrow73.zero3 jetCost z0x0 (by decide)) with ⟨d1x0,d1x1⟩
    ·linarith only[ezr,h.q.hc,erz,h.pay.pole.1,un,h.q.hL,z0x1,d0x1,d1x1,z0x0]
  ·rcases (Narrow73.zero4 mix z0x0 (by decide)) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases (Narrow73.zero4 jetCost z0x0 (by decide)) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[h.so,kz,kwz,ez,h.q.hc,h.b0,h.q.hi,h.pay.pole.1,ut,h.q.hL,z0x1,d0x2,d1x2,z0x0]
    ·linarith only[h.so,kz,kwz,ez,h.q.hc,h.b0,h.q.hi,h.pay.pole.1,ut,h.q.hL,z0x1,d0x2,d1x2,z0x0]
    ·exfalso;linarith only[d0x0,d1x0]
   ·rcases (Narrow73.zero4 jetCost z0x0 (by decide)) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[h.so,kz,kwz,ez,h.q.hc,h.b0,h.q.hi,h.pay.pole.1,ut,h.q.hL,z0x1,d0x2,d1x2,z0x0]
    ·linarith only[h.so,kz,kwz,ez,h.q.hc,h.b0,h.q.hi,h.pay.pole.1,ut,h.q.hL,z0x1,d0x2,d1x2,z0x0]
    ·exfalso;linarith only[d0x0,d1x0]
   ·rcases (Narrow73.zero4 jetCost z0x0 (by decide)) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d1x0,d0x0]
    ·exfalso;linarith only[d1x0,d0x0]
    ·linarith only[ez,kwz,h.q.he.2,h.q.hc,h.q.hi,kz,h.pay.pole.1,ut,h.q.hL,z0x1,d0x1,d1x1,d0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[JSpec72,eSpec] at jetCost
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.q.hi,d1x0,h.q.he.2,h.q.hK,h.so,h.q.hc,h.b0,h.q.hv.2,h.pay.pole.1,ut,h.q.hL,z0x1,d0x1,jetCost,hg]
    ·linarith only[z0x0,d1x0,h.q.he.2,h.so,h.q.hc,h.b0,h.q.hv.2,av,h.pay.pole.1,un,h.q.hL,z0x1,d0x1,jetCost,hg]
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.so,d0x0,h.q.he.2,h.q.hi,h.q.hv.2,h.q.hc,h.b0,d1x0,h.pay.pole.1,ut,h.q.hL,z0x1,d0x2,jetCost,hg]
    ·linarith only[h.so,z0x0,h.q.he.2,h.q.hv.2,h.q.hc,h.b0,av,d1x0,h.pay.pole.1,un,h.q.hL,z0x1,d0x2,jetCost,hg]
   ·exfalso;linarith only[z0x0,d0x0]
   ·exfalso;linarith only[z0x0,d0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exfalso;linarith only[z0x0,d0x0]
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.so,z0x0,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,d1x0,h.pay.pole.1,ut,h.q.hL,z0x1,d0x2,jetCost,hg]
    ·linarith only[h.so,z0x0,h.q.he.2,h.q.hv.2,h.q.hc,h.b0,av,d1x0,h.pay.pole.1,un,h.q.hL,z0x1,d0x2,jetCost,hg]
   ·exfalso;linarith only[z0x0,d0x0]
   ·exfalso;linarith only[z0x0,d0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exfalso;linarith only[d0x0,z0x0]
   ·exfalso;linarith only[d0x1,z0x0]
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.so,d1x0,h.q.he.2,h.q.hi,h.q.hc,h.b0,hg,h.q.hv.2,h.pay.pole.1,ut,d0x1,z0x2,d0x2,jetCost,z0x0]
    ·linarith only[h.so,d1x0,h.q.he.2,h.q.hv.2,h.q.hc,h.b0,av,hg,un,h.pay.pole.1,d0x1,z0x2,d0x2,jetCost,d0x0]
   ·linarith only[hw,ef,ie,h.q.he.2,gr,h.b0,cm,h.q.hi,h.pay.pole.1,ut,h.q.hL,z0x2,d0x1,jetCost,d0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exfalso;linarith only[d0x0,z0x0]
   ·exfalso;linarith only[d0x1,z0x0]
   ·exfalso;linarith only[d0x0,z0x0]
   ·linarith only[hw,ef,ie,h.q.he.2,gr,h.b0,ut,cm,h.pay.pole.1,h.q.hi,h.q.hL,z0x2,d0x1,jetCost,z0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exfalso;linarith only[d0x0,z0x0]
   ·exfalso;linarith only[d0x1,z0x0]
   ·exfalso;linarith only[d0x0,z0x0]
   ·linarith only[hw,ef,ie,h.q.he.2,gr,h.b0,h.pay.pole.1,cm,h.q.hi,ut,h.q.hL,z0x1,d0x1,jetCost,z0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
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
   ·rcases eqn2 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩
    ·rcases eqn3 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,d2x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d1x0,wax1,d0x1,d1x1,lmu3,hg]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d2x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x0,wax1,d0x1,d1x1,lmu3,hg]
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,d2x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,hg,d1x0,wax1,d0x1,d1x3,d1x1]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d2x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,hg,d1x0,wax1,d0x1,d1x3,d1x1]
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,d1x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,hg,d2x0,wax1,d0x1,d1x3,lmu3]
      ·rcases nu2 with d3x0|d3x0
       ·linarith only[h.so,hk,h.q.hv.2,h.q.hc,h.b0,av,h.q.he.2,h.pay.pole.1,un,hg,d3x0,wax1,d0x1,d0x0,d1x3,d1x1]
       ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,hg,wax1,d0x1,d0x0,d1x3,d3x0,d1x1]
     ·rcases nu3 with d2x0|d2x0
      ·rcases nu2 with d3x0|d3x0
       ·linarith only[hk,h.q.hv.2,h.so,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d1x2,hg,wax1,d0x1,d0x0,d3x0,d1x0]
       ·linarith only[h.so,hk,h.q.hv.2,d3x0,h.q.hc,h.b0,d0x0,h.q.he.2,h.pay.pole.1,ut,d1x2,hg,wax1,d0x1,h.q.hi,d1x0]
      ·rcases nu2 with d3x0|d3x0
       ·linarith only[h.so,hk,h.q.hv.2,d3x0,h.q.hc,h.b0,av,h.q.he.2,h.pay.pole.1,un,d1x2,hg,wax1,d0x1,d0x0,d1x0]
       ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x2,hg,wax1,d0x1,d0x0,d3x0,d1x0]
    ·rcases eqn3 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,d2x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,hg,wax1,d0x3,d1x1,d1x0,d0x1]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d2x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,hg,wax1,d0x3,d1x1,d1x0,d0x1]
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,d2x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,hg,d1x0,wax1,d0x3,d1x3,d0x1]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d2x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,hg,d1x0,wax1,d0x3,d1x3,d0x1]
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,d1x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,hg,d2x0,wax1,d0x3,d1x3,lmu3]
      ·rcases nu2 with d3x0|d3x0
       ·linarith only[h.so,hk,h.q.hv.2,h.q.hc,h.b0,av,h.q.he.2,h.pay.pole.1,un,hg,d3x0,wax1,d0x3,d0x0,d1x3,d0x1]
       ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,hg,wax1,d0x3,d0x0,d1x3,d3x0,d0x1]
     ·rcases nu3 with d2x0|d2x0
      ·rcases nu2 with d3x0|d3x0
       ·linarith only[hk,h.q.hv.2,h.so,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d1x2,hg,wax1,d0x3,d0x0,d3x0,d1x0]
       ·linarith only[h.so,hk,h.q.hv.2,d3x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x2,hg,wax1,d0x3,h.q.hi,d0x0,d1x0]
      ·rcases nu2 with d3x0|d3x0
       ·linarith only[h.so,hk,h.q.hv.2,d3x0,h.q.hc,h.b0,av,h.q.he.2,h.pay.pole.1,un,d1x2,hg,wax1,d0x3,d0x0,d1x0]
       ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x2,hg,wax1,d0x3,d0x0,d3x0,d1x0]
    ·rcases eqn3 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,hg,d2x0,wax1,d0x3,d1x1,d1x0,d0x1]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,hg,d2x0,wax1,d0x3,d1x1,d1x0,d0x1]
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,hg,d2x0,wax1,d0x3,d1x3,d1x0,d0x1]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,hg,d2x0,wax1,d0x3,d1x3,d1x0,d0x1]
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,d1x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,hg,d2x0,wax1,d0x3,d1x3,lmu3]
      ·rcases nu2 with d3x0|d3x0
       ·linarith only[h.so,hk,h.q.hv.2,d0x0,h.q.hc,h.b0,av,h.q.he.2,h.pay.pole.1,un,hg,d3x0,wax1,d0x3,lmu2,d1x3]
       ·rcases nu with d4x0|d4x0
        ·linarith only[h.so,hk,h.q.hv.2,h.q.hc,h.b0,av,h.q.he.2,h.pay.pole.1,un,hg,d4x0,wax1,d0x3,wax0,d1x3,d0x1]
        ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,hg,wax1,d0x3,wax0,d4x0,d1x3,d0x1]
     ·rcases nu3 with d2x0|d2x0
      ·rcases nu2 with d3x0|d3x0
       ·linarith only[hk,h.q.hv.2,h.so,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d1x2,hg,wax1,d0x3,d0x0,d3x0,d1x0]
       ·linarith only[h.so,hk,h.q.hv.2,d3x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x2,hg,wax1,d0x3,h.q.hi,d0x0,d1x0]
      ·rcases nu2 with d3x0|d3x0
       ·linarith only[h.so,hk,h.q.hv.2,d3x0,h.q.hc,h.b0,av,h.q.he.2,h.pay.pole.1,un,d1x2,hg,wax1,d0x3,d0x0,d1x0]
       ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x2,hg,wax1,d0x3,d0x0,d3x0,d1x0]
    ·rcases eqn3 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,d2x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,hg,wax1,d0x0,d1x1,d1x0,d0x2]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d2x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,hg,wax1,d0x0,d1x1,d1x0,d0x2]
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,d2x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,hg,wax1,d0x0,d1x3,d1x0,d0x2]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d2x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,hg,wax1,d0x0,d1x3,d1x0,d0x2]
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,d2x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,hg,wax1,d0x0,d1x3,d1x0,d0x2]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d2x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,hg,wax1,d0x0,d1x3,d1x0,d0x2]
     ·rcases nu3 with d2x0|d2x0
      ·rcases nu2 with d3x0|d3x0
       ·rcases nu with d4x0|d4x0
        ·linarith only[hk,h.q.hv.2,h.so,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d1x2,hg,wax1,d0x0,wax0,d4x0,d0x2]
        ·linarith only[h.so,hk,h.q.hv.2,d4x0,h.q.hc,h.b0,wax0,h.q.he.2,h.pay.pole.1,ut,d1x2,hg,wax1,d0x0,h.q.hi,d0x2]
       ·rcases nu with d4x0|d4x0
        ·linarith only[h.so,hk,h.q.hv.2,h.q.hc,h.b0,av,h.q.he.2,h.pay.pole.1,un,d1x2,hg,wax1,d0x0,wax0,d4x0,d0x2]
        ·linarith only[h.so,hk,h.q.hv.2,h.q.hc,h.b0,wax0,h.q.he.2,h.pay.pole.1,ut,d1x2,hg,wax1,d0x0,h.q.hi,d4x0,d0x2]
      ·rcases nu2 with d3x0|d3x0
       ·rcases nu with d4x0|d4x0
        ·linarith only[h.so,hk,h.q.hv.2,h.q.hc,h.b0,av,h.q.he.2,h.pay.pole.1,un,d1x2,hg,wax1,d0x0,wax0,d4x0,d0x2]
        ·linarith only[h.so,hk,h.q.hv.2,h.q.hc,h.b0,wax0,h.q.he.2,h.pay.pole.1,ut,d1x2,hg,wax1,d0x0,h.q.hi,d4x0,d0x2]
       ·rcases nu with d4x0|d4x0
        ·linarith only[h.so,hk,h.q.hv.2,d4x0,h.q.hc,h.b0,av,h.q.he.2,h.pay.pole.1,un,d1x2,hg,wax1,d0x0,wax0,d0x2]
        ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x2,hg,wax1,d0x0,wax0,d4x0,d0x2]
   ·rcases eqn2 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩
    ·rcases eqn3 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,d2x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,wax3,hg,d0x1,d1x1,d1x0,wax1]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d2x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,wax3,hg,d0x1,d1x1,d1x0,wax1]
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,d2x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,wax3,d1x0,hg,d0x1,d1x3,wax1]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d2x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,wax3,d1x0,hg,d0x1,d1x3,wax1]
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,d1x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,wax3,d2x0,hg,d0x1,d1x3,lmu3]
      ·rcases nu2 with d3x0|d3x0
       ·linarith only[h.so,hk,h.q.hv.2,h.q.hc,h.b0,av,h.q.he.2,h.pay.pole.1,un,wax3,d3x0,hg,d0x1,d0x0,d1x3,wax1]
       ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,wax3,hg,d0x1,d0x0,d1x3,d3x0,wax1]
     ·rcases nu3 with d2x0|d2x0
      ·rcases nu2 with d3x0|d3x0
       ·linarith only[hk,h.q.hv.2,h.so,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d1x2,wax3,hg,d0x1,d0x0,d3x0,d1x0]
       ·linarith only[h.so,hk,h.q.hv.2,d3x0,h.q.hc,h.b0,d0x0,h.q.he.2,h.pay.pole.1,ut,d1x2,wax3,hg,d0x1,h.q.hi,d1x0]
      ·rcases nu2 with d3x0|d3x0
       ·linarith only[h.so,hk,h.q.hv.2,d3x0,h.q.hc,h.b0,av,h.q.he.2,h.pay.pole.1,un,d1x2,wax3,hg,d0x1,d0x0,d1x0]
       ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x2,wax3,hg,d0x1,d0x0,d3x0,d1x0]
    ·rcases eqn3 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,d2x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,wax3,hg,d0x3,d1x1,d1x0,wax1]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d2x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,wax3,hg,d0x3,d1x1,d1x0,wax1]
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,d2x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,wax3,d1x0,hg,d0x3,d1x3,wax1]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d2x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,wax3,d1x0,hg,d0x3,d1x3,wax1]
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,d1x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,wax3,d2x0,hg,d0x3,d1x3,lmu3]
      ·rcases nu2 with d3x0|d3x0
       ·linarith only[h.so,hk,h.q.hv.2,h.q.hc,h.b0,av,h.q.he.2,h.pay.pole.1,un,wax3,d3x0,hg,d0x3,d0x0,d1x3,wax1]
       ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,wax3,hg,d0x3,d0x0,d1x3,d3x0,wax1]
     ·rcases nu3 with d2x0|d2x0
      ·rcases nu2 with d3x0|d3x0
       ·linarith only[hk,h.q.hv.2,h.so,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d1x2,wax3,hg,d0x3,d0x0,d3x0,d1x0]
       ·linarith only[h.so,hk,h.q.hv.2,d3x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x2,wax3,hg,d0x3,h.q.hi,d0x0,d1x0]
      ·rcases nu2 with d3x0|d3x0
       ·linarith only[h.so,hk,h.q.hv.2,d3x0,h.q.hc,h.b0,av,h.q.he.2,h.pay.pole.1,un,d1x2,wax3,hg,d0x3,d0x0,d1x0]
       ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x2,wax3,hg,d0x3,d0x0,d3x0,d1x0]
    ·rcases eqn3 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,wax3,d2x0,hg,d0x3,d1x1,d1x0,wax1]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,wax3,d2x0,hg,d0x3,d1x1,d1x0,wax1]
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,wax3,d2x0,hg,d0x3,d1x3,d1x0,wax1]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,wax3,d2x0,hg,d0x3,d1x3,d1x0,wax1]
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,d1x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,wax3,d2x0,hg,d0x3,d1x3,lmu3]
      ·rcases nu2 with d3x0|d3x0
       ·linarith only[h.so,hk,h.q.hv.2,d0x0,h.q.hc,h.b0,av,h.q.he.2,h.pay.pole.1,un,wax3,d3x0,hg,d0x3,lmu2,d1x3]
       ·rcases nu with d4x0|d4x0
        ·linarith only[h.so,hk,h.q.hv.2,h.q.hc,h.b0,av,h.q.he.2,h.pay.pole.1,un,wax3,d4x0,hg,d0x3,wax0,d1x3,wax1]
        ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,wax3,hg,d0x3,wax0,d4x0,d1x3,wax1]
     ·rcases nu3 with d2x0|d2x0
      ·rcases nu2 with d3x0|d3x0
       ·linarith only[hk,h.q.hv.2,h.so,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d1x2,wax3,hg,d0x3,d0x0,d3x0,d1x0]
       ·linarith only[h.so,hk,h.q.hv.2,d3x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x2,wax3,hg,d0x3,h.q.hi,d0x0,d1x0]
      ·rcases nu2 with d3x0|d3x0
       ·linarith only[h.so,hk,h.q.hv.2,d3x0,h.q.hc,h.b0,av,h.q.he.2,h.pay.pole.1,un,d1x2,wax3,hg,d0x3,d0x0,d1x0]
       ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x2,wax3,hg,d0x3,d0x0,d3x0,d1x0]
    ·rcases eqn3 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,d2x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,wax3,hg,d0x0,d1x1,d1x0,d0x2]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d2x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,wax3,hg,d0x0,d1x1,d1x0,d0x2]
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,d2x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,wax3,hg,d0x0,d1x3,d1x0,d0x2]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d2x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,wax3,hg,d0x0,d1x3,d1x0,d0x2]
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,d2x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,wax3,hg,d0x0,d1x3,d1x0,d0x2]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d2x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,wax3,hg,d0x0,d1x3,d1x0,d0x2]
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,rv,d2x0,g0x0,h.b0,h.q.he.2,av,h.pay.pole.1,un,d1x2,wax3,cm,lmu3,d0x2]
      ·rcases nu2 with d3x0|d3x0
       ·linarith only[h.so,hk,h.q.hv.2,d3x0,g0x0,h.b0,av,h.q.he.2,h.pay.pole.1,un,d1x2,wax3,cm,lmu2,rv,d0x2]
       ·rcases nu with d4x0|d4x0
        ·linarith only[h.so,hk,h.q.hv.2,d4x0,h.q.hc,h.b0,av,h.q.he.2,h.pay.pole.1,un,d1x2,wax3,hg,d0x0,wax0,d0x2]
        ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x2,wax3,hg,d0x0,wax0,d4x0,d0x2]
   ·rcases eqn2 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩
    ·rcases eqn3 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,hg,d2x0,wax1,d0x1,d1x1,d1x0,wax3]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,hg,d2x0,wax1,d0x1,d1x1,d1x0,wax3]
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,hg,d2x0,wax1,d0x1,d1x3,d1x0,wax3]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,hg,d2x0,wax1,d0x1,d1x3,d1x0,wax3]
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,d1x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,hg,d2x0,d0x1,d1x3,lmu3,wax3]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d1x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,hg,d2x0,d0x1,d1x3,lmu3,wax3]
     ·rcases nu3 with d2x0|d2x0
      ·rcases nu2 with d3x0|d3x0
       ·linarith only[hk,h.q.hv.2,h.so,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d1x2,hg,d1x0,d0x1,d0x0,d3x0,wax3]
       ·linarith only[h.so,hk,h.q.hv.2,d3x0,h.q.hc,h.b0,d0x0,h.q.he.2,h.pay.pole.1,ut,d1x2,hg,d1x0,d0x1,h.q.hi,wax3]
      ·rcases nu2 with d3x0|d3x0
       ·linarith only[h.so,hk,h.q.hv.2,d3x0,h.q.hc,h.b0,av,h.q.he.2,h.pay.pole.1,un,d1x2,hg,d1x0,d0x1,d0x0,wax3]
       ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x2,hg,d1x0,d0x1,d0x0,d3x0,wax3]
    ·rcases eqn3 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,hg,d2x0,wax1,d0x3,d1x1,d1x0,wax3]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,hg,d2x0,wax1,d0x3,d1x1,d1x0,wax3]
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,hg,d2x0,wax1,d0x3,d1x3,d1x0,wax3]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,hg,d2x0,wax1,d0x3,d1x3,d1x0,wax3]
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,d1x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,hg,d2x0,d0x3,d1x3,lmu3,wax3]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d1x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,hg,d2x0,d0x3,d1x3,lmu3,wax3]
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,rv,d2x0,g0x0,h.b0,h.q.he.2,av,h.pay.pole.1,un,d1x2,cm,d0x3,lmu3,wax3]
      ·rcases nu2 with d3x0|d3x0
       ·linarith only[h.so,hk,h.q.hv.2,d3x0,h.q.hc,h.b0,av,h.q.he.2,h.pay.pole.1,un,d1x2,hg,d1x0,d0x3,d0x0,wax3]
       ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x2,hg,d1x0,d0x3,d0x0,d3x0,wax3]
    ·rcases eqn3 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,hg,d2x0,wax1,d0x3,d1x1,d1x0,wax3]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,hg,d2x0,wax1,d0x3,d1x1,d1x0,wax3]
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,hg,d2x0,wax1,d0x3,d1x3,d1x0,wax3]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,hg,d2x0,wax1,d0x3,d1x3,d1x0,wax3]
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,d1x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,hg,d2x0,d0x3,d1x3,lmu3,wax3]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d1x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,hg,d2x0,d0x3,d1x3,lmu3,wax3]
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,rv,d2x0,g0x0,h.b0,h.q.he.2,av,h.pay.pole.1,un,d1x2,cm,d0x3,lmu3,wax3]
      ·rcases nu2 with d3x0|d3x0
       ·linarith only[h.so,hk,h.q.hv.2,d3x0,h.q.hc,h.b0,av,h.q.he.2,h.pay.pole.1,un,d1x2,hg,d1x0,d0x3,d0x0,wax3]
       ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x2,hg,d1x0,d0x3,d0x0,d3x0,wax3]
    ·rcases eqn3 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,d2x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,hg,d0x2,d0x0,d1x1,d1x0,wax3]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d2x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,hg,d0x2,d0x0,d1x1,d1x0,wax3]
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,d2x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,hg,d0x2,d0x0,d1x3,d1x0,wax3]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d2x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,hg,d0x2,d0x0,d1x3,d1x0,wax3]
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,d2x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,hg,d0x2,d0x0,d1x3,d1x0,wax3]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d2x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,hg,d0x2,d0x0,d1x3,d1x0,wax3]
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,rv,d2x0,g0x0,h.b0,h.q.he.2,av,h.pay.pole.1,un,d1x2,cm,d0x2,lmu3,wax3]
      ·rcases nu2 with d3x0|d3x0
       ·linarith only[h.so,hk,h.q.hv.2,d3x0,g0x0,h.b0,av,h.q.he.2,h.pay.pole.1,un,d1x2,cm,d0x2,lmu2,rv,wax3]
       ·rcases nu with d4x0|d4x0
        ·linarith only[h.so,hk,h.q.hv.2,d4x0,h.q.hc,h.b0,av,h.q.he.2,h.pay.pole.1,un,d1x2,hg,d0x2,d0x0,wax0,wax3]
        ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x2,hg,d0x2,d0x0,wax0,d4x0,wax3]
   ·rcases eqn2 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩
    ·rcases eqn3 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,d2x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,hg,wax0,d0x1,d1x1,d1x0,wax2]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d2x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,hg,wax0,d0x1,d1x1,d1x0,wax2]
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,d2x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,hg,wax0,d0x1,d1x3,d1x0,wax2]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d2x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,hg,wax0,d0x1,d1x3,d1x0,wax2]
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,d2x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,hg,wax0,d0x1,d1x3,d1x0,wax2]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d2x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,hg,wax0,d0x1,d1x3,d1x0,wax2]
     ·rcases nu3 with d2x0|d2x0
      ·rcases nu2 with d3x0|d3x0
       ·linarith only[hk,h.q.hv.2,h.so,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d1x2,hg,wax0,d0x1,d0x0,d3x0,wax2]
       ·linarith only[h.so,hk,h.q.hv.2,d3x0,h.q.hc,h.b0,d0x0,h.q.he.2,h.pay.pole.1,ut,d1x2,hg,wax0,d0x1,h.q.hi,wax2]
      ·rcases nu2 with d3x0|d3x0
       ·linarith only[h.so,hk,h.q.hv.2,d3x0,h.q.hc,h.b0,av,h.q.he.2,h.pay.pole.1,un,d1x2,hg,wax0,d0x1,d0x0,wax2]
       ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x2,hg,wax0,d0x1,d0x0,d3x0,wax2]
    ·rcases eqn3 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,d2x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,hg,wax0,d0x3,d1x1,d1x0,wax2]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d2x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,hg,wax0,d0x3,d1x1,d1x0,wax2]
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,d2x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,hg,wax0,d0x3,d1x3,d1x0,wax2]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d2x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,hg,wax0,d0x3,d1x3,d1x0,wax2]
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,d2x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,hg,wax0,d0x3,d1x3,d1x0,wax2]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d2x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,hg,wax0,d0x3,d1x3,d1x0,wax2]
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,rv,d2x0,g0x0,h.b0,h.q.he.2,av,h.pay.pole.1,un,d1x2,cm,d0x3,lmu3,wax2]
      ·rcases nu2 with d3x0|d3x0
       ·linarith only[h.so,hk,h.q.hv.2,d3x0,h.q.hc,h.b0,av,h.q.he.2,h.pay.pole.1,un,d1x2,hg,wax0,d0x3,d0x0,wax2]
       ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x2,hg,wax0,d0x3,d0x0,d3x0,wax2]
    ·rcases eqn3 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,d2x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,hg,wax0,d0x3,d1x1,d1x0,wax2]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d2x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,hg,wax0,d0x3,d1x1,d1x0,wax2]
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,d2x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,hg,wax0,d0x3,d1x3,d1x0,wax2]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d2x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,hg,wax0,d0x3,d1x3,d1x0,wax2]
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,d2x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,hg,wax0,d0x3,d1x3,d1x0,wax2]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d2x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,hg,wax0,d0x3,d1x3,d1x0,wax2]
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,rv,d2x0,g0x0,h.b0,h.q.he.2,av,h.pay.pole.1,un,d1x2,cm,d0x3,lmu3,wax2]
      ·rcases nu2 with d3x0|d3x0
       ·linarith only[h.so,hk,h.q.hv.2,d3x0,h.q.hc,h.b0,av,h.q.he.2,h.pay.pole.1,un,d1x2,hg,wax0,d0x3,d0x0,wax2]
       ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x2,hg,wax0,d0x3,d0x0,d3x0,wax2]
    ·rcases eqn3 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,d2x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,hg,d0x2,wax0,d1x1,d1x0,wax2]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d2x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,hg,d0x2,wax0,d1x1,d1x0,wax2]
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,d2x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,hg,d0x2,wax0,d1x3,d1x0,wax2]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d2x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,hg,d0x2,wax0,d1x3,d1x0,wax2]
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,d2x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,hg,d0x2,wax0,d1x3,d1x0,wax2]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d2x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,hg,d0x2,wax0,d1x3,d1x0,wax2]
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,rv,d2x0,g0x0,h.b0,h.q.he.2,av,h.pay.pole.1,un,d1x2,cm,d0x2,lmu3,wax2]
      ·rcases nu2 with d3x0|d3x0
       ·linarith only[h.so,hk,h.q.hv.2,d3x0,g0x0,h.b0,av,h.q.he.2,h.pay.pole.1,un,d1x2,cm,d0x2,lmu2,rv,wax2]
       ·rcases nu with d4x0|d4x0
        ·linarith only[h.so,hk,h.q.hv.2,d4x0,g0x0,h.b0,av,h.q.he.2,h.pay.pole.1,un,d1x2,cm,d0x2,lmu,rv,wax2]
        ·rcases nearDiv53 nuq3 with d5x0|⟨d5x0,d5x1⟩
         ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d2x0,g0x0,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x2,cm,d0x2,wax0,d5x0,wax2]
         ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
          ·linarith only[re,d6x0,hk,g0x0,h.q.hK,rv,h.pay.pole.1,ut,d1x2,cm,d0x2,wax0,wax2]
          ·have vr:=hv d6x0
           rcases nearDiv53 nuq2 with d7x0|⟨d7x0,d7x1⟩
           ·linarith only[h.so,h.q.hv.2,hk,g0x0,h.b0,h.q.hi,h.q.he.2,h.pay.pole.1,ut,d1x2,cm,d0x2,wax0,d7x0,d3x0,wax2]
           ·rcases nearDiv53 nuq with d8x0|⟨d8x0,d8x1⟩
            ·linarith only[h.so,h.q.hv.2,g0x0,h.b0,h.q.hi,h.q.he.2,h.pay.pole.1,ut,d1x2,cm,d0x2,wax0,d8x0,d4x0,hk,wax2]
            ·rcases splitGap53 h.q.hp (by decide) (0) with d9x0|d9x0
             ·exfalso;linarith only[vr,h.q.he.2,d9x0]
             ·linarith only[d9x0,ie,h.q.hi,g0x0,h.b0,h.so,h.pay.pole.1,ut,d1x2,cm,d0x2,wax0,hk,h.q.he.2,wax2]
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y3:=rest3 (by omega)
   simp only[JSpec72,eSpec] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with d0x0|d0x0
   ·rcases nu2 with d1x0|d1x0
    ·rcases nu with d2x0|d2x0
     ·linarith only[hk,h.q.hv.2,h.so,d0x0,av,h.b0,h.q.he.2,cm,h.pay.pole.1,un,y2,hL,y,lmu3,d2x0,y3,d1x0,g0x0]
     ·linarith only[cm,hk,h.q.hv.2,d2x0,d0x0,h.so,h.b0,h.q.hi,h.q.he.2,h.pay.pole.1,un,y,rv,lmu3,y2,av,y3,d1x0,g0x0]
    ·rcases nu with d2x0|d2x0
     ·linarith only[cm,hk,h.q.hv.2,d1x0,d0x0,h.so,h.b0,h.q.hi,h.q.he.2,h.pay.pole.1,un,y2,lmu3,rv,y,av,y3,d2x0,g0x0]
     ·linarith only[cm,hk,h.q.hv.2,d1x0,d0x0,h.so,h.b0,h.q.hi,h.q.he.2,h.pay.pole.1,un,y2,rv,y,d2x0,av,y3,lmu3,g0x0]
   ·rcases nu2 with d1x0|d1x0
    ·rcases nu with d2x0|d2x0
     ·linarith only[cm,hk,h.q.hv.2,d0x0,d1x0,h.so,h.b0,h.q.hi,h.q.he.2,h.pay.pole.1,un,lmu2,y,y2,d2x0,av,y3,lmu3,g0x0]
     ·linarith only[cm,hk,h.q.hv.2,d1x0,h.so,h.b0,h.q.hi,h.q.he.2,h.pay.pole.1,un,y,rv,lmu2,y2,av,y3,d2x0,g0x0]
    ·rcases nu with d2x0|d2x0
     ·linarith only[cm,hk,h.q.hv.2,d2x0,h.so,h.b0,h.q.hi,h.q.he.2,h.pay.pole.1,un,y2,lmu,rv,y,av,y3,d1x0,g0x0]
     ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
      ·exfalso;linarith only[d3x0,g0x0]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d0x0,h.q.he.2,h.b0,d3x1,h.pay.pole.1,ut,y2,rv,y,lmu3,d2x0,y3,d1x0,g0x0]
      ·linarith only[h.so,d3x1,h.q.hv.2,h.q.hi,d0x0,hk,h.b0,h.q.he.2,h.pay.pole.1,ut,y2,rv,y,lmu3,d2x0,y3,d1x0,d3x0]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d3x1,d0x0,h.b0,h.q.he.2,h.pay.pole.1,ut,y2,rv,y,lmu3,d2x0,y3,d1x0,d3x0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog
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
  ·have extraJ:=mainJ g0x0
   simp only[Main,JSpec72,eSpec] at extraJ
   have extra:=mainY g0x0
   simp only[Main,TSpec62,psiSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[hw,high.eq,h.b0,h.q.hv.2,h.q.hv.1,h.so,h.q.ha,wax0,hg]
   ·exfalso;linarith only[h.q.hv.1,hw,h.q.hv.2,h.q.ha,h.so,h.b0,wax0,high.eq,hg]
   ·rcases (Narrow73.main2 extra wax0 (by decide)) with ⟨d0x0,d0x1,d0x2⟩
    ·rcases (Narrow73.main2 extraJ wax0 (by decide)) with ⟨d1x0,d1x1,d1x2⟩
     ·linarith only[high.eq,h.so,av,h.q.hv.2,un,h.q.hc,h.b0,h.pay.pole.1,hg,la,wax1,wax2,d0x2,d1x2,wax0]
   ·rcases (Narrow73.main3 extra wax0 (by decide)) with ⟨d0x0,d0x1⟩
    ·rcases (Narrow73.main3 extraJ wax0 (by decide)) with ⟨d1x0,d1x1⟩
     ·rcases splitGap53 h.q.hp (by decide) (14) with d2x0|d2x0
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·rcases splitGap53 h.q.hp (by decide) (13) with d4x0|d4x0
        ·exfalso;linarith only[d4x0,high.eq,h.q.hv.2,h.q.hv.1,h.q.ha,h.so,h.b0,h.q.he.2,hg,wax0]
        ·rcases step53 r (28) with d5x0|d5x0
         ·exfalso;linarith only[h.q.hv.1,high.eq,d4x0,h.q.ha,ie,h.so,hg,d5x0,h.b0,wax0]
         ·rcases step53 k (17) with d6x0|d6x0
          ·rcases step53 i (0) with d7x0|d7x0
           ·exfalso;linarith only[d7x0,h.q.hv.1,h.so,d6x0,d5x0,h.b0,wax0]
           ·rcases h.highCash64 high with ⟨d8x0,d8x1⟩|d8x0|⟨d8x0,d8x1,d8x2,d8x3⟩|⟨d8x0,d8x1,d8x2,d8x3⟩
            ·linarith only[h.q.hv.2,h.so,d7x0,av,d4x0,g0x0,d8x0,cm,ie,h.b0,h.q.hL,wax1,d0x1,high.eq,d1x1,wax0]
            ·linarith only[h.q.hv.2,d7x0,h.pay.pole.1,cm,d5x0,g0x0,d4x0,high.eq,ut,h.q.hL,wax1,d0x1,d8x0,d1x1,wax0]
            ·exfalso;linarith only[h.q.hv.1,high.eq,h.q.he.2,d8x1,h.q.hv.2,h.b0,h.so,hg,d2x0,wax0]
            ·exfalso;linarith only[h.q.hv.1,high.eq,h.so,h.q.he.2,h.b0,d8x2,hg,d2x0,wax0]
          ·linarith only[h.q.hi,h.q.hc,h.pay.pole.1,d4x0,la,h.b0,d3x0,d6x0,wax0,high.eq,ut,h.q.hL,wax1,d0x1,d1x1,d5x0]
       ·exfalso;linarith only[high.eq,d3x1,d3x3,d2x0,hg,h.q.he.2,wax0]
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·linarith only[d2x0,h.q.he.1,wax0,g0x0,h.b0,d3x0,h.pay.pole.1,ut,h.q.hL,wax1,d0x1,h.so,d1x1,cm]
       ·linarith only[d3x0,ie,high.eq,h.q.hi,d2x0,g0x0,wax0,h.pay.pole.1,ut,h.q.hL,wax1,d0x1,d3x1,d1x1,cm]
   ·rcases (Narrow73.main4 extra wax0 (by decide)) with ⟨d0x0,d0x1,d0x2,d0x3⟩
    ·rcases (Narrow73.main4 extraJ wax0 (by decide)) with ⟨d1x0,d1x1,d1x2,d1x3⟩
     ·linarith only[av,high.eq,h.b0,h.so,h.q.hv.2,h.q.hc,h.q.he.2,hg,h.pay.pole.1,un,wax1,wax3,d0x3,d1x3,wax0]
   ·rcases (Narrow73.main5 extra wax0 (by decide)) with ⟨d0x0,d0x1,d0x2⟩
    ·rcases (Narrow73.main5 extraJ wax0 (by decide)) with ⟨d1x0,d1x1,d1x2⟩
     ·rcases splitGap53 h.q.hp (by decide) (11) with d2x0|d2x0
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·rcases splitGap53 h.q.hp (by decide) (10) with d4x0|d4x0
        ·exfalso;linarith only[h.q.hv.2,h.q.hv.1,d4x0,h.q.ha,high.eq,h.q.he.2,h.b0,hg,h.so,wax0]
        ·rcases step53 k (20) with d5x0|d5x0
         ·linarith only[ie,h.q.hv.1,d5x0,h.b0,g0x0,h.so,cm,d4x0,h.pay.pole.1,ut,h.q.hL,wax2,d0x2,d1x2,wax0]
         ·rcases step53 r (22) with d6x0|d6x0
          ·exfalso;linarith only[hg,high.eq,d5x0,h.q.ha,d6x0,wax0]
          ·linarith only[h.so,d6x0,g0x0,h.b0,d3x0,cm,d4x0,h.pay.pole.1,ut,h.q.hL,wax2,d0x2,d1x2,wax0]
       ·exfalso;linarith only[d2x0,d3x1,high.eq,d3x3,h.q.he.2,hg,wax0]
      ·linarith only[d2x0,h.so,h.q.hi,h.q.hv.2,g0x0,h.b0,ie,cm,h.pay.pole.1,ut,h.q.hL,wax2,d0x2,d1x2,wax0]
   ·rcases (Narrow73.main6 extra wax0 (by decide)) with ⟨d0x0,d0x1,d0x2,_⟩
    ·rcases (Narrow73.main6 extraJ wax0 (by decide)) with ⟨d1x0,d1x1,d1x2,_⟩
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·linarith only[h.q.he.2,ut,lm,d2x0,g0x0,high.eq,cm,high.w2,h.pay.pole.1,wax1,wax2,d0x2,d1x2,wax0]
      ·linarith only[d2x0,h.q.hi,high.eq,g0x0,h.q.he.2,cm,high.w2,h.pay.pole.1,ut,wax1,wax2,d0x2,d2x1,d1x2,wax0]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases extra with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
     ·exfalso;linarith only[d0x0,wax0]
     ·exfalso;linarith only[d0x0,wax0]
     ·exfalso;linarith only[d0x0,wax0]
     ·exfalso;linarith only[d0x0,wax0]
     ·exfalso;linarith only[d0x0,wax0]
     ·exfalso;linarith only[d0x0,wax0]
     ·exfalso;linarith only[d0x0,wax0]
     ·rcases (Narrow73.main7 extraJ wax0 (by decide)) with ⟨d1x0,d1x1⟩
      ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
       ·linarith only[ut,lm,d2x0,g0x0,high.eq,cm,high.w2,h.pay.pole.1,h.q.he.2,h.q.hL,y7,d0x1,d1x1,wax0]
       ·linarith only[d2x0,h.q.hi,high.eq,g0x0,h.q.he.2,cm,high.w2,h.pay.pole.1,ut,h.q.hL,y7,d0x1,d2x1,d1x1,wax0]
    ·rcases (Narrow73.main7 extra wax0 (by decide)) with ⟨d0x0,d0x1⟩
     ·rcases (Narrow73.main7 extraJ wax0 (by decide)) with ⟨d1x0,d1x1⟩
      ·linarith only[ge8,h.q.he.2,h.q.hv.2,h.q.hi,g0x0,cm,high.w2,h.pay.pole.1,ut,h.q.hL,wax1,d0x1,high.w5,d1x1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[av,high.eq,h.q.hv.2,g0x1,d0x0,h.b0,h.q.he.2,h.so,h.pay.pole.1,un,h.q.hL,y,y2,y3,g0x0]
   ·linarith only[h.so,av,g0x1,high.eq,h.q.hv.2,h.b0,g0x0,h.q.he.2,h.pay.pole.1,un,d0x1,y,y2,y3,d0x0]
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·linarith only[g0x1,h.q.hv.2,g0x0,h.q.ha,lm,d1x0,ie,d2x0,high.eq,h.q.hL,y,y2,av,y3,d0x0]
     ·rcases splitGap53 h.q.hp (by decide) (20) with d3x0|d3x0
      ·exfalso;linarith only[h.q.he.2,h.q.hv.2,h.q.ha,d3x0,g0x0,lm,h.q.hv.1]
      ·rcases step53 r (42) with d4x0|d4x0
       ·exfalso;linarith only[high.eq,d2x1,h.q.ha,d3x0,d4x0,g0x0]
       ·linarith only[high.eq,d4x0,g0x1,d2x1,d1x0,g0x0,h.q.hi,lm,h.pay.pole.1,ut,h.q.hL,y,y2,y3,d0x0]
     ·rcases step53 i (0) with d3x0|d3x0
      ·linarith only[g0x1,high.eq,g0x0,h.q.ha,lm,d3x0,d1x0,d2x1,h.pay.pole.1,ut,h.q.hL,y,y2,y3,d0x0]
      ·exfalso;linarith only[d3x0,d1x0,h.q.he.2,d2x1]
     ·linarith only[d1x0,g0x0,h.q.hv.2,ie,lm,g0x1,high.eq,h.pay.pole.1,ut,h.q.hL,y,y2,d2x1,y3,d0x0]
     ·linarith only[g0x1,high.eq,g0x0,lm,h.q.he.2,ie,d2x1,d1x0,h.pay.pole.1,ut,h.q.hL,y,y2,y3,d0x0]
    ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·exfalso;linarith only[d2x0,d1x4]
     ·rcases splitGap53 h.q.hp (by decide) (21) with d3x0|d3x0
      ·exfalso;linarith only[d1x0,h.q.he.2,high.w2,h.q.hv.2,d3x0,high.eq,d1x1,g0x0]
      ·linarith only[high.eq,h.q.hv.2,g0x1,g0x0,d3x0,h.q.hi,ie,h.pay.pole.1,ut,h.q.hL,y,y2,d1x1,y3,d0x0]
     ·exfalso;linarith only[d2x2,high.w2,d1x0,h.q.he.2,h.q.hi,d1x1]
     ·exfalso;linarith only[d1x0,d2x1,ie,high.w2,d1x1]
     ·exfalso;linarith only[ie,d2x1,d1x0,high.w2,d1x1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[av,g0x1,h.q.hv.2,d0x0,high.eq,h.b0,h.q.he.2,h.so,h.pay.pole.1,un,h.q.hL,y,y2,y3,g0x0]
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases splitGap53 h.q.hp (by decide) (31) with d2x0|d2x0
     ·exfalso;linarith only[h.q.he.2,h.q.hv.2,d2x0,h.q.ha,lm,g0x0,h.q.hv.1]
     ·linarith only[g0x0,h.so,d1x0,d2x0,h.b0,cm,h.q.he.1,h.pay.pole.1,ut,d0x1,y,y2,y3,d0x0]
    ·rcases splitGap53 h.q.hp (by decide) (32) with d2x0|d2x0
     ·exfalso;linarith only[d2x0,h.q.hv.2,d1x1,high.eq,d1x0,h.q.he.2,g0x0,high.w2]
     ·linarith only[d2x0,g0x1,h.q.hv.2,high.eq,g0x0,ie,h.q.hi,h.pay.pole.1,ut,d0x1,y,y2,d1x1,y3,d0x0]
   ·linarith only[d0x0,g0x0,h.q.hi,h.q.hv.2,h.q.he.2,cm,high.w2,h.pay.pole.1,ut,h.q.hL,y,y2,high.w5,y3]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,high.eq,h.q.hv.2,high.w2,g0x1,h.b0,h.q.he.2,h.so,h.pay.pole.1,un,h.q.hL,y,y2,y3,g0x0]
theorem trialCases73jpsid:JRules72 .d .psi 32 ⟨1322042689929920,1322042689929920,-3530971889092288,862501468938392,902984475607752,-1765485944546144,-459541220991528,0,33260487484900,1476605098510944,0,3615715214430502912,-547689866076844,0,55171435767067,0,16981771367392⟩ 27213778234695 5442755646939:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,JSpec72,dSpec] at jetCost
  have cashZ : 0<z ∨ 4*(k-r+w)≤ -3*32 ∨ (4*(k-r+w)= -2*32 ∧ 4*32≤yJ) ∨ (4*(k-r+w)= -32 ∧ 2*32≤yJ) ∨ 0≤4*(k-r+w):=by
    by_cases hz72:z=0
    ·have hh:=jzero rfl hz72
     clear * - hh hb0
     omega
    have:=h.cz
    omega
  simp only[Zero,TSpec62,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases (Narrow73.zero0 mix z0x0 (by decide)) with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
   ·rcases (Narrow73.zero0 jetCost z0x0 (by decide)) with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·linarith only[z0x0,erz,ezr,h.q.hc,h.pay.pole.1,un,z0x1,z0x3,d0x3,d1x3]
    ·linarith only[z0x0,erz,ezr,h.q.hc,h.pay.pole.1,un,z0x1,z0x3,d0x3,d1x4]
   ·rcases (Narrow73.zero0 jetCost z0x0 (by decide)) with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·linarith only[z0x0,erz,ezr,h.q.hc,h.pay.pole.1,un,z0x1,z0x3,d0x4,d1x3]
    ·linarith only[z0x0,erz,ezr,h.q.hc,h.pay.pole.1,un,z0x1,z0x3,d0x4,d1x4]
  ·rcases (Narrow73.zero1 mix z0x0 (by decide)) with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩
   ·rcases (Narrow73.zero1 jetCost z0x0 (by decide)) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·linarith only[erz,h.q.hc,ezr,h.pay.pole.1,un,h.q.hL,z0x1,d0x1,d1x1,z0x0]
    ·linarith only[erz,h.q.hc,ezr,h.pay.pole.1,un,h.q.hL,z0x1,d0x1,d1x2,z0x0]
   ·rcases (Narrow73.zero1 jetCost z0x0 (by decide)) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·linarith only[erz,h.q.hc,ezr,h.pay.pole.1,un,h.q.hL,z0x1,d0x2,d1x1,z0x0]
    ·linarith only[erz,h.q.hc,ezr,h.pay.pole.1,un,h.q.hL,z0x1,d0x2,d1x2,z0x0]
  ·rcases (Narrow73.zero2 mix z0x0 (by decide)) with ⟨d0x0,d0x1⟩
   ·rcases (Narrow73.zero2 jetCost z0x0 (by decide)) with ⟨d1x0,d1x1⟩
    ·linarith only[ezr,h.q.hc,erz,h.pay.pole.1,un,h.q.hL,z0x1,d0x1,d1x1,z0x0]
  ·rcases (Narrow73.zero3 mix z0x0 (by decide)) with ⟨d0x0,d0x1⟩
   ·rcases (Narrow73.zero3 jetCost z0x0 (by decide)) with ⟨d1x0,d1x1⟩
    ·linarith only[ezr,h.q.hc,erz,h.pay.pole.1,un,h.q.hL,z0x1,d0x1,d1x1,z0x0]
  ·rcases (Narrow73.zero4 mix z0x0 (by decide)) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases (Narrow73.zero4 jetCost z0x0 (by decide)) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·rcases cashZ with d2x0|d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|d2x0
     ·rcases splitGap53 h.q.hp (by decide) (3) with d3x0|d3x0
      ·exfalso;linarith only[d3x0,h.q.hv.1,kwz,ez,z0x0]
      ·linarith only[h.so,kz,d3x0,ez,h.q.hc,h.b0,h.q.hi,h.pay.pole.1,ut,h.q.hL,z0x1,d0x2,d1x2,z0x0]
     ·exfalso;linarith only[d0x0,d2x0]
     ·exfalso;linarith only[d0x0,d2x0]
     ·linarith only[h.so,kz,kwz,ez,h.q.hc,h.b0,h.q.hi,h.pay.pole.1,ut,h.q.hL,z0x1,d0x2,z0x0,d2x1]
     ·exfalso;linarith only[d2x0,z0x0]
    ·linarith only[h.so,kz,kwz,ez,h.q.hc,h.b0,h.q.hi,h.pay.pole.1,ut,h.q.hL,z0x1,d0x2,d1x2,z0x0]
    ·exfalso;linarith only[d0x0,d1x0]
   ·rcases (Narrow73.zero4 jetCost z0x0 (by decide)) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[h.so,kz,kwz,ez,h.q.hc,h.b0,h.q.hi,h.pay.pole.1,ut,h.q.hL,z0x1,d0x2,d1x2,z0x0]
    ·linarith only[h.so,kz,kwz,ez,h.q.hc,h.b0,h.q.hi,h.pay.pole.1,ut,h.q.hL,z0x1,d0x2,d1x2,z0x0]
    ·exfalso;linarith only[d0x0,d1x0]
   ·rcases (Narrow73.zero4 jetCost z0x0 (by decide)) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d1x0,d0x0]
    ·exfalso;linarith only[d1x0,d0x0]
    ·linarith only[ez,kwz,h.q.he.2,h.q.hc,h.q.hi,kz,h.pay.pole.1,ut,h.q.hL,z0x1,d0x1,d1x1,d0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[JSpec72,dSpec] at jetCost
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.q.hi,d1x0,h.q.he.2,h.q.hK,h.so,h.q.hc,h.b0,h.q.hv.2,h.pay.pole.1,ut,h.q.hL,z0x1,d0x1,jetCost,hg]
    ·linarith only[z0x0,d1x0,h.q.he.2,h.so,h.q.hc,h.b0,h.q.hv.2,av,h.pay.pole.1,un,h.q.hL,z0x1,d0x1,jetCost,hg]
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.so,d0x0,h.q.he.2,h.q.hi,h.q.hv.2,h.q.hc,h.b0,d1x0,h.pay.pole.1,ut,h.q.hL,z0x1,d0x2,jetCost,hg]
    ·linarith only[h.so,z0x0,h.q.he.2,h.q.hv.2,h.q.hc,h.b0,av,d1x0,h.pay.pole.1,un,h.q.hL,z0x1,d0x2,jetCost,hg]
   ·exfalso;linarith only[z0x0,d0x0]
   ·exfalso;linarith only[z0x0,d0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exfalso;linarith only[z0x0,d0x0]
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.so,z0x0,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,d1x0,h.pay.pole.1,ut,h.q.hL,z0x1,d0x2,jetCost,hg]
    ·rcases step53 r (36) with d2x0|d2x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 r (34) with d4x0|d4x0
       ·exfalso;linarith only[h.so,z0x0,h.q.ha,h.q.hv.2,h.b0,d4x0,d1x0,h.q.hv.1,hg]
       ·rcases h.bucket hg with d5x0|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩
        ·rcases step53 i (0) with d6x0|d6x0
         ·rcases step53 k (14) with d7x0|d7x0
          ·exfalso;linarith only[z0x0,d6x0,d4x0,h.so,h.b0,h.q.hv.1,d7x0]
          ·linarith only[cm,z0x0,h.q.he.2,h.q.hi,d3x0,d5x0,av,d1x0,h.pay.pole.1,h.q.ha,h.q.hL,z0x1,d0x2,jetCost,d7x0]
         ·rcases step53 k (13) with d7x0|d7x0
          ·exfalso;linarith only[h.q.hv.2,z0x0,d7x0,h.so,h.b0,h.q.hv.1,d4x0]
          ·linarith only[cm,h.q.he.2,z0x0,d6x0,ut,d5x0,d7x0,h.pay.pole.1,d3x0,h.q.hL,z0x1,d0x2,jetCost,d4x0]
        ·exfalso;linarith only[gr,d2x0,d5x0]
        ·exfalso;linarith only[gr,d2x0,d5x0]
        ·exfalso;linarith only[gr,d2x0,d5x0]
      ·exfalso;linarith only[d3x3,z0x0,d2x0,d3x1,d1x0,hg]
     ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·linarith only[cm,z0x0,d4x0,h.so,d3x0,h.b0,h.q.he.2,h.pay.pole.1,ut,h.q.hL,z0x1,d0x2,jetCost,d2x0]
       ·rcases step53 k (16) with d5x0|d5x0
        ·exfalso;linarith only[z0x0,d5x0,d4x3,d2x0]
        ·linarith only[cm,z0x0,h.q.hi,h.q.he.2,ie,d2x0,d3x0,d5x0,h.pay.pole.1,ut,h.q.hL,z0x1,d0x2,jetCost]
      ·linarith only[av,z0x0,d3x1,d1x0,h.q.he.2,h.b0,h.so,h.q.hv.2,h.pay.pole.1,un,h.q.hL,z0x1,d0x2,jetCost,d3x0]
      ·linarith only[d3x1,h.q.hv.2,h.so,d1x0,z0x0,h.b0,h.q.he.2,av,h.pay.pole.1,un,h.q.hL,z0x1,d0x2,jetCost,d3x0]
      ·linarith only[z0x0,h.q.hv.2,h.so,d3x1,d1x0,h.b0,h.q.he.2,av,h.pay.pole.1,un,h.q.hL,z0x1,d0x2,jetCost,d3x0]
   ·exfalso;linarith only[z0x0,d0x0]
   ·exfalso;linarith only[z0x0,d0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exfalso;linarith only[d0x0,z0x0]
   ·exfalso;linarith only[d0x1,z0x0]
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.so,d1x0,h.q.he.2,h.q.hi,h.q.hc,h.b0,hg,h.q.hv.2,h.pay.pole.1,ut,d0x1,z0x2,d0x2,jetCost,z0x0]
    ·rcases step53 r (33) with d2x0|d2x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·linarith only[d1x0,ie,cm,ef,h.so,h.b0,d3x0,her,z0x0,ut,h.pay.pole.1,d0x1,z0x2,d0x2,jetCost,h.q.ha]
      ·exfalso;linarith only[d3x3,d1x0,d3x1,d0x0,hg,d2x0]
     ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·linarith only[cm,h.so,d4x0,d3x0,h.b0,d2x0,h.pay.pole.1,ut,d0x1,z0x2,d0x2,ef,jetCost,z0x0]
       ·rcases splitGap53 h.q.hp (by decide) (16) with d5x0|d5x0
        ·exfalso;linarith only[d5x0,h.q.he.2,d2x0]
        ·linarith only[h.q.he.2,cm,ie,h.q.hi,h.so,d3x0,h.b0,d5x0,h.pay.pole.1,ut,d0x1,z0x2,d0x2,jetCost,z0x0]
      ·linarith only[d3x0,h.so,av,d3x1,h.q.hv.2,h.b0,h.q.he.2,d1x0,h.pay.pole.1,un,d0x1,z0x2,d0x2,jetCost,d0x0]
      ·linarith only[d1x0,d3x1,h.q.hv.2,d0x0,h.so,h.b0,av,h.q.he.2,h.pay.pole.1,un,d0x1,z0x2,d0x2,jetCost,d3x0]
      ·linarith only[av,d0x0,h.q.he.2,d3x1,d1x0,h.b0,h.so,h.q.hv.2,h.pay.pole.1,un,d0x1,z0x2,d0x2,jetCost,d3x0]
   ·linarith only[hw,ef,ie,h.q.he.2,gr,h.b0,cm,h.q.hi,h.pay.pole.1,ut,h.q.hL,z0x2,d0x1,jetCost,d0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exfalso;linarith only[d0x0,z0x0]
   ·exfalso;linarith only[d0x1,z0x0]
   ·exfalso;linarith only[d0x0,z0x0]
   ·linarith only[hw,ef,ie,h.q.he.2,gr,h.b0,ut,cm,h.pay.pole.1,h.q.hi,h.q.hL,z0x2,d0x1,jetCost,z0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exfalso;linarith only[d0x0,z0x0]
   ·exfalso;linarith only[d0x1,z0x0]
   ·exfalso;linarith only[d0x0,z0x0]
   ·linarith only[hw,ef,ie,h.q.he.2,gr,h.b0,h.pay.pole.1,cm,h.q.hi,ut,h.q.hL,z0x1,d0x1,jetCost,z0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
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
   ·rcases eqn2 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩
    ·rcases eqn3 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,d2x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d1x0,wax1,d0x1,hg,lmu3,d1x1]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d2x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x0,wax1,d0x1,hg,lmu3,d1x1]
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,d2x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d1x3,d1x0,wax1,d0x1,hg,d1x1]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d2x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x3,d1x0,wax1,d0x1,hg,d1x1]
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,d1x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d1x3,d2x0,wax1,d0x1,hg,lmu3]
      ·rcases nu2 with d3x0|d3x0
       ·linarith only[h.so,hk,h.q.hv.2,h.q.hc,h.b0,av,h.q.he.2,h.pay.pole.1,un,d1x3,d3x0,wax1,d0x1,d0x0,hg,d1x1]
       ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x3,wax1,d0x1,d0x0,hg,d3x0,d1x1]
     ·rcases nu3 with d2x0|d2x0
      ·rcases nu2 with d3x0|d3x0
       ·linarith only[hk,h.q.hv.2,h.so,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d1x2,wax1,d0x1,d0x0,hg,d3x0,d1x0]
       ·linarith only[h.so,hk,h.q.hv.2,d3x0,h.q.hc,h.b0,d0x0,h.q.he.2,h.pay.pole.1,ut,d1x2,wax1,d0x1,h.q.hi,hg,d1x0]
      ·rcases nu2 with d3x0|d3x0
       ·linarith only[h.so,hk,h.q.hv.2,d3x0,h.q.hc,h.b0,av,h.q.he.2,h.pay.pole.1,un,d1x2,wax1,d0x1,d0x0,hg,d1x0]
       ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x2,wax1,d0x1,d0x0,hg,d3x0,d1x0]
    ·rcases eqn3 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,d2x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d1x1,wax1,d0x3,hg,d1x0,d0x1]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d2x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x1,wax1,d0x3,hg,d1x0,d0x1]
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,d2x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d1x3,d1x0,wax1,d0x3,hg,d0x1]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d2x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x3,d1x0,wax1,d0x3,hg,d0x1]
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,d1x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d1x3,d2x0,wax1,d0x3,hg,lmu3]
      ·rcases nu2 with d3x0|d3x0
       ·linarith only[h.so,hk,h.q.hv.2,h.q.hc,h.b0,av,h.q.he.2,h.pay.pole.1,un,d1x3,d3x0,wax1,d0x3,d0x0,hg,d0x1]
       ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x3,wax1,d0x3,d0x0,hg,d3x0,d0x1]
     ·rcases nu3 with d2x0|d2x0
      ·rcases nu2 with d3x0|d3x0
       ·linarith only[hk,h.q.hv.2,h.so,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d1x2,wax1,d0x3,d0x0,hg,d3x0,d1x0]
       ·linarith only[h.so,hk,h.q.hv.2,d3x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x2,wax1,d0x3,h.q.hi,hg,d0x0,d1x0]
      ·rcases nu2 with d3x0|d3x0
       ·linarith only[h.so,hk,h.q.hv.2,d3x0,h.q.hc,h.b0,av,h.q.he.2,h.pay.pole.1,un,d1x2,wax1,d0x3,d0x0,hg,d1x0]
       ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x2,wax1,d0x3,d0x0,hg,d3x0,d1x0]
    ·rcases eqn3 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d1x1,d2x0,wax1,d0x3,hg,d1x0,d0x1]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x1,d2x0,wax1,d0x3,hg,d1x0,d0x1]
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d1x3,d2x0,wax1,d0x3,hg,d1x0,d0x1]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x3,d2x0,wax1,d0x3,hg,d1x0,d0x1]
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,d1x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d1x3,d2x0,wax1,d0x3,hg,lmu3]
      ·rcases nu2 with d3x0|d3x0
       ·linarith only[h.so,hk,h.q.hv.2,d0x0,h.q.hc,h.b0,av,h.q.he.2,h.pay.pole.1,un,d1x3,d3x0,wax1,d0x3,lmu2,hg]
       ·rcases nu with d4x0|d4x0
        ·linarith only[h.so,hk,h.q.hv.2,h.q.hc,h.b0,av,h.q.he.2,h.pay.pole.1,un,d1x3,d4x0,wax1,d0x3,wax0,hg,d0x1]
        ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x3,wax1,d0x3,wax0,d4x0,hg,d0x1]
     ·rcases nu3 with d2x0|d2x0
      ·rcases nu2 with d3x0|d3x0
       ·linarith only[hk,h.q.hv.2,h.so,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d1x2,wax1,d0x3,d0x0,hg,d3x0,d1x0]
       ·rcases nu with d4x0|d4x0
        ·linarith only[h.so,hk,h.q.hv.2,h.q.hc,h.b0,av,h.q.he.2,h.pay.pole.1,un,d1x2,wax1,d0x3,wax0,hg,d4x0,d1x0]
        ·linarith only[h.so,hk,h.q.hv.2,h.q.hc,h.b0,wax0,h.q.he.2,h.pay.pole.1,ut,d1x2,wax1,d0x3,h.q.hi,d4x0,hg,d1x0]
      ·rcases nu2 with d3x0|d3x0
       ·linarith only[h.so,hk,h.q.hv.2,d3x0,h.q.hc,h.b0,av,h.q.he.2,h.pay.pole.1,un,d1x2,wax1,d0x3,d0x0,hg,d1x0]
       ·rcases nu with d4x0|d4x0
        ·linarith only[h.so,hk,h.q.hv.2,d4x0,h.q.hc,h.b0,av,h.q.he.2,h.pay.pole.1,un,d1x2,wax1,d0x3,wax0,hg,d1x0]
        ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x2,wax1,d0x3,wax0,d4x0,hg,d1x0]
    ·rcases eqn3 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,d2x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d1x1,wax1,d0x0,hg,d1x0,d0x2]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d2x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x1,wax1,d0x0,hg,d1x0,d0x2]
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,d2x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d1x3,wax1,d0x0,hg,d1x0,d0x2]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d2x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x3,wax1,d0x0,hg,d1x0,d0x2]
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,d2x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d1x3,wax1,d0x0,hg,d1x0,d0x2]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d2x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x3,wax1,d0x0,hg,d1x0,d0x2]
     ·rcases nu3 with d2x0|d2x0
      ·rcases nu2 with d3x0|d3x0
       ·rcases nu with d4x0|d4x0
        ·linarith only[hk,h.q.hv.2,h.so,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d1x2,wax1,d0x0,wax0,d4x0,hg,d0x2]
        ·linarith only[h.so,hk,h.q.hv.2,d4x0,h.q.hc,h.b0,wax0,h.q.he.2,h.pay.pole.1,ut,d1x2,wax1,d0x0,h.q.hi,hg,d0x2]
       ·rcases nu with d4x0|d4x0
        ·linarith only[h.so,hk,h.q.hv.2,h.q.hc,h.b0,av,h.q.he.2,h.pay.pole.1,un,d1x2,wax1,d0x0,wax0,hg,d4x0,d0x2]
        ·linarith only[h.so,hk,h.q.hv.2,h.q.hc,h.b0,wax0,h.q.he.2,h.pay.pole.1,ut,d1x2,wax1,d0x0,h.q.hi,d4x0,hg,d0x2]
      ·rcases nu2 with d3x0|d3x0
       ·rcases nu with d4x0|d4x0
        ·linarith only[h.so,hk,h.q.hv.2,h.q.hc,h.b0,av,h.q.he.2,h.pay.pole.1,un,d1x2,wax1,d0x0,wax0,d4x0,hg,d0x2]
        ·linarith only[h.so,hk,h.q.hv.2,h.q.hc,h.b0,wax0,h.q.he.2,h.pay.pole.1,ut,d1x2,wax1,d0x0,h.q.hi,hg,d4x0,d0x2]
       ·rcases nu with d4x0|d4x0
        ·linarith only[h.so,hk,h.q.hv.2,d4x0,h.q.hc,h.b0,av,h.q.he.2,h.pay.pole.1,un,d1x2,wax1,d0x0,wax0,hg,d0x2]
        ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x2,wax1,d0x0,wax0,d4x0,hg,d0x2]
   ·rcases eqn2 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩
    ·rcases eqn3 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,d2x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,wax3,d1x1,d0x1,hg,d1x0,wax1]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d2x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,wax3,d1x1,d0x1,hg,d1x0,wax1]
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,d2x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,wax3,d1x0,d1x3,d0x1,hg,wax1]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d2x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,wax3,d1x0,d1x3,d0x1,hg,wax1]
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,d1x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,wax3,d2x0,d1x3,d0x1,hg,lmu3]
      ·rcases nu2 with d3x0|d3x0
       ·linarith only[h.so,hk,h.q.hv.2,h.q.hc,h.b0,av,h.q.he.2,h.pay.pole.1,un,wax3,d3x0,d1x3,d0x1,d0x0,hg,wax1]
       ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,wax3,d1x3,d0x1,d0x0,hg,d3x0,wax1]
     ·rcases nu3 with d2x0|d2x0
      ·rcases nu2 with d3x0|d3x0
       ·linarith only[hk,h.q.hv.2,h.so,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,wax3,d1x2,d0x1,d0x0,hg,d3x0,d1x0]
       ·linarith only[h.so,hk,h.q.hv.2,d3x0,h.q.hc,h.b0,d0x0,h.q.he.2,h.pay.pole.1,ut,wax3,d1x2,d0x1,h.q.hi,hg,d1x0]
      ·rcases nu2 with d3x0|d3x0
       ·linarith only[h.so,hk,h.q.hv.2,d3x0,h.q.hc,h.b0,av,h.q.he.2,h.pay.pole.1,un,wax3,d1x2,d0x1,d0x0,hg,d1x0]
       ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,wax3,d1x2,d0x1,d0x0,hg,d3x0,d1x0]
    ·rcases eqn3 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,d2x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,wax3,d1x1,d0x3,hg,d1x0,wax1]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d2x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,wax3,d1x1,d0x3,hg,d1x0,wax1]
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,d2x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,wax3,d1x0,d1x3,d0x3,hg,wax1]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d2x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,wax3,d1x0,d1x3,d0x3,hg,wax1]
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,d1x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,wax3,d2x0,d1x3,d0x3,hg,lmu3]
      ·rcases nu2 with d3x0|d3x0
       ·linarith only[h.so,hk,h.q.hv.2,h.q.hc,h.b0,av,h.q.he.2,h.pay.pole.1,un,wax3,d3x0,d1x3,d0x3,d0x0,hg,wax1]
       ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,wax3,d1x3,d0x3,d0x0,hg,d3x0,wax1]
     ·rcases nu3 with d2x0|d2x0
      ·rcases nu2 with d3x0|d3x0
       ·linarith only[hk,h.q.hv.2,h.so,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,wax3,d1x2,d0x3,d0x0,hg,d3x0,d1x0]
       ·linarith only[h.so,hk,h.q.hv.2,d3x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,wax3,d1x2,d0x3,h.q.hi,hg,d0x0,d1x0]
      ·rcases nu2 with d3x0|d3x0
       ·linarith only[h.so,hk,h.q.hv.2,d3x0,h.q.hc,h.b0,av,h.q.he.2,h.pay.pole.1,un,wax3,d1x2,d0x3,d0x0,hg,d1x0]
       ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,wax3,d1x2,d0x3,d0x0,hg,d3x0,d1x0]
    ·rcases eqn3 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,wax3,d2x0,d1x1,d0x3,hg,d1x0,wax1]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,wax3,d2x0,d1x1,d0x3,hg,d1x0,wax1]
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,wax3,d2x0,d1x3,d0x3,hg,d1x0,wax1]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,wax3,d2x0,d1x3,d0x3,hg,d1x0,wax1]
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,d1x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,wax3,d2x0,d1x3,d0x3,hg,lmu3]
      ·rcases nu2 with d3x0|d3x0
       ·linarith only[h.so,hk,h.q.hv.2,d0x0,h.q.hc,h.b0,av,h.q.he.2,h.pay.pole.1,un,wax3,d3x0,d1x3,d0x3,lmu2,hg]
       ·rcases nu with d4x0|d4x0
        ·linarith only[h.so,hk,h.q.hv.2,h.q.hc,h.b0,av,h.q.he.2,h.pay.pole.1,un,wax3,d4x0,d1x3,d0x3,wax0,hg,wax1]
        ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,wax3,d1x3,d0x3,wax0,d4x0,hg,wax1]
     ·rcases nu3 with d2x0|d2x0
      ·rcases nu2 with d3x0|d3x0
       ·linarith only[hk,h.q.hv.2,h.so,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,wax3,d1x2,d0x3,d0x0,hg,d3x0,d1x0]
       ·linarith only[h.so,hk,h.q.hv.2,d3x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,wax3,d1x2,d0x3,h.q.hi,hg,d0x0,d1x0]
      ·rcases nu2 with d3x0|d3x0
       ·linarith only[h.so,hk,h.q.hv.2,d3x0,h.q.hc,h.b0,av,h.q.he.2,h.pay.pole.1,un,wax3,d1x2,d0x3,d0x0,hg,d1x0]
       ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,wax3,d1x2,d0x3,d0x0,hg,d3x0,d1x0]
    ·rcases eqn3 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,d2x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,wax3,d1x1,d0x0,hg,d1x0,d0x2]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d2x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,wax3,d1x1,d0x0,hg,d1x0,d0x2]
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,d2x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,wax3,d1x3,d0x0,hg,d1x0,d0x2]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d2x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,wax3,d1x3,d0x0,hg,d1x0,d0x2]
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,d2x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,wax3,d1x3,d0x0,hg,d1x0,d0x2]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d2x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,wax3,d1x3,d0x0,hg,d1x0,d0x2]
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,rv,d2x0,g0x0,h.b0,h.q.he.2,av,h.pay.pole.1,un,wax3,d1x2,cm,lmu3,d0x2]
      ·rcases nu2 with d3x0|d3x0
       ·linarith only[h.so,hk,h.q.hv.2,d3x0,g0x0,h.b0,av,h.q.he.2,h.pay.pole.1,un,rv,wax3,d1x2,lmu2,cm,d0x2]
       ·rcases nu with d4x0|d4x0
        ·linarith only[h.so,hk,h.q.hv.2,d4x0,h.q.hc,h.b0,av,h.q.he.2,h.pay.pole.1,un,wax3,d1x2,d0x0,wax0,hg,d0x2]
        ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,wax3,d1x2,d0x0,wax0,d4x0,hg,d0x2]
   ·rcases eqn2 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩
    ·rcases eqn3 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d1x1,d2x0,wax1,d0x1,hg,d1x0,wax3]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x1,d2x0,wax1,d0x1,hg,d1x0,wax3]
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d1x3,d2x0,wax1,d0x1,hg,d1x0,wax3]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x3,d2x0,wax1,d0x1,hg,d1x0,wax3]
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,d1x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d1x3,d2x0,d0x1,hg,lmu3,wax3]
      ·rcases nu2 with d3x0|d3x0
       ·linarith only[h.so,hk,h.q.hv.2,h.q.hc,h.b0,av,h.q.he.2,h.pay.pole.1,un,d1x3,d3x0,wax1,d0x1,d0x0,hg,wax3]
       ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x3,wax1,d0x1,d0x0,hg,d3x0,wax3]
     ·rcases nu3 with d2x0|d2x0
      ·rcases nu2 with d3x0|d3x0
       ·linarith only[hk,h.q.hv.2,h.so,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d1x2,d1x0,d0x1,d0x0,hg,d3x0,wax3]
       ·linarith only[h.so,hk,h.q.hv.2,d3x0,h.q.hc,h.b0,d0x0,h.q.he.2,h.pay.pole.1,ut,d1x2,d1x0,d0x1,h.q.hi,hg,wax3]
      ·rcases nu2 with d3x0|d3x0
       ·linarith only[h.so,hk,h.q.hv.2,d3x0,h.q.hc,h.b0,av,h.q.he.2,h.pay.pole.1,un,d1x2,d1x0,d0x1,d0x0,hg,wax3]
       ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x2,d1x0,d0x1,d0x0,hg,d3x0,wax3]
    ·rcases eqn3 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d1x1,d2x0,wax1,d0x3,hg,d1x0,wax3]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x1,d2x0,wax1,d0x3,hg,d1x0,wax3]
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d1x3,d2x0,wax1,d0x3,hg,d1x0,wax3]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x3,d2x0,wax1,d0x3,hg,d1x0,wax3]
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,d1x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d1x3,d2x0,d0x3,hg,lmu3,wax3]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d1x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x3,d2x0,d0x3,hg,lmu3,wax3]
     ·rcases nu3 with d2x0|d2x0
      ·rcases nu2 with d3x0|d3x0
       ·linarith only[hk,h.q.hv.2,h.so,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d1x2,d1x0,d0x3,d0x0,hg,d3x0,wax3]
       ·linarith only[h.so,hk,h.q.hv.2,d3x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x2,d1x0,d0x3,h.q.hi,hg,d0x0,wax3]
      ·rcases nu2 with d3x0|d3x0
       ·linarith only[h.so,hk,h.q.hv.2,d3x0,h.q.hc,h.b0,av,h.q.he.2,h.pay.pole.1,un,d1x2,d1x0,d0x3,d0x0,hg,wax3]
       ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x2,d1x0,d0x3,d0x0,hg,d3x0,wax3]
    ·rcases eqn3 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d1x1,d2x0,wax1,d0x3,hg,d1x0,wax3]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x1,d2x0,wax1,d0x3,hg,d1x0,wax3]
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d1x3,d2x0,wax1,d0x3,hg,d1x0,wax3]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x3,d2x0,wax1,d0x3,hg,d1x0,wax3]
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,d1x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d1x3,d2x0,d0x3,hg,lmu3,wax3]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d1x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x3,d2x0,d0x3,hg,lmu3,wax3]
     ·rcases nu3 with d2x0|d2x0
      ·rcases nu2 with d3x0|d3x0
       ·linarith only[hk,h.q.hv.2,h.so,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d1x2,d1x0,d0x3,d0x0,hg,d3x0,wax3]
       ·linarith only[h.so,hk,h.q.hv.2,d3x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x2,d1x0,d0x3,h.q.hi,hg,d0x0,wax3]
      ·rcases nu2 with d3x0|d3x0
       ·linarith only[h.so,hk,h.q.hv.2,d3x0,h.q.hc,h.b0,av,h.q.he.2,h.pay.pole.1,un,d1x2,d1x0,d0x3,d0x0,hg,wax3]
       ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x2,d1x0,d0x3,d0x0,hg,d3x0,wax3]
    ·rcases eqn3 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,d2x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d1x1,d0x2,d0x0,hg,d1x0,wax3]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d2x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x1,d0x2,d0x0,hg,d1x0,wax3]
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,d2x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d1x3,d0x2,d0x0,hg,d1x0,wax3]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d2x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x3,d0x2,d0x0,hg,d1x0,wax3]
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,d2x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d1x3,d0x2,d0x0,hg,d1x0,wax3]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d2x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x3,d0x2,d0x0,hg,d1x0,wax3]
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,rv,d2x0,g0x0,h.b0,h.q.he.2,av,h.pay.pole.1,un,d1x2,d0x2,cm,lmu3,wax3]
      ·rcases nu2 with d3x0|d3x0
       ·linarith only[h.so,hk,h.q.hv.2,d3x0,g0x0,h.b0,av,h.q.he.2,h.pay.pole.1,un,rv,d1x2,d0x2,lmu2,cm,wax3]
       ·rcases nu with d4x0|d4x0
        ·linarith only[h.so,hk,h.q.hv.2,d4x0,h.q.hc,h.b0,av,h.q.he.2,h.pay.pole.1,un,d1x2,d0x2,d0x0,wax0,hg,wax3]
        ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x2,d0x2,d0x0,wax0,d4x0,hg,wax3]
   ·rcases eqn2 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩
    ·rcases eqn3 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,d2x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d1x1,wax0,d0x1,hg,d1x0,wax2]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d2x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x1,wax0,d0x1,hg,d1x0,wax2]
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,d2x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d1x3,wax0,d0x1,hg,d1x0,wax2]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d2x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x3,wax0,d0x1,hg,d1x0,wax2]
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,d2x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d1x3,wax0,d0x1,hg,d1x0,wax2]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d2x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x3,wax0,d0x1,hg,d1x0,wax2]
     ·rcases nu3 with d2x0|d2x0
      ·rcases nu2 with d3x0|d3x0
       ·linarith only[hk,h.q.hv.2,h.so,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d1x2,wax0,d0x1,d0x0,hg,d3x0,wax2]
       ·linarith only[h.so,hk,h.q.hv.2,d3x0,h.q.hc,h.b0,d0x0,h.q.he.2,h.pay.pole.1,ut,d1x2,wax0,d0x1,h.q.hi,hg,wax2]
      ·rcases nu2 with d3x0|d3x0
       ·linarith only[h.so,hk,h.q.hv.2,d3x0,h.q.hc,h.b0,av,h.q.he.2,h.pay.pole.1,un,d1x2,wax0,d0x1,d0x0,hg,wax2]
       ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x2,wax0,d0x1,d0x0,hg,d3x0,wax2]
    ·rcases eqn3 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,d2x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d1x1,wax0,d0x3,hg,d1x0,wax2]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d2x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x1,wax0,d0x3,hg,d1x0,wax2]
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,d2x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d1x3,wax0,d0x3,hg,d1x0,wax2]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d2x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x3,wax0,d0x3,hg,d1x0,wax2]
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,d2x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d1x3,wax0,d0x3,hg,d1x0,wax2]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d2x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x3,wax0,d0x3,hg,d1x0,wax2]
     ·rcases nu3 with d2x0|d2x0
      ·rcases nu2 with d3x0|d3x0
       ·linarith only[hk,h.q.hv.2,h.so,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d1x2,wax0,d0x3,d0x0,hg,d3x0,wax2]
       ·linarith only[h.so,hk,h.q.hv.2,d3x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x2,wax0,d0x3,h.q.hi,hg,d0x0,wax2]
      ·rcases nu2 with d3x0|d3x0
       ·linarith only[h.so,hk,h.q.hv.2,d3x0,h.q.hc,h.b0,av,h.q.he.2,h.pay.pole.1,un,d1x2,wax0,d0x3,d0x0,hg,wax2]
       ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x2,wax0,d0x3,d0x0,hg,d3x0,wax2]
    ·rcases eqn3 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,d2x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d1x1,wax0,d0x3,hg,d1x0,wax2]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d2x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x1,wax0,d0x3,hg,d1x0,wax2]
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,d2x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d1x3,wax0,d0x3,hg,d1x0,wax2]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d2x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x3,wax0,d0x3,hg,d1x0,wax2]
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,d2x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d1x3,wax0,d0x3,hg,d1x0,wax2]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d2x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x3,wax0,d0x3,hg,d1x0,wax2]
     ·rcases nu3 with d2x0|d2x0
      ·rcases nu2 with d3x0|d3x0
       ·linarith only[hk,h.q.hv.2,h.so,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d1x2,wax0,d0x3,d0x0,hg,d3x0,wax2]
       ·linarith only[h.so,hk,h.q.hv.2,d3x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x2,wax0,d0x3,h.q.hi,hg,d0x0,wax2]
      ·rcases nu2 with d3x0|d3x0
       ·linarith only[h.so,hk,h.q.hv.2,d3x0,h.q.hc,h.b0,av,h.q.he.2,h.pay.pole.1,un,d1x2,wax0,d0x3,d0x0,hg,wax2]
       ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x2,wax0,d0x3,d0x0,hg,d3x0,wax2]
    ·rcases eqn3 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,d2x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d1x1,d0x2,wax0,hg,d1x0,wax2]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d2x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x1,d0x2,wax0,hg,d1x0,wax2]
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,d2x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d1x3,d0x2,wax0,hg,d1x0,wax2]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d2x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x3,d0x2,wax0,hg,d1x0,wax2]
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,d2x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d1x3,d0x2,wax0,hg,d1x0,wax2]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d2x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x3,d0x2,wax0,hg,d1x0,wax2]
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,rv,d2x0,g0x0,h.b0,h.q.he.2,av,h.pay.pole.1,un,d1x2,d0x2,cm,lmu3,wax2]
      ·rcases nu2 with d3x0|d3x0
       ·linarith only[h.so,hk,h.q.hv.2,d3x0,g0x0,h.b0,av,h.q.he.2,h.pay.pole.1,un,rv,d1x2,d0x2,lmu2,cm,wax2]
       ·rcases nu with d4x0|d4x0
        ·linarith only[h.so,hk,h.q.hv.2,d4x0,g0x0,h.b0,av,h.q.he.2,h.pay.pole.1,un,rv,d1x2,d0x2,lmu,cm,wax2]
        ·rcases nearDiv53 nuq3 with d5x0|⟨d5x0,d5x1⟩
         ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d2x0,g0x0,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x2,d0x2,wax0,d5x0,cm,wax2]
         ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
          ·linarith only[re,d6x0,hk,g0x0,h.q.hK,rv,h.pay.pole.1,ut,d1x2,d0x2,wax0,cm,wax2]
          ·have vr:=hv d6x0
           rcases nearDiv53 nuq2 with d7x0|⟨d7x0,d7x1⟩
           ·linarith only[h.so,h.q.hv.2,hk,g0x0,h.b0,h.q.hi,h.q.he.2,h.pay.pole.1,ut,d1x2,d0x2,wax0,d7x0,cm,d3x0,wax2]
           ·rcases nearDiv53 nuq with d8x0|⟨d8x0,d8x1⟩
            ·linarith only[h.so,h.q.hv.2,g0x0,h.b0,h.q.hi,h.q.he.2,h.pay.pole.1,ut,d1x2,d0x2,wax0,d8x0,d4x0,cm,hk,wax2]
            ·rcases splitGap53 h.q.hp (by decide) (0) with d9x0|d9x0
             ·exfalso;linarith only[vr,h.q.he.2,d9x0]
             ·linarith only[d9x0,ie,h.q.hi,g0x0,h.b0,h.so,h.pay.pole.1,ut,d1x2,d0x2,wax0,hk,h.q.he.2,cm,wax2]
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y3:=rest3 (by omega)
   simp only[JSpec72,dSpec] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with d0x0|d0x0
   ·rcases nu2 with d1x0|d1x0
    ·rcases nu with d2x0|d2x0
     ·linarith only[hk,h.q.hv.2,h.so,d0x0,av,h.b0,h.q.he.2,cm,h.pay.pole.1,un,y2,y,hL,lmu3,d2x0,y3,d1x0,g0x0]
     ·linarith only[cm,hk,h.q.hv.2,d2x0,d0x0,h.so,h.b0,h.q.hi,h.q.he.2,h.pay.pole.1,un,y,rv,lmu3,y2,av,y3,d1x0,g0x0]
    ·rcases nu with d2x0|d2x0
     ·linarith only[cm,hk,h.q.hv.2,d1x0,d0x0,h.so,h.b0,h.q.hi,h.q.he.2,h.pay.pole.1,un,y2,lmu3,rv,y,av,y3,d2x0,g0x0]
     ·linarith only[cm,hk,h.q.hv.2,d1x0,d0x0,h.so,h.b0,h.q.hi,h.q.he.2,h.pay.pole.1,un,y2,rv,y,d2x0,av,y3,lmu3,g0x0]
   ·rcases nu2 with d1x0|d1x0
    ·rcases nu with d2x0|d2x0
     ·linarith only[cm,hk,h.q.hv.2,d0x0,d1x0,h.so,h.b0,h.q.hi,h.q.he.2,h.pay.pole.1,un,lmu2,y,y2,d2x0,av,y3,lmu3,g0x0]
     ·linarith only[cm,hk,h.q.hv.2,d1x0,h.so,h.b0,h.q.hi,h.q.he.2,h.pay.pole.1,un,y,rv,lmu2,y2,av,y3,d2x0,g0x0]
    ·rcases nu with d2x0|d2x0
     ·linarith only[cm,hk,h.q.hv.2,d2x0,h.so,h.b0,h.q.hi,h.q.he.2,h.pay.pole.1,un,y2,lmu,rv,y,av,y3,d1x0,g0x0]
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d0x0,h.q.he.2,h.b0,cm,h.pay.pole.1,ut,y2,rv,y,lmu3,d2x0,y3,d1x0,g0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog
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
  ·have extraJ:=mainJ g0x0
   simp only[Main,JSpec72,dSpec] at extraJ
   have extra:=mainY g0x0
   simp only[Main,TSpec62,psiSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[hw,high.eq,h.b0,h.q.hv.2,h.q.hv.1,h.so,h.q.ha,wax0,hg]
   ·exfalso;linarith only[h.q.hv.1,hw,h.q.hv.2,h.q.ha,h.so,h.b0,wax0,high.eq,hg]
   ·rcases (Narrow73.main2 extra wax0 (by decide)) with ⟨d0x0,d0x1,d0x2⟩
    ·rcases (Narrow73.main2 extraJ wax0 (by decide)) with ⟨d1x0,d1x1,d1x2⟩
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases step53 r (31) with d3x0|d3x0
       ·exfalso;linarith only[h.so,high.eq,h.q.hv.1,h.q.ha,h.b0,hg,d3x0,h.q.hv.2,wax0]
       ·rcases splitGap53 h.q.hp (by decide) (15) with d4x0|d4x0
        ·exfalso;linarith only[d4x0,h.q.he.2,d3x0]
        ·exfalso;linarith only[h.q.hv.1,h.so,ie,h.b0,d4x0,hw,h.q.hv.2,wax0]
      ·exfalso;linarith only[d2x3,high.eq,d2x1,hg,hw,wax0]
   ·rcases (Narrow73.main3 extra wax0 (by decide)) with ⟨d0x0,d0x1⟩
    ·rcases (Narrow73.main3 extraJ wax0 (by decide)) with ⟨d1x0,d1x1⟩
     ·rcases splitGap53 h.q.hp (by decide) (14) with d2x0|d2x0
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·rcases splitGap53 h.q.hp (by decide) (13) with d4x0|d4x0
        ·exfalso;linarith only[d4x0,high.eq,h.q.hv.2,h.q.hv.1,h.q.ha,h.so,h.b0,h.q.he.2,hg,wax0]
        ·rcases step53 r (28) with d5x0|d5x0
         ·exfalso;linarith only[h.q.hv.1,high.eq,d4x0,h.q.ha,ie,h.so,hg,d5x0,h.b0,wax0]
         ·rcases step53 k (17) with d6x0|d6x0
          ·rcases step53 i (0) with d7x0|d7x0
           ·exfalso;linarith only[d7x0,h.q.hv.1,h.so,d6x0,d5x0,h.b0,wax0]
           ·rcases h.highCash64 high with ⟨d8x0,d8x1⟩|d8x0|⟨d8x0,d8x1,d8x2,d8x3⟩|⟨d8x0,d8x1,d8x2,d8x3⟩
            ·linarith only[h.q.hv.2,h.so,d7x0,av,d4x0,g0x0,d8x0,cm,ie,h.b0,h.q.hL,wax1,d0x1,high.eq,wax0,d1x1]
            ·linarith only[h.q.hv.2,d7x0,h.pay.pole.1,cm,d5x0,g0x0,d4x0,high.eq,ut,h.q.hL,wax1,d0x1,d8x0,wax0,d1x1]
            ·exfalso;linarith only[h.q.hv.1,high.eq,h.q.he.2,d8x1,h.q.hv.2,h.b0,h.so,hg,d2x0,wax0]
            ·exfalso;linarith only[h.q.hv.1,high.eq,h.so,h.q.he.2,h.b0,d8x2,hg,d2x0,wax0]
          ·linarith only[h.q.hi,h.q.hc,h.pay.pole.1,h.q.he.2,la,h.b0,d3x0,d6x0,wax0,high.eq,ut,h.q.hL,wax1,d0x1,d5x0,d1x1]
       ·exfalso;linarith only[high.eq,d3x1,d3x3,d2x0,hg,h.q.he.2,wax0]
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·linarith only[d2x0,h.q.he.1,wax0,g0x0,h.b0,d3x0,h.pay.pole.1,ut,h.q.hL,wax1,d0x1,h.so,cm,d1x1]
       ·linarith only[d3x0,ie,high.eq,h.q.hi,d2x0,g0x0,wax0,h.pay.pole.1,ut,h.q.hL,wax1,d0x1,d3x1,cm,d1x1]
   ·rcases (Narrow73.main4 extra wax0 (by decide)) with ⟨d0x0,d0x1,d0x2,d0x3⟩
    ·rcases (Narrow73.main4 extraJ wax0 (by decide)) with ⟨d1x0,d1x1,d1x2,d1x3⟩
     ·linarith only[av,high.eq,h.b0,h.so,h.q.hv.2,h.q.hc,h.q.he.2,d1x3,h.pay.pole.1,un,wax1,wax3,d0x3,hg,wax0]
   ·rcases (Narrow73.main5 extra wax0 (by decide)) with ⟨d0x0,d0x1,d0x2⟩
    ·rcases (Narrow73.main5 extraJ wax0 (by decide)) with ⟨d1x0,d1x1,d1x2⟩
     ·rcases splitGap53 h.q.hp (by decide) (11) with d2x0|d2x0
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·rcases splitGap53 h.q.hp (by decide) (10) with d4x0|d4x0
        ·exfalso;linarith only[h.q.hv.2,h.q.hv.1,d4x0,h.q.ha,high.eq,h.q.he.2,h.b0,hg,h.so,wax0]
        ·rcases step53 k (20) with d5x0|d5x0
         ·linarith only[ie,h.q.hv.1,d5x0,h.b0,g0x0,h.so,cm,d4x0,h.pay.pole.1,ut,h.q.hL,wax2,d0x2,d1x2,wax0]
         ·rcases step53 r (22) with d6x0|d6x0
          ·exfalso;linarith only[hg,high.eq,d5x0,h.q.ha,d6x0,wax0]
          ·linarith only[h.so,d6x0,g0x0,h.b0,d3x0,cm,d4x0,h.pay.pole.1,ut,h.q.hL,wax2,d0x2,d1x2,wax0]
       ·exfalso;linarith only[d2x0,d3x1,high.eq,d3x3,h.q.he.2,hg,wax0]
      ·linarith only[d2x0,h.so,h.q.hi,h.q.hv.2,g0x0,h.b0,ie,cm,h.pay.pole.1,ut,h.q.hL,wax2,d0x2,d1x2,wax0]
   ·rcases (Narrow73.main6 extra wax0 (by decide)) with ⟨d0x0,d0x1,d0x2,_⟩
    ·rcases (Narrow73.main6 extraJ wax0 (by decide)) with ⟨d1x0,d1x1,d1x2,_⟩
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases h.mains60 high with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·linarith only[d2x0,h.q.he.1,h.q.ha,lm,g0x0,ie,high.eq,d3x0,cm,wax1,wax2,d0x2,av,d1x2,wax0]
       ·rcases splitGap53 h.q.hp (by decide) (10) with d4x0|d4x0
        ·linarith only[av,h.q.hv.2,d3x1,d4x0,lm,h.q.hc,hg,h.q.he.2,h.pay.pole.1,un,wax1,wax2,d0x2,d1x2,wax0]
        ·linarith only[high.eq,h.q.he.1,d2x0,d4x0,g0x0,cm,h.q.hi,h.pay.pole.1,ut,wax1,wax2,d0x2,d3x1,d1x2,wax0]
       ·linarith only[high.eq,cm,h.q.ha,g0x0,h.q.he.2,d3x1,lm,h.pay.pole.1,ut,wax1,wax2,d0x2,d2x0,d1x2,wax0]
       ·linarith only[h.q.hi,d3x1,high.eq,ie,g0x0,lm,cm,d2x0,h.pay.pole.1,ut,wax1,wax2,d0x2,d1x2,wax0]
       ·linarith only[h.q.hi,cm,d2x0,high.eq,g0x0,ie,d3x1,lm,h.pay.pole.1,ut,wax1,wax2,d0x2,d1x2,wax0]
      ·linarith only[d2x0,h.q.hi,high.eq,g0x0,h.q.he.2,cm,high.w2,h.pay.pole.1,ut,wax1,wax2,d0x2,d2x1,d1x2,wax0]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases extra with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
     ·exfalso;linarith only[d0x0,wax0]
     ·exfalso;linarith only[d0x0,wax0]
     ·exfalso;linarith only[d0x0,wax0]
     ·exfalso;linarith only[d0x0,wax0]
     ·exfalso;linarith only[d0x0,wax0]
     ·exfalso;linarith only[d0x0,wax0]
     ·exfalso;linarith only[d0x0,wax0]
     ·rcases (Narrow73.main7 extraJ wax0 (by decide)) with ⟨d1x0,d1x1⟩
      ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
       ·linarith only[h.q.hi,lm,high.eq,ie,g0x0,d2x0,cm,high.w2,h.pay.pole.1,ut,h.q.hL,y7,d0x1,d1x1,wax0]
       ·linarith only[d2x0,h.q.hi,high.eq,g0x0,h.q.he.2,cm,high.w2,h.pay.pole.1,ut,h.q.hL,y7,d0x1,d2x1,d1x1,wax0]
    ·rcases (Narrow73.main7 extra wax0 (by decide)) with ⟨d0x0,d0x1⟩
     ·rcases (Narrow73.main7 extraJ wax0 (by decide)) with ⟨d1x0,d1x1⟩
      ·linarith only[ge8,ie,h.q.hv.2,h.q.hi,g0x0,cm,high.w2,h.pay.pole.1,ut,h.q.hL,wax1,d0x1,high.w5,d1x1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[av,high.eq,h.q.hv.2,g0x1,d0x0,h.b0,h.q.he.2,h.so,h.pay.pole.1,un,h.q.hL,y,y2,y3,g0x0]
   ·linarith only[h.so,av,g0x1,high.eq,h.q.hv.2,h.b0,g0x0,h.q.he.2,h.pay.pole.1,un,d0x1,y,y2,y3,d0x0]
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·linarith only[d0x0,ie,lm,g0x1,high.eq,d1x0,av,g0x0,h.q.he.1,h.pay.pole.1,un,h.q.hL,y,y2,y3]
    ·linarith only[d0x0,h.q.hi,g0x1,high.eq,h.q.he.2,g0x0,high.w2,h.pay.pole.1,ut,h.q.hL,y,y2,d1x1,y3,d1x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[av,g0x1,h.q.hv.2,d0x0,high.eq,h.b0,h.q.he.2,h.so,h.pay.pole.1,un,h.q.hL,y,y2,y3,g0x0]
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·linarith only[g0x0,lm,d1x0,h.q.ha,high.eq,h.q.he.1,ie,cm,h.pay.pole.1,ut,d0x1,y,y2,y3,d0x0]
    ·linarith only[d1x0,g0x0,h.q.hi,high.eq,high.w2,h.q.he.2,cm,h.pay.pole.1,ut,d0x1,y,y2,d1x1,y3,d0x0]
   ·linarith only[d0x0,g0x0,h.q.hi,h.q.hv.2,ie,cm,high.w2,h.pay.pole.1,ut,h.q.hL,y,y2,high.w5,y3]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,high.eq,h.q.hv.2,high.w2,g0x1,h.b0,h.q.he.2,h.so,h.pay.pole.1,un,h.q.hL,y,y2,y3,g0x0]
private theorem geFartrialCases73jpsiz {k r w a G i xT H:ℤ}
  (m:(G=H → 4*(k-r+w)=H → 0≤xT) ∧ (k-r+w<0 → a+2*G≤k+2*w ∨ 2*G+r-i≤2*k+2*w)):
  0≤4*(k-r+w) ∨ a+2*G≤k+2*w ∨ 2*G+r-i≤2*k+2*w:=by
 by_cases n:k-r+w<0
 ·exact .inr (m.2 n)
 left
 omega
theorem trialCases73jpsiz:JRules72 .z .psi 32 ⟨103841877612888,103841877612888,-400429363393032,94641501663204,105573180033312,-200214681696516,-9200375949684,0,38643844461618,160162067312056,0,410039668114464768,-109624970709021,0,15037100272925,0,2155818785719⟩ 0 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,JSpec72,zSpec72] at jetCost
  simp only[Zero,TSpec62,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·linarith only[z0x0,erz,ezr,h.q.hc,h.pay.pole.1,un,z0x1,z0x3]
  ·linarith only[erz,h.q.hc,ezr,h.pay.pole.1,un,h.q.hL,z0x1,z0x0]
  ·linarith only[ezr,h.q.hc,erz,h.pay.pole.1,un,h.q.hL,z0x1,z0x0]
  ·linarith only[ezr,h.q.hc,erz,h.pay.pole.1,un,h.q.hL,z0x1,z0x0]
  ·rcases splitGap53 h.q.hp (by decide) (3) with d0x0|d0x0
   ·exfalso;linarith only[d0x0,h.q.hv.1,kwz,ez,z0x0]
   ·rcases h.neg hz with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[d1x0,kz,d0x0,ez,h.q.hc,h.q.hi,h.pay.pole.1,ut,h.q.hL,z0x1,z0x0]
    ·linarith only[ut,d1x1,d1x0,h.q.hc,h.q.hi,h.pay.pole.1,ez,h.q.hL,z0x1,z0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[JSpec72,zSpec72] at jetCost
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases geFartrialCases73jpsiz more with d0x0|d0x0|d0x0
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.so,d0x0,h.q.he.2,h.q.hi,h.q.hv.2,h.q.hc,h.b0,d1x0,h.pay.pole.1,ut,h.q.hL,z0x1,hg]
    ·linarith only[h.so,z0x0,h.q.he.2,h.q.hv.2,h.q.hc,h.b0,av,d1x0,h.pay.pole.1,un,h.q.hL,z0x1,hg]
   ·linarith only[z0x0,d0x0,h.q.he.2,h.so,h.q.hc,h.b0,h.q.hv.2,av,h.pay.pole.1,un,h.q.hL,z0x1,hg]
   ·linarith only[h.so,d0x0,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,z0x0,h.pay.pole.1,ut,h.q.hL,z0x1,hg]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.so,z0x0,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,d0x0,h.pay.pole.1,ut,h.q.hL,z0x1,hg]
   ·rcases step53 r (36) with d1x0|d1x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 r (34) with d3x0|d3x0
      ·exfalso;linarith only[h.so,z0x0,h.q.ha,h.q.hv.2,h.b0,d3x0,d0x0,h.q.hv.1,hg]
      ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
       ·rcases step53 i (0) with d5x0|d5x0
        ·rcases step53 k (14) with d6x0|d6x0
         ·exfalso;linarith only[z0x0,d5x0,d3x0,h.so,h.b0,h.q.hv.1,d6x0]
         ·linarith only[cm,z0x0,h.q.he.2,h.q.hi,d2x0,h.q.hc,av,d0x0,h.pay.pole.1,h.q.ha,h.q.hL,z0x1,d6x0]
        ·rcases step53 k (13) with d6x0|d6x0
         ·exfalso;linarith only[h.q.hv.2,z0x0,d6x0,h.so,h.b0,h.q.hv.1,d3x0]
         ·linarith only[cm,h.q.he.2,z0x0,d5x0,ut,d4x0,d6x0,h.pay.pole.1,d2x0,h.q.hL,z0x1,d3x0]
       ·exfalso;linarith only[gr,d1x0,d4x0]
       ·exfalso;linarith only[gr,d1x0,d4x0]
       ·exfalso;linarith only[gr,d1x0,d4x0]
     ·exfalso;linarith only[d2x3,z0x0,d1x0,d2x1,d0x0,hg]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·linarith only[cm,z0x0,d3x0,h.so,d2x0,h.b0,h.q.he.2,h.pay.pole.1,ut,h.q.hL,z0x1,d1x0]
      ·rcases step53 k (16) with d4x0|d4x0
       ·exfalso;linarith only[z0x0,d4x0,d3x3,d1x0]
       ·linarith only[cm,z0x0,h.q.hi,h.q.he.2,ie,d1x0,d2x0,d4x0,h.pay.pole.1,ut,h.q.hL,z0x1]
     ·linarith only[av,z0x0,d2x1,d0x0,h.q.he.2,h.b0,h.so,h.q.hv.2,h.pay.pole.1,un,h.q.hL,z0x1,d2x0]
     ·linarith only[d2x1,h.q.hv.2,h.so,d0x0,z0x0,h.b0,h.q.he.2,av,h.pay.pole.1,un,h.q.hL,z0x1,d2x0]
     ·linarith only[z0x0,h.q.hv.2,h.so,d2x1,d0x0,h.b0,h.q.he.2,av,h.pay.pole.1,un,h.q.hL,z0x1,d2x0]
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[d0x0,z0x0]
   ·linarith only[h.so,ie,h.q.he.2,her,gr,h.b0,cm,h.q.hi,h.pay.pole.1,ut,d0x1,z0x2,z0x0]
   ·linarith only[hw,ie,h.q.he.2,her,gr,cm,h.q.hi,h.pay.pole.1,ut,h.q.hL,z0x2,d0x0]
  ·linarith only[hw,ie,h.q.he.2,her,gr,ut,cm,h.pay.pole.1,h.q.hi,h.q.hL,z0x2,z0x0]
  ·linarith only[hw,ie,h.q.he.2,her,gr,h.pay.pole.1,cm,h.q.hi,ut,h.q.hL,z0x1,z0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn2 g0x0
   simp only[TSpec62,psiSpec] at eqn2
   specialize eqn3 g0x0
   simp only[JSpec72,zSpec72] at eqn3
   have jlz : L<0 ∨ (2*32≤L ∧ L<4*32) ∨ 6*32≤L:=by
     have hh:=jlog rfl g0x0
     clear * - hh
     omega
   specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu3 with d0x0|d0x0
    ·rcases nu2 with d1x0|d1x0
     ·rcases nu with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,d0x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,wax0,wax1,lmu3,d2x0,hg]
      ·linarith only[h.so,hk,h.q.hv.2,d2x0,h.q.hc,h.b0,lmu,h.q.he.2,h.pay.pole.1,ut,wax0,wax1,h.q.hi,hg]
     ·rcases nu with d2x0|d2x0
      ·linarith only[h.so,hk,h.q.hv.2,d1x0,h.q.hc,h.b0,lmu2,h.q.he.2,h.pay.pole.1,un,av,wax1,wax0,h.q.hi,d2x0,hg]
      ·linarith only[h.so,hk,h.q.hv.2,d1x0,h.q.hc,h.b0,lmu2,h.q.he.2,h.pay.pole.1,ut,wax0,wax1,h.q.hi,d2x0,hg]
    ·rcases nu2 with d1x0|d1x0
     ·rcases nu with d2x0|d2x0
      ·linarith only[h.so,hk,h.q.hv.2,d0x0,h.q.hc,h.b0,lmu3,h.q.he.2,h.pay.pole.1,un,av,wax1,wax0,d2x0,h.q.hi,hg]
      ·linarith only[h.so,hk,h.q.hv.2,d0x0,h.q.hc,h.b0,lmu3,h.q.he.2,h.pay.pole.1,ut,wax0,wax1,h.q.hi,d2x0,hg]
     ·rcases nu with d2x0|d2x0
      ·linarith only[h.so,hk,h.q.hv.2,d0x0,d2x0,h.q.hc,h.b0,lmu3,h.q.he.2,h.pay.pole.1,un,av,wax1,wax0,h.q.hi,hg]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d0x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,wax0,wax1,lmu3,d2x0,hg]
   ·rcases nu3 with d0x0|d0x0
    ·rcases nu2 with d1x0|d1x0
     ·rcases nu with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,wax3,wax0,hg,d2x0,wax1]
      ·linarith only[h.so,hk,h.q.hv.2,d2x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,wax3,wax0,hg,h.q.hi,wax1]
     ·rcases nu with d2x0|d2x0
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hc,h.b0,av,h.q.he.2,h.pay.pole.1,un,wax3,wax0,hg,d2x0,wax1]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,wax3,wax0,hg,h.q.hi,d2x0,wax1]
    ·rcases nu2 with d1x0|d1x0
     ·rcases nu with d2x0|d2x0
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hc,h.b0,av,h.q.he.2,h.pay.pole.1,un,wax3,wax0,hg,d2x0,wax1]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,wax3,wax0,hg,h.q.hi,d2x0,wax1]
     ·rcases nu with d2x0|d2x0
      ·linarith only[h.so,hk,h.q.hv.2,d2x0,h.q.hc,h.b0,av,h.q.he.2,h.pay.pole.1,un,wax3,wax0,hg,wax1]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,wax3,wax0,hg,d2x0,wax1]
   ·rcases nu3 with d0x0|d0x0
    ·linarith only[hk,h.q.hv.2,h.so,rv,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,hg,d0x0,lmu3,wax3]
    ·rcases nu2 with d1x0|d1x0
     ·linarith only[h.so,hk,h.q.hv.2,rv,h.q.hc,h.b0,av,h.q.he.2,h.pay.pole.1,un,hg,d1x0,lmu2,wax3]
     ·rcases nu with d2x0|d2x0
      ·linarith only[h.so,hk,h.q.hv.2,wax0,h.q.hc,h.b0,av,h.q.he.2,h.pay.pole.1,un,hg,d2x0,lmu,wax3]
      ·rcases splitGap53 h.q.hp (by decide) (7) with d3x0|d3x0
       ·linarith only[h.so,hk,h.q.he.2,lmu3,wax0,h.q.hc,h.b0,d3x0,h.pay.pole.1,ut,hg,d0x0,h.q.hv.2,d2x0,wax3]
       ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,g0x0,h.b0,ie,h.pay.pole.1,ut,cm,wax1,d3x0,wax3]
   ·rcases nu3 with d0x0|d0x0
    ·linarith only[hk,h.q.hv.2,h.so,rv,d0x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,hg,lmu3,wax2]
    ·rcases nu2 with d1x0|d1x0
     ·linarith only[h.so,hk,h.q.hv.2,d1x0,h.q.hc,h.b0,av,h.q.he.2,h.pay.pole.1,un,rv,hg,lmu2,wax2]
     ·rcases nu with d2x0|d2x0
      ·linarith only[h.so,hk,h.q.hv.2,d2x0,h.q.hc,h.b0,av,h.q.he.2,h.pay.pole.1,un,rv,hg,lmu,wax2]
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,hg,wax0,d3x0,d1x0,wax2]
       ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,hg,wax0,d3x0,d1x0,wax2]
       ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,hg,wax0,d3x0,d1x0,wax2]
       ·rcases nearDiv53 nuq3 with d4x0|⟨d4x0,d4x1⟩
        ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d0x0,g0x0,h.b0,h.q.he.2,h.pay.pole.1,ut,cm,wax0,d4x0,wax2]
        ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
         ·rcases jlz with d6x0|⟨d6x0,d6x1⟩|d6x0
          ·exfalso;linarith only[d6x0,wax0]
          ·exfalso;linarith only[wax0,d6x1]
          ·linarith only[re,d5x0,hk,g0x0,h.q.hK,rv,h.pay.pole.1,ut,cm,d6x0,wax2]
         ·have vr:=hv d5x0
          rcases nearDiv53 nuq2 with d6x0|⟨d6x0,d6x1⟩
          ·linarith only[h.so,h.q.hv.2,hk,g0x0,h.b0,h.q.hi,h.q.he.2,h.pay.pole.1,ut,cm,wax0,d6x0,d1x0,wax2]
          ·rcases nearDiv53 nuq with d7x0|⟨d7x0,d7x1⟩
           ·linarith only[h.so,h.q.hv.2,g0x0,h.b0,h.q.hi,h.q.he.2,h.pay.pole.1,ut,cm,wax0,d7x0,d2x0,hk,wax2]
           ·rcases jlz with d8x0|⟨d8x0,d8x1⟩|d8x0
            ·exfalso;linarith only[d8x0,wax0]
            ·exfalso;linarith only[d8x1,wax0]
            ·rcases splitGap53 h.q.hp (by decide) (0) with d9x0|d9x0
             ·exfalso;linarith only[vr,h.q.he.2,d9x0]
             ·linarith only[d9x0,ie,h.q.hi,g0x0,h.b0,h.so,h.pay.pole.1,ut,cm,d8x0,hk,h.q.he.2,wax2]
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y3:=rest3 (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·linarith only[hk,h.q.hv.2,h.so,d0x0,av,h.b0,h.q.he.2,cm,h.pay.pole.1,un,y,hL,lmu3,d1x0,g0x0]
    ·linarith only[cm,hk,h.q.hv.2,d1x0,d0x0,h.so,h.b0,h.q.hi,h.q.he.2,h.pay.pole.1,un,y,rv,av,lmu3,g0x0]
   ·rcases nu2 with d1x0|d1x0
    ·rcases nu with d2x0|d2x0
     ·linarith only[cm,hk,h.q.hv.2,d0x0,d1x0,h.so,h.b0,h.q.hi,h.q.he.2,h.pay.pole.1,un,lmu2,y,d2x0,av,lmu3,g0x0]
     ·linarith only[cm,hk,h.q.hv.2,d1x0,h.so,h.b0,h.q.hi,h.q.he.2,h.pay.pole.1,un,y,rv,lmu2,av,d2x0,g0x0]
    ·rcases nu with d2x0|d2x0
     ·linarith only[cm,hk,h.q.hv.2,d0x0,d2x0,h.so,h.b0,h.q.hi,h.q.he.2,h.pay.pole.1,un,lmu,y,lmu3,av,g0x0]
     ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
      ·exfalso;linarith only[d3x0,g0x0]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d0x0,h.q.he.2,h.b0,d3x1,h.pay.pole.1,ut,rv,y,lmu3,d2x0,g0x0]
      ·rcases nearDiv53 nuq3 with d4x0|⟨d4x0,d4x1⟩
       ·linarith only[h.so,d3x1,h.q.hv.2,h.q.hi,d0x0,hk,h.b0,h.q.he.2,h.pay.pole.1,ut,d4x0,y,lmu3,d2x0,d3x0]
       ·rcases nearDiv53 nuq2 with d5x0|⟨d5x0,d5x1⟩
        ·linarith only[h.so,d4x0,h.q.hv.2,h.q.hi,d3x1,h.b0,h.q.he.2,h.pay.pole.1,ut,hk,d5x0,y,d2x0,d1x0,d3x0]
        ·rcases nearDiv53 nuq with d6x0|⟨d6x0,d6x1⟩
         ·linarith only[h.so,d4x0,h.q.hv.2,h.q.hi,h.b0,h.q.he.2,h.pay.pole.1,ut,hk,d6x0,d3x1,y,d2x0,d3x0]
         ·rcases h.vCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4,d7x5⟩
          ·linarith only[d4x0,re,d7x0,h.q.hK,rv,h.pay.pole.1,ut,d3x1,y,hk,d6x1,d3x0]
          ·have vr:=hv d7x0
           rcases splitGap53 h.q.hp (by decide) (0) with d8x0|d8x0
           ·exfalso;linarith only[vr,h.q.he.2,d8x0]
           ·linarith only[d4x0,d8x0,ie,h.q.hi,h.b0,h.so,h.pay.pole.1,ut,hk,d3x1,y,h.q.he.2,d6x1,d3x0]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d3x1,d0x0,h.b0,h.q.he.2,h.pay.pole.1,ut,rv,y,lmu3,d2x0,cm]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog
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
  ·have jlz : L<0 ∨ (2*32≤L ∧ L<4*32) ∨ 6*32≤L:=by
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
   ·exfalso;linarith only[hw,high.eq,h.b0,h.q.hv.2,h.q.hv.1,h.so,h.q.ha,wax0,hg]
   ·exfalso;linarith only[h.q.hv.1,hw,h.q.hv.2,h.q.ha,h.so,h.b0,wax0,high.eq,hg]
   ·linarith only[high.eq,h.so,av,h.q.hv.2,un,h.q.hc,h.b0,h.pay.pole.1,hg,la,wax1,wax2,wax0]
   ·rcases splitGap53 h.q.hp (by decide) (14) with d0x0|d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (13) with d2x0|d2x0
      ·exfalso;linarith only[d2x0,high.eq,h.q.hv.2,h.q.hv.1,h.q.ha,h.so,h.b0,h.q.he.2,hg,wax0]
      ·rcases step53 r (28) with d3x0|d3x0
       ·exfalso;linarith only[h.q.hv.1,high.eq,d2x0,h.q.ha,ie,h.so,hg,d3x0,h.b0,wax0]
       ·rcases step53 k (17) with d4x0|d4x0
        ·rcases step53 i (0) with d5x0|d5x0
         ·exfalso;linarith only[d5x0,h.q.hv.1,h.so,d4x0,d3x0,h.b0,wax0]
         ·rcases h.highCash64 high with ⟨d6x0,d6x1⟩|d6x0|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩
          ·linarith only[h.q.hv.2,h.so,d5x0,av,d2x0,g0x0,d6x0,cm,ie,h.b0,h.q.hL,wax1,high.eq,wax0]
          ·linarith only[h.q.hv.2,d5x0,h.pay.pole.1,cm,d3x0,g0x0,d2x0,high.eq,ut,h.q.hL,wax1,d6x0,wax0]
          ·exfalso;linarith only[h.q.hv.1,high.eq,h.q.he.2,d6x1,h.q.hv.2,h.b0,h.so,hg,d0x0,wax0]
          ·exfalso;linarith only[h.q.hv.1,high.eq,h.so,h.q.he.2,h.b0,d6x2,hg,d0x0,wax0]
        ·linarith only[cm,d2x0,h.pay.pole.1,la,g0x0,h.b0,d1x0,d4x0,wax0,high.eq,ut,h.q.hL,wax1,d3x0]
     ·exfalso;linarith only[high.eq,d1x1,d1x3,d0x0,hg,h.q.he.2,wax0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·linarith only[d0x0,h.q.he.1,wax0,g0x0,h.b0,d1x0,h.pay.pole.1,ut,h.q.hL,wax1,h.so,cm]
     ·linarith only[d1x0,ie,high.eq,h.q.hi,d0x0,g0x0,wax0,h.pay.pole.1,ut,h.q.hL,wax1,d1x1,cm]
   ·linarith only[av,high.eq,h.b0,h.so,h.q.hv.2,h.q.hc,h.q.he.2,hg,h.pay.pole.1,un,wax1,wax3,wax0]
   ·rcases splitGap53 h.q.hp (by decide) (11) with d0x0|d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (10) with d2x0|d2x0
      ·exfalso;linarith only[h.q.hv.2,h.q.hv.1,d2x0,h.q.ha,high.eq,h.q.he.2,h.b0,hg,h.so,wax0]
      ·rcases step53 k (20) with d3x0|d3x0
       ·linarith only[ie,h.q.hv.1,d3x0,h.b0,g0x0,h.so,cm,d2x0,h.pay.pole.1,ut,h.q.hL,wax2,wax0]
       ·rcases step53 r (22) with d4x0|d4x0
        ·exfalso;linarith only[hg,high.eq,d3x0,h.q.ha,d4x0,wax0]
        ·linarith only[wax0,h.so,d4x0,g0x0,h.b0,d1x0,cm,d2x0,h.pay.pole.1,ut,h.q.hL,wax2]
     ·exfalso;linarith only[d0x0,d1x1,high.eq,d1x3,h.q.he.2,hg,wax0]
    ·linarith only[d0x0,h.so,h.q.hi,h.q.hv.2,g0x0,h.b0,ie,cm,h.pay.pole.1,ut,h.q.hL,wax2,wax0]
   ·linarith only[h.q.hi,h.q.hv.2,h.q.he.2,g0x0,cm,high.w2,h.pay.pole.1,ut,wax1,wax2,high.w5,wax0]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[h.q.hi,h.q.hv.2,h.q.he.2,g0x0,cm,high.w2,h.pay.pole.1,ut,h.q.hL,y7,high.w5,wax0]
    ·linarith only[ge8,h.q.he.2,h.q.hv.2,h.q.hi,g0x0,cm,high.w2,h.pay.pole.1,ut,h.q.hL,wax1,high.w5]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,high.eq,h.q.hv.2,g0x1,high.w2,h.b0,h.q.he.2,h.so,h.pay.pole.1,un,h.q.hL,y,g0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,g0x1,h.q.hv.2,high.w2,high.eq,h.b0,h.q.he.2,h.so,h.pay.pole.1,un,h.q.hL,y,g0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,high.eq,h.q.hv.2,high.w2,g0x1,h.b0,h.q.he.2,h.so,h.pay.pole.1,un,h.q.hL,y,g0x0]
theorem trialCases73jskipd:JRules72 .d .skip 32 ⟨256862656,256862656,-610997440,164655944,140842776,-305498720,-92206712,0,12922858,280886656,0,625661378560,-81962416,0,5533356,10827372,2674198⟩ 0 1639547:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,JSpec72,dSpec] at jetCost
  have cashZ : 0<z ∨ 4*(k-r+w)≤ -3*32 ∨ (4*(k-r+w)= -2*32 ∧ 4*32≤yJ) ∨ (4*(k-r+w)= -32 ∧ 2*32≤yJ) ∨ 0≤4*(k-r+w):=by
    by_cases hz72:z=0
    ·have hh:=jzero rfl hz72
     clear * - hh hb0
     omega
    have:=h.cz
    omega
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases (Narrow73.zero0 jetCost z0x0 (by decide)) with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
   ·linarith only[z0x0,erz,ezr,h.q.hc,h.pay.pole.1,un,z0x1,z0x2,z0x3,d0x3]
   ·linarith only[z0x0,erz,ezr,h.q.hc,h.pay.pole.1,un,z0x1,z0x2,z0x3,d0x4]
  ·rcases (Narrow73.zero1 jetCost z0x0 (by decide)) with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩
   ·linarith only[erz,h.q.hc,ezr,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,d0x1,z0x0]
   ·linarith only[erz,h.q.hc,ezr,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,d0x2,z0x0]
  ·rcases (Narrow73.zero2 jetCost z0x0 (by decide)) with ⟨d0x0,d0x1⟩
   ·linarith only[ezr,h.q.hc,erz,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,d0x1,z0x0]
  ·rcases (Narrow73.zero3 jetCost z0x0 (by decide)) with ⟨d0x0,d0x1⟩
   ·linarith only[ezr,h.q.hc,erz,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,d0x1,z0x0]
  ·rcases (Narrow73.zero4 jetCost z0x0 (by decide)) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases cashZ with d1x0|d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|d1x0
    ·rcases splitGap53 h.q.hp (by decide) (3) with d2x0|d2x0
     ·exfalso;linarith only[d2x0,h.q.hv.1,kwz,ez,z0x0]
     ·linarith only[h.so,kz,d2x0,ez,h.q.hc,h.b0,h.q.hi,h.pay.pole.1,ut,h.q.hL,d0x1,z0x1,d0x2,z0x0]
    ·exfalso;linarith only[d0x0,d1x0]
    ·exfalso;linarith only[d0x0,d1x0]
    ·linarith only[h.so,h.q.he.2,kwz,ez,h.q.hc,h.b0,h.q.hi,h.pay.pole.1,ut,h.q.hL,d0x1,z0x1,z0x0,d1x1]
    ·exfalso;linarith only[d1x0,z0x0]
   ·rcases splitGap53 h.q.hp (by decide) (3) with d1x0|d1x0
    ·exfalso;linarith only[h.q.hv.1,kwz,ez,d1x0,z0x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·linarith only[h.q.he.2,d1x0,d2x0,h.q.hc,h.b0,d3x0,h.so,uk,h.q.hL,h.q.hX,z0x1,d0x2,d0x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
       ·rcases step53 r (8) with d5x0|d5x0
        ·linarith only[d5x0,d1x0,d2x0,h.q.hc,h.q.hK,h.pay.pole.1,ut,h.q.hL,h.q.hX,z0x1,d0x2,z0x0]
        ·linarith only[h.q.he.2,d5x0,d3x1,h.q.hc,d2x0,h.q.hi,h.pay.pole.1,ut,ay,h.q.hL,h.q.hX,z0x1,d4x0,d0x2,d0x0]
       ·rcases step53 k (0) with d5x0|d5x0
        ·rcases step53 r (8) with d6x0|d6x0
         ·linarith only[d1x0,d6x0,h.q.hc,d2x0,h.pay.pole.1,ut,h.q.hL,h.q.hX,z0x1,kz,d0x2,z0x0]
         ·rcases step53 e (0) with d7x0|d7x0
          ·linarith only[h.so,d7x0,d6x0,h.q.hc,h.b0,h.pay.pole.1,ut,d2x0,h.q.hL,h.q.hX,z0x1,d0x2,d0x0]
          ·exfalso;linarith only[h.so,h.q.hv.1,d6x0,h.b0,d5x0,ez,d7x0,d0x0]
        ·linarith only[d1x0,h.q.hc,d5x0,d2x0,h.pay.pole.1,ut,h.q.hi,h.q.hL,h.q.hX,z0x1,ez,d0x2,z0x0]
      ·linarith only[h.q.he.2,d3x1,h.q.hc,h.b0,d3x2,h.so,h.pay.pole.1,ut,h.q.hL,h.q.hX,z0x1,d2x0,d0x2,z0x0]
      ·linarith only[d3x1,h.q.he.2,h.so,h.q.hc,h.b0,d3x2,h.pay.pole.1,ut,h.q.hL,h.q.hX,z0x1,d2x0,d0x2,z0x0]
      ·linarith only[h.q.he.2,d3x1,h.q.hc,h.b0,d3x2,h.so,h.pay.pole.1,ut,h.q.hL,h.q.hX,z0x1,d2x0,d0x2,z0x0]
      ·linarith only[h.so,ez,d3x1,h.q.hc,h.b0,d3x2,h.pay.pole.1,ut,h.q.he.2,h.q.hL,h.q.hX,z0x1,h.q.hi,d0x2,z0x0]
      ·linarith only[h.so,ez,d3x1,h.q.hc,h.b0,d3x2,h.pay.pole.1,ut,h.q.he.2,h.q.hL,h.q.hX,z0x1,h.q.hi,d0x2,z0x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases h.neg hz with d3x0|⟨d3x0,d3x1⟩
      ·linarith only[kz,ve,h.q.hc,d2x0,h.q.hv.2,h.pay.pole.1,ut,d3x0,h.q.hL,h.q.hX,z0x1,d0x2,z0x0]
      ·rcases splitGap53 h.q.hp (by decide) (4) with d4x0|d4x0
       ·exfalso;linarith only[d3x1,d4x0,ve,d2x0,z0x0]
       ·linarith only[ut,d4x0,h.q.hi,h.q.hc,d3x0,d2x0,h.pay.pole.1,h.q.hL,h.q.hX,z0x1,d0x2,d0x0]
   ·linarith only[ez,kwz,h.q.he.2,h.q.hc,h.q.hi,kz,h.pay.pole.1,ut,h.q.hL,h.q.hX,z0x1,d0x1,d0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[JSpec72,dSpec] at jetCost
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hi,d0x0,h.q.he.2,h.q.hK,h.so,h.q.hc,h.b0,h.q.hv.2,h.pay.pole.1,ut,h.q.hL,h.q.hX,z0x1,jetCost,hg]
   ·linarith only[z0x0,d0x0,h.q.he.2,h.so,h.q.hc,h.b0,h.q.hv.2,av,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,jetCost,hg]
  ·rcases h.far1 hg more z0x0 with d0x0|d0x0
   ·linarith only[h.so,z0x0,h.q.hv.2,h.q.hi,her,gr,h.b0,ie,h.pay.pole.1,ut,h.q.hL,d0x0,z0x1,jetCost,cm]
   ·linarith only[h.so,z0x0,h.q.hv.2,h.q.hi,gr,h.q.he.2,h.b0,cm,h.pay.pole.1,ut,h.q.hL,h.q.hX,z0x1,jetCost,d0x0]
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[d0x0,z0x0]
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.so,d1x0,h.q.he.2,h.q.hi,h.q.hc,h.b0,hg,h.q.hv.2,h.pay.pole.1,ut,d0x1,h.q.hX,z0x2,jetCost,z0x0]
    ·rcases step53 r (33) with d2x0|d2x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·linarith only[d1x0,ie,h.q.ha,ef,hg,h.b0,d3x0,h.so,h.q.hc,ut,h.pay.pole.1,d0x1,h.q.hX,z0x2,jetCost,her]
      ·exfalso;linarith only[d3x3,d1x0,d3x1,d0x0,hg,d2x0]
     ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·linarith only[cm,h.so,d4x0,d3x0,h.b0,d2x0,h.pay.pole.1,ut,d0x1,h.q.hX,z0x2,ef,jetCost,z0x0]
       ·rcases splitGap53 h.q.hp (by decide) (16) with d5x0|d5x0
        ·exfalso;linarith only[d5x0,h.q.he.2,d2x0]
        ·linarith only[h.q.he.2,cm,ie,h.q.hi,h.so,d3x0,h.b0,d5x0,h.pay.pole.1,ut,d0x1,h.q.hX,z0x2,jetCost,z0x0]
      ·linarith only[d3x0,h.so,av,d3x1,h.q.hv.2,h.b0,h.q.he.2,d1x0,h.pay.pole.1,un,d0x1,h.q.hX,z0x2,jetCost,d0x0]
      ·linarith only[d1x0,d3x1,h.q.hv.2,d0x0,h.so,h.b0,av,h.q.he.2,h.pay.pole.1,un,d0x1,h.q.hX,z0x2,jetCost,d3x0]
      ·linarith only[av,d0x0,h.q.he.2,d3x1,d1x0,h.b0,h.so,h.q.hv.2,h.pay.pole.1,un,d0x1,h.q.hX,z0x2,jetCost,d3x0]
   ·linarith only[hw,ef,ie,h.q.he.2,gr,h.b0,cm,h.q.hi,h.pay.pole.1,ut,h.q.hL,h.q.hX,z0x2,jetCost,d0x0]
  ·linarith only[hw,ef,ie,h.q.he.2,gr,h.b0,ut,cm,h.pay.pole.1,h.q.hi,h.q.hL,h.q.hX,z0x2,jetCost,z0x0]
  ·linarith only[hw,ef,ie,h.q.he.2,gr,h.b0,h.pay.pole.1,cm,h.q.hi,ut,h.q.hL,h.q.hX,z0x1,jetCost,z0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn3 g0x0
   simp only[JSpec72,dSpec] at eqn3
   specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases eqn3 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩
    ·rcases nu3 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,d1x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d0x0,hX,wax1,hg,lmu3,d0x1]
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d1x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d0x0,hX,wax1,hg,lmu3,d0x1]
    ·rcases nu3 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,d1x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d0x3,d0x0,wax1,hg,xmu3,d0x1]
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d1x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d0x3,d0x0,wax1,hg,xmu3,d0x1]
    ·rcases nu3 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,d0x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d0x3,d1x0,wax1,hg,lmu3,xmu3]
     ·rcases nu with d2x0|d2x0
      ·linarith only[h.so,hk,h.q.hv.2,d0x2,h.q.hc,h.b0,av,h.q.he.2,h.pay.pole.1,un,d0x3,d2x0,wax1,wax0,hg,d0x1]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d0x2,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d0x3,wax1,wax0,hg,d2x0,d0x1]
    ·rcases nu3 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,rv,d1x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d0x2,wax1,hg,lmu3,xmu3]
     ·rcases nu with d2x0|d2x0
      ·linarith only[h.so,hk,h.q.hv.2,d2x0,h.q.hc,h.b0,av,h.q.he.2,h.pay.pole.1,un,d0x1,d0x2,wax1,wax0,hg,d0x0]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d0x1,d0x2,wax1,wax0,hg,d2x0,d0x0]
   ·rcases eqn3 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩
    ·rcases nu3 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,d1x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,wax3,wax2,d0x1,hg,d0x0,wax1]
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d1x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,wax3,wax2,d0x1,hg,d0x0,wax1]
    ·rcases nu3 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,d1x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,wax3,d0x0,d0x3,hg,xmu3,wax1]
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d1x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,wax3,d0x0,d0x3,hg,xmu3,wax1]
    ·rcases nu3 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,d0x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,wax3,d1x0,d0x3,hg,lmu3,xmu3]
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d0x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,wax3,d1x0,d0x3,hg,lmu3,xmu3]
    ·rcases nu3 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,rv,d1x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,wax3,d0x2,hg,lmu3,xmu3]
     ·rcases nu with d2x0|d2x0
      ·linarith only[h.so,hk,h.q.hv.2,d2x0,h.q.hc,h.b0,av,h.q.he.2,h.pay.pole.1,un,d0x1,wax3,d0x2,wax0,hg,d0x0]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d0x1,wax3,d0x2,wax0,hg,d2x0,d0x0]
   ·rcases eqn3 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩
    ·rcases nu3 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,wax2,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d0x1,d1x0,wax1,hg,d0x0,wax3]
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,wax2,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d0x1,d1x0,wax1,hg,d0x0,wax3]
    ·rcases nu3 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,wax2,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d0x3,d1x0,wax1,hg,d0x0,wax3]
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,wax2,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d0x3,d1x0,wax1,hg,d0x0,wax3]
    ·rcases nu3 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,d0x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d0x3,d1x0,xmu3,hg,lmu3,wax3]
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d0x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d0x3,d1x0,xmu3,hg,lmu3,wax3]
    ·rcases nu3 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,rv,d1x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d0x2,xmu3,hg,lmu3,wax3]
     ·rcases nu with d2x0|d2x0
      ·linarith only[h.so,hk,h.q.hv.2,d2x0,h.q.hc,h.b0,av,h.q.he.2,h.pay.pole.1,un,d0x1,d0x2,d0x0,wax0,hg,wax3]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d0x1,d0x2,d0x0,wax0,hg,d2x0,wax3]
   ·rcases eqn3 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩
    ·rcases nu3 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,d1x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,wax1,d0x1,wax0,hg,d0x0,wax2]
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d1x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,wax1,d0x1,wax0,hg,d0x0,wax2]
    ·rcases nu3 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,d1x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,wax1,d0x3,wax0,hg,d0x0,wax2]
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d1x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,wax1,d0x3,wax0,hg,d0x0,wax2]
    ·rcases nu3 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,d1x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,wax1,d0x3,wax0,hg,d0x0,wax2]
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d1x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,wax1,d0x3,wax0,hg,d0x0,wax2]
    ·rcases nu3 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,rv,d1x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d0x2,xmu3,hg,lmu3,wax2]
     ·rcases nu with d2x0|d2x0
      ·linarith only[h.so,hk,h.q.hv.2,d2x0,h.q.hc,h.b0,av,h.q.he.2,h.pay.pole.1,un,rv,d0x2,xmu,lmu,hg,wax2]
      ·rcases nearDiv53 nuq3 with d3x0|⟨d3x0,d3x1⟩
       ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d1x0,g0x0,h.b0,h.q.he.2,h.pay.pole.1,ut,wax1,d0x2,wax0,d3x0,cm,wax2]
       ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
        ·linarith only[re,d4x0,hk,g0x0,h.b0,h.so,rv,h.pay.pole.1,ut,wax1,d0x2,wax0,cm,wax2]
        ·have vr:=hv d4x0
         rcases nearDiv53 nuq with d5x0|⟨d5x0,d5x1⟩
         ·linarith only[h.so,h.q.hv.2,hk,g0x0,h.b0,h.q.hi,h.q.he.2,h.pay.pole.1,ut,wax1,d0x2,wax0,d5x0,cm,d2x0,wax2]
         ·rcases splitGap53 h.q.hp (by decide) (0) with d6x0|d6x0
          ·exfalso;linarith only[vr,h.q.he.2,d6x0]
          ·linarith only[d6x0,ie,h.q.hi,g0x0,h.b0,h.so,h.pay.pole.1,ut,wax1,d0x2,wax0,hk,cm,h.q.he.2,wax2]
  ·have y3:=rest3 (by omega)
   simp only[JSpec72,dSpec] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·linarith only[hk,h.q.hv.2,h.so,d0x0,av,h.b0,h.q.he.2,cm,h.pay.pole.1,un,y,hX,xmu3,lmu3,y3,d1x0,g0x0]
    ·linarith only[cm,hk,h.q.hv.2,d1x0,d0x0,h.so,h.b0,h.q.hi,h.q.he.2,h.pay.pole.1,un,y,rv,xmu3,av,y3,lmu3,g0x0]
   ·rcases nu with d1x0|d1x0
    ·linarith only[cm,hk,h.q.hv.2,d0x0,d1x0,h.so,h.b0,h.q.hi,h.q.he.2,h.pay.pole.1,un,xmu3,lmu,y,av,y3,xmu,g0x0]
    ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d0x0,h.q.he.2,h.b0,cm,h.pay.pole.1,ut,y,rv,xmu3,lmu3,y3,d1x0,g0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog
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
  ·have extraJ:=mainJ g0x0
   simp only[Main,JSpec72,dSpec] at extraJ
   have extra:=mainY g0x0
   simp only[Main,TSpec62,skipSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[hw,high.eq,h.b0,h.q.hv.2,h.q.hv.1,h.so,h.q.ha,wax0,hg]
   ·exfalso;linarith only[h.q.hv.1,hw,h.q.hv.2,h.q.ha,h.so,h.b0,wax0,high.eq,hg]
   ·rcases (Narrow73.main2 extraJ wax0 (by decide)) with ⟨d0x0,d0x1,d0x2⟩
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 r (31) with d2x0|d2x0
      ·exfalso;linarith only[h.so,high.eq,h.q.hv.1,h.q.ha,h.b0,hg,d2x0,h.q.hv.2,wax0]
      ·rcases splitGap53 h.q.hp (by decide) (15) with d3x0|d3x0
       ·exfalso;linarith only[d3x0,h.q.he.2,d2x0]
       ·exfalso;linarith only[h.q.hv.1,h.so,ie,h.b0,d3x0,hw,h.q.hv.2,wax0]
     ·exfalso;linarith only[d1x3,high.eq,d1x1,hg,hw,wax0]
   ·rcases (Narrow73.main3 extraJ wax0 (by decide)) with ⟨d0x0,d0x1⟩
    ·rcases splitGap53 h.q.hp (by decide) (14) with d1x0|d1x0
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases splitGap53 h.q.hp (by decide) (13) with d3x0|d3x0
       ·exfalso;linarith only[d3x0,high.eq,h.q.hv.2,h.q.hv.1,h.q.ha,h.so,h.b0,h.q.he.2,hg,wax0]
       ·rcases step53 r (28) with d4x0|d4x0
        ·exfalso;linarith only[h.q.hv.1,high.eq,d3x0,h.q.ha,ie,h.so,hg,d4x0,h.b0,wax0]
        ·rcases step53 k (17) with d5x0|d5x0
         ·rcases step53 i (0) with d6x0|d6x0
          ·exfalso;linarith only[d6x0,h.q.hv.1,h.so,d5x0,d4x0,h.b0,wax0]
          ·rcases h.highCash64 high with ⟨d7x0,d7x1⟩|d7x0|⟨d7x0,d7x1,d7x2,d7x3⟩|⟨d7x0,d7x1,d7x2,d7x3⟩
           ·linarith only[h.q.hv.2,h.so,d6x0,av,d3x0,g0x0,d7x0,cm,ie,h.b0,h.q.hL,h.q.hX,wax1,high.eq,wax0,d0x1]
           ·linarith only[h.q.hv.2,d6x0,h.pay.pole.1,cm,d4x0,g0x0,d3x0,high.eq,ut,h.q.hL,h.q.hX,wax1,d7x0,wax0,d0x1]
           ·exfalso;linarith only[h.q.hv.1,high.eq,h.q.he.2,d7x1,h.q.hv.2,h.b0,h.so,hg,d1x0,wax0]
           ·exfalso;linarith only[h.q.hv.1,high.eq,h.so,h.q.he.2,h.b0,d7x2,hg,d1x0,wax0]
         ·linarith only[h.q.hi,d4x0,h.pay.pole.1,d1x0,la,h.b0,d2x0,d5x0,wax0,high.eq,ut,h.q.hL,h.q.hX,wax1,h.q.hc,d0x1]
      ·exfalso;linarith only[high.eq,d2x1,d2x3,d1x0,hg,h.q.he.2,wax0]
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·linarith only[d1x0,h.q.he.1,wax0,g0x0,h.b0,d2x0,h.pay.pole.1,ut,h.q.hL,h.q.hX,wax1,h.so,cm,d0x1]
      ·linarith only[d2x0,ie,high.eq,h.q.hi,d1x0,g0x0,wax0,h.pay.pole.1,ut,h.q.hL,h.q.hX,wax1,d2x1,cm,d0x1]
   ·rcases (Narrow73.main4 extraJ wax0 (by decide)) with ⟨d0x0,d0x1,d0x2,d0x3⟩
    ·linarith only[av,high.eq,h.b0,h.so,h.q.hv.2,h.q.hc,h.q.he.2,d0x3,h.pay.pole.1,un,wax1,wax2,wax3,hg,wax0]
   ·rcases (Narrow73.main5 extraJ wax0 (by decide)) with ⟨d0x0,d0x1,d0x2⟩
    ·rcases splitGap53 h.q.hp (by decide) (11) with d1x0|d1x0
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases splitGap53 h.q.hp (by decide) (10) with d3x0|d3x0
       ·exfalso;linarith only[h.q.hv.2,h.q.hv.1,d3x0,h.q.ha,high.eq,h.q.he.2,h.b0,hg,h.so,wax0]
       ·rcases step53 k (20) with d4x0|d4x0
        ·linarith only[ie,h.q.hv.1,d4x0,h.b0,g0x0,h.so,cm,d3x0,h.pay.pole.1,ut,h.q.hL,wax1,wax2,d0x2,wax0]
        ·rcases step53 r (22) with d5x0|d5x0
         ·exfalso;linarith only[hg,high.eq,d4x0,h.q.ha,d5x0,wax0]
         ·linarith only[h.so,d5x0,g0x0,h.b0,d2x0,cm,d3x0,h.pay.pole.1,ut,h.q.hL,wax1,wax2,d0x2,wax0]
      ·exfalso;linarith only[d1x0,d2x1,high.eq,d2x3,h.q.he.2,hg,wax0]
     ·linarith only[d1x0,h.so,h.q.hi,h.q.hv.2,g0x0,h.b0,ie,cm,h.pay.pole.1,ut,h.q.hL,wax1,wax2,d0x2,wax0]
   ·clear * - wax0 extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases extraJ with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
     ·exfalso;linarith only[d0x0,wax0]
     ·exfalso;linarith only[d0x0,wax0]
     ·exfalso;linarith only[d0x0,wax0]
     ·exfalso;linarith only[d0x0,wax0]
     ·exfalso;linarith only[d0x0,wax0]
     ·exfalso;linarith only[d0x0,wax0]
     ·exfalso;linarith only[d0x0,wax0]
     ·linarith only[h.q.hi,h.q.he.2,ie,g0x0,cm,high.w2,h.pay.pole.1,ut,h.q.hL,h.q.hX,y7,high.w5,d0x1,wax0]
    ·rcases (Narrow73.main7 extraJ wax0 (by decide)) with ⟨d0x0,d0x1⟩
     ·linarith only[ge8,h.q.he.2,h.q.hi,ie,g0x0,cm,high.w2,h.pay.pole.1,ut,h.q.hL,h.q.hX,wax1,high.w5,d0x1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[av,high.eq,h.q.hv.2,g0x1,d0x0,h.b0,h.q.he.2,h.so,h.pay.pole.1,un,h.q.hL,h.q.hX,y,y3,g0x0]
   ·rcases splitGap53 h.q.hp (by decide) (22) with d1x0|d1x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (21) with d3x0|d3x0
      ·exfalso;linarith only[h.q.hv.2,h.q.hv.1,h.so,d3x0,high.eq,h.q.ha,h.b0,g0x0,h.q.he.2,d0x0]
      ·rcases step53 r (44) with d4x0|d4x0
       ·exfalso;linarith only[ie,high.eq,h.b0,h.q.ha,h.q.hv.1,h.so,g0x0,d3x0,d4x0,d0x0]
       ·linarith only[d4x0,h.so,h.q.he.2,h.pay.pole.1,h.b0,d2x0,g0x0,g0x1,ut,d0x1,h.q.hX,y,y3,d0x0]
     ·exfalso;linarith only[d1x0,high.eq,d2x1,h.q.he.2,g0x0,d2x3,d0x0]
    ·linarith only[d1x0,ie,g0x1,h.b0,g0x0,h.pay.pole.1,h.q.hi,h.q.hv.2,ut,d0x1,h.q.hX,y,h.so,y3,d0x0]
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·linarith only[g0x1,h.q.he.1,g0x0,h.q.ha,lm,d1x0,ie,d2x0,high.eq,h.q.hL,h.q.hX,y,av,y3,d0x0]
     ·rcases splitGap53 h.q.hp (by decide) (21) with d3x0|d3x0
      ·rcases step53 r (42) with d4x0|d4x0
       ·exfalso;linarith only[d2x1,h.q.hv.2,h.q.ha,high.eq,d4x0,g0x0,lm,h.q.hv.1]
       ·linarith only[high.eq,d3x0,g0x1,d4x0,d1x0,g0x0,d2x2,h.pay.pole.1,ut,h.q.hL,h.q.hX,y,y3,d0x0]
      ·linarith only[high.eq,d2x1,g0x1,d3x0,d1x0,g0x0,h.q.he.1,h.q.hi,h.pay.pole.1,ut,h.q.hL,h.q.hX,y,y3,d0x0]
     ·linarith only[g0x1,g0x0,h.q.hi,d1x0,lm,h.q.ha,high.eq,d2x1,h.pay.pole.1,ut,h.q.hL,h.q.hX,y,y3,d0x0]
     ·linarith only[d1x0,g0x0,h.q.he.1,ie,lm,g0x1,high.eq,h.pay.pole.1,ut,h.q.hL,h.q.hX,y,d2x1,y3,d0x0]
     ·linarith only[g0x1,high.eq,g0x0,lm,h.q.hi,ie,d2x1,d1x0,h.pay.pole.1,ut,h.q.hL,h.q.hX,y,y3,d0x0]
    ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·exfalso;linarith only[d2x0,d1x4]
     ·rcases splitGap53 h.q.hp (by decide) (21) with d3x0|d3x0
      ·exfalso;linarith only[d1x0,h.q.he.2,high.w2,h.q.hv.2,d3x0,high.eq,d1x1,g0x0]
      ·linarith only[high.eq,h.q.hv.2,g0x1,g0x0,d3x0,h.q.hi,ie,h.pay.pole.1,ut,h.q.hL,h.q.hX,y,d1x1,y3,d0x0]
     ·exfalso;linarith only[d2x2,high.w2,d1x0,h.q.he.2,h.q.hi,d1x1]
     ·exfalso;linarith only[d1x0,d2x1,ie,high.w2,d1x1]
     ·exfalso;linarith only[ie,d2x1,d1x0,high.w2,d1x1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·rcases step53 r (66) with d1x0|d1x0
    ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,d0x0,h.q.ha,d1x0,high.eq,h.b0,h.so,g0x0]
    ·rcases step53 r (68) with d2x0|d2x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 k (61) with d4x0|d4x0
       ·rcases splitMultiple53 hb0 (by decide) (14) with d5x0|d5x0
        ·exfalso;linarith only[h.q.ha,g0x0,d5x0,h.so,high.eq,h.q.hv.1,h.q.hv.2,d2x0,h.b0]
        ·exfalso;linarith only[h.q.hv.2,h.q.hv.1,h.b0,d4x0,d1x0,h.so,d5x0]
       ·rcases splitGap53 h.q.hp (by decide) (33) with d5x0|d5x0
        ·rcases step53 i (0) with d6x0|d6x0
         ·exfalso;linarith only[high.eq,h.q.hv.1,h.b0,d6x0,la,h.q.he.2,d0x0,d5x0,h.q.ha,g0x0]
         ·linarith only[high.eq,g0x1,d3x0,d5x0,d6x0,d4x0,h.q.ha,d0x0,h.pay.pole.1,ut,h.q.hL,h.q.hX,y,h.q.he.2,y3]
        ·linarith only[g0x0,ut,d3x0,h.b0,d0x0,h.q.he.1,h.pay.pole.1,cm,h.q.hL,h.q.hX,y,h.so,y3,d5x0]
      ·exfalso;linarith only[g0x0,d3x1,high.eq,d2x0,d3x3,d0x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·linarith only[h.b0,g0x0,h.q.he.2,d0x0,d3x0,cm,h.pay.pole.1,ut,h.q.hL,h.q.hX,y,h.so,y3,d2x0]
      ·rcases splitMultiple53 hb0 (by decide) (14) with d4x0|d4x0
       ·linarith only[g0x1,av,d3x1,h.q.hv.2,g0x0,high.eq,h.b0,h.so,d3x0,h.pay.pole.1,h.q.he.2,h.q.hL,h.q.hX,y,y3,d4x0]
       ·linarith only[h.q.he.2,g0x0,h.q.hi,d2x0,high.eq,d3x0,cm,h.pay.pole.1,ut,h.q.hL,h.q.hX,y,d3x1,y3,d4x0]
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·linarith only[g0x0,lm,d1x0,h.q.ha,high.eq,ie,h.b0,d0x0,cm,h.pay.pole.1,ut,d0x1,d0x2,y,y3,h.so]
    ·linarith only[d1x0,g0x0,h.q.hi,high.eq,high.w2,h.q.he.2,cm,h.pay.pole.1,ut,d0x1,d0x2,y,d1x1,y3,d0x0]
   ·linarith only[d0x0,g0x0,h.q.hi,h.q.he.2,ie,cm,high.w2,h.pay.pole.1,ut,h.q.hL,h.q.hX,y,high.w5,y3]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   linarith only[av,high.eq,h.q.hv.2,high.w2,g0x1,h.b0,h.q.he.2,h.so,h.pay.pole.1,un,h.q.hL,h.q.hX,y,y3,cm]
private theorem geFartrialCases73jskipz {k r w a G i xT H:ℤ}
  (m:(G=H → 4*(k-r+w)=H → 0≤xT) ∧ (k-r+w<0 → a+2*G≤k+2*w ∨ 2*G+r-i≤2*k+2*w)):
  0≤4*(k-r+w) ∨ a+2*G≤k+2*w ∨ 2*G+r-i≤2*k+2*w:=by
 by_cases n:k-r+w<0
 ·exact .inr (m.2 n)
 left
 omega
theorem trialCases73jskipz:JRules72 .z .skip 32 ⟨103841877612888,103841877612888,-400429363393032,94641501663204,105573180033312,-200214681696516,-9200375949684,0,38643844461618,160162067312056,0,410039668114464768,-109624970709021,0,15037100272925,0,2155818785719⟩ 0 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,JSpec72,zSpec72] at jetCost
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·linarith only[z0x0,erz,ezr,h.q.hc,h.pay.pole.1,un,z0x1,z0x3]
  ·linarith only[erz,h.q.hc,ezr,h.pay.pole.1,un,h.q.hL,z0x1,z0x0]
  ·linarith only[ezr,h.q.hc,erz,h.pay.pole.1,un,h.q.hL,z0x1,z0x0]
  ·linarith only[ezr,h.q.hc,erz,h.pay.pole.1,un,h.q.hL,z0x1,z0x0]
  ·rcases splitGap53 h.q.hp (by decide) (3) with d0x0|d0x0
   ·exfalso;linarith only[d0x0,h.q.hv.1,kwz,ez,z0x0]
   ·rcases h.neg hz with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[d1x0,kz,d0x0,ez,h.q.hc,h.q.hi,h.pay.pole.1,ut,h.q.hL,z0x1,z0x0]
    ·linarith only[ut,d1x1,d1x0,h.q.hc,h.q.hi,h.pay.pole.1,ez,h.q.hL,z0x1,z0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[JSpec72,zSpec72] at jetCost
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases geFartrialCases73jskipz more with d0x0|d0x0|d0x0
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.so,d0x0,h.q.he.2,h.q.hi,h.q.hv.2,h.q.hc,h.b0,d1x0,h.pay.pole.1,ut,h.q.hL,z0x1,hg]
    ·linarith only[h.so,z0x0,h.q.he.2,h.q.hv.2,h.q.hc,h.b0,av,d1x0,h.pay.pole.1,un,h.q.hL,z0x1,hg]
   ·linarith only[z0x0,d0x0,h.q.he.2,h.so,h.q.hc,h.b0,h.q.hv.2,av,h.pay.pole.1,un,h.q.hL,z0x1,hg]
   ·linarith only[h.so,d0x0,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,z0x0,h.pay.pole.1,ut,h.q.hL,z0x1,hg]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.so,z0x0,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,d0x0,h.pay.pole.1,ut,h.q.hL,z0x1,hg]
   ·rcases step53 r (36) with d1x0|d1x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 r (34) with d3x0|d3x0
      ·exfalso;linarith only[h.so,z0x0,h.q.ha,h.q.hv.2,h.b0,d3x0,d0x0,h.q.hv.1,hg]
      ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
       ·rcases step53 i (0) with d5x0|d5x0
        ·rcases step53 k (14) with d6x0|d6x0
         ·exfalso;linarith only[z0x0,d5x0,d3x0,h.so,h.b0,h.q.hv.1,d6x0]
         ·linarith only[cm,z0x0,h.q.he.2,h.q.hi,d2x0,h.q.hc,av,d0x0,h.pay.pole.1,h.q.ha,h.q.hL,z0x1,d6x0]
        ·rcases step53 k (13) with d6x0|d6x0
         ·exfalso;linarith only[h.q.hv.2,z0x0,d6x0,h.so,h.b0,h.q.hv.1,d3x0]
         ·linarith only[cm,h.q.he.2,z0x0,d5x0,ut,d4x0,d6x0,h.pay.pole.1,d2x0,h.q.hL,z0x1,d3x0]
       ·exfalso;linarith only[gr,d1x0,d4x0]
       ·exfalso;linarith only[gr,d1x0,d4x0]
       ·exfalso;linarith only[gr,d1x0,d4x0]
     ·exfalso;linarith only[d2x3,z0x0,d1x0,d2x1,d0x0,hg]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·linarith only[cm,z0x0,d3x0,h.so,d2x0,h.b0,h.q.he.2,h.pay.pole.1,ut,h.q.hL,z0x1,d1x0]
      ·rcases step53 k (16) with d4x0|d4x0
       ·exfalso;linarith only[z0x0,d4x0,d3x3,d1x0]
       ·linarith only[cm,z0x0,h.q.hi,h.q.he.2,ie,d1x0,d2x0,d4x0,h.pay.pole.1,ut,h.q.hL,z0x1]
     ·linarith only[av,z0x0,d2x1,d0x0,h.q.he.2,h.b0,h.so,h.q.hv.2,h.pay.pole.1,un,h.q.hL,z0x1,d2x0]
     ·linarith only[d2x1,h.q.hv.2,h.so,d0x0,z0x0,h.b0,h.q.he.2,av,h.pay.pole.1,un,h.q.hL,z0x1,d2x0]
     ·linarith only[z0x0,h.q.hv.2,h.so,d2x1,d0x0,h.b0,h.q.he.2,av,h.pay.pole.1,un,h.q.hL,z0x1,d2x0]
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[d0x0,z0x0]
   ·linarith only[h.so,ie,h.q.he.2,her,gr,h.b0,cm,h.q.hi,h.pay.pole.1,ut,d0x1,z0x2,z0x0]
   ·linarith only[hw,ie,h.q.he.2,her,gr,cm,h.q.hi,h.pay.pole.1,ut,h.q.hL,z0x2,d0x0]
  ·linarith only[hw,ie,h.q.he.2,her,gr,ut,cm,h.pay.pole.1,h.q.hi,h.q.hL,z0x2,z0x0]
  ·linarith only[hw,ie,h.q.he.2,her,gr,h.pay.pole.1,cm,h.q.hi,ut,h.q.hL,z0x1,z0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn3 g0x0
   simp only[JSpec72,zSpec72] at eqn3
   have jlz : L<0 ∨ (2*32≤L ∧ L<4*32) ∨ 6*32≤L:=by
     have hh:=jlog rfl g0x0
     clear * - hh
     omega
   specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu3 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,d0x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,wax0,wax1,lmu3,d1x0,hg]
     ·linarith only[h.so,hk,h.q.hv.2,d1x0,h.q.hc,h.b0,lmu,h.q.he.2,h.pay.pole.1,ut,wax0,wax1,h.q.hi,hg]
    ·rcases nu with d1x0|d1x0
     ·linarith only[h.so,hk,h.q.hv.2,d0x0,d1x0,h.q.hc,h.b0,lmu3,h.q.he.2,h.pay.pole.1,un,av,wax1,wax0,h.q.hi,hg]
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d0x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,wax0,wax1,lmu3,d1x0,hg]
   ·rcases nu3 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,wax3,wax0,hg,d1x0,wax1]
     ·linarith only[h.so,hk,h.q.hv.2,d1x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,wax3,wax0,hg,h.q.hi,wax1]
    ·rcases nu with d1x0|d1x0
     ·linarith only[h.so,hk,h.q.hv.2,d1x0,h.q.hc,h.b0,av,h.q.he.2,h.pay.pole.1,un,wax3,wax0,hg,wax1]
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,wax3,wax0,hg,d1x0,wax1]
   ·rcases nu3 with d0x0|d0x0
    ·linarith only[hk,h.q.hv.2,h.so,rv,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,hg,d0x0,lmu3,wax3]
    ·rcases nu with d1x0|d1x0
     ·linarith only[h.so,hk,h.q.hv.2,wax0,h.q.hc,h.b0,av,h.q.he.2,h.pay.pole.1,un,hg,d1x0,lmu,wax3]
     ·rcases splitGap53 h.q.hp (by decide) (7) with d2x0|d2x0
      ·linarith only[h.so,hk,h.q.he.2,lmu3,wax0,h.q.hc,h.b0,d2x0,h.pay.pole.1,ut,hg,d0x0,h.q.hv.2,d1x0,wax3]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,g0x0,h.b0,ie,h.pay.pole.1,ut,cm,wax1,d2x0,wax3]
   ·rcases nu3 with d0x0|d0x0
    ·linarith only[hk,h.q.hv.2,h.so,rv,d0x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,hg,lmu3,wax2]
    ·rcases nu with d1x0|d1x0
     ·linarith only[h.so,hk,h.q.hv.2,d1x0,h.q.hc,h.b0,av,h.q.he.2,h.pay.pole.1,un,rv,hg,lmu,wax2]
     ·rcases nearDiv53 nuq3 with d2x0|⟨d2x0,d2x1⟩
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d0x0,g0x0,h.b0,h.q.he.2,h.pay.pole.1,ut,cm,wax0,d2x0,wax2]
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·rcases jlz with d4x0|⟨d4x0,d4x1⟩|d4x0
        ·exfalso;linarith only[d4x0,wax0]
        ·exfalso;linarith only[wax0,d4x1]
        ·linarith only[re,d3x0,hk,g0x0,h.q.hK,rv,h.pay.pole.1,ut,cm,d4x0,wax2]
       ·have vr:=hv d3x0
        rcases nearDiv53 nuq with d4x0|⟨d4x0,d4x1⟩
        ·linarith only[h.so,h.q.hv.2,hk,g0x0,h.b0,h.q.hi,h.q.he.2,h.pay.pole.1,ut,cm,wax0,d4x0,d1x0,wax2]
        ·rcases jlz with d5x0|⟨d5x0,d5x1⟩|d5x0
         ·exfalso;linarith only[d5x0,wax0]
         ·exfalso;linarith only[d5x1,wax0]
         ·rcases splitGap53 h.q.hp (by decide) (0) with d6x0|d6x0
          ·exfalso;linarith only[vr,h.q.he.2,d6x0]
          ·linarith only[d6x0,ie,h.q.hi,g0x0,h.b0,h.so,h.pay.pole.1,ut,cm,d5x0,hk,h.q.he.2,wax2]
  ·have y3:=rest3 (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·linarith only[hk,h.q.hv.2,h.so,d0x0,av,h.b0,h.q.he.2,cm,h.pay.pole.1,un,y,hL,lmu3,d1x0,g0x0]
    ·linarith only[cm,hk,h.q.hv.2,d1x0,d0x0,h.so,h.b0,h.q.hi,h.q.he.2,h.pay.pole.1,un,y,rv,av,lmu3,g0x0]
   ·rcases nu with d1x0|d1x0
    ·linarith only[cm,hk,h.q.hv.2,d0x0,d1x0,h.so,h.b0,h.q.hi,h.q.he.2,h.pay.pole.1,un,lmu,y,av,lmu3,g0x0]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d2x0,g0x0]
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d0x0,h.q.he.2,h.b0,d2x1,h.pay.pole.1,ut,y,rv,lmu3,d1x0,g0x0]
     ·rcases nearDiv53 nuq3 with d3x0|⟨d3x0,d3x1⟩
      ·linarith only[h.so,d2x1,h.q.hv.2,h.q.hi,d0x0,hk,h.b0,h.q.he.2,h.pay.pole.1,ut,y,d3x0,lmu3,d1x0,d2x0]
      ·rcases nearDiv53 nuq with d4x0|⟨d4x0,d4x1⟩
       ·linarith only[h.so,d3x0,h.q.hv.2,h.q.hi,d2x1,h.b0,h.q.he.2,h.pay.pole.1,ut,hk,d4x0,y,d1x0,d2x0]
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·linarith only[d3x0,re,d5x0,d4x1,h.q.hK,rv,h.pay.pole.1,ut,d2x1,y,hk,d2x0]
        ·have vr:=hv d5x0
         rcases splitGap53 h.q.hp (by decide) (0) with d6x0|d6x0
         ·exfalso;linarith only[vr,h.q.he.2,d6x0]
         ·linarith only[d3x0,d6x0,ie,h.q.hi,d4x1,h.b0,h.so,h.pay.pole.1,ut,hk,d2x1,y,h.q.he.2,d2x0]
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d2x1,d0x0,h.b0,h.q.he.2,h.pay.pole.1,ut,y,rv,lmu3,d1x0,cm]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog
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
  ·have jlz : L<0 ∨ (2*32≤L ∧ L<4*32) ∨ 6*32≤L:=by
     have hh:=jlog rfl g0x0
     clear * - hh
     omega
   have extraJ:=mainJ g0x0
   simp only[Main,JSpec72,zSpec72] at extraJ
   have extra:=mainY g0x0
   simp only[Main,TSpec62,skipSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[hw,high.eq,h.b0,h.q.hv.2,h.q.hv.1,h.so,h.q.ha,wax0,hg]
   ·exfalso;linarith only[h.q.hv.1,hw,h.q.hv.2,h.q.ha,h.so,h.b0,wax0,high.eq,hg]
   ·linarith only[high.eq,h.so,av,h.q.hv.2,un,h.q.hc,h.b0,h.pay.pole.1,hg,la,wax1,wax2,wax0]
   ·rcases splitGap53 h.q.hp (by decide) (14) with d0x0|d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (13) with d2x0|d2x0
      ·exfalso;linarith only[d2x0,high.eq,h.q.hv.2,h.q.hv.1,h.q.ha,h.so,h.b0,h.q.he.2,hg,wax0]
      ·rcases step53 r (28) with d3x0|d3x0
       ·exfalso;linarith only[h.q.hv.1,high.eq,d2x0,h.q.ha,ie,h.so,hg,d3x0,h.b0,wax0]
       ·rcases step53 k (17) with d4x0|d4x0
        ·rcases step53 i (0) with d5x0|d5x0
         ·exfalso;linarith only[d5x0,h.q.hv.1,h.so,d4x0,d3x0,h.b0,wax0]
         ·rcases h.highCash64 high with ⟨d6x0,d6x1⟩|d6x0|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩
          ·linarith only[h.q.hv.2,h.so,d5x0,av,d2x0,g0x0,d6x0,cm,ie,h.b0,h.q.hL,wax1,high.eq,wax0]
          ·linarith only[h.q.hv.2,d5x0,h.pay.pole.1,cm,d3x0,g0x0,d2x0,high.eq,ut,h.q.hL,wax1,d6x0,wax0]
          ·exfalso;linarith only[h.q.hv.1,high.eq,h.q.he.2,d6x1,h.q.hv.2,h.b0,h.so,hg,d0x0,wax0]
          ·exfalso;linarith only[h.q.hv.1,high.eq,h.so,h.q.he.2,h.b0,d6x2,hg,d0x0,wax0]
        ·linarith only[cm,d2x0,h.pay.pole.1,la,g0x0,h.b0,d1x0,d4x0,wax0,high.eq,ut,h.q.hL,wax1,d3x0]
     ·exfalso;linarith only[high.eq,d1x1,d1x3,d0x0,hg,h.q.he.2,wax0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·linarith only[d0x0,h.q.he.1,wax0,g0x0,h.b0,d1x0,h.pay.pole.1,ut,h.q.hL,wax1,h.so,cm]
     ·linarith only[d1x0,ie,high.eq,h.q.hi,d0x0,g0x0,wax0,h.pay.pole.1,ut,h.q.hL,wax1,d1x1,cm]
   ·linarith only[av,high.eq,h.b0,h.so,h.q.hv.2,h.q.hc,h.q.he.2,hg,h.pay.pole.1,un,wax1,wax3,wax0]
   ·rcases splitGap53 h.q.hp (by decide) (11) with d0x0|d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (10) with d2x0|d2x0
      ·exfalso;linarith only[h.q.hv.2,h.q.hv.1,d2x0,h.q.ha,high.eq,h.q.he.2,h.b0,hg,h.so,wax0]
      ·rcases step53 k (20) with d3x0|d3x0
       ·linarith only[ie,h.q.hv.1,d3x0,h.b0,g0x0,h.so,cm,d2x0,h.pay.pole.1,ut,h.q.hL,wax2,wax0]
       ·rcases step53 r (22) with d4x0|d4x0
        ·exfalso;linarith only[hg,high.eq,d3x0,h.q.ha,d4x0,wax0]
        ·linarith only[wax0,h.so,d4x0,g0x0,h.b0,d1x0,cm,d2x0,h.pay.pole.1,ut,h.q.hL,wax2]
     ·exfalso;linarith only[d0x0,d1x1,high.eq,d1x3,h.q.he.2,hg,wax0]
    ·linarith only[d0x0,h.so,h.q.hi,h.q.hv.2,g0x0,h.b0,ie,cm,h.pay.pole.1,ut,h.q.hL,wax2,wax0]
   ·clear * - wax0 extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[h.q.hi,h.q.hv.2,h.q.he.2,g0x0,cm,high.w2,h.pay.pole.1,ut,h.q.hL,y7,high.w5,wax0]
    ·linarith only[ge8,h.q.he.2,h.q.hv.2,h.q.hi,g0x0,cm,high.w2,h.pay.pole.1,ut,h.q.hL,wax1,high.w5]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,zSpec72] at y3
   linarith only[av,high.eq,h.q.hv.2,g0x1,high.w2,h.b0,h.q.he.2,h.so,h.pay.pole.1,un,h.q.hL,y,g0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,zSpec72] at y3
   linarith only[av,g0x1,h.q.hv.2,high.w2,high.eq,h.b0,h.q.he.2,h.so,h.pay.pole.1,un,h.q.hL,y,g0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,zSpec72] at y3
   linarith only[av,high.eq,h.q.hv.2,high.w2,g0x1,h.b0,h.q.he.2,h.so,h.pay.pole.1,un,h.q.hL,y,g0x0]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
