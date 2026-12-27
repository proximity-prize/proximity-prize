import ProximityPrize.SubmissionBinaryLower.CompatibleRows67
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.PriceEarly65Part0N71
import ProximityPrize.SubmissionBinaryLower.Ledger65_s4_3_01
import ProximityPrize.SubmissionBinaryLower.Ledger65_s6_5_01
import ProximityPrize.SubmissionBinaryLower.ScoreEarly60
import ProximityPrize.SubmissionBinaryLower.Price60
set_option Elab.async false

section
set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem cost70U16x68:MixRules62 .aux 16 ⟨40000003000,40000003000,-15311858380,11796949376,11414621424,-16788445200,-3020390824,4197111300,3828589635,5000,0,6000,-10798634612,1975361188,1250000000,0,95581988⟩ 329226848:=by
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
  ·rcases compatibleZero67x0 (mix) z0x0 (by decide) with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.hv.1,h.cz,re,un,ut,yn,erz,kz,z0x0,z0x1,z0x3,d0x3]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.hv.1,re,un,ut,yn,erz,kz,z0x0,z0x1,z0x3,d0x3,d0x4]
  ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.cz,re,un,ut,yn,erz,z0x0,z0x1,d0x1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,re,un,ut,yn,erz,z0x0,z0x1,d0x1,d0x2]
  ·obtain ⟨d0x0,d0x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.cz,re,un,ut,yn,erz,z0x0,z0x1,d0x1]
  ·obtain ⟨d0x0,d0x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.cz,re,un,ut,yn,erz,z0x0,z0x1,d0x1]
  ·rcases compatibleZero67x4 (mix) z0x0 (by decide) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases splitGap53 h.q.hp (by decide) (1) with d1x0|d1x0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ez,kwz,z0x0,d1x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,av,uk,ay,az,z0x1,d0x0,d0x2,d1x0,d2x0,d3x0]
      ·rcases step53 w (0) with d4x0|d4x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hi,h.cz,h.pay.pole.1,ut,yn,kwz,z0x1,d0x0,d0x2,d1x0,d2x0,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pole.1,ut,ay,ez,z0x0,z0x1,d0x2,d3x1,d4x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,ay,z0x0,z0x1,d0x2,d2x0,d3x1,d3x2]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,ay,z0x0,z0x1,d0x2,d2x0,d3x1,d3x2]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,ay,z0x0,z0x1,d0x2,d2x0,d3x1,d3x2]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,ay,z0x0,z0x1,d0x2,d2x0,d3x1,d3x2]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,ay,z0x0,z0x1,d0x2,d2x0,d3x1,d3x2]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hi,h.cz,h.pay.pole.1,yn,kz,z0x0,z0x1,d0x2,d1x0,d2x0,d2x5,ve]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,un,ut,yn,kwz,z0x0,z0x1,d0x1,d0x2]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,un,ut,yn,kwz,z0x1,d0x0,d0x1]

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases compatibleFar67x0 (costs53 mix hp) z0x0 (by decide) with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩
   ·rcases hf with d1x0|d1x0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.q.hK,h.b0,h.so,h.cz,un,ut,uv,yn,cm,hg,z0x1,d0x1,d1x0]
    ·rcases step53 k (6) with d2x0|d2x0
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,yn,cm,hg,z0x1,d0x1,d1x0,d2x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,av,yn,cm,hg,z0x0,z0x1,d0x1,d1x0,d2x0]
   ·rcases hf with d1x0|d1x0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,un,ut,yn,cm,hg,z0x1,d0x0,d0x2,d1x0]
    ·rcases step53 k (6) with d2x0|d2x0
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,yn,cm,hg,z0x1,d0x0,d0x2,d1x0,d2x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,av,yn,cm,hg,z0x0,z0x1,d0x2,d1x0,d2x0]
  ·rcases h.far1 hg more z0x0 with d0x0|d0x0
   ·obtain ⟨d1x0,d1x1,d1x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
    rcases hf with d2x0|d2x0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,un,ut,yn,cm,hg,z0x0,z0x1,d1x2,d2x0]
    ·rcases step53 w (14) with d3x0|d3x0
     ·rcases splitGap53 h.q.hp (by decide) (8) with d4x0|d4x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.ha,hg,d2x0,d3x0,d4x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,av,yn,cm,z0x0,z0x1,d1x2,d2x0,d3x0,d4x0]
     ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
      ·rcases step53 k (7) with d5x0|d5x0
       ·rcases splitGap53 h.q.hp (by decide) (8) with d6x0|d6x0
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,un,ut,yn,z0x0,z0x1,d1x2,d3x0,d4x0,d6x0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,un,ut,yn,ie,z0x0,z0x1,d1x2,d4x0,d5x0,d6x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,yn,z0x0,z0x1,d1x2,d3x0,d4x0,d5x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,yn,z0x0,z0x1,d1x2,d2x0,d4x0,d4x1]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,yn,z0x0,z0x1,d1x2,d2x0,d4x0,d4x1]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,yn,z0x0,z0x1,d1x2,d2x0,d4x0,d4x1]
   ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d0x0,d1x0]
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
     linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,un,ut,yn,gr,z0x0,z0x1,d0x0,d1x1,d2x2]
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
     linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,un,ut,yn,gr,z0x0,z0x1,d1x0,d1x1,d2x2]
    ·rcases hf with d2x0|d2x0
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,un,ut,yn,z0x0,z0x1,d1x0,d1x1,d2x0,d3x2]
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,yn,z0x0,z0x1,d1x0,d1x1,d2x0,d3x2]
  ·rcases compatibleFar67x2 (costs53 mix hp) z0x0 (by decide) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,yn,cm,ef,gr,her,z0x0,z0x2,d0x1,d0x2]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.cz,un,ut,uv,yn,cm,gr,her,hw,z0x2,d0x0,d0x1]
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x3 (costs53 mix hp) z0x0 (by decide)
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.cz,un,ut,uv,yn,cm,gr,her,hw,z0x0,z0x2,d0x1]
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x4 (costs53 mix hp) z0x0 (by decide)
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.cz,un,ut,uv,yn,cm,gr,her,hw,z0x0,z0x1,d0x1]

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
   obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=sharedNear67 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
   have nu2:=nu
   have lmu2:=lmu
   have xmu2:=xmu
   have nuq2:=nuq
   rcases alignedNearAux67 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wax0,wax1⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2⟩,eqn2⟩
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,yn,hg,hk,hL,wax1,d0x0,d2x0,d2x1]
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,un,ut,yn,hg,hk,hL,wax0,wax1,d1x0,d2x1]
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,un,ut,yn,hg,hk,hL,wax1,d0x0,d2x0,d2x1]
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,un,ut,yn,hg,hk,hL,wax1,d0x0,d2x0,d2x1]
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,yn,hg,hk,wax1,wax3,d0x0,d2x0,d2x3]
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,un,ut,yn,hg,hk,wax0,wax1,wax3,d1x0,d2x3]
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,un,ut,yn,hg,hk,wax1,wax3,d0x0,d2x0,d2x3]
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,un,ut,yn,hg,hk,wax1,wax3,d0x0,d2x0,d2x3]
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,yn,hg,hk,wax1,wax3,d0x0,d2x0,d2x3]
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,yn,hg,hk,wax1,wax3,d0x0,d2x0,d2x3]
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,yn,hg,hk,wax0,wax1,wax3,d1x0,d2x3]
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      rcases splitGap53 h.q.hp (by decide) (3) with d3x0|d3x0
      ·rcases step53 w (5) with d4x0|d4x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.2,h.cz,un,ut,yn,hg,hk,wax1,wax3,d0x0,d2x0,d2x3,d3x0,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,hs,d3x0,d4x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,un,ut,yn,hk,g0x0,wax1,wax3,d2x3,d3x0]
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,re,un,ut,yn,hk,lmu2,g0x0,wax2,d0x0,d2x2]
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,re,un,ut,yn,hk,lmu2,g0x0,wax2,d0x0,d2x2]
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,re,un,ut,yn,hk,lmu,g0x0,wax2,d1x0,d2x2]
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      rcases step53 w (0) with d3x0|d3x0
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.hr,h.cz,re,un,ut,yn,hk,g0x0,wax0,wax2,d2x2,d3x0,d4x0]
       ·have vr:=hv d4x0
        linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.cz,h.pay.pole.1,yn,hk,g0x0,wax0,wax2,d2x2,d3x0,d4x0,d4x5,vr]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,un,ut,yn,hs,g0x0,wax0,wax2,d2x2,d3x0]
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,yn,cm,hk,hL,lmu2,g0x0,y2,y,d0x0,d1x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,re,un,ut,yn,cm,hk,lmu2,g0x0,y2,y,d0x0,d1x0]
   ·rcases nu with d1x0|d1x0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,re,un,ut,yn,cm,hk,lmu,g0x0,y2,y,d0x0,d1x0]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[g0x0,d2x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,re,un,ut,yn,hk,lmu2,g0x0,y2,y,d0x0,d1x0,d2x1]
     ·rcases nearDiv53 nuq2 with d3x0|⟨d3x0,d3x1⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,un,ut,yn,hk,lmu2,y2,y,d0x0,d1x0,d2x0,d2x1,d3x0]
      ·rcases nearDiv53 nuq with d4x0|⟨d4x0,d4x1⟩
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,un,ut,yn,hk,y2,y,d1x0,d2x0,d2x1,d3x0,d3x1,d4x0]
       ·rcases step53 w (0) with d5x0|d5x0
        ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.q.hr,h.cz,re,un,ut,yn,hk,y2,y,d2x0,d2x1,d3x0,d3x1,d4x1,d5x0,d6x0]
         ·have vr:=hv d6x0
          linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.cz,h.pay.pole.1,yn,hk,y2,y,d2x0,d2x1,d3x0,d3x1,d4x1,d5x0,d6x0,d6x5,vr]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,un,ut,yn,hs,y2,y,d2x0,d2x1,d3x0,d3x1,d4x1,d5x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,re,un,ut,yn,cm,hk,lmu2,y2,y,d0x0,d1x0,d2x1]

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
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,un,ut,yn,hg,la,hw,high.eq,wax0,wax1,wax2,d0x2]
   ·obtain ⟨d0x0,d0x1⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.cz,un,ut,yn,hg,la,high.eq,wax0,wax1,d0x1]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.cz,un,ut,yn,hg,la,high.eq,wax0,wax1,wax3,d0x3]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases step53 r (11) with d1x0|d1x0
    ·rcases step53 i (0) with d2x0|d2x0
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d1x0,d2x0]
     ·rcases step53 r (10) with d3x0|d3x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d3x0]
      ·rcases step53 k (9) with d4x0|d4x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.b0,h.so,wax0,d3x0,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.cz,un,ut,yn,g0x0,wax2,d0x0,d0x2,d2x0,d3x0,d4x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
       ·rcases splitGap53 h.q.hp (by decide) (5) with d5x0|d5x0
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,d1x0,d5x0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,ay,high.eq,g0x0,wax0,wax2,d0x2,d2x0,d3x0,d4x0,d5x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,um,ay,hg,high.eq,wax0,wax2,d0x2,d3x0,d4x2]
      ·rcases splitGap53 h.q.hp (by decide) (5) with d4x0|d4x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,d1x0,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.cz,un,ut,yn,high.eq,g0x0,wax0,wax2,d0x2,d2x0,d3x0,d4x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,d3x1,d4x0]
       ·rcases step53 r (12) with d5x0|d5x0
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pole.1,ut,ya,hg,high.eq,wax0,wax2,d0x2,d4x0,d5x0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pole.1,ut,g0x0,wax0,wax2,d0x2,d4x0,d5x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pole.1,ut,ay,hg,high.eq,wax0,wax2,d0x2,d3x2]
     ·rcases step53 r (12) with d3x0|d3x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[hg,high.eq,wax0,d2x1,d2x3,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,h.pay.pole.1,yn,high.eq,g0x0,wax0,wax2,d0x2,d2x0,d2x1,d2x5,d3x0]
   ·obtain ⟨d0x0,d0x1,d0x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
    rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.cz,av,yn,ay,lm,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d2x0]
     ·rcases step53 k (13) with d3x0|d3x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.ha,h.cz,h.pay.pole.1,ut,yn,lm,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d2x2,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.cz,h.pay.pole.1,ut,yn,high.eq,g0x0,wax1,wax2,d0x2,d1x0,d2x2,d3x0]
     ·rcases step53 k (13) with d3x0|d3x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,lm,high.eq,g0x0,wax0,d1x0,d2x1,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.cz,h.pay.pole.1,ut,yn,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d3x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.cz,h.pay.pole.1,ut,ay,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d2x1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.cz,h.pay.pole.1,ut,ay,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d2x1]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.cz,h.pay.pole.1,yn,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x2,d1x0,d1x1,d1x5]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨d0x0,d0x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
     linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,un,ut,av,yn,lm,high.eq,high.w2,g0x0,wax0,y7,d0x1]
    ·obtain ⟨d0x0,d0x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
     linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,un,ut,av,yn,lm,high.eq,high.w2,g0x0,wax1,ge8,d0x1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.cz,un,ut,yn,lm,la,high.eq,g0x0,g0x1,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.cz,un,ut,yn,lm,la,high.eq,g0x0,g0x1,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.cz,un,ut,yn,lm,la,high.eq,g0x0,g0x1,y,y2]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

section
set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem earlyPsiPrice72:MixRules62 .psi 16 ⟨4158180365,3708783597,-3483441227,910822056,1967393006,-1552339566,-753687323,0,205291602,721773751,52364543,415283167,-993347641,10,119172177,0,57406570⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,uk,ur,ezr,erz,kwz,z0x1,z0x3]
  ·rcases h.zero67 with d0x0|d0x0|d0x0|⟨d0x0,d0x1⟩|d0x0|d0x0|d0x0
   ·rcases h.fix with d1x0|⟨d1x0,d1x1,d1x2⟩
    ·linarith only[d0x0,d1x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.q.ha,h.bi,h.cz,h.pay.pos,ur,erz,z0x0,z0x1,d1x2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,h.pay.floor,un,ez,ezr,z0x0,z0x1,d0x0]
   ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,ezr,erz,hz.hw,z0x0,z0x1,d0x0,d1x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pos,ezr,erz,z0x0,z0x1,d1x0,d1x1]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ur,ezr,erz,hz.hw,z0x0,z0x1,d0x1]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.bi,h.cz,h.pay.pos,un,ezr,erz,az,hz.hw,z0x0,z0x1,d0x0,d1x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,uv,ezr,z0x0,z0x1,d0x0,d1x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,d0x0,d1x0,d1x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,d0x0,d1x0,d1x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.q.ha,h.bi,h.cz,ut,erz,z0x0,z0x1,d1x0,d1x2,d1x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,d0x0,d1x0,d1x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,d0x0,d1x0,d1x3]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ur,ezr,erz,z0x0,z0x1,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ur,ezr,erz,hz.hw,z0x0,z0x1,d0x0]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.bi,h.cz,h.pay.pos,av,ezr,erz,hz.hw,z0x0,z0x1,d0x0,d1x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.so,h.cz,h.limit,h.pay.pos,ut,ez,z0x0,z0x1,d0x0,d1x0,d1x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d0x0,d1x0,d1x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ezr,erz,z0x0,z0x1,d0x0,d1x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,d0x0,d1x0,d1x2,d1x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,z0x0,z0x1,d0x0,d1x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d0x0,d1x3]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pos,h.pay.floor,av,ezr,erz,z0x0,z0x1,d0x1]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.bi,h.cz,h.pay.pole.1,ut,av,ez,ezr,erz,hz.hw,z0x0,z0x1,d0x0]
  ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.floor,ut,rb,ez,ezr,erz,az,z0x0,z0x1]
  ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,uk,ez,kz,kwz,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uk,cm,hg,z0x1,d0x0]
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,z0x0,z0x1,d0x0]
  ·rcases h.far1 hg more z0x0 with d0x0|d0x0
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,hg,z0x0,z0x1,d1x0]
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,z0x0,z0x1,d1x0]
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,gr,z0x0,z0x1,d0x0]
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[z0x0,d0x0]
   ·linarith only[h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,ie,gr,her,z0x0,z0x2,d0x1]
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.pos,ut,uv,cm,gr,her,hw,z0x2,d0x0]
  ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,uv,av,cm,gr,her,hw,z0x0,z0x2]
  ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,uv,av,cm,gr,her,hw,z0x0,z0x1]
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
   simp only[TSpec62,psiSpec] at eqn2
   specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,lmu2,wax0,wax1,d0x0,d1x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hg,hs,hL,wax0,wax1,d1x0]
    ·rcases nu with d1x0|d1x0
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,lmu2,wax0,wax1,d0x0,d1x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hg,hs,hL,wax0,wax1,d1x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax1,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hg,hs,wax0,wax1,wax3,d0x0]
   ·rcases nu2 with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.hi,h.q.ha,h.q.hs,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,re,av,hs,rv,lmu2,g0x0,wax3,d0x0]
    ·rcases eqn2 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hg,hs,wax1,wax3,d0x0,d1x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hg,hs,wax1,wax3,d0x0,d1x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hg,hs,wax1,wax3,d0x0,d1x0]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uk,ue,hs,rv,g0x0,wax3,d1x0]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uk,ue,hs,rv,g0x0,wax0,wax2]
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hs,hL,lmu,g0x0,y,d1x0]
    ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,ue,cm,hs,rv,lmu2,g0x0,y,d0x0,d1x0]
   ·rcases nu with d1x0|d1x0
    ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,cm,hs,lmu2,lmu,g0x0,y,d0x0,d1x0]
    ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,ue,cm,hs,rv,lmu,g0x0,y,d1x0]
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
   simp only[Main,TSpec62,psiSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,la,hw,high.eq,wax0,wax1,wax2]
   ·rcases step53 r (14) with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,la,high.eq,wax0,wax1,d0x0]
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,g0x0,wax0,wax1,d0x0,d1x0,d2x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hg,high.eq,wax0,wax1,d1x0,d2x0,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,um,hg,high.eq,wax0,wax1,d1x1,d1x2]
   ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,la,high.eq,wax0,wax1,wax3]
   ·rcases splitGap53 h.q.hp (by decide) (5) with d0x0|d0x0
    ·rcases step53 i (0) with d1x0|d1x0
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.ha,h.b0,hg,la,high.eq,wax0,d0x0,d1x0]
     ·rcases step53 r (10) with d2x0|d2x0
      ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d2x0]
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·rcases step53 k (9) with d4x0|d4x0
        ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,wax0,d2x0,d4x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pos,h.pay.pole.1,g0x0,wax0,wax2,d1x0,d2x0,d3x0,d4x0]
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,high.eq,wax0,d0x0,d3x2]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,g0x0,wax0,wax2,d0x0,d1x0,d2x0,d3x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,high.eq,g0x0,wax0,wax2,d0x0,d1x0,d2x0,d3x0]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
        ·linarith only[ay,d3x1,d4x0]
        ·rcases step53 r (12) with d5x0|d5x0
         ·linarith only[h.q.hv.1,h.b0,h.so,hg,ie,high.eq,wax0,d0x0,d3x1,d5x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,g0x0,wax0,wax2,d1x0,d2x0,d5x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,high.eq,g0x0,wax0,wax2,d0x0,d1x0,d2x0,d3x2]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,um,hg,high.eq,wax0,wax2,d2x1,d2x2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ie,high.eq,g0x0,wax0,wax2,d0x0,d1x0,d1x1,d1x5]
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
      ·linarith only[d1x0,d2x0]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,av,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x0,d1x0,d2x1]
     ·rcases splitGap53 h.q.hp (by decide) (4) with d2x0|d2x0
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,d2x0]
      ·rcases step53 r (10) with d3x0|d3x0
       ·linarith only[h.q.ha,hg,high.eq,d1x1,d2x0,d3x0]
       ·rcases step53 k (13) with d4x0|d4x0
        ·linarith only[h.q.hc,h.bi,h.cz,h.pay.pos,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x0,d1x1,d1x2,d3x0,d4x0]
        ·rcases step53 p (34) with d5x0|d5x0
         ·linarith only[h.q.hc,h.q.he.2,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x0,d1x2,d1x3,d4x0,d5x0]
         ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,ut,g0x0,wax0,wax1,wax2,d0x0,d1x0,d3x0,d4x0,d5x0]
     ·rcases step53 k (13) with d2x0|d2x0
      ·linarith only[h.q.he.2,lm,high.eq,g0x0,wax0,d0x0,d1x1,d2x0]
      ·rcases step53 p (34) with d3x0|d3x0
       ·rcases step53 a (0) with d4x0|d4x0
        ·linarith only[h.q.he.2,high.eq,g0x0,wax0,d0x0,d1x2,d1x3,d2x0,d3x0,d4x0]
        ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x0,d1x3,d2x0,d4x0]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,ut,hg,high.eq,wax0,wax1,wax2,d0x0,d1x0,d2x0,d3x0]
     ·linarith only[h.q.hc,h.q.he.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x0,d1x1,d1x3]
     ·linarith only[h.q.hc,h.q.he.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x0,d1x1,d1x3]
    ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·linarith only[d0x4,d1x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x5,d1x3]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,d0x0,d0x1,d1x2]
     ·linarith only[ie,high.w2,d0x0,d0x1,d1x1]
     ·linarith only[ie,high.w2,d0x0,d0x1,d1x1]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
     ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
      ·linarith only[h.q.hc,h.q.hL,h.bi,h.cz,h.pay.pos,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax0,y7,d0x0,d1x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.ha,h.bi,h.cz,ut,lm,high.eq,high.w2,g0x0,wax0,y7,d0x0,d1x0,d1x2,d1x3]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,y7,d0x0,d1x0,d1x3]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,d0x0,d1x0,d1x1,d1x3]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,d0x0,d1x0,d1x1,d1x3]
     ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
      ·linarith only[d0x4,d1x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,wax0,y7,d0x0,d0x1,d0x5,d1x3]
      ·linarith only[h.q.he.2,h.q.hi,high.w2,d0x0,d0x1,d1x2]
      ·linarith only[ie,high.w2,d0x0,d0x1,d1x1]
      ·linarith only[ie,high.w2,d0x0,d0x1,d1x1]
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.bi,h.cz,h.pay.floor,uv,av,ie,lm,high.eq,high.w2,g0x0,wax1,ge8,d0x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,ut,av,lm,high.eq,high.w2,g0x0,wax1,ge8,d0x0,d0x2,d0x3]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,uv,high.eq,high.w2,high.w5,g0x0,wax1,ge8,d0x3]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax1,ge8,d0x0,d0x1,d0x3]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax1,ge8,d0x0,d0x1,d0x3]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases hb2 g0x0 with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·linarith only[h.q.hL,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,la,high.eq,g0x0,g0x1,y,d1x0]
    ·linarith only[h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,la,high.eq,g0x0,g0x1,y,d1x0,d1x1]
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,h.pay.pos,ut,av,lm,high.eq,g0x0,g0x1,y,d0x0,d1x0]
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,high.eq,high.w2,g0x0,g0x1,y,d0x0,d0x1,d0x5]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases hb3 g0x0 with d1x0|⟨d1x0,d1x1,d1x2⟩|d1x0
    ·linarith only[h.q.hL,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,la,high.eq,g0x0,g0x1,y,d1x0]
    ·linarith only[h.q.hi,h.q.ha,h.b0,h.cz,h.pay.pos,ut,av,lm,la,high.eq,high.w2,g0x0,g0x1,y,d0x0,d1x1]
    ·linarith only[h.q.hL,h.q.hi,h.q.ha,h.bi,h.cz,h.pay.pos,h.pay.floor,ut,av,lm,high.eq,g0x0,g0x1,y,d0x0,d1x0]
   ·rcases hb3 g0x0 with d1x0|⟨d1x0,d1x1,d1x2⟩|d1x0
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,high.eq,g0x0,g0x1,y,d0x0,d0x1,d0x5,d1x0]
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,high.eq,high.w2,g0x0,g0x1,y,d0x0,d0x1,d0x5,d1x0,d1x1]
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,h.pay.floor,high.eq,high.w2,g0x0,g0x1,y,d0x0,d0x1,d0x5,d1x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,cm,lm,la,high.eq,high.w2,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 22000000
set_option maxRecDepth 6400
/-- Pay the moving cut directly from the height-sixteen rows, using
    the range and variation bounds for the last two obligations. -/
theorem priceEarly65 {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ}
 (gate:StableGuard63 x z) (fit65:Fits60 x z)
 (mv:Move48 x z ee db dt du ix sl back) (bound:du≤db)
 (a:Early53 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) ∧
  MixWitness62 16 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost)
 :Price60 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 have base:=mv.base53
 have b:=mv.core.plain53
 have dn:=mv.dn
 have tn:=mv.tn
 have un:2*dt≤2*dt+du:=by linarith only[mv.un]
 obtain ⟨⟨mn,split⟩,sel,joint,cr,xr,sr,w2,band,fee,_,mfee,_,jB72,j72,duo⟩:=a
 simp only[Fee53] at fee
 cases sel with
 | psi =>
  have psi72:=duo ⟨4158180365,3708783597,-3483441227,910822056,1967393006,-1552339566,-753687323,0,205291602,721773751,52364543,415283167,-993347641,10,119172177,0,57406570⟩ 0 ⟨by decide,by decide,by decide,earlyPsiPrice72⟩
  norm_num[Line53.total,Line53.offset] at psi72
  have s4_3_01:=duo ⟨100004,100004,-93671,27958,49621,-22425,-23227,0,6157,4,1811,20493,-23379,4,2563,0,442⟩ 1525 ⟨by decide,by decide,by decide,charge65_s4_3_01⟩
  norm_num[Line53.total,Line53.offset] at s4_3_01
  have s4_big_01:=duo ⟨100004,100004,-93868,31649,45938,-77576,-20232,4,994,4,0,90425,-23071,4,3129,4,999⟩ 259 ⟨by decide,by decide,by decide,charge65_s4_big_01⟩
  norm_num[Line53.total,Line53.offset] at s4_big_01
  have s4_high_01:=duo ⟨100004,164626,-258036,58625,70402,-129016,-41375,4,11102,158043,0,143526,-35663,4,3129,499,610⟩ 2694 ⟨by decide,by decide,by decide,charge65_s4_high_01⟩
  norm_num[Line53.total,Line53.offset] at s4_high_01
  have s4_joint_01:=duo ⟨100004,112854,-105947,36667,50895,-87551,-26021,0,5902,75113,0,99984,-26088,4,3129,0,1507⟩ 2 ⟨by decide,by decide,by decide,charge65_s4_joint_01⟩
  norm_num[Line53.total,Line53.offset] at s4_joint_01
  have s4_range_01:=duo ⟨100004,100004,-205561,58072,72161,-130223,-41928,4,11357,160456,0,145336,-35877,4,3129,0,597⟩ 2999 ⟨by decide,by decide,by decide,charge65_s4_range_01⟩
  norm_num[Line53.total,Line53.offset] at s4_range_01
  simp only[MixFee62] at mfee
  rcases split with ⟨cut,h⟩|⟨cut,h⟩
  ·rw[max_eq_left cut] at fee mfee
   constructor
   ·linarith only[dn,un,mn,fee,mfee,s4_big_01,s4_joint_01,s4_range_01,h,base.n3,base.p9,base.p10,base.p15,base.p16,base.p17,base.ht,base.r0,base.r4,base.r6,gate.cross15,band.cap,band.cc,band.xx]
   ·linarith only[dn,tn,un,mn,fee,mfee,s4_big_01,s4_joint_01,s4_range_01,base.n3,base.p9,base.p10,base.p11,base.p15,base.p16,base.p17,base.ixn,base.r6,gate.short41b,gate.cross15,band.cap,band.cc,band.xx]
   ·intro db0 dt0 du0 ix0; left
    linarith only[dn,tn,un,fee,mfee,s4_3_01,s4_big_01,s4_high_01,s4_joint_01,s4_range_01,h,base.p9,base.p10,base.p11,base.p14,base.p15,base.p16,base.p17,base.ixn,base.r6,gate.cross15,band.cap,band.cc,band.xx]
   ·intro j l g jn jt jo ln0 ln gn gd failure
    refine ⟨?_,?_⟩
    ·rcases (band.pair1671 rfl).1 with bound71|⟨bound71,_⟩
     ·exfalso;linarith only[base.n0,base.n3,base.p8,base.p9,base.p10,base.p14,base.p15,base.p16,base.p17,base.bn,base.dn,base.un,base.ht,base.r0,base.r6,fit65.range,gate.cross15,band.cap,band.cc,band.xx,fee,mfee,s4_big_01,jt,ln,gn,failure,bound71]
     ·left;linarith only[base.n0,base.p9,base.p15,base.p16,base.p17,base.sn,base.ht,base.hb,base.hm,base.r0,base.r6,gate.cross15,mn,bound,band.cc,band.xx,band.cap,fee,mfee,s4_high_01,s4_range_01,jn,ln0,gn,gd,failure,bound71,psi72]
    ·linarith only[dn,un,mn,fee,mfee,s4_3_01,s4_big_01,s4_range_01,h,jt,ln,gn,failure,base.n3,base.p10,base.p15,base.p16,base.sn,base.ha,base.ixn,base.r0,base.r4,base.r6,gate.cross15,band.cap,band.cc,band.xx,fit65.range]
  ·rw[max_eq_right cut] at fee mfee
   constructor
   ·linarith only[dn,un,mn,fee,mfee,s4_big_01,s4_joint_01,s4_range_01,cut,h,base.n3,base.p10,base.p15,base.sn,base.ht,base.ha,base.ixn,base.r4,gate.cross15,band.cap,band.cc,band.xx]
   ·linarith only[dn,tn,un,mn,fee,mfee,s4_big_01,s4_joint_01,s4_range_01,cut,base.n3,base.p9,base.p10,base.p15,base.sn,base.hm,base.ixn,gate.short41b,gate.cross15,band.cap,band.cc,band.xx]
   ·intro db0 dt0 du0 ix0; left
    linarith only[dn,tn,un,mn,fee,mfee,s4_3_01,s4_big_01,s4_high_01,s4_joint_01,s4_range_01,cut,h,base.p9,base.p10,base.p15,base.sn,base.hm,base.ixn,gate.cross15,band.cap,band.cc,band.xx]
   ·intro j l g jn jt jo ln0 ln gn gd failure
    refine ⟨?_,?_⟩
    ·rcases (band.pair1671 rfl).1 with bound71|⟨bound71,_⟩
     ·exfalso;linarith only[base.n0,base.n3,base.p8,base.p9,base.p10,base.p11,base.p15,base.p17,base.bn,base.dn,base.un,base.ht,base.r0,fit65.range,gate.cross15,band.cap,band.cc,band.xx,mn,fee,mfee,s4_big_01,jt,ln,gn,failure,bound71]
     ·left;linarith only[base.n0,base.p8,base.p9,base.p11,base.p15,base.sn,base.ht,base.hb,base.r4,gate.cross15,mn,bound,band.cc,band.xx,band.cap,fee,mfee,s4_high_01,s4_range_01,cut,jn,ln0,gn,gd,failure,bound71,psi72]
    ·linarith only[dn,un,mn,fee,mfee,s4_3_01,s4_big_01,s4_range_01,cut,h,jt,ln,gn,failure,base.n3,base.p10,base.p15,base.sn,base.ha,base.ixn,base.r4,gate.cross15,band.cap,band.cc,band.xx,fit65.range]
 | aux =>
  have hearlyPrice70at111b0:=duo ⟨50000003000,50000003000,-47214168786,20573774918,18453357118,-39027116036,-5818416474,0,4707940323,5000,0,50000006000,-16147732412,2652531269,1562500000,541274433,182509688⟩ 442088528 ⟨by decide,by decide,by decide,earlyPrice70at111b0⟩
  norm_num[Line53.total,Line53.offset] at hearlyPrice70at111b0
  have hearlyPrice70at111b2:=duo ⟨50000003000,44618834747,-42135219031,17691346996,17138305903,-14208025933,-4784609235,0,7321016567,4418836085,0,50000006000,-16104647292,3713182846,1394338492,0,138260273⟩ 618863791 ⟨by decide,by decide,by decide,earlyPrice70at111b2⟩
  norm_num[Line53.total,Line53.offset] at hearlyPrice70at111b2
  have hNew70:=duo ⟨40000003000,40000003000,-15311858380,11796949376,11414621424,-16788445200,-3020390824,4197111300,3828589635,5000,0,6000,-10798634612,1975361188,1250000000,0,95581988⟩ 329226848 ⟨by decide,by decide,by decide,cost70U16x68⟩
  norm_num[Line53.total,Line53.offset] at hNew70
  have row:=duo ⟨25004,25004,-23544,10341,9099,-5566,-3222,0,2978,0,0,22378,-8385,1582,781,247,64⟩ 263 ⟨by decide,by decide,by decide,earlyaux64⟩
  norm_num[Line53.total,Line53.offset] at row
  simp only[MixFee62] at mfee
  have new1170q0:=duo ⟨5000003000,4415238867,-4173774655,1772579655,1676839366,-3449403021,-502399959,0,657929541,2483575175,0,587221704,-1565568141,339949090,137976121,8603078,15331994⟩ 56658165 ⟨by decide,by decide,by decide,pay71ScoreEarly60x1170q0⟩
  norm_num[Line53.total,Line53.offset] at new1170q0
  rcases split with ⟨cut,h⟩|⟨cut,h⟩
  ·rw[max_eq_left cut] at fee
   rcases band.joint16 rfl with ej|⟨ej,_⟩
   ·exfalso;linarith only[base.n0,base.p15,base.p17,base.sn,base.ha,base.ixn,base.r3,fit65.volume,gate.short63,gate.cross22,band.cc,band.xx,band.cap,dn,un,fee,mfee,hearlyPrice70at111b0,hNew70,cut,ej,fit65.variation,band.zn]
   ·constructor
    ·linarith only[base.n0,base.p9,base.p11,base.p15,base.p16,base.dn,base.un,base.sn,base.ht,base.ha,base.hb,base.hm,base.r6,gate.short41b,gate.cross15,mn,band.cc,band.xx,band.cap,fee,mfee,hNew70,new1170q0,ej]
    ·linarith only[base.n3,base.p8,base.p9,base.p10,base.p11,base.p15,base.p17,base.dn,base.tn,base.un,fit65.range,gate.short41b,mn,band.cc,band.xx,band.cap,fee,mfee,new1170q0,ej]
    ·intro db0 dt0 du0 ix0; left
     linarith only[base.p8,base.p9,base.p10,base.p11,base.p15,base.p17,base.bn,base.dn,base.tn,base.un,fit65.range,fit65.variation,gate.short41b,band.cap,band.cc,band.xx,mn,fee,mfee,ej,new1170q0]
    ·intro j l g jn jt jo ln0 ln gn gd failure
     refine ⟨Or.inl ?_,?_⟩
     ·linarith only[base.n1,base.p8,base.p10,base.p15,base.p17,base.bn,base.un,base.sn,base.ha,base.ixn,base.r0,gate.short41b,gate.wr72,mn,band.cc,band.xx,band.cap,fee,mfee,new1170q0,ej,jn,ln,gn,gd,failure]
     ·linarith only[base.n3,base.p8,base.p15,base.p16,base.bn,base.dn,base.un,base.sn,base.ha,base.hb,base.r0,base.r4,base.r6,fit65.range,mn,band.cc,band.xx,band.cap,fee,mfee,new1170q0,ej,jt,ln0,ln,gn,failure]
  ·rw[max_eq_right cut] at fee
   rcases band.joint16 rfl with ej|⟨ej,_⟩
   ·exfalso;linarith only[base.n0,base.p15,base.sn,base.ha,base.ixn,base.r3,base.r4,fit65.volume,gate.short63,gate.cross22,band.cc,band.xx,band.cap,dn,un,fee,mfee,hearlyPrice70at111b0,hNew70,cut,ej,fit65.variation,band.mn]
   ·constructor
    ·linarith only[base.n0,base.p8,base.p10,base.p15,base.dn,base.un,base.sn,base.ht,base.ha,base.ixn,base.r0,gate.short41b,gate.cross15,mn,band.cc,band.xx,band.cap,fee,mfee,hNew70,new1170q0,cut,ej]
    ·linarith only[base.n3,base.p8,base.p9,base.p10,base.p11,base.p15,base.dn,base.tn,base.un,fit65.range,gate.short41b,mn,band.cc,band.xx,band.cap,fee,mfee,new1170q0,cut,ej]
    ·intro db0 dt0 du0 ix0; left
     linarith only[base.p8,base.p9,base.p10,base.p11,base.p15,base.bn,base.dn,base.tn,base.un,fit65.range,fit65.variation,gate.short41b,band.cap,band.cc,band.xx,mn,fee,mfee,cut,ej,new1170q0]
    ·intro j l g jn jt jo ln0 ln gn gd failure
     refine ⟨Or.inl ?_,?_⟩
     ·linarith only[base.n1,base.p8,base.p9,base.p10,base.p11,base.p15,base.bn,base.un,base.sn,base.hm,gate.short41b,gate.wr72,mn,band.cc,band.xx,band.cap,fee,mfee,new1170q0,cut,ej,jn,ln,gn,gd,failure]
     ·linarith only[base.n3,base.p8,base.p11,base.p15,base.bn,base.dn,base.un,base.sn,base.ha,base.hb,base.hm,fit65.range,mn,band.cc,band.xx,band.cap,fee,mfee,new1170q0,cut,ej,jt,ln0,ln,gn,failure]
 | skip =>
  have s6_3_01:=duo ⟨100004,100004,-93671,25299,52280,-77568,-25783,0,8360,55147,1811,20544,-21221,4,1532,3,1676⟩ 0 ⟨by decide,by decide,by decide,charge65_s6_3_01⟩
  norm_num[Line53.total,Line53.offset] at s6_3_01
  have s6_5_01:=duo ⟨100004,100004,-245270,52009,70635,22640,-47991,2584,16246,4,864,0,-25731,4,4,2826,1916⟩ 0 ⟨by decide,by decide,by decide,charge65_s6_5_01⟩
  norm_num[Line53.total,Line53.offset] at s6_5_01
  have s6_big_01:=duo ⟨100004,100004,-93739,31592,45761,-77343,-25809,1357,3219,4,0,87316,-17404,4,1335,1795,743⟩ 0 ⟨by decide,by decide,by decide,charge65_s6_big_01⟩
  norm_num[Line53.total,Line53.offset] at s6_big_01
  have s6_high_01:=duo ⟨100004,154080,-241506,52362,68400,20758,-47638,4,15805,4,0,131129,-24761,4,4,3128,1707⟩ 0 ⟨by decide,by decide,by decide,charge65_s6_high_01⟩
  norm_num[Line53.total,Line53.offset] at s6_high_01
  have s6_joint_01:=duo ⟨100004,115766,-108671,38015,51805,-89810,-33952,0,10087,79630,0,98733,-19538,4,880,2250,1030⟩ 0 ⟨by decide,by decide,by decide,charge65_s6_joint_01⟩
  norm_num[Line53.total,Line53.offset] at s6_joint_01
  have s6_range_01:=duo ⟨100004,100004,-194473,54170,70837,25004,-45830,4,14587,4,0,137496,-29163,3,1045,2085,2081⟩ 0 ⟨by decide,by decide,by decide,charge65_s6_range_01⟩
  norm_num[Line53.total,Line53.offset] at s6_range_01
  simp only[MixFee62] at mfee
  rcases split with ⟨cut,h⟩|⟨cut,h⟩
  ·rw[max_eq_left cut] at fee
   constructor
   ·linarith only[dn,un,mn,fee,s6_big_01,s6_joint_01,s6_range_01,h,base.n3,base.p8,base.p9,base.p10,base.p15,base.p16,base.sn,base.ht,base.ha,base.r0,b.r0,gate.cross15,band.cap,band.cc,band.xx]
   ·linarith only[dn,tn,un,mn,fee,s6_big_01,s6_joint_01,s6_range_01,base.n3,base.p8,base.p9,base.p10,base.p11,base.p15,base.p16,base.ixn,base.r6,gate.short41b,gate.cross15,band.cap,band.cc,band.xx]
   ·intro db0 dt0 du0 ix0; left
    linarith only[dn,tn,un,mn,fee,s6_3_01,s6_5_01,s6_big_01,h,base.n0,base.p9,base.p10,base.p11,base.p15,base.p16,base.p17,base.ixn,base.r6,gate.cross15,band.cap,band.cc,band.xx,fit65.range]
   ·intro j l g jn jt jo ln0 ln gn gd failure
    refine ⟨?_,?_⟩
    ·rcases band.joint16 rfl with ej|⟨ej,_⟩
     ·exfalso;linarith only[base.n3,base.p8,base.p9,base.p11,base.p15,base.p16,base.bn,base.dn,base.un,base.sn,base.ht,base.hb,base.ixn,base.r6,fit65.range,gate.cross15,band.cap,band.cc,band.xx,mn,fee,s6_big_01,jt,ln0,ln,gn,failure,ej]
     ·left;linarith only[base.n1,base.n3,base.p9,base.p10,base.p11,base.p15,base.p16,base.p17,base.r4,base.r6,gate.crossFour68,band.cap,band.cc,band.xx,bound,mn,fee,s6_3_01,s6_5_01,s6_joint_01,h,jn,ln0,gd,failure,ej]
    ·linarith only[dn,un,mn,fee,s6_3_01,s6_big_01,s6_range_01,h,jt,ln,gn,failure,base.n3,base.p15,base.p16,base.p17,base.sn,base.ha,base.hb,base.r0,base.r4,base.r6,gate.cross15,band.cap,band.cc,band.xx,fit65.range]
  ·rw[max_eq_right cut] at fee
   constructor
   ·linarith only[dn,un,mn,fee,s6_big_01,s6_joint_01,s6_range_01,cut,h,base.n3,base.p9,base.p10,base.p15,base.ht,base.ixn,base.r4,gate.cross15,band.cap,band.cc,band.xx]
   ·linarith only[dn,tn,un,mn,fee,s6_big_01,s6_joint_01,s6_range_01,cut,base.n3,base.p8,base.p9,base.p10,base.p11,base.p15,gate.short41b,gate.cross15,band.cap,band.cc,band.xx]
   ·intro db0 dt0 du0 ix0; left
    linarith only[dn,tn,un,mn,fee,s6_3_01,s6_5_01,s6_big_01,cut,h,base.n0,base.p8,base.p9,base.p10,base.p11,base.p15,gate.cross15,band.cap,band.cc,band.xx,fit65.range]
   ·intro j l g jn jt jo ln0 ln gn gd failure
    refine ⟨?_,?_⟩
    ·rcases band.joint16 rfl with ej|⟨ej,_⟩
     ·exfalso;linarith only[base.n3,base.p8,base.p9,base.p10,base.p15,base.bn,base.dn,base.un,base.ht,base.ixn,base.r0,fit65.range,gate.cross15,band.cap,band.cc,band.xx,mn,fee,s6_big_01,cut,jt,ln0,ln,gn,failure,ej]
     ·left;linarith only[base.n1,base.n3,base.p9,base.p10,base.p15,base.ixn,base.r4,gate.crossFour68,band.cap,band.cc,band.xx,bound,mn,fee,s6_3_01,s6_5_01,s6_joint_01,cut,h,jn,ln0,gd,failure,ej]
    ·linarith only[dn,un,mn,fee,s6_3_01,s6_big_01,s6_range_01,cut,h,jt,ln,gn,failure,base.n3,base.p15,base.sn,base.ha,base.hb,base.ixn,base.r4,gate.cross15,band.cap,band.cc,band.xx,fit65.range]
