import ProximityPrize.SubmissionBinaryLower.CompatibleRows67
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.FarkasCore
set_option Elab.async false

set_option linter.all false
section ProofsEarlyJoint70
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem earlyPrice70at111b0:MixRules62 .aux 16 ⟨50000003000,50000003000,-47214168786,20573774918,18453357118,-39027116036,-5818416474,0,4707940323,5000,0,50000006000,-16147732412,2652531269,1562500000,541274433,182509688⟩ 442088528:=by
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
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.hv.1,h.q.hs,h.cz,un,ut,ezr,erz,z0x0,z0x1,z0x2,z0x3,d0x3]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.hv.1,h.q.hs,un,ut,ezr,erz,z0x0,z0x1,z0x2,z0x3,d0x3,d0x4]
  ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.cz,h.oddLimit,un,ut,yn,ezr,erz,z0x0,z0x1,d0x1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.oddLimit,un,ut,yn,ezr,erz,z0x0,z0x1,d0x1,d0x2]
  ·obtain ⟨d0x0,d0x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.cz,h.oddLimit,re,un,ut,yn,erz,z0x0,z0x1,d0x1]
  ·obtain ⟨d0x0,d0x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.cz,h.oddLimit,re,un,ut,yn,erz,z0x0,z0x1,d0x1]
  ·rcases compatibleZero67x4 (mix) z0x0 (by decide) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases splitGap53 h.q.hp (by decide) (1) with d1x0|d1x0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ez,kwz,z0x0,d1x0]
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,uk,ez,kz,z0x0,z0x1,d0x1,d0x2,d1x0,d2x0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases step53 w (0) with d5x0|d5x0
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hi,h.q.hK,h.cz,h.pay.pole.1,ut,z0x1,d0x0,d0x1,d0x2,d1x0,d4x0,d5x0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hK,h.cz,h.pay.pole.1,ut,ay,ez,z0x1,d0x1,d0x2,d1x0,d2x1,d3x0,d4x0,d5x0]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hi,h.cz,h.pay.pole.1,kz,z0x0,z0x1,d0x1,d0x2,d1x0,d4x0,d4x5,ve]
      ·rcases step53 w (0) with d4x0|d4x0
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hi,h.q.hK,h.cz,h.pay.pole.1,ut,z0x1,d0x0,d0x1,d0x2,d1x0,d4x0,d5x0]
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d5x0
         linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ya,d3x0,d5x1]
       ·rcases step53 k (0) with d5x0|d5x0
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pole.1,ut,ez,z0x0,z0x1,d0x1,d0x2,d4x0,d5x0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,ez,z0x0,z0x1,d0x1,d0x2,d4x0,d5x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,ez,z0x0,z0x1,d0x1,d0x2,d2x1,d2x2]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,ez,z0x0,z0x1,d0x1,d0x2,d2x1,d2x2]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,ez,z0x0,z0x1,d0x1,d0x2,d2x1,d2x2]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,ez,z0x0,z0x1,d0x1,d0x2,d2x1,d2x2]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,ez,z0x0,z0x1,d0x1,d0x2,d2x1,d2x2]
   ·rcases splitGap53 h.q.hp (by decide) (1) with d1x0|d1x0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ez,kwz,z0x0,d1x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,un,ut,ez,z0x1,d0x0,d0x1,d0x2,d1x0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,ez,kwz,z0x1,d0x0,d0x1]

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
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hK,h.b0,h.so,h.cz,un,ut,uv,cm,hg,z0x1,d0x1,d1x0]
    ·rcases step53 k (6) with d2x0|d2x0
     ·rcases step53 i (0) with d3x0|d3x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,cm,hg,z0x1,d0x1,d1x0,d2x0,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,cm,hg,z0x0,z0x1,d0x1,d1x0,d3x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,av,cm,hg,z0x0,z0x1,d0x1,d1x0,d2x0]
   ·rcases hf with d1x0|d1x0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,cm,hg,z0x1,d0x0,d0x2,d1x0]
    ·rcases step53 k (6) with d2x0|d2x0
     ·rcases step53 i (0) with d3x0|d3x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,d0x0,d1x0,d2x0,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,cm,hg,z0x0,z0x1,d0x2,d1x0,d3x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,av,cm,hg,z0x0,z0x1,d0x2,d1x0,d2x0]
  ·rcases h.far1 hg more z0x0 with d0x0|d0x0
   ·obtain ⟨d1x0,d1x1,d1x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
    rcases hf with d2x0|d2x0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,cm,hg,z0x0,z0x1,d0x0,d1x2,d2x0]
    ·rcases step53 w (14) with d3x0|d3x0
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,av,cm,hg,z0x0,z0x1,d0x0,d1x2,d2x0,d3x0]
     ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,un,ut,her,z0x0,z0x1,d0x0,d1x2,d3x0,d4x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,z0x0,z0x1,d0x0,d1x2,d2x0,d4x0,d4x1]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,z0x0,z0x1,d0x0,d1x2,d2x0,d4x0,d4x1]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,z0x0,z0x1,d0x0,d1x2,d2x0,d4x0,d4x1]
   ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d0x0,d1x0]
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
     linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,gr,z0x0,z0x1,d0x0,d1x1,d2x2]
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
     linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,gr,z0x0,z0x1,d1x0,d1x1,d2x2]
    ·rcases hf with d2x0|d2x0
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,z0x0,z0x1,d1x0,d1x1,d2x0,d3x2]
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,z0x0,z0x1,d1x0,d1x1,d2x0,d3x2]
  ·rcases compatibleFar67x2 (costs53 mix hp) z0x0 (by decide) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases hf with d1x0|d1x0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,cm,hg,z0x0,z0x2,d0x1,d0x2,d1x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.cz,un,ut,cm,ef,her,z0x0,z0x2,d0x1,d0x2,d1x0,d2x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,cm,hg,z0x2,d0x0,d0x1,d0x2,d1x0,d2x0,d2x1,d2x5]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,un,ut,uv,cm,gr,her,hw,z0x2,d0x0,d0x1]
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x3 (costs53 mix hp) z0x0 (by decide)
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,un,ut,uv,cm,gr,her,hw,z0x0,z0x2,d0x1]
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x4 (costs53 mix hp) z0x0 (by decide)
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,un,ut,uv,cm,gr,her,hw,z0x0,z0x1,d0x1]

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
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,hg,hk,hL,hX,wax1,d0x0,d2x0,d2x1]
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,hg,hk,hL,hX,wax0,wax1,d1x0,d2x1]
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,hg,hk,hL,hX,wax1,d0x0,d2x0,d2x1]
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,hg,hk,hL,hX,wax1,d0x0,d2x0,d2x1]
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,hg,hk,wax1,wax2,wax3,d0x0,d2x0,d2x3]
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,hg,hk,wax0,wax1,wax2,wax3,d1x0,d2x3]
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,hg,hk,wax1,wax2,wax3,d0x0,d2x0,d2x3]
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,hg,hk,wax1,wax2,wax3,d0x0,d2x0,d2x3]
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,hg,hk,wax1,wax2,wax3,d0x0,d2x0,d2x3]
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,hg,hk,wax1,wax2,wax3,d0x0,d2x0,d2x3]
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,hg,hk,wax0,wax1,wax2,wax3,d1x0,d2x3]
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      rcases splitGap53 h.q.hp (by decide) (3) with d3x0|d3x0
      ·rcases step53 w (5) with d4x0|d4x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.2,h.cz,un,ut,hg,hk,wax1,wax2,wax3,d0x0,d2x0,d2x3,d3x0,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,hs,d3x0,d4x0]
      ·rcases step53 w (4) with d4x0|d4x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.cz,un,ut,uv,ie,hk,g0x0,wax1,wax2,wax3,d2x3,d3x0,d4x0]
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,hk,g0x0,wax1,wax2,wax3,d2x3,d3x0,d5x0]
        ·have vr:=hv d5x0
         linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pole.1,hk,g0x0,wax1,wax2,wax3,d2x3,d4x0,d5x0,d5x5]
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,un,ut,av,ue,hg,hk,lmu2,xmu2,wax2,d0x0,d2x2]
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,un,ut,av,ue,hg,hk,lmu2,xmu2,wax2,d0x0,d2x2]
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,un,ut,av,ue,hg,hk,lmu,xmu,wax2,d1x0,d2x2]
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases nearDiv53 nuq2 with d4x0|⟨d4x0,d4x1⟩
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,hk,g0x0,wax0,wax1,wax2,d0x0,d2x2,d3x0,d4x0]
       ·rcases nearDiv53 nuq with d5x0|⟨d5x0,d5x1⟩
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,hk,g0x0,wax0,wax1,wax2,d1x0,d2x2,d3x0,d5x0]
        ·rcases step53 w (0) with d6x0|d6x0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.hr,h.cz,re,un,ut,hk,g0x0,wax0,wax1,wax2,d2x2,d3x0,d6x0]
         ·rcases step53 i (0) with d7x0|d7x0
          ·rcases step53 k (0) with d8x0|d8x0
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.b0,h.so,d6x0,d7x0,d8x0]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.cz,un,ut,hk,g0x0,wax0,wax1,wax2,d2x2,d3x0,d6x0,d8x0]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.b0,h.so,h.cz,re,un,ut,hk,g0x0,wax0,wax1,wax2,d2x2,d3x0,d7x0]
      ·have vr:=hv d3x0
       rcases nearDiv53 nuq2 with d4x0|⟨d4x0,d4x1⟩
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,hk,g0x0,wax0,wax1,wax2,d0x0,d2x2,d3x0,d3x5,d4x0]
       ·rcases nearDiv53 nuq with d5x0|⟨d5x0,d5x1⟩
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,hk,g0x0,wax0,wax1,wax2,d1x0,d2x2,d3x0,d3x5,d5x0]
        ·rcases splitGap53 h.q.hp (by decide) (0) with d6x0|d6x0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,vr,d6x0]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,hk,g0x0,wax0,wax1,wax2,d2x2,d3x0,d3x5,d6x0]
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,cm,hs,hX,lmu2,xmu2,g0x0,y2,y,d0x0,d1x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,ue,cm,hk,lmu2,xmu2,g0x0,y2,y,d0x0,d1x0]
   ·rcases nu with d1x0|d1x0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,re,un,ut,cm,hk,lmu,xmu,g0x0,y2,y,d0x0,d1x0]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[g0x0,d2x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases nearDiv53 nuq2 with d4x0|⟨d4x0,d4x1⟩
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,hk,lmu2,xmu2,g0x0,y2,y,d0x0,d1x0,d2x1,d3x0,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,ue,hk,xmu2,g0x0,y2,y,d1x0,d2x1,d3x0,d4x0,d4x1]
      ·have vr:=hv d3x0
       rcases nearDiv53 nuq2 with d4x0|⟨d4x0,d4x1⟩
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,hk,lmu2,xmu2,g0x0,y2,y,d0x0,d1x0,d2x1,d3x0,d3x5,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,hk,xmu2,g0x0,y2,y,d1x0,d2x1,d3x0,d3x5,vr,d4x0,d4x1]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases nearDiv53 nuq2 with d4x0|⟨d4x0,d4x1⟩
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,hk,lmu2,xmu2,y2,y,d0x0,d1x0,d2x0,d2x1,d3x0,d4x0]
       ·rcases nearDiv53 nuq with d5x0|⟨d5x0,d5x1⟩
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,hk,xmu2,y2,y,d1x0,d2x0,d2x1,d3x0,d4x0,d4x1,d5x0]
        ·rcases step53 w (0) with d6x0|d6x0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.q.hr,h.cz,re,un,ut,hk,xmu,y2,y,d2x0,d2x1,d3x0,d4x0,d4x1,d5x1,d6x0]
         ·rcases step53 i (0) with d7x0|d7x0
          ·rcases step53 k (0) with d8x0|d8x0
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.b0,h.so,d6x0,d7x0,d8x0]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.cz,un,ut,hk,xmu,y2,y,d2x0,d2x1,d3x0,d4x0,d4x1,d5x1,d6x0,d8x0]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.b0,h.so,h.cz,re,un,ut,hk,xmu,y2,y,d2x0,d2x1,d3x0,d4x0,d4x1,d5x1,d7x0]
      ·have vr:=hv d3x0
       rcases nearDiv53 nuq2 with d4x0|⟨d4x0,d4x1⟩
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,hk,lmu2,xmu2,y2,y,d0x0,d1x0,d2x0,d2x1,d3x0,d3x5,d4x0]
       ·rcases nearDiv53 nuq with d5x0|⟨d5x0,d5x1⟩
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,hk,xmu2,y2,y,d1x0,d2x0,d2x1,d3x0,d3x5,d4x0,d4x1,d5x0]
        ·rcases splitGap53 h.q.hp (by decide) (0) with d6x0|d6x0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,vr,d6x0]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,hk,xmu,y2,y,d2x0,d2x1,d3x0,d3x5,d4x0,d4x1,d5x1,d6x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,ue,cm,hk,rv,lmu2,xmu2,y2,y,d0x0,d1x0,d2x1]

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
    rcases step53 r (15) with d1x0|d1x0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d1x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,un,ut,hw,g0x0,wax0,wax1,wax2,d0x2,d1x0]
   ·obtain ⟨d0x0,d0x1⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    rcases splitGap53 h.q.hp (by decide) (6) with d1x0|d1x0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d1x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,un,ut,hg,la,high.eq,wax0,wax1,d0x1,d1x0]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,un,ut,hg,la,high.eq,wax0,wax1,wax2,wax3,d0x3]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases step53 r (10) with d1x0|d1x0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d1x0]
    ·rcases step53 w (21) with d2x0|d2x0
     ·rcases step53 i (0) with d3x0|d3x0
      ·rcases splitGap53 h.q.hp (by decide) (5) with d4x0|d4x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.ha,h.b0,hg,la,high.eq,wax0,d3x0,d4x0]
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.cz,un,ut,g0x0,wax0,wax1,wax2,d0x2,d2x0,d4x0,d5x0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hi,h.cz,h.pay.pole.1,ie,high.eq,g0x0,wax0,wax1,wax2,d0x2,d4x0,d5x0,d5x1,d5x5]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.cz,un,ut,g0x0,wax0,wax1,wax2,d0x2,d1x0,d2x0,d3x0]
     ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,av,ie,high.eq,g0x0,wax0,wax1,wax2,d0x2,d2x0,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.b0,h.so,high.eq,g0x0,wax0,d2x0,d3x0]
      ·rcases splitGap53 h.q.hp (by decide) (5) with d4x0|d4x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,hg,high.eq,d3x1,d3x2,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pole.1,ut,g0x0,wax0,wax1,wax2,d0x2,d2x0,d4x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pole.1,ut,hg,high.eq,wax0,wax1,wax2,d0x2,d2x0,d3x2]
   ·obtain ⟨d0x0,d0x1,d0x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
    rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.cz,av,lm,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d2x0]
     ·rcases step53 k (13) with d3x0|d3x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.ha,h.cz,h.pay.pole.1,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d2x2,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.cz,h.pay.pole.1,ut,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d3x0]
     ·rcases step53 k (13) with d3x0|d3x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,lm,high.eq,g0x0,wax0,d1x0,d2x1,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.cz,h.pay.pole.1,ut,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d3x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.cz,h.pay.pole.1,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d2x1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.cz,h.pay.pole.1,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d2x1]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x2,d1x0,d1x1,d1x5]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨d0x0,d0x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
     linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,un,ut,av,lm,high.eq,high.w2,g0x0,wax0,y7,d0x1]
    ·obtain ⟨d0x0,d0x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
     linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,un,ut,av,lm,high.eq,high.w2,g0x0,wax1,ge8,d0x1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,un,ut,av,lm,la,high.eq,high.w2,g0x0,g0x1,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,un,ut,av,lm,la,high.eq,high.w2,g0x0,g0x1,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,un,ut,av,lm,la,high.eq,high.w2,g0x0,g0x1,y,y2]
theorem earlyPrice70at111b2:MixRules62 .aux 16 ⟨50000003000,44618834747,-42135219031,17691346996,17138305903,-14208025933,-4784609235,0,7321016567,4418836085,0,50000006000,-16104647292,3713182846,1394338492,0,138260273⟩ 618863791:=by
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
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.q.hs,h.bi,h.so,h.cz,un,ut,ezr,kwz,z0x1,z0x3,d0x3]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.q.hs,h.bi,h.so,un,ut,ezr,kwz,z0x1,z0x3,d0x3,d0x4]
  ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,un,ut,ezr,erz,hz.hw,z0x0,z0x1,d0x1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,un,ut,ezr,erz,hz.hw,z0x0,z0x1,d0x1,d0x2]
  ·obtain ⟨d0x0,d0x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.cz,un,ut,ezr,erz,z0x0,z0x1,d0x1]
  ·obtain ⟨d0x0,d0x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,un,ut,erz,z0x0,z0x1,d0x1]
  ·rcases compatibleZero67x4 (mix) z0x0 (by decide) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases splitGap53 h.q.hp (by decide) (1) with d1x0|d1x0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ez,kwz,z0x0,d1x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hK,h.bi,h.so,h.cz,un,ut,z0x1,d0x2,d1x0,d2x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,kz,z0x0,z0x1,d0x2,d1x0,d2x0,d2x5,ve]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,un,ut,kz,kwz,z0x0,z0x1,d0x1,d0x2]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,un,ut,kz,kwz,z0x1,d0x0,d0x1]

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
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.q.hK,h.bi,h.so,h.cz,un,ut,uv,cm,hg,z0x1,d0x1,d1x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,cm,hg,z0x0,z0x1,d0x1,d1x0]
   ·rcases hf with d1x0|d1x0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,cm,hg,z0x1,d0x0,d0x2,d1x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,cm,hg,z0x0,z0x1,d0x2,d1x0]
  ·rcases h.far1 hg more z0x0 with d0x0|d0x0
   ·obtain ⟨d1x0,d1x1,d1x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
    rcases hf with d2x0|d2x0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,cm,hg,z0x0,z0x1,d1x2,d2x0]
    ·rcases step53 w (14) with d3x0|d3x0
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,av,cm,hg,z0x0,z0x1,d1x2,d2x0,d3x0]
     ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,un,ut,her,z0x0,z0x1,d1x2,d3x0,d4x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,z0x0,z0x1,d1x2,d2x0,d4x0,d4x1]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,z0x0,z0x1,d1x2,d2x0,d4x0,d4x1]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,z0x0,z0x1,d1x2,d2x0,d4x0,d4x1]
   ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d0x0,d1x0]
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
     linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,gr,z0x0,z0x1,d0x0,d1x1,d2x2]
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
     linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,gr,z0x0,z0x1,d1x0,d1x1,d2x2]
    ·rcases hf with d2x0|d2x0
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,z0x0,z0x1,d1x0,d1x1,d2x0,d3x2]
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,z0x0,z0x1,d1x0,d1x1,d2x0,d3x2]
  ·rcases compatibleFar67x2 (costs53 mix hp) z0x0 (by decide) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases hf with d1x0|d1x0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,cm,hg,z0x0,z0x2,d0x1,d0x2,d1x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.b0,h.so,h.cz,un,ut,av,cm,hg,ef,her,z0x0,z0x2,d0x1,d0x2,d1x0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,uv,cm,gr,her,hw,z0x2,d0x0,d0x1]
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x3 (costs53 mix hp) z0x0 (by decide)
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,uv,cm,gr,her,hw,z0x0,z0x2,d0x1]
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x4 (costs53 mix hp) z0x0 (by decide)
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,uv,cm,gr,her,hw,z0x0,z0x1,d0x1]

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
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,hg,hk,hL,wax1,d0x0,d2x0,d2x1]
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,hg,hk,hL,wax0,wax1,d1x0,d2x1]
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,hg,hk,hL,wax1,d0x0,d2x0,d2x1]
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,hg,hk,hL,wax1,d0x0,d2x0,d2x1]
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,hg,hk,wax1,wax3,d0x0,d2x0,d2x3]
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,hg,hk,wax0,wax1,wax3,d1x0,d2x3]
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,hg,hk,wax1,wax3,d0x0,d2x0,d2x3]
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,hg,hk,wax1,wax3,d0x0,d2x0,d2x3]
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,hg,hk,wax1,wax3,d0x0,d2x0,d2x3]
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,hg,hk,wax1,wax3,d0x0,d2x0,d2x3]
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,hg,hk,wax0,wax1,wax3,d1x0,d2x3]
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      rcases splitGap53 h.q.hp (by decide) (3) with d3x0|d3x0
      ·rcases step53 w (5) with d4x0|d4x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.bi,h.cz,un,ut,hg,ie,hk,wax1,wax3,d0x0,d2x0,d2x3,d3x0,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,hs,d3x0,d4x0]
      ·rcases step53 w (4) with d4x0|d4x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.cz,un,ut,uv,ie,hk,g0x0,wax1,wax3,d2x3,d3x0,d4x0]
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·rcases step53 k (2) with d6x0|d6x0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.so,h.cz,un,ut,ie,hk,hs,g0x0,wax1,wax3,d2x3,d3x0,d6x0]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,un,ut,hk,g0x0,wax1,wax3,d2x3,d3x0,d5x0,d6x0]
        ·have vr:=hv d5x0
         linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pole.1,hk,g0x0,wax1,wax3,d2x3,d4x0,d5x0,d5x5]
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.ha,h.b0,h.so,h.cz,un,ut,av,ue,hk,rv,lmu2,g0x0,wax2,d0x0,d2x2]
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.ha,h.b0,h.so,h.cz,un,ut,av,ue,hk,rv,lmu2,g0x0,wax2,d0x0,d2x2]
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.ha,h.b0,h.so,h.cz,un,ut,av,ue,hk,rv,lmu,g0x0,wax2,d1x0,d2x2]
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.hr,h.b0,h.so,h.cz,un,ut,ue,hk,rv,g0x0,wax0,wax2,d2x2]
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,cm,hk,hL,lmu2,g0x0,y2,y,d0x0,d1x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,re,un,ut,cm,hk,lmu2,g0x0,y2,y,d0x0,d1x0]
   ·rcases nu with d1x0|d1x0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,un,ut,av,ue,cm,hk,lmu,g0x0,y2,y,d0x0,d1x0]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[g0x0,d2x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,ue,hk,rv,lmu2,g0x0,y2,y,d0x0,d1x0,d2x1]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases nearDiv53 nuq2 with d4x0|⟨d4x0,d4x1⟩
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,hk,lmu2,y2,y,d0x0,d1x0,d2x0,d2x1,d3x0,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.q.hr,h.q.hs,h.bi,h.cz,un,ut,ue,hk,y2,y,d1x0,d2x0,d2x1,d3x0,d4x0,d4x1]
      ·have vr:=hv d3x0
       rcases nearDiv53 nuq2 with d4x0|⟨d4x0,d4x1⟩
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,hk,lmu2,y2,y,d0x0,d1x0,d2x0,d2x1,d3x0,d3x5,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,hk,y2,y,d1x0,d2x0,d2x1,d3x0,d3x5,vr,d4x0,d4x1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,ue,cm,hk,rv,lmu2,y2,y,d0x0,d1x0,d2x1]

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
    linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,hg,la,hw,high.eq,wax0,wax1,wax2,d0x2]
   ·obtain ⟨d0x0,d0x1⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,hg,la,high.eq,wax0,wax1,d0x1]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,hg,la,high.eq,wax0,wax1,wax3,d0x3]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases splitGap53 h.q.hp (by decide) (5) with d1x0|d1x0
    ·rcases step53 i (0) with d2x0|d2x0
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.ha,h.b0,hg,la,high.eq,wax0,d1x0,d2x0]
     ·rcases step53 r (10) with d3x0|d3x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d3x0]
      ·rcases step53 k (9) with d4x0|d4x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.b0,h.so,wax0,d3x0,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.cz,un,ut,g0x0,wax2,d0x0,d0x2,d2x0,d3x0,d4x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,av,high.eq,g0x0,wax0,wax2,d0x2,d1x0,d2x0,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,un,ut,high.eq,g0x0,wax0,wax2,d0x2,d1x0,d2x0,d3x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,d3x1,d4x0]
       ·rcases step53 r (12) with d5x0|d5x0
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.b0,h.so,hg,ie,high.eq,wax0,d1x0,d3x1,d5x0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,g0x0,wax0,wax2,d0x2,d2x0,d5x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,high.eq,g0x0,wax0,wax2,d0x2,d1x0,d2x0,d3x2]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,ie,high.eq,g0x0,wax0,wax2,d0x2,d1x0,d2x0,d2x1,d2x5]
   ·obtain ⟨d0x0,d0x1,d0x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
    rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,av,lm,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d2x0]
     ·rcases step53 k (13) with d3x0|d3x0
      ·rcases step53 r (10) with d4x0|d4x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,high.eq,d2x1,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.cz,h.pay.pole.1,ut,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d2x1,d2x2,d3x0,d4x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d2x2,d3x0]
     ·rcases step53 k (13) with d3x0|d3x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,lm,high.eq,g0x0,wax0,d1x0,d2x1,d3x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d3x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.bi,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d2x1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.bi,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d2x1]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x2,d1x0,d1x1,d1x5]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨d0x0,d0x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
     linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,av,lm,high.eq,high.w2,g0x0,wax0,y7,d0x1]
    ·obtain ⟨d0x0,d0x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
     linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,av,lm,high.eq,high.w2,g0x0,wax1,ge8,d0x1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hi,h.q.ha,h.b0,h.so,h.cz,un,ut,lm,la,high.eq,high.w2,g0x0,g0x1,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hi,h.q.ha,h.b0,h.so,h.cz,un,ut,lm,la,high.eq,high.w2,g0x0,g0x1,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hi,h.q.ha,h.b0,h.so,h.cz,un,ut,lm,la,high.eq,high.w2,g0x0,g0x1,y,y2]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsEarlyJoint70

section ProofsLedger65_s4_high_01
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower

















end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem charge65_s4_high_01:MixRules62 .psi 16 ⟨100004,164626,-258036,58625,70402,-129016,-41375,4,11102,158043,0,143526,-35663,4,3129,499,610⟩ 2694:=by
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
  ·rcases compatibleZero67x0 (mix) z0x0 (by decide) with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hs,h.b0,h.cz,un,ut,yn,ezr,erz,z0x0,z0x1,z0x2,z0x3,d0x3]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hs,h.b0,un,ut,yn,ezr,erz,z0x0,z0x1,z0x2,z0x3,d0x3,d0x4]
  ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.cz,un,ut,yn,ezr,erz,z0x0,z0x1,d0x1]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,un,ut,yn,ezr,erz,z0x0,z0x1,d0x1,d0x2]
  ·obtain ⟨d0x0,d0x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
   linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hr,h.b0,h.cz,un,ut,yn,ezr,erz,z0x0,z0x1,d0x1]
  ·obtain ⟨d0x0,d0x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
   linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hr,h.b0,h.cz,un,ut,yn,ezr,erz,z0x0,z0x1,d0x1]
  ·rcases compatibleZero67x4 (mix) z0x0 (by decide) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases splitGap53 h.q.hp (by decide) (1) with d1x0|d1x0
    ·exfalso;linarith only[h.q.hv.1,ez,kwz,z0x0,d1x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,un,ut,yn,ez,kz,z0x0,z0x1,d0x1,d0x2,d1x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,un,ut,yn,ez,kz,kwz,z0x0,z0x1,d0x1,d0x2]
   ·rcases splitGap53 h.q.hp (by decide) (3) with d1x0|d1x0
    ·exfalso;linarith only[h.q.hv.1,ez,kwz,d0x0,d1x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.b0,h.so,h.cz,un,ut,yn,ez,kz,z0x1,d0x0,d0x1,d1x0]

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases compatibleFar67x0 (costs53 mix hp) z0x0 (by decide) with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hK,h.b0,h.so,h.cz,un,ut,uv,yn,cm,hg,ie,z0x1,d0x1,d1x0]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.ha,h.b0,h.so,h.cz,un,ut,av,yn,cm,hg,ie,z0x0,z0x1,d0x1,d1x0]
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.b0,h.so,h.cz,un,ut,uv,yn,cm,hg,ie,z0x0,z0x1,d0x2,d1x0]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.ha,h.b0,h.so,h.cz,un,ut,av,yn,cm,hg,ie,z0x0,z0x1,d0x2,d1x0]
  ·rcases h.far1 hg more z0x0 with d0x0|d0x0
   ·obtain ⟨d1x0,d1x1,d1x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
    rcases hf with d2x0|d2x0
    ·linarith only[h.q.hL,h.q.he.2,h.b0,h.so,h.cz,un,ut,uv,yn,cm,hg,ie,z0x0,z0x1,d0x0,d1x2,d2x0]
    ·linarith only[h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,un,ut,av,yn,cm,hg,ie,z0x0,z0x1,d0x0,d1x2,d2x0]
   ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
     linarith only[h.q.hL,h.q.hX,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,yn,ie,gr,z0x0,z0x1,d0x0,d1x1,d2x2]
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
     linarith only[h.q.hL,h.q.hX,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,yn,ie,gr,z0x0,z0x1,d1x0,d1x1,d2x2]
    ·rcases hf with d2x0|d2x0
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      linarith only[h.q.hL,h.q.hX,h.q.he.2,h.b0,h.so,h.cz,un,ut,uv,yn,ie,z0x0,z0x1,d1x0,d1x1,d2x0,d3x2]
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.ha,h.b0,h.so,h.cz,un,ut,av,yn,ie,z0x0,z0x1,d1x0,d1x1,d2x0,d3x2]
  ·rcases compatibleFar67x2 (costs53 mix hp) z0x0 (by decide) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.q.hX,h.q.he.2,h.b0,h.so,h.cz,un,ut,uv,yn,cm,hg,ie,z0x2,d0x0,d0x1,d0x2,d1x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·linarith only[h.q.hX,h.q.he.1,h.q.hi,h.b0,h.cz,un,ut,yn,cm,hg,ef,gr,z0x0,z0x2,d0x1,d0x2,d2x0]
     ·rcases step53 r (17) with d3x0|d3x0
      ·exfalso;linarith only[hg,d0x0,d1x0,d2x1,d2x3,d3x0]
      ·linarith only[h.q.hX,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,yn,cm,ie,z0x2,d0x0,d0x1,d0x2,d1x0,d2x0,d2x1,d2x5,d3x0]
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.b0,h.so,h.cz,un,ut,uv,yn,cm,hg,ie,z0x1,z0x2,d0x1,d1x0]
    ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.b0,h.cz,un,ut,uv,av,yn,cm,ie,her,hw,z0x2,d0x0,d0x1,d1x0]
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x3 (costs53 mix hp) z0x0 (by decide)
   linarith only[h.q.hL,h.q.hX,h.q.hi,h.b0,h.cz,un,ut,uv,yn,cm,ie,gr,her,hw,z0x0,z0x2,d0x1]
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x4 (costs53 mix hp) z0x0 (by decide)
   linarith only[h.q.hL,h.q.hX,h.q.hi,h.b0,h.cz,un,ut,uv,yn,cm,ie,gr,her,hw,z0x0,z0x1,d0x1]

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
   obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=sharedNear67 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
   have nu2:=nu
   have lmu2:=lmu
   have xmu2:=xmu
   have nuq2:=nuq
   rcases alignedNearPsi67 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wax0,wax1⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2⟩,eqn2⟩
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      linarith only[h.q.hc,h.q.he.2,h.q.ha,h.b0,h.so,h.cz,un,ut,av,yn,hg,ie,hs,hL,hX,wax1,d0x0,d2x0,d2x1]
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      linarith only[h.q.hc,h.q.he.2,h.b0,h.so,h.cz,un,ut,uv,yn,hg,ie,hs,hL,hX,wax0,wax1,d1x0,d2x1]
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      linarith only[h.q.hc,h.q.he.2,h.b0,h.so,h.cz,un,ut,uv,yn,hg,ie,hs,hL,hX,wax1,d0x0,d2x0,d2x1]
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      linarith only[h.q.hc,h.q.he.2,h.b0,h.so,h.cz,un,ut,uv,yn,hg,ie,hs,hL,hX,wax1,d0x0,d2x0,d2x1]
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      linarith only[h.q.hc,h.q.he.2,h.q.ha,h.b0,h.so,h.cz,un,ut,av,yn,hg,ie,hs,wax1,wax2,wax3,d0x0,d2x0,d2x3]
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      linarith only[h.q.hc,h.q.he.2,h.b0,h.so,h.cz,un,ut,uv,yn,hg,ie,hs,wax0,wax1,wax2,wax3,d1x0,d2x3]
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      linarith only[h.q.hc,h.q.he.2,h.b0,h.so,h.cz,un,ut,uv,yn,hg,ie,hs,wax1,wax2,wax3,d0x0,d2x0,d2x3]
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      linarith only[h.q.hc,h.q.he.2,h.b0,h.so,h.cz,un,ut,uv,yn,hg,ie,hs,wax1,wax2,wax3,d0x0,d2x0,d2x3]
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      linarith only[h.q.hc,h.q.he.2,h.q.ha,h.b0,h.so,h.cz,un,ut,av,yn,hg,ie,hs,wax1,wax2,wax3,d0x0,d2x0,d2x3]
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      linarith only[h.q.hc,h.q.he.2,h.q.ha,h.b0,h.so,h.cz,un,ut,av,yn,hg,ie,hs,wax1,wax2,wax3,d0x0,d2x0,d2x3]
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      linarith only[h.q.hc,h.q.he.2,h.q.ha,h.b0,h.so,h.cz,un,ut,av,yn,hg,ie,hs,wax0,wax1,wax2,wax3,d1x0,d2x3]
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      linarith only[h.q.hc,h.q.he.2,h.b0,h.so,h.cz,un,ut,uv,yn,hg,ie,hs,wax1,wax2,wax3,d0x0,d2x0,d2x3]
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      linarith only[h.q.hc,h.q.hi,h.q.ha,h.q.hs,h.b0,h.so,h.cz,un,ut,yn,ie,hs,rv,lmu2,xmu2,g0x0,wax2,d0x0,d2x2]
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      linarith only[h.q.hc,h.q.hi,h.q.ha,h.q.hs,h.b0,h.so,h.cz,un,ut,yn,ie,hs,rv,lmu2,xmu2,g0x0,wax2,d0x0,d2x2]
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      linarith only[h.q.hc,h.q.hi,h.q.ha,h.q.hs,h.b0,h.so,h.cz,un,ut,yn,ie,hs,rv,lmu,xmu,g0x0,wax2,d1x0,d2x2]
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      linarith only[h.q.hc,h.q.hi,h.q.hs,h.b0,h.so,h.cz,un,ut,yn,ie,hs,rv,g0x0,wax0,wax1,wax2,d2x2]
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·linarith only[h.q.hv.2,h.q.ha,h.b0,h.so,h.cz,un,ut,av,yn,cm,ie,hs,hL,hX,lmu2,g0x0,y2,y,d0x0,d1x0]
    ·linarith only[h.q.hv.2,h.b0,h.so,h.cz,un,ut,uv,av,yn,cm,ie,hs,lmu2,xmu2,xmu,g0x0,y2,y,d0x0,d1x0]
   ·rcases nu with d1x0|d1x0
    ·linarith only[h.q.hv.2,h.b0,h.so,h.cz,un,ut,uv,av,yn,cm,ie,hs,rv,lmu,xmu,g0x0,y2,y,d0x0,d1x0]
    ·linarith only[h.q.hi,h.b0,h.so,h.cz,un,ut,uv,yn,cm,ie,hs,rv,lmu2,xmu2,g0x0,y2,y,d0x0,d1x0]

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
   ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    rcases step53 r (15) with d1x0|d1x0
    ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d1x0]
    ·linarith only[h.q.hc,h.q.hX,h.q.hv.2,h.b0,h.so,h.cz,un,ut,yn,ie,hw,g0x0,wax0,wax1,wax2,d0x2,d1x0]
   ·obtain ⟨d0x0,d0x1⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    rcases splitGap53 h.q.hp (by decide) (6) with d1x0|d1x0
    ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d1x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 k (8) with d3x0|d3x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.b0,h.so,h.cz,un,ut,ay,ie,high.eq,g0x0,wax0,wax1,d0x1,d1x0,d3x0]
      ·rcases step53 r (14) with d4x0|d4x0
       ·exfalso;linarith only[h.q.ha,hg,high.eq,wax0,d3x0,d4x0]
       ·rcases splitGap53 h.q.hp (by decide) (7) with d5x0|d5x0
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.b0,h.cz,un,ut,yn,g0x0,wax0,wax1,d0x1,d2x0,d3x0,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,un,ut,ay,high.eq,g0x0,wax0,wax1,d0x1,d2x0,d5x0]
     ·rcases splitGap53 h.q.hp (by decide) (7) with d3x0|d3x0
      ·exfalso;linarith only[h.q.he.2,hg,high.eq,wax0,d2x1,d2x3,d3x0]
      ·exfalso;linarith only[h.q.hi,ie,hw,high.eq,g0x0,d2x0,d2x1,d3x0]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    rcases splitGap53 h.q.hp (by decide) (5) with d1x0|d1x0
    ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d1x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 r (12) with d3x0|d3x0
      ·exfalso;linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,ie,high.eq,wax0,d1x0,d3x0]
      ·rcases splitGap53 h.q.hp (by decide) (6) with d4x0|d4x0
       ·linarith only[h.q.hc,h.b0,h.so,h.cz,un,ut,yn,la,high.eq,g0x0,wax0,wax1,wax2,wax3,d0x3,d2x0,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,un,ut,ay,high.eq,g0x0,wax0,wax1,wax2,wax3,d0x3,d2x0,d4x0]
     ·rcases splitGap53 h.q.hp (by decide) (6) with d3x0|d3x0
      ·exfalso;linarith only[h.q.he.2,hg,high.eq,wax0,d2x1,d2x3,d3x0]
      ·linarith only[h.q.hc,h.q.hi,h.b0,h.cz,h.pay.pole.1,yn,ie,high.eq,g0x0,wax0,wax1,wax2,wax3,d0x3,d2x0,d2x1,d2x5,d3x0]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases step53 r (10) with d1x0|d1x0
    ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d1x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (5) with d3x0|d3x0
      ·rcases step53 w (21) with d4x0|d4x0
       ·rcases step53 i (0) with d5x0|d5x0
        ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.ha,h.b0,hg,la,high.eq,wax0,d3x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.b0,h.cz,un,ut,yn,g0x0,wax1,wax2,d0x0,d0x2,d1x0,d2x0,d3x0,d4x0,d5x0]
       ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,wax0,d3x0,d4x0]
      ·rcases step53 k (10) with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,un,ut,ay,ie,high.eq,g0x0,wax0,wax1,wax2,d0x2,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.cz,un,ut,yn,g0x0,wax0,wax1,wax2,d0x2,d2x0,d3x0,d4x0]
     ·rcases step53 r (12) with d3x0|d3x0
      ·exfalso;linarith only[hg,high.eq,wax0,d2x1,d2x3,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.cz,h.pay.pole.1,yn,ie,high.eq,g0x0,wax0,wax1,wax2,d0x2,d2x0,d2x1,d2x5,d3x0]
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.b0,h.cz,av,yn,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x0,d1x2,d2x0]
     ·rcases splitGap53 h.q.hp (by decide) (5) with d3x0|d3x0
      ·rcases step53 r (10) with d4x0|d4x0
       ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,high.eq,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hX,h.q.ha,h.b0,h.cz,h.pay.pole.1,ut,yn,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x2,d2x2,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pole.1,ut,ay,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x2,d2x1,d3x0]
     ·rcases step53 k (13) with d3x0|d3x0
      ·exfalso;linarith only[h.q.he.2,lm,high.eq,g0x0,wax0,d0x0,d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.q.ha,h.b0,h.cz,h.pay.pole.1,ut,yn,hg,high.eq,wax0,wax1,wax2,d0x0,d1x2,d2x2,d3x0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
      ·exfalso;linarith only[h.q.hv.1,ay,ie,lm,high.eq,d2x1,d3x0]
      ·rcases step53 p (71) with d4x0|d4x0
       ·rcases step53 w (22) with d5x0|d5x0
        ·exfalso;linarith only[h.q.he.1,h.q.hv.1,ya,hg,ie,high.eq,wax0,d2x3,d3x0,d4x0,d5x0]
        ·rcases step53 r (12) with d6x0|d6x0
         ·rcases step53 e (0) with d7x0|d7x0
          ·exfalso;linarith only[h.q.hv.1,ie,lm,high.eq,g0x0,d5x0,d6x0,d7x0]
          ·rcases splitGap53 h.q.hp (by decide) (5) with d8x0|d8x0
           ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,ya,lm,high.eq,d3x0,d5x0,d8x0]
           ·exfalso;linarith only[d6x0,d7x0,d8x0]
         ·rcases splitGap53 h.q.hp (by decide) (6) with d7x0|d7x0
          ·linarith only[h.q.hc,h.q.hX,h.b0,h.cz,h.pay.pole.1,ut,ay,high.eq,high.w5,g0x0,wax0,wax1,wax2,d0x0,d1x2,d2x2,d6x0,d7x0]
          ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pole.1,ut,ay,high.eq,high.w5,g0x0,wax0,wax1,wax2,d0x0,d1x2,d7x0]
       ·rcases step53 r (11) with d5x0|d5x0
        ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,ya,hg,ie,lm,d3x0,d5x0]
        ·rcases step53 k (13) with d6x0|d6x0
         ·rcases step53 e (0) with d7x0|d7x0
          ·exfalso;linarith only[h.q.hv.1,ie,lm,high.eq,g0x0,wax0,d6x0,d7x0]
          ·rcases splitGap53 h.q.hp (by decide) (5) with d8x0|d8x0
           ·exfalso;linarith only[h.q.he.2,d5x0,d8x0]
           ·linarith only[h.q.hc,h.q.hX,h.b0,h.cz,h.pay.pole.1,ut,ay,high.eq,high.w5,g0x0,wax0,wax1,wax2,d0x0,d1x2,d2x2,d7x0,d8x0]
         ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pole.1,ut,ay,hg,high.eq,wax0,wax1,wax2,d0x0,d1x2,d2x1,d6x0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
      ·exfalso;linarith only[h.q.hv.1,ay,ie,lm,high.eq,d2x1,d3x0]
      ·rcases step53 p (71) with d4x0|d4x0
       ·rcases step53 w (22) with d5x0|d5x0
        ·exfalso;linarith only[h.q.he.1,h.q.hv.1,ya,hg,ie,high.eq,wax0,d2x3,d3x0,d4x0,d5x0]
        ·rcases step53 r (12) with d6x0|d6x0
         ·rcases step53 e (0) with d7x0|d7x0
          ·exfalso;linarith only[h.q.hv.1,ie,lm,high.eq,g0x0,d5x0,d6x0,d7x0]
          ·rcases splitGap53 h.q.hp (by decide) (5) with d8x0|d8x0
           ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,ya,lm,high.eq,d3x0,d5x0,d8x0]
           ·exfalso;linarith only[d6x0,d7x0,d8x0]
         ·rcases splitGap53 h.q.hp (by decide) (6) with d7x0|d7x0
          ·linarith only[h.q.hc,h.q.hX,h.b0,h.cz,h.pay.pole.1,ut,ay,high.eq,high.w5,g0x0,wax0,wax1,wax2,d0x0,d1x2,d2x2,d6x0,d7x0]
          ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pole.1,ut,ay,high.eq,high.w5,g0x0,wax0,wax1,wax2,d0x0,d1x2,d7x0]
       ·rcases step53 r (11) with d5x0|d5x0
        ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,ya,hg,ie,lm,d3x0,d5x0]
        ·rcases step53 k (13) with d6x0|d6x0
         ·rcases step53 e (0) with d7x0|d7x0
          ·exfalso;linarith only[h.q.hv.1,ie,lm,high.eq,g0x0,wax0,d6x0,d7x0]
          ·rcases splitGap53 h.q.hp (by decide) (5) with d8x0|d8x0
           ·exfalso;linarith only[h.q.he.2,d5x0,d8x0]
           ·linarith only[h.q.hc,h.q.hX,h.b0,h.cz,h.pay.pole.1,ut,ay,high.eq,high.w5,g0x0,wax0,wax1,wax2,d0x0,d1x2,d2x2,d7x0,d8x0]
         ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pole.1,ut,ay,hg,high.eq,wax0,wax1,wax2,d0x0,d1x2,d2x1,d6x0]
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·exfalso;linarith only[d0x4,d2x0]
     ·rcases splitGap53 h.q.hp (by decide) (5) with d3x0|d3x0
      ·exfalso;linarith only[h.q.he.2,h.q.hv.2,hg,high.eq,high.w2,d0x0,d0x1,d3x0]
      ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.b0,h.cz,h.pay.pole.1,yn,ie,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x5,d1x2,d3x0]
     ·exfalso;linarith only[h.q.he.2,h.q.hi,high.w2,d0x0,d0x1,d2x2]
     ·exfalso;linarith only[ie,high.w2,d0x0,d0x1,d2x1]
     ·exfalso;linarith only[ie,high.w2,d0x0,d0x1,d2x1]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.b0,h.cz,av,yn,ie,lm,high.eq,high.w2,g0x0,wax0,y7,d0x0,d1x1,d2x0]
      ·rcases splitGap53 h.q.hp (by decide) (5) with d3x0|d3x0
       ·rcases step53 r (10) with d4x0|d4x0
        ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,high.eq,d2x1,d4x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.ha,h.b0,h.cz,h.pay.pole.1,ut,yn,high.eq,g0x0,wax0,y7,d0x0,d1x1,d2x2,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pole.1,ut,ay,high.eq,g0x0,wax0,y7,d0x0,d1x1,d2x1,d3x0]
      ·rcases step53 k (17) with d3x0|d3x0
       ·exfalso;linarith only[h.q.he.2,lm,high.eq,g0x0,wax0,d0x0,d2x1,d3x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.ha,h.b0,h.cz,h.pay.pole.1,ut,yn,hg,high.eq,eq7,y7,d0x0,d1x1,d2x2,d3x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
       ·exfalso;linarith only[h.q.hv.1,ay,ie,lm,high.eq,d2x1,d3x0]
       ·rcases step53 p (231) with d4x0|d4x0
        ·rcases step53 w (22) with d5x0|d5x0
         ·exfalso;linarith only[h.q.he.1,h.q.hv.1,ya,hg,ie,high.eq,wax0,d2x3,d3x0,d4x0,d5x0]
         ·rcases step53 r (12) with d6x0|d6x0
          ·rcases step53 e (0) with d7x0|d7x0
           ·exfalso;linarith only[h.q.hv.1,ie,lm,high.eq,g0x0,d5x0,d6x0,d7x0]
           ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.b0,h.cz,h.pay.pole.1,ut,lm,high.eq,g0x0,wax0,y7,d0x0,d1x1,d3x0,d5x0,d7x0]
          ·rcases splitGap53 h.q.hp (by decide) (6) with d7x0|d7x0
           ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.b0,h.cz,h.pay.pole.1,ut,ay,high.eq,high.w5,g0x0,wax0,y7,d0x0,d1x1,d2x2,d6x0,d7x0]
           ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pole.1,ut,ay,high.eq,high.w5,g0x0,wax0,y7,d0x0,d1x1,d7x0]
        ·rcases step53 r (11) with d5x0|d5x0
         ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,ya,hg,ie,lm,d3x0,d5x0]
         ·rcases step53 k (17) with d6x0|d6x0
          ·rcases step53 e (0) with d7x0|d7x0
           ·exfalso;linarith only[h.q.hv.1,ie,lm,high.eq,g0x0,wax0,d6x0,d7x0]
           ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.b0,h.cz,h.pay.pole.1,ut,ay,lm,high.eq,g0x0,wax0,y7,d0x0,d1x1,d2x2,d5x0,d7x0]
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pole.1,ut,ay,hg,high.eq,eq7,y7,d0x0,d1x1,d2x1,d6x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
       ·exfalso;linarith only[h.q.hv.1,ay,ie,lm,high.eq,d2x1,d3x0]
       ·rcases step53 p (231) with d4x0|d4x0
        ·rcases step53 w (22) with d5x0|d5x0
         ·exfalso;linarith only[h.q.he.1,h.q.hv.1,ya,hg,ie,high.eq,wax0,d2x3,d3x0,d4x0,d5x0]
         ·rcases step53 r (12) with d6x0|d6x0
          ·rcases step53 e (0) with d7x0|d7x0
           ·exfalso;linarith only[h.q.hv.1,ie,lm,high.eq,g0x0,d5x0,d6x0,d7x0]
           ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.b0,h.cz,h.pay.pole.1,ut,lm,high.eq,g0x0,wax0,y7,d0x0,d1x1,d3x0,d5x0,d7x0]
          ·rcases splitGap53 h.q.hp (by decide) (6) with d7x0|d7x0
           ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.b0,h.cz,h.pay.pole.1,ut,ay,high.eq,high.w5,g0x0,wax0,y7,d0x0,d1x1,d2x2,d6x0,d7x0]
           ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pole.1,ut,ay,high.eq,high.w5,g0x0,wax0,y7,d0x0,d1x1,d7x0]
        ·rcases step53 r (11) with d5x0|d5x0
         ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,ya,hg,ie,lm,d3x0,d5x0]
         ·rcases step53 k (17) with d6x0|d6x0
          ·rcases step53 e (0) with d7x0|d7x0
           ·exfalso;linarith only[h.q.hv.1,ie,lm,high.eq,g0x0,wax0,d6x0,d7x0]
           ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.b0,h.cz,h.pay.pole.1,ut,ay,lm,high.eq,g0x0,wax0,y7,d0x0,d1x1,d2x2,d5x0,d7x0]
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pole.1,ut,ay,hg,high.eq,eq7,y7,d0x0,d1x1,d2x1,d6x0]
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·exfalso;linarith only[d0x4,d2x0]
      ·rcases splitGap53 h.q.hp (by decide) (5) with d3x0|d3x0
       ·exfalso;linarith only[h.q.he.2,h.q.hv.2,hg,high.eq,high.w2,d0x0,d0x1,d3x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.b0,h.cz,h.pay.pole.1,yn,ie,high.eq,g0x0,wax0,y7,d0x0,d0x1,d0x5,d1x1,d3x0]
      ·exfalso;linarith only[h.q.he.2,h.q.hi,high.w2,d0x0,d0x1,d2x2]
      ·exfalso;linarith only[ie,high.w2,d0x0,d0x1,d2x1]
      ·exfalso;linarith only[ie,high.w2,d0x0,d0x1,d2x1]
    ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.cz,un,ut,yn,lm,high.eq,high.w2,g0x0,wax1,ge8,d0x0,d1x1]
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.b0,h.cz,h.pay.pole.1,yn,ie,high.eq,high.w2,g0x0,wax1,ge8,d0x0,d0x1,d0x5,d1x1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[h.q.hL,h.q.hX,h.q.hi,h.b0,h.so,h.cz,un,ut,yn,ie,lm,la,high.eq,high.w2,g0x0,g0x1,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,un,ut,yn,ie,la,high.eq,g0x0,g0x1,y,y2,d0x0]
   ·linarith only[h.q.hi,h.b0,h.so,h.cz,un,ut,yn,ie,lm,la,high.w2,g0x0,g0x1,y,y2,d0x0,d0x1,d0x2]
   ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.b0,h.cz,un,ut,uv,ay,ie,high.eq,high.w2,high.w5,g0x0,g0x1,y,y2,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[h.q.hL,h.q.hX,h.q.hi,h.b0,h.so,h.cz,un,ut,av,yn,cm,ie,lm,high.eq,high.w2,g0x1,y,y2]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLedger65_s4_high_01
