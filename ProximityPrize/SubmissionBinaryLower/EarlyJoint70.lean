import ProximityPrize.SubmissionBinaryLower.CompatibleRows67
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.FarkasCore
set_option linter.all false
set_option Elab.async false
section ProofsEarlyJoint70
set_option linter.all false
set_option Elab.async false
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
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def Bfr0:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 100004 (.sub (.v 0) (.v 1))) (.mul 164626 (.v 1))) (.mul (-258036) (.v 2))) (.mul 58625 (.v 3))) (.mul 70402 (.sub (.v 4) (.v 5)))) (.mul (-129016) (.v 6))) (.mul (-41375) (.sub (.v 7) (.v 5)))) (.mul 4 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 11102 (.v 11))) (.mul 143526 (.v 10))) (.mul 4 (.v 12))) (.mul 3129 (.v 13))) (.mul 499 (.v 14))) (.mul 610 (.v 15))) (.mul 2694 (.v 16))) (.k 0)
private noncomputable def Bfr1:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def Bfr2:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def Bfr3:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def Bfr4:FQ.R:=.le (.sub (.sub (.mul 2 (.v 7)) (.v 4)) (.mul 6 (.v 0))) (.mul 4 (.v 3))
private noncomputable def Bfr5:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def Bfr6:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def Bfr7:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def Bfr8:FQ.R:=.le (.mul 2 (.v 5)) (.v 10)
private noncomputable def Bfr9:FQ.R:=.le (.k 0) (.sub (.v 8) (.v 9))
private noncomputable def Bfr10:FQ.R:=.le (.add (.add (.v 6) (.mul 2 (.v 2))) (.mul 2 (.v 5))) (.v 4)
private noncomputable def Bfr11:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def Bfr12:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def Bfr13:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def Bfr14:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def Bfr15:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def Bfr16:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def Bfr17:FQ.R:=.le (.k 16) (.v 12)
private noncomputable def Bfr18:FQ.R:=.le (.mul 0 (.k 16)) (.v 16)





private noncomputable def Bfr24:FQ.R:=.le (.neg (.k 16)) (.v 13)
private noncomputable def Bfr25:FQ.R:=.le (.mul (-2) (.k 16)) (.v 14)
private noncomputable def Bfr26:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def Bfr27:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 16)
private noncomputable def Bfr28:FQ.R:=.le (.mul (-4) (.k 16)) (.v 15)
private noncomputable def Bfr29:FQ.R:=.le (.mul (-3) (.k 16)) (.v 16)
private noncomputable def Bfr30:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul 2 (.k 16))
private noncomputable def Bfr31:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def Bfr32:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 2 (.k 16))
private noncomputable def Bfr33:FQ.R:=.le (.mul (-8) (.k 16)) (.v 15)
private noncomputable def Bfr34:FQ.R:=.le (.mul (-6) (.k 16)) (.v 16)

private noncomputable def Bfr36:FQ.R:=.le (.mul 3 (.k 16)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def Bfr37:FQ.R:=.le (.mul (-12) (.k 16)) (.v 15)

private noncomputable def Bfr39:FQ.R:=.le (.add (.add (.v 4) (.v 0)) (.v 1)) (.k 1)
private noncomputable def Bfr40:FQ.R:=.le (.k 0) (.add (.add (.v 2) (.v 5)) (.v 0))
private noncomputable def Bfr41:FQ.R:=.le (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.neg (.k 16))
private noncomputable def Bfr42:FQ.R:=.le (.sub (.v 3) (.v 4)) (.mul 2 (.k 1))
private noncomputable def Bfr43:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def Bfr44:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def Bfr45:FQ.R:=.le (.mul 2 (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def Bfr46:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 16))
private noncomputable def Bfr47:FQ.R:=.le (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 15)
private noncomputable def Bfr48:FQ.R:=.le (.neg (.k 16)) (.v 14)
private noncomputable def Bfr49:FQ.R:=.le (.mul (-2) (.k 16)) (.v 16)
private noncomputable def Bfr50:FQ.R:=.le (.mul 2 (.add (.k 1) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr51:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def Bfr52:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def Bfr53:FQ.R:=.le (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.mul (-2) (.k 16))
private noncomputable def Bfr54:FQ.R:=.le (.sub (.v 3) (.v 4)) (.mul 2 (.k 3))
private noncomputable def Bfr55:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 16))
private noncomputable def Bfr56:FQ.R:=.le (.add (.mul (-6) (.k 16)) (.mul 1 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 16)
private noncomputable def Bfr57:FQ.R:=.le (.mul 2 (.add (.k 3) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr58:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 100004 (.sub (.v 0) (.v 1))) (.mul 164626 (.v 1))) (.mul (-258036) (.v 2))) (.mul 58625 (.v 3))) (.mul 70402 (.sub (.v 4) (.v 5)))) (.mul (-129016) (.v 6))) (.mul (-41375) (.sub (.v 7) (.v 5)))) (.mul 4 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 11102 (.v 11))) (.mul 158043 (.v 6))) (.mul 143526 (.v 10))) (.mul (-35663) (.v 17))) (.mul 4 (.v 12))) (.mul 3129 (.v 13))) (.mul 499 (.v 14))) (.mul 610 (.v 15))) (.mul 2694 (.v 16))) (.k 0)
private noncomputable def Bfr59:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def Bfr60:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def Bfr61:FQ.R:=.le (.sub (.v 17) (.k 16)) (.v 11)
private noncomputable def Bfr62:FQ.R:=.le (.k 16) (.v 17)
private noncomputable def Bfr63:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def Bfr64:FQ.R:=.le (.add (.mul (-12) (.k 16)) (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def Bfr65:FQ.R:=.le (.sub (.mul 2 (.v 17)) (.v 0)) (.v 4)
private noncomputable def Bfr66:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def Bfr67:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 8)
private noncomputable def Bfr68:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def Bfr69:FQ.R:=.le (.add (.mul 2 (.v 17)) (.v 8)) (.add (.v 7) (.v 4))

private noncomputable def Bfr71:FQ.R:=.le (.mul 2 (.k 16)) (.v 0)
private noncomputable def Bfr72:FQ.R:=.eq (.v 0) (.k 16)
private noncomputable def Bfr73:FQ.R:=.le (.v 17) (.v 4)
private noncomputable def Bfr74:FQ.R:=.le (.mul 2 (.k 16)) (.v 17)
private noncomputable def Bfr75:FQ.R:=.eq (.v 11) (.v 17)
private noncomputable def Bfr76:FQ.R:=.eq (.v 17) (.mul 3 (.k 16))
private noncomputable def Bfr77:FQ.R:=.le (.mul 2 (.v 17)) (.mul 3 (.v 11))
private noncomputable def Bfr78:FQ.R:=.le (.mul 4 (.k 16)) (.v 17)
private noncomputable def Bfr79:FQ.R:=.le (.mul 4 (.k 16)) (.v 11)

private noncomputable def Bfr81:FQ.R:=.le (.sub (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul 15 (.k 16))) (.v 15)
private noncomputable def Bfr82:FQ.R:=.le (.v 6) (.sub (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 4 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 4)) (.v 7))
private noncomputable def Bfr83:FQ.R:=.le (.mul 2 (.k 16)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def Bfr84:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def Bfr85:FQ.R:=.le (.k 16) (.v 4)
private noncomputable def Bfr86:FQ.R:=.le (.add (.mul 2 (.v 4)) (.v 3)) (.add (.v 2) (.v 1))
private noncomputable def Bfr87:FQ.R:=.eq (.v 3) (.k 1)
private noncomputable def Bfr88:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 0)) (.v 2))
private noncomputable def Bfr89:FQ.R:=.le (.v 1) (.k 17)
private noncomputable def Bfr90:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def Bfr91:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def Bfr92:FQ.R:=.eq (.v 8) (.k 1)
private noncomputable def Bfr93:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def Bfr94:FQ.R:=.le (.add (.k 17) (.k 1)) (.v 4)
private noncomputable def Bfr95:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 4 (.k 16))
private noncomputable def Bfr96:FQ.R:=.le (.add (.k 16) (.v 6)) (.v 4)
private noncomputable def Bfr97:FQ.R:=.le (.v 7) (.v 4)

private noncomputable def Bfr99:FQ.R:=.le (.mul 5 (.k 16)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))

private noncomputable def Bfr101:FQ.R:=.le (.mul 7 (.k 16)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def Bfr102:FQ.R:=.le (.mul 3 (.v 7)) (.sub (.add (.mul 2 (.v 4)) (.mul 3 (.v 0))) (.mul 4 (.v 2)))
private noncomputable def Bfr103:FQ.R:=.le (.mul (-5) (.k 16)) (.v 15)
private noncomputable def Bfr104:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 8) (.mul 2 (.v 17))) (.v 7)) (.v 4))) (.v 18)
private noncomputable def Bfr105:FQ.R:=.le (.v 18) (.k 16)
private noncomputable def Bfr106:FQ.R:=.le (.mul (-4) (.k 16)) (.v 16)
private noncomputable def Bfr107:FQ.R:=.le (.mul 2 (.k 16)) (.v 13)
private noncomputable def Bfr108:FQ.R:=.le (.k 16) (.v 14)
private noncomputable def Bfr109:FQ.R:=.le (.mul 4 (.k 16)) (.v 13)
private noncomputable def Bfr110:FQ.R:=.le (.mul 3 (.k 16)) (.v 14)
private noncomputable def Bfr111:FQ.R:=.le (.mul 6 (.k 16)) (.v 16)
private noncomputable def Bfr112:FQ.R:=.le (.sub (.mul 4 (.v 17)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 18)
private noncomputable def Bfr113:FQ.R:=.le (.mul 2 (.k 16)) (.v 15)
private noncomputable def Bfr114:FQ.R:=.le (.v 18) (.mul 2 (.k 16))
private noncomputable def Bfr115:FQ.R:=.le (.mul 9 (.k 16)) (.v 15)
private noncomputable def Bfr116:FQ.R:=.le (.v 18) (.mul 3 (.k 16))
private noncomputable def Bfr117:FQ.R:=.le (.sub (.v 18) (.k 16)) (.v 13)
private noncomputable def Bfr118:FQ.R:=.le (.sub (.v 18) (.mul 2 (.k 16))) (.v 14)

private noncomputable def Bfr120:FQ.R:=.le (.sub (.mul 4 (.v 17)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 19)
private noncomputable def Bfr121:FQ.R:=.le (.mul 2 (.v 2)) (.v 4)
private noncomputable def Bfr122:FQ.R:=.eq (.v 17) (.k 16)
private noncomputable def Bfr123:FQ.R:=.le (.sub (.v 19) (.k 16)) (.v 13)
private noncomputable def Bfr124:FQ.R:=.le (.sub (.v 19) (.mul 2 (.k 16))) (.v 14)
private noncomputable def Bfr125:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 8) (.mul 2 (.v 17))) (.v 7)) (.v 4))) (.v 19)
private noncomputable def Bfr126:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def Bfr127:FQ.R:=.le (.add (.mul (-2) (.k 16)) (.mul 2 (.v 18))) (.v 16)
private noncomputable def Bfr128:FQ.R:=.le (.add (.mul (-3) (.k 16)) (.mul 3 (.v 19))) (.v 15)
private noncomputable def Bfr129:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 5))
private noncomputable def Bfr130:FQ.R:=.le (.k 16) (.v 7)
private noncomputable def Bfr131:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 5)
private noncomputable def Bfr132:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 7)) (.v 6)) (.v 4))
private noncomputable def Bfr133:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 0 (.k 16))
private noncomputable def Bfr134:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 1 (.k 16))


private noncomputable def Bfr137:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 2 (.k 16))
private noncomputable def Bfr138:FQ.R:=.le (.v 4) (.k 15)
private noncomputable def Bfr139:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def Bfr140:FQ.R:=.le (.mul (-9) (.k 16)) (.v 15)
private noncomputable def Bfr141:FQ.R:=.le (.add (.k 15) (.k 1)) (.v 4)
private noncomputable def Bfr142:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul 3 (.k 16))

private noncomputable def Bfr144:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul 5 (.k 16))

private noncomputable def Bfr146:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def Bfr147:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def Bfr148:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 6))
private noncomputable def Bfr149:FQ.R:=.le (.k 16) (.v 8)
private noncomputable def Bfr150:FQ.R:=.eq (.v 6) (.sub (.add (.mul 2 (.v 8)) (.v 7)) (.v 4))
private noncomputable def Bfr151:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 3 (.k 16))
private noncomputable def Bfr152:FQ.R:=.le (.sub (.v 4) (.v 5)) (.mul 2 (.k 6))
private noncomputable def Bfr153:FQ.R:=.le (.v 8) (.add (.k 1) (.sub (.v 8) (.v 9)))
private noncomputable def Bfr154:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 17)) (.v 8)) (.v 4))
private noncomputable def Bfr155:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 3 (.k 16))
private noncomputable def Bfr156:FQ.R:=.le (.mul (-6) (.k 16)) (.v 15)
private noncomputable def Bfr157:FQ.R:=.le (.mul 2 (.add (.k 6) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr158:FQ.R:=.le (.v 3) (.k 8)
private noncomputable def Bfr159:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def Bfr160:FQ.R:=.eq (.v 2) (.sub (.add (.mul 2 (.v 4)) (.v 3)) (.v 1))
private noncomputable def Bfr161:FQ.R:=.le (.add (.k 8) (.k 1)) (.v 0)
private noncomputable def Bfr162:FQ.R:=.le (.v 1) (.k 14)
private noncomputable def Bfr163:FQ.R:=.le (.add (.k 8) (.k 1)) (.v 3)
private noncomputable def Bfr164:FQ.R:=.le (.add (.k 14) (.k 1)) (.v 4)
private noncomputable def Bfr165:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 7))
private noncomputable def Bfr166:FQ.R:=.le (.mul 2 (.add (.k 7) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr167:FQ.R:=.le (.v 2) (.k 1)
private noncomputable def Bfr168:FQ.R:=.le (.k 16) (.v 5)
private noncomputable def Bfr169:FQ.R:=.eq (.v 3) (.sub (.add (.mul 2 (.v 5)) (.v 4)) (.v 1))
private noncomputable def Bfr170:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 3))) (.mul 3 (.k 16))
private noncomputable def Bfr171:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def Bfr172:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 0)) (.v 3))
private noncomputable def Bfr173:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul 2 (.k 7))
private noncomputable def Bfr174:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 3)
private noncomputable def Bfr175:FQ.R:=.le (.add (.v 2) (.k 1)) (.v 4)
private noncomputable def Bfr176:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 6)) (.v 5)) (.v 2))
private noncomputable def Bfr177:FQ.R:=.eq (.v 6) (.k 16)
private noncomputable def Bfr178:FQ.R:=.eq (.v 1) (.k 1)
private noncomputable def Bfr179:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def Bfr180:FQ.R:=.le (.mul 2 (.add (.k 7) (.k 1))) (.sub (.v 2) (.v 3))
private noncomputable def Bfr181:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 4 (.k 16))
private noncomputable def Bfr182:FQ.R:=.le (.sub (.v 4) (.v 5)) (.mul 2 (.k 5))
private noncomputable def Bfr183:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 5)
private noncomputable def Bfr184:FQ.R:=.le (.mul 2 (.add (.k 5) (.k 1))) (.sub (.v 4) (.v 5))
private noncomputable def Bfr185:FQ.R:=.le (.v 4) (.k 12)
private noncomputable def Bfr186:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 8)) (.v 0))
private noncomputable def Bfr187:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 4 (.k 16))
private noncomputable def Bfr188:FQ.R:=.le (.mul (-3) (.k 16)) (.v 15)
private noncomputable def Bfr189:FQ.R:=.le (.add (.k 12) (.k 1)) (.v 4)
private noncomputable def Bfr190:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 6))
private noncomputable def Bfr191:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 3))) (.mul 4 (.k 16))
private noncomputable def Bfr192:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul 2 (.k 6))
private noncomputable def Bfr193:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 5 (.k 16))
private noncomputable def Bfr194:FQ.R:=.le (.v 4) (.k 10)
private noncomputable def Bfr195:FQ.R:=.le (.add (.v 5) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 6)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 7)) (.v 0))
private noncomputable def Bfr196:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 5 (.k 16))
private noncomputable def Bfr197:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def Bfr198:FQ.R:=.le (.mul 0 (.k 16)) (.v 15)
private noncomputable def Bfr199:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 5 (.k 16))
private noncomputable def Bfr200:FQ.R:=.le (.add (.k 10) (.k 1)) (.v 4)
private noncomputable def Bfr201:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 5))
private noncomputable def Bfr202:FQ.R:=.le (.v 7) (.k 21)
private noncomputable def Bfr203:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def Bfr204:FQ.R:=.le (.add (.k 21) (.k 1)) (.v 6)
private noncomputable def Bfr205:FQ.R:=.le (.mul 2 (.add (.k 5) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr206:FQ.R:=.le (.v 3) (.k 10)
private noncomputable def Bfr207:FQ.R:=.le (.add (.k 10) (.k 1)) (.v 3)
private noncomputable def Bfr208:FQ.R:=.le (.v 1) (.k 12)
private noncomputable def Bfr209:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 17)))) (.add (.mul 3 (.sub (.v 8) (.v 0))) (.v 6))
private noncomputable def Bfr210:FQ.R:=.le (.v 7) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def Bfr211:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 6 (.k 16))
private noncomputable def Bfr212:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def Bfr213:FQ.R:=.le (.add (.v 0) (.v 1)) (.k 1)
private noncomputable def Bfr214:FQ.R:=.le (.k 16) (.v 6)
private noncomputable def Bfr215:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 6)))) (.add (.mul 3 (.sub (.v 5) (.v 0))) (.v 3))
private noncomputable def Bfr216:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.v 3)) (.v 5))
private noncomputable def Bfr217:FQ.R:=.le (.v 2) (.k 10)
private noncomputable def Bfr218:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8))
private noncomputable def Bfr219:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 8))
private noncomputable def Bfr220:FQ.R:=.le (.v 4) (.k 1)
private noncomputable def Bfr221:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 3)) (.mul 2 (.v 7)))) (.add (.mul 3 (.sub (.v 6) (.v 0))) (.v 4))
private noncomputable def Bfr222:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 7)) (.v 6)) (.v 3))
private noncomputable def Bfr223:FQ.R:=.eq (.v 7) (.k 16)
private noncomputable def Bfr224:FQ.R:=.eq (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.mul 6 (.k 16))
private noncomputable def Bfr225:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def Bfr226:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def Bfr227:FQ.R:=.le (.v 2) (.k 13)
private noncomputable def Bfr228:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def Bfr229:FQ.R:=.le (.add (.k 13) (.k 1)) (.v 3)
private noncomputable def Bfr230:FQ.R:=.le (.v 5) (.add (.k 1) (.sub (.v 5) (.v 6)))
private noncomputable def Bfr231:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 7)))) (.add (.mul 3 (.sub (.v 5) (.v 0))) (.v 3))
private noncomputable def Bfr232:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 7)) (.v 5)) (.v 2))
private noncomputable def Bfr233:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.k 0)
private noncomputable def Bfr234:FQ.R:=.le (.sub (.v 5) (.v 6)) (.mul 2 (.k 0))
private noncomputable def Bfr235:FQ.R:=.le (.sub (.v 6) (.v 7)) (.v 6)
private noncomputable def Bfr236:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 4)
private noncomputable def Bfr237:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 8)) (.v 6)) (.v 3))
private noncomputable def Bfr238:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 5))) (.v 6)) (.v 4))) (.mul 35 (.v 4))) (.k 25)) (.mul 21 (.v 0))) (.v 9)
private noncomputable def Bfr239:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 6) (.v 7))
private noncomputable def Bfr240:FQ.R:=.le (.v 9) (.k 71)
private noncomputable def Bfr241:FQ.R:=.le (.v 5) (.k 22)
private noncomputable def Bfr242:FQ.R:=.le (.add (.k 22) (.k 1)) (.v 4)
private noncomputable def Bfr243:FQ.R:=.le (.v 2) (.k 12)
private noncomputable def Bfr244:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def Bfr245:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def Bfr246:FQ.R:=.le (.sub (.v 5) (.v 6)) (.v 5)
private noncomputable def Bfr247:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 5) (.v 6))
private noncomputable def Bfr248:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 5))
private noncomputable def Bfr249:FQ.R:=.le (.v 0) (.k 12)
private noncomputable def Bfr250:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 1)
private noncomputable def Bfr251:FQ.R:=.le (.mul 2 (.add (.k 5) (.k 1))) (.sub (.v 0) (.v 1))
private noncomputable def Bfr252:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 17)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def Bfr253:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.k 1)
private noncomputable def Bfr254:FQ.R:=.le (.sub (.v 4) (.v 5)) (.v 4)
private noncomputable def Bfr255:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 6)))) (.add (.mul 3 (.sub (.v 4) (.v 0))) (.v 3))
private noncomputable def Bfr256:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 5))
private noncomputable def Bfr257:FQ.R:=.le (.v 2) (.k 11)
private noncomputable def Bfr258:FQ.R:=.le (.v 4) (.k 0)
private noncomputable def Bfr259:FQ.R:=.le (.v 1) (.k 1)
private noncomputable def Bfr260:FQ.R:=.le (.add (.k 11) (.k 1)) (.v 0)
private noncomputable def Bfr261:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 5))
private noncomputable def Bfr262:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def Bfr263:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)) (.k 0)
private noncomputable def Bfr264:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def Bfr265:FQ.R:=.le (.v 4) (.sub (.add (.mul 2 (.v 2)) (.v 0)) (.mul 4 (.v 1)))
private noncomputable def Bfr266:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def Bfr267:FQ.R:=.le (.mul 7 (.k 16)) (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5)))
private noncomputable def Bfr268:FQ.R:=.le (.v 2) (.k 17)
private noncomputable def Bfr269:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 7 (.k 16))
private noncomputable def Bfr270:FQ.R:=.le (.add (.k 17) (.k 1)) (.v 3)
private noncomputable def Bfr271:FQ.R:=.le (.v 9) (.k 231)
private noncomputable def Bfr272:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def Bfr273:FQ.R:=.le (.add (.k 22) (.k 1)) (.v 7)
private noncomputable def Bfr274:FQ.R:=.le (.add (.k 11) (.k 1)) (.v 4)

private noncomputable def Bfr276:FQ.R:=.le (.mul 8 (.k 16)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def Bfr277:FQ.R:=.eq (.v 17) (.mul 2 (.k 16))
private noncomputable def Bfr278:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 15 (.k 16))
private noncomputable def Bfr279:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 16 (.k 16))
private noncomputable def Bfr280:FQ.R:=.le (.mul 17 (.k 16)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
@[reducible] private noncomputable def Bfrc0:List FQ.C:=[⟨[Bfr71,Bfr72],[1,1]⟩,⟨[Bfr197,Bfr264],[1,1]⟩]
private theorem Bfrk0:FQ.allOk 1 Bfrc0=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc1:List FQ.C:=[⟨[Bfr249,Bfr250,Bfr251],[1,1,1]⟩,⟨[Bfr259,Bfr260,Bfr261],[1,1,1]⟩]
private theorem Bfrk1:FQ.allOk 2 Bfrc1=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc5:List FQ.C:=[⟨[Bfr85,Bfr30,Bfr86,Bfr87,Bfr88,Bfr89],[12,1,6,(-6),2,10]⟩,⟨[Bfr159,Bfr85,Bfr160,Bfr142,Bfr161,Bfr162],[4,8,(-4),1,4,8]⟩,⟨[Bfr85,Bfr160,Bfr144,Bfr87,Bfr88,Bfr208],[12,(-6),1,(-6),2,10]⟩]
private theorem Bfrk5:FQ.allOk 5 Bfrc5=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc6:List FQ.C:=[⟨[Bfr5,Bfr39,Bfr40,Bfr41,Bfr42],[4,4,4,1,4]⟩,⟨[Bfr5,Bfr39,Bfr40,Bfr53,Bfr54],[4,4,4,1,4]⟩,⟨[Bfr167,Bfr168,Bfr169,Bfr170,Bfr171,Bfr172,Bfr173],[10,12,(-6),1,(-6),2,10]⟩,⟨[Bfr167,Bfr168,Bfr169,Bfr191,Bfr171,Bfr172,Bfr192],[10,12,(-6),1,(-6),2,10]⟩,⟨[Bfr245,Bfr3,Bfr265,Bfr178,Bfr179,Bfr266],[2,1,1,(-3),1,1]⟩,⟨[Bfr174,Bfr265,Bfr178,Bfr179,Bfr233],[1,1,(-5),1,1]⟩]
private theorem Bfrk6:FQ.allOk 6 Bfrc6=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc7:List FQ.C:=[⟨[Bfr3,Bfr174,Bfr175,Bfr176,Bfr177,Bfr178,Bfr179,Bfr180],[2,2,1,1,2,(-2),1,2]⟩,⟨[Bfr146,Bfr26,Bfr126,Bfr5,Bfr148,Bfr196,Bfr182,Bfr204],[4,14,6,2,2,1,4,6]⟩,⟨[Bfr5,Bfr213,Bfr7,Bfr214,Bfr215,Bfr176,Bfr216,Bfr217],[3,3,5,6,1,(-1),1,9]⟩,⟨[Bfr5,Bfr174,Bfr215,Bfr176,Bfr177,Bfr242,Bfr243,Bfr244],[3,3,1,3,2,3,3,2]⟩,⟨[Bfr5,Bfr213,Bfr254,Bfr214,Bfr174,Bfr255,Bfr256,Bfr257],[3,2,3,4,1,1,3,6]⟩,⟨[Bfr245,Bfr213,Bfr214,Bfr176,Bfr265,Bfr178,Bfr179,Bfr248],[3,1,2,(-1),1,(-5),(-1),3]⟩]
private theorem Bfrk7:FQ.allOk 7 Bfrc7=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc8:List FQ.C:=[⟨[Bfr26,Bfr126,Bfr2,Bfr5,Bfr129,Bfr130,Bfr131,Bfr132,Bfr133],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[Bfr26,Bfr126,Bfr2,Bfr5,Bfr129,Bfr130,Bfr131,Bfr132,Bfr134],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[Bfr26,Bfr126,Bfr2,Bfr5,Bfr129,Bfr130,Bfr132,Bfr137,Bfr138],[14,6,6,2,2,12,(-6),1,10]⟩,⟨[Bfr26,Bfr126,Bfr2,Bfr5,Bfr129,Bfr130,Bfr132,Bfr193,Bfr194],[14,6,6,2,2,12,(-6),1,10]⟩,⟨[Bfr220,Bfr221,Bfr222,Bfr223,Bfr224,Bfr225,Bfr226,Bfr227],[14,4,12,8,(-3),6,6,12]⟩,⟨[Bfr5,Bfr230,Bfr174,Bfr231,Bfr232,Bfr233,Bfr234],[3,1,3,1,2,2,1]⟩,⟨[Bfr245,Bfr5,Bfr213,Bfr246,Bfr231,Bfr232,Bfr247,Bfr242,Bfr248],[3,3,3,1,1,2,1,2,4]⟩,⟨[Bfr5,Bfr236,Bfr221,Bfr222,Bfr223,Bfr224,Bfr227,Bfr258],[12,12,4,12,8,(-3),12,8]⟩,⟨[Bfr220,Bfr221,Bfr222,Bfr223,Bfr267,Bfr225,Bfr226,Bfr268],[14,4,12,8,3,6,6,12]⟩,⟨[Bfr5,Bfr236,Bfr221,Bfr222,Bfr223,Bfr267,Bfr268,Bfr258],[12,12,4,12,8,3,12,8]⟩]
private theorem Bfrk8:FQ.allOk 8 Bfrc8=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc9:List FQ.C:=[⟨[Bfr146,Bfr26,Bfr126,Bfr147,Bfr5,Bfr148,Bfr149,Bfr150,Bfr151,Bfr152],[10,14,6,6,2,2,12,(-6),1,10]⟩,⟨[Bfr146,Bfr26,Bfr126,Bfr147,Bfr5,Bfr148,Bfr149,Bfr150,Bfr181,Bfr182],[10,14,6,6,2,2,12,(-6),1,10]⟩,⟨[Bfr26,Bfr147,Bfr5,Bfr148,Bfr149,Bfr183,Bfr150,Bfr181,Bfr184,Bfr185],[14,6,2,2,12,6,(-6),1,6,16]⟩,⟨[Bfr146,Bfr26,Bfr147,Bfr5,Bfr149,Bfr195,Bfr150,Bfr196,Bfr182,Bfr197],[8,8,4,4,12,2,(-6),1,10,8]⟩]
private theorem Bfrk9:FQ.allOk 9 Bfrc9=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc10:List FQ.C:=[⟨[Bfr31,Bfr5,Bfr235,Bfr149,Bfr236,Bfr237,Bfr224,Bfr238,Bfr239,Bfr240,Bfr241],[19,21,45,80,21,(-40),(-10),1,45,1,100]⟩,⟨[Bfr31,Bfr5,Bfr235,Bfr149,Bfr236,Bfr237,Bfr267,Bfr238,Bfr239,Bfr271,Bfr241],[19,21,45,80,21,(-40),10,1,45,1,100]⟩]
private theorem Bfrk10:FQ.allOk 10 Bfrc10=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc11:List FQ.C:=[⟨[Bfr0,Bfr1,Bfr2,Bfr3,Bfr4,Bfr5,Bfr6,Bfr7,Bfr8,Bfr9,Bfr10,Bfr11,Bfr12,Bfr13,Bfr14,Bfr15,Bfr16],[5,55510,10,20,9,323110,20,1580453,717670,20,145144,499946,(-293089),15645,2495,3050,13470]⟩,⟨[Bfr0,Bfr1,Bfr2,Bfr3,Bfr4,Bfr5,Bfr7,Bfr8,Bfr9,Bfr10,Bfr11,Bfr12,Bfr13,Bfr14,Bfr15,Bfr17,Bfr18],[5,55510,10,20,9,323110,1580453,717670,20,145144,499946,(-293089),15645,2495,3050,20,13470]⟩,⟨[Bfr0,Bfr1,Bfr24,Bfr25,Bfr2,Bfr3,Bfr26,Bfr5,Bfr6,Bfr7,Bfr8,Bfr9,Bfr10,Bfr11,Bfr27,Bfr28,Bfr29],[4,44408,12516,1996,44,16,72,258488,16,1264348,574136,16,116108,400000,(-58625),2440,10776]⟩,⟨[Bfr0,Bfr1,Bfr24,Bfr25,Bfr2,Bfr3,Bfr26,Bfr5,Bfr7,Bfr8,Bfr9,Bfr10,Bfr11,Bfr27,Bfr28,Bfr17,Bfr18],[4,44408,12516,1996,44,16,72,258488,1264348,574136,16,116108,400000,(-58625),2440,16,10776]⟩,⟨[Bfr0,Bfr1,Bfr24,Bfr25,Bfr2,Bfr3,Bfr31,Bfr5,Bfr6,Bfr7,Bfr8,Bfr9,Bfr10,Bfr11,Bfr32,Bfr33,Bfr34],[4,44408,12516,1996,8,16,36,258488,16,1264276,574136,16,116072,400000,(-58625),2440,10776]⟩,⟨[Bfr0,Bfr1,Bfr24,Bfr25,Bfr2,Bfr3,Bfr31,Bfr5,Bfr6,Bfr7,Bfr8,Bfr9,Bfr10,Bfr11,Bfr36,Bfr37,Bfr34],[4,44408,12516,1996,8,16,36,258488,16,1264276,574136,16,116072,400000,58625,2440,10776]⟩,⟨[Bfr0,Bfr1,Bfr24,Bfr3,Bfr5,Bfr43,Bfr6,Bfr7,Bfr8,Bfr9,Bfr44,Bfr45,Bfr46,Bfr47,Bfr48,Bfr49,Bfr50],[3,33306,9387,258026,235819,41953,12,774099,430602,12,258014,174141,15053,1830,1497,8082,129034]⟩,⟨[Bfr0,Bfr1,Bfr24,Bfr25,Bfr51,Bfr3,Bfr5,Bfr7,Bfr8,Bfr9,Bfr44,Bfr45,Bfr52,Bfr46,Bfr47,Bfr17,Bfr18],[2,22204,6258,998,141960,58026,129244,516066,287068,8,116072,200000,58054,31541,1220,8,5388]⟩,⟨[Bfr0,Bfr1,Bfr24,Bfr25,Bfr3,Bfr5,Bfr43,Bfr6,Bfr7,Bfr8,Bfr9,Bfr44,Bfr45,Bfr47,Bfr55,Bfr56,Bfr57],[3,33306,9387,1497,258026,235819,41953,12,774099,430602,12,258014,174141,1830,6971,8082,129034]⟩]
private theorem Bfrk11:FQ.allOk 17 Bfrc11=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc12:List FQ.C:=[⟨[Bfr58,Bfr24,Bfr25,Bfr51,Bfr59,Bfr5,Bfr43,Bfr6,Bfr7,Bfr8,Bfr60,Bfr9,Bfr61,Bfr62,Bfr63,Bfr64,Bfr56,Bfr65],[1,3129,499,23275,30163,87901,23279,4,370651,143534,112618,4,11102,80051,52302,610,2694,52306]⟩,⟨[Bfr58,Bfr24,Bfr25,Bfr51,Bfr66,Bfr5,Bfr43,Bfr6,Bfr7,Bfr8,Bfr67,Bfr9,Bfr61,Bfr62,Bfr63,Bfr68,Bfr64,Bfr56,Bfr69],[20,62580,9980,167704,280,2208548,916108,80,7404792,2870680,748044,80,222040,1005428,748244,74449,12200,53880,748324]⟩,⟨[Bfr58,Bfr24,Bfr25,Bfr51,Bfr5,Bfr43,Bfr6,Bfr7,Bfr8,Bfr60,Bfr9,Bfr61,Bfr62,Bfr63,Bfr68,Bfr64,Bfr34,Bfr65],[12,37548,5988,399952,1175464,400000,48,3844552,1722408,748156,48,133224,1201916,748276,2165,7320,32328,748324]⟩,⟨[Bfr58,Bfr24,Bfr25,Bfr51,Bfr66,Bfr5,Bfr43,Bfr6,Bfr7,Bfr8,Bfr67,Bfr9,Bfr61,Bfr62,Bfr63,Bfr68,Bfr64,Bfr34,Bfr69],[20,62580,9980,167704,280,2208548,916108,80,7404792,2870680,748044,80,222040,1005428,748244,128329,12200,53880,748324]⟩,⟨[Bfr58,Bfr24,Bfr51,Bfr5,Bfr43,Bfr6,Bfr7,Bfr8,Bfr60,Bfr9,Bfr61,Bfr62,Bfr63,Bfr27,Bfr37,Bfr14,Bfr34,Bfr65],[12,37548,399952,1175464,400000,48,3844552,1722408,748156,48,133224,1201916,748276,24125,7320,5988,32328,748324]⟩,⟨[Bfr58,Bfr24,Bfr51,Bfr26,Bfr5,Bfr43,Bfr6,Bfr7,Bfr8,Bfr67,Bfr9,Bfr61,Bfr62,Bfr63,Bfr27,Bfr37,Bfr14,Bfr34,Bfr69],[20,62580,167704,280,2208548,916108,80,7405632,2870680,748324,80,222040,1005428,748244,164929,12200,9980,53880,748324]⟩,⟨[Bfr58,Bfr24,Bfr25,Bfr3,Bfr5,Bfr43,Bfr6,Bfr7,Bfr8,Bfr60,Bfr9,Bfr63,Bfr73,Bfr27,Bfr37,Bfr74,Bfr75,Bfr34],[12,37548,5988,348372,1175464,400000,48,4244504,1722408,1148108,48,348324,748324,24125,7320,453592,(-133224),32328]⟩,⟨[Bfr58,Bfr24,Bfr25,Bfr3,Bfr5,Bfr43,Bfr6,Bfr7,Bfr8,Bfr60,Bfr9,Bfr63,Bfr73,Bfr27,Bfr37,Bfr76,Bfr77,Bfr34],[12,37548,5988,348372,1175464,400000,48,4244504,1722408,1148108,48,348324,748324,24125,7320,(-409184),44408,32328]⟩,⟨[Bfr58,Bfr24,Bfr25,Bfr51,Bfr5,Bfr43,Bfr6,Bfr7,Bfr8,Bfr60,Bfr9,Bfr63,Bfr27,Bfr37,Bfr78,Bfr79,Bfr65,Bfr34],[12,37548,5988,399952,1175464,400000,48,3844552,1722408,748156,48,748276,24125,7320,1068692,133224,748324,32328]⟩,⟨[Bfr58,Bfr24,Bfr25,Bfr51,Bfr66,Bfr5,Bfr43,Bfr6,Bfr7,Bfr8,Bfr67,Bfr9,Bfr63,Bfr27,Bfr37,Bfr78,Bfr79,Bfr69,Bfr34],[20,62580,9980,167704,280,2208548,916108,80,7404792,2870680,748044,80,748244,164929,12200,783388,222040,748324,53880]⟩,⟨[Bfr58,Bfr25,Bfr51,Bfr5,Bfr43,Bfr6,Bfr7,Bfr8,Bfr60,Bfr9,Bfr61,Bfr62,Bfr63,Bfr81,Bfr32,Bfr13,Bfr34,Bfr65],[12,5988,399952,1175464,400000,48,3844552,1722408,748156,48,133224,1201916,748276,7320,2165,37548,32328,748324]⟩,⟨[Bfr58,Bfr25,Bfr2,Bfr3,Bfr5,Bfr6,Bfr7,Bfr8,Bfr9,Bfr61,Bfr62,Bfr82,Bfr73,Bfr83,Bfr81,Bfr13,Bfr34,Bfr84],[4,1996,216108,16,358488,16,1032132,574136,16,44408,117864,100000,216108,15945,2440,12516,10776,632144]⟩,⟨[Bfr58,Bfr25,Bfr3,Bfr5,Bfr43,Bfr6,Bfr90,Bfr9,Bfr61,Bfr63,Bfr81,Bfr32,Bfr13,Bfr34,Bfr69,Bfr91,Bfr92,Bfr93,Bfr94],[6,2994,100503,612293,224561,24,861204,24,66612,174162,3660,13363,18774,16164,73683,475810,(-73683),174210,251357]⟩,⟨[Bfr58,Bfr24,Bfr25,Bfr51,Bfr5,Bfr43,Bfr6,Bfr7,Bfr8,Bfr60,Bfr9,Bfr61,Bfr62,Bfr63,Bfr95,Bfr81,Bfr34,Bfr65],[12,37548,5988,399952,1175464,400000,48,3844552,1722408,748156,48,133224,1201916,748276,2165,7320,32328,748324]⟩,⟨[Bfr58,Bfr24,Bfr25,Bfr3,Bfr5,Bfr6,Bfr7,Bfr8,Bfr60,Bfr67,Bfr9,Bfr61,Bfr63,Bfr96,Bfr97,Bfr81,Bfr36,Bfr34,Bfr69],[4,12516,1996,533988,258488,16,2028548,574136,849050,49122,16,44408,133972,17864,449122,2440,65945,10776,49122]⟩,⟨[Bfr58,Bfr24,Bfr25,Bfr3,Bfr5,Bfr6,Bfr7,Bfr8,Bfr60,Bfr9,Bfr61,Bfr63,Bfr73,Bfr96,Bfr97,Bfr99,Bfr28,Bfr34],[4,12516,1996,533988,258488,16,1930304,574136,898172,16,44408,133972,98244,17864,400000,58625,2440,10776]⟩,⟨[Bfr58,Bfr24,Bfr25,Bfr3,Bfr5,Bfr6,Bfr7,Bfr8,Bfr60,Bfr9,Bfr61,Bfr63,Bfr73,Bfr96,Bfr97,Bfr101,Bfr37,Bfr34],[4,12516,1996,533988,258488,16,1930304,574136,898172,16,44408,133972,98244,17864,400000,58625,2440,10776]⟩,⟨[Bfr58,Bfr1,Bfr3,Bfr4,Bfr5,Bfr43,Bfr6,Bfr7,Bfr8,Bfr9,Bfr63,Bfr102,Bfr121,Bfr122,Bfr109,Bfr110,Bfr115,Bfr111],[6,66612,174186,17427,528753,141021,24,1548198,861204,24,174162,24125,356735,213978,18774,2994,3660,16164]⟩,⟨[Bfr58,Bfr1,Bfr25,Bfr126,Bfr5,Bfr43,Bfr6,Bfr7,Bfr8,Bfr9,Bfr63,Bfr139,Bfr122,Bfr32,Bfr13,Bfr140,Bfr34,Bfr141],[28,310856,13972,683612,3241576,1432160,112,7224924,4018952,112,812756,1496480,998564,305705,87612,17080,75432,2244916]⟩,⟨[Bfr58,Bfr1,Bfr24,Bfr25,Bfr26,Bfr5,Bfr43,Bfr6,Bfr7,Bfr8,Bfr153,Bfr63,Bfr154,Bfr122,Bfr155,Bfr156,Bfr106,Bfr157,Bfr158],[2,22204,6258,998,390382,287310,158066,8,516066,287068,8,274190,8,71342,(-18831),1220,5388,216136,274206]⟩,⟨[Bfr58,Bfr1,Bfr24,Bfr25,Bfr3,Bfr5,Bfr6,Bfr7,Bfr8,Bfr9,Bfr122,Bfr155,Bfr156,Bfr106,Bfr84,Bfr163,Bfr164,Bfr165],[4,44408,12516,1996,400016,258488,16,1032132,574136,16,142652,41375,2440,10776,1032144,400000,232216,116108]⟩,⟨[Bfr58,Bfr1,Bfr24,Bfr25,Bfr2,Bfr3,Bfr5,Bfr43,Bfr6,Bfr7,Bfr8,Bfr153,Bfr154,Bfr122,Bfr155,Bfr156,Bfr106,Bfr84,Bfr166],[4,44408,12516,1996,365576,32,391816,133328,16,1032132,574136,16,16,142684,8039,2440,10776,498832,249468]⟩,⟨[Bfr58,Bfr1,Bfr5,Bfr43,Bfr6,Bfr7,Bfr8,Bfr9,Bfr186,Bfr154,Bfr122,Bfr187,Bfr13,Bfr48,Bfr188,Bfr49,Bfr84,Bfr189,Bfr190],[4,44408,391832,133328,16,1032132,574136,16,8,(-8),142636,8043,12516,1996,2440,10776,498800,365544,116116]⟩,⟨[Bfr58,Bfr1,Bfr2,Bfr3,Bfr5,Bfr43,Bfr6,Bfr7,Bfr8,Bfr153,Bfr154,Bfr122,Bfr187,Bfr13,Bfr48,Bfr188,Bfr49,Bfr84,Bfr157],[4,44408,365576,32,391816,133328,16,1032132,574136,16,16,142684,8039,12516,1996,2440,10776,498832,249468]⟩,⟨[Bfr58,Bfr1,Bfr3,Bfr5,Bfr6,Bfr90,Bfr9,Bfr63,Bfr154,Bfr122,Bfr187,Bfr13,Bfr48,Bfr188,Bfr49,Bfr91,Bfr92,Bfr93,Bfr157],[4,44408,1432232,258488,16,574136,16,1032216,400000,942652,(-58625),12516,1996,2440,10776,(-72),400000,116140,916108]⟩,⟨[Bfr58,Bfr1,Bfr24,Bfr5,Bfr6,Bfr7,Bfr8,Bfr9,Bfr122,Bfr14,Bfr198,Bfr199,Bfr18,Bfr200,Bfr84,Bfr201,Bfr202,Bfr203],[4,44408,12516,258488,16,1032132,574136,16,142652,1996,2440,(-58625),10776,632216,1032144,116108,400000,400016]⟩,⟨[Bfr58,Bfr1,Bfr24,Bfr26,Bfr5,Bfr43,Bfr6,Bfr7,Bfr8,Bfr153,Bfr63,Bfr154,Bfr122,Bfr199,Bfr14,Bfr198,Bfr18,Bfr205,Bfr206],[2,22204,6258,390382,287310,158066,8,516066,287068,8,274190,8,71342,(-18831),998,1220,5388,216136,274206]⟩,⟨[Bfr58,Bfr1,Bfr24,Bfr2,Bfr3,Bfr5,Bfr6,Bfr7,Bfr8,Bfr9,Bfr122,Bfr199,Bfr14,Bfr198,Bfr18,Bfr84,Bfr205,Bfr207],[4,44408,12516,232216,400016,258488,16,1032132,574136,16,142652,41375,1996,2440,10776,1032144,116108,400000]⟩,⟨[Bfr58,Bfr1,Bfr24,Bfr3,Bfr5,Bfr6,Bfr90,Bfr9,Bfr63,Bfr154,Bfr122,Bfr199,Bfr14,Bfr198,Bfr18,Bfr91,Bfr92,Bfr93,Bfr189],[4,44408,12516,516124,258488,16,574136,16,116108,400000,942652,(-58625),1996,2440,10776,916036,400000,116140,916108]⟩,⟨[Bfr58,Bfr1,Bfr25,Bfr2,Bfr5,Bfr6,Bfr67,Bfr9,Bfr63,Bfr209,Bfr154,Bfr210,Bfr122,Bfr211,Bfr13,Bfr28,Bfr84,Bfr29,Bfr212],[12,133224,5988,632264,775464,48,116140,48,116092,400032,1083956,116044,995740,(-175875),37548,7320,2400024,32328,1722408]⟩,⟨[Bfr58,Bfr1,Bfr25,Bfr66,Bfr5,Bfr6,Bfr90,Bfr8,Bfr9,Bfr154,Bfr122,Bfr211,Bfr13,Bfr28,Bfr84,Bfr29,Bfr218,Bfr201,Bfr200],[4,44408,1996,16,258488,16,516066,58070,16,199992,542636,(-58625),12516,2440,832136,10776,200008,516124,832208]⟩,⟨[Bfr58,Bfr1,Bfr25,Bfr2,Bfr3,Bfr5,Bfr6,Bfr90,Bfr8,Bfr153,Bfr154,Bfr122,Bfr211,Bfr13,Bfr28,Bfr84,Bfr29,Bfr219,Bfr205],[4,44408,1996,232248,400016,258488,16,516066,58070,16,200008,542668,(-58625),12516,2440,1032144,10776,199992,316132]⟩]
private theorem Bfrk12:FQ.allOk 18 Bfrc12=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc13:List FQ.C:=[⟨[Bfr58,Bfr1,Bfr25,Bfr3,Bfr66,Bfr5,Bfr6,Bfr90,Bfr8,Bfr9,Bfr62,Bfr154,Bfr211,Bfr13,Bfr28,Bfr84,Bfr29,Bfr228,Bfr229],[16,177632,7984,2064496,116108,1033952,64,2064264,232280,64,126040,(-348324),310635,50064,9760,4360792,43104,232216,2180540]⟩,⟨[Bfr58,Bfr1,Bfr25,Bfr5,Bfr6,Bfr90,Bfr8,Bfr153,Bfr154,Bfr252,Bfr122,Bfr211,Bfr13,Bfr28,Bfr84,Bfr29,Bfr253,Bfr189,Bfr190],[20,222040,9980,1292440,80,2580330,290350,80,80,399984,2313356,(-293125),62580,12200,5160640,53880,80,2361432,1380748]⟩,⟨[Bfr58,Bfr1,Bfr25,Bfr2,Bfr3,Bfr5,Bfr6,Bfr90,Bfr8,Bfr153,Bfr154,Bfr252,Bfr122,Bfr211,Bfr13,Bfr28,Bfr84,Bfr29,Bfr157],[20,222040,9980,2361192,160,1292440,80,2580330,290350,80,80,399984,2313356,(-293125),62580,12200,5160720,53880,980684]⟩,⟨[Bfr58,Bfr1,Bfr25,Bfr5,Bfr6,Bfr90,Bfr8,Bfr153,Bfr154,Bfr252,Bfr122,Bfr211,Bfr13,Bfr28,Bfr84,Bfr29,Bfr253,Bfr262,Bfr205],[20,222040,9980,1292440,80,2580330,290350,80,80,399984,2313356,(-293125),62580,12200,5160640,53880,80,2361432,980684]⟩,⟨[Bfr58,Bfr1,Bfr25,Bfr2,Bfr3,Bfr5,Bfr6,Bfr90,Bfr8,Bfr153,Bfr62,Bfr154,Bfr211,Bfr13,Bfr28,Bfr84,Bfr29,Bfr263,Bfr229],[4,44408,1996,232248,400016,258488,16,516066,58070,16,89596,(-116124),99441,12516,2440,1032144,10776,116140,632264]⟩,⟨[Bfr58,Bfr1,Bfr25,Bfr3,Bfr5,Bfr6,Bfr90,Bfr9,Bfr63,Bfr154,Bfr122,Bfr211,Bfr13,Bfr28,Bfr91,Bfr92,Bfr93,Bfr29,Bfr205],[4,44408,1996,1432232,258488,16,574136,16,1032216,400000,942652,(-58625),12516,2440,(-72),400000,116140,10776,916108]⟩,⟨[Bfr58,Bfr1,Bfr24,Bfr25,Bfr2,Bfr5,Bfr6,Bfr67,Bfr9,Bfr63,Bfr209,Bfr154,Bfr210,Bfr122,Bfr101,Bfr33,Bfr84,Bfr34,Bfr212],[12,133224,37548,5988,632264,775464,48,116140,48,116092,400032,1083956,116044,995740,175875,7320,2400024,32328,1722408]⟩,⟨[Bfr58,Bfr1,Bfr24,Bfr25,Bfr66,Bfr5,Bfr6,Bfr90,Bfr8,Bfr9,Bfr154,Bfr122,Bfr101,Bfr33,Bfr84,Bfr34,Bfr218,Bfr201,Bfr200],[4,44408,12516,1996,16,258488,16,516066,58070,16,199992,542636,58625,2440,832136,10776,200008,516124,832208]⟩,⟨[Bfr58,Bfr1,Bfr24,Bfr25,Bfr2,Bfr3,Bfr5,Bfr6,Bfr90,Bfr8,Bfr153,Bfr154,Bfr122,Bfr101,Bfr33,Bfr84,Bfr34,Bfr219,Bfr205],[4,44408,12516,1996,232248,400016,258488,16,516066,58070,16,200008,542668,58625,2440,1032144,10776,199992,316132]⟩,⟨[Bfr58,Bfr1,Bfr24,Bfr25,Bfr3,Bfr66,Bfr5,Bfr6,Bfr90,Bfr8,Bfr9,Bfr62,Bfr154,Bfr269,Bfr33,Bfr84,Bfr34,Bfr228,Bfr270],[16,177632,50064,7984,2064496,116108,1033952,64,2064264,232280,64,126040,(-348324),310635,9760,4360792,43104,232216,2180540]⟩,⟨[Bfr58,Bfr1,Bfr24,Bfr25,Bfr126,Bfr5,Bfr6,Bfr90,Bfr8,Bfr209,Bfr154,Bfr122,Bfr101,Bfr33,Bfr84,Bfr34,Bfr272,Bfr273,Bfr262],[4,44408,12516,1996,116092,258488,16,516066,58070,172036,516108,486724,58625,2440,916052,10776,16,116108,288144]⟩,⟨[Bfr58,Bfr1,Bfr24,Bfr25,Bfr5,Bfr6,Bfr90,Bfr8,Bfr153,Bfr154,Bfr252,Bfr122,Bfr101,Bfr33,Bfr84,Bfr34,Bfr253,Bfr189,Bfr190],[20,222040,62580,9980,1292440,80,2580330,290350,80,80,399984,2313356,293125,12200,5160640,53880,80,2361432,1380748]⟩,⟨[Bfr58,Bfr1,Bfr24,Bfr25,Bfr2,Bfr3,Bfr5,Bfr6,Bfr90,Bfr8,Bfr153,Bfr154,Bfr252,Bfr122,Bfr101,Bfr33,Bfr84,Bfr34,Bfr157],[20,222040,62580,9980,2361192,160,1292440,80,2580330,290350,80,80,399984,2313356,293125,12200,5160720,53880,980684]⟩,⟨[Bfr58,Bfr1,Bfr24,Bfr25,Bfr5,Bfr6,Bfr90,Bfr8,Bfr153,Bfr209,Bfr154,Bfr122,Bfr101,Bfr33,Bfr84,Bfr34,Bfr253,Bfr274,Bfr262],[4,44408,12516,1996,258488,16,516066,58070,16,133328,400000,409340,58625,2440,1032128,10776,16,116140,249484]⟩,⟨[Bfr58,Bfr1,Bfr24,Bfr25,Bfr2,Bfr3,Bfr5,Bfr6,Bfr90,Bfr8,Bfr153,Bfr62,Bfr154,Bfr269,Bfr33,Bfr84,Bfr34,Bfr263,Bfr270],[4,44408,12516,1996,232248,400016,258488,16,516066,58070,16,89596,(-116124),99441,2440,1032144,10776,116140,632264]⟩,⟨[Bfr58,Bfr1,Bfr24,Bfr25,Bfr3,Bfr5,Bfr6,Bfr90,Bfr9,Bfr63,Bfr154,Bfr122,Bfr101,Bfr33,Bfr91,Bfr92,Bfr93,Bfr34,Bfr205],[4,44408,12516,1996,1432232,258488,16,574136,16,1032216,400000,942652,58625,2440,(-72),400000,116140,10776,916108]⟩,⟨[Bfr58,Bfr1,Bfr24,Bfr25,Bfr2,Bfr3,Bfr5,Bfr6,Bfr7,Bfr8,Bfr9,Bfr209,Bfr154,Bfr210,Bfr122,Bfr37,Bfr276,Bfr84,Bfr34],[12,133224,37548,5988,632216,48,775464,48,3096396,1722408,48,283892,851676,348324,995740,7320,175875,1703136,32328]⟩,⟨[Bfr58,Bfr1,Bfr24,Bfr25,Bfr3,Bfr5,Bfr6,Bfr90,Bfr9,Bfr63,Bfr154,Bfr210,Bfr122,Bfr37,Bfr276,Bfr91,Bfr92,Bfr93,Bfr34],[12,133224,37548,5988,632264,775464,48,1722408,48,348324,283892,916108,995740,7320,175875,(-916324),283892,348420,32328]⟩,⟨[Bfr58,Bfr24,Bfr25,Bfr3,Bfr5,Bfr43,Bfr6,Bfr7,Bfr8,Bfr9,Bfr63,Bfr209,Bfr186,Bfr154,Bfr210,Bfr277,Bfr75,Bfr188,Bfr49],[18,56322,8982,244896,2009341,209105,72,4644594,2583612,72,881864,40858,318520,(-195946),413071,(-113226),(-199836),10980,48492]⟩,⟨[Bfr58,Bfr24,Bfr25,Bfr51,Bfr26,Bfr5,Bfr43,Bfr6,Bfr7,Bfr8,Bfr9,Bfr63,Bfr186,Bfr154,Bfr76,Bfr77,Bfr188,Bfr49,Bfr278],[60,187740,29940,503112,840,8870616,503352,240,15481980,8612040,240,4489704,2244972,(-2244972),(-2794244),222040,36600,161640,494787]⟩,⟨[Bfr58,Bfr3,Bfr5,Bfr43,Bfr6,Bfr7,Bfr8,Bfr9,Bfr63,Bfr209,Bfr186,Bfr210,Bfr76,Bfr77,Bfr188,Bfr49,Bfr279,Bfr13,Bfr48],[96,2089896,9475494,1180542,384,24771168,13779264,384,4180752,348540,1045620,2921514,1318960,355264,58560,258624,(-293919),300384,47904]⟩,⟨[Bfr58,Bfr24,Bfr25,Bfr3,Bfr5,Bfr6,Bfr7,Bfr8,Bfr60,Bfr153,Bfr63,Bfr154,Bfr210,Bfr252,Bfr76,Bfr77,Bfr188,Bfr49,Bfr280],[12,37548,5988,632264,775464,48,3599292,1722408,502896,48,632168,48,490342,141922,906924,44408,7320,32328,175875]⟩,⟨[Bfr58,Bfr24,Bfr25,Bfr3,Bfr5,Bfr43,Bfr6,Bfr7,Bfr8,Bfr67,Bfr9,Bfr61,Bfr63,Bfr209,Bfr154,Bfr210,Bfr79,Bfr188,Bfr49],[18,56322,8982,244896,1690821,527625,72,5600154,2583612,318520,72,86610,563344,40858,(-195946),413071,113226,10980,48492]⟩]
private theorem Bfrk13:FQ.allOk 18 Bfrc13=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc14:List FQ.C:=[⟨[Bfr58,Bfr1,Bfr51,Bfr66,Bfr5,Bfr43,Bfr6,Bfr7,Bfr8,Bfr67,Bfr9,Bfr62,Bfr63,Bfr102,Bfr13,Bfr48,Bfr103,Bfr104,Bfr105,Bfr106],[20,222040,167704,280,1878690,586250,80,7404792,2870680,748044,80,783388,748244,329858,62580,9980,12200,187081,187081,53880]⟩,⟨[Bfr58,Bfr1,Bfr51,Bfr5,Bfr43,Bfr6,Bfr7,Bfr8,Bfr60,Bfr9,Bfr62,Bfr63,Bfr102,Bfr13,Bfr48,Bfr105,Bfr103,Bfr112,Bfr106],[6,66612,199976,563607,175875,24,1922276,861204,374078,24,534346,374138,24125,18774,2994,187081,3660,187081,16164]⟩,⟨[Bfr58,Bfr1,Bfr51,Bfr5,Bfr43,Bfr6,Bfr7,Bfr8,Bfr60,Bfr9,Bfr62,Bfr63,Bfr102,Bfr13,Bfr48,Bfr103,Bfr112,Bfr105,Bfr106],[6,66612,199976,563607,175875,24,1922276,861204,374078,24,534346,374138,24125,18774,2994,3660,187081,187081,16164]⟩,⟨[Bfr58,Bfr1,Bfr51,Bfr66,Bfr5,Bfr43,Bfr6,Bfr7,Bfr8,Bfr67,Bfr9,Bfr62,Bfr63,Bfr102,Bfr107,Bfr14,Bfr113,Bfr104,Bfr114,Bfr18],[20,222040,167704,280,1878690,586250,80,7404792,2870680,748044,80,783388,748244,329858,62580,9980,12200,187081,187081,53880]⟩,⟨[Bfr58,Bfr1,Bfr51,Bfr5,Bfr43,Bfr6,Bfr7,Bfr8,Bfr60,Bfr9,Bfr62,Bfr63,Bfr102,Bfr114,Bfr107,Bfr14,Bfr113,Bfr112,Bfr18],[6,66612,199976,563607,175875,24,1922276,861204,374078,24,534346,374138,24125,187081,18774,2994,3660,187081,16164]⟩,⟨[Bfr58,Bfr1,Bfr51,Bfr5,Bfr43,Bfr6,Bfr7,Bfr8,Bfr60,Bfr9,Bfr62,Bfr63,Bfr102,Bfr107,Bfr14,Bfr113,Bfr112,Bfr114,Bfr18],[6,66612,199976,563607,175875,24,1922276,861204,374078,24,534346,374138,24125,18774,2994,3660,187081,187081,16164]⟩,⟨[Bfr58,Bfr1,Bfr51,Bfr66,Bfr5,Bfr43,Bfr6,Bfr7,Bfr8,Bfr67,Bfr9,Bfr62,Bfr63,Bfr102,Bfr107,Bfr108,Bfr115,Bfr104,Bfr116,Bfr18],[20,222040,167704,280,1878690,586250,80,7404792,2870680,748044,80,783388,748244,329858,62580,9980,12200,187081,187081,53880]⟩,⟨[Bfr58,Bfr1,Bfr51,Bfr66,Bfr5,Bfr43,Bfr6,Bfr7,Bfr8,Bfr67,Bfr9,Bfr62,Bfr63,Bfr102,Bfr116,Bfr107,Bfr108,Bfr115,Bfr104,Bfr18],[20,222040,167704,280,1878690,586250,80,7404792,2870680,748044,80,783388,748244,329858,187081,62580,9980,12200,187081,53880]⟩,⟨[Bfr58,Bfr1,Bfr51,Bfr5,Bfr43,Bfr6,Bfr7,Bfr8,Bfr60,Bfr9,Bfr62,Bfr63,Bfr102,Bfr107,Bfr108,Bfr115,Bfr112,Bfr116,Bfr18],[6,66612,199976,563607,175875,24,1922276,861204,374078,24,534346,374138,24125,18774,2994,3660,187081,187081,16164]⟩,⟨[Bfr58,Bfr1,Bfr3,Bfr66,Bfr4,Bfr5,Bfr43,Bfr6,Bfr7,Bfr8,Bfr9,Bfr63,Bfr102,Bfr121,Bfr117,Bfr118,Bfr122,Bfr115,Bfr104,Bfr111],[30,333060,435570,435360,63,2817909,879249,120,7740990,4306020,120,870810,265745,1145147,93870,14970,199170,18300,108840,80820]⟩]
private theorem Bfrk14:FQ.allOk 19 Bfrc14=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc16:List FQ.C:=[⟨[Bfr58,Bfr126,Bfr66,Bfr5,Bfr43,Bfr6,Bfr7,Bfr8,Bfr67,Bfr9,Bfr61,Bfr63,Bfr102,Bfr13,Bfr48,Bfr117,Bfr74,Bfr127,Bfr128,Bfr104,Bfr125],[20,167704,280,1878690,586250,80,7404792,2870680,748044,80,222040,580540,329858,19859,9980,42721,1005428,53880,12200,150481,36600]⟩,⟨[Bfr58,Bfr126,Bfr5,Bfr43,Bfr6,Bfr7,Bfr8,Bfr60,Bfr67,Bfr9,Bfr61,Bfr63,Bfr102,Bfr117,Bfr118,Bfr124,Bfr74,Bfr127,Bfr128,Bfr104,Bfr120],[14,141264,1315083,410375,56,5136004,2009476,59482,488020,56,155428,406378,218965,43806,2767,4219,751542,37716,8540,122005,29839]⟩,⟨[Bfr58,Bfr126,Bfr5,Bfr43,Bfr6,Bfr7,Bfr8,Bfr60,Bfr67,Bfr9,Bfr61,Bfr63,Bfr102,Bfr121,Bfr123,Bfr124,Bfr74,Bfr127,Bfr128,Bfr112,Bfr125],[6,21462,563607,175875,24,2005746,861204,64572,130992,24,66612,174162,67789,91186,18774,2994,243930,16164,3660,32328,32748]⟩,⟨[Bfr58,Bfr3,Bfr5,Bfr43,Bfr6,Bfr7,Bfr8,Bfr60,Bfr9,Bfr61,Bfr63,Bfr102,Bfr121,Bfr117,Bfr118,Bfr74,Bfr127,Bfr128,Bfr112,Bfr120],[6,44034,563607,175875,24,1634232,861204,86034,24,66612,174162,24125,244010,18774,2994,112938,16164,3660,54096,10980]⟩]
private theorem Bfrk16:FQ.allOk 20 Bfrc16=true:=by decide +kernel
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk11 0 ζ h.q.hc h.q.he.1 h.q.hi h.q.hs h.b0 h.cz un ut yn ezr erz z0x0 z0x1 z0x2 z0x3 d0x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk11 1 ζ h.q.hc h.q.he.1 h.q.hi h.q.hs h.b0 un ut yn ezr erz z0x0 z0x1 z0x2 z0x3 d0x3 d0x4
  ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk11 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz un ut yn ezr erz z0x0 z0x1 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk11 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.b0 un ut yn ezr erz z0x0 z0x1 d0x1 d0x2
  ·obtain ⟨d0x0,d0x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk11 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hr h.b0 h.cz un ut yn ezr erz z0x0 z0x1 d0x1
  ·obtain ⟨d0x0,d0x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk11 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hr h.b0 h.cz un ut yn ezr erz z0x0 z0x1 d0x1
  ·rcases compatibleZero67x4 (mix) z0x0 (by decide) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases splitGap53 h.q.hp (by decide) (1) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk6 0 h.q.hv.1 ez kwz z0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk11 6 ζ h.q.hc h.q.hL h.q.hi h.b0 h.so h.cz un ut yn ez kz z0x0 z0x1 d0x1 d0x2 d1x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk11 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 un ut yn ez kz kwz z0x0 z0x1 d0x1 d0x2
   ·rcases splitGap53 h.q.hp (by decide) (3) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk6 1 h.q.hv.1 ez kwz d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk11 8 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.b0 h.so h.cz un ut yn ez kz z0x1 d0x0 d0x1 d1x0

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
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk12 0 ζ h.q.hL h.q.hX h.q.he.2 h.q.hK h.b0 h.so h.cz un ut uv yn cm hg ie z0x1 d0x1 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk12 1 ζ h.q.hL h.q.hX h.q.he.2 h.q.ha h.b0 h.so h.cz un ut av yn cm hg ie z0x0 z0x1 d0x1 d1x0
   ·rcases hf with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk12 2 ζ h.q.hL h.q.hX h.q.he.2 h.b0 h.so h.cz un ut uv yn cm hg ie z0x0 z0x1 d0x2 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk12 3 ζ h.q.hL h.q.hX h.q.he.2 h.q.ha h.b0 h.so h.cz un ut av yn cm hg ie z0x0 z0x1 d0x2 d1x0
  ·rcases h.far1 hg more z0x0 with d0x0|d0x0
   ·obtain ⟨d1x0,d1x1,d1x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
    rcases hf with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk12 4 ζ h.q.hL h.q.he.2 h.b0 h.so h.cz un ut uv yn cm hg ie z0x0 z0x1 d0x0 d1x2 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk12 5 ζ h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.so h.cz un ut av yn cm hg ie z0x0 z0x1 d0x0 d1x2 d2x0
   ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f1 Bfrk0 0 d0x0 d1x0
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk12 6 ζ h.q.hL h.q.hX h.q.hi h.b0 h.so h.cz un ut uv yn ie gr z0x0 z0x1 d0x0 d1x1 d2x2
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk12 7 ζ h.q.hL h.q.hX h.q.hi h.b0 h.so h.cz un ut uv yn ie gr z0x0 z0x1 d1x0 d1x1 d2x2
    ·rcases hf with d2x0|d2x0
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk12 8 ζ h.q.hL h.q.hX h.q.he.2 h.b0 h.so h.cz un ut uv yn ie z0x0 z0x1 d1x0 d1x1 d2x0 d3x2
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk12 9 ζ h.q.hL h.q.hX h.q.he.2 h.q.ha h.b0 h.so h.cz un ut av yn ie z0x0 z0x1 d1x0 d1x1 d2x0 d3x2
  ·rcases compatibleFar67x2 (costs53 mix hp) z0x0 (by decide) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases hf with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk12 10 ζ h.q.hX h.q.he.2 h.b0 h.so h.cz un ut uv yn cm hg ie z0x2 d0x0 d0x1 d0x2 d1x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk12 11 ζ h.q.hX h.q.he.1 h.q.hi h.b0 h.cz un ut yn cm hg ef gr z0x0 z0x2 d0x1 d0x2 d2x0
     ·rcases step53 r (17) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f5 Bfrk5 0 hg d0x0 d1x0 d2x1 d2x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk12 12 ζ h.q.hX h.q.hi h.b0 h.so h.cz h.pay.pole.1 yn cm ie z0x2 d0x0 d0x1 d0x2 d1x0 d2x0 d2x1 d2x5 d3x0
   ·rcases hf with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk12 13 ζ h.q.hL h.q.hX h.q.he.2 h.b0 h.so h.cz un ut uv yn cm hg ie z0x1 z0x2 d0x1 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk12 14 ζ h.q.hL h.q.hX h.q.hi h.b0 h.cz un ut uv av yn cm ie her hw z0x2 d0x0 d0x1 d1x0
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x3 (costs53 mix hp) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk12 15 ζ h.q.hL h.q.hX h.q.hi h.b0 h.cz un ut uv yn cm ie gr her hw z0x0 z0x2 d0x1
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x4 (costs53 mix hp) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk12 16 ζ h.q.hL h.q.hX h.q.hi h.b0 h.cz un ut uv yn cm ie gr her hw z0x0 z0x1 d0x1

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
      exact Int.not_lt.mp fun ζ=>FQ.f19 Bfrk14 0 ζ h.q.hc h.q.he.2 h.q.ha h.b0 h.so h.cz un ut av yn hg ie hs hL hX wax1 d0x0 d2x0 d2x1
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 Bfrk14 1 ζ h.q.hc h.q.he.2 h.b0 h.so h.cz un ut uv yn hg ie hs hL hX wax0 wax1 d1x0 d2x1
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 Bfrk14 2 ζ h.q.hc h.q.he.2 h.b0 h.so h.cz un ut uv yn hg ie hs hL hX wax1 d0x0 d2x0 d2x1
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 Bfrk14 2 ζ h.q.hc h.q.he.2 h.b0 h.so h.cz un ut uv yn hg ie hs hL hX wax1 d0x0 d2x0 d2x1
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 Bfrk14 3 ζ h.q.hc h.q.he.2 h.q.ha h.b0 h.so h.cz un ut av yn hg ie hs wax1 wax2 wax3 d0x0 d2x0 d2x3
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 Bfrk14 4 ζ h.q.hc h.q.he.2 h.b0 h.so h.cz un ut uv yn hg ie hs wax0 wax1 wax2 wax3 d1x0 d2x3
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 Bfrk14 5 ζ h.q.hc h.q.he.2 h.b0 h.so h.cz un ut uv yn hg ie hs wax1 wax2 wax3 d0x0 d2x0 d2x3
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 Bfrk14 5 ζ h.q.hc h.q.he.2 h.b0 h.so h.cz un ut uv yn hg ie hs wax1 wax2 wax3 d0x0 d2x0 d2x3
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 Bfrk14 6 ζ h.q.hc h.q.he.2 h.q.ha h.b0 h.so h.cz un ut av yn hg ie hs wax1 wax2 wax3 d0x0 d2x0 d2x3
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 Bfrk14 6 ζ h.q.hc h.q.he.2 h.q.ha h.b0 h.so h.cz un ut av yn hg ie hs wax1 wax2 wax3 d0x0 d2x0 d2x3
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 Bfrk14 7 ζ h.q.hc h.q.he.2 h.q.ha h.b0 h.so h.cz un ut av yn hg ie hs wax0 wax1 wax2 wax3 d1x0 d2x3
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 Bfrk14 8 ζ h.q.hc h.q.he.2 h.b0 h.so h.cz un ut uv yn hg ie hs wax1 wax2 wax3 d0x0 d2x0 d2x3
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 Bfrk14 9 ζ h.q.hc h.q.hi h.q.ha h.q.hs h.b0 h.so h.cz un ut yn ie hs rv lmu2 xmu2 g0x0 wax2 d0x0 d2x2
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 Bfrk14 9 ζ h.q.hc h.q.hi h.q.ha h.q.hs h.b0 h.so h.cz un ut yn ie hs rv lmu2 xmu2 g0x0 wax2 d0x0 d2x2
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 Bfrk14 9 ζ h.q.hc h.q.hi h.q.ha h.q.hs h.b0 h.so h.cz un ut yn ie hs rv lmu xmu g0x0 wax2 d1x0 d2x2
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk12 17 ζ h.q.hc h.q.hi h.q.hs h.b0 h.so h.cz un ut yn ie hs rv g0x0 wax0 wax1 wax2 d2x2
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f20 Bfrk16 0 ζ h.q.hv.2 h.q.ha h.b0 h.so h.cz un ut av yn cm ie hs hL hX lmu2 g0x0 y2 y d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f20 Bfrk16 1 ζ h.q.hv.2 h.b0 h.so h.cz un ut uv av yn cm ie hs lmu2 xmu2 xmu g0x0 y2 y d0x0 d1x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f20 Bfrk16 2 ζ h.q.hv.2 h.b0 h.so h.cz un ut uv av yn cm ie hs rv lmu xmu g0x0 y2 y d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f20 Bfrk16 3 ζ h.q.hi h.b0 h.so h.cz un ut uv yn cm ie hs rv lmu2 xmu2 g0x0 y2 y d0x0 d1x0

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
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk8 0 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk8 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    rcases step53 r (15) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk8 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk12 18 ζ h.q.hc h.q.hX h.q.hv.2 h.b0 h.so h.cz un ut yn ie hw g0x0 wax0 wax1 wax2 d0x2 d1x0
   ·obtain ⟨d0x0,d0x1⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    rcases splitGap53 h.q.hp (by decide) (6) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk9 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d1x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 k (8) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk12 19 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.b0 h.so h.cz un ut ay ie high.eq g0x0 wax0 wax1 d0x1 d1x0 d3x0
      ·rcases step53 r (14) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f5 Bfrk5 1 h.q.ha hg high.eq wax0 d3x0 d4x0
       ·rcases splitGap53 h.q.hp (by decide) (7) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk12 20 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.b0 h.cz un ut yn g0x0 wax0 wax1 d0x1 d2x0 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk12 21 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz un ut ay high.eq g0x0 wax0 wax1 d0x1 d2x0 d5x0
     ·rcases splitGap53 h.q.hp (by decide) (7) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk6 2 h.q.he.2 hg high.eq wax0 d2x1 d2x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk7 0 h.q.hi ie hw high.eq g0x0 d2x0 d2x1 d3x0
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    rcases splitGap53 h.q.hp (by decide) (5) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk9 1 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d1x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 r (12) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk9 2 h.q.hv.1 h.q.ha h.b0 h.so hg ie high.eq wax0 d1x0 d3x0
      ·rcases splitGap53 h.q.hp (by decide) (6) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk12 22 ζ h.q.hc h.b0 h.so h.cz un ut yn la high.eq g0x0 wax0 wax1 wax2 wax3 d0x3 d2x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk12 23 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz un ut ay high.eq g0x0 wax0 wax1 wax2 wax3 d0x3 d2x0 d4x0
     ·rcases splitGap53 h.q.hp (by decide) (6) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk6 3 h.q.he.2 hg high.eq wax0 d2x1 d2x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk12 24 ζ h.q.hc h.q.hi h.b0 h.cz h.pay.pole.1 yn ie high.eq g0x0 wax0 wax1 wax2 wax3 d0x3 d2x0 d2x1 d2x5 d3x0
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases step53 r (10) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk8 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d1x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (5) with d3x0|d3x0
      ·rcases step53 w (21) with d4x0|d4x0
       ·rcases step53 i (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk9 3 h.q.he.2 h.q.hv.1 h.q.ha h.b0 hg la high.eq wax0 d3x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk12 25 ζ h.q.hc h.q.hL h.b0 h.cz un ut yn g0x0 wax1 wax2 d0x0 d0x2 d1x0 d2x0 d3x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk7 1 h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so wax0 d3x0 d4x0
      ·rcases step53 k (10) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk12 26 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.so h.cz un ut ay ie high.eq g0x0 wax0 wax1 wax2 d0x2 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk12 27 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz un ut yn g0x0 wax0 wax1 wax2 d0x2 d2x0 d3x0 d4x0
     ·rcases step53 r (12) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f5 Bfrk5 2 hg high.eq wax0 d2x1 d2x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk12 28 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pole.1 yn ie high.eq g0x0 wax0 wax1 wax2 d0x2 d2x0 d2x1 d2x5 d3x0
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk12 29 ζ h.q.hc h.q.hX h.q.he.1 h.b0 h.cz av yn ie lm high.eq high.w2 g0x0 wax0 wax1 wax2 d0x0 d1x2 d2x0
     ·rcases splitGap53 h.q.hp (by decide) (5) with d3x0|d3x0
      ·rcases step53 r (10) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk7 2 h.q.hv.1 h.q.hv.2 h.q.ha hg lm high.eq d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk12 30 ζ h.q.hc h.q.hX h.q.ha h.b0 h.cz h.pay.pole.1 ut yn high.eq g0x0 wax0 wax1 wax2 d0x0 d1x2 d2x2 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk12 31 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.b0 h.cz h.pay.pole.1 ut ay high.eq g0x0 wax0 wax1 wax2 d0x0 d1x2 d2x1 d3x0
     ·rcases step53 k (13) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk8 4 h.q.he.2 lm high.eq g0x0 wax0 d0x0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk13 0 ζ h.q.hc h.q.hX h.q.hi h.q.ha h.b0 h.cz h.pay.pole.1 ut yn hg high.eq wax0 wax1 wax2 d0x0 d1x2 d2x2 d3x0
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk8 5 h.q.hv.1 ay ie lm high.eq d2x1 d3x0
      ·rcases step53 p (71) with d4x0|d4x0
       ·rcases step53 w (22) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f10 Bfrk10 0 h.q.he.1 h.q.hv.1 ya hg ie high.eq wax0 d2x3 d3x0 d4x0 d5x0
        ·rcases step53 r (12) with d6x0|d6x0
         ·rcases step53 e (0) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk7 3 h.q.hv.1 ie lm high.eq g0x0 d5x0 d6x0 d7x0
          ·rcases splitGap53 h.q.hp (by decide) (5) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk8 6 h.q.he.2 h.q.hv.1 h.q.hv.2 ya lm high.eq d3x0 d5x0 d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk1 0 d6x0 d7x0 d8x0
         ·rcases splitGap53 h.q.hp (by decide) (6) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk13 1 ζ h.q.hc h.q.hX h.b0 h.cz h.pay.pole.1 ut ay high.eq high.w5 g0x0 wax0 wax1 wax2 d0x0 d1x2 d2x2 d6x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk13 2 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.b0 h.cz h.pay.pole.1 ut ay high.eq high.w5 g0x0 wax0 wax1 wax2 d0x0 d1x2 d7x0
       ·rcases step53 r (11) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk7 4 h.q.hv.1 h.q.hv.2 ya hg ie lm d3x0 d5x0
        ·rcases step53 k (13) with d6x0|d6x0
         ·rcases step53 e (0) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk8 7 h.q.hv.1 ie lm high.eq g0x0 wax0 d6x0 d7x0
          ·rcases splitGap53 h.q.hp (by decide) (5) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk1 1 h.q.he.2 d5x0 d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk13 3 ζ h.q.hc h.q.hX h.b0 h.cz h.pay.pole.1 ut ay high.eq high.w5 g0x0 wax0 wax1 wax2 d0x0 d1x2 d2x2 d7x0 d8x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk13 4 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.b0 h.cz h.pay.pole.1 ut ay hg high.eq wax0 wax1 wax2 d0x0 d1x2 d2x1 d6x0
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk8 5 h.q.hv.1 ay ie lm high.eq d2x1 d3x0
      ·rcases step53 p (71) with d4x0|d4x0
       ·rcases step53 w (22) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f10 Bfrk10 0 h.q.he.1 h.q.hv.1 ya hg ie high.eq wax0 d2x3 d3x0 d4x0 d5x0
        ·rcases step53 r (12) with d6x0|d6x0
         ·rcases step53 e (0) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk7 3 h.q.hv.1 ie lm high.eq g0x0 d5x0 d6x0 d7x0
          ·rcases splitGap53 h.q.hp (by decide) (5) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk8 6 h.q.he.2 h.q.hv.1 h.q.hv.2 ya lm high.eq d3x0 d5x0 d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk1 0 d6x0 d7x0 d8x0
         ·rcases splitGap53 h.q.hp (by decide) (6) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk13 1 ζ h.q.hc h.q.hX h.b0 h.cz h.pay.pole.1 ut ay high.eq high.w5 g0x0 wax0 wax1 wax2 d0x0 d1x2 d2x2 d6x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk13 2 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.b0 h.cz h.pay.pole.1 ut ay high.eq high.w5 g0x0 wax0 wax1 wax2 d0x0 d1x2 d7x0
       ·rcases step53 r (11) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk7 4 h.q.hv.1 h.q.hv.2 ya hg ie lm d3x0 d5x0
        ·rcases step53 k (13) with d6x0|d6x0
         ·rcases step53 e (0) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk8 7 h.q.hv.1 ie lm high.eq g0x0 wax0 d6x0 d7x0
          ·rcases splitGap53 h.q.hp (by decide) (5) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk1 1 h.q.he.2 d5x0 d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk13 3 ζ h.q.hc h.q.hX h.b0 h.cz h.pay.pole.1 ut ay high.eq high.w5 g0x0 wax0 wax1 wax2 d0x0 d1x2 d2x2 d7x0 d8x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk13 4 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.b0 h.cz h.pay.pole.1 ut ay hg high.eq wax0 wax1 wax2 d0x0 d1x2 d2x1 d6x0
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 Bfrk0 1 d0x4 d2x0
     ·rcases splitGap53 h.q.hp (by decide) (5) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk7 5 h.q.he.2 h.q.hv.2 hg high.eq high.w2 d0x0 d0x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk13 5 ζ h.q.hc h.q.hX h.q.hi h.b0 h.cz h.pay.pole.1 yn ie high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x5 d1x2 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk6 4 h.q.he.2 h.q.hi high.w2 d0x0 d0x1 d2x2
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk6 5 ie high.w2 d0x0 d0x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk6 5 ie high.w2 d0x0 d0x1 d2x1
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk13 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.b0 h.cz av yn ie lm high.eq high.w2 g0x0 wax0 y7 d0x0 d1x1 d2x0
      ·rcases splitGap53 h.q.hp (by decide) (5) with d3x0|d3x0
       ·rcases step53 r (10) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk7 2 h.q.hv.1 h.q.hv.2 h.q.ha hg lm high.eq d2x1 d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk13 7 ζ h.q.hc h.q.hL h.q.hX h.q.ha h.b0 h.cz h.pay.pole.1 ut yn high.eq g0x0 wax0 y7 d0x0 d1x1 d2x2 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk13 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.cz h.pay.pole.1 ut ay high.eq g0x0 wax0 y7 d0x0 d1x1 d2x1 d3x0
      ·rcases step53 k (17) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk8 8 h.q.he.2 lm high.eq g0x0 wax0 d0x0 d2x1 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk13 9 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.ha h.b0 h.cz h.pay.pole.1 ut yn hg high.eq eq7 y7 d0x0 d1x1 d2x2 d3x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk8 5 h.q.hv.1 ay ie lm high.eq d2x1 d3x0
       ·rcases step53 p (231) with d4x0|d4x0
        ·rcases step53 w (22) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f10 Bfrk10 1 h.q.he.1 h.q.hv.1 ya hg ie high.eq wax0 d2x3 d3x0 d4x0 d5x0
         ·rcases step53 r (12) with d6x0|d6x0
          ·rcases step53 e (0) with d7x0|d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk7 3 h.q.hv.1 ie lm high.eq g0x0 d5x0 d6x0 d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk13 10 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.b0 h.cz h.pay.pole.1 ut lm high.eq g0x0 wax0 y7 d0x0 d1x1 d3x0 d5x0 d7x0
          ·rcases splitGap53 h.q.hp (by decide) (6) with d7x0|d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk13 11 ζ h.q.hc h.q.hL h.q.hX h.b0 h.cz h.pay.pole.1 ut ay high.eq high.w5 g0x0 wax0 y7 d0x0 d1x1 d2x2 d6x0 d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk13 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.cz h.pay.pole.1 ut ay high.eq high.w5 g0x0 wax0 y7 d0x0 d1x1 d7x0
        ·rcases step53 r (11) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk7 4 h.q.hv.1 h.q.hv.2 ya hg ie lm d3x0 d5x0
         ·rcases step53 k (17) with d6x0|d6x0
          ·rcases step53 e (0) with d7x0|d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk8 9 h.q.hv.1 ie lm high.eq g0x0 wax0 d6x0 d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk13 13 ζ h.q.hc h.q.hL h.q.hX h.b0 h.cz h.pay.pole.1 ut ay lm high.eq g0x0 wax0 y7 d0x0 d1x1 d2x2 d5x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk13 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.cz h.pay.pole.1 ut ay hg high.eq eq7 y7 d0x0 d1x1 d2x1 d6x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk8 5 h.q.hv.1 ay ie lm high.eq d2x1 d3x0
       ·rcases step53 p (231) with d4x0|d4x0
        ·rcases step53 w (22) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f10 Bfrk10 1 h.q.he.1 h.q.hv.1 ya hg ie high.eq wax0 d2x3 d3x0 d4x0 d5x0
         ·rcases step53 r (12) with d6x0|d6x0
          ·rcases step53 e (0) with d7x0|d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk7 3 h.q.hv.1 ie lm high.eq g0x0 d5x0 d6x0 d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk13 10 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.b0 h.cz h.pay.pole.1 ut lm high.eq g0x0 wax0 y7 d0x0 d1x1 d3x0 d5x0 d7x0
          ·rcases splitGap53 h.q.hp (by decide) (6) with d7x0|d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk13 11 ζ h.q.hc h.q.hL h.q.hX h.b0 h.cz h.pay.pole.1 ut ay high.eq high.w5 g0x0 wax0 y7 d0x0 d1x1 d2x2 d6x0 d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk13 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.cz h.pay.pole.1 ut ay high.eq high.w5 g0x0 wax0 y7 d0x0 d1x1 d7x0
        ·rcases step53 r (11) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk7 4 h.q.hv.1 h.q.hv.2 ya hg ie lm d3x0 d5x0
         ·rcases step53 k (17) with d6x0|d6x0
          ·rcases step53 e (0) with d7x0|d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk8 9 h.q.hv.1 ie lm high.eq g0x0 wax0 d6x0 d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk13 13 ζ h.q.hc h.q.hL h.q.hX h.b0 h.cz h.pay.pole.1 ut ay lm high.eq g0x0 wax0 y7 d0x0 d1x1 d2x2 d5x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk13 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.cz h.pay.pole.1 ut ay hg high.eq eq7 y7 d0x0 d1x1 d2x1 d6x0
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 Bfrk0 1 d0x4 d2x0
      ·rcases splitGap53 h.q.hp (by decide) (5) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk7 5 h.q.he.2 h.q.hv.2 hg high.eq high.w2 d0x0 d0x1 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk13 15 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.b0 h.cz h.pay.pole.1 yn ie high.eq g0x0 wax0 y7 d0x0 d0x1 d0x5 d1x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk6 4 h.q.he.2 h.q.hi high.w2 d0x0 d0x1 d2x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk6 5 ie high.w2 d0x0 d0x1 d2x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk6 5 ie high.w2 d0x0 d0x1 d2x1
    ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk13 16 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.cz un ut yn lm high.eq high.w2 g0x0 wax1 ge8 d0x0 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk13 17 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.b0 h.cz h.pay.pole.1 yn ie high.eq high.w2 g0x0 wax1 ge8 d0x0 d0x1 d0x5 d1x1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk13 18 ζ h.q.hL h.q.hX h.q.hi h.b0 h.so h.cz un ut yn ie lm la high.eq high.w2 g0x0 g0x1 y y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk13 19 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.so h.cz un ut yn ie la high.eq g0x0 g0x1 y y2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk13 20 ζ h.q.hi h.b0 h.so h.cz un ut yn ie lm la high.w2 g0x0 g0x1 y y2 d0x0 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk13 21 ζ h.q.hL h.q.hX h.q.hi h.b0 h.cz un ut uv ay ie high.eq high.w2 high.w5 g0x0 g0x1 y y2 d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk13 22 ζ h.q.hL h.q.hX h.q.hi h.b0 h.so h.cz un ut av yn cm ie lm high.eq high.w2 g0x1 y y2
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLedger65_s4_high_01
