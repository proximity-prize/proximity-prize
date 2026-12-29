import Mathlib.Tactic.Linarith
import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Rates85CompatibleRows67
import ProximityPrize.SubmissionBinaryLower.Rates85EdgePrice70
import ProximityPrize.SubmissionBinaryLower.Rates85PayCore85
import ProximityPrize.SubmissionBinaryLower.Rates85TMoveShape69
set_option Elab.async false
set_option linter.all false
noncomputable section
open ProximityPrize.SubmissionBinaryLower.uiD
private theorem jLb {a b:ℤ} (u:a<b→False):b≤a:=Int.not_lt.mp u
section ProofsEarlyJoint70
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uB7x:MixRules62 .aux 16 ⟨50000003000,50000003000,-47214168786,20573774918,18453357118,-39027116036,-5818416474,0,4707940323,5000,0,50000006000,-16147732412,2652531269,1562500000,541274433,182509688⟩ 442088528:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,auxSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨Q,j,a6,b8⟩|⟨Q,j⟩|⟨Q,j⟩|⟨Q,j⟩|⟨Q,j⟩
  ·rcases uqn (mix) Q (by decide) with ⟨F,S,l,a8⟩|⟨F,S,l,a8,b7⟩
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.hv.1,h.q.hs,h.cz,un,ut,ezr,erz,Q,j,a6,b8,a8]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.hv.1,h.q.hs,un,ut,ezr,erz,Q,j,a6,b8,a8,b7]
  ·rcases uhz (mix) Q (by decide) with ⟨F,S⟩|⟨F,S,l⟩
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.cz,h.oddLimit,un,ut,yn,ezr,erz,Q,j,S]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.oddLimit,un,ut,yn,ezr,erz,Q,j,S,l]
  ·obtain ⟨F,S⟩:=ugc (mix) Q (by decide)
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.cz,h.oddLimit,re,un,ut,yn,erz,Q,j,S]
  ·obtain ⟨F,S⟩:=ugT (mix) Q (by decide)
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.cz,h.oddLimit,re,un,ut,yn,erz,Q,j,S]
  ·rcases uqo (mix) Q (by decide) with ⟨F,S,l⟩|⟨F,S,l⟩|⟨F,S⟩
   ·obtain A|A:=h.byR74 1
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ez,kwz,Q,A]
    ·rcases h.ucJ with ⟨I,N⟩|⟨I,N⟩|⟨I,N,W,o⟩|⟨I,N,W,o⟩|⟨I,N,W,o⟩|⟨I,N,W,o⟩|⟨I,N,W,o⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,uk,ez,kz,Q,j,S,l,A,I]
     ·obtain J|J:=ubS (ubj a) (by decide) 0
      ·rcases h.vCases with V|⟨V,a5,d0,d1,d2,c7⟩
       ·obtain s|s:=step53 w 0
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hi,h.q.hK,h.cz,h.pay.pole.1,ut,j,F,S,l,A,V,s]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hK,h.cz,h.pay.pole.1,ut,ay,ez,j,S,l,A,N,J,V,s]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv V
        linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hi,h.cz,h.pay.pole.1,kz,Q,j,S,l,A,V,c7,ve]
      ·obtain V|V:=step53 w 0
       ·rcases h.vCases with s|⟨s,b4,c2,c3,c4,c0⟩
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hi,h.q.hK,h.cz,h.pay.pole.1,ut,j,F,S,l,A,V,s]
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv s
         linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ya,J,b4]
       ·obtain s|s:=step53 k 0
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pole.1,ut,ez,Q,j,S,l,V,s]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,ez,Q,j,S,l,V,s]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,ez,Q,j,S,l,N,W]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,ez,Q,j,S,l,N,W]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,ez,Q,j,S,l,N,W]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,ez,Q,j,S,l,N,W]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,ez,Q,j,S,l,N,W]
   ·obtain A|A:=h.byR74 1
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ez,kwz,Q,A]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,un,ut,ez,j,F,S,l,A]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,ez,kwz,j,F,S]

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[ubq,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨Q,j⟩|⟨Q,j⟩|⟨Q,j,a6⟩|⟨Q,j,a6⟩|⟨Q,j⟩
  ·rcases ulh (ucN mix hp) Q (by decide) with ⟨F,S⟩|⟨F,S,l⟩
   ·rcases hf with A|A
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hK,h.b0,h.so,h.cz,un,ut,uv,cm,hg,j,S,A]
    ·obtain I|I:=step53 k 6
     ·obtain J|J:=step53 i 0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,cm,hg,j,S,A,I,J]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,cm,hg,Q,j,S,A,J]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,av,cm,hg,Q,j,S,A,I]
   ·rcases hf with A|A
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,cm,hg,j,F,l,A]
    ·obtain I|I:=step53 k 6
     ·obtain J|J:=step53 i 0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,F,A,I,J]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,cm,hg,Q,j,l,A,J]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,av,cm,hg,Q,j,l,A,I]
  ·rcases h.far1 hg more Q with F|F
   ·obtain ⟨A,a2,a4⟩:=uet (ucN mix hp) Q (by decide)
    rcases hf with I|I
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,cm,hg,Q,j,F,a4,I]
    ·obtain J|J:=step53 w 14
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,av,cm,hg,Q,j,F,a4,I,J]
     ·rcases h.bucket hg with V|⟨V,a5⟩|⟨V,a5⟩|⟨V,a5⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,un,ut,her,Q,j,F,a4,J,V]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,Q,j,F,a4,I,V,a5]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,Q,j,F,a4,I,V,a5]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,Q,j,F,a4,I,V,a5]
   ·rcases h.bucket hg with A|⟨A,a2⟩|⟨A,a2⟩|⟨A,a2⟩
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[F,A]
    ·obtain ⟨I,N,W⟩:=uet (ucN mix hp) Q (by decide)
     linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,gr,Q,j,F,a2,W]
    ·obtain ⟨I,N,W⟩:=uet (ucN mix hp) Q (by decide)
     linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,gr,Q,j,A,a2,W]
    ·rcases hf with I|I
     ·obtain ⟨J,b2,a9⟩:=uet (ucN mix hp) Q (by decide)
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,Q,j,A,a2,I,a9]
     ·obtain ⟨J,b2,a9⟩:=uet (ucN mix hp) Q (by decide)
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,Q,j,A,a2,I,a9]
  ·rcases umh (ucN mix hp) Q (by decide) with ⟨F,S,l⟩|⟨F,S⟩
   ·rcases hf with A|A
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,cm,hg,Q,a6,S,l,A]
    ·rcases h.vCases with I|⟨I,N,W,o,b3,b6⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.cz,un,ut,cm,ef,her,Q,a6,S,l,A,I]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,cm,hg,a6,F,S,l,A,I,N,b6]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,un,ut,uv,cm,gr,her,hw,a6,F,S]
  ·obtain ⟨F,S⟩:=uqh (ucN mix hp) Q (by decide)
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,un,ut,uv,cm,gr,her,hw,Q,a6,S]
  ·obtain ⟨F,S⟩:=uqi (ucN mix hp) Q (by decide)
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,un,ut,uv,cm,gr,her,hw,Q,j,S]

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain O|O:=h.step hg
  ·specialize eqn2 O
   simp only[ubq,auxSpec] at eqn2
   specialize eqn O
   simp only[Mode53.spec,ubL,ubM] at eqn
   obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
   have nu2:=nu
   have lmu2:=lmu
   have xmu2:=xmu
   have nuq2:=nuq
   rcases u1e eqn eqn2 um67 ur67 (by decide) with ⟨⟨K,U⟩,eqn2⟩|⟨⟨K,U,B,a3⟩,eqn2⟩|⟨⟨K,U,B,a3⟩,eqn2⟩|⟨⟨K,U,B⟩,eqn2⟩
   ·obtain F|F:=nu2
    ·rcases nu with A|A
     ·obtain ⟨I,N⟩:=eqn2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,hg,hk,hL,hX,U,F,I,N]
     ·obtain ⟨I,N⟩:=eqn2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,hg,hk,hL,hX,K,U,A,N]
    ·rcases nu with A|A
     ·obtain ⟨I,N⟩:=eqn2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,hg,hk,hL,hX,U,F,I,N]
     ·obtain ⟨I,N⟩:=eqn2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,hg,hk,hL,hX,U,F,I,N]
   ·obtain F|F:=nu2
    ·rcases nu with A|A
     ·obtain ⟨I,N,W,o⟩:=eqn2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,hg,hk,U,B,a3,F,I,o]
     ·obtain ⟨I,N,W,o⟩:=eqn2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,hg,hk,K,U,B,a3,A,o]
    ·rcases nu with A|A
     ·obtain ⟨I,N,W,o⟩:=eqn2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,hg,hk,U,B,a3,F,I,o]
     ·obtain ⟨I,N,W,o⟩:=eqn2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,hg,hk,U,B,a3,F,I,o]
   ·obtain F|F:=nu2
    ·rcases nu with A|A
     ·obtain ⟨I,N,W,o⟩:=eqn2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,hg,hk,U,B,a3,F,I,o]
     ·obtain ⟨I,N,W,o⟩:=eqn2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,hg,hk,U,B,a3,F,I,o]
    ·rcases nu with A|A
     ·obtain ⟨I,N,W,o⟩:=eqn2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,hg,hk,K,U,B,a3,A,o]
     ·obtain ⟨I,N,W,o⟩:=eqn2
      obtain J|J:=h.byR74 3
      ·obtain V|V:=step53 w 5
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.2,h.cz,un,ut,hg,hk,U,B,a3,F,I,o,J,V]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,hs,J,V]
      ·obtain V|V:=step53 w 4
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.cz,un,ut,uv,ie,hk,O,U,B,a3,o,J,V]
       ·rcases h.vCases with s|⟨s,b4,c2,c3,c4,c0⟩
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,hk,O,U,B,a3,o,J,s]
        ·have vr:=hv s
         linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pole.1,hk,O,U,B,a3,o,V,s,c0]
   ·obtain F|F:=nu2
    ·rcases nu with A|A
     ·obtain ⟨I,N,W⟩:=eqn2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,un,ut,av,ue,hg,hk,lmu2,xmu2,B,F,W]
     ·obtain ⟨I,N,W⟩:=eqn2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,un,ut,av,ue,hg,hk,lmu2,xmu2,B,F,W]
    ·rcases nu with A|A
     ·obtain ⟨I,N,W⟩:=eqn2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,un,ut,av,ue,hg,hk,lmu,xmu,B,A,W]
     ·obtain ⟨I,N,W⟩:=eqn2
      rcases h.vCases with J|⟨J,b2,a9,b9,c5,b5⟩
      ·rcases uca nuq2 with V|⟨V,a5⟩
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,hk,O,K,U,B,F,W,J,V]
       ·rcases uca nuq with s|⟨s,b4⟩
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,hk,O,K,U,B,A,W,J,s]
        ·obtain a0|a0:=step53 w 0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.hr,h.cz,re,un,ut,hk,O,K,U,B,W,J,a0]
         ·obtain a1|a1:=step53 i 0
          ·obtain a7|a7:=step53 k 0
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.b0,h.so,a0,a1,a7]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.cz,un,ut,hk,O,K,U,B,W,J,a0,a7]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.b0,h.so,h.cz,re,un,ut,hk,O,K,U,B,W,J,a1]
      ·have vr:=hv J
       rcases uca nuq2 with V|⟨V,a5⟩
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,hk,O,K,U,B,F,W,J,b5,V]
       ·rcases uca nuq with s|⟨s,b4⟩
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,hk,O,K,U,B,A,W,J,b5,s]
        ·obtain a0|a0:=h.byR74 0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,vr,a0]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,hk,O,K,U,B,W,J,b5,a0]
  ·have y2:=rest2 (by omega)
   simp only[ubq,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   obtain F|F:=nu2
   ·rcases nu with A|A
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,cm,hs,hX,lmu2,xmu2,O,y2,y,F,A]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,ue,cm,hk,lmu2,xmu2,O,y2,y,F,A]
   ·rcases nu with A|A
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,re,un,ut,cm,hk,lmu,xmu,O,y2,y,F,A]
    ·rcases h.bucket hg with I|⟨I,N⟩|⟨I,N⟩|⟨I,N⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[O,I]
     ·rcases h.vCases with J|⟨J,b2,a9,b9,c5,b5⟩
      ·rcases uca nuq2 with V|⟨V,a5⟩
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,hk,lmu2,xmu2,O,y2,y,F,A,N,J,V]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,ue,hk,xmu2,O,y2,y,A,N,J,V,a5]
      ·have vr:=hv J
       rcases uca nuq2 with V|⟨V,a5⟩
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,hk,lmu2,xmu2,O,y2,y,F,A,N,J,b5,V]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,hk,xmu2,O,y2,y,A,N,J,b5,vr,V,a5]
     ·rcases h.vCases with J|⟨J,b2,a9,b9,c5,b5⟩
      ·rcases uca nuq2 with V|⟨V,a5⟩
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,hk,lmu2,xmu2,y2,y,F,A,I,N,J,V]
       ·rcases uca nuq with s|⟨s,b4⟩
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,hk,xmu2,y2,y,A,I,N,J,V,a5,s]
        ·obtain a0|a0:=step53 w 0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.q.hr,h.cz,re,un,ut,hk,xmu,y2,y,I,N,J,V,a5,b4,a0]
         ·obtain a1|a1:=step53 i 0
          ·obtain a7|a7:=step53 k 0
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.b0,h.so,a0,a1,a7]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.cz,un,ut,hk,xmu,y2,y,I,N,J,V,a5,b4,a0,a7]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.b0,h.so,h.cz,re,un,ut,hk,xmu,y2,y,I,N,J,V,a5,b4,a1]
      ·have vr:=hv J
       rcases uca nuq2 with V|⟨V,a5⟩
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,hk,lmu2,xmu2,y2,y,F,A,I,N,J,b5,V]
       ·rcases uca nuq with s|⟨s,b4⟩
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,hk,xmu2,y2,y,A,I,N,J,b5,V,a5,s]
        ·obtain a0|a0:=h.byR74 0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,vr,a0]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,hk,xmu,y2,y,I,N,J,b5,V,a5,b4,a0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,ue,cm,hk,rv,lmu2,xmu2,y2,y,F,A,N]

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY pw85
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with O|⟨O,b1⟩|⟨O,b1⟩|⟨O,b1⟩
  ·have extra:=mainY O
   simp only[Main,ubq,auxSpec] at extra
   specialize one O
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨K,U,B,a3⟩|⟨K,U,B⟩|⟨K,U,B⟩|⟨K,U⟩|⟨K,U,B,a3⟩|⟨K,U,B⟩|⟨K,U,B,_⟩|⟨K,U⟩
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,K]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,K]
   ·obtain ⟨F,S,l⟩:=uqj (extra) K (by decide)
    obtain A|A:=step53 r 15
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,K,A]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,un,ut,hw,O,K,U,B,l,A]
   ·obtain ⟨F,S⟩:=uqk (extra) K (by decide)
    obtain A|A:=h.byR74 6
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,K,A]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,un,ut,hg,la,high.eq,K,U,S,A]
   ·obtain ⟨F,S,l,a8⟩:=uql (extra) K (by decide)
    linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,un,ut,hg,la,high.eq,K,U,B,a3,a8]
   ·obtain ⟨F,S,l⟩:=uqm (extra) K (by decide)
    obtain A|A:=step53 r 10
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,K,A]
    ·obtain I|I:=step53 w 21
     ·obtain J|J:=step53 i 0
      ·obtain V|V:=h.byR74 5
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.ha,h.b0,hg,la,high.eq,K,J,V]
       ·rcases h.vCases with s|⟨s,b4,c2,c3,c4,c0⟩
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.cz,un,ut,O,K,U,B,l,I,V,s]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hi,h.cz,h.pay.pole.1,ie,high.eq,O,K,U,B,l,V,s,b4,c0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.cz,un,ut,O,K,U,B,l,A,I,J]
     ·rcases h.ueM high with ⟨J,b2⟩|J|⟨J,b2,a9,b9⟩|⟨J,b2,a9,b9⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,av,ie,high.eq,O,K,U,B,l,I,J]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.b0,h.so,high.eq,O,K,I,J]
      ·obtain V|V:=h.byR74 5
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,hg,high.eq,b2,a9,V]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pole.1,ut,O,K,U,B,l,I,V]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pole.1,ut,hg,high.eq,K,U,B,l,I,a9]
   ·obtain ⟨F,S,l,_⟩:=uiO (extra) K (by decide)
    rcases h.vCases with A|⟨A,a2,a4,c8,c9,c6⟩
    ·rcases h.ubv high with ⟨I,N⟩|⟨I,N,W,o⟩|⟨I,N,W,o⟩|⟨I,N,W,o,b3⟩|⟨I,N,W,o,b3⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.cz,av,lm,high.eq,O,K,U,B,l,A,I]
     ·obtain J|J:=step53 k 13
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.ha,h.cz,h.pay.pole.1,ut,lm,high.eq,O,K,U,B,l,A,W,J]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.cz,h.pay.pole.1,ut,high.eq,O,K,U,B,l,A,J]
     ·obtain J|J:=step53 k 13
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,lm,high.eq,O,K,A,N,J]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.cz,h.pay.pole.1,ut,high.eq,O,K,U,B,l,A,J]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.cz,h.pay.pole.1,ut,lm,high.eq,O,K,U,B,l,A,N]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.cz,h.pay.pole.1,ut,lm,high.eq,O,K,U,B,l,A,N]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.cz,h.pay.pole.1,high.eq,high.w2,O,K,U,B,l,A,a2,c6]
   ·rcases se O K with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨F,S⟩:=ued (extra) K (by decide)
     linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,un,ut,av,lm,high.eq,high.w2,O,K,y7,S]
    ·obtain ⟨F,S⟩:=ued (extra) K (by decide)
     linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,un,ut,av,lm,high.eq,high.w2,O,U,ge8,S]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,auxSpec] at y2
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,un,ut,av,lm,la,high.eq,high.w2,O,b1,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,auxSpec] at y2
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,un,ut,av,lm,la,high.eq,high.w2,O,b1,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,auxSpec] at y2
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,un,ut,av,lm,la,high.eq,high.w2,O,b1,y,y2]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsEarlyJoint70

section ProofsLedger65_s4_high_01
namespace ProximityPrize.SubmissionBinaryLower
















private def Yv:FQ.R:=.eq QtR QUJ
private def Yw:FQ.R:=.le Qid W2V

private abbrev Y6:List FQ.C:=[⟨[XeA,Xdt],[1,1]⟩,⟨[Zh,Vi],[1,1]⟩]
private theorem Y4:FQ.allOk 1 Y6=true:=by decide +kernel
private abbrev Y7:List FQ.C:=[⟨[.le Q5 QkT,Qa3,.le Zx3 WN],[1,1,1]⟩,⟨[QbV,VrW,Xfa],[1,1,1]⟩]
private theorem Y0:FQ.allOk 2 Y7=true:=by decide +kernel
private abbrev Je:List FQ.C:=[⟨[XFk,.eq QiB Qr1,ZRa,Qkr,QmO,.le QI QtO],[12,1,6,(-6),2,10]⟩,⟨[Wz,XFk,WES,Vro,Vsp,Vuc],[4,8,(-4),1,4,8]⟩,⟨[XFk,WES,.eq QiB W3d,Qkr,QmO,.le QI QkT],[12,(-6),1,(-6),2,10]⟩]
private theorem Y5:FQ.allOk 5 Je=true:=by decide +kernel
private abbrev Jf:List FQ.C:=[⟨[Qk,QvV,QLb,VbQ,Wxv],[4,4,4,1,4]⟩,⟨[Qk,QvV,QLb,Vtt,ZSA],[4,4,4,1,4]⟩,⟨[Qc3,ZRx,QRv,.eq QJW QPQ,ZH,QnH,.le Qhe Zgc],[10,12,(-6),1,(-6),2,10]⟩,⟨[Qc3,ZRx,QRv,.eq QJW QUJ,ZH,QnH,.le Qhe Zx8],[10,12,(-6),1,(-6),2,10]⟩,⟨[Xo,Qa,Qdm,Qax,Vd,Qll],[2,1,1,(-3),1,1]⟩,⟨[Qew,Qdm,Qax,Vd,Qk9],[1,1,(-5),1,1]⟩]
private theorem YY:FQ.allOk 6 Jf=true:=by decide +kernel
private abbrev Jg:List FQ.C:=[⟨[Qa,Qew,.le (.add QJ Q1) QW,Qhj,ZQC,Qax,Vd,.le ZUM Qid],[2,2,1,1,2,(-2),1,2]⟩,⟨[We,Qj,Qp,Qk,QcZ,Zc6,WPJ,Vmz],[4,14,6,2,2,1,4,6]⟩,⟨[Qk,Xe,Qi,Wfe,QkY,Qhj,ZuY,VoW],[3,3,5,6,1,(-1),1,9]⟩,⟨[Qk,Qew,QkY,Qhj,ZQC,Qo8,VoX,Qb2],[3,3,1,3,2,3,3,2]⟩,⟨[Qk,Xe,Wkz,Wfe,Qew,Zdl,Zve,.le QJ Qqo],[3,2,3,4,1,1,3,6]⟩,⟨[Xo,Xe,Wfe,Qhj,Qdm,Qax,Vd,Yw],[3,1,2,(-1),1,(-5),(-1),3]⟩]
private theorem YX:FQ.allOk 7 Jg=true:=by decide +kernel
private abbrev Jh:List FQ.C:=[⟨[Qj,Qp,Qo,Qk,Qb8,QLh,Qf9,QiQ,Xdj],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[Qj,Qp,Qo,Qk,Qb8,QLh,Qf9,QiQ,Xdk],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[Qj,Qp,Qo,Qk,Qb8,QLh,QiQ,Vrx,VuA],[14,6,6,2,2,12,(-6),1,10]⟩,⟨[Qj,Qp,Qo,Qk,Qb8,QLh,QiQ,Zuf,ZSS],[14,6,6,2,2,12,(-6),1,10]⟩,⟨[Qd4,QEL,Qtp,W0z,WOo,WP,QhH,ZeF],[14,4,12,8,(-3),6,6,12]⟩,⟨[Qk,QWQ,Qew,QA7,Qsj,Qk9,Wbn],[3,1,3,1,2,2,1]⟩,⟨[Xo,Qk,Xe,QUs,QA7,Qsj,XFx,Qo8,Yw],[3,3,3,1,1,2,1,2,4]⟩,⟨[Qk,Qgw,QEL,Qtp,W0z,WOo,ZeF,Qg3],[12,12,4,12,8,(-3),12,8]⟩,⟨[Qd4,QEL,Qtp,W0z,Zvs,WP,QhH,XfD],[14,4,12,8,3,6,6,12]⟩,⟨[Qk,Qgw,QEL,Qtp,W0z,Zvs,XfD,Qg3],[12,12,4,12,8,3,12,8]⟩]
private theorem YV:FQ.allOk 8 Jh=true:=by decide +kernel
private abbrev Ji:List FQ.C:=[⟨[We,Qj,Qp,QM,Qk,QcZ,WaW,Qmo,XEc,Vcf],[10,14,6,6,2,2,12,(-6),1,10]⟩,⟨[We,Qj,Qp,QM,Qk,QcZ,WaW,Qmo,Yv,WPJ],[10,14,6,6,2,2,12,(-6),1,10]⟩,⟨[Qj,QM,Qk,QcZ,WaW,Qnk,Qmo,Yv,.le Zx3 WD,Vuz],[14,6,2,2,12,6,(-6),1,6,16]⟩,⟨[We,Qj,QM,Qk,WaW,QGk,Qmo,Zc6,WPJ,Zh],[8,8,4,4,12,2,(-6),1,10,8]⟩]
private theorem Y3:FQ.allOk 9 Ji=true:=by decide +kernel
private abbrev Y8:List FQ.C:=[⟨[Qw,Qk,Wbo,WaW,Qgw,QsG,WOo,ZSk,ZdY,Vu1,XGJ],[19,21,45,80,21,(-40),(-10),1,45,1,100]⟩,⟨[Qw,Qk,Wbo,WaW,Qgw,QsG,Zvs,ZSk,ZdY,VuZ,XGJ],[19,21,45,80,21,(-40),10,1,45,1,100]⟩]
private theorem Y1:FQ.allOk 10 Y8=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uBb7:MixRules62 .psi 16 ⟨100004,164626,-258036,58625,70402,-129016,-41375,4,11102,158043,0,143526,-35663,4,3129,499,610⟩ 2694:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d3:=h.q.hc
  have d4:=h.q.hi
  have d6:=h.q.hL
  have d7:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨Q,j,a6,b8⟩|⟨Q,j⟩|⟨Q,j⟩|⟨Q,j⟩|⟨Q,j⟩
  ·rcases uqn (mix) Q (by decide) with ⟨F,S,l,a8⟩|⟨F,S,l,a8,b7⟩;linarith only[d3,d7,d4,h.q.hs,h.b0,h.cz,un,ut,yn,ezr,erz,Q,j,a6,b8,a8];linarith only[d3,d7,d4,h.q.hs,h.b0,un,ut,yn,ezr,erz,Q,j,a6,b8,a8,b7]
  ·rcases uhz (mix) Q (by decide) with ⟨F,S⟩|⟨F,S,l⟩;linarith only[d3,d6,h.q.hX,d7,d4,h.q.hv.1,h.b0,h.cz,un,ut,yn,ezr,erz,Q,j,S];linarith only[d3,d6,h.q.hX,d7,d4,h.q.hv.1,h.b0,un,ut,yn,ezr,erz,Q,j,S,l]
  ·obtain ⟨F,S⟩:=ugc (mix) Q (by decide)
   linarith only[d3,d6,h.q.hX,d7,d4,h.q.hr,h.b0,h.cz,un,ut,yn,ezr,erz,Q,j,S]
  ·obtain ⟨F,S⟩:=ugT (mix) Q (by decide)
   linarith only[d3,d6,h.q.hX,d7,d4,h.q.hr,h.b0,h.cz,un,ut,yn,ezr,erz,Q,j,S]
  ·rcases uqo (mix) Q (by decide) with ⟨F,S,l⟩|⟨F,S,l⟩|⟨F,S⟩;obtain A|A:=h.byR74 1;exact jLb fun D=>FQ.f6 YY 0 h.q.hv.1 ez kwz Q A;linarith only[d3,d6,d4,h.b0,h.so,h.cz,un,ut,yn,ez,kz,Q,j,S,l,A];linarith only[d3,d6,h.q.hX,h.q.he.2,d4,h.b0,un,ut,yn,ez,kz,kwz,Q,j,S,l];obtain A|A:=h.byR74 3;exact jLb fun D=>FQ.f6 YY 1 h.q.hv.1 ez kwz F A;linarith only[d3,d6,h.q.hX,d4,h.b0,h.so,h.cz,un,ut,yn,ez,kz,j,F,S,A]

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d3:=h.b0
  have d4:=h.cz
  have d5:=h.q.hX
  have d6:=h.q.hL
  have d7:=h.so
  have d8:=h.q.he.2
  have d9:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[ubq,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨Q,j⟩|⟨Q,j⟩|⟨Q,j,a6⟩|⟨Q,j,a6⟩|⟨Q,j⟩
  ·rcases ulh (ucN mix hp) Q (by decide) with ⟨F,S⟩|⟨F,S,l⟩;rcases hf with A|A;linarith only[d6,d5,d8,h.q.hK,d3,d7,d4,un,ut,uv,yn,cm,hg,ie,j,S,A];linarith only[d6,d5,d8,h.q.ha,d3,d7,d4,un,ut,av,yn,cm,hg,ie,Q,j,S,A];rcases hf with A|A;linarith only[d6,d5,d8,d3,d7,d4,un,ut,uv,yn,cm,hg,ie,Q,j,l,A];linarith only[d6,d5,d8,h.q.ha,d3,d7,d4,un,ut,av,yn,cm,hg,ie,Q,j,l,A]
  ·rcases h.far1 hg more Q with F|F
   ·obtain ⟨A,a2,a4⟩:=uet (ucN mix hp) Q (by decide)
    rcases hf with I|I;linarith only[d6,d8,d3,d7,d4,un,ut,uv,yn,cm,hg,ie,Q,j,F,a4,I];linarith only[d6,d8,h.q.hv.1,d3,d7,d4,un,ut,av,yn,cm,hg,ie,Q,j,F,a4,I]
   ·rcases h.bucket hg with A|⟨A,a2⟩|⟨A,a2⟩|⟨A,a2⟩
    ·exact jLb fun D=>FQ.f1 Y4 0 F A
    ·obtain ⟨I,N,W⟩:=uet (ucN mix hp) Q (by decide)
     linarith only[d6,d5,d9,d3,d7,d4,un,ut,uv,yn,ie,gr,Q,j,F,a2,W]
    ·obtain ⟨I,N,W⟩:=uet (ucN mix hp) Q (by decide)
     linarith only[d6,d5,d9,d3,d7,d4,un,ut,uv,yn,ie,gr,Q,j,A,a2,W]
    ·rcases hf with I|I
     ·obtain ⟨J,b2,a9⟩:=uet (ucN mix hp) Q (by decide)
      linarith only[d6,d5,d8,d3,d7,d4,un,ut,uv,yn,ie,Q,j,A,a2,I,a9]
     ·obtain ⟨J,b2,a9⟩:=uet (ucN mix hp) Q (by decide)
      linarith only[d6,d5,d8,h.q.ha,d3,d7,d4,un,ut,av,yn,ie,Q,j,A,a2,I,a9]
  ·rcases umh (ucN mix hp) Q (by decide) with ⟨F,S,l⟩|⟨F,S⟩;rcases hf with A|A;linarith only[d5,d8,d3,d7,d4,un,ut,uv,yn,cm,hg,ie,a6,F,S,l,A];rcases h.vCases with I|⟨I,N,W,o,b3,b6⟩;linarith only[d5,h.q.he.1,d9,d3,d4,un,ut,yn,cm,hg,ef,gr,Q,a6,S,l,I];obtain J|J:=step53 r 17;exact jLb fun D=>FQ.f5 Y5 0 hg F A N o J;linarith only[d5,d9,d3,d7,d4,h.pay.pole.1,yn,cm,ie,a6,F,S,l,A,I,N,b6,J];rcases hf with A|A;linarith only[d6,d5,d8,d3,d7,d4,un,ut,uv,yn,cm,hg,ie,j,a6,S,A];linarith only[d6,d5,d9,d3,d4,un,ut,uv,av,yn,cm,ie,her,hw,a6,F,S,A]
  ·obtain ⟨F,S⟩:=uqh (ucN mix hp) Q (by decide)
   linarith only[d6,d5,d9,d3,d4,un,ut,uv,yn,cm,ie,gr,her,hw,Q,a6,S]
  ·obtain ⟨F,S⟩:=uqi (ucN mix hp) Q (by decide)
   linarith only[d6,d5,d9,d3,d4,un,ut,uv,yn,cm,ie,gr,her,hw,Q,j,S]

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d3:=h.b0
  have d4:=h.so
  have d5:=h.cz
  have d6:=h.q.hc
  have d7:=h.q.he.2
  have d8:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain O|O:=h.step hg
  ·specialize eqn2 O
   simp only[ubq,psiSpec] at eqn2
   specialize eqn O
   simp only[Mode53.spec,ubL,ubM] at eqn
   obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
   have nu2:=nu
   have lmu2:=lmu
   have xmu2:=xmu
   have nuq2:=nuq
   rcases uz3 eqn eqn2 um67 ur67 (by decide) with ⟨⟨K,U⟩,eqn2⟩|⟨⟨K,U,B,a3⟩,eqn2⟩|⟨⟨K,U,B,a3⟩,eqn2⟩|⟨⟨K,U,B⟩,eqn2⟩
   ·obtain F|F:=nu2
    ·rcases nu with A|A
     ·obtain ⟨I,N⟩:=eqn2
      linarith only[d6,d7,d8,d3,d4,d5,un,ut,av,yn,hg,ie,hs,hL,hX,U,F,I,N]
     ·obtain ⟨I,N⟩:=eqn2
      linarith only[d6,d7,d3,d4,d5,un,ut,uv,yn,hg,ie,hs,hL,hX,K,U,A,N]
    ·rcases nu with A|A
     ·obtain ⟨I,N⟩:=eqn2
      linarith only[d6,d7,d3,d4,d5,un,ut,uv,yn,hg,ie,hs,hL,hX,U,F,I,N]
     ·obtain ⟨I,N⟩:=eqn2
      linarith only[d6,d7,d3,d4,d5,un,ut,uv,yn,hg,ie,hs,hL,hX,U,F,I,N]
   ·obtain F|F:=nu2
    ·rcases nu with A|A
     ·obtain ⟨I,N,W,o⟩:=eqn2
      linarith only[d6,d7,d8,d3,d4,d5,un,ut,av,yn,hg,ie,hs,U,B,a3,F,I,o]
     ·obtain ⟨I,N,W,o⟩:=eqn2
      linarith only[d6,d7,d3,d4,d5,un,ut,uv,yn,hg,ie,hs,K,U,B,a3,A,o]
    ·rcases nu with A|A
     ·obtain ⟨I,N,W,o⟩:=eqn2
      linarith only[d6,d7,d3,d4,d5,un,ut,uv,yn,hg,ie,hs,U,B,a3,F,I,o]
     ·obtain ⟨I,N,W,o⟩:=eqn2
      linarith only[d6,d7,d3,d4,d5,un,ut,uv,yn,hg,ie,hs,U,B,a3,F,I,o]
   ·obtain F|F:=nu2
    ·rcases nu with A|A
     ·obtain ⟨I,N,W,o⟩:=eqn2
      linarith only[d6,d7,d8,d3,d4,d5,un,ut,av,yn,hg,ie,hs,U,B,a3,F,I,o]
     ·obtain ⟨I,N,W,o⟩:=eqn2
      linarith only[d6,d7,d8,d3,d4,d5,un,ut,av,yn,hg,ie,hs,U,B,a3,F,I,o]
    ·rcases nu with A|A
     ·obtain ⟨I,N,W,o⟩:=eqn2
      linarith only[d6,d7,d8,d3,d4,d5,un,ut,av,yn,hg,ie,hs,K,U,B,a3,A,o]
     ·obtain ⟨I,N,W,o⟩:=eqn2
      linarith only[d6,d7,d3,d4,d5,un,ut,uv,yn,hg,ie,hs,U,B,a3,F,I,o]
   ·obtain F|F:=nu2
    ·rcases nu with A|A
     ·obtain ⟨I,N,W⟩:=eqn2
      linarith only[d6,h.q.hi,d8,h.q.hs,d3,d4,d5,un,ut,yn,ie,hs,rv,lmu2,xmu2,O,B,F,W]
     ·obtain ⟨I,N,W⟩:=eqn2
      linarith only[d6,h.q.hi,d8,h.q.hs,d3,d4,d5,un,ut,yn,ie,hs,rv,lmu2,xmu2,O,B,F,W]
    ·rcases nu with A|A
     ·obtain ⟨I,N,W⟩:=eqn2
      linarith only[d6,h.q.hi,d8,h.q.hs,d3,d4,d5,un,ut,yn,ie,hs,rv,lmu,xmu,O,B,A,W]
     ·obtain ⟨I,N,W⟩:=eqn2
      linarith only[d6,h.q.hi,h.q.hs,d3,d4,d5,un,ut,yn,ie,hs,rv,O,K,U,B,W]
  ·have y2:=rest2 (by omega)
   simp only[ubq,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   obtain F|F:=nu2;rcases nu with A|A;linarith only[h.q.hv.2,d8,d3,d4,d5,un,ut,av,yn,cm,ie,hs,hL,hX,lmu2,O,y2,y,F,A];linarith only[h.q.hv.2,d3,d4,d5,un,ut,uv,av,yn,cm,ie,hs,lmu2,xmu2,xmu,O,y2,y,F,A];rcases nu with A|A;linarith only[h.q.hv.2,d3,d4,d5,un,ut,uv,av,yn,cm,ie,hs,rv,lmu,xmu,O,y2,y,F,A];linarith only[h.q.hi,d3,d4,d5,un,ut,uv,yn,cm,ie,hs,rv,lmu2,xmu2,O,y2,y,F,A]

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY pw85
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d3:=h.b0
  have d4:=h.cz
  have d5:=h.q.hc
  have d6:=h.q.hX
  have d7:=h.q.hv.1
  have d8:=h.q.hi
  have d9:=h.pay.pole.1
  have e0:=h.q.hL
  have e1:=h.q.hv.2
  have e2:=h.q.he.1
  have e3:=h.so
  have e4:=h.q.he.2
  have e5:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with O|⟨O,b1⟩|⟨O,b1⟩|⟨O,b1⟩
  ·have extra:=mainY O
   simp only[Main,ubq,psiSpec] at extra
   specialize one O
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨K,U,B,a3⟩|⟨K,U,B⟩|⟨K,U,B⟩|⟨K,U⟩|⟨K,U,B,a3⟩|⟨K,U,B⟩|⟨K,U,B,_⟩|⟨K,U⟩
   ·exact jLb fun D=>FQ.f8 YV 0 d7 e1 e5 d3 e3 hg hw high.eq K
   ·exact jLb fun D=>FQ.f8 YV 1 d7 e1 e5 d3 e3 hg hw high.eq K
   ·obtain ⟨F,S,l⟩:=uqj (extra) K (by decide)
    obtain A|A:=step53 r 15;exact jLb fun D=>FQ.f8 YV 2 d7 e1 e5 d3 e3 hg high.eq K A;linarith only[d5,d6,e1,d3,e3,d4,un,ut,yn,ie,hw,O,K,U,B,l,A]
   ·obtain ⟨F,S⟩:=uqk (extra) K (by decide)
    obtain A|A:=h.byR74 6;exact jLb fun D=>FQ.f9 Y3 0 e4 d7 e1 e5 d3 e3 hg high.eq K A;rcases h.vCases with I|⟨I,N,W,o,b3,b6⟩;obtain J|J:=step53 k 8;linarith only[d5,e0,d6,d7,d3,e3,d4,un,ut,ay,ie,high.eq,O,K,U,S,A,J];obtain V|V:=step53 r 14;exact jLb fun D=>FQ.f5 Y5 1 e5 hg high.eq K J V;obtain s|s:=h.byR74 7;linarith only[d5,e0,d6,d8,d3,d4,un,ut,yn,O,K,U,S,I,J,V,s];linarith only[d5,e0,d6,e2,d8,d3,e3,d4,un,ut,ay,high.eq,O,K,U,S,I,s];obtain J|J:=h.byR74 7;exact jLb fun D=>FQ.f6 YY 2 e4 hg high.eq K N o J;exact jLb fun D=>FQ.f7 YX 0 d8 ie hw high.eq O I N J
   ·obtain ⟨F,S,l,a8⟩:=uql (extra) K (by decide)
    obtain A|A:=h.byR74 5;exact jLb fun D=>FQ.f9 Y3 1 e4 d7 e1 e5 d3 e3 hg high.eq K A;rcases h.vCases with I|⟨I,N,W,o,b3,b6⟩;obtain J|J:=step53 r 12;exact jLb fun D=>FQ.f9 Y3 2 d7 e5 d3 e3 hg ie high.eq K A J;obtain V|V:=h.byR74 6;linarith only[d5,d3,e3,d4,un,ut,yn,la,high.eq,O,K,U,B,a3,a8,I,J,V];linarith only[d5,e2,d8,d3,e3,d4,un,ut,ay,high.eq,O,K,U,B,a3,a8,I,V];obtain J|J:=h.byR74 6;exact jLb fun D=>FQ.f6 YY 3 e4 hg high.eq K N o J;linarith only[d5,d8,d3,d4,d9,yn,ie,high.eq,O,K,U,B,a3,a8,I,N,b6,J]
   ·obtain ⟨F,S,l⟩:=uqm (extra) K (by decide)
    obtain A|A:=step53 r 10;exact jLb fun D=>FQ.f8 YV 3 d7 e1 e5 d3 e3 hg high.eq K A;rcases h.vCases with I|⟨I,N,W,o,b3,b6⟩;obtain J|J:=h.byR74 5;obtain V|V:=step53 w 21;obtain s|s:=step53 i 0;exact jLb fun D=>FQ.f9 Y3 3 e4 d7 e5 d3 hg la high.eq K J s;linarith only[d5,e0,d3,d4,un,ut,yn,O,U,B,F,l,A,I,J,V,s];exact jLb fun D=>FQ.f7 YX 1 e4 d7 e1 d3 e3 K J V;obtain V|V:=step53 k 10;linarith only[d5,e0,d7,d3,e3,d4,un,ut,ay,ie,high.eq,O,K,U,B,l,J,V];linarith only[d5,e0,e2,d8,d3,d4,un,ut,yn,O,K,U,B,l,I,J,V];obtain J|J:=step53 r 12;exact jLb fun D=>FQ.f5 Y5 2 hg high.eq K N o J;linarith only[d5,e0,d8,d3,d4,d9,yn,ie,high.eq,O,K,U,B,l,I,N,b6,J]
   ·rcases h.vCases with F|⟨F,S,l,a8,b7,c1⟩
    ·obtain ⟨A,a2,a4,_⟩:=uiO (extra) K (by decide)
     rcases h.ubv high with ⟨I,N⟩|⟨I,N,W,o⟩|⟨I,N,W,o⟩|⟨I,N,W,o,b3⟩|⟨I,N,W,o,b3⟩;linarith only[d5,d6,e2,d3,d4,av,yn,ie,lm,high.eq,high.w2,O,K,U,B,F,a4,I];obtain J|J:=h.byR74 5;obtain V|V:=step53 r 10;exact jLb fun D=>FQ.f7 YX 2 d7 e1 e5 hg lm high.eq N V;linarith only[d5,d6,e5,d3,d4,d9,ut,yn,high.eq,O,K,U,B,F,a4,W,J,V];linarith only[d5,d6,e2,d8,d3,d4,d9,ut,ay,high.eq,O,K,U,B,F,a4,N,J];obtain J|J:=step53 k 13;exact jLb fun D=>FQ.f8 YV 4 e4 lm high.eq O K F N J;linarith only[d5,d6,d8,e5,d3,d4,d9,ut,yn,hg,high.eq,K,U,B,F,a4,W,J];obtain J|J:=ubS (ubj a) (by decide) 0;exact jLb fun D=>FQ.f8 YV 5 d7 ay ie lm high.eq N J;obtain V|V:=step53 p 71;obtain s|s:=step53 w 22;exact jLb fun D=>FQ.f10 Y1 0 e2 d7 ya hg ie high.eq K o J V s;obtain a0|a0:=step53 r 12;obtain a1|a1:=step53 e 0;exact jLb fun D=>FQ.f7 YX 3 d7 ie lm high.eq O s a0 a1;obtain a7|a7:=h.byR74 5;exact jLb fun D=>FQ.f8 YV 6 e4 d7 e1 ya lm high.eq J s a7;exact jLb fun D=>FQ.f2 Y0 0 a0 a1 a7;obtain a1|a1:=h.byR74 6;linarith only[d5,d6,d3,d4,d9,ut,ay,high.eq,high.w5,O,K,U,B,F,a4,W,a0,a1];linarith only[d5,d6,e2,d8,d3,d4,d9,ut,ay,high.eq,high.w5,O,K,U,B,F,a4,a1];obtain s|s:=step53 r 11;exact jLb fun D=>FQ.f7 YX 4 d7 e1 ya hg ie lm J s;obtain a0|a0:=step53 k 13;obtain a1|a1:=step53 e 0;exact jLb fun D=>FQ.f8 YV 7 d7 ie lm high.eq O K a0 a1;obtain a7|a7:=h.byR74 5;exact jLb fun D=>FQ.f2 Y0 1 e4 s a7;linarith only[d5,d6,d3,d4,d9,ut,ay,high.eq,high.w5,O,K,U,B,F,a4,W,a1,a7];linarith only[d5,d6,e2,d8,d3,d4,d9,ut,ay,hg,high.eq,K,U,B,F,a4,N,a0];obtain J|J:=ubS (ubj a) (by decide) 0;exact jLb fun D=>FQ.f8 YV 5 d7 ay ie lm high.eq N J;obtain V|V:=step53 p 71;obtain s|s:=step53 w 22;exact jLb fun D=>FQ.f10 Y1 0 e2 d7 ya hg ie high.eq K o J V s;obtain a0|a0:=step53 r 12;obtain a1|a1:=step53 e 0;exact jLb fun D=>FQ.f7 YX 3 d7 ie lm high.eq O s a0 a1;obtain a7|a7:=h.byR74 5;exact jLb fun D=>FQ.f8 YV 6 e4 d7 e1 ya lm high.eq J s a7;exact jLb fun D=>FQ.f2 Y0 0 a0 a1 a7;obtain a1|a1:=h.byR74 6;linarith only[d5,d6,d3,d4,d9,ut,ay,high.eq,high.w5,O,K,U,B,F,a4,W,a0,a1];linarith only[d5,d6,e2,d8,d3,d4,d9,ut,ay,high.eq,high.w5,O,K,U,B,F,a4,a1];obtain s|s:=step53 r 11;exact jLb fun D=>FQ.f7 YX 4 d7 e1 ya hg ie lm J s;obtain a0|a0:=step53 k 13;obtain a1|a1:=step53 e 0;exact jLb fun D=>FQ.f8 YV 7 d7 ie lm high.eq O K a0 a1;obtain a7|a7:=h.byR74 5;exact jLb fun D=>FQ.f2 Y0 1 e4 s a7;linarith only[d5,d6,d3,d4,d9,ut,ay,high.eq,high.w5,O,K,U,B,F,a4,W,a1,a7];linarith only[d5,d6,e2,d8,d3,d4,d9,ut,ay,hg,high.eq,K,U,B,F,a4,N,a0]
    ·obtain ⟨A,a2,a4,_⟩:=uiO (extra) K (by decide)
     rcases h.ubv high with ⟨I,N⟩|⟨I,N,W,o⟩|⟨I,N,W,o⟩|⟨I,N,W,o,b3⟩|⟨I,N,W,o,b3⟩;exact jLb fun D=>FQ.f1 Y4 1 b7 I;obtain J|J:=h.byR74 5;exact jLb fun D=>FQ.f7 YX 5 e4 e1 hg high.eq high.w2 F S J;linarith only[d5,d6,d8,d3,d4,d9,yn,ie,high.eq,O,K,U,B,F,S,c1,a4,J];exact jLb fun D=>FQ.f6 YY 4 e4 d8 high.w2 F S W;exact jLb fun D=>FQ.f6 YY 5 ie high.w2 F S N;exact jLb fun D=>FQ.f6 YY 5 ie high.w2 F S N
   ·rcases se O K with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.vCases with F|⟨F,S,l,a8,b7,c1⟩
     ·obtain ⟨A,a2⟩:=ued (extra) K (by decide)
      rcases h.ubv high with ⟨I,N⟩|⟨I,N,W,o⟩|⟨I,N,W,o⟩|⟨I,N,W,o,b3⟩|⟨I,N,W,o,b3⟩;linarith only[d5,e0,d6,e2,d3,d4,av,yn,ie,lm,high.eq,high.w2,O,K,y7,F,a2,I];obtain J|J:=h.byR74 5;obtain V|V:=step53 r 10;exact jLb fun D=>FQ.f7 YX 2 d7 e1 e5 hg lm high.eq N V;linarith only[d5,e0,d6,e5,d3,d4,d9,ut,yn,high.eq,O,K,y7,F,a2,W,J,V];linarith only[d5,e0,d6,e2,d8,d3,d4,d9,ut,ay,high.eq,O,K,y7,F,a2,N,J];obtain J|J:=step53 k 17;exact jLb fun D=>FQ.f8 YV 8 e4 lm high.eq O K F N J;linarith only[d5,e0,d6,d8,e5,d3,d4,d9,ut,yn,hg,high.eq,eq7,y7,F,a2,W,J];obtain J|J:=ubS (ubj a) (by decide) 0;exact jLb fun D=>FQ.f8 YV 5 d7 ay ie lm high.eq N J;obtain V|V:=step53 p 231;obtain s|s:=step53 w 22;exact jLb fun D=>FQ.f10 Y1 1 e2 d7 ya hg ie high.eq K o J V s;obtain a0|a0:=step53 r 12;obtain a1|a1:=step53 e 0;exact jLb fun D=>FQ.f7 YX 3 d7 ie lm high.eq O s a0 a1;linarith only[d5,e0,d6,e1,d3,d4,d9,ut,lm,high.eq,O,K,y7,F,a2,J,s,a1];obtain a1|a1:=h.byR74 6;linarith only[d5,e0,d6,d3,d4,d9,ut,ay,high.eq,high.w5,O,K,y7,F,a2,W,a0,a1];linarith only[d5,e0,d6,e2,d8,d3,d4,d9,ut,ay,high.eq,high.w5,O,K,y7,F,a2,a1];obtain s|s:=step53 r 11;exact jLb fun D=>FQ.f7 YX 4 d7 e1 ya hg ie lm J s;obtain a0|a0:=step53 k 17;obtain a1|a1:=step53 e 0;exact jLb fun D=>FQ.f8 YV 9 d7 ie lm high.eq O K a0 a1;linarith only[d5,e0,d6,d3,d4,d9,ut,ay,lm,high.eq,O,K,y7,F,a2,W,s,a1];linarith only[d5,e0,d6,e2,d8,d3,d4,d9,ut,ay,hg,high.eq,eq7,y7,F,a2,N,a0];obtain J|J:=ubS (ubj a) (by decide) 0;exact jLb fun D=>FQ.f8 YV 5 d7 ay ie lm high.eq N J;obtain V|V:=step53 p 231;obtain s|s:=step53 w 22;exact jLb fun D=>FQ.f10 Y1 1 e2 d7 ya hg ie high.eq K o J V s;obtain a0|a0:=step53 r 12;obtain a1|a1:=step53 e 0;exact jLb fun D=>FQ.f7 YX 3 d7 ie lm high.eq O s a0 a1;linarith only[d5,e0,d6,e1,d3,d4,d9,ut,lm,high.eq,O,K,y7,F,a2,J,s,a1];obtain a1|a1:=h.byR74 6;linarith only[d5,e0,d6,d3,d4,d9,ut,ay,high.eq,high.w5,O,K,y7,F,a2,W,a0,a1];linarith only[d5,e0,d6,e2,d8,d3,d4,d9,ut,ay,high.eq,high.w5,O,K,y7,F,a2,a1];obtain s|s:=step53 r 11;exact jLb fun D=>FQ.f7 YX 4 d7 e1 ya hg ie lm J s;obtain a0|a0:=step53 k 17;obtain a1|a1:=step53 e 0;exact jLb fun D=>FQ.f8 YV 9 d7 ie lm high.eq O K a0 a1;linarith only[d5,e0,d6,d3,d4,d9,ut,ay,lm,high.eq,O,K,y7,F,a2,W,s,a1];linarith only[d5,e0,d6,e2,d8,d3,d4,d9,ut,ay,hg,high.eq,eq7,y7,F,a2,N,a0]
     ·obtain ⟨A,a2⟩:=ued (extra) K (by decide)
      rcases h.ubv high with ⟨I,N⟩|⟨I,N,W,o⟩|⟨I,N,W,o⟩|⟨I,N,W,o,b3⟩|⟨I,N,W,o,b3⟩;exact jLb fun D=>FQ.f1 Y4 1 b7 I;obtain J|J:=h.byR74 5;exact jLb fun D=>FQ.f7 YX 5 e4 e1 hg high.eq high.w2 F S J;linarith only[d5,e0,d6,d8,d3,d4,d9,yn,ie,high.eq,O,K,y7,F,S,c1,a2,J];exact jLb fun D=>FQ.f6 YY 4 e4 d8 high.w2 F S W;exact jLb fun D=>FQ.f6 YY 5 ie high.w2 F S N;exact jLb fun D=>FQ.f6 YY 5 ie high.w2 F S N
    ·rcases h.vCases with F|⟨F,S,l,a8,b7,c1⟩
     ·obtain ⟨A,a2⟩:=ued (extra) K (by decide)
      linarith only[d5,e0,d6,e2,d8,d3,d4,un,ut,yn,lm,high.eq,high.w2,O,U,ge8,F,a2]
     ·obtain ⟨A,a2⟩:=ued (extra) K (by decide)
      linarith only[d5,e0,d6,d8,d3,d4,d9,yn,ie,high.eq,high.w2,O,U,ge8,F,S,c1,a2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   linarith only[e0,d6,d8,d3,e3,d4,un,ut,yn,ie,lm,la,high.eq,high.w2,O,b1,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   rcases hb3 O with F|⟨F,S,l⟩|F;linarith only[e0,d6,e4,d7,d3,e3,d4,un,ut,yn,ie,la,high.eq,O,b1,y,y2,F];linarith only[d8,d3,e3,d4,un,ut,yn,ie,lm,la,high.w2,O,b1,y,y2,F,S,l];linarith only[e0,d6,d8,d3,d4,un,ut,uv,ay,ie,high.eq,high.w2,high.w5,O,b1,y,y2,F]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   linarith only[e0,d6,d8,d3,e3,d4,un,ut,av,yn,cm,ie,lm,high.eq,high.w2,b1,y,y2]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsLedger65_s4_high_01
