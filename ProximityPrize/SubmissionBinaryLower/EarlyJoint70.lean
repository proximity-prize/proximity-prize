import ProximityPrize.SubmissionBinaryLower.TMoveShape69
import ProximityPrize.SubmissionBinaryLower.CompatibleRows67
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.FarkasCore
open ProximityPrize.SubmissionBinaryLower.JCells73
set_option linter.all false
set_option Elab.async false
private theorem jLb {a b:ℤ} (u:a<b→False):b≤a:=Int.not_lt.mp u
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
  rcases cost with ⟨Q,j,a6,b8⟩|⟨Q,j⟩|⟨Q,j⟩|⟨Q,j⟩|⟨Q,j⟩
  ·rcases compatibleZero67x0 (mix) Q (by decide) with ⟨F,S,l,a8⟩|⟨F,S,l,a8,b7⟩
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.hv.1,h.q.hs,h.cz,un,ut,ezr,erz,Q,j,a6,b8,a8]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.hv.1,h.q.hs,un,ut,ezr,erz,Q,j,a6,b8,a8,b7]
  ·rcases compatibleZero67x1 (mix) Q (by decide) with ⟨F,S⟩|⟨F,S,l⟩
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.cz,h.oddLimit,un,ut,yn,ezr,erz,Q,j,S]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.oddLimit,un,ut,yn,ezr,erz,Q,j,S,l]
  ·obtain ⟨F,S⟩:=compatibleZero67x2 (mix) Q (by decide)
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.cz,h.oddLimit,re,un,ut,yn,erz,Q,j,S]
  ·obtain ⟨F,S⟩:=compatibleZero67x3 (mix) Q (by decide)
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.cz,h.oddLimit,re,un,ut,yn,erz,Q,j,S]
  ·rcases compatibleZero67x4 (mix) Q (by decide) with ⟨F,S,l⟩|⟨F,S,l⟩|⟨F,S⟩
   ·rcases splitGap53 h.q.hp (by decide) (1) with A|A
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ez,kwz,Q,A]
    ·rcases h.zeros60 with ⟨I,N⟩|⟨I,N⟩|⟨I,N,W,o⟩|⟨I,N,W,o⟩|⟨I,N,W,o⟩|⟨I,N,W,o⟩|⟨I,N,W,o⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,uk,ez,kz,Q,j,S,l,A,I]
     ·rcases splitGap53 (remAeps73 a) (by decide) (0) with J|J
      ·rcases h.vCases with V|⟨V,a5,d0,d1,d2,c7⟩
       ·rcases step53 w (0) with s|s
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hi,h.q.hK,h.cz,h.pay.pole.1,ut,j,F,S,l,A,V,s]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hK,h.cz,h.pay.pole.1,ut,ay,ez,j,S,l,A,N,J,V,s]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv V
        linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hi,h.cz,h.pay.pole.1,kz,Q,j,S,l,A,V,c7,ve]
      ·rcases step53 w (0) with V|V
       ·rcases h.vCases with s|⟨s,b4,c2,c3,c4,c0⟩
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hi,h.q.hK,h.cz,h.pay.pole.1,ut,j,F,S,l,A,V,s]
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv s
         linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ya,J,b4]
       ·rcases step53 k (0) with s|s
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pole.1,ut,ez,Q,j,S,l,V,s]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,ez,Q,j,S,l,V,s]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,ez,Q,j,S,l,N,W]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,ez,Q,j,S,l,N,W]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,ez,Q,j,S,l,N,W]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,ez,Q,j,S,l,N,W]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,ez,Q,j,S,l,N,W]
   ·rcases splitGap53 h.q.hp (by decide) (1) with A|A
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ez,kwz,Q,A]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,un,ut,ez,j,F,S,l,A]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,ez,kwz,j,F,S]

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨Q,j⟩|⟨Q,j⟩|⟨Q,j,a6⟩|⟨Q,j,a6⟩|⟨Q,j⟩
  ·rcases compatibleFar67x0 (costs53 mix hp) Q (by decide) with ⟨F,S⟩|⟨F,S,l⟩
   ·rcases hf with A|A
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hK,h.b0,h.so,h.cz,un,ut,uv,cm,hg,j,S,A]
    ·rcases step53 k (6) with I|I
     ·rcases step53 i (0) with J|J
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,cm,hg,j,S,A,I,J]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,cm,hg,Q,j,S,A,J]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,av,cm,hg,Q,j,S,A,I]
   ·rcases hf with A|A
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,cm,hg,j,F,l,A]
    ·rcases step53 k (6) with I|I
     ·rcases step53 i (0) with J|J
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,F,A,I,J]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,cm,hg,Q,j,l,A,J]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,av,cm,hg,Q,j,l,A,I]
  ·rcases h.far1 hg more Q with F|F
   ·obtain ⟨A,a2,a4⟩:=compatibleFar67x1 (costs53 mix hp) Q (by decide)
    rcases hf with I|I
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,cm,hg,Q,j,F,a4,I]
    ·rcases step53 w (14) with J|J
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,av,cm,hg,Q,j,F,a4,I,J]
     ·rcases h.bucket hg with V|⟨V,a5⟩|⟨V,a5⟩|⟨V,a5⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,un,ut,her,Q,j,F,a4,J,V]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,Q,j,F,a4,I,V,a5]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,Q,j,F,a4,I,V,a5]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,Q,j,F,a4,I,V,a5]
   ·rcases h.bucket hg with A|⟨A,a2⟩|⟨A,a2⟩|⟨A,a2⟩
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[F,A]
    ·obtain ⟨I,N,W⟩:=compatibleFar67x1 (costs53 mix hp) Q (by decide)
     linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,gr,Q,j,F,a2,W]
    ·obtain ⟨I,N,W⟩:=compatibleFar67x1 (costs53 mix hp) Q (by decide)
     linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,gr,Q,j,A,a2,W]
    ·rcases hf with I|I
     ·obtain ⟨J,b2,a9⟩:=compatibleFar67x1 (costs53 mix hp) Q (by decide)
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,Q,j,A,a2,I,a9]
     ·obtain ⟨J,b2,a9⟩:=compatibleFar67x1 (costs53 mix hp) Q (by decide)
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,Q,j,A,a2,I,a9]
  ·rcases compatibleFar67x2 (costs53 mix hp) Q (by decide) with ⟨F,S,l⟩|⟨F,S⟩
   ·rcases hf with A|A
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,cm,hg,Q,a6,S,l,A]
    ·rcases h.vCases with I|⟨I,N,W,o,b3,b6⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.cz,un,ut,cm,ef,her,Q,a6,S,l,A,I]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,cm,hg,a6,F,S,l,A,I,N,b6]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,un,ut,uv,cm,gr,her,hw,a6,F,S]
  ·obtain ⟨F,S⟩:=compatibleFar67x3 (costs53 mix hp) Q (by decide)
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,un,ut,uv,cm,gr,her,hw,Q,a6,S]
  ·obtain ⟨F,S⟩:=compatibleFar67x4 (costs53 mix hp) Q (by decide)
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,un,ut,uv,cm,gr,her,hw,Q,j,S]

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with O|O
  ·specialize eqn2 O
   simp only[TSpec62,auxSpec] at eqn2
   specialize eqn O
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=sharedNear67 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
   have nu2:=nu
   have lmu2:=lmu
   have xmu2:=xmu
   have nuq2:=nuq
   rcases alignedNearAux67 eqn eqn2 um67 ur67 (by decide) with ⟨⟨K,U⟩,eqn2⟩|⟨⟨K,U,B,a3⟩,eqn2⟩|⟨⟨K,U,B,a3⟩,eqn2⟩|⟨⟨K,U,B⟩,eqn2⟩
   ·rcases nu2 with F|F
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
   ·rcases nu2 with F|F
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
   ·rcases nu2 with F|F
    ·rcases nu with A|A
     ·obtain ⟨I,N,W,o⟩:=eqn2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,hg,hk,U,B,a3,F,I,o]
     ·obtain ⟨I,N,W,o⟩:=eqn2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,hg,hk,U,B,a3,F,I,o]
    ·rcases nu with A|A
     ·obtain ⟨I,N,W,o⟩:=eqn2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,hg,hk,K,U,B,a3,A,o]
     ·obtain ⟨I,N,W,o⟩:=eqn2
      rcases splitGap53 h.q.hp (by decide) (3) with J|J
      ·rcases step53 w (5) with V|V
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.2,h.cz,un,ut,hg,hk,U,B,a3,F,I,o,J,V]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,hs,J,V]
      ·rcases step53 w (4) with V|V
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.cz,un,ut,uv,ie,hk,O,U,B,a3,o,J,V]
       ·rcases h.vCases with s|⟨s,b4,c2,c3,c4,c0⟩
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,hk,O,U,B,a3,o,J,s]
        ·have vr:=hv s
         linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pole.1,hk,O,U,B,a3,o,V,s,c0]
   ·rcases nu2 with F|F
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
      ·rcases nearDiv53 nuq2 with V|⟨V,a5⟩
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,hk,O,K,U,B,F,W,J,V]
       ·rcases nearDiv53 nuq with s|⟨s,b4⟩
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,hk,O,K,U,B,A,W,J,s]
        ·rcases step53 w (0) with a0|a0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.hr,h.cz,re,un,ut,hk,O,K,U,B,W,J,a0]
         ·rcases step53 i (0) with a1|a1
          ·rcases step53 k (0) with a7|a7
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.b0,h.so,a0,a1,a7]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.cz,un,ut,hk,O,K,U,B,W,J,a0,a7]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.b0,h.so,h.cz,re,un,ut,hk,O,K,U,B,W,J,a1]
      ·have vr:=hv J
       rcases nearDiv53 nuq2 with V|⟨V,a5⟩
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,hk,O,K,U,B,F,W,J,b5,V]
       ·rcases nearDiv53 nuq with s|⟨s,b4⟩
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,hk,O,K,U,B,A,W,J,b5,s]
        ·rcases splitGap53 h.q.hp (by decide) (0) with a0|a0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,vr,a0]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,hk,O,K,U,B,W,J,b5,a0]
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with F|F
   ·rcases nu with A|A
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,cm,hs,hX,lmu2,xmu2,O,y2,y,F,A]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,ue,cm,hk,lmu2,xmu2,O,y2,y,F,A]
   ·rcases nu with A|A
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,re,un,ut,cm,hk,lmu,xmu,O,y2,y,F,A]
    ·rcases h.bucket hg with I|⟨I,N⟩|⟨I,N⟩|⟨I,N⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[O,I]
     ·rcases h.vCases with J|⟨J,b2,a9,b9,c5,b5⟩
      ·rcases nearDiv53 nuq2 with V|⟨V,a5⟩
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,hk,lmu2,xmu2,O,y2,y,F,A,N,J,V]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,ue,hk,xmu2,O,y2,y,A,N,J,V,a5]
      ·have vr:=hv J
       rcases nearDiv53 nuq2 with V|⟨V,a5⟩
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,hk,lmu2,xmu2,O,y2,y,F,A,N,J,b5,V]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,hk,xmu2,O,y2,y,A,N,J,b5,vr,V,a5]
     ·rcases h.vCases with J|⟨J,b2,a9,b9,c5,b5⟩
      ·rcases nearDiv53 nuq2 with V|⟨V,a5⟩
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,hk,lmu2,xmu2,y2,y,F,A,I,N,J,V]
       ·rcases nearDiv53 nuq with s|⟨s,b4⟩
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,hk,xmu2,y2,y,A,I,N,J,V,a5,s]
        ·rcases step53 w (0) with a0|a0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.q.hr,h.cz,re,un,ut,hk,xmu,y2,y,I,N,J,V,a5,b4,a0]
         ·rcases step53 i (0) with a1|a1
          ·rcases step53 k (0) with a7|a7
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.b0,h.so,a0,a1,a7]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.cz,un,ut,hk,xmu,y2,y,I,N,J,V,a5,b4,a0,a7]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.b0,h.so,h.cz,re,un,ut,hk,xmu,y2,y,I,N,J,V,a5,b4,a1]
      ·have vr:=hv J
       rcases nearDiv53 nuq2 with V|⟨V,a5⟩
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,hk,lmu2,xmu2,y2,y,F,A,I,N,J,b5,V]
       ·rcases nearDiv53 nuq with s|⟨s,b4⟩
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,hk,xmu2,y2,y,A,I,N,J,b5,V,a5,s]
        ·rcases splitGap53 h.q.hp (by decide) (0) with a0|a0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,vr,a0]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,hk,xmu,y2,y,I,N,J,b5,V,a5,b4,a0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,ue,cm,hk,rv,lmu2,xmu2,y2,y,F,A,N]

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
  rcases h.bucket hg with O|⟨O,b1⟩|⟨O,b1⟩|⟨O,b1⟩
  ·have extra:=mainY O
   simp only[Main,TSpec62,auxSpec] at extra
   specialize one O
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨K,U,B,a3⟩|⟨K,U,B⟩|⟨K,U,B⟩|⟨K,U⟩|⟨K,U,B,a3⟩|⟨K,U,B⟩|⟨K,U,B,_⟩|⟨K,U⟩
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,K]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,K]
   ·obtain ⟨F,S,l⟩:=compatibleMain67x2 (extra) K (by decide)
    rcases step53 r (15) with A|A
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,K,A]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,un,ut,hw,O,K,U,B,l,A]
   ·obtain ⟨F,S⟩:=compatibleMain67x3 (extra) K (by decide)
    rcases splitGap53 h.q.hp (by decide) (6) with A|A
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,K,A]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,un,ut,hg,la,high.eq,K,U,S,A]
   ·obtain ⟨F,S,l,a8⟩:=compatibleMain67x4 (extra) K (by decide)
    linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,un,ut,hg,la,high.eq,K,U,B,a3,a8]
   ·obtain ⟨F,S,l⟩:=compatibleMain67x5 (extra) K (by decide)
    rcases step53 r (10) with A|A
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,K,A]
    ·rcases step53 w (21) with I|I
     ·rcases step53 i (0) with J|J
      ·rcases splitGap53 h.q.hp (by decide) (5) with V|V
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.ha,h.b0,hg,la,high.eq,K,J,V]
       ·rcases h.vCases with s|⟨s,b4,c2,c3,c4,c0⟩
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.cz,un,ut,O,K,U,B,l,I,V,s]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hi,h.cz,h.pay.pole.1,ie,high.eq,O,K,U,B,l,V,s,b4,c0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.cz,un,ut,O,K,U,B,l,A,I,J]
     ·rcases h.highCash64 high with ⟨J,b2⟩|J|⟨J,b2,a9,b9⟩|⟨J,b2,a9,b9⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,av,ie,high.eq,O,K,U,B,l,I,J]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.b0,h.so,high.eq,O,K,I,J]
      ·rcases splitGap53 h.q.hp (by decide) (5) with V|V
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,hg,high.eq,b2,a9,V]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pole.1,ut,O,K,U,B,l,I,V]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pole.1,ut,hg,high.eq,K,U,B,l,I,a9]
   ·obtain ⟨F,S,l,_⟩:=compatibleMain67x6 (extra) K (by decide)
    rcases h.vCases with A|⟨A,a2,a4,c8,c9,c6⟩
    ·rcases h.mains60 high with ⟨I,N⟩|⟨I,N,W,o⟩|⟨I,N,W,o⟩|⟨I,N,W,o,b3⟩|⟨I,N,W,o,b3⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.cz,av,lm,high.eq,O,K,U,B,l,A,I]
     ·rcases step53 k (13) with J|J
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.ha,h.cz,h.pay.pole.1,ut,lm,high.eq,O,K,U,B,l,A,W,J]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.cz,h.pay.pole.1,ut,high.eq,O,K,U,B,l,A,J]
     ·rcases step53 k (13) with J|J
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,lm,high.eq,O,K,A,N,J]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.cz,h.pay.pole.1,ut,high.eq,O,K,U,B,l,A,J]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.cz,h.pay.pole.1,ut,lm,high.eq,O,K,U,B,l,A,N]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.cz,h.pay.pole.1,ut,lm,high.eq,O,K,U,B,l,A,N]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.cz,h.pay.pole.1,high.eq,high.w2,O,K,U,B,l,A,a2,c6]
   ·rcases se O K with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨F,S⟩:=compatibleMain67x7 (extra) K (by decide)
     linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,un,ut,av,lm,high.eq,high.w2,O,K,y7,S]
    ·obtain ⟨F,S⟩:=compatibleMain67x7 (extra) K (by decide)
     linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,un,ut,av,lm,high.eq,high.w2,O,U,ge8,S]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,un,ut,av,lm,la,high.eq,high.w2,O,b1,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,un,ut,av,lm,la,high.eq,high.w2,O,b1,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,un,ut,av,lm,la,high.eq,high.w2,O,b1,y,y2]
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
  rcases cost with ⟨Q,j,a6,b8⟩|⟨Q,j⟩|⟨Q,j⟩|⟨Q,j⟩|⟨Q,j⟩
  ·rcases compatibleZero67x0 (mix) Q (by decide) with ⟨F,S,l,a8⟩|⟨F,S,l,a8,b7⟩
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.q.hs,h.bi,h.so,h.cz,un,ut,ezr,kwz,j,b8,a8]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.q.hs,h.bi,h.so,un,ut,ezr,kwz,j,b8,a8,b7]
  ·rcases compatibleZero67x1 (mix) Q (by decide) with ⟨F,S⟩|⟨F,S,l⟩
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,un,ut,ezr,erz,hz.hw,Q,j,S]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,un,ut,ezr,erz,hz.hw,Q,j,S,l]
  ·obtain ⟨F,S⟩:=compatibleZero67x2 (mix) Q (by decide)
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.cz,un,ut,ezr,erz,Q,j,S]
  ·obtain ⟨F,S⟩:=compatibleZero67x3 (mix) Q (by decide)
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,un,ut,erz,Q,j,S]
  ·rcases compatibleZero67x4 (mix) Q (by decide) with ⟨F,S,l⟩|⟨F,S,l⟩|⟨F,S⟩
   ·rcases splitGap53 h.q.hp (by decide) (1) with A|A
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ez,kwz,Q,A]
    ·rcases h.vCases with I|⟨I,N,W,o,b3,b6⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hK,h.bi,h.so,h.cz,un,ut,j,l,A,I]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv I
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,kz,Q,j,l,A,I,b6,ve]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,un,ut,kz,kwz,Q,j,S,l]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,un,ut,kz,kwz,j,F,S]

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨Q,j⟩|⟨Q,j⟩|⟨Q,j,a6⟩|⟨Q,j,a6⟩|⟨Q,j⟩
  ·rcases compatibleFar67x0 (costs53 mix hp) Q (by decide) with ⟨F,S⟩|⟨F,S,l⟩
   ·rcases hf with A|A
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.q.hK,h.bi,h.so,h.cz,un,ut,uv,cm,hg,j,S,A]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,cm,hg,Q,j,S,A]
   ·rcases hf with A|A
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,cm,hg,j,F,l,A]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,cm,hg,Q,j,l,A]
  ·rcases h.far1 hg more Q with F|F
   ·obtain ⟨A,a2,a4⟩:=compatibleFar67x1 (costs53 mix hp) Q (by decide)
    rcases hf with I|I
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,cm,hg,Q,j,a4,I]
    ·rcases step53 w (14) with J|J
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,av,cm,hg,Q,j,a4,I,J]
     ·rcases h.bucket hg with V|⟨V,a5⟩|⟨V,a5⟩|⟨V,a5⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,un,ut,her,Q,j,a4,J,V]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,Q,j,a4,I,V,a5]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,Q,j,a4,I,V,a5]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,Q,j,a4,I,V,a5]
   ·rcases h.bucket hg with A|⟨A,a2⟩|⟨A,a2⟩|⟨A,a2⟩
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[F,A]
    ·obtain ⟨I,N,W⟩:=compatibleFar67x1 (costs53 mix hp) Q (by decide)
     linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,gr,Q,j,F,a2,W]
    ·obtain ⟨I,N,W⟩:=compatibleFar67x1 (costs53 mix hp) Q (by decide)
     linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,gr,Q,j,A,a2,W]
    ·rcases hf with I|I
     ·obtain ⟨J,b2,a9⟩:=compatibleFar67x1 (costs53 mix hp) Q (by decide)
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,Q,j,A,a2,I,a9]
     ·obtain ⟨J,b2,a9⟩:=compatibleFar67x1 (costs53 mix hp) Q (by decide)
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,Q,j,A,a2,I,a9]
  ·rcases compatibleFar67x2 (costs53 mix hp) Q (by decide) with ⟨F,S,l⟩|⟨F,S⟩
   ·rcases hf with A|A
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,cm,hg,Q,a6,S,l,A]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.b0,h.so,h.cz,un,ut,av,cm,hg,ef,her,Q,a6,S,l,A]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,uv,cm,gr,her,hw,a6,F,S]
  ·obtain ⟨F,S⟩:=compatibleFar67x3 (costs53 mix hp) Q (by decide)
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,uv,cm,gr,her,hw,Q,a6,S]
  ·obtain ⟨F,S⟩:=compatibleFar67x4 (costs53 mix hp) Q (by decide)
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,uv,cm,gr,her,hw,Q,j,S]

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with O|O
  ·specialize eqn2 O
   simp only[TSpec62,auxSpec] at eqn2
   specialize eqn O
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=sharedNear67 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
   have nu2:=nu
   have lmu2:=lmu
   have xmu2:=xmu
   have nuq2:=nuq
   rcases alignedNearAux67 eqn eqn2 um67 ur67 (by decide) with ⟨⟨K,U⟩,eqn2⟩|⟨⟨K,U,B,a3⟩,eqn2⟩|⟨⟨K,U,B,a3⟩,eqn2⟩|⟨⟨K,U,B⟩,eqn2⟩
   ·rcases nu2 with F|F
    ·rcases nu with A|A
     ·obtain ⟨I,N⟩:=eqn2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,hg,hk,hL,U,F,I,N]
     ·obtain ⟨I,N⟩:=eqn2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,hg,hk,hL,K,U,A,N]
    ·rcases nu with A|A
     ·obtain ⟨I,N⟩:=eqn2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,hg,hk,hL,U,F,I,N]
     ·obtain ⟨I,N⟩:=eqn2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,hg,hk,hL,U,F,I,N]
   ·rcases nu2 with F|F
    ·rcases nu with A|A
     ·obtain ⟨I,N,W,o⟩:=eqn2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,hg,hk,U,a3,F,I,o]
     ·obtain ⟨I,N,W,o⟩:=eqn2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,hg,hk,K,U,a3,A,o]
    ·rcases nu with A|A
     ·obtain ⟨I,N,W,o⟩:=eqn2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,hg,hk,U,a3,F,I,o]
     ·obtain ⟨I,N,W,o⟩:=eqn2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,hg,hk,U,a3,F,I,o]
   ·rcases nu2 with F|F
    ·rcases nu with A|A
     ·obtain ⟨I,N,W,o⟩:=eqn2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,hg,hk,U,a3,F,I,o]
     ·obtain ⟨I,N,W,o⟩:=eqn2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,hg,hk,U,a3,F,I,o]
    ·rcases nu with A|A
     ·obtain ⟨I,N,W,o⟩:=eqn2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,hg,hk,K,U,a3,A,o]
     ·obtain ⟨I,N,W,o⟩:=eqn2
      rcases splitGap53 h.q.hp (by decide) (3) with J|J
      ·rcases step53 w (5) with V|V
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.bi,h.cz,un,ut,hg,ie,hk,U,a3,F,I,o,J,V]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,hs,J,V]
      ·rcases step53 w (4) with V|V
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.cz,un,ut,uv,ie,hk,O,U,a3,o,J,V]
       ·rcases h.vCases with s|⟨s,b4,c2,c3,c4,c0⟩
        ·rcases step53 k (2) with a0|a0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.so,h.cz,un,ut,ie,hk,hs,O,U,a3,o,J,a0]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,un,ut,hk,O,U,a3,o,J,s,a0]
        ·have vr:=hv s
         linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pole.1,hk,O,U,a3,o,V,s,c0]
   ·rcases nu2 with F|F
    ·rcases nu with A|A
     ·obtain ⟨I,N,W⟩:=eqn2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.ha,h.b0,h.so,h.cz,un,ut,av,ue,hk,rv,lmu2,O,B,F,W]
     ·obtain ⟨I,N,W⟩:=eqn2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.ha,h.b0,h.so,h.cz,un,ut,av,ue,hk,rv,lmu2,O,B,F,W]
    ·rcases nu with A|A
     ·obtain ⟨I,N,W⟩:=eqn2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.ha,h.b0,h.so,h.cz,un,ut,av,ue,hk,rv,lmu,O,B,A,W]
     ·obtain ⟨I,N,W⟩:=eqn2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.hr,h.b0,h.so,h.cz,un,ut,ue,hk,rv,O,K,B,W]
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with F|F
   ·rcases nu with A|A
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,cm,hk,hL,lmu2,O,y2,y,F,A]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,re,un,ut,cm,hk,lmu2,O,y2,y,F,A]
   ·rcases nu with A|A
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,un,ut,av,ue,cm,hk,lmu,O,y2,y,F,A]
    ·rcases h.bucket hg with I|⟨I,N⟩|⟨I,N⟩|⟨I,N⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[O,I]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,ue,hk,rv,lmu2,O,y2,y,F,A,N]
     ·rcases h.vCases with J|⟨J,b2,a9,b9,c5,b5⟩
      ·rcases nearDiv53 nuq2 with V|⟨V,a5⟩
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,hk,lmu2,y2,y,F,A,I,N,J,V]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.q.hr,h.q.hs,h.bi,h.cz,un,ut,ue,hk,y2,y,A,I,N,J,V,a5]
      ·have vr:=hv J
       rcases nearDiv53 nuq2 with V|⟨V,a5⟩
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,hk,lmu2,y2,y,F,A,I,N,J,b5,V]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,hk,y2,y,A,I,N,J,b5,vr,V,a5]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,ue,cm,hk,rv,lmu2,y2,y,F,A,N]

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
  rcases h.bucket hg with O|⟨O,b1⟩|⟨O,b1⟩|⟨O,b1⟩
  ·have extra:=mainY O
   simp only[Main,TSpec62,auxSpec] at extra
   specialize one O
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨K,U,B,a3⟩|⟨K,U,B⟩|⟨K,U,B⟩|⟨K,U⟩|⟨K,U,B,a3⟩|⟨K,U,B⟩|⟨K,U,B,_⟩|⟨K,U⟩
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,K]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,K]
   ·obtain ⟨F,S,l⟩:=compatibleMain67x2 (extra) K (by decide)
    linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,hg,la,hw,high.eq,K,U,B,l]
   ·obtain ⟨F,S⟩:=compatibleMain67x3 (extra) K (by decide)
    linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,hg,la,high.eq,K,U,S]
   ·obtain ⟨F,S,l,a8⟩:=compatibleMain67x4 (extra) K (by decide)
    linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,hg,la,high.eq,K,U,a3,a8]
   ·obtain ⟨F,S,l⟩:=compatibleMain67x5 (extra) K (by decide)
    rcases splitGap53 h.q.hp (by decide) (5) with A|A
    ·rcases step53 i (0) with I|I
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.ha,h.b0,hg,la,high.eq,K,A,I]
     ·rcases step53 r (10) with J|J
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,K,J]
      ·rcases step53 k (9) with V|V
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.b0,h.so,K,J,V]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.cz,un,ut,O,B,F,l,I,J,V]
    ·rcases h.vCases with I|⟨I,N,W,o,b3,b6⟩
     ·rcases h.highCash64 high with ⟨J,b2⟩|J|⟨J,b2,a9,b9⟩|⟨J,b2,a9,b9⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,av,high.eq,O,K,B,l,A,I,J]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,un,ut,high.eq,O,K,B,l,A,I,J]
      ·rcases splitGap53 (remAeps73 a) (by decide) (0) with V|V
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,b2,V]
       ·rcases step53 r (12) with s|s
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.b0,h.so,hg,ie,high.eq,K,A,b2,s]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,O,K,B,l,I,s]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,high.eq,O,K,B,l,A,I,a9]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,ie,high.eq,O,K,B,l,A,I,N,b6]
   ·obtain ⟨F,S,l,_⟩:=compatibleMain67x6 (extra) K (by decide)
    rcases h.vCases with A|⟨A,a2,a4,c8,c9,c6⟩
    ·rcases h.mains60 high with ⟨I,N⟩|⟨I,N,W,o⟩|⟨I,N,W,o⟩|⟨I,N,W,o,b3⟩|⟨I,N,W,o,b3⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,av,lm,high.eq,O,K,U,B,l,A,I]
     ·rcases step53 k (13) with J|J
      ·rcases step53 r (10) with V|V
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,high.eq,N,V]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.cz,h.pay.pole.1,ut,high.eq,O,K,U,B,l,A,N,W,J,V]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,high.eq,O,K,U,B,l,A,W,J]
     ·rcases step53 k (13) with J|J
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,lm,high.eq,O,K,A,N,J]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,high.eq,O,K,U,B,l,A,J]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.bi,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,O,K,U,B,l,A,N]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.bi,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,O,K,U,B,l,A,N]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,high.eq,high.w2,O,K,U,B,l,A,a2,c6]
   ·rcases se O K with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨F,S⟩:=compatibleMain67x7 (extra) K (by decide)
     linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,av,lm,high.eq,high.w2,O,K,y7,S]
    ·obtain ⟨F,S⟩:=compatibleMain67x7 (extra) K (by decide)
     linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,av,lm,high.eq,high.w2,O,U,ge8,S]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hi,h.q.ha,h.b0,h.so,h.cz,un,ut,lm,la,high.eq,high.w2,O,b1,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hi,h.q.ha,h.b0,h.so,h.cz,un,ut,lm,la,high.eq,high.w2,O,b1,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hi,h.q.ha,h.b0,h.so,h.cz,un,ut,lm,la,high.eq,high.w2,O,b1,y,y2]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsEarlyJoint70

section ProofsLedger65_s4_high_01
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
private def Yd:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add Vdz (.mul 164626 QI)) (.mul (-258036) QJ)) (.mul 58625 QH)) (.mul 70402 WD)) (.mul (-129016) QF)) (.mul (-41375) WO)) XLf) (.mul 11102 QS)) (.mul 143526 Q4)) Qb3) (.mul 3129 QK)) (.mul 499 QT)) (.mul 610 Q0)) (.mul 2694 Wk)) Qn





private def YP:FQ.R:=.eq QiB Qr1
private def Yb:FQ.R:=.le (.mul (-8) QaX) Q0

private def Yc:FQ.R:=.le Xho Q0

private def Ye:FQ.R:=.le WG6 QT
private def Ya:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add Vdz (.mul 164626 QI)) (.mul (-258036) QJ)) (.mul 58625 QH)) (.mul 70402 WD)) (.mul (-129016) QF)) (.mul (-41375) WO)) XLf) (.mul 11102 QS)) (.mul 158043 QF)) (.mul 143526 Q4)) (.mul (-35663) WI)) Qb3) (.mul 3129 QK)) (.mul 499 QT)) (.mul 610 Q0)) (.mul 2694 Wk)) Qn
private def Yk:FQ.R:=.le XgI Q0

private def Yg:FQ.R:=.le Qr1 WI
private def Yl:FQ.R:=.eq WI QPQ
private def Yx:FQ.R:=.le QUJ WI

private def Yh:FQ.R:=.le XjL Q0
private def YQ:FQ.R:=.le QI QtO
private def YR:FQ.R:=.le ZwC QW
private def YS:FQ.R:=.le ZU QUJ


private def Ym:FQ.R:=.le XhI Q0
private def Yo:FQ.R:=.le Xa QaX
private def Yp:FQ.R:=.le Xa Qr1
private def Yf:FQ.R:=.le ZVG Q0
private def Yq:FQ.R:=.le Xa QPQ
private def Yr:FQ.R:=.le (.sub Xa Qr1) QT

private def Yy:FQ.R:=.le (.sub Ws QaX) QK
private def Yt:FQ.R:=.le (.sub Ws Qr1) QT
private def Yu:FQ.R:=.le (.mul 4 (.sub (.sub (.add QQ Qcd) Q9) QW)) Ws
private def Yi:FQ.R:=.le (.add WfY QkU) Wk
private def Yj:FQ.R:=.le (.add Wlb Wlk) Q0


private def Yz:FQ.R:=.le XhL Q0

private def YA:FQ.R:=.eq QiB W3d

private def YB:FQ.R:=.eq QJW QPQ
private def YC:FQ.R:=.le Qhe Zgc
private def YD:FQ.R:=.le (.add QJ Q1) QW
private def YE:FQ.R:=.le ZUM Qid
private def Yv:FQ.R:=.eq QtR QUJ
private def YF:FQ.R:=.le Zx3 WD
private def Ys:FQ.R:=.le Qaq Zx8
private def YG:FQ.R:=.eq QJW QUJ
private def YH:FQ.R:=.le Qhe Zx8
private def YI:FQ.R:=.le QI QkT
private def Yw:FQ.R:=.le Qid W2V
private def YJ:FQ.R:=.le Q5 QkT
private def YK:FQ.R:=.le Zx3 WN
private def YL:FQ.R:=.le QJ Qqo
private def YM:FQ.R:=.le WQe Q9
private def YN:FQ.R:=.le W14 QW

private def YO:FQ.R:=.eq WI Qr1
private abbrev Y6:List FQ.C:=[⟨[XeA,Xdt],[1,1]⟩,⟨[Zh,Vi],[1,1]⟩]
private theorem Y4:FQ.allOk 1 Y6=true:=by decide +kernel
private abbrev Y7:List FQ.C:=[⟨[YJ,Qa3,YK],[1,1,1]⟩,⟨[QbV,VrW,Xfa],[1,1,1]⟩]
private theorem Y0:FQ.allOk 2 Y7=true:=by decide +kernel
private abbrev Je:List FQ.C:=[⟨[XFk,YP,ZRa,Qkr,QmO,YQ],[12,1,6,(-6),2,10]⟩,⟨[Wz,XFk,WES,Vro,Vsp,Vuc],[4,8,(-4),1,4,8]⟩,⟨[XFk,WES,YA,Qkr,QmO,YI],[12,(-6),1,(-6),2,10]⟩]
private theorem Y5:FQ.allOk 5 Je=true:=by decide +kernel
private abbrev Jf:List FQ.C:=[⟨[Qk,QvV,QLb,VbQ,Wxv],[4,4,4,1,4]⟩,⟨[Qk,QvV,QLb,Vtt,ZSA],[4,4,4,1,4]⟩,⟨[Qc3,ZRx,QRv,YB,ZH,QnH,YC],[10,12,(-6),1,(-6),2,10]⟩,⟨[Qc3,ZRx,QRv,YG,ZH,QnH,YH],[10,12,(-6),1,(-6),2,10]⟩,⟨[Xo,Qa,Qdm,Qax,Vd,Qll],[2,1,1,(-3),1,1]⟩,⟨[Qew,Qdm,Qax,Vd,Qk9],[1,1,(-5),1,1]⟩]
private theorem YY:FQ.allOk 6 Jf=true:=by decide +kernel
private abbrev Jg:List FQ.C:=[⟨[Qa,Qew,YD,Qhj,ZQC,Qax,Vd,YE],[2,2,1,1,2,(-2),1,2]⟩,⟨[We,Qj,Qp,Qk,QcZ,Zc6,WPJ,Vmz],[4,14,6,2,2,1,4,6]⟩,⟨[Qk,Xe,Qi,Wfe,QkY,Qhj,ZuY,VoW],[3,3,5,6,1,(-1),1,9]⟩,⟨[Qk,Qew,QkY,Qhj,ZQC,Qo8,VoX,Qb2],[3,3,1,3,2,3,3,2]⟩,⟨[Qk,Xe,Wkz,Wfe,Qew,Zdl,Zve,YL],[3,2,3,4,1,1,3,6]⟩,⟨[Xo,Xe,Wfe,Qhj,Qdm,Qax,Vd,Yw],[3,1,2,(-1),1,(-5),(-1),3]⟩]
private theorem YX:FQ.allOk 7 Jg=true:=by decide +kernel
private abbrev Jh:List FQ.C:=[⟨[Qj,Qp,Qo,Qk,Qb8,QLh,Qf9,QiQ,Xdj],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[Qj,Qp,Qo,Qk,Qb8,QLh,Qf9,QiQ,Xdk],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[Qj,Qp,Qo,Qk,Qb8,QLh,QiQ,Vrx,VuA],[14,6,6,2,2,12,(-6),1,10]⟩,⟨[Qj,Qp,Qo,Qk,Qb8,QLh,QiQ,Zuf,ZSS],[14,6,6,2,2,12,(-6),1,10]⟩,⟨[Qd4,QEL,Qtp,W0z,WOo,WP,QhH,ZeF],[14,4,12,8,(-3),6,6,12]⟩,⟨[Qk,QWQ,Qew,QA7,Qsj,Qk9,Wbn],[3,1,3,1,2,2,1]⟩,⟨[Xo,Qk,Xe,QUs,QA7,Qsj,XFx,Qo8,Yw],[3,3,3,1,1,2,1,2,4]⟩,⟨[Qk,Qgw,QEL,Qtp,W0z,WOo,ZeF,Qg3],[12,12,4,12,8,(-3),12,8]⟩,⟨[Qd4,QEL,Qtp,W0z,Zvs,WP,QhH,XfD],[14,4,12,8,3,6,6,12]⟩,⟨[Qk,Qgw,QEL,Qtp,W0z,Zvs,XfD,Qg3],[12,12,4,12,8,3,12,8]⟩]
private theorem YV:FQ.allOk 8 Jh=true:=by decide +kernel
private abbrev Ji:List FQ.C:=[⟨[We,Qj,Qp,QM,Qk,QcZ,WaW,Qmo,XEc,Vcf],[10,14,6,6,2,2,12,(-6),1,10]⟩,⟨[We,Qj,Qp,QM,Qk,QcZ,WaW,Qmo,Yv,WPJ],[10,14,6,6,2,2,12,(-6),1,10]⟩,⟨[Qj,QM,Qk,QcZ,WaW,Qnk,Qmo,Yv,YF,Vuz],[14,6,2,2,12,6,(-6),1,6,16]⟩,⟨[We,Qj,QM,Qk,WaW,QGk,Qmo,Zc6,WPJ,Zh],[8,8,4,4,12,2,(-6),1,10,8]⟩]
private theorem Y3:FQ.allOk 9 Ji=true:=by decide +kernel
private abbrev Y8:List FQ.C:=[⟨[Qw,Qk,Wbo,WaW,Qgw,QsG,WOo,ZSk,ZdY,Vu1,XGJ],[19,21,45,80,21,(-40),(-10),1,45,1,100]⟩,⟨[Qw,Qk,Wbo,WaW,Qgw,QsG,Zvs,ZSk,ZdY,VuZ,XGJ],[19,21,45,80,21,(-40),10,1,45,1,100]⟩]
private theorem Y1:FQ.allOk 10 Y8=true:=by decide +kernel
private abbrev Y9:List FQ.C:=[⟨[Yd,Qd,Qo,Qa,XQ,Qk,Ql,Qi,Qm,QE,Qz,Qu,Wr,Qv,QB,QR,QO],[5,55510,10,20,9,323110,20,1580453,717670,20,145144,499946,(-293089),15645,2495,3050,13470]⟩,⟨[Yd,Qd,Qo,Qa,XQ,Qk,Qi,Qm,QE,Qz,Qu,Wr,Qv,QB,QR,Q2v,Qz8],[5,55510,10,20,9,323110,1580453,717670,20,145144,499946,(-293089),15645,2495,3050,20,13470]⟩,⟨[Yd,Qd,Qen,Qf1,Qo,Qa,Qj,Qk,Ql,Qi,Qm,QE,Qz,Qu,Qgj,QH1,Q6l],[4,44408,12516,1996,44,16,72,258488,16,1264348,574136,16,116108,400000,(-58625),2440,10776]⟩,⟨[Yd,Qd,Qen,Qf1,Qo,Qa,Qj,Qk,Qi,Qm,QE,Qz,Qu,Qgj,QH1,Q2v,Qz8],[4,44408,12516,1996,44,16,72,258488,1264348,574136,16,116108,400000,(-58625),2440,16,10776]⟩,⟨[Yd,Qd,Qen,Qf1,Qo,Qa,Qw,Qk,Ql,Qi,Qm,QE,Qz,Qu,Q2d,Yb,QlC],[4,44408,12516,1996,8,16,36,258488,16,1264276,574136,16,116072,400000,(-58625),2440,10776]⟩,⟨[Yd,Qd,Qen,Qf1,Qo,Qa,Qw,Qk,Ql,Qi,Qm,QE,Qz,Qu,Wqg,Yc,QlC],[4,44408,12516,1996,8,16,36,258488,16,1264276,574136,16,116072,400000,58625,2440,10776]⟩,⟨[Yd,Qd,Qen,Qa,Qk,Qf,Ql,Qi,Qm,QE,QC,WY,Wql,Zd9,Ye,Qyj,QDP],[3,33306,9387,258026,235819,41953,12,774099,430602,12,258014,174141,15053,1830,1497,8082,129034]⟩,⟨[Yd,Qd,Qen,Qf1,Qh,Qa,Qk,Qi,Qm,QE,QC,WY,WQ,Wql,Zd9,Q2v,Qz8],[2,22204,6258,998,141960,58026,129244,516066,287068,8,116072,200000,58054,31541,1220,8,5388]⟩,⟨[Yd,Qd,Qen,Qf1,Qa,Qk,Qf,Ql,Qi,Qm,QE,QC,WY,Zd9,XeH,ZQ8,QgS],[3,33306,9387,1497,258026,235819,41953,12,774099,430602,12,258014,174141,1830,6971,8082,129034]⟩]
private theorem YZ:FQ.allOk 17 Y9=true:=by decide +kernel
private abbrev Ja:List FQ.C:=[⟨[Ya,Qen,Qf1,Qh,Z1,Qk,Qf,Ql,Qi,Qm,Qt,QE,QAe,QmC,Qq,Yk,ZQ8,QuS],[1,3129,499,23275,30163,87901,23279,4,370651,143534,112618,4,11102,80051,52302,610,2694,52306]⟩,⟨[Ya,Qen,Qf1,Qh,Qc,Qk,Qf,Ql,Qi,Qm,Zk,QE,QAe,QmC,Qq,V9,Yk,ZQ8,Q2q],[20,62580,9980,167704,280,2208548,916108,80,7404792,ZHI,748044,80,222040,1005428,748244,74449,12200,53880,748324]⟩,⟨[Ya,Qen,Qf1,Qh,Qk,Qf,Ql,Qi,Qm,Qt,QE,QAe,QmC,Qq,V9,Yk,QlC,QuS],[12,37548,5988,399952,1175464,400000,48,3844552,WT5,748156,48,133224,1201916,748276,2165,7320,32328,748324]⟩,⟨[Ya,Qen,Qf1,Qh,Qc,Qk,Qf,Ql,Qi,Qm,Zk,QE,QAe,QmC,Qq,V9,Yk,QlC,Q2q],[20,62580,9980,167704,280,2208548,916108,80,7404792,ZHI,748044,80,222040,1005428,748244,128329,12200,53880,748324]⟩,⟨[Ya,Qen,Qh,Qk,Qf,Ql,Qi,Qm,Qt,QE,QAe,QmC,Qq,Qgj,Yc,QB,QlC,QuS],[12,37548,399952,1175464,400000,48,3844552,WT5,748156,48,133224,1201916,748276,24125,7320,5988,32328,748324]⟩,⟨[Ya,Qen,Qh,Qj,Qk,Qf,Ql,Qi,Qm,Zk,QE,QAe,QmC,Qq,Qgj,Yc,QB,QlC,Q2q],[20,62580,167704,280,2208548,916108,80,7405632,ZHI,748324,80,222040,1005428,748244,164929,12200,9980,53880,748324]⟩,⟨[Ya,Qen,Qf1,Qa,Qk,Qf,Ql,Qi,Qm,Qt,QE,Qq,QpT,Qgj,Yc,Yg,QpC,QlC],[12,37548,5988,348372,1175464,400000,48,4244504,WT5,1148108,48,348324,748324,24125,7320,453592,(-133224),32328]⟩,⟨[Ya,Qen,Qf1,Qa,Qk,Qf,Ql,Qi,Qm,Qt,QE,Qq,QpT,Qgj,Yc,Yl,QGt,QlC],[12,37548,5988,348372,1175464,400000,48,4244504,WT5,1148108,48,348324,748324,24125,7320,(-409184),44408,32328]⟩,⟨[Ya,Qen,Qf1,Qh,Qk,Qf,Ql,Qi,Qm,Qt,QE,Qq,Qgj,Yc,Yx,WFz,QuS,QlC],[12,37548,5988,399952,1175464,400000,48,3844552,WT5,748156,48,748276,24125,7320,1068692,133224,748324,32328]⟩,⟨[Ya,Qen,Qf1,Qh,Qc,Qk,Qf,Ql,Qi,Qm,Zk,QE,Qq,Qgj,Yc,Yx,WFz,Q2q,QlC],[20,62580,9980,167704,280,2208548,916108,80,7404792,ZHI,748044,80,748244,164929,12200,783388,222040,748324,53880]⟩,⟨[Ya,Qf1,Qh,Qk,Qf,Ql,Qi,Qm,Qt,QE,QAe,QmC,Qq,Yh,Q2d,Qv,QlC,QuS],[12,5988,399952,1175464,400000,48,3844552,WT5,748156,48,133224,1201916,748276,7320,2165,37548,32328,748324]⟩,⟨[Ya,Qf1,Qo,Qa,Qk,Ql,Qi,Qm,QE,QAe,QmC,XY,QpT,Wfq,Yh,Qv,QlC,Qr],[4,1996,216108,16,358488,16,1032132,574136,16,44408,117864,100000,216108,15945,2440,12516,10776,632144]⟩,⟨[Ya,Qf1,Qa,Qk,Qf,Ql,Qe,QE,QAe,Qq,Yh,Q2d,Qv,QlC,Q2q,QY,Vn,QD,YR],[6,2994,100503,612293,224561,24,861204,24,66612,174162,3660,13363,18774,16164,73683,475810,(-73683),174210,251357]⟩,⟨[Ya,Qen,Qf1,Qh,Qk,Qf,Ql,Qi,Qm,Qt,QE,QAe,QmC,Qq,YS,Yh,QlC,QuS],[12,37548,5988,399952,1175464,400000,48,3844552,WT5,748156,48,133224,1201916,748276,2165,7320,32328,748324]⟩,⟨[Ya,Qen,Qf1,Qa,Qk,Ql,Qi,Qm,Qt,Zk,QE,QAe,Qq,QEM,ZJ,Yh,Wqg,QlC,Q2q],[4,12516,1996,533988,258488,16,2028548,574136,849050,49122,16,44408,133972,17864,449122,2440,65945,10776,49122]⟩,⟨[Ya,Qen,Qf1,Qa,Qk,Ql,Qi,Qm,Qt,QE,QAe,Qq,QpT,QEM,ZJ,XeT,QH1,QlC],[4,12516,1996,533988,258488,16,1930304,574136,898172,16,44408,133972,98244,17864,400000,58625,2440,10776]⟩,⟨[Ya,Qen,Qf1,Qa,Qk,Ql,Qi,Qm,Qt,QE,QAe,Qq,QpT,QEM,ZJ,Qui,Yc,QlC],[4,12516,1996,533988,258488,16,1930304,574136,898172,16,44408,133972,98244,17864,400000,58625,2440,10776]⟩,⟨[Ya,Qd,Qa,XQ,Qk,Qf,Ql,Qi,Qm,QE,Qq,QU,Ww,Qqb,ZR8,Wqh,Yf,WPo],[6,66612,174186,17427,528753,141021,24,1548198,861204,24,174162,24125,356735,213978,18774,2994,3660,16164]⟩,⟨[Ya,Qd,Qf1,Qp,Qk,Qf,Ql,Qi,Qm,QE,Qq,XS,Qqb,Q2d,Qv,Yz,QlC,Vr2],[28,310856,13972,683612,3241576,1432160,112,7224924,4018952,112,812756,1496480,998564,305705,87612,17080,75432,2244916]⟩,⟨[Ya,Qd,Qen,Qf1,Qj,Qk,Qf,Ql,Qi,Qm,QX,Qq,Qam,Qqb,WjO,QmG,WO3,W1b,WkK],[2,22204,6258,998,390382,287310,158066,8,516066,287068,8,274190,8,71342,(-18831),1220,5388,216136,274206]⟩,⟨[Ya,Qd,Qen,Qf1,Qa,Qk,Ql,Qi,Qm,QE,Qqb,WjO,QmG,WO3,Qr,Qnh,VaE,QZV],[4,44408,12516,1996,400016,258488,16,1032132,574136,16,142652,41375,2440,10776,1032144,400000,232216,116108]⟩,⟨[Ya,Qd,Qen,Qf1,Qo,Qa,Qk,Qf,Ql,Qi,Qm,QX,Qam,Qqb,WjO,QmG,WO3,Qr,QdV],[4,44408,12516,1996,365576,32,391816,133328,16,1032132,574136,16,16,142684,8039,2440,10776,498832,249468]⟩,⟨[Ya,Qd,Qk,Qf,Ql,Qi,Qm,QE,W5,Qam,Qqb,WEK,Qv,Ye,Qlt,Qyj,Qr,Zuy,Ys],[4,44408,391832,133328,16,1032132,574136,16,8,(-8),142636,8043,12516,1996,2440,10776,498800,365544,116116]⟩,⟨[Ya,Qd,Qo,Qa,Qk,Qf,Ql,Qi,Qm,QX,Qam,Qqb,WEK,Qv,Ye,Qlt,Qyj,Qr,W1b],[4,44408,365576,32,391816,133328,16,1032132,574136,16,16,142684,8039,12516,1996,2440,10776,498832,249468]⟩,⟨[Ya,Qd,Qa,Qk,Ql,Qe,QE,Qq,Qam,Qqb,WEK,Qv,Ye,Qlt,Qyj,QY,Vn,QD,W1b],[4,44408,1432232,258488,16,574136,16,1032216,400000,942652,(-58625),12516,1996,2440,10776,(-72),400000,116140,916108]⟩,⟨[Ya,Qd,Qen,Qk,Ql,Qi,Qm,QE,Qqb,QB,QLl,Qwx,Qz8,Q2k,Qr,ZvT,WP0,XM],[4,44408,12516,258488,16,1032132,574136,16,142652,1996,2440,(-58625),10776,632216,1032144,116108,400000,400016]⟩,⟨[Ya,Qd,Qen,Qj,Qk,Qf,Ql,Qi,Qm,QX,Qq,Qam,Qqb,Qwx,QB,QLl,Qz8,Qym,WF0],[2,22204,6258,390382,287310,158066,8,516066,287068,8,274190,8,71342,(-18831),998,1220,5388,216136,274206]⟩,⟨[Ya,Qd,Qen,Qo,Qa,Qk,Ql,Qi,Qm,QE,Qqb,Qwx,QB,QLl,Qz8,Qr,Qym,QWk],[4,44408,12516,232216,400016,258488,16,1032132,574136,16,142652,41375,1996,2440,10776,1032144,116108,400000]⟩,⟨[Ya,Qd,Qen,Qa,Qk,Ql,Qe,QE,Qq,Qam,Qqb,Qwx,QB,QLl,Qz8,QY,Vn,QD,Zuy],[4,44408,12516,516124,258488,16,574136,16,116108,400000,942652,(-58625),1996,2440,10776,916036,400000,116140,916108]⟩,⟨[Ya,Qd,Qf1,Qo,Qk,Ql,Zk,QE,Qq,Qfc,Qam,QA,Qqb,QqD,Qv,QH1,Qr,Q6l,W8],[12,133224,5988,632264,775464,48,116140,48,116092,400032,1083956,116044,995740,(-175875),37548,7320,2400024,32328,WT5]⟩,⟨[Ya,Qd,Qf1,Qc,Qk,Ql,Qe,Qm,QE,Qam,Qqb,QqD,Qv,QH1,Qr,Q6l,QaD,ZvT,Q2k],[4,44408,1996,16,258488,16,516066,58070,16,199992,542636,(-58625),12516,2440,832136,10776,200008,516124,832208]⟩,⟨[Ya,Qd,Qf1,Qo,Qa,Qk,Ql,Qe,Qm,QX,Qam,Qqb,QqD,Qv,QH1,Qr,Q6l,QaW,Qym],[4,44408,1996,232248,400016,258488,16,516066,58070,16,200008,542668,(-58625),12516,2440,1032144,10776,199992,316132]⟩]
private theorem YT:FQ.allOk 18 Ja=true:=by decide +kernel
private abbrev Jb:List FQ.C:=[⟨[Ya,Qd,Qf1,Qa,Qc,Qk,Ql,Qe,Qm,QE,QmC,Qam,QqD,Qv,QH1,Qr,Q6l,QrX,WOG],[16,177632,7984,2064496,116108,1033952,64,2064264,232280,64,126040,(-348324),310635,50064,9760,4360792,43104,232216,2180540]⟩,⟨[Ya,Qd,Qf1,Qk,Ql,Qe,Qm,QX,Qam,QfX,Qqb,QqD,Qv,QH1,Qr,Q6l,Qbm,Zuy,Ys],[20,222040,9980,1292440,80,2580330,290350,80,80,399984,2313356,(-293125),62580,12200,5160640,53880,80,2361432,1380748]⟩,⟨[Ya,Qd,Qf1,Qo,Qa,Qk,Ql,Qe,Qm,QX,Qam,QfX,Qqb,QqD,Qv,QH1,Qr,Q6l,W1b],[20,222040,9980,2361192,160,1292440,80,2580330,290350,80,80,399984,2313356,(-293125),62580,12200,5160720,53880,980684]⟩,⟨[Ya,Qd,Qf1,Qk,Ql,Qe,Qm,QX,Qam,QfX,Qqb,QqD,Qv,QH1,Qr,Q6l,Qbm,Z4,Qym],[20,222040,9980,1292440,80,2580330,290350,80,80,399984,2313356,(-293125),62580,12200,5160640,53880,80,2361432,980684]⟩,⟨[Ya,Qd,Qf1,Qo,Qa,Qk,Ql,Qe,Qm,QX,QmC,Qam,QqD,Qv,QH1,Qr,Q6l,Qh4,WOG],[4,44408,1996,232248,400016,258488,16,516066,58070,16,89596,(-116124),99441,12516,2440,1032144,10776,116140,632264]⟩,⟨[Ya,Qd,Qf1,Qa,Qk,Ql,Qe,QE,Qq,Qam,Qqb,QqD,Qv,QH1,QY,Vn,QD,Q6l,Qym],[4,44408,1996,1432232,258488,16,574136,16,1032216,400000,942652,(-58625),12516,2440,(-72),400000,116140,10776,916108]⟩,⟨[Ya,Qd,Qen,Qf1,Qo,Qk,Ql,Zk,QE,Qq,Qfc,Qam,QA,Qqb,Qui,Yb,Qr,QlC,W8],[12,133224,37548,5988,632264,775464,48,116140,48,116092,400032,1083956,116044,995740,175875,7320,2400024,32328,WT5]⟩,⟨[Ya,Qd,Qen,Qf1,Qc,Qk,Ql,Qe,Qm,QE,Qam,Qqb,Qui,Yb,Qr,QlC,QaD,ZvT,Q2k],[4,44408,12516,1996,16,258488,16,516066,58070,16,199992,542636,58625,2440,832136,10776,200008,516124,832208]⟩,⟨[Ya,Qd,Qen,Qf1,Qo,Qa,Qk,Ql,Qe,Qm,QX,Qam,Qqb,Qui,Yb,Qr,QlC,QaW,Qym],[4,44408,12516,1996,232248,400016,258488,16,516066,58070,16,200008,542668,58625,2440,1032144,10776,199992,316132]⟩,⟨[Ya,Qd,Qen,Qf1,Qa,Qc,Qk,Ql,Qe,Qm,QE,QmC,Qam,Xdo,Yb,Qr,QlC,QrX,We2],[16,177632,50064,7984,2064496,116108,1033952,64,2064264,232280,64,126040,(-348324),310635,9760,4360792,43104,232216,2180540]⟩,⟨[Ya,Qd,Qen,Qf1,Qp,Qk,Ql,Qe,Qm,Qfc,Qam,Qqb,Qui,Yb,Qr,QlC,Qby,YM,Z4],[4,44408,12516,1996,116092,258488,16,516066,58070,172036,516108,486724,58625,2440,916052,10776,16,116108,288144]⟩,⟨[Ya,Qd,Qen,Qf1,Qk,Ql,Qe,Qm,QX,Qam,QfX,Qqb,Qui,Yb,Qr,QlC,Qbm,Zuy,Ys],[20,222040,62580,9980,1292440,80,2580330,290350,80,80,399984,2313356,293125,12200,5160640,53880,80,2361432,1380748]⟩,⟨[Ya,Qd,Qen,Qf1,Qo,Qa,Qk,Ql,Qe,Qm,QX,Qam,QfX,Qqb,Qui,Yb,Qr,QlC,W1b],[20,222040,62580,9980,2361192,160,1292440,80,2580330,290350,80,80,399984,2313356,293125,12200,5160720,53880,980684]⟩,⟨[Ya,Qd,Qen,Qf1,Qk,Ql,Qe,Qm,QX,Qfc,Qam,Qqb,Qui,Yb,Qr,QlC,Qbm,YN,Z4],[4,44408,12516,1996,258488,16,516066,58070,16,133328,400000,409340,58625,2440,1032128,10776,16,116140,249484]⟩,⟨[Ya,Qd,Qen,Qf1,Qo,Qa,Qk,Ql,Qe,Qm,QX,QmC,Qam,Xdo,Yb,Qr,QlC,Qh4,We2],[4,44408,12516,1996,232248,400016,258488,16,516066,58070,16,89596,(-116124),99441,2440,1032144,10776,116140,632264]⟩,⟨[Ya,Qd,Qen,Qf1,Qa,Qk,Ql,Qe,QE,Qq,Qam,Qqb,Qui,Yb,QY,Vn,QD,QlC,Qym],[4,44408,12516,1996,1432232,258488,16,574136,16,1032216,400000,942652,58625,2440,(-72),400000,116140,10776,916108]⟩,⟨[Ya,Qd,Qen,Qf1,Qo,Qa,Qk,Ql,Qi,Qm,QE,Qfc,Qam,QA,Qqb,Yc,WPr,Qr,QlC],[12,133224,37548,5988,632216,48,775464,48,3096396,WT5,48,283892,851676,348324,995740,7320,175875,1703136,32328]⟩,⟨[Ya,Qd,Qen,Qf1,Qa,Qk,Ql,Qe,QE,Qq,Qam,QA,Qqb,Yc,WPr,QY,Vn,QD,QlC],[12,133224,37548,5988,632264,775464,48,WT5,48,348324,283892,916108,995740,7320,175875,(-916324),283892,348420,32328]⟩,⟨[Ya,Qen,Qf1,Qa,Qk,Qf,Ql,Qi,Qm,QE,Qq,Qfc,W5,Qam,QA,YO,QpC,Qlt,Qyj],[18,56322,8982,244896,2009341,209105,72,4644594,2583612,72,881864,40858,318520,(-195946),413071,(-113226),(-199836),10980,48492]⟩,⟨[Ya,Qen,Qf1,Qh,Qj,Qk,Qf,Ql,Qi,Qm,QE,Qq,W5,Qam,Yl,QGt,Qlt,Qyj,ZR3],[60,187740,29940,503112,840,8870616,503352,240,15481980,8612040,240,4489704,2244972,(-2244972),(-2794244),222040,36600,161640,494787]⟩,⟨[Ya,Qa,Qk,Qf,Ql,Qi,Qm,QE,Qq,Qfc,W5,QA,Yl,QGt,Qlt,Qyj,Zug,Qv,Ye],[96,2089896,9475494,1180542,384,24771168,13779264,384,4180752,348540,1045620,2921514,1318960,355264,58560,258624,(-293919),300384,47904]⟩,⟨[Ya,Qen,Qf1,Qa,Qk,Ql,Qi,Qm,Qt,QX,Qq,Qam,QA,QfX,Yl,QGt,Qlt,Qyj,ZRL],[12,37548,5988,632264,775464,48,3599292,WT5,502896,48,632168,48,490342,141922,906924,44408,7320,32328,175875]⟩,⟨[Ya,Qen,Qf1,Qa,Qk,Qf,Ql,Qi,Qm,Zk,QE,QAe,Qq,Qfc,Qam,QA,WFz,Qlt,Qyj],[18,56322,8982,244896,1690821,527625,72,5600154,2583612,318520,72,86610,563344,40858,(-195946),413071,113226,10980,48492]⟩]
private theorem YU:FQ.allOk 18 Jb=true:=by decide +kernel
private abbrev Jc:List FQ.C:=[⟨[Ya,Qd,Qh,Qc,Qk,Qf,Ql,Qi,Qm,Zk,QE,QmC,Qq,QU,Qv,Ye,Ym,QBi,Yo,WO3],[20,222040,167704,280,1878690,586250,80,7404792,ZHI,748044,80,783388,748244,329858,62580,9980,12200,187081,187081,53880]⟩,⟨[Ya,Qd,Qh,Qk,Qf,Ql,Qi,Qm,Qt,QE,QmC,Qq,QU,Qv,Ye,Yo,Ym,QpQ,WO3],[6,66612,199976,563607,175875,24,1922276,861204,374078,24,534346,374138,24125,18774,2994,187081,3660,187081,16164]⟩,⟨[Ya,Qd,Qh,Qk,Qf,Ql,Qi,Qm,Qt,QE,QmC,Qq,QU,Qv,Ye,Ym,QpQ,Yo,WO3],[6,66612,199976,563607,175875,24,1922276,861204,374078,24,534346,374138,24125,18774,2994,3660,187081,187081,16164]⟩,⟨[Ya,Qd,Qh,Qc,Qk,Qf,Ql,Qi,Qm,Zk,QE,QmC,Qq,QU,QNe,QB,Wfr,QBi,Yp,Qz8],[20,222040,167704,280,1878690,586250,80,7404792,ZHI,748044,80,783388,748244,329858,62580,9980,12200,187081,187081,53880]⟩,⟨[Ya,Qd,Qh,Qk,Qf,Ql,Qi,Qm,Qt,QE,QmC,Qq,QU,Yp,QNe,QB,Wfr,QpQ,Qz8],[6,66612,199976,563607,175875,24,1922276,861204,374078,24,534346,374138,24125,187081,18774,2994,3660,187081,16164]⟩,⟨[Ya,Qd,Qh,Qk,Qf,Ql,Qi,Qm,Qt,QE,QmC,Qq,QU,QNe,QB,Wfr,QpQ,Yp,Qz8],[6,66612,199976,563607,175875,24,1922276,861204,374078,24,534346,374138,24125,18774,2994,3660,187081,187081,16164]⟩,⟨[Ya,Qd,Qh,Qc,Qk,Qf,Ql,Qi,Qm,Zk,QE,QmC,Qq,QU,QNe,Qm2,Yf,QBi,Yq,Qz8],[20,222040,167704,280,1878690,586250,80,7404792,ZHI,748044,80,783388,748244,329858,62580,9980,12200,187081,187081,53880]⟩,⟨[Ya,Qd,Qh,Qc,Qk,Qf,Ql,Qi,Qm,Zk,QE,QmC,Qq,QU,Yq,QNe,Qm2,Yf,QBi,Qz8],[20,222040,167704,280,1878690,586250,80,7404792,ZHI,748044,80,783388,748244,329858,187081,62580,9980,12200,187081,53880]⟩,⟨[Ya,Qd,Qh,Qk,Qf,Ql,Qi,Qm,Qt,QE,QmC,Qq,QU,QNe,Qm2,Yf,QpQ,Yq,Qz8],[6,66612,199976,563607,175875,24,1922276,861204,374078,24,534346,374138,24125,18774,2994,3660,187081,187081,16164]⟩,⟨[Ya,Qd,Qa,Qc,XQ,Qk,Qf,Ql,Qi,Qm,QE,Qq,QU,Ww,WFN,Yr,Qqb,Yf,QBi,WPo],[30,333060,435570,435360,63,2817909,879249,120,7740990,4306020,120,870810,265745,1145147,93870,14970,199170,18300,108840,80820]⟩]
private theorem YW:FQ.allOk 19 Jc=true:=by decide +kernel
private abbrev Jd:List FQ.C:=[⟨[Ya,Qp,Qc,Qk,Qf,Ql,Qi,Qm,Zk,QE,QAe,Qq,QU,Qv,Ye,WFN,Yg,Yi,Yj,QBi,Yu],[20,167704,280,1878690,586250,80,7404792,ZHI,748044,80,222040,580540,329858,19859,9980,42721,1005428,53880,12200,150481,36600]⟩,⟨[Ya,Qp,Qk,Qf,Ql,Qi,Qm,Qt,Zk,QE,QAe,Qq,QU,WFN,Yr,Yt,Yg,Yi,Yj,QBi,W1t],[14,141264,1315083,410375,56,5136004,2009476,59482,488020,56,155428,406378,218965,43806,2767,4219,751542,37716,8540,122005,29839]⟩,⟨[Ya,Qp,Qk,Qf,Ql,Qi,Qm,Qt,Zk,QE,QAe,Qq,QU,Ww,Yy,Yt,Yg,Yi,Yj,QpQ,Yu],[6,21462,563607,175875,24,2005746,861204,64572,130992,24,66612,174162,67789,91186,18774,2994,243930,16164,3660,32328,32748]⟩,⟨[Ya,Qa,Qk,Qf,Ql,Qi,Qm,Qt,QE,QAe,Qq,QU,Ww,WFN,Yr,Yg,Yi,Yj,QpQ,W1t],[6,44034,563607,175875,24,1634232,861204,86034,24,66612,174162,24125,244010,18774,2994,112938,16164,3660,54096,10980]⟩]
private theorem Y2:FQ.allOk 20 Jd=true:=by decide +kernel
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
  have d3:=h.q.hc
  have d4:=h.q.hi
  have d6:=h.q.hL
  have d7:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨Q,j,a6,b8⟩|⟨Q,j⟩|⟨Q,j⟩|⟨Q,j⟩|⟨Q,j⟩
  ·rcases compatibleZero67x0 (mix) Q (by decide) with ⟨F,S,l,a8⟩|⟨F,S,l,a8,b7⟩;exact jnp17 YZ 0 d3 d7 d4 h.q.hs h.b0 h.cz un ut yn ezr erz Q j a6 b8 a8;exact jnp17 YZ 1 d3 d7 d4 h.q.hs h.b0 un ut yn ezr erz Q j a6 b8 a8 b7
  ·rcases compatibleZero67x1 (mix) Q (by decide) with ⟨F,S⟩|⟨F,S,l⟩;exact jnp17 YZ 2 d3 d6 h.q.hX d7 d4 h.q.hv.1 h.b0 h.cz un ut yn ezr erz Q j S;exact jnp17 YZ 3 d3 d6 h.q.hX d7 d4 h.q.hv.1 h.b0 un ut yn ezr erz Q j S l
  ·obtain ⟨F,S⟩:=compatibleZero67x2 (mix) Q (by decide)
   exact jnp17 YZ 4 d3 d6 h.q.hX d7 d4 h.q.hr h.b0 h.cz un ut yn ezr erz Q j S
  ·obtain ⟨F,S⟩:=compatibleZero67x3 (mix) Q (by decide)
   exact jnp17 YZ 5 d3 d6 h.q.hX d7 d4 h.q.hr h.b0 h.cz un ut yn ezr erz Q j S
  ·rcases compatibleZero67x4 (mix) Q (by decide) with ⟨F,S,l⟩|⟨F,S,l⟩|⟨F,S⟩;rcases splitGap53 h.q.hp (by decide) (1) with A|A;exact jLb fun D=>FQ.f6 YY 0 h.q.hv.1 ez kwz Q A;exact jnp17 YZ 6 d3 d6 d4 h.b0 h.so h.cz un ut yn ez kz Q j S l A;exact jnp17 YZ 7 d3 d6 h.q.hX h.q.he.2 d4 h.b0 un ut yn ez kz kwz Q j S l;rcases splitGap53 h.q.hp (by decide) (3) with A|A;exact jLb fun D=>FQ.f6 YY 1 h.q.hv.1 ez kwz F A;exact jnp17 YZ 8 d3 d6 h.q.hX d4 h.b0 h.so h.cz un ut yn ez kz j F S A

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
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
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨Q,j⟩|⟨Q,j⟩|⟨Q,j,a6⟩|⟨Q,j,a6⟩|⟨Q,j⟩
  ·rcases compatibleFar67x0 (costs53 mix hp) Q (by decide) with ⟨F,S⟩|⟨F,S,l⟩;rcases hf with A|A;exact jnp18 YT 0 d6 d5 d8 h.q.hK d3 d7 d4 un ut uv yn cm hg ie j S A;exact jnp18 YT 1 d6 d5 d8 h.q.ha d3 d7 d4 un ut av yn cm hg ie Q j S A;rcases hf with A|A;exact jnp18 YT 2 d6 d5 d8 d3 d7 d4 un ut uv yn cm hg ie Q j l A;exact jnp18 YT 3 d6 d5 d8 h.q.ha d3 d7 d4 un ut av yn cm hg ie Q j l A
  ·rcases h.far1 hg more Q with F|F
   ·obtain ⟨A,a2,a4⟩:=compatibleFar67x1 (costs53 mix hp) Q (by decide)
    rcases hf with I|I;exact jnp18 YT 4 d6 d8 d3 d7 d4 un ut uv yn cm hg ie Q j F a4 I;exact jnp18 YT 5 d6 d8 h.q.hv.1 d3 d7 d4 un ut av yn cm hg ie Q j F a4 I
   ·rcases h.bucket hg with A|⟨A,a2⟩|⟨A,a2⟩|⟨A,a2⟩
    ·exact jLb fun D=>FQ.f1 Y4 0 F A
    ·obtain ⟨I,N,W⟩:=compatibleFar67x1 (costs53 mix hp) Q (by decide)
     exact jnp18 YT 6 d6 d5 d9 d3 d7 d4 un ut uv yn ie gr Q j F a2 W
    ·obtain ⟨I,N,W⟩:=compatibleFar67x1 (costs53 mix hp) Q (by decide)
     exact jnp18 YT 7 d6 d5 d9 d3 d7 d4 un ut uv yn ie gr Q j A a2 W
    ·rcases hf with I|I
     ·obtain ⟨J,b2,a9⟩:=compatibleFar67x1 (costs53 mix hp) Q (by decide)
      exact jnp18 YT 8 d6 d5 d8 d3 d7 d4 un ut uv yn ie Q j A a2 I a9
     ·obtain ⟨J,b2,a9⟩:=compatibleFar67x1 (costs53 mix hp) Q (by decide)
      exact jnp18 YT 9 d6 d5 d8 h.q.ha d3 d7 d4 un ut av yn ie Q j A a2 I a9
  ·rcases compatibleFar67x2 (costs53 mix hp) Q (by decide) with ⟨F,S,l⟩|⟨F,S⟩;rcases hf with A|A;exact jnp18 YT 10 d5 d8 d3 d7 d4 un ut uv yn cm hg ie a6 F S l A;rcases h.vCases with I|⟨I,N,W,o,b3,b6⟩;exact jnp18 YT 11 d5 h.q.he.1 d9 d3 d4 un ut yn cm hg ef gr Q a6 S l I;rcases step53 r (17) with J|J;exact jLb fun D=>FQ.f5 Y5 0 hg F A N o J;exact jnp18 YT 12 d5 d9 d3 d7 d4 h.pay.pole.1 yn cm ie a6 F S l A I N b6 J;rcases hf with A|A;exact jnp18 YT 13 d6 d5 d8 d3 d7 d4 un ut uv yn cm hg ie j a6 S A;exact jnp18 YT 14 d6 d5 d9 d3 d4 un ut uv av yn cm ie her hw a6 F S A
  ·obtain ⟨F,S⟩:=compatibleFar67x3 (costs53 mix hp) Q (by decide)
   exact jnp18 YT 15 d6 d5 d9 d3 d4 un ut uv yn cm ie gr her hw Q a6 S
  ·obtain ⟨F,S⟩:=compatibleFar67x4 (costs53 mix hp) Q (by decide)
   exact jnp18 YT 16 d6 d5 d9 d3 d4 un ut uv yn cm ie gr her hw Q j S

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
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
  rcases h.step hg with O|O
  ·specialize eqn2 O
   simp only[TSpec62,psiSpec] at eqn2
   specialize eqn O
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=sharedNear67 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
   have nu2:=nu
   have lmu2:=lmu
   have xmu2:=xmu
   have nuq2:=nuq
   rcases alignedNearPsi67 eqn eqn2 um67 ur67 (by decide) with ⟨⟨K,U⟩,eqn2⟩|⟨⟨K,U,B,a3⟩,eqn2⟩|⟨⟨K,U,B,a3⟩,eqn2⟩|⟨⟨K,U,B⟩,eqn2⟩
   ·rcases nu2 with F|F
    ·rcases nu with A|A
     ·obtain ⟨I,N⟩:=eqn2
      exact jnp19 YW 0 d6 d7 d8 d3 d4 d5 un ut av yn hg ie hs hL hX U F I N
     ·obtain ⟨I,N⟩:=eqn2
      exact jnp19 YW 1 d6 d7 d3 d4 d5 un ut uv yn hg ie hs hL hX K U A N
    ·rcases nu with A|A
     ·obtain ⟨I,N⟩:=eqn2
      exact jnp19 YW 2 d6 d7 d3 d4 d5 un ut uv yn hg ie hs hL hX U F I N
     ·obtain ⟨I,N⟩:=eqn2
      exact jnp19 YW 2 d6 d7 d3 d4 d5 un ut uv yn hg ie hs hL hX U F I N
   ·rcases nu2 with F|F
    ·rcases nu with A|A
     ·obtain ⟨I,N,W,o⟩:=eqn2
      exact jnp19 YW 3 d6 d7 d8 d3 d4 d5 un ut av yn hg ie hs U B a3 F I o
     ·obtain ⟨I,N,W,o⟩:=eqn2
      exact jnp19 YW 4 d6 d7 d3 d4 d5 un ut uv yn hg ie hs K U B a3 A o
    ·rcases nu with A|A
     ·obtain ⟨I,N,W,o⟩:=eqn2
      exact jnp19 YW 5 d6 d7 d3 d4 d5 un ut uv yn hg ie hs U B a3 F I o
     ·obtain ⟨I,N,W,o⟩:=eqn2
      exact jnp19 YW 5 d6 d7 d3 d4 d5 un ut uv yn hg ie hs U B a3 F I o
   ·rcases nu2 with F|F
    ·rcases nu with A|A
     ·obtain ⟨I,N,W,o⟩:=eqn2
      exact jnp19 YW 6 d6 d7 d8 d3 d4 d5 un ut av yn hg ie hs U B a3 F I o
     ·obtain ⟨I,N,W,o⟩:=eqn2
      exact jnp19 YW 6 d6 d7 d8 d3 d4 d5 un ut av yn hg ie hs U B a3 F I o
    ·rcases nu with A|A
     ·obtain ⟨I,N,W,o⟩:=eqn2
      exact jnp19 YW 7 d6 d7 d8 d3 d4 d5 un ut av yn hg ie hs K U B a3 A o
     ·obtain ⟨I,N,W,o⟩:=eqn2
      exact jnp19 YW 8 d6 d7 d3 d4 d5 un ut uv yn hg ie hs U B a3 F I o
   ·rcases nu2 with F|F
    ·rcases nu with A|A
     ·obtain ⟨I,N,W⟩:=eqn2
      exact jnp19 YW 9 d6 h.q.hi d8 h.q.hs d3 d4 d5 un ut yn ie hs rv lmu2 xmu2 O B F W
     ·obtain ⟨I,N,W⟩:=eqn2
      exact jnp19 YW 9 d6 h.q.hi d8 h.q.hs d3 d4 d5 un ut yn ie hs rv lmu2 xmu2 O B F W
    ·rcases nu with A|A
     ·obtain ⟨I,N,W⟩:=eqn2
      exact jnp19 YW 9 d6 h.q.hi d8 h.q.hs d3 d4 d5 un ut yn ie hs rv lmu xmu O B A W
     ·obtain ⟨I,N,W⟩:=eqn2
      exact jnp18 YT 17 d6 h.q.hi h.q.hs d3 d4 d5 un ut yn ie hs rv O K U B W
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with F|F;rcases nu with A|A;exact jnp20 Y2 0 h.q.hv.2 d8 d3 d4 d5 un ut av yn cm ie hs hL hX lmu2 O y2 y F A;exact jnp20 Y2 1 h.q.hv.2 d3 d4 d5 un ut uv av yn cm ie hs lmu2 xmu2 xmu O y2 y F A;rcases nu with A|A;exact jnp20 Y2 2 h.q.hv.2 d3 d4 d5 un ut uv av yn cm ie hs rv lmu xmu O y2 y F A;exact jnp20 Y2 3 h.q.hi d3 d4 d5 un ut uv yn cm ie hs rv lmu2 xmu2 O y2 y F A

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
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
   simp only[Main,TSpec62,psiSpec] at extra
   specialize one O
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨K,U,B,a3⟩|⟨K,U,B⟩|⟨K,U,B⟩|⟨K,U⟩|⟨K,U,B,a3⟩|⟨K,U,B⟩|⟨K,U,B,_⟩|⟨K,U⟩
   ·exact jLb fun D=>FQ.f8 YV 0 d7 e1 e5 d3 e3 hg hw high.eq K
   ·exact jLb fun D=>FQ.f8 YV 1 d7 e1 e5 d3 e3 hg hw high.eq K
   ·obtain ⟨F,S,l⟩:=compatibleMain67x2 (extra) K (by decide)
    rcases step53 r (15) with A|A;exact jLb fun D=>FQ.f8 YV 2 d7 e1 e5 d3 e3 hg high.eq K A;exact jnp18 YT 18 d5 d6 e1 d3 e3 d4 un ut yn ie hw O K U B l A
   ·obtain ⟨F,S⟩:=compatibleMain67x3 (extra) K (by decide)
    rcases splitGap53 h.q.hp (by decide) (6) with A|A;exact jLb fun D=>FQ.f9 Y3 0 e4 d7 e1 e5 d3 e3 hg high.eq K A;rcases h.vCases with I|⟨I,N,W,o,b3,b6⟩;rcases step53 k (8) with J|J;exact jnp18 YT 19 d5 e0 d6 d7 d3 e3 d4 un ut ay ie high.eq O K U S A J;rcases step53 r (14) with V|V;exact jLb fun D=>FQ.f5 Y5 1 e5 hg high.eq K J V;rcases splitGap53 h.q.hp (by decide) (7) with s|s;exact jnp18 YT 20 d5 e0 d6 d8 d3 d4 un ut yn O K U S I J V s;exact jnp18 YT 21 d5 e0 d6 e2 d8 d3 e3 d4 un ut ay high.eq O K U S I s;rcases splitGap53 h.q.hp (by decide) (7) with J|J;exact jLb fun D=>FQ.f6 YY 2 e4 hg high.eq K N o J;exact jLb fun D=>FQ.f7 YX 0 d8 ie hw high.eq O I N J
   ·obtain ⟨F,S,l,a8⟩:=compatibleMain67x4 (extra) K (by decide)
    rcases splitGap53 h.q.hp (by decide) (5) with A|A;exact jLb fun D=>FQ.f9 Y3 1 e4 d7 e1 e5 d3 e3 hg high.eq K A;rcases h.vCases with I|⟨I,N,W,o,b3,b6⟩;rcases step53 r (12) with J|J;exact jLb fun D=>FQ.f9 Y3 2 d7 e5 d3 e3 hg ie high.eq K A J;rcases splitGap53 h.q.hp (by decide) (6) with V|V;exact jnp18 YT 22 d5 d3 e3 d4 un ut yn la high.eq O K U B a3 a8 I J V;exact jnp18 YT 23 d5 e2 d8 d3 e3 d4 un ut ay high.eq O K U B a3 a8 I V;rcases splitGap53 h.q.hp (by decide) (6) with J|J;exact jLb fun D=>FQ.f6 YY 3 e4 hg high.eq K N o J;exact jnp18 YT 24 d5 d8 d3 d4 d9 yn ie high.eq O K U B a3 a8 I N b6 J
   ·obtain ⟨F,S,l⟩:=compatibleMain67x5 (extra) K (by decide)
    rcases step53 r (10) with A|A;exact jLb fun D=>FQ.f8 YV 3 d7 e1 e5 d3 e3 hg high.eq K A;rcases h.vCases with I|⟨I,N,W,o,b3,b6⟩;rcases splitGap53 h.q.hp (by decide) (5) with J|J;rcases step53 w (21) with V|V;rcases step53 i (0) with s|s;exact jLb fun D=>FQ.f9 Y3 3 e4 d7 e5 d3 hg la high.eq K J s;exact jnp18 YT 25 d5 e0 d3 d4 un ut yn O U B F l A I J V s;exact jLb fun D=>FQ.f7 YX 1 e4 d7 e1 d3 e3 K J V;rcases step53 k (10) with V|V;exact jnp18 YT 26 d5 e0 d7 d3 e3 d4 un ut ay ie high.eq O K U B l J V;exact jnp18 YT 27 d5 e0 e2 d8 d3 d4 un ut yn O K U B l I J V;rcases step53 r (12) with J|J;exact jLb fun D=>FQ.f5 Y5 2 hg high.eq K N o J;exact jnp18 YT 28 d5 e0 d8 d3 d4 d9 yn ie high.eq O K U B l I N b6 J
   ·rcases h.vCases with F|⟨F,S,l,a8,b7,c1⟩
    ·obtain ⟨A,a2,a4,_⟩:=compatibleMain67x6 (extra) K (by decide)
     rcases h.mains60 high with ⟨I,N⟩|⟨I,N,W,o⟩|⟨I,N,W,o⟩|⟨I,N,W,o,b3⟩|⟨I,N,W,o,b3⟩;exact jnp18 YT 29 d5 d6 e2 d3 d4 av yn ie lm high.eq high.w2 O K U B F a4 I;rcases splitGap53 h.q.hp (by decide) (5) with J|J;rcases step53 r (10) with V|V;exact jLb fun D=>FQ.f7 YX 2 d7 e1 e5 hg lm high.eq N V;exact jnp18 YT 30 d5 d6 e5 d3 d4 d9 ut yn high.eq O K U B F a4 W J V;exact jnp18 YT 31 d5 d6 e2 d8 d3 d4 d9 ut ay high.eq O K U B F a4 N J;rcases step53 k (13) with J|J;exact jLb fun D=>FQ.f8 YV 4 e4 lm high.eq O K F N J;exact jnp18 YU 0 d5 d6 d8 e5 d3 d4 d9 ut yn hg high.eq K U B F a4 W J;rcases splitGap53 (remAeps73 a) (by decide) (0) with J|J;exact jLb fun D=>FQ.f8 YV 5 d7 ay ie lm high.eq N J;rcases step53 p (71) with V|V;rcases step53 w (22) with s|s;exact jLb fun D=>FQ.f10 Y1 0 e2 d7 ya hg ie high.eq K o J V s;rcases step53 r (12) with a0|a0;rcases step53 e (0) with a1|a1;exact jLb fun D=>FQ.f7 YX 3 d7 ie lm high.eq O s a0 a1;rcases splitGap53 h.q.hp (by decide) (5) with a7|a7;exact jLb fun D=>FQ.f8 YV 6 e4 d7 e1 ya lm high.eq J s a7;exact jLb fun D=>FQ.f2 Y0 0 a0 a1 a7;rcases splitGap53 h.q.hp (by decide) (6) with a1|a1;exact jnp18 YU 1 d5 d6 d3 d4 d9 ut ay high.eq high.w5 O K U B F a4 W a0 a1;exact jnp18 YU 2 d5 d6 e2 d8 d3 d4 d9 ut ay high.eq high.w5 O K U B F a4 a1;rcases step53 r (11) with s|s;exact jLb fun D=>FQ.f7 YX 4 d7 e1 ya hg ie lm J s;rcases step53 k (13) with a0|a0;rcases step53 e (0) with a1|a1;exact jLb fun D=>FQ.f8 YV 7 d7 ie lm high.eq O K a0 a1;rcases splitGap53 h.q.hp (by decide) (5) with a7|a7;exact jLb fun D=>FQ.f2 Y0 1 e4 s a7;exact jnp18 YU 3 d5 d6 d3 d4 d9 ut ay high.eq high.w5 O K U B F a4 W a1 a7;exact jnp18 YU 4 d5 d6 e2 d8 d3 d4 d9 ut ay hg high.eq K U B F a4 N a0;rcases splitGap53 (remAeps73 a) (by decide) (0) with J|J;exact jLb fun D=>FQ.f8 YV 5 d7 ay ie lm high.eq N J;rcases step53 p (71) with V|V;rcases step53 w (22) with s|s;exact jLb fun D=>FQ.f10 Y1 0 e2 d7 ya hg ie high.eq K o J V s;rcases step53 r (12) with a0|a0;rcases step53 e (0) with a1|a1;exact jLb fun D=>FQ.f7 YX 3 d7 ie lm high.eq O s a0 a1;rcases splitGap53 h.q.hp (by decide) (5) with a7|a7;exact jLb fun D=>FQ.f8 YV 6 e4 d7 e1 ya lm high.eq J s a7;exact jLb fun D=>FQ.f2 Y0 0 a0 a1 a7;rcases splitGap53 h.q.hp (by decide) (6) with a1|a1;exact jnp18 YU 1 d5 d6 d3 d4 d9 ut ay high.eq high.w5 O K U B F a4 W a0 a1;exact jnp18 YU 2 d5 d6 e2 d8 d3 d4 d9 ut ay high.eq high.w5 O K U B F a4 a1;rcases step53 r (11) with s|s;exact jLb fun D=>FQ.f7 YX 4 d7 e1 ya hg ie lm J s;rcases step53 k (13) with a0|a0;rcases step53 e (0) with a1|a1;exact jLb fun D=>FQ.f8 YV 7 d7 ie lm high.eq O K a0 a1;rcases splitGap53 h.q.hp (by decide) (5) with a7|a7;exact jLb fun D=>FQ.f2 Y0 1 e4 s a7;exact jnp18 YU 3 d5 d6 d3 d4 d9 ut ay high.eq high.w5 O K U B F a4 W a1 a7;exact jnp18 YU 4 d5 d6 e2 d8 d3 d4 d9 ut ay hg high.eq K U B F a4 N a0
    ·obtain ⟨A,a2,a4,_⟩:=compatibleMain67x6 (extra) K (by decide)
     rcases h.mains60 high with ⟨I,N⟩|⟨I,N,W,o⟩|⟨I,N,W,o⟩|⟨I,N,W,o,b3⟩|⟨I,N,W,o,b3⟩;exact jLb fun D=>FQ.f1 Y4 1 b7 I;rcases splitGap53 h.q.hp (by decide) (5) with J|J;exact jLb fun D=>FQ.f7 YX 5 e4 e1 hg high.eq high.w2 F S J;exact jnp18 YU 5 d5 d6 d8 d3 d4 d9 yn ie high.eq O K U B F S c1 a4 J;exact jLb fun D=>FQ.f6 YY 4 e4 d8 high.w2 F S W;exact jLb fun D=>FQ.f6 YY 5 ie high.w2 F S N;exact jLb fun D=>FQ.f6 YY 5 ie high.w2 F S N
   ·rcases se O K with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.vCases with F|⟨F,S,l,a8,b7,c1⟩
     ·obtain ⟨A,a2⟩:=compatibleMain67x7 (extra) K (by decide)
      rcases h.mains60 high with ⟨I,N⟩|⟨I,N,W,o⟩|⟨I,N,W,o⟩|⟨I,N,W,o,b3⟩|⟨I,N,W,o,b3⟩;exact jnp18 YU 6 d5 e0 d6 e2 d3 d4 av yn ie lm high.eq high.w2 O K y7 F a2 I;rcases splitGap53 h.q.hp (by decide) (5) with J|J;rcases step53 r (10) with V|V;exact jLb fun D=>FQ.f7 YX 2 d7 e1 e5 hg lm high.eq N V;exact jnp18 YU 7 d5 e0 d6 e5 d3 d4 d9 ut yn high.eq O K y7 F a2 W J V;exact jnp18 YU 8 d5 e0 d6 e2 d8 d3 d4 d9 ut ay high.eq O K y7 F a2 N J;rcases step53 k (17) with J|J;exact jLb fun D=>FQ.f8 YV 8 e4 lm high.eq O K F N J;exact jnp18 YU 9 d5 e0 d6 d8 e5 d3 d4 d9 ut yn hg high.eq eq7 y7 F a2 W J;rcases splitGap53 (remAeps73 a) (by decide) (0) with J|J;exact jLb fun D=>FQ.f8 YV 5 d7 ay ie lm high.eq N J;rcases step53 p (231) with V|V;rcases step53 w (22) with s|s;exact jLb fun D=>FQ.f10 Y1 1 e2 d7 ya hg ie high.eq K o J V s;rcases step53 r (12) with a0|a0;rcases step53 e (0) with a1|a1;exact jLb fun D=>FQ.f7 YX 3 d7 ie lm high.eq O s a0 a1;exact jnp18 YU 10 d5 e0 d6 e1 d3 d4 d9 ut lm high.eq O K y7 F a2 J s a1;rcases splitGap53 h.q.hp (by decide) (6) with a1|a1;exact jnp18 YU 11 d5 e0 d6 d3 d4 d9 ut ay high.eq high.w5 O K y7 F a2 W a0 a1;exact jnp18 YU 12 d5 e0 d6 e2 d8 d3 d4 d9 ut ay high.eq high.w5 O K y7 F a2 a1;rcases step53 r (11) with s|s;exact jLb fun D=>FQ.f7 YX 4 d7 e1 ya hg ie lm J s;rcases step53 k (17) with a0|a0;rcases step53 e (0) with a1|a1;exact jLb fun D=>FQ.f8 YV 9 d7 ie lm high.eq O K a0 a1;exact jnp18 YU 13 d5 e0 d6 d3 d4 d9 ut ay lm high.eq O K y7 F a2 W s a1;exact jnp18 YU 14 d5 e0 d6 e2 d8 d3 d4 d9 ut ay hg high.eq eq7 y7 F a2 N a0;rcases splitGap53 (remAeps73 a) (by decide) (0) with J|J;exact jLb fun D=>FQ.f8 YV 5 d7 ay ie lm high.eq N J;rcases step53 p (231) with V|V;rcases step53 w (22) with s|s;exact jLb fun D=>FQ.f10 Y1 1 e2 d7 ya hg ie high.eq K o J V s;rcases step53 r (12) with a0|a0;rcases step53 e (0) with a1|a1;exact jLb fun D=>FQ.f7 YX 3 d7 ie lm high.eq O s a0 a1;exact jnp18 YU 10 d5 e0 d6 e1 d3 d4 d9 ut lm high.eq O K y7 F a2 J s a1;rcases splitGap53 h.q.hp (by decide) (6) with a1|a1;exact jnp18 YU 11 d5 e0 d6 d3 d4 d9 ut ay high.eq high.w5 O K y7 F a2 W a0 a1;exact jnp18 YU 12 d5 e0 d6 e2 d8 d3 d4 d9 ut ay high.eq high.w5 O K y7 F a2 a1;rcases step53 r (11) with s|s;exact jLb fun D=>FQ.f7 YX 4 d7 e1 ya hg ie lm J s;rcases step53 k (17) with a0|a0;rcases step53 e (0) with a1|a1;exact jLb fun D=>FQ.f8 YV 9 d7 ie lm high.eq O K a0 a1;exact jnp18 YU 13 d5 e0 d6 d3 d4 d9 ut ay lm high.eq O K y7 F a2 W s a1;exact jnp18 YU 14 d5 e0 d6 e2 d8 d3 d4 d9 ut ay hg high.eq eq7 y7 F a2 N a0
     ·obtain ⟨A,a2⟩:=compatibleMain67x7 (extra) K (by decide)
      rcases h.mains60 high with ⟨I,N⟩|⟨I,N,W,o⟩|⟨I,N,W,o⟩|⟨I,N,W,o,b3⟩|⟨I,N,W,o,b3⟩;exact jLb fun D=>FQ.f1 Y4 1 b7 I;rcases splitGap53 h.q.hp (by decide) (5) with J|J;exact jLb fun D=>FQ.f7 YX 5 e4 e1 hg high.eq high.w2 F S J;exact jnp18 YU 15 d5 e0 d6 d8 d3 d4 d9 yn ie high.eq O K y7 F S c1 a2 J;exact jLb fun D=>FQ.f6 YY 4 e4 d8 high.w2 F S W;exact jLb fun D=>FQ.f6 YY 5 ie high.w2 F S N;exact jLb fun D=>FQ.f6 YY 5 ie high.w2 F S N
    ·rcases h.vCases with F|⟨F,S,l,a8,b7,c1⟩
     ·obtain ⟨A,a2⟩:=compatibleMain67x7 (extra) K (by decide)
      exact jnp18 YU 16 d5 e0 d6 e2 d8 d3 d4 un ut yn lm high.eq high.w2 O U ge8 F a2
     ·obtain ⟨A,a2⟩:=compatibleMain67x7 (extra) K (by decide)
      exact jnp18 YU 17 d5 e0 d6 d8 d3 d4 d9 yn ie high.eq high.w2 O U ge8 F S c1 a2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact jnp18 YU 18 e0 d6 d8 d3 e3 d4 un ut yn ie lm la high.eq high.w2 O b1 y y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 O with F|⟨F,S,l⟩|F;exact jnp18 YU 19 e0 d6 e4 d7 d3 e3 d4 un ut yn ie la high.eq O b1 y y2 F;exact jnp18 YU 20 d8 d3 e3 d4 un ut yn ie lm la high.w2 O b1 y y2 F S l;exact jnp18 YU 21 e0 d6 d8 d3 d4 un ut uv ay ie high.eq high.w2 high.w5 O b1 y y2 F
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact jnp18 YU 22 e0 d6 d8 d3 e3 d4 un ut av yn cm ie lm high.eq high.w2 b1 y y2
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLedger65_s4_high_01
