import Mathlib.Tactic.Linarith
import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Rates85CompatibleRows67
import ProximityPrize.SubmissionBinaryLower.Rates85EdgePrice70
import ProximityPrize.SubmissionBinaryLower.Rates85Ledger65_s4_joint_01
import ProximityPrize.SubmissionBinaryLower.Rates85LongDueShort70
import ProximityPrize.SubmissionBinaryLower.Rates85MoreEdge72row1_72315
import ProximityPrize.SubmissionBinaryLower.Rates85MoreEdge72row2_72046
import ProximityPrize.SubmissionBinaryLower.Rates85PayCore85
import ProximityPrize.SubmissionBinaryLower.Rates85TZThree66
set_option Elab.async false
set_option linter.all false
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower
open AP73













end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
open FQ
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uBWt:MixRules62 .aux 256 ⟨1786530609,1774262010,-1666524191,549333572,827609269,-1376935820,-71822755,0,288792096,2007464843,25051154,242329667,-746770184,156095136,48030165,36859206,5985230⟩ 26014189:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  apply Int.not_lt.mp
  intro ζ
  have A:=h.pay.pole.1
  have B:=h.q.hc
  have D:=h.q.hL
  have E:=h.q.hi
  have G:=h.q.hX
  have M:=h.q.he.2
  have S:=h.q.hv.1
  have V:=h.bi
  have W:=h.cz
  have d:=h.limit
  have j:=h.pay.pos
  have x:=h.pay.floor
  have A3:=hz.hw
  have A5:=h.so
  have B2:=h.b0
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,auxSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨C,J,A8,A9⟩|⟨C,J⟩|⟨C,J⟩|⟨C,J⟩|⟨C,J⟩
  ·rcases uqn (mix) C (by decide) with ⟨U,P,f,R⟩|⟨U,P,f,R,B4⟩;linarith only[ζ,B,E,S,V,W,j,A,re,uk,ezr,erz,C,J,A8,A9,R];linarith only[ζ,B,E,S,V,j,A,re,uk,ezr,erz,C,J,A8,A9,R,B4]
  ·rcases h.ucJ with ⟨U,P⟩|⟨U,P⟩|⟨U,P,f,R⟩|⟨U,P,f,R⟩|⟨U,P,f,R⟩|⟨U,P,f,R⟩|⟨U,P,f,R⟩
   ·rcases uhz (mix) C (by decide) with ⟨Q,F⟩|⟨Q,F,s⟩;linarith only[ζ,B,D,G,S,V,W,x,un,ez,ezr,erz,az,A3,C,J,P,F];linarith only[ζ,B,D,G,S,V,x,un,ez,ezr,erz,az,A3,C,J,P,F,s]
   ·rcases h.vCases with Q|⟨Q,F,s,B0,B1,A2⟩
    ·rcases uhz (mix) C (by decide) with ⟨g,o⟩|⟨g,o,A4⟩;linarith only[ζ,B,D,G,M,V,W,d,re,ut,rb,ez,C,J,U,P,Q,o];linarith only[ζ,B,D,G,M,V,d,re,ut,rb,ez,C,J,U,P,Q,o,A4]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv Q
     rcases uhz (mix) C (by decide) with ⟨g,o⟩|⟨g,o,A4⟩;linarith only[ζ,B,D,G,E,V,W,A,rb,C,J,P,Q,F,A2,ve,vr,o];linarith only[ζ,B,D,G,E,V,A,rb,C,J,P,Q,F,A2,ve,vr,o,A4]
   ·rcases uhz (mix) C (by decide) with ⟨Q,F⟩|⟨Q,F,s⟩;linarith only[ζ,B,D,G,E,S,V,W,d,A,ut,ezr,erz,A3,C,J,R,F];linarith only[ζ,B,D,G,E,S,V,d,A,ut,ezr,erz,A3,C,J,R,F,s]
   ·rcases uhz (mix) C (by decide) with ⟨Q,F⟩|⟨Q,F,s⟩;linarith only[ζ,B,D,G,M,E,S,V,W,d,A,un,ezr,erz,C,J,R,F];linarith only[ζ,B,D,G,M,E,S,V,d,A,un,ezr,erz,C,J,R,F,s]
   ·rcases uhz (mix) C (by decide) with ⟨Q,F⟩|⟨Q,F,s⟩;linarith only[ζ,B,D,G,E,S,h.q.ha,V,W,re,ut,erz,C,J,U,f,R,F];linarith only[ζ,B,D,G,E,S,h.q.ha,V,re,ut,erz,C,J,U,f,R,F,s]
   ·rcases uhz (mix) C (by decide) with ⟨Q,F⟩|⟨Q,F,s⟩
    ·rcases h.noGPay with g|⟨g,o⟩|g
     ·linarith only[h.q.he.1,S,h.q.hv.2,B2,A5,az,A3,C,g]
     ·linarith only[U,g]
     ·obtain l|l:=step53 k 71
      ·obtain m|m:=step53 p 999
       ·rcases h.vCases with n|⟨n,A6,B5,B6,B7,B8⟩
        ·obtain y|y:=step53 r 0;linarith only[ζ,B,D,G,V,W,d,re,ut,C,J,U,R,F,l,m,n,y];linarith only[ζ,B,D,G,V,W,d,ut,ez,C,J,U,R,F,l,m,n,y]
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv n
         linarith only[h.q.he.1,h.q.hv.2,C,R,l,m,n,A6,vr]
       ·obtain n|n:=step53 k 70;linarith only[ζ,B,D,G,M,E,V,W,d,A,un,ez,ezr,C,J,R,F,n];linarith only[ζ,B,D,G,M,E,V,W,A,un,ez,ezr,C,J,F,m,n]
      ·obtain m|m:=step53 p 974
       ·rcases h.vCases with n|⟨n,A6,B5,B6,B7,B8⟩
        ·linarith only[ζ,B,D,G,M,V,W,ut,ez,C,J,U,R,F,g,l,m,n]
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv n
         linarith only[h.q.he.1,h.q.hv.2,C,R,g,m,n,A6,vr]
       ·obtain n|n:=step53 a 2;linarith only[ζ,B,D,G,E,S,V,W,A,un,ezr,C,J,R,F,g,l,n];linarith only[ζ,B,D,G,E,V,W,A,ut,ez,ezr,C,J,F,g,l,m,n]
    ·linarith only[ζ,B,D,G,M,E,V,d,A,un,rb,ez,ezr,C,J,R,F,s]
   ·rcases uhz (mix) C (by decide) with ⟨Q,F⟩|⟨Q,F,s⟩;linarith only[ζ,B,D,G,M,E,V,W,d,A,un,ez,ezr,erz,C,J,R,F];linarith only[ζ,B,D,G,M,E,V,d,A,un,ez,ezr,erz,C,J,R,F,s]
  ·rcases h.ucJ with ⟨U,P⟩|⟨U,P⟩|⟨U,P,f,R⟩|⟨U,P,f,R⟩|⟨U,P,f,R⟩|⟨U,P,f,R⟩|⟨U,P,f,R⟩
   ·obtain ⟨Q,F⟩:=ugc (mix) C (by decide)
    linarith only[ζ,B,D,G,S,V,W,x,un,ez,ezr,erz,az,A3,C,J,P,F]
   ·rcases h.vCases with Q|⟨Q,F,s,B0,B1,A2⟩
    ·obtain ⟨g,o⟩:=ugc (mix) C (by decide)
     linarith only[ζ,B,D,G,M,V,W,d,re,ut,rb,ez,C,J,U,P,Q,o]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv Q
     obtain ⟨g,o⟩:=ugc (mix) C (by decide)
     linarith only[ζ,B,D,G,E,V,W,A,rb,C,J,P,Q,F,A2,ve,vr,o]
   ·obtain ⟨Q,F⟩:=ugc (mix) C (by decide)
    linarith only[ζ,B,D,G,E,S,V,W,d,A,ut,ezr,erz,A3,C,J,R,F]
   ·obtain ⟨Q,F⟩:=ugc (mix) C (by decide)
    linarith only[ζ,B,D,G,M,E,S,V,W,d,A,un,ezr,erz,C,J,R,F]
   ·obtain ⟨Q,F⟩:=ugc (mix) C (by decide)
    linarith only[ζ,B,D,G,E,S,h.q.ha,V,W,re,ut,erz,C,J,U,f,R,F]
   ·obtain ⟨Q,F⟩:=ugc (mix) C (by decide)
    linarith only[ζ,B,D,G,M,E,V,W,d,A,un,rb,ez,ezr,C,J,R,F]
   ·obtain ⟨Q,F⟩:=ugc (mix) C (by decide)
    linarith only[ζ,B,D,G,M,E,V,W,d,A,un,ez,ezr,erz,C,J,R,F]
  ·rcases h.ucJ with ⟨U,P⟩|⟨U,P⟩|⟨U,P,f,R⟩|⟨U,P,f,R⟩|⟨U,P,f,R⟩|⟨U,P,f,R⟩|⟨U,P,f,R⟩
   ·obtain ⟨Q,F⟩:=ugT (mix) C (by decide)
    linarith only[ζ,B,D,G,S,V,W,x,un,ez,ezr,erz,az,A3,C,J,P,F]
   ·rcases h.vCases with Q|⟨Q,F,s,B0,B1,A2⟩
    ·obtain ⟨g,o⟩:=ugT (mix) C (by decide)
     linarith only[ζ,B,D,G,M,V,W,d,re,ut,rb,ez,C,J,U,P,Q,o]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv Q
     obtain ⟨g,o⟩:=ugT (mix) C (by decide)
     linarith only[ζ,B,D,G,E,V,W,A,rb,C,J,P,Q,F,A2,ve,vr,o]
   ·obtain ⟨Q,F⟩:=ugT (mix) C (by decide)
    linarith only[ζ,B,D,G,E,S,V,W,d,A,ut,ezr,erz,A3,C,J,R,F]
   ·obtain ⟨Q,F⟩:=ugT (mix) C (by decide)
    linarith only[ζ,B,D,G,M,E,S,V,W,d,A,un,ezr,erz,C,J,R,F]
   ·obtain ⟨Q,F⟩:=ugT (mix) C (by decide)
    linarith only[ζ,B,D,G,E,S,h.q.ha,V,W,re,ut,erz,C,J,U,f,R,F]
   ·obtain ⟨Q,F⟩:=ugT (mix) C (by decide)
    linarith only[ζ,B,D,G,M,E,V,W,d,A,un,rb,ez,ezr,C,J,R,F]
   ·obtain ⟨Q,F⟩:=ugT (mix) C (by decide)
    linarith only[ζ,B,D,G,M,E,V,W,d,A,un,ez,ezr,erz,C,J,R,F]
  ·rcases uqo (mix) C (by decide) with ⟨U,P,f⟩|⟨U,P,f⟩|⟨U,P⟩
   ·obtain Q|Q:=h.byR74 31
    ·linarith only[S,ez,kwz,C,Q]
    ·rcases h.vCases with g|⟨g,o,A4,B9,C1,B3⟩
     ·rcases h.uCases with l|⟨l,A7,C0,C2,C3⟩
      ·rcases h.ucJ with ⟨m,t⟩|⟨m,t⟩|⟨m,t,A0,A1⟩|⟨m,t,A0,A1⟩|⟨m,t,A0,A1⟩|⟨m,t,A0,A1⟩|⟨m,t,A0,A1⟩
       ·linarith only[ζ,B,D,M,E,B2,A5,W,j,J,U,P,f,Q,g,l,m]
       ·rcases ubS (show (a-a%2)%2=0 by clear * - a;omega) (by decide) (0) with n|n
        ·obtain y|y:=step53 w 0;linarith only[ζ,B,D,E,h.q.hK,V,W,j,A,J,U,P,f,Q,g,l,y];linarith only[ζ,B,D,h.q.hK,A5,W,j,A,ay,ez,J,P,f,Q,g,l,t,n,y]
        ·obtain y|y:=step53 w 0;linarith only[ζ,B,D,E,h.q.hK,V,W,j,A,J,U,P,f,Q,g,l,y];linarith only[ζ,B,D,M,S,B2,A5,W,j,A,ez,C,J,P,f,l,y]
       ·linarith only[ζ,B,D,M,E,B2,A5,W,A,x,C,J,P,f,g,l,t,A0]
       ·linarith only[ζ,B,D,M,E,B2,A5,W,A,C,J,P,f,g,l,t,A0,A1]
       ·linarith only[ζ,B,D,M,E,B2,A5,W,A,x,C,J,P,f,g,l,t,A0]
       ·linarith only[ζ,B,D,M,E,B2,A5,W,A,C,J,P,f,g,l,t,A0,A1]
       ·linarith only[ζ,B,D,M,E,B2,A5,W,A,C,J,P,f,g,l,t,A0,A1]
      ·rcases h.fix with m|⟨m,t,A0⟩;linarith only[A7,m];linarith only[ζ,B,D,M,E,V,W,j,uk,C,J,P,f,Q,g,l,C0,A0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv g
      rcases h.neg hz with l|⟨l,A7⟩;linarith only[ζ,B,D,E,V,W,j,A,C,J,P,f,g,B9,B3,ve,l];linarith only[ζ,B,D,E,V,W,j,A,kz,C,J,P,f,g,B3,ve,A7]
   ·linarith only[ζ,B,D,G,M,E,V,j,ut,uk,ez,kz,kwz,C,J,P,f]
   ·linarith only[ζ,B,D,G,M,E,V,W,j,ut,uk,ez,kz,kwz,J,U,P]

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  apply Int.not_lt.mp
  intro ζ
  have B:=h.pay.pos
  have D:=h.q.hi
  have J:=h.q.hL
  have M:=h.q.hX
  have Q:=h.pay.pole.1
  have R:=h.q.he.1
  have U:=h.cz
  have d:=h.q.hv.1
  have g:=h.b0
  have j:=h.so
  have n:=h.pay.floor
  have x:=h.q.ha
  have y:=h.q.hv.2
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[ubq,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨A,P⟩|⟨A,P⟩|⟨A,P,m⟩|⟨A,P,m⟩|⟨A,P⟩
  ·rcases hf with C|C;rcases ulh (ucN mix hp) A (by decide) with ⟨E,W⟩|⟨E,W,f⟩;linarith only[ζ,J,M,D,y,h.bi,U,B,Q,n,ut,av,uk,cm,hg,ie,P,C,W];linarith only[ζ,J,M,D,g,j,U,B,um,ut,uv,cm,hg,ie,P,C,E,f];rcases ulh (ucN mix hp) A (by decide) with ⟨E,W⟩|⟨E,W,f⟩;linarith only[ζ,J,M,R,D,d,g,j,U,B,Q,un,av,cm,hg,A,P,C,W];linarith only[ζ,J,M,R,D,d,g,j,U,B,Q,un,av,cm,hg,A,P,C,f]
  ·rcases hf with C|C
   ·rcases h.far1 hg more A with E|E
    ·obtain ⟨F,S,t⟩:=uet (ucN mix hp) A (by decide)
     linarith only[ζ,J,D,g,j,U,B,um,ut,uv,cm,hg,ie,A,P,C,E,t]
    ·rcases h.bucket hg with F|⟨F,S⟩|⟨F,S⟩|⟨F,S⟩
     ·linarith only[E,F]
     ·obtain ⟨o,s,V⟩:=uet (ucN mix hp) A (by decide)
      linarith only[ζ,J,M,R,D,g,j,U,B,ut,uv,ie,A,P,C,E,S,V]
     ·obtain ⟨o,s,V⟩:=uet (ucN mix hp) A (by decide)
      linarith only[ζ,J,M,R,D,g,j,U,B,ut,uv,ie,A,P,C,F,S,V]
     ·obtain ⟨o,s,V⟩:=uet (ucN mix hp) A (by decide)
      linarith only[ζ,J,M,R,D,g,j,U,B,ut,uv,ie,A,P,C,F,S,V]
   ·rcases h.far1 hg more A with E|E
    ·obtain ⟨F,S,t⟩:=uet (ucN mix hp) A (by decide)
     linarith only[ζ,J,R,D,d,x,g,j,U,B,Q,av,cm,hg,A,P,C,E,t]
    ·rcases h.bucket hg with F|⟨F,S⟩|⟨F,S⟩|⟨F,S⟩
     ·linarith only[E,F]
     ·obtain ⟨o,s,V⟩:=uet (ucN mix hp) A (by decide)
      linarith only[ζ,J,M,R,D,d,x,g,j,U,B,Q,av,A,P,C,E,S,V]
     ·obtain ⟨o,s,V⟩:=uet (ucN mix hp) A (by decide)
      linarith only[ζ,J,M,R,D,d,x,g,j,U,B,Q,av,A,P,C,F,S,V]
     ·obtain ⟨o,s,V⟩:=uet (ucN mix hp) A (by decide)
      linarith only[ζ,J,M,R,D,d,x,g,j,U,B,Q,av,A,P,C,F,S,V]
  ·rcases id hp with C|⟨C,l⟩|C;linarith only[A,C];rcases umh (ucN mix hp) A (by decide) with ⟨E,W,f⟩|⟨E,W⟩;rcases hf with F|F;linarith only[ζ,M,D,g,j,U,B,um,ut,uv,cm,hg,ie,A,m,l,f,F];linarith only[ζ,M,D,d,g,j,U,B,ut,av,cm,hg,ie,gr,A,m,l,f,F];linarith only[C,E];rcases umh (ucN mix hp) A (by decide) with ⟨E,W,f⟩|⟨E,W⟩;linarith only[C,E];linarith only[ζ,J,M,h.q.he.2,D,h.bi,U,n,ut,uv,av,cm,ie,gr,her,hw,m,C,W]
  ·obtain ⟨C,l⟩:=uqh (ucN mix hp) A (by decide)
   linarith only[ζ,J,M,D,y,h.bi,U,n,ut,uv,av,cm,ie,gr,her,hw,A,m,l]
  ·obtain ⟨C,l⟩:=uqi (ucN mix hp) A (by decide)
   linarith only[ζ,J,M,D,y,h.bi,U,n,ut,uv,av,cm,ie,gr,her,hw,A,P,l]

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  apply Int.not_lt.mp
  intro ζ
  have A:=h.pay.pos
  have B:=h.q.he.1
  have C:=h.pay.pole.1
  have D:=h.q.hi
  have Q:=h.q.hc
  have S:=h.cz
  have g:=h.b0
  have j:=h.so
  have n:=h.q.hv.1
  have A0:=h.q.hs
  have A3:=h.q.ha
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain V|V:=h.step hg
  ·specialize eqn2 V
   simp only[ubq,auxSpec] at eqn2
   specialize eqn V
   simp only[Mode53.spec,ubL,ubM] at eqn
   obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
   have nu2:=nu
   have lmu2:=lmu
   have xmu2:=xmu
   have nuq2:=nuq
   rcases u1e eqn eqn2 um67 ur67 (by decide) with ⟨⟨A1,W⟩,eqn2⟩|⟨⟨A1,W,d,l⟩,eqn2⟩|⟨⟨A1,W,d,l⟩,eqn2⟩|⟨⟨A1,W,d⟩,eqn2⟩
   ·obtain J|J:=nu2
    ·rcases nu with F|F
     ·obtain ⟨E,m⟩:=eqn2
      linarith only[ζ,Q,B,D,n,A3,g,j,S,A,C,av,hg,hk,hL,hX,W,J,E,m]
     ·obtain ⟨E,m⟩:=eqn2
      linarith only[ζ,Q,B,D,g,j,S,A,ut,uv,hg,ie,hk,hL,hX,A1,W,F,m]
    ·rcases uca nuq2 with F|⟨F,o⟩
     ·rcases nu with E|E
      ·obtain ⟨P,U⟩:=eqn2
       linarith only[ζ,Q,B,D,g,j,S,A,ut,uv,hg,ie,hk,hL,hX,W,J,P,U]
      ·obtain ⟨P,U⟩:=eqn2
       linarith only[ζ,Q,B,D,g,j,S,A,ut,uv,hg,ie,hk,hL,hX,W,J,P,U]
     ·rcases nu with E|E
      ·obtain ⟨P,U⟩:=eqn2
       linarith only[hg,o,P]
      ·obtain ⟨P,U⟩:=eqn2
       linarith only[hg,o,P]
   ·obtain J|J:=nu2
    ·rcases nu with F|F
     ·obtain ⟨E,m,s,A5⟩:=eqn2
      linarith only[ζ,Q,B,D,n,A3,g,j,S,A,C,av,hg,hk,W,d,l,J,E,A5]
     ·obtain ⟨E,m,s,A5⟩:=eqn2
      linarith only[ζ,Q,B,D,g,j,S,A,ut,uv,hg,ie,hk,A1,W,d,l,F,A5]
    ·rcases uca nuq2 with F|⟨F,o⟩
     ·rcases nu with E|E
      ·obtain ⟨P,U,x,f⟩:=eqn2
       linarith only[ζ,Q,B,D,g,j,S,A,ut,uv,hg,ie,hk,W,d,l,J,P,f]
      ·obtain ⟨P,U,x,f⟩:=eqn2
       linarith only[ζ,Q,B,D,g,j,S,A,ut,uv,hg,ie,hk,W,d,l,J,P,f]
     ·rcases nu with E|E
      ·obtain ⟨P,U,x,f⟩:=eqn2
       linarith only[hg,o,P]
      ·obtain ⟨P,U,x,f⟩:=eqn2
       linarith only[hg,o,P]
   ·obtain J|J:=nu2
    ·rcases nu with F|F
     ·obtain ⟨E,m,s,A5⟩:=eqn2
      linarith only[ζ,Q,B,D,n,A3,g,j,S,A,C,av,hg,hk,W,d,l,J,E,A5]
     ·rcases uca nuq2 with E|⟨E,m⟩
      ·obtain ⟨P,U,x,f⟩:=eqn2
       linarith only[ζ,Q,B,D,n,A3,g,j,S,A,C,av,hk,V,W,d,l,J,E,f]
      ·obtain ⟨P,U,x,f⟩:=eqn2
       linarith only[hg,m,P]
    ·rcases uca nuq2 with F|⟨F,o⟩
     ·rcases nu with E|E
      ·obtain ⟨P,U,x,f⟩:=eqn2
       linarith only[ζ,Q,B,D,n,A3,g,j,S,A,C,av,hg,hk,A1,W,d,l,E,f]
      ·obtain ⟨P,U,x,f⟩:=eqn2
       obtain A6|A6:=step53 k 42
       ·linarith only[ζ,Q,n,g,j,S,A,um,ut,ie,hk,V,W,d,l,J,F,f,A6]
       ·rcases h.vCases with A2|⟨A2,B0,B1,B2,B3,A8⟩
        ·rcases h.fix with A4|⟨A4,B4,A9⟩;linarith only[ζ,Q,B,D,h.bi,S,A,ut,hk,V,W,d,l,J,F,f,A6,A2,A4];obtain A7|A7:=step53 T 2;linarith only[ζ,Q,B,D,h.bi,S,um,av,hk,V,W,d,l,J,F,f,A6,A2,A9,A7];linarith only[ζ,Q,B,D,h.bi,S,A,um,hk,V,W,d,l,J,F,f,A6,A2,A7]
        ·have vr:=hv A2
         obtain A4|A4:=h.byR74 63;linarith only[h.q.he.2,h.q.hv.2,J,F,A2,A4];linarith only[ζ,Q,D,g,j,S,A,C,ie,hk,V,W,d,l,f,A2,A8,A4]
     ·rcases nu with E|E
      ·obtain ⟨P,U,x,f⟩:=eqn2
       linarith only[hg,o,P]
      ·obtain ⟨P,U,x,f⟩:=eqn2
       linarith only[hg,o,P]
   ·obtain J|J:=nu2
    ·rcases nu with F|F
     ·obtain ⟨E,m,s⟩:=eqn2
      linarith only[ζ,Q,B,D,A0,g,j,S,A,C,un,av,hk,rv,lmu2,xmu2,V,d,J,s]
     ·obtain ⟨E,m,s⟩:=eqn2
      linarith only[ζ,Q,B,D,A0,g,j,S,A,C,un,av,hk,rv,lmu2,xmu2,V,d,J,s]
    ·rcases nu with F|F
     ·obtain ⟨E,m,s⟩:=eqn2
      linarith only[ζ,Q,B,D,A0,g,j,S,A,C,un,av,hk,rv,lmu,xmu,V,d,F,s]
     ·obtain ⟨E,m,s⟩:=eqn2
      linarith only[ζ,Q,B,D,A0,g,j,S,A,ut,ur,hk,rv,V,A1,W,d,s]
  ·have y2:=rest2 (by clear * - V;omega)
   simp only[ubq,auxSpec] at y2
   have y:=rest (by clear * - V;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   obtain J|J:=nu2;rcases nu with F|F;linarith only[ζ,B,D,n,A3,h.bi,S,A,C,av,cm,hk,hs,hX,lmu2,xmu2,V,y2,y,J,F];linarith only[ζ,B,D,n,A3,A0,h.bi,S,A,C,av,cm,hk,hs,lmu2,xmu2,V,y2,y,J,F];rcases uca nuq2 with F|⟨F,o⟩;rcases nu with E|E;linarith only[ζ,B,D,A3,g,j,S,A,C,un,av,cm,hk,lmu,xmu,V,y2,y,J,F,E];linarith only[ζ,D,g,j,S,A,um,ut,uv,cm,ie,hk,lmu2,xmu2,V,y2,y,J,F,E];rcases nu with E|E;linarith only[ζ,B,D,A0,g,j,S,A,C,un,av,cm,hk,rv,lmu,xmu,V,y2,y,J,E];rcases h.bucket hg with P|⟨P,U⟩|⟨P,U⟩|⟨P,U⟩;linarith only[V,P];linarith only[ζ,B,D,A0,g,j,S,A,ut,ur,hk,rv,xmu2,V,y2,y,F,o,E,U];linarith only[ζ,B,D,A0,g,j,S,A,ut,ur,hk,rv,xmu2,y2,y,F,o,E,P,U];linarith only[ζ,B,D,A0,g,j,S,A,ut,ur,cm,hk,rv,xmu,y2,y,J,F,E,U]

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY pw85
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  apply Int.not_lt.mp
  intro ζ
  have A:=high.eq
  have C:=h.q.hc
  have D:=h.q.he.1
  have E:=h.q.hX
  have F:=h.q.hv.1
  have R:=h.q.hi
  have S:=h.pay.pole.1
  have U:=h.cz
  have f:=h.q.hL
  have m:=h.pay.pos
  have o:=h.bi
  have t:=high.w2
  have x:=h.q.ha
  have A2:=h.b0
  have A3:=h.so
  have A5:=h.q.he.2
  have A9:=h.pay.floor
  have B1:=h.q.hv.2
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with P|⟨P,A7⟩|⟨P,A7⟩|⟨P,A7⟩
  ·have extra:=mainY P
   simp only[Main,ubq,auxSpec] at extra
   specialize one P
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨B,Q,g,B6⟩|⟨B,Q,g⟩|⟨B,Q,g⟩|⟨B,Q⟩|⟨B,Q,g,B6⟩|⟨B,Q,g⟩|⟨B,Q,g,_⟩|⟨B,Q⟩
   ·linarith only[F,B1,x,A2,A3,hg,hw,A,B]
   ·linarith only[F,B1,x,A2,A3,hg,hw,A,B]
   ·obtain ⟨J,M,W⟩:=uqj (extra) B (by decide)
    linarith only[ζ,C,E,F,x,A2,A3,U,m,S,av,hg,ie,hw,A,B,Q,g,W]
   ·obtain ⟨J,M⟩:=uqk (extra) B (by decide)
    linarith only[ζ,C,f,E,D,R,F,x,A2,A3,U,m,S,av,hg,A,B,Q,M]
   ·obtain ⟨J,M,W,V⟩:=uql (extra) B (by decide)
    linarith only[ζ,C,D,R,F,x,A2,A3,U,m,S,av,hg,A,B,Q,g,B6,V]
   ·obtain ⟨J,M,W⟩:=uqm (extra) B (by decide)
    obtain n|n:=h.byR74 89;obtain d|d:=step53 k 165;linarith only[F,B1,x,A2,A3,hg,A,B,d];linarith only[ζ,C,f,F,A2,U,m,S,un,av,hg,la,A,B,Q,g,W,n,d];rcases h.uCases with d|⟨d,B3,B7,B9,C0⟩;rcases h.ueM high with ⟨l,A8⟩|l|⟨l,A8,B4,B8⟩|⟨l,A8,B4,B8⟩;linarith only[ζ,C,f,D,R,A2,A3,U,m,ie,P,B,Q,g,W,n,d,l];linarith only[ζ,C,f,D,R,o,U,m,S,ie,A,P,B,Q,g,W,n,d,l];linarith only[ζ,C,f,D,R,A2,A3,U,m,S,hg,ie,A,B,Q,g,W,d,A8];linarith only[ζ,C,f,A5,R,F,A2,A3,U,S,A9,hg,A,B,Q,g,W,d,B4];linarith only[ζ,C,f,D,R,A2,A3,U,m,um,uv,hg,A,B,Q,g,W,B3,B7]
   ·rcases h.ubv high with ⟨J,M⟩|⟨J,M,W,V⟩|⟨J,M,W,V⟩|⟨J,M,W,V,B0⟩|⟨J,M,W,V,B0⟩
    ·obtain ⟨n,j,s,_⟩:=uiO (extra) B (by decide)
     linarith only[ζ,C,E,D,R,o,U,A9,av,ie,lm,A,t,P,B,Q,g,M,s]
    ·obtain ⟨n,j,s,_⟩:=uiO (extra) B (by decide)
     obtain d|d:=h.byR74 85
     ·obtain l|l:=step53 r 170;linarith only[F,B1,x,hg,lm,A,M,l];rcases h.vCases with A0|⟨A0,A6,B5,B2,C2,C3⟩;obtain A1|A1:=step53 p 834;obtain A4|A4:=step53 k 213;linarith only[ζ,C,E,o,U,ut,A,P,B,Q,g,J,W,V,s,d,l,A0,A4];linarith only[ζ,C,E,A5,x,o,U,ut,P,Q,g,J,V,n,s,d,A0,A1,A4];linarith only[ζ,C,E,x,o,U,ut,A,P,B,Q,g,J,W,s,d,l,A0,A1];linarith only[A5,B1,hg,A,t,d,A0,A6]
     ·rcases h.vCases with l|⟨l,A8,B4,B8,C4,C1⟩
      ·rcases h.ueM high with ⟨A0,A6⟩|A0|⟨A0,A6,B5,B2⟩|⟨A0,A6,B5,B2⟩
       ·linarith only[J,A0]
       ·linarith only[ζ,C,E,D,R,o,U,ut,A,P,B,Q,g,J,V,s,d,l,A0]
       ·rcases ubS (show (a-a%2)%2=0 by clear * - a;omega) (by decide) (0) with A1|A1
        ·linarith only[ay,A6,A1]
        ·obtain A4|A4:=step53 p 829;linarith only[ζ,C,E,o,U,ut,ie,A,P,B,Q,g,J,M,s,d,l,B2,A4];linarith only[ζ,C,E,R,o,U,ut,A,P,B,Q,g,J,M,s,d,l,A6,A4]
       ·linarith only[ζ,C,E,R,o,U,ut,A,P,B,Q,g,J,M,s,d,l,B5,B2]
      ·linarith only[ζ,C,E,R,o,U,S,ie,A,P,B,Q,g,V,s,d,l,A8,C1]
    ·obtain ⟨n,j,s,_⟩:=uiO (extra) B (by decide)
     rcases h.vCases with d|⟨d,B3,B7,B9,C0,C5⟩;obtain l|l:=step53 k 213;linarith only[A5,lm,A,P,B,M,d,l];obtain A0|A0:=step53 p 834;obtain A1|A1:=step53 a 0;linarith only[A5,A,P,B,W,V,d,l,A0,A1];linarith only[ζ,C,E,R,o,U,ut,A,P,B,Q,g,J,W,V,s,d,l,A1];linarith only[ζ,C,E,R,x,o,U,ut,hg,A,B,Q,g,J,W,s,d,l,A0];linarith only[A5,R,t,W,d,B3]
    ·obtain ⟨n,j,s,_⟩:=uiO (extra) B (by decide)
     linarith only[ζ,C,E,D,F,o,U,ut,ie,lm,A,P,B,Q,g,J,M,V,s]
    ·obtain ⟨n,j,s,_⟩:=uiO (extra) B (by decide)
     linarith only[ζ,C,E,D,F,o,U,ut,ie,lm,A,P,B,Q,g,J,M,V,s]
   ·rcases se P B with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.ubv high with ⟨J,M⟩|⟨J,M,W,V⟩|⟨J,M,W,V⟩|⟨J,M,W,V,B0⟩|⟨J,M,W,V,B0⟩
     ·obtain ⟨n,j⟩:=ued (extra) B (by decide)
      linarith only[ζ,C,f,E,D,R,o,U,A9,av,ie,lm,A,t,P,B,y7,M,j]
     ·obtain ⟨n,j⟩:=ued (extra) B (by decide)
      linarith only[ζ,C,f,E,D,R,F,o,U,ut,A,t,P,B,y7,J,M,V,j]
     ·obtain ⟨n,j⟩:=ued (extra) B (by decide)
      linarith only[ζ,C,f,E,R,o,U,ut,ie,lm,t,high.w5,P,B,y7,J,M,V,j]
     ·obtain ⟨n,j⟩:=ued (extra) B (by decide)
      linarith only[ζ,C,f,E,D,F,o,U,ut,ie,lm,A,P,B,y7,J,M,V,j]
     ·obtain ⟨n,j⟩:=ued (extra) B (by decide)
      linarith only[ζ,C,f,E,D,F,o,U,ut,ie,lm,A,P,B,y7,J,M,V,j]
    ·rcases h.ubv high with ⟨J,M⟩|⟨J,M,W,V⟩|⟨J,M,W,V⟩|⟨J,M,W,V,B0⟩|⟨J,M,W,V,B0⟩
     ·obtain ⟨n,j⟩:=ued (extra) B (by decide)
      linarith only[ζ,C,f,E,D,R,o,U,A9,av,ie,lm,A,t,P,Q,ge8,M,j]
     ·obtain ⟨n,j⟩:=ued (extra) B (by decide)
      linarith only[ζ,C,f,E,D,R,F,o,U,ut,A,t,P,Q,ge8,J,M,V,j]
     ·obtain ⟨n,j⟩:=ued (extra) B (by decide)
      linarith only[ζ,C,f,E,R,o,U,ut,ie,lm,t,high.w5,P,Q,ge8,J,M,V,j]
     ·obtain ⟨n,j⟩:=ued (extra) B (by decide)
      linarith only[ζ,C,f,E,D,F,o,U,ut,ie,lm,A,P,Q,ge8,J,M,V,j]
     ·obtain ⟨n,j⟩:=ued (extra) B (by decide)
      linarith only[ζ,C,f,E,D,F,o,U,ut,ie,lm,A,P,Q,ge8,J,M,V,j]
  ·have y:=rest (by clear * - P;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by clear * - P;omega)
   simp only[ubq,auxSpec] at y2
   linarith only[ζ,f,E,D,R,F,x,A2,A3,U,m,S,av,A,t,P,A7,y,y2]
  ·have y:=rest (by clear * - P;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by clear * - P;omega)
   simp only[ubq,auxSpec] at y2
   linarith only[ζ,f,E,D,R,F,x,A2,A3,U,m,S,av,A,t,P,A7,y,y2]
  ·have y:=rest (by clear * - P;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by clear * - P;omega)
   simp only[ubq,auxSpec] at y2
   linarith only[ζ,f,E,D,R,F,x,A2,A3,U,m,S,av,A,t,P,A7,y,y2]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
