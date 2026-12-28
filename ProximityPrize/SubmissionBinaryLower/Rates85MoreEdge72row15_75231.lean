import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
set_option Elab.async false
set_option linter.all false
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uBSd:Rules53 .f 32 ⟨7936,7936,-22912,5516,5940,-11456,-2420,0,818,0,0,1760,-3838,0,358,272,53⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,l,s,E,uv,av,uk,ur,ue,yn,ya,t,cm,rb⟩,B,_,C,_,n,j,Q,K,D,_,G0,o,R,_,_,_,_,_,_,H0⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change udL _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -32 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[t0,erz,ezr,B,o,l,l0,x0,y0]
  ·linarith only[erz,B,ezr,o,l,C,D,y0,t0]
  ·have tf:4*(k-r+w)≤ -32:=by omega
   obtain N|N:=h.byR74 3
   ·linarith only[N,n,kwz,ez,tf]
   ·obtain O|O:=ubV hb0 (by decide) (-2)
    ·linarith only[K,ez,kwz,B,j,kz,E,C,D,y0,O]
    ·rcases h.vCases with A|⟨A,x,A0,B0,C0,D0⟩
     ·rcases h.uCases with S|⟨S,d,E0,F0,m⟩;rcases h.ucJ with ⟨I,F⟩|⟨I,F⟩|⟨I,F,J,V⟩|⟨I,F,J,V⟩|⟨I,F,J,V⟩|⟨I,F,J,V⟩|⟨I,F,J,V⟩;obtain U|U:=h.byT74 0;linarith only[U,S,I];linarith only[Q,N,A,B,R,U,C,D,y0,K,O];obtain U|U:=ubS (ubj a) (by decide) 0;obtain P|P:=step53 r 8;linarith only[P,N,A,B,H0,E,C,D,y0,tf];linarith only[t,K,P,F,B,A,j,E,C,D,y0,U,O];obtain P|P:=step53 k 0;obtain W|W:=step53 r 8;linarith only[N,W,B,A,E,C,D,y0,kz,tf];obtain g|g:=step53 e 0;linarith only[A,Q,g,W,B,R,E,C,D,y0,O];linarith only[g,Q,n,W,R,P,ez,O];linarith only[j,N,B,P,A,E,C,D,y0,ez,tf];linarith only[K,F,B,R,J,Q,E,C,D,y0,A,tf];linarith only[F,Q,B,R,J,K,E,C,D,y0,A,tf];linarith only[K,F,B,R,J,Q,E,C,D,y0,A,tf];linarith only[K,Q,F,B,R,J,E,C,D,y0,A,tf];linarith only[K,Q,F,B,R,J,E,C,D,y0,A,tf];linarith only[d,K,N,B,m,A,C,D,y0,s,tf]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv A
      rcases h.neg hz with S|⟨S,d⟩;linarith only[S,kz,ve,B,A,G0,E,C,D,y0,tf];obtain I|I:=h.byR74 4;linarith only[A,d,I,ve,tf];linarith only[E,I,j,B,S,A,C,D,y0,O]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨V,P,W,Q,d,R,g,j,l,m,n,o,s,t⟩,C,_,D,_,_,E,O,F,I,_,J,S,K,_,_,_,_,_,_,U⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨N,B⟩|⟨N,B⟩;rcases hf with A|A;linarith only[E,A,F,U,O,C,K,J,Q,D,I,B,hg];linarith only[F,A,U,O,E,C,K,J,R,S,P,D,I,B,hg];rcases hf with A|A;linarith only[O,N,F,E,J,C,K,A,Q,D,I,B,hg];linarith only[her,ef,F,J,E,C,K,R,A,S,P,D,I,B,hg]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨W,m,um,I,uv,n,uk,ur,ue,yn,ya,ay,g,rb⟩,l,_,_,_,t,R,E,A,_,_,O,o,F,_,_,_,_,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain P|P:=h.step hg
  ·specialize eqn P
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨N,Q⟩|⟨N,Q,V,j⟩|⟨N,Q,V,j⟩|⟨N,Q,V⟩
   ·rcases nu with B|B;linarith only[hk,O,E,B,l,F,A,n,o,m,N,hX,Q,lmu,hg];linarith only[E,hk,O,R,B,l,F,A,I,N,hX,Q,lmu,hg]
   ·rcases nu with B|B;linarith only[hk,O,E,B,l,F,A,n,o,m,hg,N,j,xmu,Q];linarith only[E,hk,O,R,B,l,F,A,I,hg,N,j,xmu,Q]
   ·rcases nu with B|B;linarith only[hk,O,E,N,l,F,A,n,o,m,hg,B,xmu,lmu,j];obtain K|K:=h.byR74 7;linarith only[E,hk,A,lmu,N,l,F,K,I,hg,B,xmu,O,j];linarith only[E,hk,O,R,V,P,F,A,I,g,Q,K,j]
   ·rcases nu with B|B
    ·linarith only[hk,O,E,rv,B,l,F,A,n,o,m,hg,xmu,lmu,V]
    ·rcases uca nuq with K|⟨K,S⟩
     ·linarith only[E,hk,O,R,B,P,F,A,I,Q,g,N,K,V]
     ·rcases h.vCases with J|⟨J,d,F0,A0,G0,H0⟩
      ·obtain D|D:=step53 k (-1);linarith only[O,W,t,ie,F,E,hk,D];obtain C|C:=step53 i 0;obtain U|U:=step53 k 0;linarith only[W,F,C,t,P,hk,E,U,I,Q,g,N,V];linarith only[hk,W,J,A,P,R,I,Q,g,N,U,V];linarith only[W,D,ie,P,A,hk,I,Q,g,N,C,V]
      ·have vr:=hv J
       obtain D|D:=h.byR74 0;linarith only[vr,A,D];obtain C|C:=step53 k 2;linarith only[A0,D,C,R,J,ie,hk];linarith only[D,A,I,P,hk,J,R,Q,g,N,C,V]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with B|B
   ·linarith only[hk,O,E,rv,B,n,F,A,g,o,m,y,xmu,lmu,P]
   ·rcases h.bucket hg with K|⟨K,S⟩|⟨K,S⟩|⟨K,S⟩
    ·clear * - K P;omega
    ·rcases uca nuq with J|⟨J,d⟩
     ·linarith only[E,hk,O,R,B,A,F,S,I,y,J,xmu,lmu,P]
     ·rcases h.vCases with D|⟨D,B0,C0,x,D0,E0⟩
      ·linarith only[J,W,D,hk,F,E,A,I,d,S,xmu,y,P]
      ·have vr:=hv D
       obtain C|C:=h.byR74 0;linarith only[vr,A,C];linarith only[J,C,ie,R,A,hk,F,E,I,d,S,xmu,y,P]
    ·rcases uca nuq with J|⟨J,d⟩
     ·linarith only[E,S,O,R,B,hk,F,A,I,y,J,xmu,lmu,K]
     ·rcases h.vCases with D|⟨D,B0,C0,x,D0,E0⟩
      ·obtain C|C:=step53 k (-1);linarith only[O,W,t,ie,F,E,hk,C];obtain U|U:=step53 i 0;obtain s|s:=step53 k 0;linarith only[J,W,F,U,t,xmu,hk,E,s,I,d,S,y,K];linarith only[hk,J,W,D,A,xmu,R,I,d,s,S,y,K];linarith only[J,W,C,ie,xmu,A,hk,I,d,U,S,y,K]
      ·have vr:=hv D
       obtain C|C:=h.byR74 0;linarith only[vr,A,C];obtain U|U:=step53 k 2;linarith only[x,C,U,R,D,ie,hk];linarith only[J,C,A,I,xmu,hk,D,R,d,U,S,y,K]
    ·linarith only[E,hk,O,R,S,B,F,A,I,y,rv,xmu,lmu,g]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,m,um,S,uv,V,uk,ur,ue,yn,ya,ay,P,rb⟩,G0,_,O,_,U,j,I,B,K,_,J,l,E,_,_,_,x,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with D|⟨D,W⟩|⟨D,W⟩|⟨D,W⟩
  ·specialize one D
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨A,C,N,A0⟩|⟨A,C,N⟩|⟨A,C,N⟩|⟨A,C⟩|⟨A,C,N,A0⟩|⟨A,C,N⟩|⟨A,C,N,_⟩|⟨A,C⟩
   ·linarith only[hw,high.eq,E,J,U,I,x,A,hg]
   ·linarith only[U,hw,J,x,I,E,A,high.eq,hg]
   ·linarith only[high.eq,I,V,J,B,G0,E,l,hg,la,C,K,N,A]
   ·obtain F|F:=h.byR74 14;rcases h.vCases with Q|⟨Q,d,B0,n,C0,D0⟩;obtain R|R:=h.byR74 13;linarith only[R,high.eq,J,U,x,I,E,B,hg,A];obtain s|s:=step53 k 17;rcases h.uCases with E0|⟨E0,K0,H0,L0,M0⟩;obtain o|o:=step53 i 0;linarith only[s,U,high.eq,F,o,E,hg,la];rcases h.ueM high with ⟨g,t⟩|g|⟨g,t,F0,I0⟩|⟨g,t,F0,I0⟩;linarith only[E0,J,R,o,I,D,g,P,B,E,O,K,C,A];linarith only[R,high.eq,P,o,D,ie,B,S,O,K,C,g,A];linarith only[U,high.eq,J,t,B,E,I,hg,F,A];linarith only[E,U,I,high.eq,F,F0,hg,B,A];linarith only[E,high.eq,F,H0,U,A,B,hg,J,I];linarith only[high.eq,Q,s,R,G0,E,B,j,la,S,O,K,C,A];linarith only[high.eq,d,n,F,hg,B,A];rcases h.vCases with Q|⟨Q,d,B0,n,C0,D0⟩;linarith only[F,B,A,D,E,Q,S,O,K,C,I,P];linarith only[Q,high.eq,j,ie,F,D,A,S,O,K,C,d,P]
   ·linarith only[V,high.eq,E,I,J,G0,B,hg,l,m,C,N,A0,A]
   ·obtain F|F:=h.byR74 11;rcases h.vCases with Q|⟨Q,d,B0,n,C0,D0⟩;obtain R|R:=h.byR74 10;linarith only[J,U,R,x,high.eq,B,E,hg,I,A];linarith only[P,Q,B,I,D,E,R,S,O,C,N,A];linarith only[F,d,high.eq,n,B,hg,A];linarith only[F,I,j,J,D,E,B,P,S,O,C,N,A]
   ·rcases h.vCases with F|⟨F,J0,N0,O0,P0,Q0⟩;linarith only[J,lm,F,high.eq,D,V,P,B,l,m,C,K,N,A];linarith only[F,j,high.eq,D,B,P,high.w2,S,C,K,N,J0,A]
   ·rcases se D A with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[j,J,B,D,high.w5,P,high.w2,S,O,K,y7,A]
    ·linarith only[ge8,B,J,j,D,high.w5,P,high.w2,S,O,K,C]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[V,high.eq,J,W,high.w2,E,B,I,l,m,O,K,y,D]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[V,W,J,high.w2,high.eq,E,B,I,l,m,O,K,y,D]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[V,high.eq,J,high.w2,W,E,B,I,l,m,O,K,y,D]
