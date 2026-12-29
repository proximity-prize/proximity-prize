import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Rates85TMoveShape69
set_option Elab.async false
set_option linter.all false
noncomputable section
open ProximityPrize.SubmissionBinaryLower.uiD
section
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uBQi:Rules53 .a 64 ⟨603776,0,-1910496,496492,458756,-955248,-107284,0,287475,1251776,0,6022437082,-435758,137988,22697,0,22998⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨x,un,um,E,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩,B,J,R,D,n,g,S,B0,_,I0,o,C,O0,_,K0,_,_,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨A,F,P,N⟩|⟨A,F,P,N,d⟩|⟨A,F⟩|⟨A,F,P⟩|⟨A,F⟩|⟨A,F,P⟩|⟨A,F,P⟩|⟨A,F⟩
  ·rcases h.ucJ with ⟨O,K⟩|⟨O,K⟩|⟨O,K,U,l⟩|⟨O,K,U,l⟩|⟨O,K,U,l⟩|⟨O,K,U,l⟩|⟨O,K,U,l⟩
   ·linarith only[ez,A,x,ezr,B,D,S,un,J,F,N,O]
   ·obtain W|W:=step53 k (-1)
    ·linarith only[o,x,B,S,n,A,C,E,J,F,N,W]
    ·rcases h.vCases with I|⟨I,A0,E0,F0,G0,H0⟩
     ·obtain Q|Q:=step53 r 0;linarith only[A,I,ezr,B,D,Q,W,C,x,J,F,N];obtain j|j:=ubS (ubj a) (by decide) 0;linarith only[K,A,j,I,B,D,ay,ez,C,E,J,F,N,erz,Q];obtain V|V:=step53 e 0;linarith only[W,V,A,B,D,I,Q,C,E,J,F,N];linarith only[A,erz,V,B,D,ez,n,C,E,J,F,N,h.oddLimit,j]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv I
      linarith only[A,K,ez,vr,o,B,D,g,C,E,J,F,N,A0]
   ·linarith only[S,K,ez,A,B,D,g,U,C,E,J,F,N,ezr]
   ·linarith only[U,ez,A,E,B,D,av,g,C,S,J,F,N,K]
   ·linarith only[U,ez,A,E,B,D,av,g,C,S,J,F,N,K]
   ·linarith only[U,ez,A,B,D,erz,I0,C,E,J,F,N,g,K]
   ·linarith only[U,ez,A,B,D,g,I0,erz,C,E,J,F,N,K]
  ·rcases h.ucJ with ⟨O,K⟩|⟨O,K⟩|⟨O,K,U,l⟩|⟨O,K,U,l⟩|⟨O,K,U,l⟩|⟨O,K,U,l⟩|⟨O,K,U,l⟩
   ·linarith only[ez,A,x,ezr,B,D,S,un,O,F,d,N]
   ·obtain W|W:=step53 k (-1)
    ·linarith only[o,x,B,S,n,A,C,E,W,F,d,N]
    ·rcases h.vCases with I|⟨I,A0,E0,F0,G0,H0⟩
     ·obtain Q|Q:=step53 r 0;linarith only[A,I,ezr,B,D,Q,W,C,x,F,d,N];obtain j|j:=ubS (ubj a) (by decide) 0;linarith only[K,A,j,I,B,D,ay,ez,C,E,Q,F,d,erz,N];obtain V|V:=step53 e 0;linarith only[W,V,A,B,D,I,Q,C,E,F,d,N];linarith only[A,erz,V,B,D,ez,n,C,E,j,F,d,h.oddLimit,N]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv I
      linarith only[A,K,ez,vr,o,B,D,g,C,E,F,d,A0,N]
   ·linarith only[S,K,ez,A,B,D,g,U,C,E,ezr,F,d,N]
   ·linarith only[U,ez,A,E,B,D,av,g,C,S,K,F,d,N]
   ·linarith only[U,ez,A,E,B,D,av,g,C,S,K,F,d,N]
   ·linarith only[U,ez,A,B,D,erz,I0,C,E,K,F,d,g,N]
   ·linarith only[U,ez,A,B,D,g,I0,erz,C,E,K,F,d,N]
  ·linarith only[ez,ezr,B,D,erz,o,K0,C,E,J,R,F,A]
  ·linarith only[F,ez,ezr,B,D,erz,o,K0,C,E,R,P,A]
  ·linarith only[ez,ezr,B,D,erz,o,K0,C,E,J,R,F,A]
  ·obtain O|O:=h.byR74 7
   ·linarith only[kwz,O,n,ez,A]
   ·rcases h.neg hz with W|⟨W,M0⟩
    ·rcases h.vCases with I|⟨I,A0,E0,F0,G0,H0⟩
     ·rcases h.ucJ with ⟨Q,f⟩|⟨Q,f⟩|⟨Q,f,m,C0⟩|⟨Q,f,m,C0⟩|⟨Q,f,m,C0⟩|⟨Q,f,m,C0⟩|⟨Q,f,m,C0⟩;linarith only[Q,S,O,I,B,D,ez,J,R,P,uk,A];obtain j|j:=ubS (ubj a) (by decide) 0;obtain V|V:=step53 k (-1);linarith only[V,S,O,B,n,o,C,E,J,R,P,A];obtain s|s:=step53 r 16;linarith only[s,O,I,B,D,V,C,E,J,R,P,A];linarith only[ay,B0,s,f,B,D,I,C,E,J,R,P,j,A];obtain V|V:=step53 k 0;obtain s|s:=step53 r 16;obtain t|t:=step53 k (-1);linarith only[S,O,t,B,n,o,C,E,J,R,P,A];linarith only[O,s,B,D,t,I,C,E,J,R,P,A];obtain t|t:=step53 e 0;linarith only[S,t,o,B,D,s,C,E,J,R,P,I,A];linarith only[S,n,s,O0,V,ez,t,A];linarith only[ez,O,g,B,D,V,I,C,E,J,R,P,A];linarith only[ez,B0,f,B,D,m,S,C,E,J,R,P,I,A];linarith only[S,ez,f,B,D,m,B0,C,E,J,R,P,I,A];linarith only[ez,B0,f,B,D,m,S,C,E,J,R,P,I,A];linarith only[B0,S,f,B,m,I,D,C,E,J,R,P,ez,A];linarith only[B0,S,m,f,B,D,I,C,E,J,R,P,ez,A]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv I
      linarith only[W,E,I,B,D,S,C,ez,J,R,P,A]
    ·rcases h.vCases with I|⟨I,A0,E0,F0,G0,H0⟩
     ·linarith only[W,O,B,D,E,C,I,J,R,P,A]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv I
      obtain Q|Q:=h.byR74 8;linarith only[I,ve,M0,Q,A];linarith only[E,Q,B,D,W,I,C,J,R,P,A]
  ·linarith only[F,ez,kwz,B,D,n,kz,C,E,R,P,A]
  ·linarith only[ez,kwz,B,D,n,kz,C,E,J,R,F,A]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨g,W,j,N,l,R,m,n,o,s,t,x,S,rb⟩,O,D,J,E,U,P,K,V,_,_,Q,F,_,_,_,_,d,_,_,f⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨B,A⟩|⟨B,A,I⟩|⟨B,A,I⟩|⟨B,A⟩;rcases hf with C|C;linarith only[f,C,ie,P,K,O,E,Q,F,N,D,J,A,hg];linarith only[B,C,ie,K,d,O,E,Q,R,F,U,D,J,A,hg];rcases hf with C|C;linarith only[K,B,ie,P,Q,O,E,C,F,N,D,J,I,hg];linarith only[K,A,ie,Q,U,O,E,R,C,F,W,D,J,I,hg];linarith only[K,ie,V,her,gr,E,S,P,F,N,D,A,I,B];linarith only[hw,ie,V,her,gr,E,S,P,F,N,D,J,A,B]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨V,m,n,I,o,W,s,t,x,yn,ya,ay,d,rb⟩,U,B,_,C,l,N,D,_,_,_,O,E,_,_,_,_,j,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain J|J:=h.step hg
  ·specialize eqn J
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨F,K⟩|⟨F,K,f,P⟩|⟨F,K,f,P⟩|⟨F,K,f⟩;rcases nu with A|A;linarith only[hk,O,D,j,A,U,C,ie,W,E,l,B,F,K,lmu,hg];linarith only[D,hk,O,N,A,U,C,ie,E,I,B,F,K,lmu,hg];rcases nu with A|A;linarith only[hk,O,D,j,A,U,C,ie,W,E,l,B,hg,F,P,K];linarith only[D,hk,O,N,A,U,C,ie,E,I,B,hg,F,P,K];rcases nu with A|A;linarith only[hk,O,D,j,F,U,C,ie,W,E,l,B,hg,A,lmu,P];linarith only[D,hk,O,N,F,U,C,ie,E,I,B,hg,A,lmu,P];linarith only[C,hk,V,N,ie,J,rv,D,E,I,B,d,F,f]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with A|A;linarith only[hk,O,D,j,A,W,C,ie,d,E,m,B,y,V,lmu,J];rcases uca nuq with Q|⟨Q,g⟩;linarith only[D,hk,O,N,A,ie,C,d,E,I,B,y,Q,lmu,J];rcases h.bucket hg with R|⟨R,S⟩|⟨R,S⟩|⟨R,S⟩;clear * - R J;omega;linarith only[Q,V,rv,ie,hk,C,D,N,E,I,B,g,S,y,J];linarith only[Q,V,rv,ie,hk,y,C,D,N,E,I,B,g,S,R];linarith only[Q,V,rv,ie,S,hk,C,D,N,E,I,B,g,y,d]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,un,um,E,uv,g,uk,ur,ue,yn,ya,ay,U,rb⟩,o,D,W,J,P,E0,S,Q,_,_,K,I,s,_,_,_,f,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with C|⟨C,d⟩|⟨C,d⟩|⟨C,d⟩
  ·specialize one C
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨A,B,F,t⟩|⟨A,B,F⟩|⟨A,B,F⟩|⟨A,B⟩|⟨A,B,F,t⟩|⟨A,B,F⟩|⟨A,B,F,_⟩|⟨A,B⟩
   ·linarith only[hw,high.eq,s,K,P,S,f,A,hg]
   ·linarith only[P,f,K,A,s,hw,S,high.eq,hg]
   ·linarith only[g,E,I,la,S,o,ie,K,hg,high.eq,D,B,F,A]
   ·linarith only[ie,high.eq,S,K,la,o,g,hg,I,E,D,W,B,A]
   ·linarith only[ie,high.eq,S,K,la,o,g,t,I,E,D,B,hg,A]
   ·obtain N|N:=h.byR74 22;rcases h.vCases with O|⟨O,j,A0,x,B0,C0⟩;obtain l|l:=h.byR74 21;linarith only[K,P,S,l,f,high.eq,s,hg,Q,A];obtain m|m:=step53 r 44;linarith only[ie,high.eq,s,f,S,P,hg,l,m,A];linarith only[m,high.eq,K,N,o,J,O,S,la,I,E,D,W,F,A];linarith only[N,j,high.eq,Q,hg,x,A];linarith only[N,ie,C,U,J,I,E0,K,E,D,W,F,S,A]
   ·rcases h.ubv high with ⟨N,R⟩|⟨N,R,V,n⟩|⟨N,R,V,n⟩|⟨N,R,V,n,D0⟩|⟨N,R,V,n,D0⟩;linarith only[Q,high.w2,N,lm,C,J,ie,U,high.eq,uv,D,B,F,g,A];obtain O|O:=h.byR74 20;linarith only[P,K,Q,O,hg,lm,f];linarith only[high.eq,V,ie,O,C,J,R,U,I,E,D,B,F,high.w2,A];rcases h.vCases with O|⟨O,j,A0,x,B0,C0⟩;linarith only[U,f,lm,C,J,Q,R,O,I,E,D,B,F,high.eq,A];linarith only[E0,O,V,Q,high.w2,j];linarith only[lm,Q,high.eq,R,C,J,U,ie,V,I,E,D,B,F,A];linarith only[U,V,R,ie,high.eq,C,J,Q,lm,I,E,D,B,F,A]
   ·rcases se C A with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[P,lm,ie,high.eq,C,J,Q,U,high.w2,I,E,D,W,B,A]
    ·linarith only[ge8,ie,lm,P,high.eq,C,J,Q,U,high.w2,I,E,D,W,B]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[J,high.eq,K,d,high.w2,lm,la,ie,P,I,E,D,W,y,C]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[J,d,K,high.w2,lm,high.eq,la,ie,P,I,E,D,W,y,C]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[J,high.eq,K,high.w2,d,lm,la,ie,P,I,E,D,W,y,C]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end

section
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uBSa:Rules53 .a 32 ⟨320,0,-896,244,204,-448,-76,160,100,1216,0,-256,-196,48,19,0,8⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨x,un,um,F,uv,o,uk,ur,ue,V,ya,J,cm,rb⟩,C,N,U,D,m,j,P,t,_,P0,l,M0,_,_,_,_,_,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨A,E,S,Q⟩|⟨A,E,S,Q,f⟩|⟨A,E⟩|⟨A,E,S⟩|⟨A,E⟩|⟨A,E,S⟩|⟨A,E,S⟩|⟨A,E⟩
  ·rcases h.ucJ with ⟨B,I⟩|⟨B,I⟩|⟨B,I,R,g⟩|⟨B,I,R,g⟩|⟨B,I,R,g⟩|⟨B,I,R,g⟩|⟨B,I,R,g⟩
   ·obtain K|K:=h.byT74 0;linarith only[P,A,J,C,D,m,ezr,K,o,N,E,Q,ez,B];linarith only[ez,A,x,ezr,C,D,P,m,N,E,Q,V,K]
   ·obtain K|K:=step53 k (-1)
    ·linarith only[l,x,C,P,m,A,uk,F,N,E,Q,V,K]
    ·rcases h.vCases with O|⟨O,A0,E0,I0,F0,J0⟩
     ·obtain W|W:=step53 r 0;linarith only[A,O,ezr,C,D,W,K,M0,x,N,E,Q,V];linarith only[I,A,t,O,C,D,J,ez,B,F,N,E,Q,erz,W]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv O
      linarith only[A,I,ez,vr,l,C,D,J,j,uv,F,N,E,Q,A0]
   ·linarith only[P,I,ez,A,C,D,j,R,J,F,N,E,Q,V,ezr]
   ·linarith only[R,ez,A,F,C,D,o,j,J,P,N,E,Q,ezr,I]
   ·linarith only[R,ez,A,F,C,D,o,j,J,P,N,E,Q,ezr,I]
   ·linarith only[R,ez,A,C,D,J,l,j,B,F,N,E,Q,P,I]
   ·linarith only[R,ez,A,J,C,D,P,l,j,B,F,N,E,Q,I]
  ·rcases h.ucJ with ⟨B,I⟩|⟨B,I⟩|⟨B,I,R,g⟩|⟨B,I,R,g⟩|⟨B,I,R,g⟩|⟨B,I,R,g⟩|⟨B,I,R,g⟩
   ·obtain K|K:=h.byT74 0;linarith only[P,A,J,C,D,m,ezr,K,o,B,E,f,ez,Q];linarith only[ez,A,x,ezr,C,D,P,m,K,E,f,V,Q]
   ·obtain K|K:=step53 k (-1)
    ·linarith only[l,x,C,P,m,A,uk,F,K,E,f,V,Q]
    ·rcases h.vCases with O|⟨O,A0,E0,I0,F0,J0⟩
     ·obtain W|W:=step53 r 0;linarith only[A,O,ezr,C,D,W,K,M0,x,E,f,V,Q];linarith only[I,A,t,O,C,D,J,ez,B,F,W,E,f,erz,Q]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv O
      linarith only[A,I,ez,vr,l,C,D,J,j,uv,F,E,f,A0,Q]
   ·linarith only[P,I,ez,A,C,D,j,R,J,F,ezr,E,f,V,Q]
   ·linarith only[R,ez,A,F,C,D,o,j,J,P,I,E,f,ezr,Q]
   ·linarith only[R,ez,A,F,C,D,o,j,J,P,I,E,f,ezr,Q]
   ·linarith only[R,ez,A,C,D,J,l,j,B,F,I,E,f,P,Q]
   ·linarith only[R,ez,A,J,C,D,P,l,j,B,F,I,E,f,Q]
  ·rcases h.uCases with B|⟨B,I,R,g,K0⟩;linarith only[l,erz,m,C,D,ezr,B,F,N,U,E,V,A];linarith only[az,ez,J,I,C,D,m,P0,B,N,U,E,ezr,A]
  ·linarith only[E,l,erz,m,C,D,J,ezr,az,F,U,S,V,A]
  ·linarith only[hz.hw,ez,az,F,C,D,erz,l,J,ezr,V,N,U,E,A]
  ·rcases h.vCases with B|⟨B,I,R,g,K0,O0⟩
   ·obtain K|K:=h.byR74 3;linarith only[K,m,kwz,ez,A];rcases h.uCases with O|⟨O,A0,E0,I0,F0⟩;rcases h.ucJ with ⟨W,d⟩|⟨W,d⟩|⟨W,d,n,C0⟩|⟨W,d,n,C0⟩|⟨W,d,n,C0⟩|⟨W,d,n,C0⟩|⟨W,d,n,C0⟩;obtain s|s:=h.byT74 0;linarith only[s,O,W];linarith only[ez,P,K,B,C,D,s,O,N,U,S,V,A];obtain s|s:=step53 k (-1);linarith only[s,P,K,C,m,l,uk,F,N,U,S,V,A];obtain G0|G0:=step53 r 8;linarith only[G0,K,B,C,D,s,O,F,N,U,S,V,A];obtain H0|H0:=ubS (ubj a) (by decide) 0;linarith only[J,t,G0,d,C,D,B,O,F,N,U,S,H0,A];linarith only[ez,P,B,K,H0,C,D,O,F,N,U,S,A];linarith only[ez,t,d,J,C,D,n,P,O,F,N,U,S,B,A];linarith only[P,ez,d,J,C,D,n,t,O,F,N,U,S,B,A];linarith only[ez,t,d,J,C,D,n,P,O,F,N,U,S,B,A];linarith only[t,P,ez,d,J,C,D,n,O,F,N,U,S,B,A];linarith only[t,P,ez,d,J,C,D,n,O,F,N,U,S,B,A];linarith only[A0,E0,J,K,C,D,F0,B,ez,N,U,S,um,A]
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv B
    rcases h.neg hz with K|⟨K,L0⟩;linarith only[K,P,ez,C,D,uv,B,F,N,U,S,V,A];obtain O|O:=h.byR74 4;linarith only[B,ve,L0,O,A];linarith only[F,O,C,D,K,B,uv,N,U,S,V,A]
  ·linarith only[E,J,kz,kwz,ez,C,D,o,uk,F,U,S,V,A]
  ·linarith only[o,ez,kwz,C,D,J,kz,uk,F,N,U,E,V,A]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨f,g,j,D,l,E,d,m,n,F,o,Q,V,s⟩,R,I,O,J,S,U,P,_,_,K,_,_,_,_,_,_,W,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨B,A⟩|⟨B,A,N⟩|⟨B,A,N⟩|⟨B,A⟩;rcases hf with C|C;linarith only[J,C,ie,K,P,R,U,E,Q,d,D,I,O,A,F,hg];linarith only[B,C,ie,P,W,R,J,K,S,E,D,I,O,A,F,hg];rcases hf with C|C;linarith only[P,B,ie,S,Q,R,J,E,C,K,D,I,O,N,F,hg];linarith only[P,A,ie,K,S,R,J,E,C,W,D,I,O,N,F,hg];linarith only[P,ie,Q,her,gr,J,K,V,U,E,D,I,A,N,F,B];linarith only[hw,ie,Q,her,gr,J,K,V,U,E,D,I,O,A,F,B]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨s,t,x,B,uv,K,W,d,ue,C,ya,f,n,rb⟩,U,D,_,E,O,l,F,_,_,I,_,_,_,_,V,_,m,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain P|P:=h.step hg
  ·specialize eqn P
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨J,N⟩|⟨J,N,g,S⟩|⟨J,N,g,S⟩|⟨J,N,g⟩;rcases nu with A|A;linarith only[hk,I,F,m,A,U,E,ie,O,K,B,D,J,N,lmu,C,hg];linarith only[F,hk,f,O,A,U,E,K,ie,I,B,D,J,N,lmu,C,hg];rcases nu with A|A;linarith only[hk,I,F,m,A,U,E,ie,O,K,B,D,hg,J,S,C,N];linarith only[F,hk,f,O,A,U,E,K,ie,I,B,D,hg,J,S,C,N];rcases nu with A|A;linarith only[hk,I,F,m,J,U,E,ie,O,K,B,D,hg,A,lmu,C,S];linarith only[F,hk,f,O,J,U,E,K,ie,I,B,D,hg,A,lmu,C,S];linarith only[l,V,I,d,ie,P,E,F,W,B,D,n,J,C,g]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with A|A;linarith only[hk,I,F,m,A,O,E,ie,n,K,B,D,y,V,lmu,C,P];rcases h.bucket hg with Q|⟨Q,R⟩|⟨Q,R⟩|⟨Q,R⟩;clear * - Q P;omega;linarith only[F,V,l,A,ie,E,I,R,d,B,D,y,W,lmu,C,P];rcases uca nuq with j|⟨j,o⟩;linarith only[F,R,f,O,A,hk,E,K,ie,I,B,D,y,j,lmu,C,Q];linarith only[j,I,d,ie,A,y,E,F,l,W,B,D,V,R,C,Q];linarith only[F,V,l,R,A,E,I,ie,d,B,D,y,W,lmu,C,n]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,un,um,J,uv,g,uk,ur,ue,f,ya,R,Q,rb⟩,D0,D,U,I,N,n,O,x,_,W,o,H0,l,_,_,_,s,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with B|⟨B,t⟩|⟨B,t⟩|⟨B,t⟩
  ·specialize one B
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨A,F,E,E0⟩|⟨A,F,E⟩|⟨A,F,E⟩|⟨A,F⟩|⟨A,F,E,E0⟩|⟨A,F,E⟩|⟨A,F,E,_⟩|⟨A,F⟩
   ·linarith only[hw,high.eq,l,o,N,O,s,A,hg]
   ·linarith only[N,hw,o,s,O,l,A,high.eq,hg]
   ·linarith only[hw,high.eq,J,N,s,O,D0,l,g,hg,ie,D,F,E,f,A]
   ·linarith only[ie,high.eq,O,W,N,D0,I,g,hg,H0,J,D,U,F,f,A]
   ·linarith only[g,high.eq,I,O,W,N,D0,ie,E0,H0,J,D,F,hg,f,A]
   ·obtain d|d:=step53 r 22;obtain K|K:=h.byR74 10;linarith only[o,N,K,s,high.eq,x,l,hg,O,A];linarith only[ie,high.eq,N,d,s,O,l,hg,K,A];rcases h.uCases with K|⟨K,V,j,A0,F0⟩;obtain C|C:=h.byR74 11;rcases h.vCases with S|⟨S,B0,K0,L0,Q0,R0⟩;rcases h.ueM high with ⟨P,C0⟩|P|⟨P,C0,G0,M0⟩|⟨P,C0,G0,M0⟩;linarith only[O,C,I,K,Q,S,B,d,R,P,high.eq,D,U,E,o,A];linarith only[R,high.eq,Q,B,I,S,C,d,K,J,D,U,E,P,A];linarith only[R,high.eq,C,C0,N,x,D0,O,hg,K,J,D,U,E,o,A];linarith only[x,l,high.eq,G0,N,C,O,hg,A];linarith only[high.eq,L0,B0,x,C,hg,A];obtain S|S:=step53 k 21;linarith only[R,Q,high.eq,K,ie,B,O,C,l,S,J,D,U,E,N,A];obtain P|P:=ubS (ubj a) (by decide) 0;linarith only[ie,W,high.eq,K,B,I,C,R,Q,P,J,D,U,E,n,A];linarith only[P,C,S,n,B,I,ie,K,Q,J,D,U,E,A];obtain C|C:=step53 k 21;obtain S|S:=step53 e 0;linarith only[high.eq,S,C,N,O,l,hg,j,ie,A];rcases h.cash67 with P|⟨P,C0⟩;clear * - V P;omega;obtain m|m:=h.byR74 11;linarith only[O,x,m,hg,l,j,o,high.eq,N,A];linarith only[m,R,O,Q,N,B,high.eq,uv,o,S,C,D,U,E,V,A];rcases h.fix with S|⟨S,B0,K0⟩;clear * - V S;omega;obtain P|P:=step53 r 24;linarith only[j,P,high.eq,C,hg,A];obtain m|m:=h.byR74 12;linarith only[high.eq,R,um,B0,m,B,I,Q,J,P,D,U,E,C,A];linarith only[high.eq,B0,um,m,B,I,O,R,J,W,ie,D,U,E,Q,A]
   ·rcases h.uCases with d|⟨d,N0,O0,S0,T0⟩;rcases h.ubv high with ⟨K,V⟩|⟨K,V,j,A0⟩|⟨K,V,j,A0⟩|⟨K,V,j,A0,F0⟩|⟨K,V,j,A0,F0⟩;obtain C|C:=h.byT74 0;linarith only[d,C,K];linarith only[n,g,d,lm,B,I,ie,high.eq,W,Q,C,D,F,E,f,A];obtain C|C:=h.byR74 10;linarith only[g,o,V,C,lm,D0,I,hg,x,H0,un,D,F,E,f,A];linarith only[high.eq,n,W,R,C,B,I,Q,ie,d,J,D,F,E,V,A];linarith only[n,Q,high.w2,R,B,I,f,V,j,d,J,D,F,E,high.eq,A];linarith only[N,V,high.eq,R,ie,B,I,lm,Q,W,d,J,D,F,E,A];linarith only[N,Q,W,R,high.eq,B,I,ie,V,lm,d,J,D,F,E,A];linarith only[R,n,lm,O0,B,I,uv,Q,high.eq,N0,W,D,F,E,ie,A]
   ·rcases se B A with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[n,lm,ie,high.eq,B,I,R,Q,W,g,J,D,U,F,f,A]
    ·linarith only[ge8,ie,lm,n,high.eq,B,I,R,Q,W,g,J,D,U,F,f]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[N,high.eq,W,t,s,lm,I,ie,O,g,J,D,U,y,f,B]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[N,t,W,s,lm,high.eq,I,ie,O,g,J,D,U,y,f,B]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[N,high.eq,W,s,t,lm,I,ie,O,g,J,D,U,y,f,B]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end


section
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uBQn:Rules53 .a 32 ⟨1481648185170304,1481648185170304,-3745934364586432,1093734486230700,779232696062516,-1872967182293216,-387913698939604,0,140851345063102,2028185468637632,0,195659498561456,-686194123013740,107451698555506,58530224446663,78625447542046,14413125506730⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,n,um,J,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩,D,P,F,_,x,f,V,S,Q,_,K0,o,W,_,_,_,_,_,_,L0⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨A,B,C,s⟩|⟨A,B,C,s,C0⟩|⟨A,B⟩|⟨A,B,C⟩|⟨A,B⟩|⟨A,B,C⟩|⟨A,B,C⟩|⟨A,B⟩
  ·linarith only[A,erz,ezr,D,o,n,P,B,C,s]
  ·linarith only[A,erz,ezr,D,o,n,B,C,C0,s]
  ·linarith only[erz,D,ezr,o,n,P,F,Q,B,A]
  ·linarith only[B,erz,D,ezr,o,n,F,Q,C,A]
  ·linarith only[o,D,erz,ezr,n,P,F,Q,B,A]
  ·obtain R|R:=h.byR74 3
   ·linarith only[R,x,kwz,ez,A]
   ·rcases h.vCases with E|⟨E,D0,E0,F0,G0,H0⟩
    ·rcases h.uCases with d|⟨d,l,I0,J0,t⟩;rcases h.ucJ with ⟨K,I⟩|⟨K,I⟩|⟨K,I,O,g⟩|⟨K,I,O,g⟩|⟨K,I,O,g⟩|⟨K,I,O,g⟩|⟨K,I,O,g⟩;obtain U|U:=h.byT74 0;linarith only[U,d,K];obtain N|N:=step53 k 0;linarith only[N,V,R,E,D,W,U,ez,P,F,B,C,A];linarith only[f,S,R,D,U,E,N,P,F,B,C,A];obtain U|U:=ubS (ubj a) (by decide) 0;obtain N|N:=step53 r 8;linarith only[N,R,E,D,L0,J,P,F,B,C,A];linarith only[ay,S,N,I,D,E,f,J,P,F,B,C,U,A];obtain N|N:=step53 k 0;obtain j|j:=step53 r 8;linarith only[R,j,D,E,J,P,F,B,C,kz,A];obtain m|m:=step53 e 0;linarith only[E,V,m,j,D,W,J,P,F,B,C,A];linarith only[m,V,x,j,W,N,ez,A];linarith only[f,R,D,N,E,J,P,F,B,C,ez,A];linarith only[S,I,D,W,O,V,J,P,F,B,C,E,A];linarith only[I,S,V,D,W,O,J,P,F,B,C,E,A];linarith only[S,I,D,W,O,V,J,P,F,B,C,E,A];linarith only[S,V,ez,I,D,W,O,J,P,F,B,C,f,A];linarith only[S,V,ez,I,D,W,O,J,P,F,B,C,f,A];linarith only[l,S,R,D,t,E,P,F,B,C,um,A]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv E
     rcases h.neg hz with d|⟨d,l⟩;linarith only[d,kz,ve,D,E,K0,J,P,F,B,C,A];obtain K|K:=h.byR74 4;linarith only[E,l,K,ve,A];linarith only[J,K,f,D,d,E,P,F,B,C,A]
  ·obtain R|R:=h.byR74 3
   ·linarith only[x,kwz,ez,R,A]
   ·rcases h.vCases with E|⟨E,D0,E0,F0,G0,H0⟩
    ·rcases h.uCases with d|⟨d,l,I0,J0,t⟩;rcases h.ucJ with ⟨K,I⟩|⟨K,I⟩|⟨K,I,O,g⟩|⟨K,I,O,g⟩|⟨K,I,O,g⟩|⟨K,I,O,g⟩|⟨K,I,O,g⟩;obtain U|U:=h.byT74 0;linarith only[d,K,U];obtain N|N:=step53 k 0;linarith only[B,V,R,E,D,W,U,ez,N,F,Q,C,A];linarith only[B,S,R,D,U,E,N,f,F,Q,C,A];obtain U|U:=ubS (ubj a) (by decide) 0;obtain N|N:=step53 r 8;linarith only[B,N,R,E,D,L0,J,F,Q,C,A];linarith only[B,S,N,I,D,E,f,J,ay,F,Q,C,U,A];obtain N|N:=step53 k 0;obtain j|j:=step53 r 8;linarith only[B,R,j,D,E,J,F,Q,C,kz,A];obtain m|m:=step53 e 0;linarith only[B,V,m,j,D,W,J,E,F,Q,C,A];linarith only[V,x,j,W,N,ez,m,A];linarith only[B,R,D,N,E,J,f,F,Q,C,ez,A];linarith only[B,S,I,D,W,O,V,J,F,Q,C,E,A];linarith only[B,I,S,V,D,W,O,J,F,Q,C,E,A];linarith only[B,S,I,D,W,O,V,J,F,Q,C,E,A];linarith only[B,V,ez,I,D,W,O,J,S,F,Q,C,f,A];linarith only[B,V,ez,I,D,W,O,J,S,F,Q,C,f,A];linarith only[B,S,R,D,t,E,l,F,Q,C,um,A]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv E
     rcases h.neg hz with d|⟨d,l⟩;linarith only[B,kz,ve,D,E,K0,J,d,F,Q,C,A];obtain K|K:=h.byR74 4;linarith only[l,K,ve,E,A];linarith only[B,J,K,f,D,d,E,F,Q,C,A]
  ·linarith only[S,ez,kwz,D,f,kz,J,P,F,Q,B,A]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨t,S,x,N,uv,U,uk,ur,ue,yn,ya,ay,d,rb⟩,K,D,O,_,_,P,J,j,E,_,Q,W,F,_,_,_,o,_,_,s⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨C,B⟩|⟨C,B,I⟩|⟨C,B,I⟩|⟨C,B⟩;rcases hf with A|A;linarith only[s,A,ie,P,J,K,F,Q,N,D,O,E,B,hg];linarith only[C,A,ie,J,K,F,Q,U,W,S,D,O,E,B,hg];rcases hf with A|A;linarith only[J,C,ie,P,Q,K,F,A,N,D,O,E,I,hg];linarith only[J,B,ie,Q,K,F,U,A,W,S,D,O,E,I,hg];rcases hf with A|A;linarith only[J,A,ie,P,K,F,hg,Q,N,D,B,E,I,C];obtain R|R:=step53 r 33;rcases h.vCases with V|⟨V,f,l,g,m,n⟩;linarith only[A,ie,o,ef,J,F,V,hg,K,N,D,B,E,I,her];linarith only[g,A,f,C,hg,R];linarith only[d,ie,P,R,J,F,U,j,A,W,S,D,B,E,I,C];linarith only[hw,ef,ie,j,gr,F,d,P,N,D,O,E,B,C]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨l,V,m,F,n,W,o,s,t,x,ya,ay,g,rb⟩,S,B,_,_,_,K,C,_,_,_,E,f,D,_,_,_,_,_,_,j⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain N|N:=h.step hg
  ·specialize eqn N
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨I,J⟩|⟨I,J,U,R⟩|⟨I,J,U,R⟩|⟨I,J,U⟩;rcases nu with A|A;linarith only[hk,E,C,A,S,D,ie,W,f,V,B,xmu,hX,J,lmu,hg];linarith only[C,hk,E,K,A,S,D,ie,F,B,I,hX,J,lmu,hg];rcases nu with A|A;linarith only[hk,E,C,A,S,D,ie,W,f,V,B,hg,I,R,xmu,J];linarith only[C,hk,E,K,A,S,D,ie,F,B,hg,I,R,xmu,J];rcases nu with A|A;linarith only[hk,E,C,U,S,D,ie,W,f,V,B,hg,A,xmu,lmu,R];linarith only[C,hk,E,K,I,S,D,ie,F,B,hg,A,xmu,lmu,R];linarith only[K,j,D,rv,ie,N,hk,C,F,B,J,g,I,U]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with A|A;linarith only[hk,E,C,A,W,D,ie,g,f,V,B,xmu,hX,y,lmu,N];rcases h.bucket hg with Q|⟨Q,O⟩|⟨Q,O⟩|⟨Q,O⟩;clear * - Q N;omega;rcases uca nuq with P|⟨P,d⟩;linarith only[C,hk,E,K,A,ie,D,O,F,B,xmu,y,P,lmu,N];linarith only[P,hk,rv,ie,j,D,C,K,F,B,d,O,xmu,y,N];rcases uca nuq with P|⟨P,d⟩;linarith only[C,O,E,K,A,hk,D,ie,F,B,xmu,y,P,lmu,Q];linarith only[P,hk,rv,ie,j,y,D,C,K,F,B,d,xmu,O,Q];linarith only[C,hk,E,K,O,A,D,ie,F,B,xmu,y,rv,lmu,g]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,t,um,R,uv,n,uk,ur,ue,yn,ya,ay,S,rb⟩,B0,F,V,_,W,f,O,d,J,C0,U,D0,K,_,_,_,l,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with D|⟨D,o⟩|⟨D,o⟩|⟨D,o⟩
  ·specialize one D
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨A,B,I,H0⟩|⟨A,B,I⟩|⟨A,B,I⟩|⟨A,B⟩|⟨A,B,I,H0⟩|⟨A,B,I⟩|⟨A,B,I,_⟩|⟨A,B⟩
   ·linarith only[hw,high.eq,K,U,W,O,l,A,hg]
   ·linarith only[W,hw,U,l,O,K,A,high.eq,hg]
   ·rcases h.vCases with E|⟨E,E0,O0,I0,P0,Q0⟩;obtain N|N:=step53 r 31;linarith only[O,high.eq,W,l,K,hg,N,U,A];linarith only[K,O,R,S,N,D,ie,U,hw,F,B,J,I,A];linarith only[I0,high.eq,E0,hg,hw,A]
   ·obtain E|E:=h.byR74 14;rcases h.vCases with N|⟨N,P,m,g,x,J0⟩;obtain C|C:=h.byR74 13;linarith only[C,high.eq,U,W,l,O,K,d,hg,A];obtain Q|Q:=step53 r 28;linarith only[W,high.eq,C,l,ie,O,hg,Q,K,A];obtain j|j:=step53 k 17;obtain A0|A0:=step53 i 0;linarith only[A0,W,O,j,Q,K,A];rcases h.ueM high with ⟨s,F0⟩|s|⟨s,F0,K0,R0⟩|⟨s,F0,K0,R0⟩;rcases h.uCases with L0|⟨L0,T0,S0,U0,V0⟩;obtain G0|G0:=h.byT74 0;linarith only[G0,L0,s];linarith only[G0,O,A0,K,S,D,U,Q,ie,F,V,J,B,A];linarith only[O,W,U,K,d,hg,E,S0,high.eq,A];linarith only[U,A0,S,Q,D,ie,high.eq,R,F,V,J,B,s,A];linarith only[W,high.eq,d,F0,U,K,O,hg,E,A];linarith only[W,high.eq,O,d,K,K0,hg,E,A];linarith only[f,Q,E,B0,K,N,j,A,high.eq,R,F,V,J,B,la];linarith only[high.eq,P,g,E,hg,d,A];rcases h.vCases with N|⟨N,P,m,g,x,J0⟩;linarith only[E,C0,A,D,K,N,R,F,V,J,B,O,S];linarith only[N,ie,high.eq,f,E,D,A,R,F,V,J,B,P,S]
   ·linarith only[n,high.eq,K,O,U,B0,ie,H0,D0,t,F,B,I,hg,A]
   ·obtain E|E:=h.byR74 11;rcases h.vCases with N|⟨N,P,m,g,x,J0⟩;obtain C|C:=h.byR74 10;linarith only[U,W,C,l,high.eq,d,K,hg,O,A];obtain Q|Q:=step53 k 20;linarith only[ie,W,Q,K,D,O,S,C,R,F,V,B,I,A];obtain j|j:=step53 r 22;linarith only[hg,high.eq,Q,l,j,A];linarith only[A,O,j,D,K,N,S,E,R,F,V,B,I];linarith only[E,P,high.eq,g,d,hg,A];linarith only[E,O,f,U,D,K,ie,S,R,F,V,B,I,A]
   ·rcases h.vCases with E|⟨E,E0,O0,I0,P0,Q0⟩;rcases h.ubv high with ⟨N,P⟩|⟨N,P,m,g⟩|⟨N,P,m,g⟩|⟨N,P,m,g,x⟩|⟨N,P,m,g,x⟩;obtain C|C:=h.byT74 0;linarith only[N,C0,high.eq,D,ie,C,lm,S,n,F,B,J,I,E,A];linarith only[E,high.w2,lm,D,high.eq,C0,S,C,F,B,J,I,A];obtain C|C:=h.byR74 10;linarith only[n,U,P,C,lm,B0,hg,d,D0,t,F,B,J,I,A];linarith only[high.eq,C0,E,C,D,S,f,R,F,B,J,I,P,A];obtain C|C:=h.byR74 10;linarith only[hg,lm,E,d,P,l,C];linarith only[high.eq,S,C,E,D,P,lm,R,F,B,J,I,f,A];obtain C|C:=ubS (ubj a) (by decide) 0;linarith only[W,P,high.eq,ay,ie,lm,C];obtain Q|Q:=step53 k 26;linarith only[d,C,high.eq,S,ie,D,lm,ya,R,F,B,J,I,Q,A];linarith only[Q,C0,A,f,B0,E,P,R,F,B,J,I,hg,high.eq];obtain C|C:=ubS (ubj a) (by decide) 0;linarith only[W,ay,high.eq,ie,P,lm,C];obtain Q|Q:=step53 k 26;linarith only[d,C,Q,S,high.eq,D,ie,lm,R,F,B,J,I,ya,A];linarith only[Q,ie,A,high.eq,B0,P,E,R,F,B,J,I,f,hg];linarith only[E,f,high.eq,D,ie,S,high.w2,R,F,B,J,I,E0,A]
   ·rcases se D A with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[f,d,ie,D,S,high.w2,R,F,V,J,B,high.w5,A]
    ·linarith only[ge8,d,f,ie,D,S,high.w2,R,F,V,J,B,high.w5]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[n,high.eq,U,o,high.w2,K,ie,O,D0,t,F,V,J,y,D]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[n,o,U,high.w2,high.eq,K,ie,O,D0,t,F,V,J,y,D]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[n,high.eq,U,high.w2,o,K,ie,O,D0,t,F,V,J,y,D]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end

section
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uBQj:Rules53 .a 128 ⟨50432,0,-165760,42228,40652,-82880,-8204,0,25250,50432,0,16224,-38632,12120,2083,0,2020⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨s,un,um,E,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩,B,I,U,C,j,f,Q,A0,_,O0,o,l,T0,_,K0,_,_,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨A,D,R,J⟩|⟨A,D,R,J,d⟩|⟨A,D⟩|⟨A,D,R⟩|⟨A,D⟩|⟨A,D,R⟩|⟨A,D,R⟩|⟨A,D⟩
  ·rcases h.ucJ with ⟨N,K⟩|⟨N,K⟩|⟨N,K,S,m⟩|⟨N,K,S,m⟩|⟨N,K,S,m⟩|⟨N,K,S,m⟩|⟨N,K,S,m⟩
   ·obtain O|O:=h.byT74 0;linarith only[A,Q,B,C,j,ezr,O,I,D,J,ez,N];linarith only[ez,A,s,ezr,B,C,Q,un,I,D,J,O]
   ·obtain O|O:=step53 k (-1)
    ·linarith only[o,s,B,Q,j,A,E,I,D,J,O]
    ·rcases h.vCases with F|⟨F,t,C0,D0,E0,F0⟩
     ·obtain P|P:=step53 r 0;linarith only[A,F,ezr,B,C,P,O,l,s,I,D,J];obtain W|W:=ubS (ubj a) (by decide) 0;linarith only[K,A,W,F,B,C,ay,ez,E,I,D,J,erz,P];obtain V|V:=step53 e 0;linarith only[O,V,A,B,C,F,P,E,I,D,J];linarith only[A,erz,V,B,C,ez,j,E,I,D,J,h.oddLimit,W]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv F
      linarith only[A,K,ez,vr,o,B,C,f,E,I,D,J,t]
   ·linarith only[Q,K,ez,A,B,C,f,S,l,E,I,D,J,ezr]
   ·linarith only[S,ez,A,E,B,C,av,f,l,Q,I,D,J,K]
   ·linarith only[S,ez,A,E,B,C,av,f,l,Q,I,D,J,K]
   ·linarith only[S,ez,A,B,C,o,f,E,I,D,J,Q,K]
   ·linarith only[S,ez,A,B,C,f,O0,erz,E,I,D,J,K]
  ·rcases h.ucJ with ⟨N,K⟩|⟨N,K⟩|⟨N,K,S,m⟩|⟨N,K,S,m⟩|⟨N,K,S,m⟩|⟨N,K,S,m⟩|⟨N,K,S,m⟩
   ·obtain O|O:=h.byT74 0;linarith only[A,Q,B,C,j,ezr,O,N,D,d,ez,J];linarith only[ez,A,s,ezr,B,C,Q,un,O,D,d,J]
   ·obtain O|O:=step53 k (-1)
    ·linarith only[o,s,B,Q,j,A,E,O,D,d,J]
    ·rcases h.vCases with F|⟨F,t,C0,D0,E0,F0⟩
     ·obtain P|P:=step53 r 0;linarith only[A,F,ezr,B,C,P,O,l,s,D,d,J];obtain W|W:=ubS (ubj a) (by decide) 0;linarith only[K,A,W,F,B,C,ay,ez,E,P,D,d,erz,J];obtain V|V:=step53 e 0;linarith only[O,V,A,B,C,F,P,E,D,d,J];linarith only[A,erz,V,B,C,ez,j,E,W,D,d,h.oddLimit,J]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv F
      linarith only[A,K,ez,vr,o,B,C,f,E,D,d,t,J]
   ·linarith only[Q,K,ez,A,B,C,f,S,l,E,ezr,D,d,J]
   ·linarith only[S,ez,A,E,B,C,av,f,l,Q,K,D,d,J]
   ·linarith only[S,ez,A,E,B,C,av,f,l,Q,K,D,d,J]
   ·linarith only[S,ez,A,B,C,o,f,E,K,D,d,Q,J]
   ·linarith only[S,ez,A,B,C,f,O0,erz,E,K,D,d,J]
  ·linarith only[ez,l,ezr,B,C,erz,o,K0,E,I,U,D,A]
  ·linarith only[D,ez,l,ezr,B,C,erz,o,K0,E,U,R,A]
  ·linarith only[ez,l,ezr,B,C,erz,o,K0,E,I,U,D,A]
  ·obtain N|N:=h.byR74 15
   ·linarith only[kwz,N,j,ez,A]
   ·rcases h.neg hz with O|⟨O,M0⟩
    ·rcases h.vCases with F|⟨F,t,C0,D0,E0,F0⟩
     ·rcases h.ucJ with ⟨P,g⟩|⟨P,g⟩|⟨P,g,n,x⟩|⟨P,g,n,x⟩|⟨P,g,n,x⟩|⟨P,g,n,x⟩|⟨P,g,n,x⟩;rcases h.uCases with W|⟨W,Q0,R0,S0,N0⟩;obtain V|V:=h.byT74 0;linarith only[P,W,V];linarith only[V,Q,N,F,B,C,ez,I,U,R,A];linarith only[N,P,B,C,N0,F,ez,I,U,R,um,A];obtain W|W:=step53 k (-1);linarith only[W,Q,N,B,j,o,E,I,U,R,A];obtain V|V:=step53 r 32;linarith only[V,N,F,B,C,W,E,I,U,R,A];obtain J0|J0:=ubS (ubj a) (by decide) 0;linarith only[F,A0,V,ay,B,C,g,E,I,U,R,J0,A];obtain G0|G0:=step53 k 0;obtain H0|H0:=step53 e 0;linarith only[W,H0,V,F,B,C,E,I,U,R,A];linarith only[G0,Q,j,V,H0,T0,ez,A];linarith only[F,A0,N,B,C,G0,E,I,U,R,A];linarith only[ez,f,Q,g,B,C,n,F,E,I,U,R,A];linarith only[ez,Q,g,B,C,n,A0,E,I,U,R,F,A];linarith only[ez,f,Q,g,B,C,n,F,E,I,U,R,A];linarith only[A0,F,Q,g,B,C,n,E,I,U,R,ez,A];linarith only[A0,F,Q,g,B,C,n,E,I,U,R,ez,A]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv F
      linarith only[O,E,B,C,Q,F,ez,I,U,R,A]
    ·rcases h.vCases with F|⟨F,t,C0,D0,E0,F0⟩
     ·linarith only[O,N,B,C,E,F,I,U,R,A]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv F
      obtain P|P:=h.byR74 16;linarith only[F,ve,M0,P,A];linarith only[E,P,B,C,O,F,I,U,R,A]
  ·linarith only[D,ez,kwz,B,C,kz,E,j,U,R,A]
  ·linarith only[j,ez,kwz,B,C,kz,E,I,U,D,A]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨g,W,j,N,l,R,m,n,o,s,t,x,S,rb⟩,O,D,J,E,U,P,K,F,_,_,Q,V,_,_,_,_,d,_,_,f⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨B,A⟩|⟨B,A,I⟩|⟨B,A,I⟩|⟨B,A⟩;rcases hf with C|C;linarith only[f,C,F,P,K,O,E,Q,N,D,J,A,hg];linarith only[B,C,F,K,d,O,E,Q,R,V,U,D,J,A,hg];rcases hf with C|C;linarith only[K,B,F,P,Q,O,E,C,N,D,J,I,hg];linarith only[K,A,F,Q,U,O,E,R,C,V,W,D,J,I,hg];linarith only[K,ie,F,her,gr,E,S,P,N,D,A,I,B];linarith only[hw,ie,F,her,gr,E,S,P,N,D,J,A,B]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨V,x,um,J,uv,l,uk,ur,ue,yn,ya,ay,S,rb⟩,d,B,_,C,m,f,E,D,_,_,I,n,t,_,_,_,o,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain N|N:=h.step hg
  ·specialize eqn N
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨F,W⟩|⟨F,W,U,g⟩|⟨F,W,U,g⟩|⟨F,W,U⟩
   ·rcases nu with A|A;linarith only[hk,I,E,o,A,d,C,D,l,n,m,B,F,W,lmu,hg];linarith only[E,hk,I,f,A,d,C,D,J,B,F,W,lmu,hg]
   ·rcases nu with A|A;linarith only[hk,I,E,o,A,d,C,D,l,n,m,B,hg,F,g,W];linarith only[E,hk,I,f,A,d,C,D,J,B,hg,F,g,W]
   ·rcases nu with A|A;linarith only[hk,I,E,o,F,d,C,D,l,n,m,B,hg,A,lmu,g];linarith only[E,hk,I,f,F,d,C,D,J,B,hg,A,lmu,g]
   ·rcases nu with A|A
    ·linarith only[hk,I,E,rv,A,d,C,D,l,n,J,B,V,S,lmu,U]
    ·rcases h.vCases with O|⟨O,j,D0,E0,F0,G0⟩
     ·rcases h.uCases with K|⟨K,R,H0,I0,J0⟩;rcases uca nuq with Q|⟨Q,s⟩;linarith only[E,hk,D,O,A,N,C,I,J,B,S,F,Q,U];obtain P|P:=step53 k (-1);linarith only[I,V,m,ie,t,E,hk,P];linarith only[V,O,hk,N,C,P,J,B,S,F,U];linarith only[uk,hk,D,R,N,C,uv,I,B,S,F,ur,K,U]
     ·have vr:=hv O
      rcases uca nuq with K|⟨K,R⟩;linarith only[E,hk,I,A,N,C,f,D,J,B,S,F,K,U];obtain Q|Q:=h.byR74 0;linarith only[vr,D,Q];linarith only[Q,ie,f,D,N,C,E,J,B,S,F,hk,U]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with A|A
   ·linarith only[hk,I,E,o,A,l,C,D,S,n,x,B,y,V,lmu,N]
   ·rcases uca nuq with O|⟨O,j⟩
    ·linarith only[E,hk,I,f,A,D,C,S,J,B,y,O,lmu,N]
    ·rcases h.bucket hg with K|⟨K,R⟩|⟨K,R⟩|⟨K,R⟩
     ·clear * - K N;omega
     ·linarith only[O,V,D,ie,hk,C,E,rv,J,B,j,R,y,N]
     ·rcases h.vCases with Q|⟨Q,s,K0,L0,M0,N0⟩
      ·obtain P|P:=step53 k (-1);linarith only[I,V,m,ie,t,E,hk,P];linarith only[O,V,Q,hk,y,C,P,J,B,j,R,K]
      ·have vr:=hv Q
       obtain P|P:=h.byR74 0;linarith only[vr,D,P];linarith only[O,P,ie,f,D,y,C,E,J,B,j,hk,R,K]
     ·linarith only[O,V,D,ie,R,hk,C,E,rv,J,B,j,y,S]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨g,j,l,E,m,S,n,o,s,t,x,ay,W,rb⟩,U,F,N,P,K,_,Q,I,_,_,D,V,f,_,_,_,R,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with C|⟨C,O⟩|⟨C,O⟩|⟨C,O⟩
  ·specialize one C
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨A,B,J,d⟩|⟨A,B,J⟩|⟨A,B,J⟩|⟨A,B⟩|⟨A,B,J,d⟩|⟨A,B,J⟩|⟨A,B,J,_⟩|⟨A,B⟩
   ·linarith only[hw,high.eq,f,D,K,Q,R,A,hg]
   ·linarith only[K,R,D,A,f,hw,Q,high.eq,hg]
   ·linarith only[S,Q,V,la,I,U,E,D,hg,high.eq,F,B,J,A]
   ·linarith only[I,high.eq,Q,D,la,U,S,hg,V,E,F,N,B,A]
   ·linarith only[high.eq,Q,D,la,U,I,d,S,V,E,F,B,hg,A]
   ·linarith only[Q,la,S,D,high.eq,U,hg,I,V,E,F,N,J,A]
   ·linarith only[K,lm,D,high.eq,C,P,I,W,high.w2,E,F,B,J,A]
   ·rcases se C A with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[K,lm,D,high.eq,C,P,I,W,high.w2,E,F,N,B,A]
    ·linarith only[ge8,I,lm,K,high.eq,C,P,W,high.w2,D,E,F,N,B]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[high.eq,D,O,high.w2,R,la,I,K,P,E,F,N,y,C]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[O,D,high.w2,R,high.eq,la,I,K,P,E,F,N,y,C]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[high.eq,D,high.w2,O,R,la,I,K,P,E,F,N,y,C]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end

section
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uBQk:Rules53 .a 256 ⟨1329487084979865600,0,-4414364780906764800,1113977813078096400,1093204577375286000,-900815666278742272,-215509271901769200,0,681286822934907713,0,0,438847652736758400,-1038604092518346338,327061025685265500,55260460553644500,0,54510170947544250⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,t,um,J,uv,x,uk,ur,ue,yn,ya,ay,cm,rb⟩,B,F,V,C,n,g,I,B0,_,j,N,l,_,_,D0,_,_,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨A,D,S,O⟩|⟨A,D,S,O,d⟩|⟨A,D⟩|⟨A,D,S⟩|⟨A,D⟩|⟨A,D,S⟩|⟨A,D,S⟩|⟨A,D⟩
  ·rcases h.ucJ with ⟨P,K⟩|⟨P,K⟩|⟨P,K,U,m⟩|⟨P,K,U,m⟩|⟨P,K,U,m⟩|⟨P,K,U,m⟩|⟨P,K,U,m⟩
   ·obtain R|R:=h.byT74 0;linarith only[I,A,j,B,C,n,ezr,R,F,D,O,N,P];linarith only[A,n,j,N,ezr,B,C,I,t,F,D,O,R]
   ·obtain R|R:=step53 k (-1)
    ·linarith only[N,D0,re,B,I,n,A,J,F,D,O,R]
    ·rcases h.vCases with E|⟨E,C0,E0,F0,G0,H0⟩
     ·obtain Q|Q:=step53 r 0;linarith only[E,Q,ezr,B,C,A,R,l,t,F,D,O];linarith only[A,erz,E,B,C,ez,J,F,D,O,I,Q]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv E
      linarith only[A,K,ez,vr,N,B,C,g,J,F,D,O,C0]
   ·linarith only[I,K,ez,A,B,C,x,U,l,t,F,D,O,N]
   ·linarith only[U,ez,A,N,B,C,x,g,l,I,F,D,O,K]
   ·linarith only[U,ez,A,N,B,C,x,g,l,I,F,D,O,K]
   ·linarith only[U,ez,A,B,C,N,g,J,F,D,O,I,K]
   ·linarith only[U,ez,A,B,C,I,N,g,J,F,D,O,K]
  ·rcases h.ucJ with ⟨P,K⟩|⟨P,K⟩|⟨P,K,U,m⟩|⟨P,K,U,m⟩|⟨P,K,U,m⟩|⟨P,K,U,m⟩|⟨P,K,U,m⟩
   ·obtain R|R:=h.byT74 0;linarith only[I,A,j,B,C,n,ezr,R,P,D,d,N,O];linarith only[A,n,j,N,ezr,B,C,I,t,R,D,d,O]
   ·obtain R|R:=step53 k (-1)
    ·linarith only[N,D0,re,B,I,n,A,J,R,D,d,O]
    ·rcases h.vCases with E|⟨E,C0,E0,F0,G0,H0⟩
     ·obtain Q|Q:=step53 r 0;linarith only[E,Q,ezr,B,C,A,R,l,t,D,d,O];linarith only[A,erz,E,B,C,ez,J,Q,D,d,I,O]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv E
      linarith only[A,K,ez,vr,N,B,C,g,J,D,d,C0,O]
   ·linarith only[I,K,ez,A,B,C,x,U,l,t,N,D,d,O]
   ·linarith only[U,ez,A,N,B,C,x,g,l,I,K,D,d,O]
   ·linarith only[U,ez,A,N,B,C,x,g,l,I,K,D,d,O]
   ·linarith only[U,ez,A,B,C,N,g,J,K,D,d,I,O]
   ·linarith only[U,ez,A,B,C,I,N,g,J,K,D,d,O]
  ·linarith only[j,l,ezr,B,C,erz,N,D0,J,F,V,D,A]
  ·linarith only[D,j,l,ezr,B,C,erz,N,D0,J,V,S,A]
  ·linarith only[D0,l,ezr,B,C,erz,N,J,F,V,D,j,A]
  ·obtain P|P:=h.byR74 31
   ·linarith only[kwz,P,n,ez,A]
   ·rcases h.neg hz with R|⟨R,I0⟩
    ·rcases h.vCases with E|⟨E,C0,E0,F0,G0,H0⟩
     ·rcases h.ucJ with ⟨Q,W⟩|⟨Q,W⟩|⟨Q,W,f,A0⟩|⟨Q,W,f,A0⟩|⟨Q,W,f,A0⟩|⟨Q,W,f,A0⟩|⟨Q,W,f,A0⟩;rcases h.uCases with s|⟨s,M0,N0,O0,K0⟩;obtain o|o:=h.byT74 0;linarith only[Q,s,o];linarith only[o,I,j,P,E,B,C,ez,F,V,S,A];linarith only[ez,P,Q,B,C,K0,E,N,F,V,S,um,A];obtain s|s:=step53 k (-1);linarith only[s,I,j,P,B,n,N,J,F,V,S,A];obtain o|o:=step53 r 64;linarith only[o,P,E,B,C,s,J,F,V,S,A];linarith only[I,B0,o,B,C,ez,J,F,V,S,E,A];linarith only[ez,E,I,W,B,C,f,J,F,V,S,B0,A];linarith only[ez,I,W,B,C,f,E,J,F,V,S,B0,A];linarith only[ez,E,I,W,B,C,f,J,F,V,S,B0,A];linarith only[ez,E,I,W,B,C,f,J,F,V,S,B0,A];linarith only[ez,E,I,W,B,C,f,J,F,V,S,B0,A]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv E
      linarith only[R,J,j,B,C,I,E,ez,F,V,S,A]
    ·obtain E|E:=h.byR74 32
     ·rcases h.vCases with Q|⟨Q,W,f,A0,P0,Q0⟩
      ·linarith only[R,I0,P,B,C,J,Q,F,V,S,A]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv Q
       linarith only[Q,ve,I0,E,A]
     ·linarith only[R,N,J,E,B,C,g,j,F,V,S,A]
  ·linarith only[D,ez,kwz,N,B,C,kz,J,n,V,S,A]
  ·linarith only[n,ez,kwz,N,B,C,kz,J,F,V,D,A]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨g,W,j,N,l,R,m,n,o,s,t,x,S,rb⟩,O,D,J,E,U,P,K,F,_,_,Q,V,_,_,_,_,d,_,_,f⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨B,A⟩|⟨B,A,I⟩|⟨B,A,I⟩|⟨B,A⟩;rcases hf with C|C;linarith only[f,C,F,P,K,O,E,Q,N,D,J,A,hg];linarith only[B,C,F,K,d,O,E,Q,R,V,U,D,J,A,hg];rcases hf with C|C;linarith only[K,B,F,P,Q,O,E,C,N,D,J,I,hg];linarith only[K,A,F,Q,U,O,E,R,C,V,W,D,J,I,hg];linarith only[K,ie,F,her,gr,E,S,P,N,D,A,I,B];linarith only[hw,ie,F,her,gr,E,S,P,N,D,J,A,B]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨V,x,um,J,uv,l,uk,ur,ue,yn,ya,ay,S,rb⟩,d,C,_,D,m,f,E,B,_,_,I,n,t,_,_,_,o,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain N|N:=h.step hg
  ·specialize eqn N
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨F,W⟩|⟨F,W,U,g⟩|⟨F,W,U,g⟩|⟨F,W,U⟩
   ·rcases nu with A|A;linarith only[hk,I,E,o,A,d,D,B,l,n,m,C,F,W,lmu,hg];linarith only[E,hk,I,f,A,d,D,B,J,C,F,W,lmu,hg]
   ·rcases nu with A|A;linarith only[hk,I,E,o,A,d,D,B,l,n,m,C,hg,F,g,W];linarith only[E,hk,I,f,A,d,D,B,J,C,hg,F,g,W]
   ·rcases nu with A|A;linarith only[hk,I,E,o,F,d,D,B,l,n,m,C,hg,A,lmu,g];linarith only[E,hk,I,f,F,d,D,B,J,C,hg,A,lmu,g]
   ·rcases nu with A|A
    ·linarith only[hk,I,E,rv,A,d,D,B,l,n,J,C,V,S,lmu,U]
    ·rcases h.vCases with O|⟨O,j,D0,E0,F0,G0⟩
     ·rcases h.uCases with K|⟨K,R,H0,I0,J0⟩;rcases uca nuq with Q|⟨Q,s⟩;linarith only[E,hk,B,O,A,N,D,I,J,C,S,F,Q,U];obtain P|P:=step53 k (-1);linarith only[I,V,m,ie,t,E,hk,P];linarith only[V,O,B,hk,N,D,P,J,C,S,F,U];linarith only[uk,hk,B,R,N,D,uv,I,C,S,F,ur,K,U]
     ·have vr:=hv O
      rcases uca nuq with K|⟨K,R⟩;linarith only[E,hk,I,A,N,D,f,B,J,C,S,F,K,U];obtain Q|Q:=h.byR74 0;linarith only[vr,B,Q];linarith only[Q,ie,f,B,N,D,E,J,C,S,F,hk,U]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with A|A
   ·linarith only[hk,I,E,o,A,l,D,B,S,n,x,C,y,V,lmu,N]
   ·rcases uca nuq with O|⟨O,j⟩
    ·linarith only[E,hk,I,f,A,B,D,S,J,C,y,O,lmu,N]
    ·rcases h.bucket hg with K|⟨K,R⟩|⟨K,R⟩|⟨K,R⟩
     ·clear * - K N;omega
     ·linarith only[O,V,B,ie,hk,D,E,rv,J,C,j,R,y,N]
     ·rcases h.vCases with Q|⟨Q,s,K0,L0,M0,N0⟩
      ·obtain P|P:=step53 k (-1);linarith only[I,V,m,ie,t,E,hk,P];linarith only[O,V,Q,B,hk,y,D,P,J,C,j,R,K]
      ·have vr:=hv Q
       obtain P|P:=h.byR74 0;linarith only[vr,B,P];linarith only[O,P,ie,f,B,y,D,E,J,C,j,hk,R,K]
     ·linarith only[O,V,B,ie,R,hk,D,E,rv,J,C,j,y,S]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,un,um,N,uv,l,uk,ur,ue,yn,ya,ay,S,rb⟩,g,J,U,P,O,G0,d,F,_,_,I,C0,D0,_,_,_,V,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with E|⟨E,f⟩|⟨E,f⟩|⟨E,f⟩
  ·specialize one E
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨A,C,K,t⟩|⟨A,C,K⟩|⟨A,C,K⟩|⟨A,C⟩|⟨A,C,K,t⟩|⟨A,C,K⟩|⟨A,C,K,_⟩|⟨A,C⟩
   ·linarith only[hw,high.eq,D0,I,O,d,V,A,hg]
   ·linarith only[O,V,I,A,D0,hw,d,high.eq,hg]
   ·linarith only[l,d,C0,la,F,g,N,I,hg,high.eq,J,C,K,A]
   ·linarith only[F,high.eq,l,d,I,la,g,hg,C0,N,J,U,C,A]
   ·linarith only[high.eq,d,I,la,g,F,t,l,C0,N,J,C,hg,A]
   ·obtain Q|Q:=step53 r 180;rcases h.vCases with D|⟨D,j,x,m,n,A0⟩;obtain B|B:=step53 r 178;linarith only[D0,O,I,V,high.eq,d,hg,B,A];linarith only[F,high.eq,I,g,B,D,la,hg,N,J,U,K,A];linarith only[j,high.eq,Q,hg,m,A];linarith only[F,I,Q,G0,E,P,S,N,J,U,K,d,A]
   ·rcases h.ubv high with ⟨Q,R⟩|⟨Q,R,W,o⟩|⟨Q,R,W,o⟩|⟨Q,R,W,o,F0⟩|⟨Q,R,W,o,F0⟩;rcases h.vCases with D|⟨D,j,x,m,n,A0⟩;rcases h.cash67 with B|⟨B,B0⟩;clear * - Q B;omega;obtain s|s:=h.byT74 0;linarith only[I,S,Q,high.eq,E,P,F,l,uv,s,J,C,K,lm,A];linarith only[S,ie,s,high.eq,O,E,P,lm,high.w2,F,J,C,K,A];clear * - Q n;omega;obtain D|D:=h.byR74 84;linarith only[O,I,V,lm,hg,F,D];rcases h.vCases with B|⟨B,B0,I0,J0,K0,L0⟩;linarith only[F,B,D,high.eq,E,P,R,S,N,J,C,K,A];linarith only[F,high.w2,B,high.eq,E,P,I,S,N,J,C,K,B0,A];rcases h.vCases with D|⟨D,j,x,m,n,A0⟩;obtain B|B:=step53 b 0;linarith only[S,V,lm,E,B,F,R,D,N,J,C,K,high.eq,A];linarith only[P,D,F,R,B];linarith only[G0,W,high.w2,F,D,j];obtain D|D:=ubS (ubj a) (by decide) 0;linarith only[O,high.eq,lm,ie,R,ay,D];obtain B|B:=step53 k 212;linarith only[O,high.eq,B,lm,E,I,ie,A];linarith only[W,S,R,ie,g,P,high.eq,B,N,J,C,K,lm,A];obtain D|D:=ubS (ubj a) (by decide) 0;linarith only[R,ay,high.eq,O,lm,ie,D];obtain B|B:=step53 k 212;linarith only[lm,I,B,high.eq,E,O,ie,A];linarith only[high.eq,ie,lm,A,g,P,R,W,N,J,C,K,B,S]
   ·rcases se E A with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[O,lm,I,high.eq,E,P,F,S,high.w2,N,J,U,C,A]
    ·linarith only[ge8,lm,N,O,I,E,P,F,S,high.w2,high.eq,J,U,C]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[high.eq,I,f,high.w2,V,la,F,O,P,N,J,U,y,E]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[f,I,high.w2,V,high.eq,la,F,O,P,N,J,U,y,E]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[high.eq,I,high.w2,f,V,la,F,O,P,N,J,U,y,E]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end

section
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uBQl:Rules53 .a 512 ⟨5204537013636096,0,-17373441965995008,4363690714208268,4323030268789236,-8686720982997504,-840846299427828,0,2635898621782492,-23161715200,0,1741091984680704,-4101180009926755,1270110613619988,234017158117317,0,211685102269998⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨t,un,um,E,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩,B,I,S,C,o,g,Q,s,_,O0,n,j,T0,_,L0,_,_,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨A,D,P,K⟩|⟨A,D,P,K,d⟩|⟨A,D⟩|⟨A,D,P⟩|⟨A,D⟩|⟨A,D,P⟩|⟨A,D,P⟩|⟨A,D⟩
  ·rcases h.ucJ with ⟨N,J⟩|⟨N,J⟩|⟨N,J,R,l⟩|⟨N,J,R,l⟩|⟨N,J,R,l⟩|⟨N,J,R,l⟩|⟨N,J,R,l⟩
   ·linarith only[ez,A,t,ezr,B,C,Q,un,I,D,K,N]
   ·obtain V|V:=step53 k (-1)
    ·linarith only[n,t,B,Q,o,A,E,I,D,K,V]
    ·rcases h.vCases with F|⟨F,x,D0,E0,F0,G0⟩
     ·obtain O|O:=step53 r 0;linarith only[A,F,ezr,B,C,O,V,j,t,I,D,K];obtain U|U:=ubS (ubj a) (by decide) 0;linarith only[J,A,U,F,B,C,ay,ez,E,I,D,K,erz,O];obtain W|W:=step53 e 0;linarith only[V,W,A,B,C,F,O,E,I,D,K];linarith only[A,erz,W,B,C,ez,o,E,I,D,K,h.oddLimit,U]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv F
      linarith only[A,J,ez,vr,n,B,C,g,E,I,D,K,x]
   ·linarith only[Q,J,ez,A,B,C,g,R,j,un,I,D,K,ezr]
   ·linarith only[R,ez,A,E,B,C,av,g,j,Q,I,D,K,J]
   ·linarith only[R,ez,A,E,B,C,av,g,j,Q,I,D,K,J]
   ·linarith only[R,ez,A,B,C,n,g,E,I,D,K,Q,J]
   ·linarith only[R,ez,A,B,C,g,O0,erz,E,I,D,K,J]
  ·rcases h.ucJ with ⟨N,J⟩|⟨N,J⟩|⟨N,J,R,l⟩|⟨N,J,R,l⟩|⟨N,J,R,l⟩|⟨N,J,R,l⟩|⟨N,J,R,l⟩
   ·linarith only[ez,A,t,ezr,B,C,Q,un,N,D,d,K]
   ·obtain V|V:=step53 k (-1)
    ·linarith only[n,t,B,Q,o,A,E,V,D,d,K]
    ·rcases h.vCases with F|⟨F,x,D0,E0,F0,G0⟩
     ·obtain O|O:=step53 r 0;linarith only[A,F,ezr,B,C,O,V,j,t,D,d,K];obtain U|U:=ubS (ubj a) (by decide) 0;linarith only[J,A,U,F,B,C,ay,ez,E,O,D,d,erz,K];obtain W|W:=step53 e 0;linarith only[V,W,A,B,C,F,O,E,D,d,K];linarith only[A,erz,W,B,C,ez,o,E,U,D,d,h.oddLimit,K]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv F
      linarith only[A,J,ez,vr,n,B,C,g,E,D,d,x,K]
   ·linarith only[Q,J,ez,A,B,C,g,R,j,un,ezr,D,d,K]
   ·linarith only[R,ez,A,E,B,C,av,g,j,Q,J,D,d,K]
   ·linarith only[R,ez,A,E,B,C,av,g,j,Q,J,D,d,K]
   ·linarith only[R,ez,A,B,C,n,g,E,J,D,d,Q,K]
   ·linarith only[R,ez,A,B,C,g,O0,erz,E,J,D,d,K]
  ·linarith only[ez,L0,j,ezr,B,C,erz,n,E,I,S,D,A]
  ·linarith only[D,ez,L0,j,ezr,B,C,erz,n,E,S,P,A]
  ·linarith only[ez,L0,j,ezr,B,C,erz,n,E,I,S,D,A]
  ·obtain N|N:=h.byR74 63
   ·linarith only[kwz,N,o,ez,A]
   ·rcases h.neg hz with V|⟨V,M0⟩
    ·rcases h.vCases with F|⟨F,x,D0,E0,F0,G0⟩
     ·rcases h.ucJ with ⟨O,f⟩|⟨O,f⟩|⟨O,f,m,A0⟩|⟨O,f,m,A0⟩|⟨O,f,m,A0⟩|⟨O,f,m,A0⟩|⟨O,f,m,A0⟩;rcases h.uCases with U|⟨U,Q0,R0,S0,N0⟩;linarith only[O,Q,N,F,B,C,U,ez,I,S,P,A];linarith only[N,O,B,C,N0,F,ez,I,S,P,um,A];obtain U|U:=step53 k (-1);linarith only[U,Q,N,B,o,n,E,I,S,P,A];obtain W|W:=step53 r 128;linarith only[W,N,F,B,C,U,E,I,S,P,A];obtain K0|K0:=ubS (ubj a) (by decide) 0;linarith only[F,s,W,ay,B,C,f,E,I,S,P,K0,A];obtain H0|H0:=step53 k 0;obtain I0|I0:=step53 e 0;linarith only[U,I0,W,F,B,C,E,I,S,P,A];linarith only[H0,Q,o,W,I0,T0,ez,A];linarith only[F,s,N,B,C,H0,E,I,S,P,A];linarith only[ez,F,Q,f,B,C,m,E,I,S,P,s,A];linarith only[ez,Q,f,B,C,m,F,E,I,S,P,s,A];linarith only[ez,F,Q,f,B,C,m,E,I,S,P,s,A];linarith only[s,F,Q,f,B,C,m,E,I,S,P,ez,A];linarith only[s,F,Q,f,B,C,m,E,I,S,P,ez,A]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv F
      linarith only[V,E,B,C,Q,F,ez,I,S,P,A]
    ·rcases h.vCases with F|⟨F,x,D0,E0,F0,G0⟩
     ·linarith only[V,N,B,C,E,F,I,S,P,A]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv F
      obtain O|O:=h.byR74 64;linarith only[F,ve,M0,O,A];linarith only[E,O,B,C,V,F,I,S,P,A]
  ·linarith only[D,ez,kwz,B,C,kz,E,o,S,P,A]
  ·linarith only[o,ez,kwz,B,C,kz,E,I,S,D,A]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨g,W,j,N,l,R,m,n,o,s,t,x,S,rb⟩,O,D,J,E,U,P,K,F,_,_,Q,V,_,_,_,_,d,_,_,f⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨B,A⟩|⟨B,A,I⟩|⟨B,A,I⟩|⟨B,A⟩;rcases hf with C|C;linarith only[f,C,F,P,K,O,E,Q,N,D,J,A,hg];linarith only[B,C,F,K,d,O,E,Q,R,V,U,D,J,A,hg];rcases hf with C|C;linarith only[K,B,F,P,Q,O,E,C,N,D,J,I,hg];linarith only[K,A,F,Q,U,O,E,R,C,V,W,D,J,I,hg];linarith only[K,ie,F,her,gr,E,S,P,N,D,A,I,B];linarith only[hw,ie,F,her,gr,E,S,P,N,D,J,A,B]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨V,x,um,J,uv,l,uk,ur,ue,yn,ya,ay,S,rb⟩,d,C,_,D,m,f,E,B,_,_,I,n,t,_,_,_,o,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain N|N:=h.step hg
  ·specialize eqn N
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨F,W⟩|⟨F,W,U,g⟩|⟨F,W,U,g⟩|⟨F,W,U⟩
   ·rcases nu with A|A;linarith only[hk,I,E,o,A,d,D,B,l,n,m,C,F,W,lmu,hg];linarith only[E,hk,I,f,A,d,D,B,J,C,F,W,lmu,hg]
   ·rcases nu with A|A;linarith only[hk,I,E,o,A,d,D,B,l,n,m,C,hg,F,g,W];linarith only[E,hk,I,f,A,d,D,B,J,C,hg,F,g,W]
   ·rcases nu with A|A;linarith only[hk,I,E,o,F,d,D,B,l,n,m,C,hg,A,lmu,g];linarith only[E,hk,I,f,F,d,D,B,J,C,hg,A,lmu,g]
   ·rcases nu with A|A
    ·linarith only[hk,I,E,rv,A,d,D,B,l,n,J,C,V,S,lmu,U]
    ·rcases h.vCases with O|⟨O,j,D0,E0,F0,G0⟩
     ·rcases h.uCases with K|⟨K,R,H0,I0,J0⟩;rcases uca nuq with Q|⟨Q,s⟩;linarith only[E,hk,I,O,A,N,D,B,J,C,S,F,Q,U];obtain P|P:=step53 k (-1);linarith only[I,V,m,ie,t,E,hk,P];linarith only[V,O,B,hk,N,D,P,J,C,S,F,U];linarith only[uk,hk,I,R,N,D,uv,B,C,S,F,ur,K,U]
     ·have vr:=hv O
      rcases uca nuq with K|⟨K,R⟩;linarith only[E,hk,I,A,N,D,f,B,J,C,S,F,K,U];obtain Q|Q:=h.byR74 0;linarith only[vr,B,Q];linarith only[Q,ie,f,B,N,D,E,J,C,S,F,hk,U]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with A|A
   ·linarith only[hk,I,E,o,A,l,D,B,S,n,x,C,y,V,lmu,N]
   ·rcases uca nuq with O|⟨O,j⟩
    ·linarith only[E,hk,I,f,A,B,D,S,J,C,y,O,lmu,N]
    ·rcases h.bucket hg with K|⟨K,R⟩|⟨K,R⟩|⟨K,R⟩
     ·clear * - K N;omega
     ·linarith only[O,V,B,ie,hk,D,E,rv,J,C,j,R,y,N]
     ·rcases h.vCases with Q|⟨Q,s,K0,L0,M0,N0⟩
      ·obtain P|P:=step53 k (-1);linarith only[I,V,m,ie,t,E,hk,P];linarith only[O,V,Q,B,hk,y,D,P,J,C,j,R,K]
      ·have vr:=hv Q
       obtain P|P:=h.byR74 0;linarith only[vr,B,P];linarith only[O,P,ie,f,B,y,D,E,J,C,j,hk,R,K]
     ·linarith only[O,V,B,ie,R,hk,D,E,rv,J,C,j,y,S]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,un,um,J,uv,m,uk,ur,ue,yn,ya,ay,U,rb⟩,l,F,O,P,I,I0,N,B,_,_,D,s,d,_,_,_,f,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with C|⟨C,V⟩|⟨C,V⟩|⟨C,V⟩
  ·specialize one C
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨A,E,K,n⟩|⟨A,E,K⟩|⟨A,E,K⟩|⟨A,E⟩|⟨A,E,K,n⟩|⟨A,E,K⟩|⟨A,E,K,_⟩|⟨A,E⟩
   ·linarith only[hw,high.eq,d,D,I,N,f,A,hg]
   ·linarith only[I,f,D,A,d,hw,N,high.eq,hg]
   ·linarith only[m,N,s,la,B,l,J,D,hg,high.eq,F,E,K,A]
   ·linarith only[B,high.eq,m,N,D,la,l,hg,s,J,F,O,E,A]
   ·linarith only[high.eq,N,D,la,l,B,n,m,s,J,F,E,hg,A]
   ·obtain Q|Q:=h.byR74 179;rcases h.vCases with g|⟨g,t,C0,x,D0,E0⟩;obtain W|W:=h.byR74 178;linarith only[D,I,N,B,f,high.eq,d,hg,W,A];rcases h.ueM high with ⟨R,j⟩|R|⟨R,j,o,A0⟩|⟨R,j,o,A0⟩;rcases h.uCases with S|⟨S,F0,B0,G0,H0⟩;linarith only[N,S,B,C,R,g,U,W,D,F,O,K,P,A];linarith only[I,N,D,B,d,hg,Q,B0,high.eq,A];obtain S|S:=step53 k 332;linarith only[high.eq,I,N,ie,C,d,S,W,R,A];linarith only[U,high.eq,S,g,C,W,P,J,F,O,K,R,B];linarith only[J,high.eq,N,D,l,I,Q,hg,B,j,F,O,K,A];linarith only[B,high.eq,N,o,d,hg,A,I,Q];linarith only[t,high.eq,x,B,hg,Q,A];linarith only[N,D,B,C,Q,U,P,I0,J,F,O,K,A]
   ·linarith only[I,lm,B,high.eq,C,P,U,high.w2,D,J,F,E,K,A]
   ·rcases se C A with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[I,lm,B,high.eq,C,P,U,high.w2,D,J,F,O,E,A]
    ·linarith only[ge8,lm,J,I,D,C,P,B,U,high.w2,high.eq,F,O,E]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[high.eq,D,V,high.w2,f,la,B,I,P,J,F,O,y,C]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[V,D,high.w2,f,high.eq,la,B,I,P,J,F,O,y,C]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[high.eq,D,high.w2,V,f,la,B,I,P,J,F,O,y,C]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end

section
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uBQm:Rules53 .a 256 ⟨310092736,310092736,-1042110480,260527620,260527620,-521055240,-49565116,0,161061150,307358576,0,105481252,-247642728,77309352,13592337,0,12884892⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,d,um,I,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩,D,F,E,_,G0,W,Q,O,_,_,_,l,R,_,_,_,_,_,_,L0⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨A,J,B,m⟩|⟨A,J,B,m,s⟩|⟨A,J⟩|⟨A,J,B⟩|⟨A,J⟩|⟨A,J,B⟩|⟨A,J,B⟩|⟨A,J⟩
  ·linarith only[A,erz,ezr,D,l,d,F,J,m]
  ·linarith only[A,erz,ezr,D,l,d,J,s,m]
  ·linarith only[l,ezr,D,erz,d,F,E,J,A]
  ·linarith only[J,l,ezr,D,erz,d,E,B,A]
  ·linarith only[l,ezr,D,erz,d,F,E,J,A]
  ·obtain P|P:=h.byR74 31
   ·linarith only[kwz,P,G0,ez,A]
   ·rcases h.neg hz with f|⟨f,t⟩
    ·rcases h.vCases with C|⟨C,x,A0,B0,C0,D0⟩
     ·rcases h.uCases with V|⟨V,E0,J0,K0,F0⟩;rcases h.ucJ with ⟨S,K⟩|⟨S,K⟩|⟨S,K,N,g⟩|⟨S,K,N,g⟩|⟨S,K,N,g⟩|⟨S,K,N,g⟩|⟨S,K,N,g⟩;linarith only[S,Q,P,C,D,R,V,F,E,B,O,A];obtain o|o:=ubS (ubj a) (by decide) 0;obtain U|U:=step53 r 64;linarith only[U,P,C,D,L0,I,F,E,B,A];linarith only[C,O,U,ay,D,K,W,I,F,E,B,o,A];obtain U|U:=step53 k 0;obtain j|j:=step53 r 64;linarith only[P,j,D,kz,C,I,F,E,B,A];obtain n|n:=step53 e 0;linarith only[Q,n,j,C,D,R,I,F,E,B,A];linarith only[U,Q,G0,j,n,R,ez,A];linarith only[C,ez,P,W,D,U,I,F,E,B,A];linarith only[C,Q,K,D,R,N,I,F,E,B,O,A];linarith only[Q,K,D,R,N,C,I,F,E,B,O,A];linarith only[C,Q,K,D,R,N,I,F,E,B,O,A];linarith only[O,C,Q,K,D,R,N,I,F,E,B,A];linarith only[O,C,Q,K,D,R,N,I,F,E,B,A];linarith only[O,P,E0,D,F0,C,F,E,B,um,A]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv C
      linarith only[f,I,W,D,R,Q,C,ez,F,E,B,A]
    ·rcases h.vCases with C|⟨C,x,A0,B0,C0,D0⟩
     ·linarith only[f,P,D,W,I,C,F,E,B,A]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv C
      obtain V|V:=h.byR74 32;linarith only[C,ve,t,V,A];linarith only[I,V,W,D,f,C,F,E,B,A]
  ·linarith only[J,ez,kwz,D,W,kz,I,O,E,B,A]
  ·linarith only[O,ez,kwz,D,W,kz,I,F,E,J,A]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨d,R,f,N,g,S,j,l,m,n,o,s,U,t⟩,O,D,I,_,_,P,J,E,_,_,Q,V,K,_,_,_,_,_,_,W⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨B,A⟩|⟨B,A,F⟩|⟨B,A,F⟩|⟨B,A⟩;rcases hf with C|C;linarith only[W,C,E,P,J,O,K,Q,N,D,I,A,hg];linarith only[B,C,E,J,O,K,Q,S,V,R,D,I,A,hg];rcases hf with C|C;linarith only[J,B,E,P,Q,O,K,C,N,D,I,F,hg];linarith only[J,A,E,Q,O,K,S,C,V,R,D,I,F,hg];linarith only[J,ie,E,her,gr,K,U,P,N,D,A,F,B];linarith only[hw,ie,E,her,gr,U,P,N,D,I,A,B]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨n,l,um,I,uv,g,uk,ur,ue,yn,ya,ay,S,rb⟩,V,B,_,_,_,W,D,C,_,_,O,j,E,_,_,_,_,_,o,s⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain K|K:=h.step hg
  ·specialize eqn K
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨F,P⟩|⟨F,P,U,d⟩|⟨F,P,U,d⟩|⟨F,P,U⟩
   ·rcases nu with A|A;linarith only[hk,O,D,A,V,E,C,g,j,l,B,F,P,lmu,hg];linarith only[D,hk,O,W,A,V,E,C,I,B,F,P,lmu,hg]
   ·rcases nu with A|A;linarith only[hk,O,D,A,V,E,C,g,j,l,B,hg,F,d,P];linarith only[D,hk,O,W,A,V,E,C,I,B,hg,F,d,P]
   ·rcases nu with A|A;linarith only[hk,O,D,F,V,E,C,g,j,l,B,hg,A,lmu,d];linarith only[D,hk,O,W,F,V,E,C,I,B,hg,A,lmu,d]
   ·rcases nu with A|A
    ·linarith only[hk,O,D,rv,A,V,E,C,g,j,I,B,S,lmu,U]
    ·rcases uca nuq with N|⟨N,f⟩
     ·linarith only[D,hk,O,W,A,K,E,C,I,B,S,F,N,U]
     ·rcases h.vCases with J|⟨J,Q,t,x,A0,B0⟩
      ·linarith only[n,J,hk,K,s,o,I,B,S,F,U]
      ·have vr:=hv J
       obtain R|R:=h.byR74 0;linarith only[vr,C,R];linarith only[R,ie,W,C,K,E,D,I,B,S,F,hk,U]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with A|A
   ·linarith only[hk,O,D,rv,A,g,E,C,S,j,l,B,y,lmu,K]
   ·rcases uca nuq with N|⟨N,f⟩
    ·linarith only[D,hk,O,W,A,C,E,S,I,B,y,N,lmu,K]
    ·rcases h.bucket hg with J|⟨J,Q⟩|⟨J,Q⟩|⟨J,Q⟩
     ·clear * - J K;omega
     ·linarith only[N,C,hk,E,D,rv,I,B,f,Q,y,K]
     ·rcases h.vCases with R|⟨R,C0,D0,E0,F0,G0⟩
      ·linarith only[N,n,R,hk,y,s,o,I,B,f,Q,J]
      ·have vr:=hv R
       obtain m|m:=h.byR74 0;linarith only[vr,C,m];linarith only[N,m,ie,W,C,y,E,D,I,B,f,hk,Q,J]
     ·linarith only[N,C,Q,hk,E,D,rv,I,B,f,y,S]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,un,um,S,uv,l,uk,ur,ue,yn,ya,ay,Q,rb⟩,o,I,W,_,d,s,V,J,_,_,N,B0,U,_,_,_,t,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with E|⟨E,x⟩|⟨E,x⟩|⟨E,x⟩
  ·specialize one E
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨A,F,K,E0⟩|⟨A,F,K⟩|⟨A,F,K⟩|⟨A,F⟩|⟨A,F,K,E0⟩|⟨A,F,K⟩|⟨A,F,K,_⟩|⟨A,F⟩
   ·linarith only[hw,high.eq,U,N,d,V,t,A,hg]
   ·linarith only[d,t,N,A,U,hw,V,high.eq,hg]
   ·linarith only[l,V,B0,la,J,o,U,N,hg,high.eq,I,F,K,A]
   ·linarith only[J,high.eq,l,V,N,o,U,hg,B0,un,I,W,F,A]
   ·linarith only[U,high.eq,V,N,o,J,E0,l,B0,un,I,F,hg,A]
   ·obtain R|R:=step53 r 180;rcases h.vCases with B|⟨B,P,m,f,g,n⟩;obtain C|C:=step53 r 178;linarith only[U,d,N,t,high.eq,V,hg,C,A];obtain D|D:=step53 k 165;linarith only[d,N,D,U,C,V,A];obtain j|j:=step53 i 0;linarith only[J,high.eq,t,j,o,U,B,la,hg,S,I,W,K,A];linarith only[Q,j,D,J,E,C,B,S,I,W,K,A];linarith only[P,high.eq,R,hg,f,A];rcases h.vCases with B|⟨B,P,m,f,g,n⟩;linarith only[J,R,E,U,B,Q,S,I,W,K,V,A];linarith only[J,high.eq,s,R,E,B,Q,S,I,W,K,P,A]
   ·rcases h.ubv high with ⟨R,O⟩|⟨R,O,A0,D0⟩|⟨R,O,A0,D0⟩|⟨R,O,A0,D0,G0⟩|⟨R,O,A0,D0,G0⟩;rcases h.vCases with B|⟨B,P,m,f,g,n⟩;rcases h.cash67 with C|⟨C,J0⟩;clear * - R C;omega;obtain D|D:=h.byT74 0;linarith only[N,Q,R,high.eq,E,J,l,uv,D,I,F,K,lm,A];linarith only[Q,high.eq,D,B,J,E,lm,high.w2,I,F,K,A];clear * - R g;omega;rcases h.vCases with B|⟨B,P,m,f,g,n⟩;obtain C|C:=h.byR74 84;linarith only[d,N,t,lm,hg,J,C];obtain D|D:=step53 r 170;linarith only[t,D,high.eq,O,hg,C];obtain j|j:=step53 e 0;linarith only[j,s,D,high.eq,E,O,Q,ie,S,I,F,K,A];linarith only[j,B,A0,C,high.eq,E,Q,S,I,F,K,A];obtain C|C:=h.byR74 85;linarith only[B,N,P,high.eq,hg,high.w2,C,J];linarith only[ie,J,high.eq,E,s,Q,C,S,I,F,K,P,A];rcases h.vCases with B|⟨B,P,m,f,g,n⟩;obtain C|C:=step53 i 0;obtain D|D:=step53 k 213;linarith only[B,lm,E,C,O,D,high.eq,A];linarith only[s,high.eq,t,D,o,B,J,S,I,F,K,Q,A];linarith only[C,J,O,B];linarith only[s,A0,high.w2,J,B,P];rcases h.vCases with B|⟨B,P,m,f,g,n⟩;obtain C|C:=ubS (ubj a) (by decide) 0;linarith only[d,high.eq,lm,ie,O,ay,C];obtain D|D:=step53 k 212;linarith only[d,high.eq,D,lm,E,N,ie,A];linarith only[ya,Q,C,O,lm,o,high.eq,D,S,I,F,K,B,A];linarith only[B,O,high.w2,ie,P];rcases h.vCases with B|⟨B,P,m,f,g,n⟩;obtain C|C:=ubS (ubj a) (by decide) 0;linarith only[O,ay,high.eq,d,lm,ie,C];obtain D|D:=step53 k 212;linarith only[lm,N,D,high.eq,E,d,ie,A];linarith only[high.eq,ie,lm,A,o,O,B,S,I,F,K,D,Q];linarith only[O,B,high.w2,ie,P]
   ·rcases se E A with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[s,N,J,E,high.w5,Q,high.w2,S,I,W,F,A]
    ·linarith only[ge8,N,S,s,E,J,Q,high.w2,high.w5,I,W,F]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[l,high.eq,N,x,high.w2,U,J,V,B0,un,I,W,y,E]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[l,x,N,high.w2,high.eq,U,J,V,B0,un,I,W,y,E]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[l,high.eq,N,high.w2,x,U,J,V,B0,un,I,W,y,E]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end

section
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uBSY:Rules53 .a 128 ⟨102912,102912,-343808,85952,85952,-171904,-16960,0,52475,343808,0,34496,-81754,25188,4696,0,4198⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,d,um,I,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩,D,F,E,_,G0,P,Q,V,_,_,_,l,R,_,_,_,_,_,_,L0⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨A,J,B,m⟩|⟨A,J,B,m,s⟩|⟨A,J⟩|⟨A,J,B⟩|⟨A,J⟩|⟨A,J,B⟩|⟨A,J,B⟩|⟨A,J⟩
  ·linarith only[A,erz,ezr,D,l,d,F,J,m]
  ·linarith only[A,erz,ezr,D,l,d,J,s,m]
  ·linarith only[l,ezr,D,erz,d,F,E,J,A]
  ·linarith only[J,l,ezr,D,erz,d,E,B,A]
  ·linarith only[l,ezr,D,erz,d,F,E,J,A]
  ·obtain O|O:=h.byR74 15
   ·linarith only[kwz,O,G0,ez,A]
   ·rcases h.neg hz with f|⟨f,t⟩
    ·rcases h.vCases with C|⟨C,x,A0,B0,C0,D0⟩
     ·rcases h.uCases with W|⟨W,E0,J0,K0,F0⟩;rcases h.ucJ with ⟨S,K⟩|⟨S,K⟩|⟨S,K,N,g⟩|⟨S,K,N,g⟩|⟨S,K,N,g⟩|⟨S,K,N,g⟩|⟨S,K,N,g⟩;linarith only[S,Q,O,C,D,R,W,F,E,B,V,A];obtain o|o:=ubS (ubj a) (by decide) 0;obtain U|U:=step53 r 32;linarith only[U,O,C,D,L0,I,F,E,B,A];linarith only[C,V,U,ay,D,K,P,I,F,E,B,o,A];obtain U|U:=step53 k 0;obtain j|j:=step53 r 32;linarith only[O,j,D,kz,C,I,F,E,B,A];obtain n|n:=step53 e 0;linarith only[Q,n,j,C,D,R,I,F,E,B,A];linarith only[U,Q,G0,j,n,R,ez,A];linarith only[C,ez,O,P,D,U,I,F,E,B,A];linarith only[ez,P,Q,K,D,R,N,C,I,F,E,B,A];linarith only[Q,K,D,R,N,V,I,F,E,B,C,A];linarith only[ez,P,Q,K,D,R,N,C,I,F,E,B,A];linarith only[V,C,Q,K,D,R,N,I,F,E,B,A];linarith only[V,C,Q,K,D,R,N,I,F,E,B,A];linarith only[V,O,E0,D,F0,C,F,E,B,um,A]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv C
      linarith only[f,I,P,D,R,Q,C,ez,F,E,B,A]
    ·rcases h.vCases with C|⟨C,x,A0,B0,C0,D0⟩
     ·linarith only[f,O,D,P,I,C,F,E,B,A]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv C
      obtain W|W:=h.byR74 16;linarith only[C,ve,t,W,A];linarith only[I,W,P,D,f,C,F,E,B,A]
  ·linarith only[J,ez,kwz,D,P,kz,I,V,E,B,A]
  ·linarith only[V,ez,kwz,D,P,kz,I,F,E,J,A]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨g,S,j,E,l,U,m,n,o,s,t,x,P,rb⟩,I,D,J,_,_,K,N,V,_,Q,R,W,O,_,_,_,d,_,_,f⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨B,A⟩|⟨B,A,F⟩|⟨B,A,F⟩|⟨B,A⟩;rcases hf with C|C;linarith only[f,C,ie,K,N,I,O,R,E,D,J,A,hg];linarith only[B,C,ie,N,d,I,O,Q,K,E,D,J,A,hg];rcases hf with C|C;linarith only[N,B,ie,K,R,I,O,C,E,D,J,F,hg];linarith only[N,A,ie,Q,I,O,U,C,W,S,D,J,F,hg];linarith only[N,ie,her,gr,O,P,K,I,E,D,A,F,B];linarith only[hw,ie,V,her,gr,P,K,E,D,J,A,B]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨S,m,n,B,o,s,t,x,ue,yn,ya,ay,U,rb⟩,R,C,_,_,_,D,E,_,_,W,d,_,F,_,l,_,f,_,_,g⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain J|J:=h.step hg
  ·specialize eqn J
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨I,K⟩|⟨I,K,V,N⟩|⟨I,K,V,N⟩|⟨I,K,V⟩;rcases nu with A|A;linarith only[hk,W,E,f,A,R,F,ie,D,B,C,I,K,lmu,hg];linarith only[E,hk,d,D,A,R,F,ie,B,C,I,K,lmu,hg];rcases nu with A|A;linarith only[hk,W,E,f,A,R,F,ie,D,B,C,hg,I,N,K];linarith only[E,hk,d,D,A,R,F,ie,B,C,hg,I,N,K];rcases nu with A|A;linarith only[hk,W,E,f,I,R,F,ie,D,B,C,hg,A,lmu,N];linarith only[E,hk,d,D,I,R,F,ie,B,C,hg,A,lmu,N];linarith only[g,hk,F,S,ie,J,D,E,B,C,U,I,V]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with A|A;linarith only[hk,W,E,f,A,D,F,ie,U,B,C,y,l,lmu,J];rcases uca nuq with O|⟨O,j⟩;linarith only[E,hk,d,D,A,ie,F,U,B,C,y,O,lmu,J];rcases h.bucket hg with P|⟨P,Q⟩|⟨P,Q⟩|⟨P,Q⟩;clear * - P J;omega;linarith only[O,F,S,ie,A,g,E,hk,B,C,D,Q,y,J];linarith only[O,F,S,ie,A,y,g,E,hk,B,C,D,Q,P];linarith only[O,F,S,ie,Q,A,g,E,hk,B,C,D,y,U]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,x,um,J,uv,m,uk,ur,ue,yn,ya,ay,U,rb⟩,d,D,V,_,f,N,Q,B0,_,R,E0,C0,S,_,_,_,g,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with F|⟨F,j⟩|⟨F,j⟩|⟨F,j⟩
  ·specialize one F
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨A,B,E,D0⟩|⟨A,B,E⟩|⟨A,B,E⟩|⟨A,B⟩|⟨A,B,E,D0⟩|⟨A,B,E⟩|⟨A,B,E,_⟩|⟨A,B⟩
   ·linarith only[hw,high.eq,S,E0,f,Q,g,A,hg]
   ·linarith only[f,g,E0,A,S,hw,Q,high.eq,hg]
   ·linarith only[hw,m,x,C0,ie,Q,d,S,f,hg,high.eq,D,B,E,A]
   ·linarith only[ie,high.eq,Q,R,d,S,m,hg,C0,x,D,V,B,A]
   ·linarith only[S,high.eq,Q,R,d,ie,D0,m,C0,x,D,B,hg,A]
   ·obtain O|O:=step53 r 89;linarith only[f,Q,O,g,high.eq,d,S,hg,ie,J,D,V,E,A];rcases h.vCases with C|⟨C,W,n,o,l,s⟩;obtain I|I:=step53 k 83;obtain P|P:=step53 e 0;linarith only[P,S,ie,O,f,I,Q,A];linarith only[P,C,F,S,U,O,Q,J,D,V,E,A];linarith only[R,N,O,I,F,C,U,J,D,V,E,A];linarith only[ie,high.eq,N,Q,W,d,C,S,hg,J,D,V,E,A]
   ·rcases h.ubv high with ⟨O,K⟩|⟨O,K,t,A0⟩|⟨O,K,t,A0⟩|⟨O,K,t,A0,H0⟩|⟨O,K,t,A0,H0⟩;rcases h.vCases with C|⟨C,W,n,o,l,s⟩;obtain I|I:=h.byT74 0;linarith only[uv,R,high.eq,F,ie,U,lm,I,m,D,B,E,O,A];linarith only[R,high.w2,lm,F,ie,U,high.eq,I,N,D,B,E,A];clear * - O l;omega;obtain C|C:=h.byR74 42;linarith only[m,E0,K,lm,d,hg,B0,C0,x,D,B,E,C,A];rcases h.vCases with I|⟨I,I0,K0,L0,M0,N0⟩;linarith only[high.eq,I,R,N,F,K,U,J,D,B,E,C,A];linarith only[high.eq,high.w2,I,N,F,ie,U,J,D,B,E,I0,A];rcases h.vCases with C|⟨C,W,n,o,l,s⟩;linarith only[U,g,lm,F,N,K,C,J,D,B,E,high.eq,A];linarith only[N,t,high.w2,B0,C,W];rcases h.vCases with C|⟨C,W,n,o,l,s⟩;obtain I|I:=ubS (ubj a) (by decide) 0;linarith only[f,high.eq,lm,K,I,ay,ie];obtain P|P:=step53 k 106;linarith only[B0,U,ya,lm,P,F,I,high.eq,J,D,B,E,ie,A];linarith only[R,hg,K,C,N,d,high.eq,P,J,D,B,E,A];linarith only[C,high.w2,K,ie,W];rcases h.vCases with C|⟨C,W,n,o,l,s⟩;obtain I|I:=ubS (ubj a) (by decide) 0;linarith only[f,K,ay,high.eq,lm,ie,I];obtain P|P:=step53 k 106;linarith only[B0,P,lm,high.eq,F,U,ya,I,J,D,B,E,ie,A];linarith only[P,high.eq,ie,K,A,d,C,J,D,B,E,N,hg];linarith only[K,C,high.w2,ie,W]
   ·rcases se F A with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[N,lm,high.eq,ie,F,R,U,high.w2,J,D,V,B,A]
    ·linarith only[ge8,high.eq,lm,N,ie,F,R,U,high.w2,J,D,V,B]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[N,high.eq,R,j,g,lm,S,ie,Q,J,D,V,y,F]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[N,j,R,g,lm,high.eq,S,ie,Q,J,D,V,y,F]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[N,high.eq,R,g,j,lm,S,ie,Q,J,D,V,y,F]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end

section
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uBSZ:Rules53 .a 128 ⟨51456,51456,-172544,43136,43136,-86272,-8320,0,26975,121088,0,17408,-40978,12948,2152,0,2158⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,d,um,I,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩,D,F,E,_,G0,P,Q,V,_,_,_,l,R,_,_,_,_,_,_,L0⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨A,J,B,m⟩|⟨A,J,B,m,s⟩|⟨A,J⟩|⟨A,J,B⟩|⟨A,J⟩|⟨A,J,B⟩|⟨A,J,B⟩|⟨A,J⟩
  ·linarith only[A,erz,ezr,D,l,d,F,J,m]
  ·linarith only[A,erz,ezr,D,l,d,J,s,m]
  ·linarith only[l,ezr,D,erz,d,F,E,J,A]
  ·linarith only[J,l,ezr,D,erz,d,E,B,A]
  ·linarith only[l,ezr,D,erz,d,F,E,J,A]
  ·obtain O|O:=h.byR74 15
   ·linarith only[kwz,O,G0,ez,A]
   ·rcases h.neg hz with f|⟨f,t⟩
    ·rcases h.vCases with C|⟨C,x,A0,B0,C0,D0⟩
     ·rcases h.uCases with W|⟨W,E0,J0,K0,F0⟩;rcases h.ucJ with ⟨S,K⟩|⟨S,K⟩|⟨S,K,N,g⟩|⟨S,K,N,g⟩|⟨S,K,N,g⟩|⟨S,K,N,g⟩|⟨S,K,N,g⟩;linarith only[S,Q,O,C,D,R,W,F,E,B,V,A];obtain o|o:=ubS (ubj a) (by decide) 0;obtain U|U:=step53 r 32;linarith only[U,O,C,D,L0,I,F,E,B,A];linarith only[C,V,U,ay,D,K,P,I,F,E,B,o,A];obtain U|U:=step53 k 0;obtain j|j:=step53 r 32;linarith only[O,j,D,kz,C,I,F,E,B,A];obtain n|n:=step53 e 0;linarith only[Q,n,j,C,D,R,I,F,E,B,A];linarith only[U,Q,G0,j,n,R,ez,A];linarith only[C,ez,O,P,D,U,I,F,E,B,A];linarith only[ez,P,Q,K,D,R,N,C,I,F,E,B,A];linarith only[Q,K,D,R,N,V,I,F,E,B,C,A];linarith only[ez,P,Q,K,D,R,N,C,I,F,E,B,A];linarith only[V,C,Q,K,D,R,N,I,F,E,B,A];linarith only[V,C,Q,K,D,R,N,I,F,E,B,A];linarith only[V,O,E0,D,F0,C,F,E,B,um,A]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv C
      linarith only[f,I,P,D,R,Q,C,ez,F,E,B,A]
    ·rcases h.vCases with C|⟨C,x,A0,B0,C0,D0⟩
     ·linarith only[f,O,D,P,I,C,F,E,B,A]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv C
      obtain W|W:=h.byR74 16;linarith only[C,ve,t,W,A];linarith only[I,W,P,D,f,C,F,E,B,A]
  ·linarith only[J,ez,kwz,D,P,kz,I,V,E,B,A]
  ·linarith only[V,ez,kwz,D,P,kz,I,F,E,J,A]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨f,P,g,K,j,Q,l,m,n,o,s,t,R,x⟩,N,D,F,_,_,O,I,S,_,U,V,W,J,_,_,_,_,_,_,d⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨B,A⟩|⟨B,A,E⟩|⟨B,A,E⟩|⟨B,A⟩;rcases hf with C|C;linarith only[d,C,ie,O,I,N,J,V,K,D,F,A,hg];linarith only[B,C,ie,I,N,J,U,Q,W,P,D,F,A,hg];rcases hf with C|C;linarith only[I,B,ie,O,V,N,J,C,K,D,F,E,hg];linarith only[I,A,ie,U,N,J,Q,C,W,P,D,F,E,hg];linarith only[I,ie,S,her,gr,J,R,O,K,D,A,E,B];linarith only[hw,ie,S,her,gr,R,O,K,D,F,A,B]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨S,U,n,I,o,V,s,t,x,yn,ya,ay,W,rb⟩,R,B,_,_,_,F,C,_,_,l,g,j,D,_,m,_,_,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain J|J:=h.step hg
  ·specialize eqn J
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨E,K⟩|⟨E,K,d,N⟩|⟨E,K,d,N⟩|⟨E,K,d⟩;rcases nu with A|A;linarith only[hk,l,C,A,R,D,ie,V,j,U,B,E,K,lmu,hg];linarith only[C,hk,g,F,A,R,D,ie,I,B,E,K,lmu,hg];rcases nu with A|A;linarith only[hk,l,C,A,R,D,ie,V,j,U,B,hg,E,N,K];linarith only[C,hk,g,F,A,R,D,ie,I,B,hg,E,N,K];rcases nu with A|A;linarith only[hk,l,C,E,R,D,ie,V,j,U,B,hg,A,lmu,N];linarith only[C,hk,g,F,E,R,D,ie,I,B,hg,A,lmu,N];linarith only[rv,hk,D,S,ie,J,F,C,I,B,W,E,d]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with A|A;linarith only[hk,S,C,F,A,V,D,ie,W,j,U,B,y,m,lmu,J];rcases uca nuq with O|⟨O,f⟩;linarith only[C,hk,g,F,A,ie,D,W,I,B,y,O,lmu,J];rcases h.bucket hg with P|⟨P,Q⟩|⟨P,Q⟩|⟨P,Q⟩;clear * - P J;omega;linarith only[O,S,hk,ie,D,rv,C,F,I,B,f,Q,y,J];linarith only[O,S,hk,ie,D,y,rv,C,F,I,B,f,Q,P];linarith only[O,S,hk,ie,Q,D,rv,C,F,I,B,f,y,W]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,g,um,K,uv,W,uk,ur,ue,yn,ya,ay,R,rb⟩,f,D,U,_,A0,V,P,n,_,N,E0,j,Q,_,_,_,C0,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with I|⟨I,l⟩|⟨I,l⟩|⟨I,l⟩
  ·specialize one I
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨A,C,E,D0⟩|⟨A,C,E⟩|⟨A,C,E⟩|⟨A,C⟩|⟨A,C,E,D0⟩|⟨A,C,E⟩|⟨A,C,E,_⟩|⟨A,C⟩
   ·linarith only[hw,high.eq,Q,E0,A0,P,C0,A,hg]
   ·linarith only[A0,C0,E0,A,Q,hw,P,high.eq,hg]
   ·linarith only[hw,W,g,j,ie,P,f,Q,A0,hg,high.eq,D,C,E,A]
   ·linarith only[ie,high.eq,P,N,f,Q,W,hg,j,g,D,U,C,A]
   ·linarith only[Q,high.eq,P,N,f,ie,D0,W,j,g,D,C,hg,A]
   ·obtain O|O:=step53 r 89;linarith only[n,P,O,C0,high.eq,f,Q,hg,ie,K,D,U,E,A];rcases h.vCases with B|⟨B,S,o,s,m,t⟩;linarith only[N,O,P,I,Q,B,R,K,D,U,E,A];linarith only[ie,high.eq,V,P,S,f,B,Q,hg,K,D,U,E,A]
   ·rcases h.ubv high with ⟨O,J⟩|⟨O,J,x,B0⟩|⟨O,J,x,B0⟩|⟨O,J,x,B0,H0⟩|⟨O,J,x,B0,H0⟩;rcases h.vCases with B|⟨B,S,o,s,m,t⟩;obtain F|F:=h.byT74 0;linarith only[uv,N,high.eq,I,ie,R,lm,F,W,D,C,E,O,A];linarith only[N,high.w2,lm,I,R,high.eq,F,B,D,C,E,A];clear * - O m;omega;obtain B|B:=h.byR74 42;linarith only[W,E0,J,lm,f,hg,n,j,g,D,C,E,B,A];rcases h.vCases with F|⟨F,I0,K0,L0,M0,N0⟩;linarith only[high.eq,F,N,V,I,J,R,K,D,C,E,B,A];linarith only[high.eq,high.w2,F,V,I,ie,R,K,D,C,E,I0,A];rcases h.vCases with B|⟨B,S,o,s,m,t⟩;obtain F|F:=h.byR74 42;linarith only[hg,lm,B,n,J,C0,F];linarith only[high.eq,F,V,I,R,J,B,K,D,C,E,lm,A];linarith only[V,x,high.w2,n,B,S];rcases h.vCases with B|⟨B,S,o,s,m,t⟩;obtain F|F:=ubS (ubj a) (by decide) 0;linarith only[A0,high.eq,lm,J,F,ay,ie];obtain d|d:=step53 k 106;linarith only[n,R,ya,lm,d,I,F,high.eq,K,D,C,E,ie,A];linarith only[N,hg,J,B,V,f,high.eq,d,K,D,C,E,A];linarith only[B,high.w2,J,ie,S];rcases h.vCases with B|⟨B,S,o,s,m,t⟩;obtain F|F:=ubS (ubj a) (by decide) 0;linarith only[A0,J,ay,high.eq,lm,ie,F];obtain d|d:=step53 k 106;linarith only[n,d,lm,high.eq,I,R,ya,F,K,D,C,E,ie,A];linarith only[d,high.eq,ie,J,A,f,B,K,D,C,E,V,hg];linarith only[J,B,high.w2,ie,S]
   ·rcases se I A with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[V,lm,high.eq,ie,I,N,R,high.w2,K,D,U,C,A]
    ·linarith only[ge8,high.eq,lm,V,ie,I,N,R,high.w2,K,D,U,C]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[W,high.eq,N,l,high.w2,Q,ie,P,j,g,D,U,y,I]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[W,l,N,high.w2,high.eq,Q,ie,P,j,g,D,U,y,I]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[W,high.eq,N,high.w2,l,Q,ie,P,j,g,D,U,y,I]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end

section
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uBQh:EvenRules53 32 ⟨136,136,-248,65,59,-124,-71,12,18,112,0,-18,0,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨s,t,x,D,y,z,uk,ur,ue,L,ya,F,cm,rb⟩,B,_,_,_,m,R,S,K,_,n,o,_,U,_,_,_,_,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with C|C|C
  ·rcases h.vCases with I|⟨I,V,W,P,d,f⟩
   ·rcases h.uCases with N|⟨N,Q,g,j,l⟩;rcases h.ucJ with ⟨J,A⟩|⟨J,A⟩|⟨J,A,E,M⟩|⟨J,A,E,M⟩|⟨J,A,E,M⟩|⟨J,A,E,M⟩|⟨J,A,E,M⟩;linarith only[N,C,az,erz,F,B,L,J];obtain O|O:=step53 r 0;linarith only[C,D,erz,B,n,O,m,L];linarith only[A,C,B,F,R,D,erz,O];linarith only[F,E,K,az,B,I,ez,D,erz,A];linarith only[E,K,az,I,B,F,ez,D,erz,A];linarith only[E,K,az,I,B,F,ez,D,erz,A];linarith only[E,ez,C,B,I,F,K,D,az,A];linarith only[E,ez,C,F,B,I,az,K,D,A];linarith only[F,S,ezr,erz,Q,B,U,az,N,K]
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv I
    linarith only[C,o,ez,vr,B,R,D,L,P]
  ·linarith only[az,L,B,erz,F,D,C]
  ·linarith only[K,S,B,U,kz,D,L,C]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨V,W,um,J,d,f,uk,ur,ue,C,ya,g,cm,rb⟩,B,_,_,_,_,F,O,I,_,_,N,U,P,_,_,_,_,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain M|M:=step53 k 2;rcases h.vCases with K|⟨K,j,R,Q,l,m⟩;linarith only[K,V,hw,ie,B,P,O,F,J,C];obtain D|D:=ubV hb0 (by decide) 0;obtain E|E:=step53 k 1;linarith only[ie,E,I,R,Q,B,F,J,C];obtain A|A:=h.byR74 0;linarith only[D,E,I,N,A,B,F,J,C];linarith only[I,M,A,ie,Q,B,F,J,C];linarith only[K,N,hw,D,M];obtain K|K:=h.byR74 0;obtain D|D:=ubV hb0 (by decide) 0;linarith only[D,K,I,N,M,B,F,J,C];linarith only[K,hw,F,D,B,U,I,N,d,C];obtain D|D:=step53 k 3;rcases h.vCases with E|⟨E,n,o,S,s,t⟩;linarith only[O,E,hw,I,M,B,P,F,J,C];obtain A|A:=ubV hb0 (by decide) 0;linarith only[M,A,N,I,S,B,F,J,C];linarith only[N,hw,A,D,E];obtain E|E:=h.byR74 1;obtain A|A:=ubV hb0 (by decide) 0;linarith only[A,E,I,N,D,B,F,J,C];linarith only[U,E,hw,I,A,B,f,ie,g,F,W];obtain A|A:=step53 k 4;rcases h.vCases with L|⟨L,x,y,z,A0,B0⟩;linarith only[O,L,hw,I,D,B,P,F,J,C];linarith only[E,I,O,ie,A,B,P,L,J,C];obtain L|L:=h.byR74 2;linarith only[L,A,F,I,hw,B,ie,J,C];linarith only[O,hw,F,I,L,B,P,ie,J,C]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,t,um,M,uv,g,uk,ur,ue,S,ya,J,F,rb⟩,D0,_,_,_,m,N,n,P,_,W,o,d,s,_,_,_,E0,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases h.vCases with D|⟨D,y,K0,L0,M0,N0⟩
  ·obtain E|E:=ubV hb0 (by decide) 2
   ·linarith only[g,high.eq,o,E,D0,s,P,n,d,t,S,hg]
   ·rcases h.bucket hg with B|⟨B,V⟩|⟨B,V⟩|⟨B,V⟩
    ·rcases h.uCases with U|⟨U,A0,F0,O0,P0⟩
     ·rcases high.step66 (0) N W d with L|L|L
      ·rcases h.ubv high.toHigh53 with ⟨K,I⟩|⟨K,I,Q,f⟩|⟨K,I,Q,f⟩|⟨K,I,Q,f,B0⟩|⟨K,I,Q,f,B0⟩;obtain A|A:=h.byT74 0;linarith only[U,K,A];rcases h.cash67 with C|⟨C,x⟩;linarith only[t,A,C];obtain O|O:=step53 k 26;linarith only[O,J,lm,P,high.eq,B,ie,F,A,S,E];linarith only[F,N,ie,D,J,high.eq,B,A,S,lm,O];obtain A|A:=h.byR74 10;linarith only[g,lm,I,A,P,D0,high.eq,hg,d,t,S,E];linarith only[high.eq,D,J,N,B,A,F,M,I,E];obtain A|A:=h.byR74 10;linarith only[lm,P,I,D,hg,E0,A];rcases h.ueM high.toHigh53 with ⟨C,x⟩|C|⟨C,x,G0,H0⟩|⟨C,x,G0,H0⟩;clear * - K C;omega;linarith only[high.eq,A,I,B,N,D,Q,C];linarith only[x,F,high.eq,I,B,J,G0,D,M,N,E];obtain O|O:=step53 a 2;linarith only[high.eq,F,A,I,B,O,N,J,M,D,E];obtain R|R:=step53 p 53;obtain j|j:=step53 e 0;linarith only[I,N,D,j];linarith only[H0,high.eq,J,R,B,D,A,lm,j,M,F,E];obtain j|j:=step53 e 0;linarith only[I,D,N,j];linarith only[F,high.eq,A,J,B,D,high.w5,N,M,j,E];obtain A|A:=ubS (ubj a) (by decide) 0;linarith only[m,lm,high.eq,J,ie,I,A];obtain C|C:=step53 k 26;linarith only[P,lm,high.eq,F,ie,B,C,A,M,J,E];linarith only[C,J,high.eq,K,I,B,L,A,W,M,D,F];obtain A|A:=ubS (ubj a) (by decide) 0;linarith only[I,m,J,high.eq,ie,lm,A];obtain C|C:=step53 k 26;linarith only[J,C,P,F,high.eq,B,A,lm,M,ie,E];linarith only[C,L,D,high.eq,B,A,I,K,F,M,W,J]
      ·rcases h.ubv high.toHigh53 with ⟨K,I⟩|⟨K,I,Q,f⟩|⟨K,I,Q,f⟩|⟨K,I,Q,f,B0⟩|⟨K,I,Q,f,B0⟩;obtain A|A:=h.byT74 0;linarith only[A,U,K];rcases h.cash67 with C|⟨C,x⟩;linarith only[t,A,C];obtain O|O:=h.byR74 10;linarith only[D0,high.w2,m,A,O,P,S,E];linarith only[O,A,L,high.eq,B,ie,N,F,S,E];obtain A|A:=h.byR74 10;linarith only[g,lm,I,L,A,B,high.eq,F,d,t,S,E];linarith only[high.eq,W,g,L,N,B,A,F,d,t,S,E];obtain A|A:=h.byR74 10;linarith only[hg,lm,A,D,I,P,E0];linarith only[high.eq,A,Q,L,I,B,high.w2,N];linarith only[m,lm,high.eq,L,ie,I];linarith only[m,L,high.eq,ie,I,lm]
      ·rcases h.ueM high.toHigh53 with ⟨K,I⟩|K|⟨K,I,Q,f⟩|⟨K,I,Q,f⟩;obtain A|A:=ubS (ubj a) (by decide) 1;linarith only[A,L,J];obtain C|C:=h.byT74 0;linarith only[K,U,C];linarith only[C,high.w5,A,D,B,ie,L,W,F,high.eq,E];clear * - L K;omega;linarith only[D,F,L,W,ie,B,high.eq,J,M,Q,E];rcases h.ubv high.toHigh53 with ⟨A,l⟩|⟨A,l,z,C0⟩|⟨A,l,z,C0⟩|⟨A,l,z,C0,I0⟩|⟨A,l,z,C0,I0⟩;clear * - A K;omega;linarith only[D,J,L,high.eq,l,B,z,N,M,F,E];linarith only[D,high.w5,J,l,B,N,F,L,M,high.eq,E];obtain C|C:=ubS (ubj a) (by decide) 1;linarith only[L,C,J];obtain O|O:=h.byR74 11;linarith only[F,L,D,C,O,B,lm,high.w5,M,ie,E];rcases high.step66 (1) N W d with R|R|R;linarith only[high.eq,F,O,D,B,ie,high.w5,J,K,M,R,E];linarith only[R,N,B,ie,Q,O,high.eq];linarith only[F,W,D,ie,R,B,high.eq,high.w5,M,J,E];obtain C|C:=ubS (ubj a) (by decide) 1;linarith only[L,C,J];obtain O|O:=h.byR74 11;linarith only[F,D,L,high.w5,C,lm,B,ie,O,M,E];rcases high.step66 (1) N W d with R|R|R;linarith only[high.eq,K,ie,R,O,B,F,high.w5,J,D,M,E];linarith only[R,high.eq,ie,Q,B,N,O];linarith only[F,R,J,high.w5,ie,W,B,D,high.eq,M,E]
     ·rcases h.fix with L|⟨L,Q0,R0⟩;clear * - A0 L;omega;obtain K|K:=h.byR74 11;rcases h.cash67 with A|⟨A,l⟩;clear * - A A0;omega;obtain C|C:=step53 r 22;linarith only[m,F0,lm,ie,hg,o,C];linarith only[high.eq,F0,J,C,A0,lm,B,K,F,um,D,E];obtain A|A:=step53 k 26;linarith only[high.w5,o,K,B,A,ie,m,E];linarith only[high.eq,J,high.w5,F,D,B,M,A,W,K,N]
    ·linarith only[high.eq,high.w2,n,V,lm,D,s,o,B,P,d,S,g]
    ·obtain U|U:=h.byR74 31;linarith only[B,E0,U,m,lm,o,P];linarith only[F,n,high.w2,high.eq,s,D,U,V,M,S,lm]
    ·linarith only[ie,g,D,s,V,lm,n,o,high.eq,d,E0,S,F]
  ·obtain E|E:=ubV hb0 (by decide) 2;linarith only[E,high.eq,g,D,o,y,D0,s,n,d,P,S,hg];rcases h.bucket hg with B|⟨B,V⟩|⟨B,V⟩|⟨B,V⟩;linarith only[E,P,J,high.eq,B,N,F,high.w2,M,y,D];linarith only[high.eq,high.w2,n,V,J,s,M,B,N,D,S,P];obtain U|U:=h.byR74 32;linarith only[B,y,D,high.eq,high.w2,U,o,P];linarith only[P,n,U,B,high.eq,s,J,N,V,M,y,ie];linarith only[n,D,P,J,high.w2,V,s,N,high.eq,d,t,g,F]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end

section
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uBRI:EvenRules53 256 ⟨23418515923334934294565847462400,23418515923334934294565847462400,-41025137383944410443035061248000,11669194350940958933959647304200,8843374341031246287557883319800,-20512568691972205221517530624000,-11749321572393975360606200158200,22270918116252854814343583001012,2882909425395613552122563011125,-314828639564355806689728000,0,-25161525221367743641658509197088,68777094879879064469827748100,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨x,y,z,D,Q,av,W,ur,ue,N,ya,I,cm,rb⟩,C,_,_,_,V,L,n,M,_,o,s,_,t,_,_,_,_,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with A|A|A
  ·rcases h.vCases with J|⟨J,d,f,R,g,j⟩
   ·rcases h.uCases with E|⟨E,S,U,l,m⟩;rcases h.ucJ with ⟨K,B⟩|⟨K,B⟩|⟨K,B,F,O⟩|⟨K,B,F,O⟩|⟨K,B,F,O⟩|⟨K,B,F,O⟩|⟨K,B,F,O⟩;linarith only[A,az,E,erz,C,I,N,K];obtain P|P:=step53 r 0;linarith only[E,A,P,erz,C,o,V,D,N];linarith only[B,A,M,J,C,I,L,E,D,erz,P];linarith only[I,F,M,A,C,J,L,E,D,erz,B];linarith only[F,M,A,J,C,I,L,E,D,erz,B];linarith only[F,M,A,J,C,I,L,E,D,erz,B];linarith only[F,L,A,C,J,I,M,E,D,erz,B];linarith only[F,L,A,I,C,J,az,M,E,D,B];linarith only[I,A,ezr,S,C,Q,az,V,U]
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv J
    linarith only[A,s,ez,vr,C,L,Q,D,N,R]
  ·linarith only[I,az,ezr,C,erz,N,D,A]
  ·linarith only[M,ez,n,C,t,L,kz,W,D,N,A]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨j,un,l,D,M,U,m,ur,ue,E,ya,P,cm,rb⟩,B,_,_,_,_,I,R,C,_,_,L,_,S,_,_,_,_,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain Q|Q:=step53 k 2;rcases h.vCases with O|⟨O,n,W,V,o,s⟩;rcases h.uCases with A|⟨A,d,f,t,x⟩;linarith only[C,j,hw,O,B,S,R,A,D,E,hg];linarith only[P,C,R,d,f,B,S,M,m,hw,l,hg];obtain A|A:=ubV hb0 (by decide) 0;obtain J|J:=step53 k 1;linarith only[ie,J,C,W,V,B,I,M,D,E,hg];obtain F|F:=h.byR74 0;linarith only[A,J,C,L,F,B,I,M,D,E,hg];linarith only[C,Q,F,ie,V,B,I,M,D,E,hg];linarith only[O,L,hw,A,Q];obtain O|O:=h.byR74 0;obtain A|A:=ubV hb0 (by decide) 0;linarith only[A,O,C,L,Q,B,I,M,D,E,hg];linarith only[D,L,hw,P,A,B,I,C,O,U,E,hg];obtain A|A:=step53 k 3;rcases h.vCases with J|⟨J,y,z,g,A0,B0⟩;linarith only[R,J,hw,C,Q,B,S,U,I,P,D,E,hg];obtain F|F:=ubV hb0 (by decide) 0;linarith only[Q,F,L,C,g,B,I,M,D,E,hg];linarith only[L,hw,J,F,A];obtain J|J:=h.byR74 1;obtain F|F:=ubV hb0 (by decide) 0;linarith only[F,J,C,L,A,B,I,M,D,E,hg];linarith only[D,L,hw,P,F,B,I,C,J,U,E,hg];obtain F|F:=step53 k 4;rcases h.vCases with N|⟨N,C0,D0,E0,F0,G0⟩;linarith only[R,N,hw,C,A,B,S,U,I,P,D,E,hg];obtain K|K:=ubV hb0 (by decide) 0;linarith only[R,C,K,ie,A,B,S,I,M,D,E,hg];linarith only[L,N,hw,K,F];obtain N|N:=h.byR74 2;obtain K|K:=ubV hb0 (by decide) 0;linarith only[N,K,C,L,F,B,I,M,D,E,hg];linarith only[D,L,hw,P,K,B,I,C,N,U,E,hg];obtain K|K:=step53 k 5;linarith only[R,K,P,C,N,B,S,U,ie,hw,D,E,hg];linarith only[K,hw,I,C,R,B,S,ie,M,D,E,hg]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,un,um,K,x,g,uk,ur,ue,P,ya,O,Q,rb⟩,B0,_,_,_,U,V,N,C,_,_,W,C0,L,_,_,_,m,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases h.vCases with F|⟨F,j,M0,n,H0,N0⟩
  ·obtain I|I:=ubV hb0 (by decide) 2;obtain A|A:=h.byR74 101;linarith only[U,high.eq,W,I,m,A,L,C,N,hg];rcases h.uCases with B|⟨B,M,d,l,o⟩;obtain D|D:=step53 i 0;obtain E|E:=step53 r 205;linarith only[C,E,high.eq,P,la,L,B0,hg,D,g,K,U,I];rcases h.bucket hg with J|⟨J,f⟩|⟨J,f⟩|⟨J,f⟩;linarith only[F,high.eq,O,N,C,E,J,L,V,B,K,P,Q];linarith only[I,high.eq,L,U,hw,m,D,N,J];linarith only[D,hw,L,U,high.eq,m,I,N,J];linarith only[D,high.eq,hw,L,U,m,I,N,J];rcases h.bucket hg with E|⟨E,y⟩|⟨E,y⟩|⟨E,y⟩;obtain J|J:=step53 k 152;linarith only[N,A,high.eq,W,L,B0,hg,J,C,g,K,U,P];linarith only[O,high.eq,ie,K,D,E,Q,A,B,F,P,J];linarith only[C,high.eq,W,y,g,L,I,N,C0,K,P,E];linarith only[W,hw,m,U,high.eq,L,I,N,E];linarith only[high.eq,W,hw,m,U,L,I,N,E];linarith only[N,high.eq,M,O,L,B0,hg,um,C,d,W,x,I];rcases h.bucket hg with A|⟨A,S⟩|⟨A,S⟩|⟨A,S⟩;rcases h.ubv high.toHigh53 with ⟨B,M⟩|⟨B,M,d,l⟩|⟨B,M,d,l⟩|⟨B,M,d,l,o⟩|⟨B,M,d,l,o⟩;linarith only[g,V,O,lm,A,C,Q,high.eq,B,F,P,I];obtain D|D:=h.byR74 84;linarith only[U,W,m,C,lm,hg,D];obtain E|E:=step53 a 0;obtain J|J:=step53 k 213;linarith only[lm,g,E,Q,A,high.eq,J,D,C0,un,P,I];linarith only[high.eq,V,g,E,J,A,Q,C,C0,un,P,d];linarith only[E,d,F,C,Q,A,high.eq,M,B,K,P,I];obtain D|D:=step53 k 213;linarith only[lm,F,M,A,C,D,high.eq,I];obtain E|E:=step53 r 171;obtain J|J:=step53 p 829;obtain R|R:=step53 w 341;linarith only[l,F,I,high.eq,D,C,d,R,J,hg];linarith only[lm,F,M,A,C,R,E,high.eq];obtain R|R:=step53 w 341;linarith only[C,D,R,K,B,B0,m,V,high.eq,hg,F,P];linarith only[M,high.eq,C,R,A,F,E,lm];linarith only[F,Q,E,O,V,A,C,D,I,B,K,high.eq];linarith only[U,C,high.eq,O,lm,A,M,Q,B,K,ie,I];linarith only[C,Q,M,O,high.eq,A,U,lm,B,K,ie,I];linarith only[la,C,S,F,lm,N,L,K,A,W,high.eq,P,g];obtain B|B:=h.byR74 255;linarith only[A,m,B,U,lm,W,C];rcases h.uCases with D|⟨D,I0,J0,O0,P0⟩;obtain E|E:=ubV hb0 (by decide) 7;linarith only[A,la,E,g,C,high.eq,L,N,W,S,K,P];rcases h.ubv high.toHigh53 with ⟨J,f⟩|⟨J,f,s,z⟩|⟨J,f,s,z⟩|⟨J,f,s,z,K0⟩|⟨J,f,s,z,K0⟩;linarith only[N,E,J,A,F,S,B,L,V,high.eq,O,P,D];obtain R|R:=step53 r 512;linarith only[N,ie,Q,g,K,R,high.eq,L,B,A,lm,F,P];linarith only[E,A,V,R,K,s,high.eq,Q,D,F,P,O];rcases h.ueM high.toHigh53 with ⟨R,t⟩|R|⟨R,t,E0,L0⟩|⟨R,t,E0,L0⟩;clear * - J R;omega;obtain F0|F0:=step53 k 512;linarith only[L,high.eq,E,B,U,A,f,N,R,F0];obtain A0|A0:=step53 r 512;linarith only[F,B,f,A0,V];linarith only[E,S,O,F,A0,high.eq,V,R,D,K,C,A];linarith only[A,Q,E,F,f,t,C,O,D,K,E0,high.eq];linarith only[N,lm,F,B,A,t,L,C,Q,D,K,high.eq,O];linarith only[N,lm,B,f,high.eq,A,O,L,ie,Q,D,K,U];linarith only[N,A,Q,B,high.eq,ie,lm,L,f,O,D,K,U];linarith only[A,N,O,I0,F,L,high.eq,J0,W,S,um,C,lm];linarith only[la,g,F,L,S,lm,C,W,high.eq,N,K,P,Q]
  ·obtain I|I:=ubV hb0 (by decide) 2;obtain A|A:=h.byR74 102;linarith only[high.eq,C,I,n,j,A,hg];rcases h.bucket hg with B|⟨B,M⟩|⟨B,M⟩|⟨B,M⟩;linarith only[C,high.eq,A,O,B,W,n,V,x,K,P,Q];linarith only[high.eq,j,hw,I,n,B];linarith only[j,hw,high.eq,I,n,B];linarith only[high.eq,j,hw,I,n,B];rcases h.bucket hg with A|⟨A,S⟩|⟨A,S⟩|⟨A,S⟩;rcases h.ubv high.toHigh53 with ⟨B,M⟩|⟨B,M,d,l⟩|⟨B,M,d,l⟩|⟨B,M,d,l,o⟩|⟨B,M,d,l,o⟩;clear * - B H0;omega;obtain D|D:=h.byR74 85;linarith only[F,W,j,D,C,high.eq,hg,high.w2];linarith only[high.eq,C,ie,Q,A,O,V,D,x,K,j,I];linarith only[V,d,C,high.w2,F,j];linarith only[F,M,high.w2,ie,j];linarith only[M,F,high.w2,ie,j];linarith only[N,high.w2,S,O,x,L,K,A,V,high.eq,F,P,C];obtain B|B:=h.byR74 256;linarith only[A,j,F,high.eq,high.w2,B,W,C];linarith only[C,N,B,C0,A,high.eq,L,O,V,S,un,g,ie];linarith only[N,P,C,O,high.w2,S,L,V,high.eq,F,K,g,Q]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end

section
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uBRJ:EvenRules53 512 ⟨2074048618527553685310542645760,2074048618527553685310542645760,-3639081642031861594372710356480,1034234694878738065663238484500,785306126137192731523116693740,-1819540821015930797186355178240,-1039813923648815619647304161260,4015593658414468750639674124824,255501858021392816807757501315,-56614021042290260517632000,0,-7903933418073126057217254515888,3056815698291699608052119810,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨x,y,W,J,Q,z,uk,ur,ue,E,ya,K,cm,rb⟩,D,_,_,_,m,N,n,M,_,o,_,s,t,_,_,_,_,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases h.uCases with C|⟨C,R,S,d,U⟩
  ·rcases cost with A|A|A
   ·rcases h.vCases with F|⟨F,f,g,V,j,l⟩
    ·rcases h.ucJ with ⟨L,B⟩|⟨L,B⟩|⟨L,B,I,O⟩|⟨L,B,I,O⟩|⟨L,B,I,O⟩|⟨L,B,I,O⟩|⟨L,B,I,O⟩;linarith only[C,A,erz,D,az,K,E,L];obtain P|P:=step53 r 0;linarith only[C,A,m,erz,D,o,P,J,E];linarith only[B,A,M,C,D,F,N,K,J,E,P];linarith only[K,I,M,A,D,F,N,C,J,E,B];linarith only[I,M,A,C,D,F,N,K,J,E,B];linarith only[I,M,A,C,D,F,N,K,J,E,B];linarith only[I,N,A,D,F,K,M,C,J,E,B];linarith only[I,N,A,K,D,F,E,M,C,J,B]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv F
     linarith only[A,F,ez,vr,D,N,Q,J,E,V]
   ·linarith only[K,az,s,D,erz,C,E,A]
   ·linarith only[M,n,D,t,kz,C,J,E,A]
  ·linarith only[K,ezr,az,R,D,Q,M,U,W,S]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨l,un,m,I,R,V,n,ur,W,D,ya,S,cm,rb⟩,B,_,_,_,_,K,P,C,_,_,O,j,Q,_,_,_,_,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases h.uCases with J|⟨J,d,f,o,s⟩;obtain N|N:=step53 k 2;rcases h.vCases with L|⟨L,t,x,U,y,z⟩;linarith only[l,J,hw,L,B,Q,P,C,I,D,hg];obtain F|F:=ubV hb0 (by decide) 0;obtain E|E:=step53 k 1;linarith only[V,E,C,S,U,B,W,K,R,I,D,hg];obtain A|A:=h.byR74 0;linarith only[F,E,C,L,A,B,K,R,I,D,hg];linarith only[C,N,A,V,U,B,S,K,R,I,D,hg];linarith only[L,O,hw,F,N];obtain L|L:=h.byR74 0;obtain F|F:=ubV hb0 (by decide) 0;linarith only[F,L,C,W,N,B,O,J,I,D,hg];linarith only[j,O,hw,J,F,B,K,C,L,D,hg];obtain F|F:=step53 k 3;rcases h.vCases with E|⟨E,A0,B0,g,C0,D0⟩;linarith only[P,E,hw,J,N,B,Q,C,K,I,D,hg];obtain A|A:=ubV hb0 (by decide) 0;linarith only[N,A,E,C,g,B,K,R,I,D,hg];linarith only[O,hw,E,A,F];obtain E|E:=h.byR74 1;obtain A|A:=ubV hb0 (by decide) 0;linarith only[A,E,C,J,F,B,O,K,I,D,hg];linarith only[j,O,hw,J,A,B,K,C,E,D,hg];obtain A|A:=step53 k 4;rcases h.vCases with M|⟨M,E0,F0,G0,H0,I0⟩;linarith only[P,M,hw,J,F,B,Q,C,K,I,D,hg];linarith only[E,C,O,M,A,B,Q,P,J,I,D,hg];obtain M|M:=h.byR74 2;linarith only[M,A,K,C,hw,B,ie,J,I,D,hg];linarith only[P,hw,K,C,M,B,Q,ie,J,I,D,hg];linarith only[S,C,P,d,f,B,Q,R,n,hw,m,hg]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,un,t,K,n,V,uk,ur,ue,P,ya,F,R,rb⟩,z,_,_,_,U,S,M,B,_,_,Q,M0,N,_,_,_,E0,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases h.uCases with E|⟨E,l,W,G0,H0⟩;rcases h.vCases with I|⟨I,A0,I0,J0,K0,L0⟩;obtain C|C:=ubV hb0 (by decide) 2;linarith only[high.eq,Q,C,E,z,N,B,M,V,K,P,hg];rcases h.bucket hg with A|⟨A,O⟩|⟨A,O⟩|⟨A,O⟩;rcases h.ubv high.toHigh53 with ⟨D,d⟩|⟨D,d,o,x⟩|⟨D,d,o,x⟩|⟨D,d,o,x,B0⟩|⟨D,d,o,x,B0⟩;linarith only[F,S,E,lm,A,B,R,high.eq,D,I,P,C];linarith only[I,o,lm,B,A,high.eq,R,E,K,P,C];obtain L|L:=h.byR74 170;linarith only[lm,d,I,B,hg,E0,L];linarith only[high.eq,R,L,F,S,A,d,I,E,K,o,C];linarith only[U,B,high.eq,F,lm,A,d,R,E,K,ie,C];linarith only[B,R,d,F,high.eq,A,U,lm,E,K,ie,C];linarith only[la,B,O,I,lm,M,N,K,A,Q,high.eq,P,E];obtain D|D:=h.byR74 511;linarith only[A,E0,D,U,lm,Q,B];obtain L|L:=ubV hb0 (by decide) 7;linarith only[A,la,L,M,B,high.eq,N,E,Q,O,K,P];rcases h.ubv high.toHigh53 with ⟨f,g⟩|⟨f,g,s,y⟩|⟨f,g,s,y⟩|⟨f,g,s,y,C0⟩|⟨f,g,s,y,C0⟩;obtain J|J:=h.byT74 0;linarith only[f,E,J];obtain m|m:=step53 r 1024;linarith only[M,lm,J,ie,O,D,N,S,m,V,high.eq,P,E];linarith only[L,O,D,m,P,I,J,E,A,high.eq,S,F];obtain J|J:=step53 r 1024;linarith only[M,O,ie,V,K,J,high.eq,N,D,A,lm,U,P];linarith only[L,A,S,J,K,s,high.eq,R,E,I,P,F];obtain J|J:=step53 k 1024;linarith only[N,high.eq,F,L,D,O,U,A,g,K,M,E,J];obtain m|m:=step53 r 1024;linarith only[I,D,g,m,S];linarith only[L,O,F,I,B,m,high.eq,S,s,E,K,A];linarith only[M,lm,D,g,high.eq,A,F,N,ie,R,E,K,U];linarith only[M,A,R,D,high.eq,ie,lm,N,g,F,E,K,U];linarith only[la,M,I,N,O,lm,B,Q,high.eq,E,K,P,R];obtain C|C:=ubV hb0 (by decide) 2;linarith only[high.eq,V,C,Q,K,z,N,M,E,B,P,hg];rcases h.bucket hg with A|⟨A,O⟩|⟨A,O⟩|⟨A,O⟩;linarith only[C,B,F,high.eq,A,S,R,high.w2,n,K,P,I];linarith only[M,high.w2,O,F,n,N,K,A,S,high.eq,I,P,B];obtain D|D:=h.byR74 512;linarith only[A,A0,I,high.eq,high.w2,D,Q,B];linarith only[B,M,D,E,A,high.eq,N,F,S,O,K,V,P];linarith only[M,I,B,F,high.w2,O,N,S,high.eq,M0,un,V,R];obtain I|I:=step53 r 342;linarith only[U,Q,W,lm,ie,I,hg];rcases h.bucket hg with C|⟨C,j⟩|⟨C,j⟩|⟨C,j⟩;obtain A|A:=ubV hb0 (by decide) 2;linarith only[M,high.eq,B,A,l,Q,z,N,n,W,F,t,hg];linarith only[A,S,high.eq,I,C,t,V,R,l,n,B,F];linarith only[n,high.eq,Q,j,l,lm,W,N,B,M,F,t,C];obtain A|A:=step53 k 1023;linarith only[U,j,Q,W,l,high.eq,N,B,M,F,A,t,C];obtain D|D:=step53 i 0;obtain L|L:=h.byR74 512;linarith only[D,W,lm,L,B,C];linarith only[high.eq,j,L,l,V,C,N,F,S,B,U,E,M];rcases h.cash67 with L|⟨L,D0⟩;clear * - l L;omega;obtain f|f:=step53 p 5;obtain J|J:=step53 r 1025;linarith only[C,Q,lm,W,U,ie,J];linarith only[D0,j,A,high.eq,V,J,B,F,f,D,E,C,ie];obtain J|J:=step53 r 1025;linarith only[J,Q,lm,U,W,ie,C];linarith only[j,A,high.eq,V,J,B,F,ie,D,E,C,K];linarith only[n,high.eq,Q,W,l,j,lm,N,B,M,F,t,R]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end

section
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uBRH:EvenRules53 1024 ⟨952612279248647440946842887993360,431402113313013471798620516782080,-754558641417450303237513907558400,215648588164588801282347571314680,161630732544136350336409382464520,-377279320708725151618756953779200,-215753525148424670516272945467400,1789992668366126252622495377675862,53754331154567493087433787457830,-25203805401791029333204352000,0,-3479568776602619827605372035910150,315607160068201779754127534305,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨t,x,f,K,R,y,z,ur,ue,F,ya,L,cm,rb⟩,D,_,_,E,o,M,d,O,_,_,_,s,_,_,_,_,_,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases h.uCases with C|⟨C,S,U,g,V⟩
  ·rcases cost with A|A|A
   ·rcases h.vCases with I|⟨I,j,l,W,m,n⟩
    ·rcases h.ucJ with ⟨N,B⟩|⟨N,B⟩|⟨N,B,J,P⟩|⟨N,B,J,P⟩|⟨N,B,J,P⟩|⟨N,B,J,P⟩|⟨N,B,J,P⟩;linarith only[A,C,az,erz,E,D,L,F,N];obtain Q|Q:=step53 r 0;linarith only[A,C,Q,erz,E,D,o,d,M,K,F];linarith only[B,A,O,C,D,E,I,M,L,K,F,Q];linarith only[L,J,O,A,D,E,I,M,C,K,F,B];linarith only[J,O,A,C,D,E,I,M,L,K,F,B];linarith only[J,O,A,C,D,E,I,M,L,K,F,B];linarith only[J,M,A,D,E,I,L,O,C,K,F,B];linarith only[J,M,A,L,D,E,I,O,F,C,K,B]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv I
     linarith only[A,I,ez,vr,D,E,M,R,K,F,W]
   ·linarith only[L,az,s,D,E,erz,C,F,A]
   ·linarith only[O,d,D,E,M,kz,C,K,F,A]
  ·linarith only[L,ezr,az,S,D,E,R,O,V,f,U]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨l,un,m,J,S,av,uk,ur,n,E,ya,o,cm,rb⟩,B,_,_,C,I0,I,Q,D,_,_,P,V,_,_,_,_,_,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases h.uCases with K|⟨K,W,d,f,s⟩;obtain R|R:=step53 k 2;rcases h.vCases with N|⟨N,t,g,U,x,y⟩;obtain A|A:=step53 k 0;linarith only[I0,K,l,A,C,B,D,Q,P,J,E,hg];linarith only[K,Q,hw,N,A,B,C,D,I,J,E,hg];obtain A|A:=ubV hb0 (by decide) 0;obtain L|L:=step53 k 1;linarith only[D,L,N,g,U,B,C,I,S,J,E,hg];obtain F|F:=h.byR74 0;linarith only[A,L,D,N,F,B,C,I,S,J,E,hg];linarith only[N,R,F,D,U,B,C,I,S,J,E,hg];linarith only[N,P,hw,A,R];obtain N|N:=h.byR74 0;obtain A|A:=ubV hb0 (by decide) 0;linarith only[A,N,D,n,R,B,C,P,K,J,E,hg];linarith only[V,P,hw,K,A,B,C,I,D,N,E,hg];obtain A|A:=step53 k 3;rcases h.vCases with L|⟨L,z,A0,j,B0,C0⟩;linarith only[Q,L,hw,K,R,B,C,D,I,J,E,hg];obtain F|F:=ubV hb0 (by decide) 0;linarith only[R,F,L,D,j,B,C,I,S,J,E,hg];linarith only[P,hw,L,F,A];obtain L|L:=h.byR74 1;obtain F|F:=ubV hb0 (by decide) 0;linarith only[F,L,D,K,A,B,C,P,I,J,E,hg];linarith only[V,P,hw,K,F,B,C,I,D,L,E,hg];obtain F|F:=step53 k 4;rcases h.vCases with O|⟨O,D0,E0,F0,G0,H0⟩;linarith only[Q,O,hw,K,A,B,C,D,I,J,E,hg];obtain M|M:=ubV hb0 (by decide) 0;linarith only[Q,O,M,D,A,B,C,I,S,J,E,hg];linarith only[P,hw,O,M,F];obtain O|O:=h.byR74 2;obtain M|M:=ubV hb0 (by decide) 0;linarith only[O,M,D,K,F,B,C,P,I,J,E,hg];linarith only[V,P,hw,K,M,B,C,I,D,O,E,hg];obtain M|M:=step53 k 5;linarith only[Q,M,hw,K,O,B,C,D,I,J,E,hg];linarith only[M,hw,I,K,Q,B,C,D,ie,J,E,hg];linarith only[o,D,Q,W,d,B,C,S,I,f,hw,m,hg]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,un,z,L,s,m,uk,ur,ue,O,ya,P,Q,rb⟩,E0,_,_,I,U,K,S,C,_,N0,f,F0,I0,_,_,_,o,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases h.uCases with M|⟨M,t,n,J0,K0⟩
  ·rcases h.vCases with D|⟨D,W,L0,x,G0,M0⟩
   ·obtain E|E:=ubV hb0 (by decide) 2;obtain A|A:=h.byR74 409;linarith only[U,high.eq,la,E,M,E0,f,C,o,A,L,O,hg];rcases h.bucket hg with B|⟨B,J⟩|⟨B,J⟩|⟨B,J⟩;linarith only[high.eq,A,I,M,D,B,S,P,C,K,L,O,Q];linarith only[C,high.eq,la,J,M,U,f,E,S,hw,L,O,B];linarith only[f,hw,o,U,high.eq,I0,E,S,B];linarith only[high.eq,f,hw,o,U,I0,E,S,B];rcases h.bucket hg with A|⟨A,R⟩|⟨A,R⟩|⟨A,R⟩;rcases h.ubv high.toHigh53 with ⟨B,J⟩|⟨B,J,V,g⟩|⟨B,J,V,g⟩|⟨B,J,V,g,A0⟩|⟨B,J,V,g,A0⟩;linarith only[P,K,M,lm,A,I,C,Q,high.eq,B,D,O,E];obtain F|F:=h.byR74 340;linarith only[U,f,o,C,lm,hg,F];obtain N|N:=step53 a 0;obtain d|d:=step53 k 853;linarith only[lm,m,N,Q,A,I,high.eq,d,F,U,L,O,E];linarith only[high.eq,K,m,N,d,A,I,Q,C,U,L,O,V];obtain d|d:=h.byR74 341;linarith only[O,V,D,N,Q,A,I,high.eq,J,M,L,d,E];linarith only[K,N0,D,P,Q,A,I,high.eq,O,M,L,d,E];obtain F|F:=step53 k 853;linarith only[lm,D,J,A,C,F,high.eq,E];obtain N|N:=step53 r 683;obtain d|d:=step53 p 3389;obtain l|l:=step53 w 1365;linarith only[g,D,E,high.eq,F,C,V,l,d,hg];linarith only[lm,D,J,A,C,l,N,high.eq];obtain l|l:=step53 w 1365;linarith only[C,F,l,L,M,E0,I,o,K,high.eq,hg,D,O];linarith only[J,high.eq,C,l,A,D,N,lm];linarith only[Q,N,P,C,A,I,D,V,E,M,L,high.eq,K];linarith only[U,C,high.eq,P,lm,A,I,J,Q,M,L,ie,E];linarith only[C,Q,J,P,high.eq,A,I,U,lm,M,L,ie,E];linarith only[la,C,R,D,lm,S,I,L,A,K,high.eq,O,M];obtain B|B:=step53 r 2048;rcases h.ubv high.toHigh53 with ⟨F,j⟩|⟨F,j,B0,C0⟩|⟨F,j,B0,C0⟩|⟨F,j,B0,C0,H0⟩|⟨F,j,B0,C0,H0⟩;linarith only[A,R,M,lm,D,la,high.eq,I,F,C,O,B];obtain N|N:=h.byR74 1023;linarith only[A,f,lm,U,C,o,N];linarith only[m,R,A,U,S,high.eq,I,N,B,lm,L,O,ie];obtain N|N:=h.byR74 1023;linarith only[A,j,lm,C,high.eq,o,high.w2,N];linarith only[j,D,B,N,K];linarith only[A,high.eq,j,U,B,lm,f,ie];linarith only[A,ie,lm,high.eq,f,j,U,B];obtain F|F:=ubV hb0 (by decide) 7;linarith only[la,L,S,D,high.eq,M,K,I,A,R,F,O,C];linarith only[R,K,F,O,B,P,I,D,A,M,L,high.eq,C];linarith only[la,S,D,I,R,lm,C,K,high.eq,M,L,O,Q]
   ·obtain E|E:=ubV hb0 (by decide) 2;obtain A|A:=step53 r 820;linarith only[high.eq,E,x,W,A,hg];rcases h.bucket hg with B|⟨B,J⟩|⟨B,J⟩|⟨B,J⟩;obtain F|F:=ubV hb0 (by decide) 1;linarith only[F,high.eq,x,W,hw,hg];linarith only[C,A,F,M,P,B,K,m,Q,high.eq,L,O,I];linarith only[high.eq,W,hw,E,x,B];linarith only[W,hw,high.eq,E,x,B];linarith only[high.eq,W,hw,E,x,B];rcases h.bucket hg with A|⟨A,R⟩|⟨A,R⟩|⟨A,R⟩;rcases h.ubv high.toHigh53 with ⟨B,J⟩|⟨B,J,V,g⟩|⟨B,J,V,g⟩|⟨B,J,V,g,A0⟩|⟨B,J,V,g,A0⟩;clear * - B G0;omega;obtain F|F:=h.byR74 341;linarith only[D,f,W,F,C,high.eq,hg,high.w2];linarith only[ie,D,P,Q,A,I,high.eq,K,F,F0,un,m,E];linarith only[K,V,C,high.w2,D,W];linarith only[D,J,high.w2,ie,W];linarith only[J,D,high.w2,ie,W];linarith only[S,D,R,P,s,I,high.w2,A,K,high.eq,L,O,C];obtain B|B:=h.byR74 1024;linarith only[A,W,D,high.eq,high.w2,B,f,C];linarith only[D,S,B,F0,A,high.eq,I,P,K,R,un,m,C];linarith only[S,D,C,P,high.w2,R,I,K,high.eq,F0,un,m,Q]
  ·obtain D|D:=h.byR74 341;linarith only[U,f,n,lm,C,D,hg];rcases h.bucket hg with E|⟨E,y⟩|⟨E,y⟩|⟨E,y⟩;obtain A|A:=ubV hb0 (by decide) 2;linarith only[s,high.eq,S,K,t,I,E0,A,C,n,P,z,hg];linarith only[A,high.eq,K,n,D,E,I,lm,Q,P,t,z,s];linarith only[s,high.eq,K,y,t,lm,n,I,C,S,P,z,E];linarith only[s,y,K,n,t,lm,high.eq,I,C,S,P,z,E];linarith only[s,high.eq,K,n,t,y,lm,I,C,S,P,z,Q]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
