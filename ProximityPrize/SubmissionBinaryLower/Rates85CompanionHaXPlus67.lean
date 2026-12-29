import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
set_option Elab.async false
set_option linter.all false
noncomputable section
section ProofsH16PassP067
section EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uChb:Rules53 .p 16 ⟨462809532,179775701,-368229252,100000200,120385583,-220385183,-79775281,0,23916583,260995235,0,100000000,-51845857,20,2487961,3130016,5417335⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨f,D,g,E,j,l,m,n,o,s,t,x,cm,rb⟩,I,P,N,J,K,O,S,W,Q,_,_,_,d,_,U,_,_,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨A,B,C,R⟩|⟨A,B,C,R,V⟩|⟨A,B⟩|⟨A,B,C⟩|⟨A,B⟩|⟨A,B,C⟩|⟨A,B,C⟩|⟨A,B⟩;linarith only[I,O,K,J,S,P,D,E,ezr,erz,A,B,C,R];linarith only[I,O,K,J,S,D,E,ezr,erz,A,B,C,R,V];linarith only[I,N,Q,O,K,U,J,P,D,E,ezr,erz,A,B];linarith only[I,N,Q,O,K,U,J,D,E,ezr,erz,A,B,C];linarith only[I,N,Q,O,K,U,J,P,D,E,ezr,erz,A,B];obtain F|F:=h.byR74 1;linarith only[K,ez,kwz,A,F];linarith only[I,N,O,J,S,P,D,E,ez,kz,A,B,C,F];linarith only[I,N,Q,W,K,J,D,E,ez,kz,kwz,A,B,C];obtain F|F:=h.byR74 3;linarith only[K,ez,kwz,A,F];linarith only[I,N,Q,d,J,S,P,D,E,ez,kz,A,B,F]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨W,C,d,D,N,S,f,g,j,l,m,n,E,o⟩,_,I,Q,J,_,P,R,_,K,_,U,_,_,_,_,_,_,_,_,V⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨B,A⟩|⟨B,A,F⟩|⟨B,A,F⟩|⟨B,A⟩;linarith only[Q,K,P,V,J,R,I,C,D,N,E,ie,gr,her,A];linarith only[Q,K,P,J,R,I,C,D,N,E,ie,gr,her,A,F];rcases hf with O|O;linarith only[K,U,J,R,I,C,D,N,E,hg,ie,B,A,F,O];linarith only[K,P,J,I,C,D,S,E,hg,ie,ef,gr,B,A,F,O];linarith only[Q,K,P,J,I,C,D,N,E,ie,gr,her,hw,B,A]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨g,D,j,E,U,R,l,m,n,o,s,t,W,x⟩,N,F,_,I,_,d,J,_,_,Q,V,_,_,_,f,_,S,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain O|O:=h.step hg
  ·specialize eqn O
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨B,C⟩|⟨B,C,K,P⟩|⟨B,C,K,P⟩|⟨B,C,K⟩;rcases nu with A|A;linarith only[N,Q,S,I,J,F,D,E,R,hg,ie,hs,hL,hX,B,C,A];linarith only[N,V,I,J,F,D,E,U,hg,ie,hs,hL,hX,B,C,A];rcases nu with A|A;linarith only[N,Q,S,I,J,F,D,E,R,hg,ie,hs,B,C,K,P,A];linarith only[N,V,I,J,F,D,E,U,hg,ie,hs,B,C,K,P,A];rcases nu with A|A;linarith only[N,Q,S,I,J,F,D,E,R,hg,ie,hs,B,C,K,P,A];linarith only[N,V,I,J,F,D,E,U,hg,ie,hs,B,C,K,P,A];linarith only[N,Q,d,f,I,J,F,D,E,hs,rv,O,B,C,K]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with A|A;linarith only[Q,S,I,J,F,D,E,R,W,ie,hs,hX,lmu,xmu,O,y,A];linarith only[Q,d,f,I,J,F,D,E,W,hs,rv,lmu,xmu,O,y,A]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,m,um,K,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩,N,E,Q,J,S,l,s,A0,P,d,D0,g,E0,_,_,_,o,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with B|⟨B,C0⟩|⟨B,C0⟩|⟨B,C0⟩
  ·specialize one B
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨C,D,U,H0⟩|⟨C,D,U⟩|⟨C,D,U⟩|⟨C,D⟩|⟨C,D,U,H0⟩|⟨C,D,U⟩|⟨C,D,U,_⟩|⟨C,D⟩
   ·linarith only[S,D0,o,E0,s,hg,hw,high.eq,C]
   ·linarith only[S,D0,o,E0,s,hg,hw,high.eq,C]
   ·linarith only[N,P,A0,S,s,E,m,K,hg,ie,la,hw,high.eq,C,D,U]
   ·obtain A|A:=step53 r 14;linarith only[N,Q,P,S,o,s,E,m,K,hg,ie,la,high.eq,C,D,A];linarith only[N,Q,P,l,J,s,E,m,K,av,hg,ie,high.eq,C,D,A]
   ·obtain A|A:=h.byR74 6;linarith only[N,S,o,J,E,m,K,hg,ie,la,high.eq,C,D,U,H0,A];linarith only[N,d,E0,J,s,E,m,K,ie,B,C,D,U,H0,A]
   ·obtain A|A:=h.byR74 5;linarith only[N,Q,S,o,J,E,m,K,hg,ie,la,high.eq,C,D,U,A];obtain R|R:=step53 k 10;linarith only[N,Q,A0,S,s,E,m,K,ie,B,C,D,U,A,R];rcases h.vCases with F|⟨F,N0,R0,S0,T0,O0⟩;linarith only[N,Q,d,l,J,E,m,K,B,C,D,U,A,R,F];linarith only[N,Q,l,J,E,g,ie,high.eq,B,C,D,U,A,F,N0,O0]
   ·rcases h.vCases with A|⟨A,t,I0,P0,K0,J0⟩;rcases h.ubv high with ⟨R,O⟩|⟨R,O,f,n⟩|⟨R,O,f,n⟩|⟨R,O,f,n,F0⟩|⟨R,O,f,n,F0⟩;linarith only[N,P,d,J,E,av,ie,lm,high.eq,high.w2,B,C,D,U,A,R];obtain F|F:=h.byR74 5;linarith only[N,P,S,o,J,E,g,K,lm,high.eq,high.w2,B,C,D,U,F];linarith only[N,P,d,l,J,E,g,K,high.eq,B,C,D,U,A,O,F];linarith only[N,P,l,o,J,E,g,K,lm,high.eq,B,C,D,U,A,O];linarith only[N,P,d,J,E,g,K,ie,lm,high.eq,B,C,D,U,A,O];linarith only[N,P,d,J,E,g,K,ie,lm,high.eq,B,C,D,U,A,O];linarith only[N,P,l,J,E,g,ie,high.eq,high.w2,B,C,D,U,A,t,J0]
   ·rcases se B C with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.vCases with A|⟨A,t,I0,P0,K0,J0⟩;rcases h.ubv high with ⟨R,O⟩|⟨R,O,f,n⟩|⟨R,O,f,n⟩|⟨R,O,f,n,F0⟩|⟨R,O,f,n,F0⟩;linarith only[N,Q,P,d,J,E,av,ie,lm,high.eq,high.w2,B,C,D,A,R];obtain F|F:=h.byR74 5;obtain x|x:=step53 r 10;linarith only[S,D0,o,hg,lm,high.eq,O,x];linarith only[N,Q,P,o,J,E,g,K,high.eq,B,C,D,A,f,F,x];linarith only[N,Q,P,d,l,J,E,g,K,high.eq,B,C,D,A,O,F];obtain F|F:=step53 k 17;linarith only[A0,lm,high.eq,B,C,A,O,F];linarith only[N,Q,P,l,o,J,E,g,K,hg,high.eq,D,eq7,A,f,F];obtain F|F:=ubS (ubj a) (by decide) 0;linarith only[S,ay,ie,lm,high.eq,O,F];obtain x|x:=step53 p 231;obtain V|V:=step53 w 22;linarith only[d,S,ya,hg,ie,high.eq,C,n,F,x,V];obtain W|W:=step53 r 12;obtain I|I:=step53 e 0;linarith only[S,ie,lm,high.eq,B,V,W,I];obtain j|j:=h.byR74 5;linarith only[A0,S,D0,ya,lm,high.eq,F,V,j];linarith only[W,I,j];obtain I|I:=h.byR74 6;linarith only[N,Q,P,J,E,g,K,high.w5,B,C,D,A,f,W,I];linarith only[N,Q,P,d,l,J,E,g,K,high.w5,B,C,D,A,I];obtain V|V:=step53 w 22;linarith only[d,ya,hg,high.eq,O,F,V];obtain W|W:=step53 r 12;obtain I|I:=step53 e 0;linarith only[S,ie,lm,high.eq,B,V,W,I];obtain j|j:=h.byR74 5;linarith only[A0,S,D0,ya,lm,high.eq,F,V,j];linarith only[W,I,j];obtain I|I:=h.byR74 6;linarith only[N,Q,P,J,E,g,K,high.w5,B,D,eq7,A,f,W,I];linarith only[N,Q,P,d,l,J,E,g,K,high.w5,B,C,D,A,I];obtain F|F:=ubS (ubj a) (by decide) 0;linarith only[S,ay,ie,lm,high.eq,O,F];obtain x|x:=step53 p 231;obtain V|V:=step53 w 22;linarith only[d,S,ya,hg,ie,high.eq,C,n,F,x,V];obtain W|W:=step53 r 12;obtain I|I:=step53 e 0;linarith only[S,ie,lm,high.eq,B,V,W,I];obtain j|j:=h.byR74 5;linarith only[A0,S,D0,ya,lm,high.eq,F,V,j];linarith only[W,I,j];obtain I|I:=h.byR74 6;linarith only[N,Q,P,J,E,g,K,high.w5,B,C,D,A,f,W,I];linarith only[N,Q,P,d,l,J,E,g,K,high.w5,B,C,D,A,I];obtain V|V:=step53 w 22;linarith only[d,ya,hg,high.eq,O,F,V];obtain W|W:=step53 r 12;obtain I|I:=step53 e 0;linarith only[S,ie,lm,high.eq,B,V,W,I];obtain j|j:=h.byR74 5;linarith only[A0,S,D0,ya,lm,high.eq,F,V,j];linarith only[W,I,j];obtain I|I:=h.byR74 6;linarith only[N,Q,P,J,E,g,K,high.w5,B,D,eq7,A,f,W,I];linarith only[N,Q,P,d,l,J,E,g,K,high.w5,B,C,D,A,I];rcases h.ubv high with ⟨R,O⟩|⟨R,O,f,n⟩|⟨R,O,f,n⟩|⟨R,O,f,n,F0⟩|⟨R,O,f,n,F0⟩;clear * - K0 R;omega;obtain F|F:=h.byR74 5;linarith only[A0,D0,hg,high.eq,high.w2,A,t,F];linarith only[N,Q,P,l,J,E,g,ie,high.eq,B,C,D,A,t,J0,F];linarith only[A0,l,high.w2,A,t,f];linarith only[ie,high.w2,A,t,O];linarith only[ie,high.w2,A,t,O]
    ·linarith only[N,Q,P,l,J,E,m,K,uv,ie,high.w2,high.w5,B,D,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[Q,P,d,o,E0,J,s,E,m,K,lm,high.eq,high.w2,B,C0,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 B with A|⟨A,t,I0⟩|A;linarith only[Q,P,d,o,E0,J,s,E,m,K,av,high.eq,B,C0,y,A];linarith only[d,o,E0,J,s,E,m,K,lm,high.eq,high.w2,B,C0,y,t,I0];linarith only[Q,P,E0,J,E,m,K,uv,ie,high.w2,high.w5,B,C0,y,A]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[Q,P,d,l,J,s,E,m,K,cm,lm,la,high.eq,high.w2,C0,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end EarlierProof

end ProofsH16PassP067
