import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
set_option Elab.async false
set_option linter.all false
noncomputable section
section ProofsLocalWide71PriceProofE3263x105r0
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uD1i:EvenRules53 32 ⟨10442324946,844254363,-13936585837,4285009282,3111238354,-985119457,-4195692889,662329053,937701534,120,47853748,200,38291538,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨W,l,um,I,m,n,o,ur,ue,R,ya,M,cm,s⟩,C,_,_,D,P,g,K,_,_,z,L,F,_,E,j,_,_,A0,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with A|A|A
  ·rcases h.ucJ with ⟨O,B⟩|⟨O,B⟩|⟨O,B,J,S⟩|⟨O,B,J,S⟩|⟨O,B,J,S⟩|⟨O,B,J,S⟩|⟨O,B,J,S⟩
   ·obtain N|N:=h.byT74 0;linarith only[C,L,D,K,E,m,n,o,M,ez,A,O,N];linarith only[C,P,L,j,D,K,E,W,l,R,A,N]
   ·obtain N|N:=step53 k (-1)
    ·linarith only[C,P,L,j,K,E,F,I,R,ez,A,N]
    ·rcases h.vCases with Q|⟨Q,d,t,x,y,f⟩
     ·obtain U|U:=step53 r 0;linarith only[C,g,D,E,F,W,I,R,A,N,Q,U];obtain V|V:=ubS (ubj a) (by decide) 0;linarith only[C,D,E,F,I,M,ez,erz,A,B,Q,U,V];linarith only[C,D,K,E,F,I,M,ez,A,B,N,Q,V]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv Q
      linarith only[C,g,D,E,F,R,A,B,Q,d,f,ve,vr]
   ·linarith only[C,P,L,D,K,E,F,I,M,ez,A,B,J]
   ·linarith only[C,P,L,D,K,E,F,I,M,ez,A,B,J]
   ·linarith only[C,P,L,D,K,E,F,I,M,ez,A,B,J]
   ·linarith only[C,P,L,D,K,E,F,I,M,ez,A,B,J]
   ·linarith only[C,P,L,D,K,E,F,I,M,ez,A,B,J]
  ·linarith only[C,z,L,D,F,A0,I,M,s,erz,az,hz.hw,A]
  ·linarith only[C,P,L,D,K,E,F,I,R,ez,kwz,A]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨P,W,x,S,y,d,f,z,g,D,ya,j,cm,rb⟩,E,_,_,K,R,V,F,O,_,_,L,M,o,I,_,_,_,_,s,t⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain J|J:=ubV hb0 (by decide) 0;obtain N|N:=step53 w 1;rcases h.vCases with A|⟨A,l,U,m,n,Q⟩;obtain B|B:=step53 k (-1);obtain C|C:=ubV hb0 (by decide) (-1);linarith only[E,O,L,t,K,F,I,M,f,D,hg,A,C];linarith only[R,s,P,ie,N,B,C];obtain C|C:=step53 b 0;linarith only[E,V,F,I,M,P,g,D,hg,hw,A,B,C];linarith only[E,K,I,P,W,S,D,hg,ie,N,A,B,C];obtain B|B:=step53 w (-1);linarith only[E,O,L,K,F,I,M,D,hg,A,U,Q,B];linarith only[E,O,L,K,F,I,M,D,hg,J,A,Q,B];obtain A|A:=h.byR74 0;linarith only[O,R,L,o,F,J,N,A];linarith only[E,R,L,K,F,I,M,S,D,hg,ie,J,A];linarith only[E,O,V,L,K,F,I,M,d,D,j,hg,hw,J]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,x,um,g,uv,av,uk,ur,ue,t,s,O,cm,rb⟩,d,_,_,M,D,z,L,R,_,N0,C,f,o,j,_,_,D0,E1,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases h.ubv high.toHigh53 with ⟨m,J⟩|⟨m,J,A0,y⟩|⟨m,J,A0,y⟩|⟨m,J,A0,y,R0⟩|⟨m,J,A0,y,R0⟩
  ·rcases h.uCases with N|⟨N,Q0,B0,S0,T0⟩
   ·obtain A|A:=h.byT74 0;linarith only[m,N,A];obtain K|K:=step53 r 21;obtain B|B:=ubV hb0 (by decide) 2;linarith only[D,C,D0,o,L,hg,high.eq,K,B];linarith only[R,D,C,D0,M,x,t,cm,hg,high.w2,J,A,K,B];rcases h.bucket hg with B|⟨B,l⟩|⟨B,l⟩|⟨B,l⟩;rcases h.vCases with E|⟨E,C0,K0,L0,I0,J0⟩;obtain F|F:=h.byR74 10;linarith only[R,K,F];obtain I|I:=ubS (ubj a) (by decide) 1;obtain P|P:=step53 k 21;obtain S|S:=ubV hb0 (by decide) 2;linarith only[d,D,C,M,L,j,x,t,hg,ie,la,high.eq,A,S];linarith only[D,C,ie,high.w5,B,F,P,S];obtain S|S:=step53 r 22;obtain Q|Q:=ubV hb0 (by decide) 2;linarith only[D0,hg,high.eq,P,S,Q];linarith only[d,M,x,O,ie,lm,high.eq,J,A,B,E,F,S,Q];obtain Q|Q:=ubV hb0 (by decide) 2;linarith only[d,R,z,M,x,O,high.eq,J,A,B,E,I,P,Q];linarith only[d,R,M,x,O,high.eq,high.w5,J,A,B,E,I,S,Q];obtain P|P:=step53 k 21;obtain S|S:=h.byR74 11;obtain Q|Q:=ubV hb0 (by decide) 2;linarith only[R,D,C,o,L,s,hg,high.eq,I,S,Q];linarith only[D,C,ie,high.w5,B,F,P,Q];obtain Q|Q:=ubV hb0 (by decide) 2;linarith only[d,R,D,C,M,L,j,x,s,hg,high.eq,A,I,Q];linarith only[D,C,ie,high.w5,B,P,S,Q];rcases h.cash67 with S|⟨S,M0⟩;clear * - m S;omega;obtain Q|Q:=step53 r 23;obtain U|U:=ubV hb0 (by decide) 2;linarith only[s,hg,high.eq,I,P,Q,U];linarith only[d,C,M,x,s,ie,lm,high.w5,A,B,E,I,M0,U];obtain U|U:=h.byR74 11;linarith only[R,Q,U];obtain W|W:=step53 w 46;obtain n|n:=ubV hb0 (by decide) 2;linarith only[d,R,z,M,L,x,O,high.eq,A,B,E,P,M0,n];linarith only[d,M,x,O,ie,high.eq,high.w5,A,B,E,M0,U,W,n];obtain n|n:=step53 k 22;obtain F0|F0:=step53 r 25;linarith only[D,C,ie,high.w5,B,W,F0];obtain G0|G0:=h.byR74 12;linarith only[R,F0,G0];linarith only[d,D,C,L,j,x,O,ie,high.eq,A,B,W,n,G0];obtain F0|F0:=step53 r 25;linarith only[D,C,ie,high.w5,B,W,F0];obtain G0|G0:=h.byR74 12;linarith only[R,F0,G0];obtain O0|O0:=ubV hb0 (by decide) 2;linarith only[d,R,M,L,x,O,high.eq,A,B,E,M0,W,n,O0];linarith only[d,C,M,x,O,ie,high.eq,high.w5,A,B,E,M0,G0,O0];clear * - m I0;omega;linarith only[D,C,M,L,j,x,t,ie,lm,la,high.eq,A,B,l];obtain E|E:=h.byR74 31;linarith only[R,D,C,D0,lm,B,E];linarith only[C,M,L,j,x,O,ie,lm,high.eq,high.w2,A,B,l,E];linarith only[D,C,M,L,j,x,t,cm,ie,lm,la,high.eq,A,l]
   ·rcases h.cash67 with A|⟨A,V⟩;clear * - m A;omega;obtain K|K:=step53 r 22;linarith only[D,C,hg,ie,lm,B0,K];rcases h.bucket hg with B|⟨B,l⟩|⟨B,l⟩|⟨B,l⟩;obtain E|E:=ubS (ubj a) (by decide) 1;obtain F|F:=ubV hb0 (by decide) 2;linarith only[d,R,D,C,M,L,O,hg,high.eq,m,N,B0,V,F];linarith only[d,R,z,M,uv,O,high.eq,m,J,N,K,B,E,F];obtain F|F:=step53 k 21;obtain I|I:=h.byR74 11;obtain P|P:=ubV hb0 (by decide) 2;linarith only[R,D,C,o,L,s,hg,high.eq,E,I,P];linarith only[D,C,ie,high.w5,K,B,F,P];obtain P|P:=ubV hb0 (by decide) 2;linarith only[d,R,D,C,M,L,s,hg,high.eq,m,N,V,E,P];linarith only[D,C,ie,high.w5,B,F,I,P];obtain I|I:=step53 r 23;obtain P|P:=ubV hb0 (by decide) 2;linarith only[hg,high.eq,B0,F,I,P];linarith only[d,C,M,uv,ie,lm,high.eq,m,N,V,B,E,I,P];obtain P|P:=h.byR74 11;linarith only[R,I,P];obtain S|S:=step53 w 46;obtain Q|Q:=step53 r 24;obtain U|U:=step53 k 22;obtain W|W:=ubV hb0 (by decide) 2;linarith only[s,hg,high.eq,E,F,Q,W];linarith only[I,S,U,W];obtain W|W:=ubV hb0 (by decide) 2;linarith only[hg,high.eq,B0,Q,U,W];linarith only[d,M,uv,O,ie,high.eq,high.w5,m,J,N,B,P,Q,W];obtain U|U:=ubV hb0 (by decide) 2;linarith only[d,R,z,M,L,uv,O,high.eq,m,N,V,B,F,U];linarith only[d,z,M,uv,O,high.eq,high.w5,m,N,V,B,S,Q,U];obtain Q|Q:=step53 k 22;obtain U|U:=step53 r 25;linarith only[D,C,ie,high.w5,B,S,U];obtain W|W:=h.byR74 12;linarith only[R,U,W];linarith only[d,D,C,L,O,ie,high.eq,m,N,V,B,S,Q,W];obtain U|U:=step53 r 25;linarith only[D,C,ie,high.w5,B,S,U];obtain W|W:=h.byR74 12;linarith only[R,U,W];obtain n|n:=ubV hb0 (by decide) 2;linarith only[d,R,M,L,uv,O,high.eq,m,N,V,B,S,Q,n];linarith only[d,C,M,uv,O,ie,high.eq,high.w5,m,N,V,B,W,n];linarith only[D,C,M,L,O,ie,lm,high.eq,m,N,B0,V,B,l];obtain E|E:=step53 w 129;linarith only[R,D,C,M,L,O,high.eq,m,N,B0,V,B,l,E];obtain F|F:=step53 p 3;obtain I|I:=step53 r 65;linarith only[D,C,ie,lm,high.w5,B0,E,I];linarith only[D,C,M,L,O,ie,high.eq,N,V,B,l,E,F,I];obtain I|I:=step53 r 65;linarith only[D,C,ie,lm,high.w5,B0,E,I];linarith only[R,D,C,M,L,O,high.eq,high.w5,m,N,V,B,l,I];linarith only[D,C,M,L,O,cm,ie,lm,high.eq,m,N,B0,V,l]
  ·obtain N|N:=ubV hb0 (by decide) 2;obtain A|A:=h.byR74 12;linarith only[R,D,C,D0,j,f,g,t,cm,hg,la,high.eq,N,A];rcases h.bucket hg with K|⟨K,P0⟩|⟨K,P0⟩|⟨K,P0⟩;linarith only[d,D,C,M,L,j,f,g,O,ie,high.eq,N,A,K];linarith only[D,C,L,j,f,g,t,ie,la,hw,high.eq,N,K,P0];linarith only[D,C,D0,o,L,hw,high.eq,N,K];linarith only[D,C,D0,o,L,hw,high.eq,N,K];rcases h.bucket hg with A|⟨A,V⟩|⟨A,V⟩|⟨A,V⟩;obtain K|K:=step53 p 53;linarith only[d,D,C,M,f,g,t,ie,high.eq,A0,y,N,A,K];linarith only[d,D,C,M,f,g,t,ie,high.eq,high.w2,A0,N,A,K];linarith only[C,M,L,j,f,g,t,ie,la,high.eq,J,A0,A,V];obtain K|K:=h.byR74 31;linarith only[R,D,C,D0,lm,A,K];obtain B|B:=ubS (ubj a) (by decide) 0;rcases h.vCases with E|⟨E,C0,K0,L0,I0,J0⟩;obtain F|F:=step53 r 64;linarith only[D,M,j,f,g,t,ie,lm,la,high.w2,A,V,K,F];obtain I|I:=ubV hb0 (by decide) 7;linarith only[D,C,M,L,j,f,g,t,ie,la,high.eq,A,V,I];linarith only[R,z,M,j,f,g,O,high.eq,A,V,B,E,F,I];linarith only[R,C,M,L,j,f,t,high.eq,high.w2,A,V,E,C0,J0];obtain E|E:=step53 k 63;linarith only[R,D,C,M,L,j,f,g,s,high.eq,A,V,B,E];rcases h.vCases with F|⟨F,U0,Z0,A1,B1,C1⟩;linarith only[R,M,j,f,g,high.eq,J,A0,A,V,K,B,E,F];linarith only[s,B,U0];linarith only[C,M,L,j,f,g,t,cm,ie,la,high.eq,J,A0,V]
  ·rcases h.vCases with N|⟨N,Q0,B0,S0,T0,D1⟩;obtain A|A:=step53 b 0;obtain K|K:=h.byR74 10;linarith only[R,D0,hg,lm,J,N,K];rcases h.bucket hg with B|⟨B,l⟩|⟨B,l⟩|⟨B,l⟩;obtain E|E:=step53 a 2;obtain F|F:=ubS (ubj a) (by decide) 0;linarith only[z,O,high.eq,J,A0,N,K,B,F];obtain I|I:=ubV hb0 (by decide) 2;linarith only[R,z,D,o,L,hg,high.eq,A0,E,I];linarith only[d,z,f,g,high.eq,J,y,N,A,K,B,E,F,I];obtain F|F:=ubV hb0 (by decide) 2;linarith only[d,R,z,D,L,f,E1,g,O,hg,high.eq,A0,A,F];linarith only[d,z,f,g,O,lm,high.eq,high.w5,J,y,N,A,B,F];linarith only[z,L,j,f,g,t,lm,la,high.eq,J,N,A,B,l];linarith only[z,L,j,f,g,t,lm,la,high.eq,J,N,A,B,l];linarith only[z,L,j,f,g,t,cm,lm,la,high.eq,J,N,A,l];linarith only[R,M,J,N,A];linarith only[R,z,high.w2,A0,N,Q0]
  ·obtain N|N:=h.byR74 10;linarith only[D,C,hg,ie,lm,high.eq,J,N];rcases h.bucket hg with A|⟨A,V⟩|⟨A,V⟩|⟨A,V⟩;obtain K|K:=ubS (ubj a) (by decide) 1;rcases h.vCases with B|⟨B,l,V0,W0,X0,Y0⟩;obtain E|E:=step53 k 21;obtain F|F:=ubV hb0 (by decide) 2;linarith only[D,C,o,L,O,hg,ie,high.eq,J,K,F];linarith only[D,C,ie,high.w5,N,A,E,F];obtain F|F:=step53 r 22;linarith only[D,hg,ie,lm,high.eq,J,N,F];obtain I|I:=h.byR74 11;linarith only[O,high.eq,J,A,K,F,I];linarith only[N0,O,high.eq,J,A,K,I];linarith only[ie,high.w2,J,B,l];obtain B|B:=step53 k 21;obtain E|E:=ubV hb0 (by decide) 2;linarith only[D,C,o,L,hg,ie,high.eq,J,B,E];linarith only[D,C,ie,high.w5,N,A,B,E];rcases h.vCases with E|⟨E,C0,K0,L0,I0,J0⟩;obtain F|F:=step53 r 23;obtain I|I:=ubV hb0 (by decide) 2;linarith only[N0,hg,high.eq,J,B,F,I];linarith only[d,C,M,f,g,s,ie,lm,high.w5,y,A,K,E,I];obtain I|I:=h.byR74 11;linarith only[R,F,I];obtain P|P:=step53 w 46;obtain S|S:=ubV hb0 (by decide) 2;linarith only[N0,hg,high.eq,J,B,P,S];linarith only[d,M,f,g,O,ie,high.eq,high.w5,y,A,E,I,P,S];obtain S|S:=step53 k 22;obtain Q|Q:=step53 r 25;linarith only[D,C,ie,high.w5,A,P,Q];obtain U|U:=h.byR74 12;linarith only[R,Q,U];obtain W|W:=ubS (ubj a) (by decide) 4;linarith only[D,o,L,O,ie,high.eq,A,P,S,U,W];obtain n|n:=ubV hb0 (by decide) 2;linarith only[D,C,o,L,hg,ie,high.eq,J,S,n];linarith only[D,C,ie,high.w5,A,S,U,n];obtain Q|Q:=step53 r 25;linarith only[D,C,ie,high.w5,A,P,Q];obtain U|U:=h.byR74 12;linarith only[R,Q,U];obtain W|W:=ubV hb0 (by decide) 2;linarith only[d,D,C,o,L,f,g,O,hg,ie,high.eq,J,y,W];linarith only[d,C,M,f,g,O,ie,high.eq,high.w5,y,A,E,U,W];linarith only[s,K,C0];linarith only[D,C,M,L,j,f,g,O,ie,lm,high.eq,J,A,V];obtain K|K:=ubS (ubj a) (by decide) 0;linarith only[D,O,ie,lm,high.eq,J,K];obtain B|B:=step53 k 63;linarith only[D,C,o,L,s,ie,high.eq,J,A,K,B];rcases h.vCases with E|⟨E,C0,K0,L0,I0,J0⟩;obtain F|F:=step53 w 129;linarith only[M,L,j,f,g,s,ie,high.eq,J,A,V,K,E,F];obtain I|I:=step53 r 65;linarith only[D,C,ie,lm,high.eq,A,F,I];obtain P|P:=h.byR74 32;linarith only[R,I,P];linarith only[C,M,L,j,f,g,O,ie,high.eq,high.w5,A,V,E,P];linarith only[ie,high.w2,J,E,C0];linarith only[D,C,M,L,j,f,g,O,cm,ie,lm,high.eq,J,V]
  ·obtain N|N:=h.byR74 10;linarith only[D,C,hg,ie,lm,high.eq,J,N];rcases h.bucket hg with A|⟨A,V⟩|⟨A,V⟩|⟨A,V⟩;obtain K|K:=ubS (ubj a) (by decide) 1;rcases h.vCases with B|⟨B,l,V0,W0,X0,Y0⟩;obtain E|E:=step53 k 21;obtain F|F:=ubV hb0 (by decide) 2;linarith only[D,C,o,L,O,hg,ie,high.eq,J,K,F];linarith only[D,C,ie,high.w5,N,A,E,F];obtain F|F:=step53 r 22;linarith only[D,hg,ie,lm,high.eq,J,N,F];obtain I|I:=h.byR74 11;linarith only[O,high.eq,J,A,K,F,I];linarith only[N0,O,high.eq,J,A,K,I];linarith only[ie,high.w2,J,B,l];obtain B|B:=step53 k 21;obtain E|E:=ubV hb0 (by decide) 2;linarith only[D,C,o,L,hg,ie,high.eq,J,B,E];linarith only[D,C,ie,high.w5,N,A,B,E];rcases h.vCases with E|⟨E,C0,K0,L0,I0,J0⟩;obtain F|F:=step53 r 23;obtain I|I:=ubV hb0 (by decide) 2;linarith only[N0,hg,high.eq,J,B,F,I];linarith only[d,C,M,f,g,s,ie,lm,high.w5,y,A,K,E,I];obtain I|I:=h.byR74 11;linarith only[R,F,I];obtain P|P:=step53 w 46;obtain S|S:=ubV hb0 (by decide) 2;linarith only[N0,hg,high.eq,J,B,P,S];linarith only[d,M,f,g,O,ie,high.eq,high.w5,y,A,E,I,P,S];obtain S|S:=step53 k 22;obtain Q|Q:=step53 r 25;linarith only[D,C,ie,high.w5,A,P,Q];obtain U|U:=h.byR74 12;linarith only[R,Q,U];obtain W|W:=ubS (ubj a) (by decide) 4;linarith only[D,o,L,O,ie,high.eq,A,P,S,U,W];obtain n|n:=ubV hb0 (by decide) 2;linarith only[D,C,o,L,hg,ie,high.eq,J,S,n];linarith only[D,C,ie,high.w5,A,S,U,n];obtain Q|Q:=step53 r 25;linarith only[D,C,ie,high.w5,A,P,Q];obtain U|U:=h.byR74 12;linarith only[R,Q,U];obtain W|W:=ubV hb0 (by decide) 2;linarith only[d,D,C,o,L,f,g,O,hg,ie,high.eq,J,y,W];linarith only[d,C,M,f,g,O,ie,high.eq,high.w5,y,A,E,U,W];linarith only[s,K,C0];linarith only[R,D,M,L,j,f,g,O,ie,lm,high.eq,J,A,V];obtain K|K:=ubS (ubj a) (by decide) 0;linarith only[D,O,ie,lm,high.eq,J,K];obtain B|B:=step53 k 63;linarith only[D,C,o,L,s,ie,high.eq,J,A,K,B];rcases h.vCases with E|⟨E,C0,K0,L0,I0,J0⟩;obtain F|F:=step53 w 129;linarith only[M,L,j,f,g,s,ie,high.eq,J,A,V,K,E,F];obtain I|I:=step53 r 65;linarith only[D,C,ie,lm,high.eq,A,F,I];obtain P|P:=h.byR74 32;linarith only[R,I,P];linarith only[C,M,L,j,f,g,O,ie,high.eq,high.w5,A,V,E,P];linarith only[ie,high.w2,J,E,C0];linarith only[D,C,M,L,j,f,g,O,cm,ie,lm,high.eq,J,V]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsLocalWide71PriceProofE3263x105r0

section ProofsPriceNativeE32x69
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uBSj:EvenRules53 32 ⟨201320523,140648635,-145932044,65099940,44360373,-14895780,-63257000,10235403,17063686,2000,0,6000,6000,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,yn,ezr,erz,hz.hw]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨f,E,g,F,N,j,l,m,R,B,n,o,s,t⟩,C,_,_,K,V,D,M,L,_,_,_,W,_,_,d,_,_,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain I|I:=step53 k 2
  ·rcases h.vCases with A|⟨A,S,O,P,U,Q⟩
   ·obtain J|J:=step53 k 0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[C,D,V,d,M,E,F,R,B,hg,hw,J]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[C,L,D,K,M,E,F,B,hg,hw,A,J]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[C,L,D,K,W,B,hg,I,A,O,P,Q]
  ·obtain A|A:=h.byR74 0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[C,L,D,K,E,F,N,B,hg,hw,I,A]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[C,L,D,K,M,E,F,N,B,hg,hw,A]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,f,um,L,uv,av,uk,ur,ue,U,ya,Q,cm,rb⟩,E,_,_,M,P,K,R,V,_,o,t,N,j,_,_,_,x,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  obtain W|W:=h.byR74 10
  ·obtain C|C:=ubV hb0 (by decide) 2
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[V,P,t,x,j,R,hg,high.eq,W,C]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[V,P,x,M,f,L,U,cm,hg,lm,high.w2,W,C]
  ·rcases h.bucket hg with C|⟨C,m⟩|⟨C,m⟩|⟨C,m⟩
   ·rcases h.ueM high.toHigh53 with ⟨S,O⟩|S|⟨S,O,g,F0⟩|⟨S,O,g,F0⟩
    ·rcases h.uCases with I|⟨I,B0,y,G0,H0⟩
     ·obtain F|F:=h.byT74 0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[S,I,F]
      ·obtain A|A:=ubV hb0 (by decide) 2
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[E,V,K,P,j,R,f,U,hg,la,high.eq,F,A]
       ·rcases h.vCases with B|⟨B,P0,Q0,R0,I0,S0⟩
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[E,o,K,M,f,Q,lm,high.eq,W,C,F,A,B]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[S,I0]
     ·obtain F|F:=ubV hb0 (by decide) 2
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[E,V,K,P,M,R,um,Q,hg,high.eq,S,y,F]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[E,o,K,M,uv,Q,lm,high.eq,C,S,I,y,F]
    ·obtain I|I:=step53 k 21
     ·obtain F|F:=ubV hb0 (by decide) 2
      ·obtain A|A:=h.byR74 12
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[E,V,P,j,R,f,L,U,hg,la,high.eq,F,A]
       ·obtain B|B:=step53 a 0
        ·obtain J|J:=ubV hb0 (by decide) 1
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[E,P,x,j,R,f,L,U,hg,la,hw,high.eq,J]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[E,o,K,M,f,L,av,U,high.eq,C,A,B,J]
        ·obtain J|J:=step53 k 19
         ·obtain D|D:=step53 r 26
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[P,j,R,hg,ie,high.eq,A,B,J,D]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[E,K,M,R,f,L,U,la,high.eq,C,S,J,D]
         ·rcases h.vCases with D|⟨D,T0,U0,J0,V0,K0⟩
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[E,K,M,f,L,U,high.eq,C,S,F,A,J,D]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[E,K,N,U,ie,la,high.eq,C,S,A,D,J0,K0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[P,ie,high.eq,high.w5,W,C,S,I,F]
     ·rcases h.vCases with F|⟨F,d,n,s,C0,D0⟩
      ·obtain A|A:=ubV hb0 (by decide) 2
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[E,V,K,M,f,L,U,high.eq,C,S,I,F,A]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[E,o,K,M,f,L,U,high.eq,W,C,S,F,A]
      ·obtain A|A:=ubV hb0 (by decide) 2
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[E,V,K,M,N,U,high.eq,C,S,I,F,D0,A]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[E,K,M,N,U,ie,high.eq,W,C,S,F,D0,A]
    ·obtain I|I:=ubS (ubj a) (by decide) 0
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[Q,O,I]
     ·obtain F|F:=ubV hb0 (by decide) 2
      ·obtain A|A:=step53 k 19
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[E,V,P,j,R,N,L,hg,high.eq,O,I,F,A]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[E,V,K,M,R,N,L,hg,high.eq,O,I,F,A]
      ·rcases h.ubv high.toHigh53 with ⟨A,l⟩|⟨A,l,z,A0⟩|⟨A,l,z,A0⟩|⟨A,l,z,A0,L0⟩|⟨A,l,z,A0,L0⟩
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[S,A]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[E,K,M,N,L,ie,high.eq,C,O,g,I,F,l]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[E,K,M,N,L,ie,high.eq,C,O,g,I,F,l]
       ·obtain B|B:=step53 k 26
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[P,ie,high.eq,C,O,g,F,B]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[E,K,M,N,L,ie,high.eq,C,O,g,I,l,B]
       ·obtain B|B:=step53 k 26
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[P,ie,high.eq,C,O,g,F,B]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[E,K,M,N,L,ie,high.eq,C,O,g,I,l,B]
    ·rcases h.vCases with I|⟨I,B0,y,G0,H0,W0⟩
     ·rcases h.ubv high.toHigh53 with ⟨F,d⟩|⟨F,d,n,s⟩|⟨F,d,n,s⟩|⟨F,d,n,s,C0⟩|⟨F,d,n,s,C0⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[S,F]
      ·obtain A|A:=ubS (ubj a) (by decide) 0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[Q,O,A]
       ·obtain B|B:=step53 w 43
        ·obtain J|J:=step53 k 21
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[V,P,j,R,hg,high.eq,W,g,B,J]
         ·obtain D|D:=ubV hb0 (by decide) 2
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[V,K,j,R,hg,high.eq,g,B,J,D]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[E,V,K,M,N,L,hg,high.eq,O,I,A,B,D]
        ·obtain J|J:=ubV hb0 (by decide) 2
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[E,V,K,P,j,R,N,L,Q,hg,high.eq,g,J]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[E,K,M,N,L,Q,high.eq,C,I,d,n,B,J]
      ·obtain A|A:=step53 a 2
       ·obtain B|B:=ubS (ubj a) (by decide) 0
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[Q,O,B]
        ·obtain J|J:=ubV hb0 (by decide) 2
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[V,K,P,j,R,hg,high.eq,g,A,J]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[E,K,M,N,L,high.eq,W,C,I,d,A,B,J]
       ·obtain B|B:=ubV hb0 (by decide) 2
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[E,V,K,P,j,R,N,L,Q,hg,high.eq,g,B]
        ·obtain J|J:=step53 p 58
         ·obtain D|D:=step53 e 0
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[K,I,d,D]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[E,K,M,N,L,Q,high.eq,high.w5,W,C,I,B,D]
         ·obtain D|D:=step53 e 0
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[K,I,d,D]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[E,K,M,N,L,Q,high.eq,high.w5,W,C,I,B,D]
      ·obtain A|A:=ubS (ubj a) (by decide) 0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[Q,O,A]
       ·obtain B|B:=ubV hb0 (by decide) 2
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[E,P,t,j,R,N,L,Q,hg,ie,high.eq,d,B]
        ·obtain J|J:=h.byR74 11
         ·obtain D|D:=step53 k 26
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[E,M,N,L,Q,ie,lm,high.eq,W,C,I,B,D]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[E,M,N,L,lm,high.eq,C,O,I,d,A,J,D]
         ·obtain D|D:=step53 k 26
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[P,t,ie,high.w5,C,B,J,D]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[E,o,K,M,N,L,Q,high.eq,high.w5,C,I,J,D]
      ·obtain A|A:=ubS (ubj a) (by decide) 0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[Q,O,A]
       ·obtain B|B:=ubV hb0 (by decide) 2
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[E,P,t,j,R,N,L,Q,hg,ie,high.eq,d,B]
        ·obtain J|J:=h.byR74 11
         ·obtain D|D:=step53 k 26
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[E,M,N,L,Q,ie,lm,high.eq,W,C,I,B,D]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[E,M,N,L,lm,high.eq,C,O,I,d,A,J,D]
         ·obtain D|D:=step53 k 26
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[P,t,ie,high.w5,C,B,J,D]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[E,o,K,M,N,L,Q,high.eq,high.w5,C,I,J,D]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[O,B0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[K,x,M,R,f,L,U,lm,la,high.eq,high.w2,C,m]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[K,x,M,R,f,L,U,lm,la,high.eq,high.w2,C,m]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[K,P,M,R,f,L,U,cm,lm,la,high.eq,high.w2,m]


end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsPriceNativeE32x69
