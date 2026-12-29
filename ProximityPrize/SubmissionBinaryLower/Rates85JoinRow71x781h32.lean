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
theorem uCRE:EvenRules53 32 ⟨33329659264,10980515155,-21632463749,6114180757,4702073118,-6131975375,-6149775033,-298143942,1483303212,6102309341,0,676682936,8000,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨M,C,f,I,N,g,j,l,m,n,O,o,s,t⟩,E,_,_,F,_,J,K,U,_,V,_,W,d,_,_,_,_,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with A|A|A
  ·rcases h.vCases with B|⟨B,L,P,Q,R,S⟩
   ·linarith only[E,J,F,K,h.oddLimit,M,C,I,erz,A,B]
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv B
    obtain D|D:=ubS (ubj a) (by decide) 0;linarith only[E,J,F,W,C,kz,B,ve,vr,vw,D];linarith only[O,L,D]
  ·linarith only[E,V,J,F,K,h.oddLimit,C,I,N,erz,A]
  ·linarith only[E,U,d,F,K,h.oddLimit,C,I,ez,kwz,A]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨l,E,m,V,n,o,s,t,W,x,d,y,z,rb⟩,F,_,_,I,_,K,S,L,_,_,Q,J,_,_,j,_,_,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases h.vCases with B|⟨B,U,R,P,f,g⟩;linarith only[F,K,j,I,S,h.oddLimit,E,V,W,hg,hw,B];obtain C|C:=ubS (ubj a) (by decide) 0;obtain O|O:=step53 k 2;obtain M|M:=ubV hb0 (by decide) 0;obtain D|D:=step53 w (-1);obtain A|A:=step53 k 1;linarith only[F,L,K,I,J,E,hg,B,R,P,C,A];linarith only[F,L,K,I,J,E,hg,B,R,C,D,A];obtain A|A:=h.byR74 0;linarith only[L,P,M,D,A];linarith only[F,K,I,S,J,E,hg,ie,B,C,O,A];linarith only[Q,hw,B,O,M];obtain M|M:=h.byR74 0;obtain D|D:=ubV hb0 (by decide) 0;linarith only[F,L,K,I,J,E,hg,B,C,O,M,D];linarith only[F,L,Q,I,J,E,hg,hw,B,C,M,D];obtain D|D:=step53 k 3;obtain A|A:=ubV hb0 (by decide) 0;linarith only[F,L,K,I,J,E,hg,B,P,C,O,A];linarith only[Q,hw,B,D,A];obtain A|A:=h.byR74 1;obtain N|N:=ubV hb0 (by decide) 0;linarith only[F,L,K,I,J,E,hg,B,C,D,A,N];linarith only[F,L,Q,I,J,E,hg,hw,B,C,A,N];obtain N|N:=step53 k 4;linarith only[F,K,I,J,E,hg,ie,B,P,C,A,N];linarith only[F,L,K,I,S,J,E,hg,hw,B,C,N];linarith only[d,U,C]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,E,um,z,uv,av,uk,ur,ue,yn,F,l,cm,rb⟩,I,_,_,D,f,L,n,x,_,S,y,M,_,_,_,_,J0,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases h.vCases with C|⟨C,o,E0,F0,G0,H0⟩
  ·obtain B|B:=ubV hb0 (by decide) 2
   ·linarith only[L,J0,D,n,E,z,F,cm,hg,la,high.eq,C,B]
   ·rcases h.bucket hg with A|⟨A,s⟩|⟨A,s⟩|⟨A,s⟩
    ·rcases h.ueM high.toHigh53 with ⟨P,U⟩|P|⟨P,U,m,C0⟩|⟨P,U,m,C0⟩
     ·obtain J|J:=h.byT74 0;obtain K|K:=h.byR74 11;linarith only[I,D,av,F,ie,lm,high.eq,C,B,A,P,J,K];obtain N|N:=ubS (ubj a) (by decide) 2;linarith only[I,S,L,D,l,high.eq,C,B,A,P,J,K,N];obtain R|R:=step53 r 24;linarith only[f,F,hg,ie,high.eq,high.w5,K,N,R];obtain V|V:=h.byR74 12;linarith only[I,D,F,ie,high.eq,high.w5,C,B,A,P,J,R,V];linarith only[I,S,D,F,ie,high.eq,high.w5,C,B,A,P,J,V];rcases h.cash67 with K|⟨K,I0⟩;clear * - P K;omega;obtain N|N:=h.byR74 11;obtain R|R:=ubS (ubj a) (by decide) 0;linarith only[I,S,D,E,l,ie,lm,high.eq,C,B,A,J,R];linarith only[I,D,E,F,ie,lm,high.eq,C,B,A,J,N,R];obtain R|R:=ubS (ubj a) (by decide) 2;linarith only[I,S,L,D,E,l,high.eq,C,B,A,J,N,R];obtain V|V:=step53 r 24;linarith only[f,F,hg,ie,high.eq,high.w5,N,R,V];obtain d|d:=h.byR74 12;linarith only[I,D,E,F,ie,high.eq,high.w5,C,B,A,J,V,d];obtain Q|Q:=ubS (ubj a) (by decide) 4;obtain W|W:=step53 k 27;linarith only[f,l,ie,high.eq,high.w5,B,A,d,Q,W];linarith only[I,S,L,D,E,l,high.eq,high.w5,C,A,J,Q,W];obtain W|W:=h.byR74 13;linarith only[I,D,E,F,ie,high.eq,high.w5,C,B,A,J,Q,W];obtain B0|B0:=step53 k 27;linarith only[f,y,ie,high.w5,B,A,W,B0];linarith only[I,S,L,D,E,F,high.eq,high.w5,C,B,A,J,B0]
     ·rcases h.ubv high.toHigh53 with ⟨J,O⟩|⟨J,O,g,j⟩|⟨J,O,g,j⟩|⟨J,O,g,j,t⟩|⟨J,O,g,j,t⟩;linarith only[I,S,D,E,F,ie,lm,high.eq,C,B,A,P,J];linarith only[I,L,D,M,E,F,lm,high.eq,high.w2,C,B,A,O];linarith only[I,L,D,M,E,F,lm,high.eq,C,B,A,P,O];linarith only[f,ie,lm,high.eq,P,O];linarith only[f,ie,lm,high.eq,P,O]
     ·rcases h.ubv high.toHigh53 with ⟨J,O⟩|⟨J,O,g,j⟩|⟨J,O,g,j⟩|⟨J,O,g,j,t⟩|⟨J,O,g,j,t⟩;clear * - P J;omega;linarith only[I,L,D,M,E,F,high.eq,C,B,A,U,m,O];linarith only[I,L,D,M,E,F,high.eq,C,B,A,U,m,O];obtain K|K:=step53 k 26;linarith only[f,ie,high.eq,B,A,U,m,K];linarith only[I,S,L,D,M,E,F,lm,high.eq,C,A,m,K];obtain K|K:=step53 k 26;linarith only[f,ie,high.eq,B,A,U,m,K];linarith only[I,S,L,D,M,E,F,lm,high.eq,C,A,m,K]
     ·rcases h.ubv high.toHigh53 with ⟨J,O⟩|⟨J,O,g,j⟩|⟨J,O,g,j⟩|⟨J,O,g,j,t⟩|⟨J,O,g,j,t⟩;clear * - P J;omega;linarith only[I,L,D,M,E,F,high.eq,C,B,A,U,O,g];linarith only[I,L,D,M,E,F,lm,high.eq,high.w5,C,B,A,O];obtain K|K:=h.byR74 11;obtain N|N:=step53 k 26;linarith only[I,D,M,E,F,ie,lm,high.eq,C,B,A,K,N];linarith only[I,D,M,E,F,lm,high.eq,C,A,U,O,K,N];obtain N|N:=ubS (ubj a) (by decide) 2;linarith only[I,S,L,D,M,E,l,high.eq,C,B,A,K,N];obtain R|R:=step53 r 24;linarith only[f,F,hg,ie,high.eq,high.w5,K,N,R];obtain V|V:=h.byR74 12;linarith only[I,y,D,M,E,F,high.eq,high.w5,C,B,A,R,V];obtain d|d:=ubS (ubj a) (by decide) 4;obtain Q|Q:=step53 k 27;linarith only[f,l,ie,high.eq,high.w5,B,A,V,d,Q];linarith only[I,S,L,D,M,E,l,high.eq,high.w5,C,A,d,Q];obtain Q|Q:=h.byR74 13;linarith only[I,D,M,E,F,ie,high.eq,high.w5,C,B,A,d,Q];obtain W|W:=step53 k 27;linarith only[f,y,ie,high.w5,B,A,Q,W];linarith only[I,S,L,D,M,E,F,high.eq,high.w5,C,B,A,W];obtain K|K:=h.byR74 11;obtain N|N:=step53 k 26;linarith only[I,D,M,E,F,ie,lm,high.eq,C,B,A,K,N];linarith only[I,D,M,E,F,lm,high.eq,C,A,U,O,K,N];obtain N|N:=ubS (ubj a) (by decide) 2;linarith only[I,S,L,D,M,E,l,high.eq,C,B,A,K,N];obtain R|R:=step53 r 24;linarith only[f,F,hg,ie,high.eq,high.w5,K,N,R];obtain V|V:=h.byR74 12;linarith only[I,y,D,M,E,F,high.eq,high.w5,C,B,A,R,V];obtain d|d:=ubS (ubj a) (by decide) 4;obtain Q|Q:=step53 k 27;linarith only[f,l,ie,high.eq,high.w5,B,A,V,d,Q];linarith only[I,S,L,D,M,E,l,high.eq,high.w5,C,A,d,Q];obtain Q|Q:=h.byR74 13;linarith only[I,D,M,E,F,ie,high.eq,high.w5,C,B,A,d,Q];obtain W|W:=step53 k 27;linarith only[f,y,ie,high.w5,B,A,Q,W];linarith only[I,S,L,D,M,E,F,high.eq,high.w5,C,B,A,W]
    ·linarith only[S,L,D,n,E,z,F,lm,high.eq,high.w2,C,A,s]
    ·linarith only[S,L,D,n,E,z,F,lm,high.eq,high.w2,C,A,s]
    ·linarith only[S,L,D,n,E,z,F,cm,lm,high.eq,high.w2,C,s]
  ·obtain B|B:=ubS (ubj a) (by decide) 0;obtain A|A:=ubV hb0 (by decide) 2;linarith only[x,L,D,n,M,E,cm,hg,high.eq,C,o,B,A];rcases h.bucket hg with P|⟨P,U⟩|⟨P,U⟩|⟨P,U⟩;linarith only[I,x,L,D,M,E,high.eq,high.w2,C,o,B,A,P];linarith only[x,L,D,n,M,E,high.eq,high.w2,C,o,B,P,U];linarith only[x,L,D,n,M,E,high.eq,high.w2,C,o,B,P,U];linarith only[x,L,D,n,M,E,cm,high.eq,high.w2,C,o,B,U];linarith only[F,o,B]
