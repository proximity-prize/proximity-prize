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
theorem uCRF:EvenRules53 128 ⟨9170945234,4130241303,-6155168893,2475753207,1788544950,-584855471,-2430304100,-181801621,596326042,5000,0,1800000006000,6000,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.oddLimit,un,ut,ezr,erz]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨S,D,g,L,j,l,m,n,o,s,U,t,x,y⟩,E,_,_,F,R,I,M,K,_,_,d,N,_,_,f,_,_,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases h.vCases with C|⟨C,O,P,Q,V,W⟩;obtain B|B:=step53 k 0;obtain A|A:=ubV hb0 (by decide) 0;linarith only[E,R,f,F,M,h.oddLimit,S,D,L,hg,B,A];linarith only[R,d,hw,B,A];obtain A|A:=h.byR74 0;linarith only[E,K,I,F,h.oddLimit,D,L,hg,hw,C,B,A];linarith only[E,K,I,F,M,h.oddLimit,D,L,hg,hw,C,A];obtain B|B:=ubS (ubj a) (by decide) 0;obtain A|A:=step53 k 2;linarith only[E,K,I,F,N,D,hg,C,P,Q,B,A];obtain J|J:=h.byR74 0;linarith only[E,K,I,F,N,D,hg,hw,C,B,A,J];linarith only[E,I,F,M,N,D,hg,ie,hw,C,B,J];linarith only[U,O,B]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,A,um,ut,uv,av,uk,ur,ue,yn,I,z,o,rb⟩,Q,_,_,B,R,J,L,N,_,x,y,E,s,_,_,_,I0,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases h.vCases with D|⟨D,E0,L0,M0,N0,O0⟩
  ·obtain m|m:=h.byR74 42
   ·obtain n|n:=ubV hb0 (by decide) 2;linarith only[N,R,y,I0,s,L,hg,high.eq,m,n];linarith only[N,R,y,B,A,ut,I,o,hg,lm,high.w2,m,n]
   ·rcases h.ueM high.toHigh53 with ⟨n,g⟩|n|⟨n,g,l,J0⟩|⟨n,g,l,J0⟩
    ·linarith only[x,J,B,L,A,I,o,hg,lm,high.eq,D,m,n]
    ·rcases h.bucket hg with S|⟨S,K⟩|⟨S,K⟩|⟨S,K⟩;obtain F|F:=ubS (ubj a) (by decide) 0;obtain C|C:=step53 k 85;obtain M|M:=ubV hb0 (by decide) 2;obtain O|O:=step53 r 102;linarith only[Q,R,I0,L,A,ut,hg,ie,la,high.eq,F,M,O];linarith only[Q,N,J,R,B,L,A,ut,hg,F,M,O];linarith only[R,y,ie,high.w5,m,S,C,M];obtain M|M:=ubV hb0 (by decide) 2;linarith only[Q,N,J,B,A,ut,high.eq,D,n,S,F,C,M];linarith only[Q,x,J,B,A,ut,high.eq,D,m,n,S,F,M];linarith only[I,n,F];linarith only[J,B,L,A,ut,I,lm,la,high.eq,high.w2,D,S,K];linarith only[J,B,L,A,ut,I,lm,la,high.eq,high.w2,D,S,K];linarith only[J,I0,B,L,A,ut,I,o,lm,la,high.eq,D,K]
    ·obtain S|S:=ubV hb0 (by decide) 2;linarith only[N,J,R,B,L,E,A,I,o,hg,high.eq,g,S];rcases h.bucket hg with F|⟨F,G0⟩|⟨F,G0⟩|⟨F,G0⟩;linarith only[Q,x,B,E,A,I,ie,lm,high.eq,D,l,S,F];linarith only[x,R,B,L,E,A,I,ie,high.eq,g,l,F,G0];linarith only[x,R,B,L,E,A,I,ie,high.eq,g,l,F,G0];linarith only[x,R,B,L,E,A,I,o,ie,high.eq,g,l,G0]
    ·rcases h.ubv high.toHigh53 with ⟨S,K⟩|⟨S,K,B0,C0⟩|⟨S,K,B0,C0⟩|⟨S,K,B0,C0,K0⟩|⟨S,K,B0,C0,K0⟩
     ·clear * - n S;omega
     ·obtain F|F:=step53 w 171;obtain C|C:=step53 k 85;linarith only[N,R,s,L,hg,high.eq,m,l,F,C];obtain M|M:=ubV hb0 (by decide) 2;linarith only[N,J,s,L,hg,high.eq,l,F,C,M];linarith only[N,J,B,E,A,I,o,hg,high.eq,D,g,F,M];rcases h.bucket hg with C|⟨C,V⟩|⟨C,V⟩|⟨C,V⟩;obtain M|M:=ubV hb0 (by decide) 2;linarith only[Q,N,J,R,B,L,E,A,I,hg,high.eq,l,M];linarith only[Q,J,B,E,A,I,high.eq,D,K,B0,F,C,M];linarith only[J,B,L,E,A,I,high.eq,D,g,K,B0,C,V];linarith only[J,B,L,E,A,I,high.eq,D,g,K,B0,C,V];linarith only[J,B,L,E,A,I,o,high.eq,D,g,K,B0,V]
     ·obtain F|F:=step53 a 2;rcases h.bucket hg with C|⟨C,V⟩|⟨C,V⟩|⟨C,V⟩;obtain M|M:=ubV hb0 (by decide) 2;linarith only[N,J,R,s,L,hg,high.eq,l,F,M];linarith only[Q,J,B,E,A,I,high.eq,D,m,K,F,C,M];linarith only[N,J,B,L,E,A,I,lm,high.eq,D,g,C,V];linarith only[N,J,B,L,E,A,I,lm,high.eq,D,g,C,V];linarith only[N,J,B,L,E,A,I,o,lm,high.eq,D,g,V];obtain C|C:=ubS (ubj a) (by decide) 1;obtain M|M:=ubV hb0 (by decide) 2;linarith only[N,J,R,s,L,z,hg,high.eq,l,C,M];rcases h.bucket hg with O|⟨O,t⟩|⟨O,t⟩|⟨O,t⟩;linarith only[Q,J,B,E,A,z,lm,high.eq,D,K,C,M,O];linarith only[N,J,B,L,E,A,lm,high.eq,D,F,C,O,t];linarith only[N,J,B,L,E,A,lm,high.eq,D,F,C,O,t];linarith only[J,B,L,E,A,o,lm,high.eq,high.w5,D,F,C,t];obtain M|M:=h.byR74 43;linarith only[N,I,hg,lm,D,K,C,M];rcases h.bucket hg with O|⟨O,t⟩|⟨O,t⟩|⟨O,t⟩;obtain j|j:=step53 w 173;obtain U|U:=step53 k 86;obtain P|P:=step53 b 0;obtain d|d:=ubS (ubj a) (by decide) 2;obtain W|W:=ubV hb0 (by decide) 2;linarith only[N,J,R,s,L,z,hg,high.eq,l,d,W];linarith only[ie,lm,high.w5,K,F,M,j,U,W];obtain W|W:=ubV hb0 (by decide) 2;linarith only[N,J,R,s,L,hg,high.eq,l,j,W];linarith only[ie,lm,high.w5,K,F,M,j,U,W];linarith only[N,B,D,K,P];obtain P|P:=ubV hb0 (by decide) 2;linarith only[N,J,s,L,hg,high.eq,l,j,U,P];linarith only[Q,J,B,E,A,I,hg,high.eq,D,K,M,j,P];obtain U|U:=ubS (ubj a) (by decide) 3;obtain P|P:=step53 k 86;linarith only[N,R,s,L,K,j,P];obtain d|d:=ubV hb0 (by decide) 2;linarith only[N,J,s,L,z,l,j,U,P,d];linarith only[Q,B,E,A,high.w5,D,K,M,O,j,U,d];obtain P|P:=h.byR74 44;linarith only[N,I,hg,high.eq,high.w5,D,K,U,P];obtain d|d:=step53 k 87;obtain W|W:=step53 b 0;obtain f|f:=ubV hb0 (by decide) 2;linarith only[N,R,y,s,L,hg,high.eq,l,d,f];linarith only[R,y,high.w5,K,O,P,d,f];linarith only[N,B,D,K,W];obtain W|W:=h.byR74 45;obtain f|f:=ubV hb0 (by decide) 2;linarith only[N,j,d,W,f];linarith only[Q,J,B,E,A,I,high.eq,high.w5,D,K,O,P,f];obtain f|f:=ubS (ubj a) (by decide) 6;obtain D0|D0:=ubV hb0 (by decide) 2;linarith only[N,J,s,L,z,l,j,d,f,D0];linarith only[Q,J,B,E,A,z,high.eq,D,K,O,W,f,D0];obtain D0|D0:=step53 k 88;obtain F0|F0:=step53 b 0;obtain H0|H0:=ubV hb0 (by decide) 2;linarith only[N,R,y,s,L,hg,high.eq,l,D0,H0];linarith only[R,y,high.w5,K,O,W,D0,H0];linarith only[N,B,D,K,F0];obtain F0|F0:=ubV hb0 (by decide) 2;linarith only[Q,N,J,R,B,L,E,A,I,hg,high.eq,l,F0];linarith only[Q,J,B,E,A,I,high.eq,high.w5,D,K,O,f,F0];linarith only[J,B,L,E,A,I,high.eq,high.w5,D,K,C,O,t];linarith only[J,B,L,E,A,I,high.eq,high.w5,D,K,C,O,t];linarith only[J,B,L,E,A,I,o,high.eq,high.w5,D,K,C,t]
     ·obtain F|F:=ubV hb0 (by decide) 2;linarith only[R,y,L,E,A,I,o,hg,ie,hw,high.eq,K,F];rcases h.bucket hg with C|⟨C,V⟩|⟨C,V⟩|⟨C,V⟩;obtain M|M:=h.byR74 43;linarith only[Q,B,E,A,I,ie,lm,high.eq,high.w5,D,F,C,M];obtain O|O:=ubS (ubj a) (by decide) 2;linarith only[Q,x,J,B,E,A,z,high.eq,D,F,C,M,O];obtain j|j:=step53 p 809;obtain U|U:=step53 r 88;linarith only[R,I,hg,ie,high.eq,high.w5,M,O,U];obtain P|P:=ubS (ubj a) (by decide) 3;linarith only[R,z,ie,high.eq,high.w5,C0,F,C,j,U,P];linarith only[Q,B,E,A,I,ie,high.eq,high.w5,D,C0,F,C,j,P];obtain U|U:=step53 w 173;linarith only[Q,J,B,E,A,I,hg,high.eq,D,K,F,O,U];obtain P|P:=h.byR74 44;linarith only[Q,B,E,A,I,ie,high.eq,high.w5,D,F,C,U,P];obtain d|d:=ubS (ubj a) (by decide) 4;linarith only[Q,x,B,E,A,ie,high.w5,D,F,C,P,d];obtain W|W:=h.byR74 45;linarith only[Q,B,E,A,I,ie,high.eq,high.w5,D,F,C,d,W];obtain f|f:=step53 k 107;linarith only[R,y,ie,high.w5,F,C,W,f];linarith only[Q,x,B,E,A,I,ie,high.eq,high.w5,D,F,C,f];linarith only[J,B,L,E,A,I,lm,high.eq,D,g,K,C,V];linarith only[J,B,L,E,A,I,lm,high.eq,D,g,K,C,V];linarith only[J,B,L,E,A,I,o,lm,high.eq,D,g,K,V]
     ·obtain F|F:=ubV hb0 (by decide) 2;linarith only[R,y,L,E,A,I,o,hg,ie,hw,high.eq,K,F];rcases h.bucket hg with C|⟨C,V⟩|⟨C,V⟩|⟨C,V⟩;obtain M|M:=h.byR74 43;linarith only[Q,B,E,A,I,ie,lm,high.eq,high.w5,D,F,C,M];obtain O|O:=ubS (ubj a) (by decide) 2;linarith only[Q,x,J,B,E,A,z,high.eq,D,F,C,M,O];obtain j|j:=step53 p 809;obtain U|U:=step53 r 88;linarith only[R,I,hg,ie,high.eq,high.w5,M,O,U];obtain P|P:=ubS (ubj a) (by decide) 3;linarith only[R,z,ie,high.eq,high.w5,C0,F,C,j,U,P];linarith only[Q,B,E,A,I,ie,high.eq,high.w5,D,C0,F,C,j,P];obtain U|U:=step53 w 173;linarith only[Q,J,B,E,A,I,hg,high.eq,D,K,F,O,U];obtain P|P:=h.byR74 44;linarith only[Q,B,E,A,I,ie,high.eq,high.w5,D,F,C,U,P];obtain d|d:=ubS (ubj a) (by decide) 4;linarith only[Q,x,B,E,A,ie,high.w5,D,F,C,P,d];obtain W|W:=h.byR74 45;linarith only[Q,B,E,A,I,ie,high.eq,high.w5,D,F,C,d,W];obtain f|f:=step53 k 107;linarith only[R,y,ie,high.w5,F,C,W,f];linarith only[Q,x,B,E,A,I,ie,high.eq,high.w5,D,F,C,f];linarith only[J,B,L,E,A,I,lm,high.eq,D,g,K,C,V];linarith only[J,B,L,E,A,I,lm,high.eq,D,g,K,C,V];linarith only[J,B,L,E,A,I,o,lm,high.eq,D,g,K,V]
  ·obtain m|m:=ubS (ubj a) (by decide) 0;obtain n|n:=ubV hb0 (by decide) 2;linarith only[N,J,B,L,E,A,o,hg,high.eq,D,E0,m,n];rcases h.bucket hg with S|⟨S,K⟩|⟨S,K⟩|⟨S,K⟩;linarith only[Q,N,J,B,E,A,high.eq,high.w2,D,E0,m,n,S];linarith only[N,J,B,L,E,A,high.eq,high.w2,D,E0,m,S,K];linarith only[N,J,B,L,E,A,high.eq,high.w2,D,E0,m,S,K];linarith only[N,J,B,L,E,A,o,high.eq,high.w2,D,E0,m,K];linarith only[I,E0,m]
