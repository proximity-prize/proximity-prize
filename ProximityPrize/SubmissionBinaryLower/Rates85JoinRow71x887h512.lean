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
theorem uCRH:EvenRules53 512 ⟨9170945234,4130241303,-6155168893,2475753207,1788544950,-584855471,-2430304100,-181801621,596326042,5000,0,1800000006000,6000,0,0,0,0⟩:=by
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
  obtain ⟨⟨re,B,um,z,uv,av,uk,ur,ue,yn,K,ay,g,rb⟩,d,_,_,A,R,E,F,M,_,x,y,J,n,_,_,_,I0,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases h.vCases with C|⟨C,D0,L0,M0,N0,O0⟩
  ·obtain f|f:=h.byR74 170
   ·obtain W|W:=ubV hb0 (by decide) 2;linarith only[M,R,y,I0,n,F,hg,high.eq,f,W];linarith only[M,R,y,A,B,z,K,g,hg,lm,high.w2,f,W]
   ·rcases h.ueM high.toHigh53 with ⟨W,S⟩|W|⟨W,S,V,J0⟩|⟨W,S,V,J0⟩
    ·linarith only[x,E,A,F,B,K,g,hg,lm,high.eq,C,f,W]
    ·rcases h.bucket hg with O|⟨O,D⟩|⟨O,D⟩|⟨O,D⟩;obtain L|L:=ubS (ubj a) (by decide) 0;obtain I|I:=step53 k 341;obtain N|N:=ubV hb0 (by decide) 2;obtain Q|Q:=step53 w 614;linarith only[d,x,E,I0,A,B,z,hg,la,high.eq,C,L,Q];linarith only[d,R,A,F,B,z,hg,la,high.eq,W,L,N,Q];linarith only[R,y,ie,high.w5,f,O,I,N];obtain N|N:=ubV hb0 (by decide) 2;linarith only[d,M,E,A,B,z,high.eq,C,W,O,L,I,N];linarith only[d,x,E,A,B,z,high.eq,C,f,W,O,L,N];linarith only[K,W,L];linarith only[E,A,F,B,z,K,lm,la,high.eq,high.w2,C,O,D];linarith only[E,A,F,B,z,K,lm,la,high.eq,high.w2,C,O,D];linarith only[E,I0,A,F,B,z,K,g,lm,la,high.eq,C,D]
    ·obtain O|O:=ubV hb0 (by decide) 2;linarith only[M,E,R,A,F,J,B,K,g,hg,high.eq,S,O];rcases h.bucket hg with L|⟨L,F0⟩|⟨L,F0⟩|⟨L,F0⟩;linarith only[d,x,A,J,B,K,ie,lm,high.eq,C,V,O,L];linarith only[x,R,A,F,J,B,K,ie,high.eq,S,V,L,F0];linarith only[x,R,A,F,J,B,K,ie,high.eq,S,V,L,F0];linarith only[x,R,A,F,J,B,K,g,ie,high.eq,S,V,F0]
    ·rcases h.ubv high.toHigh53 with ⟨O,D⟩|⟨O,D,A0,G0⟩|⟨O,D,A0,G0⟩|⟨O,D,A0,G0,K0⟩|⟨O,D,A0,G0,K0⟩
     ·clear * - W O;omega
     ·obtain L|L:=step53 w 683;obtain I|I:=step53 k 341;linarith only[M,R,n,F,hg,high.eq,f,V,L,I];obtain N|N:=ubV hb0 (by decide) 2;linarith only[M,E,n,F,hg,high.eq,V,L,I,N];linarith only[M,E,A,J,B,K,g,hg,high.eq,C,S,L,N];rcases h.bucket hg with I|⟨I,P⟩|⟨I,P⟩|⟨I,P⟩;obtain N|N:=ubV hb0 (by decide) 2;linarith only[d,M,E,R,A,F,J,B,K,hg,high.eq,V,N];linarith only[d,E,A,J,B,K,high.eq,C,D,A0,L,I,N];linarith only[E,A,F,J,B,K,high.eq,C,S,D,A0,I,P];linarith only[E,A,F,J,B,K,high.eq,C,S,D,A0,I,P];linarith only[E,A,F,J,B,K,g,high.eq,C,S,D,A0,P]
     ·obtain L|L:=step53 a 2;rcases h.bucket hg with I|⟨I,P⟩|⟨I,P⟩|⟨I,P⟩;obtain N|N:=ubV hb0 (by decide) 2;linarith only[M,E,R,n,F,hg,high.eq,V,L,N];linarith only[d,E,A,J,B,K,high.eq,C,f,D,L,I,N];linarith only[M,E,A,F,J,B,K,lm,high.eq,C,S,I,P];linarith only[M,E,A,F,J,B,K,lm,high.eq,C,S,I,P];linarith only[M,E,A,F,J,B,K,g,lm,high.eq,C,S,P];obtain I|I:=ubS (ubj a) (by decide) 1;obtain N|N:=ubV hb0 (by decide) 2;linarith only[M,E,R,n,F,ay,hg,high.eq,V,I,N];rcases h.bucket hg with Q|⟨Q,o⟩|⟨Q,o⟩|⟨Q,o⟩;linarith only[d,E,A,J,B,ay,lm,high.eq,C,D,I,N,Q];linarith only[M,E,A,F,J,B,lm,high.eq,C,L,I,Q,o];linarith only[M,E,A,F,J,B,lm,high.eq,C,L,I,Q,o];linarith only[E,A,F,J,B,g,lm,high.eq,high.w5,C,L,I,o];obtain N|N:=h.byR74 171;linarith only[M,K,hg,lm,C,D,I,N];rcases h.bucket hg with Q|⟨Q,o⟩|⟨Q,o⟩|⟨Q,o⟩;obtain s|s:=step53 w 685;obtain t|t:=step53 k 342;obtain j|j:=step53 b 0;obtain l|l:=ubS (ubj a) (by decide) 2;obtain U|U:=ubV hb0 (by decide) 2;linarith only[M,E,R,n,F,ay,hg,high.eq,V,l,U];linarith only[ie,lm,high.w5,D,L,N,s,t,U];obtain U|U:=ubV hb0 (by decide) 2;linarith only[M,E,R,n,F,hg,high.eq,V,s,U];linarith only[ie,lm,high.w5,D,L,N,s,t,U];linarith only[M,A,C,D,j];obtain j|j:=ubV hb0 (by decide) 2;linarith only[M,E,n,F,hg,high.eq,V,s,t,j];linarith only[d,E,A,J,B,K,hg,high.eq,C,D,N,s,j];obtain t|t:=ubS (ubj a) (by decide) 3;obtain j|j:=step53 b 0;obtain l|l:=step53 k 342;linarith only[M,R,n,F,D,s,l];obtain U|U:=ubV hb0 (by decide) 2;linarith only[M,E,n,F,ay,V,s,t,l,U];linarith only[d,J,B,ay,high.eq,high.w5,C,D,Q,s,t,j,U];linarith only[M,A,C,D,j];obtain j|j:=h.byR74 172;linarith only[M,K,hg,high.eq,high.w5,C,D,t,j];obtain l|l:=step53 k 343;obtain U|U:=step53 b 0;obtain m|m:=ubV hb0 (by decide) 2;linarith only[M,R,y,n,F,hg,high.eq,V,l,m];linarith only[R,y,high.w5,D,Q,j,l,m];linarith only[M,A,C,D,U];obtain U|U:=h.byR74 173;obtain m|m:=ubV hb0 (by decide) 2;linarith only[M,s,l,U,m];linarith only[d,E,A,J,B,K,high.eq,high.w5,C,D,Q,j,m];obtain m|m:=ubS (ubj a) (by decide) 6;obtain B0|B0:=ubV hb0 (by decide) 2;linarith only[M,E,n,F,ay,V,s,l,m,B0];linarith only[d,E,A,J,B,ay,high.eq,C,D,Q,U,m,B0];obtain B0|B0:=step53 k 344;obtain E0|E0:=step53 b 0;obtain H0|H0:=ubV hb0 (by decide) 2;linarith only[M,R,y,n,F,hg,high.eq,V,B0,H0];linarith only[R,y,high.w5,D,Q,U,B0,H0];linarith only[M,A,C,D,E0];obtain E0|E0:=ubV hb0 (by decide) 2;linarith only[d,M,E,R,A,F,J,B,K,hg,high.eq,V,E0];linarith only[d,E,A,J,B,K,high.eq,high.w5,C,D,Q,m,E0];linarith only[E,A,F,J,B,K,high.eq,high.w5,C,D,I,Q,o];linarith only[E,A,F,J,B,K,high.eq,high.w5,C,D,I,Q,o];linarith only[E,A,F,J,B,K,g,high.eq,high.w5,C,D,I,o]
     ·obtain L|L:=ubV hb0 (by decide) 2;linarith only[R,y,F,J,B,K,g,hg,ie,hw,high.eq,D,L];rcases h.bucket hg with I|⟨I,P⟩|⟨I,P⟩|⟨I,P⟩;linarith only[d,x,A,J,B,K,ie,lm,high.eq,high.w5,C,L,I];linarith only[E,A,F,J,B,K,lm,high.eq,C,S,D,I,P];linarith only[E,A,F,J,B,K,lm,high.eq,C,S,D,I,P];linarith only[E,A,F,J,B,K,g,lm,high.eq,C,S,D,P]
     ·obtain L|L:=ubV hb0 (by decide) 2;linarith only[R,y,F,J,B,K,g,hg,ie,hw,high.eq,D,L];rcases h.bucket hg with I|⟨I,P⟩|⟨I,P⟩|⟨I,P⟩;linarith only[d,x,A,J,B,K,ie,lm,high.eq,high.w5,C,L,I];linarith only[E,A,F,J,B,K,lm,high.eq,C,S,D,I,P];linarith only[E,A,F,J,B,K,lm,high.eq,C,S,D,I,P];linarith only[E,A,F,J,B,K,g,lm,high.eq,C,S,D,P]
  ·obtain f|f:=ubS (ubj a) (by decide) 0;obtain W|W:=ubV hb0 (by decide) 2;linarith only[M,E,A,F,J,B,g,hg,high.eq,C,D0,f,W];rcases h.bucket hg with O|⟨O,D⟩|⟨O,D⟩|⟨O,D⟩;linarith only[d,M,E,A,J,B,high.eq,high.w2,C,D0,f,W,O];linarith only[M,E,A,F,J,B,high.eq,high.w2,C,D0,f,O,D];linarith only[M,E,A,F,J,B,high.eq,high.w2,C,D0,f,O,D];linarith only[M,E,A,F,J,B,g,high.eq,high.w2,C,D0,f,D];linarith only[K,D0,f]
