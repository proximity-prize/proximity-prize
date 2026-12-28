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
theorem uBRh:Rules53 .g 128 ⟨303488856887373598110081999797379607785566208,303488856887373598110081999797379607785566208,-332994717973646031259673305333235958542496256,-14019345778968587444217415865550108300478104,180516704765791603074054068532168087571726232,-166497358986823015629836652666617979271248128,-14019345778968587444217415865550108300478104,0,33414598861862890066504135867614514935827532,349855210022944564488011194210868158975027712,8430246024649266614168944438816100216265728,12501671661553741967602809650744330434348608,-90455414318574207991056233351179523253837222,0,9088858995324990568400893223098608045661488,4021596139060876812319702542412646060424607,4670576657787957253388172536838572543324161⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,un,um,J,m,av,uk,ur,ue,yn,ya,ay,cm,rb⟩,D,_,E,_,x,R,L0,_,F,K,U,d,M0,P0,V,P,_,D0,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨B,C,N0,O0⟩|⟨B,C⟩|⟨B,C⟩|⟨B,C⟩|⟨B,C⟩
  ·linarith only[ezr,D,B,R,P0,d,un,C,N0,O0]
  ·rcases h.fix with I|⟨I,G0,Q0⟩
   ·rcases h.noGPay with Q|⟨Q,W⟩|Q
    ·linarith only[hz.hw,K,az,Q,M0,x,U,L0,B]
    ·clear * - Q I;omega
    ·rcases h.ucJ with ⟨s,l⟩|⟨s,l⟩|⟨s,l,t,S⟩|⟨s,l,t,S⟩|⟨s,l,t,S⟩|⟨s,l,t,S⟩|⟨s,l,t,S⟩
     ·clear * - s I;omega
     ·linarith only[Q,P,ez,ezr,U,D,l,d,J,E,F,C,R,B]
     ·rcases h.ucM with O|O|O|O|⟨O,f⟩|O|O|O;clear * - O I;omega;clear * - O l;omega;linarith only[S,ezr,K,erz,D,hz.hw,R,V,J,E,F,C,O,B];obtain A|A:=step53 r 21;obtain N|N:=h.byR74 10;linarith only[O,K,D,hz.hw,N,erz,I,J,E,F,C,P,B];linarith only[K,N,A];linarith only[O,D0,A,D,erz,Q,K,I,J,E,F,C,U,B];linarith only[J,D,d,P,f,ezr,erz,E,F,C,K,B];linarith only[O,I,S,ezr,t,D,erz,K,J,E,F,C,B];linarith only[O,d,D,K,erz,ezr,J,E,F,C,P,B];linarith only[O,erz,P,x,D,K,d,J,E,F,C,ezr,B]
     ·rcases h.vCases with O|⟨O,f,H0,I0,J0,K0⟩
      ·rcases h.zero67 with A|A|A|⟨A,n⟩|A|A|A;clear * - A I;omega;clear * - l A;omega;rcases h.ucM with N|N|N|N|⟨N,B0⟩|N|N|N;clear * - I N;omega;clear * - l N;omega;linarith only[V,J,K,erz,D,R,A,I,x,E,F,C,N,B];linarith only[N,x,R,S,erz,D,P,I,J,E,F,C,K,B];linarith only[V,B0,erz,D,O,P,I,J,E,F,C,K,B];linarith only[N,t,K,ezr,D,O,erz,I,J,E,F,C,B];linarith only[N,erz,K,P,D,V,O,I,J,E,F,C,B];linarith only[N,K,P,D,V,erz,I,J,E,F,C,O,B];linarith only[P,n,erz,D,ezr,K,d,J,E,F,C,B];linarith only[S,A,K,V,D,ezr,av,erz,d,J,E,F,C,B];linarith only[A,erz,K,D,ezr,P,d,J,E,F,C,B];linarith only[A,erz,P,K,D,ezr,V,I,J,E,F,C,B]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv O
       rcases h.zero67 with A|A|A|⟨A,n⟩|A|A|A;clear * - A I;omega;clear * - A l;omega;linarith only[S,vr,R,U,D,ez,A,m,J,E,F,C,f,B];linarith only[S,n,ez,vr,D,R,U,m,J,E,F,C,f,B];linarith only[S,A,ez,vr,D,R,U,m,J,E,F,C,f,B];linarith only[A,vr,ez,U,D,R,S,m,J,E,F,C,f,B];linarith only[A,vr,S,ez,D,R,U,m,J,E,F,C,f,B]
     ·linarith only[S,I,ez,t,D,erz,K,m,J,E,F,C,av,B]
     ·rcases h.vCases with O|⟨O,f,H0,I0,J0,K0⟩
      ·rcases h.zero67 with A|A|A|⟨A,n⟩|A|A|A;clear * - A I;omega;clear * - A l;omega;rcases h.ucM with N|N|N|N|⟨N,B0⟩|N|N|N;clear * - I N;omega;clear * - N l;omega;linarith only[V,R,I,K,D,hz.hw,A,J,erz,E,F,C,N,B];linarith only[S,N,R,x,K,D,P,I,J,E,F,C,erz,B];linarith only[ezr,B0,K,D,P,erz,d,J,E,F,C,B];linarith only[S,N,K,V,O,D,erz,R,I,J,E,F,C,B];linarith only[N,V,O,P,K,D,erz,I,J,E,F,C,B];linarith only[N,erz,P,K,D,V,I,J,E,F,C,O,B];linarith only[n,erz,K,D,P,ezr,d,J,E,F,C,B];linarith only[S,A,K,O,V,D,erz,R,I,J,E,F,C,B];linarith only[A,O,V,D,erz,P,I,J,E,F,C,K,B];linarith only[A,ezr,V,D,erz,P,I,J,E,F,C,K,B]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv O
       rcases h.zero67 with A|A|A|⟨A,n⟩|A|A|A;clear * - A I;omega;clear * - A l;omega;linarith only[S,R,O,ezr,D,vr,A,K,d,E,F,C,f,B];linarith only[S,n,vr,ez,D,R,K,m,J,E,F,C,f,B];linarith only[S,A,ez,vr,D,R,U,m,J,E,F,C,f,B];linarith only[A,vr,ez,U,D,R,S,m,J,E,F,C,f,B];linarith only[A,vr,ez,U,D,R,S,m,J,E,F,C,f,B]
     ·rcases h.vCases with O|⟨O,f,H0,I0,J0,K0⟩
      ·rcases h.zero67 with A|A|A|⟨A,n⟩|A|A|A;clear * - A I;omega;clear * - A l;omega;rcases h.ucM with N|N|N|N|⟨N,B0⟩|N|N|N;clear * - N I;omega;clear * - N l;omega;linarith only[V,R,I,hz.hw,D,N,A,J,K,E,F,C,erz,B];linarith only[S,N,x,K,D,P,I,J,E,F,C,erz,B];linarith only[B0,J,D,K,erz,ezr,P,d,E,F,C,B];linarith only[S,N,K,erz,O,D,V,I,J,E,F,C,B];linarith only[N,V,K,D,O,erz,I,J,E,F,C,P,B];linarith only[N,V,K,O,D,erz,I,J,E,F,C,P,B];linarith only[n,J,K,D,ezr,erz,P,d,E,F,C,B];linarith only[S,A,K,ezr,D,erz,V,I,J,E,F,C,B];linarith only[A,V,K,O,D,erz,I,J,E,F,C,P,B];linarith only[A,V,P,ezr,D,erz,I,J,E,F,C,K,B]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv O
       rcases h.zero67 with A|A|A|⟨A,n⟩|A|A|A;clear * - A I;omega;clear * - A l;omega;linarith only[S,R,K,ezr,D,vr,A,d,un,E,F,C,f,B];linarith only[S,n,vr,ez,D,R,K,m,J,E,F,C,f,B];linarith only[S,A,ez,vr,D,R,U,m,J,E,F,C,f,B];linarith only[A,U,ez,vr,D,R,S,m,J,E,F,C,f,B];linarith only[A,U,ez,vr,D,R,S,m,J,E,F,C,f,B]
   ·rcases h.cash67 with Q|⟨Q,W⟩;clear * - I Q;omega;linarith only[D0,hz.hw,V,ur,h.oddLimit,D,erz,W,K,av,E,F,C,yn,B]
  ·rcases h.noGPay with I|⟨I,G0⟩|I;linarith only[L0,hz.hw,K,az,I,M0,x,U,B];rcases h.cash67 with Q|⟨Q,W⟩;clear * - I Q;omega;linarith only[D0,hz.hw,V,ur,h.oddLimit,D,erz,W,K,av,E,F,C,yn,B];rcases h.ucJ with ⟨Q,W⟩|⟨Q,W⟩|⟨Q,W,o,j⟩|⟨Q,W,o,j⟩|⟨Q,W,o,j⟩|⟨Q,W,o,j⟩|⟨Q,W,o,j⟩;linarith only[W,hz.hw,ez,az,V,D,U,I,erz,E,F,C,ezr,B];linarith only[I,P,ez,ezr,U,D,W,d,J,E,F,C,R,B];linarith only[j,erz,K,U,D,hz.hw,P,Q,J,E,F,C,I,B];linarith only[j,ezr,ez,I,D,R,U,d,un,E,F,C,P,B];linarith only[j,Q,ez,o,D,erz,K,m,J,E,F,C,av,B];linarith only[j,I,ez,R,D,ezr,U,d,J,E,F,C,P,B];linarith only[j,I,ez,R,D,ezr,U,d,J,E,F,C,P,B]
  ·rcases h.noGPay with I|⟨I,G0⟩|I;linarith only[L0,hz.hw,K,az,I,M0,x,U,B];rcases h.cash67 with Q|⟨Q,W⟩;clear * - I Q;omega;linarith only[D0,hz.hw,V,ur,h.oddLimit,D,erz,W,K,av,E,F,C,yn,B];rcases h.ucJ with ⟨Q,W⟩|⟨Q,W⟩|⟨Q,W,o,j⟩|⟨Q,W,o,j⟩|⟨Q,W,o,j⟩|⟨Q,W,o,j⟩|⟨Q,W,o,j⟩;linarith only[W,hz.hw,ez,az,V,D,U,I,erz,E,F,C,ezr,B];linarith only[I,P,ez,ezr,U,D,W,d,J,E,F,C,R,B];linarith only[j,erz,K,U,D,hz.hw,P,Q,J,E,F,C,I,B];linarith only[j,ezr,ez,I,D,R,U,d,un,E,F,C,P,B];linarith only[j,Q,ez,o,D,erz,K,m,J,E,F,C,av,B];linarith only[j,I,ez,R,D,ezr,U,d,J,E,F,C,P,B];linarith only[j,I,ez,R,D,ezr,U,d,J,E,F,C,P,B]
  ·linarith only[ez,kwz,U,D,R,P0,m,J,E,F,C,B]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,un,t,J,j,O,d,ur,ue,yn,ya,ay,l,rb⟩,S,_,C,_,n,W,D0,f,D,A0,I,G0,E0,s,_,_,I0,U,_,V⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨P,A⟩|⟨P,A⟩|⟨P,A,x⟩|⟨P,A,x⟩|⟨P,A⟩;rcases h.fix with B|⟨B,C0,F0⟩;rcases hf with E|E;obtain K|K:=h.byR74 127;obtain N|N:=step53 p 5069;obtain F|F:=step53 w (-1286);linarith only[n,I0,U,N,ie,I,V,F];obtain R|R:=ubV hb0 (by decide) (-49);linarith only[f,V,n,K,I,F,R];linarith only[U,E,n,V,K,S,O,I,R,B,J,C,D,A,hg];obtain F|F:=step53 w (-1286);obtain R|R:=ubS (ubj a) (by decide) 0;obtain m|m:=step53 p 5073;linarith only[V,K,lf,I,m,n,F,B,d,f];obtain Q|Q:=ubV hb0 (by decide) (-49);linarith only[lf,ie,I,J,K,E,S,l,B,d,C,D,A,Q];linarith only[K,E,ie,lf,J,I,S,Q,hg,F,B,C,D,A];obtain m|m:=step53 p 5074;obtain Q|Q:=ubV hb0 (by decide) (-49);linarith only[m,f,R,V,ya,K,n,U,I,Q];linarith only[n,lf,Q,I,F,B,J,m];obtain Q|Q:=ubV hb0 (by decide) (-49);linarith only[lf,ie,J,S,K,E,l,B,d,C,D,A,I,Q];linarith only[K,E,ie,lf,Q,I,S,hg,F,B,J,C,D,A];obtain R|R:=ubV hb0 (by decide) (-49);linarith only[f,n,K,F,V,I,R];linarith only[E,f,R,K,S,I,hg,B,J,C,D,A,N];rcases h.bucket hg with N|⟨N,o⟩|⟨N,o⟩|⟨N,o⟩;obtain F|F:=ubV hb0 (by decide) (-49);linarith only[l,U,f,B,ie,N,O,W,lf,d,J,C,D,A,F];linarith only[O,l,B,N,ie,U,W,F,V,J,C,D,A,K];linarith only[d,N,o,V,U,E,ie,O,I,lf,j,B,C,D,A];linarith only[O,o,f,V,ie,E,U,d,lf,j,B,C,D,A,N];linarith only[O,f,V,ie,o,E,U,d,lf,j,B,C,D,A,N];linarith only[P,E,ie,D0,W,S,E0,A0,O,s,G0,un,C,D,A,hg];rcases hf with E|E;linarith only[ie,E,F0,t,C0,U,S,O,A0,s,C,D,A,d,hg];linarith only[A0,E,D0,P,C0,B,S,E0,O,W,s,un,C,D,A,hg];rcases hf with B|B;linarith only[P,I,W,S,ie,B,s,j,J,C,D,A,hg];linarith only[D0,P,ie,A0,W,S,E0,O,B,s,G0,un,C,D,A,hg];linarith only[s,ie,her,gr,j,l,W,J,C,D,x,t,P];linarith only[hw,U,ie,j,her,gr,J,l,O,W,C,D,x,t,P];linarith only[hw,U,ie,j,her,gr,O,l,W,J,C,D,A,t,P]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨j,N,m,K,O,P,n,f,l,o,s,t,W,x⟩,J,_,_,_,_,D,R,_,_,S,d,U,V,E,_,_,_,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain F|F:=h.step hg
  ·specialize eqn F
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨B,C⟩|⟨B,C,Q,I⟩|⟨B,C,Q,I⟩|⟨B,C,Q⟩;rcases nu with A|A;linarith only[hk,S,R,D,A,J,V,ie,P,E,U,N,B,hX,C,lmu,hg];linarith only[hk,d,D,A,J,ie,E,O,K,B,hX,C,lmu,hg];rcases nu with A|A;linarith only[hk,S,R,D,A,J,V,ie,P,E,U,N,I,B,hg,xmu,C];linarith only[hk,d,D,A,J,ie,E,O,K,I,B,hg,xmu,C];rcases nu with A|A;linarith only[hk,S,R,D,B,J,V,ie,P,E,U,N,hg,A,xmu,lmu,I];linarith only[hk,d,D,B,J,ie,E,O,K,hg,A,xmu,lmu,I];linarith only[f,j,hk,ie,F,D,E,l,K,C,W,B,Q]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with A|A;linarith only[hk,S,R,D,A,P,V,ie,W,E,U,N,y,hX,xmu,lmu,F];linarith only[hk,D,A,ie,W,E,f,K,y,rv,xmu,lmu,O,F]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,un,um,P,uv,f,uk,ur,ue,yn,ya,ay,K,rb⟩,s,_,R,_,V,O,t,K0,E,Q,L0,M0,x,j,_,_,A0,l,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with D|⟨D,B0⟩|⟨D,B0⟩|⟨D,B0⟩
  ·specialize one D
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨A,B,F,I0⟩|⟨A,B,F⟩|⟨A,B,F⟩|⟨A,B⟩|⟨A,B,F,I0⟩|⟨A,B,F⟩|⟨A,B,F,_⟩|⟨A,B⟩
   ·linarith only[hw,high.eq,x,L0,V,t,A0,A,hg]
   ·linarith only[V,A0,L0,A,x,hw,t,high.eq,hg]
   ·linarith only[hw,V,P,f,ie,t,s,x,A0,hg,high.eq,j,B,E,F,A]
   ·linarith only[ie,high.eq,t,Q,O,s,x,f,hg,j,M0,un,R,E,B,A]
   ·linarith only[x,high.eq,t,Q,O,s,ie,j,hg,f,M0,un,B,F,I0,A]
   ·obtain C|C:=step53 r 89;linarith only[V,t,C,A0,high.eq,s,x,j,hg,ie,f,P,R,B,F,A];rcases h.vCases with N|⟨N,S,N0,O0,P0,Q0⟩;rcases h.uCases with U|⟨U,F0,J0,R0,S0⟩;linarith only[Q,O,C,U,D,N,K,j,P,R,B,F,A];linarith only[O,high.eq,t,J0,x,s,N,hg,j,F0,um,R,B,F,Q,A];linarith only[ie,high.eq,O,t,S,j,s,f,x,hg,N,P,R,B,F,A]
   ·rcases h.ubv high with ⟨C,I⟩|⟨C,I,W,J⟩|⟨C,I,W,J⟩|⟨C,I,W,J,C0⟩|⟨C,I,W,J,C0⟩;rcases h.cash67 with N|⟨N,S⟩;clear * - C N;omega;obtain U|U:=h.byR74 42;linarith only[V,A0,K0,high.w2,lm,s,l,S,L0,U,f,B,E,F,A];rcases h.uCases with d|⟨d,W0,T0,X0,Y0⟩;obtain m|m:=h.byT74 42;obtain n|n:=step53 k 106;linarith only[V,K,high.eq,n,ie,U,D,lm,S,m,d,B,E,F,A];linarith only[m,O,ie,U,high.eq,D,high.w2,S,n,d,B,E,F,A,K];obtain n|n:=step53 k 106;linarith only[n,U,V,K,lm,D,ie,S,d,l,B,E,F,high.eq,A];rcases h.vCases with G0|⟨G0,Z0,A1,B1,U0,C1⟩;obtain H0|H0:=step53 T 174;obtain o|o:=h.byT74 43;linarith only[n,o,K,Q,U,G0,D,high.eq,S,d,B,E,F,O,A];linarith only[H0,o,un];obtain o|o:=h.byT74 43;linarith only[d,o,H0];linarith only[n,d,K,U,Q,O,D,G0,l,o,B,E,F,high.eq,A];linarith only[U0,m,un];obtain m|m:=h.byR74 43;linarith only[high.eq,K,T0,ie,m,D,l,S,lm,d,B,E,F,uv,A];linarith only[l,K,high.eq,high.w5,O,D,ie,S,uv,Q,B,E,F,m,A];obtain N|N:=h.byR74 42;linarith only[J,f,lm,I,high.eq,s,hg,K0,M0,un,B,E,F,N,A];rcases h.vCases with U|⟨U,F0,J0,R0,S0,D1⟩;obtain d|d:=step53 p 399;linarith only[J,high.eq,U,d,ie,D,I,K,C,P,B,E,F,N,A];linarith only[Q,O,N,D,K,d,ie,C,P,B,E,F,A];linarith only[J,high.eq,high.w2,U,O,D,ie,K,uv,P,B,E,F,F0,A];rcases h.vCases with N|⟨N,S,N0,O0,P0,Q0⟩;linarith only[J,K,high.w5,lm,D,O,I,N,C,P,B,E,F,high.eq,A];linarith only[O,W,high.w2,K0,N,S];linarith only[J,V,K,high.eq,lm,I,D,Q,C,P,B,E,F,ie,A];linarith only[J,Q,V,I,high.eq,D,K,lm,C,P,B,E,F,ie,A]
   ·rcases se D A with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.ubv high with ⟨C,I⟩|⟨C,I,W,J⟩|⟨C,I,W,J⟩|⟨C,I,W,J,C0⟩|⟨C,I,W,J,C0⟩;rcases h.cash67 with N|⟨N,S⟩;clear * - C N;omega;linarith only[l,K,high.eq,ie,O,D,lm,S,high.w2,Q,f,R,E,y7,A];linarith only[J,high.eq,O,I,Q,D,K,V,C,P,R,E,y7,high.w2,A];linarith only[J,O,K,high.w5,high.w2,D,ie,C,uv,P,R,E,y7,high.eq,A];linarith only[J,V,Q,high.eq,lm,D,I,K,C,P,R,E,y7,ie,A];linarith only[J,V,K,I,Q,D,high.eq,lm,C,P,R,E,y7,ie,A]
    ·rcases h.ubv high with ⟨C,I⟩|⟨C,I,W,J⟩|⟨C,I,W,J⟩|⟨C,I,W,J,C0⟩|⟨C,I,W,J,C0⟩;rcases h.cash67 with N|⟨N,S⟩;clear * - C N;omega;linarith only[l,K,Q,ie,high.eq,D,O,S,high.w2,lm,f,R,E,B,ge8];linarith only[J,high.eq,V,I,Q,D,K,O,high.w2,C,P,R,E,B,ge8];linarith only[J,ie,K,high.w5,O,D,high.w2,C,uv,P,R,E,B,high.eq,ge8];linarith only[J,lm,Q,high.eq,I,D,V,K,C,P,R,E,B,ie,ge8];linarith only[J,V,K,I,Q,D,high.eq,lm,C,P,R,E,B,ie,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[f,high.eq,Q,B0,high.w2,A0,O,l,j,ie,P,R,E,y,D]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[f,B0,Q,high.w2,A0,high.eq,O,l,j,ie,P,R,E,y,D]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[f,high.eq,Q,high.w2,B0,A0,O,l,j,ie,P,R,E,y,D]
