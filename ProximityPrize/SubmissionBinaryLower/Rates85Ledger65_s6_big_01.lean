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
theorem uBRj:Rules53 .g 256 ⟨615407334101410982655693035520,615407334101410982655693035520,-1018536755694036415753963545600,271170907690022412608420184072,467989777792644424963418173944,-739160685482666837571838358016,-177881106282646314142259892216,0,483417301470452965487436526556,1478321370965333675143676716032,5366300649314266319516547072,7987769357312614808935549952,-250858883624396042863132292334,0,23708667917746600846433715252,1005145856438149363665035781,17000974931566132376266924887⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨O,j,um,S,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩,D,_,E,_,I,s,D0,I0,F,V,R,U,E0,F0,K,Q,J0,x,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨B,C,B0,C0⟩|⟨B,C⟩|⟨B,C⟩|⟨B,C⟩|⟨B,C⟩
  ·linarith only[B,O,erz,ezr,D,s,F0,U,I,C,B0,C0]
  ·rcases h.noGPay with l|⟨l,t⟩|l
   ·linarith only[D0,hz.hw,V,az,l,E0,I,R,B]
   ·rcases h.cash67 with J|⟨J,d⟩;clear * - l J;omega;linarith only[x,O,K,R,ezr,D,erz,d,I,av,E,F,C,B]
   ·rcases h.ucJ with ⟨J,d⟩|⟨J,d⟩|⟨J,d,m,W⟩|⟨J,d,m,W⟩|⟨J,d,m,W⟩|⟨J,d,m,W⟩|⟨J,d,m,W⟩
    ·rcases h.cash67 with P|⟨P,n⟩;clear * - J P;omega;linarith only[l,V,R,av,D,n,erz,ezr,K,E,F,C,I,B]
    ·linarith only[l,Q,ez,ezr,R,D,d,U,j,E,F,C,s,B]
    ·rcases h.ucM with P|P|P|P|⟨P,n⟩|P|P|P;clear * - P J;omega;clear * - P d;omega;linarith only[W,ezr,I,erz,D,hz.hw,U,j,E,F,C,P,B];linarith only[P,erz,Q,D,hz.hw,R,I,J,S,E,F,C,K,B];linarith only[P,erz,I,D,U,Q,n,ezr,j,E,F,C,V,B];linarith only[P,U,I,ezr,m,D,erz,V,j,E,F,C,R,B];linarith only[P,R,Q,erz,U,D,V,ezr,j,E,F,C,I,B];linarith only[P,R,ezr,Q,U,D,V,erz,j,E,F,C,I,B]
    ·rcases h.zero66 with P|P|P|P;clear * - P J;omega;clear * - d P;omega;rcases h.zero67 with A|A|A|⟨A,f⟩|A|A|A;clear * - A J;omega;clear * - d A;omega;rcases h.ucM with N|N|N|N|⟨N,o⟩|N|N|N;clear * - J N;omega;clear * - d N;omega;linarith only[K,I,erz,D,ezr,A,U,V,E,F,C,N,B];linarith only[N,erz,ez,Q,D,V,J,I,S,E,F,C,K,B];linarith only[N,erz,o,U,D,V,Q,ezr,j,E,F,C,I,B];linarith only[N,U,I,W,ezr,D,erz,K,O,E,F,C,B];linarith only[N,V,ez,Q,D,erz,U,ezr,j,E,F,C,I,B];linarith only[N,V,Q,R,D,I,erz,ezr,j,E,F,C,U,B];rcases h.ucM with N|N|N|N|⟨N,o⟩|N|N|N;clear * - N J;omega;clear * - d N;omega;linarith only[f,O,K,D,ezr,erz,U,I,E,F,C,N,B];linarith only[N,R,S,K,Q,D,J,erz,V,E,F,C,I,B];linarith only[Q,o,J,K,D,O,erz,I,S,E,F,C,ez,B];linarith only[N,O,W,D,J,erz,ezr,S,E,F,C,K,B];linarith only[N,R,K,erz,D,I,Q,U,ezr,O,E,F,C,B];linarith only[N,erz,Q,O,D,J,R,I,S,E,F,C,K,B];linarith only[W,A,O,D,J,erz,ezr,S,E,F,C,K,B];rcases h.ucM with N|N|N|N|⟨N,o⟩|N|N|N;clear * - N J;omega;clear * - d N;omega;linarith only[A,K,O,erz,D,ezr,W,U,I,E,F,C,N,B];linarith only[R,V,I,K,erz,D,N,Q,S,E,F,C,J,B];linarith only[erz,O,J,ez,D,Q,o,I,S,E,F,C,K,B];linarith only[ezr,I,W,D,erz,N,U,K,O,E,F,C,B];linarith only[N,erz,R,D,I,Q,U,ezr,O,E,F,C,K,B];linarith only[N,erz,Q,O,D,J,R,I,S,E,F,C,K,B];rcases h.ucM with N|N|N|N|⟨N,o⟩|N|N|N;clear * - N J;omega;clear * - d N;omega;linarith only[A,K,W,O,D,ezr,erz,U,I,E,F,C,N,B];linarith only[K,R,V,Q,erz,D,N,I,S,E,F,C,J,B];linarith only[I,erz,ez,D,U,V,ezr,o,j,E,F,C,Q,B];linarith only[erz,N,W,ezr,O,D,K,J,S,E,F,C,B];linarith only[I,erz,ezr,ez,D,U,V,N,j,E,F,C,Q,B];linarith only[N,erz,Q,O,D,J,R,I,S,E,F,C,K,B];rcases h.zero67 with A|A|A|⟨A,f⟩|A|A|A;clear * - A J;omega;clear * - d A;omega;linarith only[s,erz,K,I,m,D,P,A,J,S,E,F,C,B];linarith only[U,f,P,I,K,D,ezr,O,E,F,C,erz,B];linarith only[W,A,I,D,U,V,ezr,O,E,F,C,erz,B];linarith only[A,P,ezr,I,D,W,V,U,O,E,F,C,erz,B];linarith only[A,P,U,m,I,D,K,ezr,O,E,F,C,erz,B]
    ·linarith only[W,J,ez,O,erz,D,m,I,V,S,E,F,C,B]
    ·rcases h.zero67 with P|P|P|⟨P,n⟩|P|P|P;clear * - P J;omega;clear * - P d;omega;rcases h.ucM with A|A|A|A|⟨A,f⟩|A|A|A;clear * - A J;omega;clear * - A d;omega;linarith only[K,I,ezr,D,hz.hw,P,erz,S,E,F,C,A,B];linarith only[Q,A,ez,erz,D,I,K,J,S,E,F,C,V,B];linarith only[ezr,f,Q,I,D,erz,V,U,j,E,F,C,R,B];linarith only[W,A,V,R,U,D,I,ezr,O,E,F,C,erz,B];linarith only[A,I,ez,Q,erz,D,V,ezr,O,E,F,C,U,B];linarith only[A,I,ez,Q,erz,D,V,ezr,O,E,F,C,U,B];rcases h.ucM with A|A|A|A|⟨A,f⟩|A|A|A;clear * - A J;omega;clear * - d A;omega;linarith only[n,erz,O,D,K,ezr,U,I,E,F,C,A,B];linarith only[R,ezr,erz,Q,V,D,S,A,K,I,E,F,C,B];linarith only[f,erz,Q,O,D,K,ezr,U,I,E,F,C,R,B];linarith only[W,A,I,K,D,erz,R,J,S,E,F,C,O,B];linarith only[ezr,Q,I,erz,V,D,R,A,U,j,E,F,C,B];linarith only[A,Q,K,I,D,erz,R,J,S,E,F,C,O,B];linarith only[W,P,I,R,D,erz,K,O,J,S,E,F,C,B];rcases h.ucM with A|A|A|A|⟨A,f⟩|A|A|A;clear * - A J;omega;clear * - d A;omega;linarith only[P,K,O,erz,D,ezr,W,U,I,E,F,C,A,B];linarith only[K,R,V,Q,erz,D,A,I,S,E,F,C,J,B];linarith only[ezr,Q,erz,f,O,D,K,U,I,E,F,C,R,B];linarith only[K,O,A,I,D,erz,W,J,S,E,F,C,R,B];linarith only[A,R,I,K,D,erz,Q,O,J,S,E,F,C,B];linarith only[A,R,Q,I,D,erz,K,O,J,S,E,F,C,B];rcases h.ucM with A|A|A|A|⟨A,f⟩|A|A|A;clear * - A J;omega;clear * - A d;omega;linarith only[P,K,O,ezr,D,W,erz,U,I,E,F,C,A,B];linarith only[K,R,V,Q,erz,D,A,I,S,E,F,C,J,B];linarith only[V,O,ez,I,D,erz,f,J,S,E,F,C,Q,B];linarith only[ezr,A,V,I,D,W,R,K,S,E,F,C,erz,B];linarith only[erz,V,I,A,D,Q,R,U,j,E,F,C,ezr,B];linarith only[A,R,Q,I,D,erz,K,O,J,S,E,F,C,B]
    ·rcases h.zero67 with P|P|P|⟨P,n⟩|P|P|P;clear * - P J;omega;clear * - P d;omega;rcases h.ucM with A|A|A|A|⟨A,f⟩|A|A|A;clear * - A J;omega;clear * - A d;omega;linarith only[K,I,ezr,D,hz.hw,P,S,erz,E,F,C,A,B];linarith only[Q,A,ez,erz,D,I,K,J,S,E,F,C,V,B];linarith only[R,f,Q,D,I,V,ezr,U,j,E,F,C,erz,B];linarith only[W,A,ez,erz,I,D,V,U,O,E,F,C,ezr,B];linarith only[A,I,Q,U,D,ez,V,ezr,O,E,F,C,erz,B];linarith only[A,I,ez,Q,U,D,V,ezr,O,E,F,C,erz,B];rcases h.ucM with A|A|A|A|⟨A,f⟩|A|A|A;clear * - A J;omega;clear * - d A;omega;linarith only[n,O,K,D,ezr,erz,U,I,E,F,C,A,B];linarith only[Q,R,K,S,D,I,A,J,erz,E,F,C,hz.hw,B];linarith only[f,O,Q,K,D,ezr,erz,U,I,E,F,C,R,B];linarith only[W,I,K,D,erz,R,A,J,S,E,F,C,O,B];linarith only[I,erz,O,K,D,ez,Q,A,J,S,E,F,C,B];linarith only[A,erz,I,K,D,Q,R,J,S,E,F,C,O,B];linarith only[W,P,O,R,D,erz,K,J,S,E,F,C,I,B];rcases h.ucM with A|A|A|A|⟨A,f⟩|A|A|A;clear * - A J;omega;clear * - d A;omega;linarith only[P,erz,O,K,D,ezr,W,U,I,E,F,C,A,B];linarith only[K,R,Q,J,D,V,A,I,S,E,F,C,erz,B];linarith only[erz,f,O,Q,K,D,ezr,U,I,E,F,C,R,B];linarith only[R,A,O,K,erz,D,W,J,S,E,F,C,I,B];linarith only[A,K,O,R,D,erz,Q,J,S,E,F,C,I,B];linarith only[A,erz,O,K,D,Q,R,J,S,E,F,C,I,B];rcases h.ucM with A|A|A|A|⟨A,f⟩|A|A|A;clear * - A J;omega;clear * - A d;omega;linarith only[P,ezr,O,K,D,W,erz,U,I,E,F,C,A,B];linarith only[K,R,V,Q,D,erz,A,I,S,E,F,C,J,B];linarith only[V,I,O,ez,D,Q,f,J,S,E,F,C,erz,B];linarith only[R,erz,O,A,D,W,K,J,S,E,F,C,I,B];linarith only[V,erz,A,ez,D,Q,I,U,j,E,F,C,ezr,B];linarith only[A,erz,I,R,D,Q,K,J,S,E,F,C,O,B]
  ·rcases h.noGPay with l|⟨l,t⟩|l;linarith only[D0,hz.hw,az,l,E0,I,R,V,B];linarith only[t,J0,I,O,K,D,erz,R,x,ezr,E,F,C,B];linarith only[l,K,ez,az,hz.hw,D,erz,I,S,E,F,C,ezr,B]
  ·linarith only[rb,hz.hw,K,az,x,D,erz,I,ezr,E,F,C,ez,B]
  ·linarith only[I0,ez,kwz,D,s,uk,F0,S,E,F,C,kz,B]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,un,f,I,t,O,x,ur,ue,yn,ya,ay,P,rb⟩,E,_,F,_,V,R,S,_,J,W,L0,M0,U,K,_,_,o,d,_,s⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨A,B⟩|⟨A,B⟩|⟨A,B,j⟩|⟨A,B,j⟩|⟨A,B⟩;rcases h.fix with C|⟨C,l,A0⟩;rcases hf with D|D;obtain N|N:=h.byR74 255;linarith only[C,D,V,d,N,E,O,L0,lf,s,I,F,J,B,hg];obtain Q|Q:=ubV hb0 (by decide) (-49);linarith only[P,N,x,s,ie,E,R,lf,t,C,F,J,B,Q];linarith only[O,P,C,ie,E,d,R,Q,s,I,F,J,B,N];linarith only[A,D,ie,S,o,E,U,W,V,K,O,I,F,J,B,hg];rcases hf with D|D;linarith only[ie,D,A0,s,l,d,E,W,K,o,F,J,B,x,hg];linarith only[W,D,S,A,V,C,E,U,O,ie,K,un,F,J,B,hg];rcases hf with C|C;linarith only[S,A,R,E,U,ie,C,K,W,I,F,J,B,f,hg];rcases h.far1 hg more A with D|D;obtain N|N:=step53 r 281;linarith only[V,A,ie,S,o,E,U,O,C,K,M0,N,F,D,B,hg];rcases h.uCases with Q|⟨Q,B0,C0,F0,G0⟩;obtain m|m:=step53 k 115;linarith only[A,ie,m,P,S,E,U,V,K,Q,I,F,D,B,N];rcases h.vCases with n|⟨n,D0,H0,I0,J0,K0⟩;linarith only[P,A,n,R,ie,N,m,E,K,Q,I,F,D,B];linarith only[hg,A,n,R,S,E,U,D0,C,K,Q,I,F,D,B,ie];linarith only[hg,A,W,C0,B0,S,E,U,t,C,K,ie,F,D,B,V];linarith only[V,A,P,ie,o,C,U,S,W,K,O,I,F,J,B,D];rcases id hp with C|⟨C,l⟩|C;clear * - C A;omega;linarith only[K,S,ie,her,E,U,W,P,R,I,l,J,j,f,A];linarith only[hw,d,ie,her,E,P,R,O,I,F,J,j,f,C];linarith only[hw,d,ie,her,E,I,P,O,R,F,J,j,f,A];linarith only[hw,d,ie,her,E,O,P,R,I,F,J,B,f,A]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨l,m,V,C,n,Q,o,d,s,t,x,ay,W,rb⟩,K,_,_,_,S,P,E,_,_,J,_,_,F,I,f,_,U,_,j,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain O|O:=h.step hg
  ·specialize eqn O
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨B,D⟩|⟨B,D,R,N⟩|⟨B,D,R,N⟩|⟨B,D,R⟩;rcases nu with A|A;linarith only[hk,J,E,U,A,K,F,ie,S,I,Q,C,B,hX,D,lmu,hg];linarith only[E,hk,P,A,K,F,ie,I,J,C,B,hX,D,lmu,V,hg];rcases nu with A|A;linarith only[hk,J,E,U,A,K,F,ie,S,I,Q,C,N,B,hg,xmu,D];linarith only[E,hk,P,A,K,F,ie,I,J,C,N,B,hg,xmu,V,D];rcases nu with A|A;linarith only[hk,J,E,U,B,K,F,ie,S,I,Q,C,hg,A,xmu,lmu,N];linarith only[E,hk,P,B,K,F,ie,I,J,C,hg,A,xmu,lmu,V,N];linarith only[f,J,d,ie,K,F,E,P,I,hk,C,D,W,B,R]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with A|A;linarith only[hk,J,E,U,A,S,F,ie,W,I,Q,C,y,hX,hL,lmu,O];linarith only[E,hk,P,A,ie,F,j,W,I,d,C,y,rv,xmu,lmu,O]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,un,um,R,uv,t,uk,ur,ue,yn,ya,ay,J,rb⟩,f,_,U,_,W,P,m,K0,F,V,C0,Y0,l,n,_,_,s,A0,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with K|⟨K,G0⟩|⟨K,G0⟩|⟨K,G0⟩
  ·specialize one K
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨A,B,N,P0⟩|⟨A,B,N⟩|⟨A,B,N⟩|⟨A,B⟩|⟨A,B,N,P0⟩|⟨A,B,N⟩|⟨A,B,N,_⟩|⟨A,B⟩
   ·linarith only[hw,high.eq,l,C0,W,m,s,A,hg]
   ·linarith only[W,s,C0,A,l,hw,m,high.eq,hg]
   ·linarith only[hw,W,R,t,ie,m,f,l,s,hg,high.eq,n,B,F,N,A]
   ·obtain C|C:=step53 r 230;obtain E|E:=h.byR74 114;linarith only[E,high.eq,K0,W,s,m,l,hg,C0,A];linarith only[E,high.eq,m,s,C,l,A,hg,W,ie];rcases h.uCases with E|⟨E,d,D0,Q0,R0⟩;obtain D|D:=h.byR74 115;rcases h.vCases with I|⟨I,B0,E0,F0,V0,Z0⟩;linarith only[D,n,E,C,A,f,l,I,m,J,R,U,F,B,P];linarith only[D,A,K0,F0,B0,hg,high.eq];obtain I|I:=step53 k 141;linarith only[D,J,n,E,I,ie,f,l,m,R,U,F,B,W,A];linarith only[D,V,I,n,P,f,A,J,R,U,F,B,E,ie];obtain D|D:=step53 k 141;obtain I|I:=step53 e 0;linarith only[m,W,ie,D,l,hg,D0,high.eq,I,A];linarith only[hg,W,d,C0,m,f,l,I,D0,high.eq,um,U,F,B,n,A];rcases h.fix with I|⟨I,B0,E0⟩;clear * - d I;omega;rcases h.cash67 with Q|⟨Q,W0⟩;clear * - Q d;omega;obtain j|j:=step53 r 232;linarith only[j,D0,D,hg,high.eq,A];linarith only[n,P,D,high.eq,uv,J,f,V,W0,j,U,F,B,E,A]
   ·linarith only[l,high.eq,m,V,W,f,ie,n,hg,t,Y0,un,B,N,P0,A]
   ·obtain C|C:=h.byR74 89;obtain E|E:=step53 k 165;linarith only[high.eq,W,C0,s,m,l,hg,E,A];linarith only[la,l,t,E,high.eq,f,s,n,hg,C,Y0,un,U,B,N,A];rcases h.uCases with E|⟨E,d,D0,Q0,R0⟩;rcases h.ueM high with ⟨D,H0⟩|D|⟨D,H0,L0,S0⟩|⟨D,H0,L0,S0⟩;obtain I|I:=h.byT74 0;linarith only[D,E,I];obtain Q|Q:=step53 k 166;linarith only[E,l,m,C,f,J,I,W,n,Q,U,B,N,ie,A];linarith only[C,E,f,I,Q,V,n,J,P,U,B,N,ie,A];linarith only[ie,high.eq,C,n,V,J,K,E,P,R,U,B,N,D,A];linarith only[R,high.eq,E,m,ie,f,l,hg,n,W,H0,U,B,N,V,A];linarith only[A0,K0,high.eq,m,C0,f,l,L0,hg,E,R,U,B,N,W,A];linarith only[l,high.eq,m,n,D0,ie,f,V,hg,d,W,U,B,N,uv,A]
   ·rcases h.ubv high with ⟨C,O⟩|⟨C,O,o,S⟩|⟨C,O,o,S⟩|⟨C,O,o,S,I0⟩|⟨C,O,o,S,I0⟩;rcases h.cash67 with E|⟨E,d⟩;clear * - C E;omega;obtain D|D:=h.byR74 85;obtain I|I:=h.byT74 87;obtain Q|Q:=step53 r 170;linarith only[ie,hg,s,W,C0,lm,Q];linarith only[A0,J,Q,high.w2,D,K,I,d,lm,high.eq,t,B,F,N,A];obtain Q|Q:=step53 r 170;linarith only[hg,C0,W,Q,s,lm,ie];linarith only[J,D,high.w2,high.eq,lm,f,ie,d,Q,t,A0,B,F,N,A];rcases h.uCases with I|⟨I,B0,E0,F0,V0⟩;obtain Q|Q:=step53 k 213;linarith only[W,J,high.eq,ie,K,D,d,A0,Q,I,B,F,N,lm,A];rcases h.vCases with j|⟨j,A1,B1,C1,X0,D1⟩;obtain x|x:=ubS (ubj a) (by decide) 0;linarith only[A0,P,x,V,ay,high.eq,K,ie,d,A,I,B,F,N,D,J];obtain M0|M0:=step53 T 347;linarith only[M0,P,A,ya,high.eq,f,j,d,x,Q,I,B,F,N,V,J];linarith only[Q,M0,J,D,high.eq,f,j,V,A0,P,B,F,N,I,A];clear * - C X0;omega;obtain Q|Q:=step53 k 213;obtain j|j:=ubS (ubj a) (by decide) 1;linarith only[W,high.eq,D,ay,lm,K,j,Q,ie,A];obtain x|x:=step53 r 172;linarith only[W,ie,lm,x,j,hg,D,ya];linarith only[W,J,high.eq,high.w5,A0,K,d,x,Q,um,B,F,N,ie,A];obtain j|j:=step53 r 172;linarith only[Q,E0,high.eq,j,A,hg];obtain x|x:=h.byR74 86;linarith only[A0,x,A,J,uv,P,d,f,Q,I,B,F,N,j,high.eq];linarith only[A0,P,A,V,high.eq,x,uv,d,Q,f,I,B,F,N,J];obtain E|E:=h.byR74 85;obtain D|D:=step53 r 170;linarith only[W,C0,O,D,lm,hg,high.eq,s];linarith only[S,high.eq,D,o,ie,J,K,high.w2,C,R,B,F,N,E,A];rcases h.vCases with D|⟨D,H0,L0,S0,E1,F1⟩;rcases h.ueM high with ⟨I,B0⟩|I|⟨I,B0,E0,F0⟩|⟨I,B0,E0,F0⟩;clear * - C I;omega;linarith only[S,high.eq,V,P,ie,K,J,E,C,R,B,F,N,I,A];obtain Q|Q:=ubS (ubj a) (by decide) 0;linarith only[B0,ay,Q];obtain j|j:=step53 p 829;linarith only[F0,high.eq,D,j,ie,E,K,O,J,C,R,B,F,N,A];linarith only[O,high.eq,D,V,f,B0,j,P,C,R,B,F,N,J,A];linarith only[F0,D,O,P,high.eq,K,J,E0,C,R,B,F,N,E,A];linarith only[S,ie,D,high.eq,K,P,J,E,uv,R,B,F,N,H0,A];rcases h.vCases with E|⟨E,d,D0,Q0,R0,G1⟩;obtain D|D:=step53 k 213;linarith only[lm,E,K,K0,O,D,high.eq,A];linarith only[S,high.eq,o,hg,f,D,O,E,C,R,B,F,N,P,A];linarith only[P,o,high.w2,K0,E,d];linarith only[S,P,V,high.eq,lm,K,O,J,C,R,B,F,N,ie,A];linarith only[S,V,J,O,high.eq,K,P,lm,C,R,B,F,N,ie,A]
   ·rcases se K A with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.ubv high with ⟨C,O⟩|⟨C,O,o,S⟩|⟨C,O,o,S⟩|⟨C,O,o,S,I0⟩|⟨C,O,o,S,I0⟩;rcases h.cash67 with E|⟨E,d⟩;clear * - C E;omega;obtain D|D:=h.byR74 85;linarith only[W,J,t,high.w2,D,f,A0,d,lm,ie,un,U,F,y7,A];linarith only[A0,J,D,high.eq,K,P,d,t,ie,V,U,F,y7,lm,A];linarith only[S,high.eq,P,O,V,K,J,W,C,R,U,F,y7,high.w2,A];linarith only[S,P,J,O,high.w2,K,ie,C,lm,R,U,F,y7,high.eq,A];linarith only[S,P,V,high.eq,lm,K,O,J,C,R,U,F,y7,ie,A];linarith only[S,P,J,O,V,K,high.eq,lm,C,R,U,F,y7,ie,A]
    ·rcases h.ubv high with ⟨C,O⟩|⟨C,O,o,S⟩|⟨C,O,o,S⟩|⟨C,O,o,S,I0⟩|⟨C,O,o,S,I0⟩;rcases h.cash67 with E|⟨E,d⟩;clear * - C E;omega;linarith only[A0,J,V,ie,high.eq,K,P,d,high.w2,t,lm,U,F,B,ge8];linarith only[S,high.eq,W,O,V,K,J,P,high.w2,t,R,U,F,B,ge8];linarith only[S,ie,J,O,P,K,high.w2,C,lm,R,U,F,B,high.eq,ge8];linarith only[S,lm,V,high.eq,O,K,P,J,C,R,U,F,B,ie,ge8];linarith only[S,P,J,O,V,K,high.eq,lm,C,R,U,F,B,ie,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[P,high.eq,V,G0,s,lm,l,ie,m,n,t,R,U,F,y,K]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[P,G0,V,s,lm,high.eq,l,ie,m,n,t,R,U,F,y,K]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[P,high.eq,V,s,G0,lm,l,ie,m,n,t,R,U,F,y,K]
