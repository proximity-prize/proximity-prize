import ProximityPrize.SubmissionBinaryLower.Rates85AlignCore85
import ProximityPrize.SubmissionBinaryLower.Rates85LocalWide71PriceProofP6463x341r1gen71
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
set_option Elab.async false
set_option linter.all false
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option maxHeartbeats 60000000
set_option maxRecDepth 12000
theorem uChN:MixRules62 .psi 64 ⟨39714910632,36873116209,-39999997000,8284590393,24361047236,-32645637229,-6139042981,0,666541294,120,724176780,1538013656,-12866292612,10,1227671252,0,0⟩ 1325934634:=by
 constructor
 intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix;norm_num[ubJ] at lev;subst H
 obtain ⟨⟨re,x,um,O,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩,B,D,E,C,N,W,R0,I0,_,Q,s,o,I1,D0,P,S,M0,S0,J1,Y0⟩:=h.udq;simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
 obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz;change Zero45 _ _ _ _ _ at cost;rcases cost with ⟨A,J0,A1,B1⟩|⟨A,J0⟩|⟨A,J0⟩|⟨A,J0⟩|⟨A,J0⟩
 have mixZ:=uAHp (by decide) A mix (by decide)
 obtain ⟨d,I,K0,T0⟩:=mixZ;linarith only[B,W,J1,C,D,D0,o,x,ue,ezr,erz,A,J0,T0]
 have mixZ:=uuq (by decide) A mix (by decide)
 try simp only[ubq,psiSpec] at mixZ
 obtain ⟨d,I⟩:=mixZ;rcases h.fix with F|⟨F,n,U0⟩;rcases h.noGPay with V|⟨V,j⟩|V;linarith only[B,E,Q,N,s,C,D,D0,O,erz,az,A,I,F,V];clear * - F V;omega;rcases h.ucJ with ⟨g,l⟩|⟨g,l⟩|⟨g,l,A0,f⟩|⟨g,l,A0,f⟩|⟨g,l,A0,f⟩|⟨g,l,A0,f⟩|⟨g,l,A0,f⟩;clear * - F g;omega;linarith only[B,E,I0,W,C,D,S,o,x,ez,ezr,A,I,V,l];rcases h.ucM with K|K|K|K|⟨K,G0⟩|K|K|K;clear * - F K;omega;clear * - l K;omega;linarith only[B,E,Q,W,N,P,C,D,O,erz,A,I,F,f,K];linarith only[B,E,Q,N,P,C,D,S,O,ez,erz,A,I,F,K];linarith only[B,E,N,P,C,D,S,O,ezr,erz,A,I,F,K,G0];linarith only[B,E,Q,N,s,P,C,D,O,erz,A,I,F,A0,K];linarith only[B,E,Q,N,s,P,C,D,S,O,erz,A,I,F,K];linarith only[B,E,Q,N,s,P,C,D,S,O,erz,A,I,F,K];rcases h.zero66 with K|K|K|K;clear * - F K;omega;clear * - l K;omega;rcases h.ufO g l with ⟨J,alignedPay⟩|⟨⟨J,B0⟩,alignedPay⟩|⟨J,alignedPay⟩|⟨J,alignedPay⟩|⟨J,alignedPay⟩;rcases alignedPay with U|U;linarith only[B,E,Q,W,P,C,D,O,erz,hz.hw,A,I,F,J,U];linarith only[B,E,Q,N,s,P,C,D,S,O,erz,A,I,F,U];rcases alignedPay with U|⟨U,L0⟩;linarith only[B,E,W,N,P,C,D,O,erz,A,I,F,K,B0,U];linarith only[B,E,s,P,C,D,S,O,erz,A,I,F,K,U,L0];linarith only[B,E,W,N,P,C,D,O,erz,A,I,F,f,K,J];rcases alignedPay with U|U;linarith only[B,E,N,P,C,D,O,erz,A,I,F,f,K,J,U];linarith only[B,E,Q,N,s,P,C,D,S,O,erz,A,I,F,U];rcases alignedPay with U|U;linarith only[B,E,N,P,C,D,O,erz,A,I,F,f,K,J,U]
 linarith only[B,E,Q,N,s,P,C,D,S,O,erz,A,I,F,U];rcases h.zero67 with J|J|J|⟨J,B0⟩|J|J|J;clear * - F J;omega;clear * - l J;omega;linarith only[B,E,Q,W,N,P,C,D,O,erz,A,I,F,K,J];linarith only[B,E,Q,W,N,C,D,o,x,ezr,erz,A,I,K,B0];linarith only[B,E,N,P,M0,C,D,re,O,erz,A,I,F,f,J];linarith only[B,E,Q,N,C,D,o,x,ezr,erz,A,I,f,K,J];linarith only[B,E,Q,N,P,C,D,O,erz,A,I,F,A0,K,J];linarith only[B,E,N,P,C,D,re,O,ez,erz,A,I,F,A0,f];rcases h.neg hz with K|⟨K,G0⟩;rcases h.vCases with J|⟨J,B0,C1,D1,E1,V0⟩;rcases h.ufO g l with ⟨U,alignedPay⟩|⟨⟨U,L0⟩,alignedPay⟩|⟨U,alignedPay⟩|⟨U,alignedPay⟩|⟨U,alignedPay⟩;rcases alignedPay with m|m;linarith only[B,E,Q,W,N,P,C,D,O,erz,A,I,F,U,m];linarith only[B,E,Q,N,s,P,C,D,S,O,erz,A,I,F,m];rcases alignedPay with m|⟨m,W0⟩;linarith only[B,E,N,P,C,D,re,O,ue,erz,A,I,F,L0,m];linarith only[B,E,N,P,C,D,S,O,ez,erz,A,I,F,m,W0];linarith only[B,E,P,C,D,O,ez,erz,hz.hw,A,I,F,f,J,U];rcases alignedPay with m|m;linarith only[B,E,N,P,C,D,re,O,erz,A,I,F,f,U,m];linarith only[B,E,P,C,D,S,O,ez,erz,hz.hw,A,I,F,J,m];rcases alignedPay with m|m;linarith only[B,E,Q,N,P,C,D,O,erz,A,I,F,f,U,m];linarith only[B,E,Q,N,s,P,C,D,S,O,erz,A,I,F,m]
 obtain ⟨ve,vr,vw,_⟩:=hz.hv J;linarith only[B,E,W,C,D,o,d,I,f,K,J,B0,V0,ve,vr];rcases h.zero67 with J|J|J|⟨J,B0⟩|J|J|J;clear * - F J;omega;clear * - l J;omega;linarith only[B,E,Q,W,P,C,D,S,o,x,ezr,A,I,K,J];linarith only[B,E,W,P,C,D,S,o,x,ue,ezr,A,I,K,B0];linarith only[B,E,Q,W,P,M0,C,D,o,x,ezr,A,I,K,J];linarith only[B,E,Q,W,C,D,S,o,x,ue,ezr,A,I,K,J];linarith only[B,E,Q,W,C,D,S,o,x,ue,ezr,A,I,K,J];rcases h.ufO g l with ⟨K,alignedPay⟩|⟨⟨K,G0⟩,alignedPay⟩|⟨K,alignedPay⟩|⟨K,alignedPay⟩|⟨K,alignedPay⟩;rcases alignedPay with J|J;linarith only[B,E,Q,N,P,C,D,O,ue,erz,A,I,F,K,J];linarith only[B,E,Q,N,P,C,D,S,O,ez,erz,A,I,F,J];rcases alignedPay with J|⟨J,B0⟩;linarith only[B,E,N,P,C,D,re,O,ue,erz,A,I,F,G0,J];linarith only[B,E,N,P,C,D,S,O,ez,erz,A,I,F,J,B0];linarith only[B,E,Q,N,P,C,D,O,ez,erz,A,I,F,f,K];rcases alignedPay with J|J;linarith only[B,E,N,P,C,D,re,O,erz,A,I,F,f,K,J];linarith only[B,E,Q,N,P,C,D,S,O,ez,erz,A,I,F,J];rcases alignedPay with J|J;linarith only[B,E,Q,N,P,C,D,O,erz,A,I,F,f,K,J];linarith only[B,E,Q,N,P,C,D,S,O,ez,erz,A,I,F,J];rcases h.cash67 with V|⟨V,j⟩;clear * - F V;omega;linarith only[B,E,Q,N,P,M0,C,D,S0,ur,ezr,erz,A,I,j];rcases h.fix with d|⟨d,I,K0⟩
 have mixZ:=uih (by decide) A mix
 try simp only[ubq,psiSpec] at mixZ
 rcases mixZ with ⟨F,n⟩;rcases h.ucJ with ⟨V,j⟩|⟨V,j⟩|⟨V,j,H0,C0⟩|⟨V,j,H0,C0⟩|⟨V,j,H0,C0⟩|⟨V,j,H0,C0⟩|⟨V,j,H0,C0⟩;clear * - d V;omega;linarith only[B,E,s,C,D,S,O,uv,rb,ez,ezr,A,d,n,j];linarith only[B,E,Q,N,s,C,D,S,O,ezr,erz,A,d,n,C0];linarith only[B,E,I0,W,N,C,D,S,o,x,ezr,erz,A,n,C0];linarith only[B,E,N,P,C,D,O,ez,ezr,erz,A,d,n,H0,C0];linarith only[B,E,I0,W,C,D,S,o,x,rb,ez,ezr,A,n,C0];linarith only[B,E,I0,W,C,D,S,o,x,rb,ez,ezr,A,n,C0];rcases h.cash67 with F|⟨F,n⟩;clear * - d F;omega
 have mixZ:=uih (by decide) A mix
 try simp only[ubq,psiSpec] at mixZ
 rcases mixZ with ⟨V,j⟩;linarith only[B,E,Q,N,P,M0,C,D,S0,ur,ezr,erz,A,n,j];rcases h.noGPay with d|⟨d,I⟩|d;exfalso;linarith only[Q,N,s,I1,R0,az,hz.hw,A,d];rcases h.cash67 with F|⟨F,n⟩;clear * - d F;omega
 have mixZ:=uiS (by decide) A mix
 try simp only[ubq,psiSpec] at mixZ
 rcases mixZ with ⟨V,j⟩;linarith only[B,E,N,P,C,D,S0,ur,ezr,erz,az,hz.hw,A,n,j]
 have mixZ:=uiS (by decide) A mix
 try simp only[ubq,psiSpec] at mixZ
 rcases mixZ with ⟨F,n⟩;linarith only[B,E,N,C,D,o,re,av,ez,ezr,erz,hz.hw,A,d,n]
 have mixZ:=ums (by decide) A mix
 try simp only[ubq,psiSpec] at mixZ
 rcases mixZ with ⟨d,I,K0⟩|⟨d,I,K0⟩|⟨d,I⟩;linarith only[B,E,W,C,D,D0,O,uv,uk,ez,kz,kwz,A,K0];linarith only[B,E,W,C,D0,O,uv,uk,ez,kz,kwz,A,I,K0];rcases h.vCases with F|⟨F,n,U0,F1,G1,X0⟩;rcases h.fix with V|⟨V,j,H0⟩;obtain g|g:=h.byR74 15;exfalso;linarith only[N,ez,kwz,d,g];linarith only[B,E,I0,W,Y0,C,R0,D,D0,O,I,F,V,g];rcases h.uCases with g|⟨g,l,A0,f,H1⟩;obtain K|K:=h.byR74 15;exfalso;linarith only[N,ez,kwz,d,K];linarith only[B,E,I0,W,Y0,C,R0,D,D0,I,F,V,g,K];rcases h.cash67 with K|⟨K,G0⟩;clear * - V K;omega;linarith only[B,E,I0,W,C,D,D0,uk,kwz,d,I,F,g,A0,G0]
 obtain ⟨ve,vr,vw,_⟩:=hz.hv F;linarith only[B,E,W,C,D,D0,o,kz,kwz,d,I,F,X0,ve]
 intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix;norm_num[ubJ] at lev;subst H
 obtain ⟨⟨re,un,um,U,V,d,uk,ur,ue,yn,ya,ay,f,rb⟩,_,E,I,o,s,N,O,F,_,_,W,x,P,Q,_,_,A0,B0,_,_⟩:=h.udq;simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
 obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf;simp only[ubq,psiSpec] at mix
 obtain ⟨cost,more⟩:=cost;rcases cost with ⟨A,n⟩|⟨A,n⟩|⟨A,n,C0⟩|⟨A,n,C0⟩|⟨A,n⟩;rcases hf with B|B
 obtain ⟨D,S⟩:=ust mix A;linarith only[I,F,W,P,o,O,E,Q,U,V,uk,f,hg,B,S]
 obtain ⟨D,S⟩:=ust mix A;linarith only[I,F,s,A0,P,o,O,E,Q,x,d,f,hg,A,B,S];rcases h.far1 hg more A with B|B
 obtain ⟨D,S,g⟩:=uip mix A (by decide);rcases hf with C|C;linarith only[I,F,N,W,P,O,E,Q,U,V,f,hg,A,g,C];linarith only[I,F,N,s,A0,P,O,E,Q,x,d,f,hg,A,g,C];rcases hf with D|D;rcases h.bucket hg with C|⟨C,J⟩|⟨C,J⟩|⟨C,J⟩;clear * - B C;omega
 obtain ⟨j,l,K⟩:=uip mix A (by decide);linarith only[I,F,N,W,P,O,E,Q,U,V,A,B,D,J,K]
 obtain ⟨j,l,K⟩:=uip mix A (by decide);linarith only[I,F,N,W,P,O,E,Q,U,V,A,D,C,J,K]
 obtain ⟨j,l,K⟩:=uip mix A (by decide);linarith only[I,F,N,W,P,O,E,Q,U,V,A,D,C,J,K];rcases h.bucket hg with C|⟨C,J⟩|⟨C,J⟩|⟨C,J⟩;clear * - B C;omega
 obtain ⟨j,l,K⟩:=uip mix A (by decide);linarith only[I,F,N,s,A0,P,O,E,Q,x,d,A,B,D,J,K]
 obtain ⟨j,l,K⟩:=uip mix A (by decide);linarith only[I,F,N,s,A0,P,O,E,Q,x,d,A,D,C,J,K]
 obtain ⟨j,l,K⟩:=uip mix A (by decide);linarith only[I,F,N,s,A0,P,O,E,Q,x,d,A,D,C,J,K];rcases id hp with B|⟨B,m⟩|B;clear * - A B;omega;rcases usu mix A hp (by decide) with ⟨D,S,g⟩|⟨D,S⟩;linarith only[F,N,W,P,O,E,Q,U,V,f,gr,her,B,m,g];clear * - B D;omega;rcases usu mix A hp (by decide) with ⟨D,S,g⟩|⟨D,S⟩;clear * - B D;omega;linarith only[I,F,N,W,o,E,B0,U,V,d,f,gr,her,hw,B,S]
 obtain ⟨B,m⟩:=uoU mix A (by decide) (by decide);linarith only[I,F,N,W,o,E,B0,U,V,d,f,gr,her,hw,A,m]
 obtain ⟨B,m⟩:=uoU mix A (by decide) (by decide);linarith only[I,F,N,W,o,E,B0,U,V,d,f,gr,her,hw,A,m]
 intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix;norm_num[ubJ] at lev;subst H
 obtain ⟨⟨re,s,um,ut,x,m,uk,ur,ue,yn,ya,ay,cm,rb⟩,J,C,_,K0,o,K,N,D,_,_,_,O,P,E,U0,_,C0,_,_,_⟩:=h.udq;simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
 have rv:2*v≤r:=by have :=h.q.hv;have :=U0;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
 obtain I|I:=h.step hg
 obtain ⟨M,nu,lmu,xmu,nuq,paired⟩:=unO (by decide) I cost mix mix (by decide) (by decide) (by decide);simp only[Mode53.spec,ubL,ubM,ubq,psiSpec] at paired;rcases paired with ⟨⟨U,W⟩,mixCell,_⟩|⟨⟨U,W,E0,I0⟩,mixCell,_⟩|⟨⟨U,W,E0,I0⟩,mixCell,_⟩|⟨⟨U,W,E0⟩,mixCell,_⟩;rcases nu with A|A
 have Q:=A
 obtain ⟨F,j⟩:=mixCell;linarith only[J,D,K,o,C0,P,N,C,E,O,m,hg,hs,hL,A,F,j];rcases uca nuq with Q|⟨Q,l⟩
 have F:=A
 obtain ⟨B,d⟩:=mixCell;linarith only[J,D,K,P,N,C,E,O,s,x,hg,hs,hL,A,B,d]
 have F:=A
 obtain ⟨B,d⟩:=mixCell;exfalso;linarith only[hg,l,B];rcases nu with A|A
 have Q:=A
 obtain ⟨F,j,S,A0⟩:=mixCell;linarith only[J,D,K,o,C0,P,N,C,E,O,m,hg,hs,W,A,F,A0];rcases uca nuq with Q|⟨Q,l⟩
 have F:=A
 obtain ⟨B,d,n,f⟩:=mixCell;linarith only[J,D,K,P,N,C,E,O,s,x,hg,hs,W,A,B,f]
 have F:=A
 obtain ⟨B,d,n,f⟩:=mixCell;exfalso;linarith only[hg,l,B];rcases nu with A|A
 have Q:=A
 obtain ⟨F,j,S,A0⟩:=mixCell;linarith only[J,D,K,o,C0,P,N,C,E,O,m,hg,hs,W,A,F,A0];rcases uca nuq with Q|⟨Q,l⟩
 have F:=A
 obtain ⟨B,d,n,f⟩:=mixCell;linarith only[J,D,K,P,N,C,E,O,s,x,hs,I,W,A,Q,f]
 have F:=A
 obtain ⟨B,d,n,f⟩:=mixCell;exfalso;linarith only[hg,l,B];rcases nu with A|A
 have Q:=A
 obtain ⟨F,j,S⟩:=mixCell;linarith only[J,D,K,P,N,C,E,O,s,m,ue,hs,rv,lmu,I,A,S]
 have Q:=A
 obtain ⟨F,j,S⟩:=mixCell;rcases h.vCases with B|⟨B,d,n,f,P0,F0⟩;obtain g|g:=step53 w 0;linarith only[J,K,K0,C,E,O,h.oddLimit,re,ue,yn,hk,I,U,S,B,g];rcases h.uCases with V|⟨V,J0,Q0,R0,S0⟩;obtain B0|B0:=step53 i 0;linarith only[J,D,o,P,N,C,E,O,hs,I,U,S,g,V,B0];linarith only[J,D,P,N,C,E,O,re,hs,I,U,S,B,V,B0];linarith only[J,D,K,K0,C,E,uk,ur,hk,I,U,S,B,V,J0]
 have vr:=hv B;rcases uca nuq with g|⟨g,T0⟩;linarith only[J,D,K,P,N,C,E,O,hs,I,U,A,S,B,F0,g];obtain V|V:=h.byR74 0;exfalso;linarith only[D,vr,V];linarith only[J,D,K,P,N,C,E,O,hs,I,U,S,B,F0,V]
 obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
 obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
 have y2:=rest2 (by omega);simp only[ubq,psiSpec] at y2
 have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain A|A:=nu2;linarith only[D,K,o,C0,P,N,C,E,O,m,cm,hs,hL,lmu2,I,y2,A];linarith only[D,K,P,N,C,E,ut,x,ue,cm,hs,rv,lmu2,I,y2,A]
 intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY pw85;norm_num[ubJ] at lev;subst H
 obtain ⟨⟨re,un,um,O,uv,m,uk,ur,ue,yn,ya,ay,cm,rb⟩,S,E,Q,U,W,V,x,I,_,_,A0,H0,l,s,_,_,B0,N0,_,_⟩:=h.udq;simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
 have hg:=high.hi
 have ie:=high.src
 have hw:r+1≤w:=high.hw
 obtain ⟨lm,la,lb⟩:=h.peak high
 obtain ⟨rest,hb2,hb3,one,se⟩:=cost;rcases h.bucket hg with B|⟨B,d⟩|⟨B,d⟩|⟨B,d⟩
 have paired:=unV (by decide) (one B) (mainY B) (mainY B);simp only[Mode53.spec,ubL,ubM,ubq,psiSpec] at paired;rcases paired with ⟨⟨J,f,I0,R0⟩,mixCell,_⟩|⟨⟨J,f,I0⟩,mixCell,_⟩|⟨⟨J,f,I0⟩,mixCell,_⟩|⟨⟨J,f⟩,mixCell,_⟩|⟨⟨J,f,I0,R0⟩,mixCell,_⟩|⟨⟨J,f,I0⟩,mixCell,_⟩|⟨⟨J,f,I0,_⟩,mixCell,_⟩|⟨⟨J,f⟩,mixCell,_⟩;exfalso;linarith only[W,A0,B0,l,x,hg,hw,high.eq,J];exfalso;linarith only[W,A0,B0,l,x,hg,hw,high.eq,J]
 obtain ⟨C,K,N⟩:=mixCell;linarith only[S,I,W,l,x,E,s,O,m,hg,la,hw,high.eq,J,f,N]
 obtain ⟨C,K⟩:=mixCell;rcases h.uCases with A|⟨A,D,D0,n,J0⟩;obtain F|F:=h.byR74 28;linarith only[S,Q,I,B0,l,E,s,H0,m,hg,la,high.eq,J,K,A,F];linarith only[S,Q,I,V,l,x,E,s,H0,un,m,hg,high.eq,J,K,F];linarith only[S,Q,I,V,l,x,E,s,um,uv,hg,high.eq,J,K,D,D0]
 obtain ⟨C,K,N,g⟩:=mixCell;linarith only[S,I,V,W,l,x,E,s,O,m,hg,la,high.eq,J,f,g]
 obtain ⟨C,K,N⟩:=mixCell;rcases h.uCases with A|⟨A,D,D0,n,J0⟩;linarith only[S,Q,I,V,B0,l,E,s,H0,m,hg,la,high.eq,J,N,A];linarith only[S,Q,I,V,l,x,E,s,um,uv,hg,high.eq,J,N,D,D0]
 obtain ⟨C,K,N,_⟩:=mixCell;rcases h.ubv high with ⟨A,D⟩|⟨A,D,D0,n⟩|⟨A,D,D0,n⟩|⟨A,D,D0,n,J0⟩|⟨A,D,D0,n,J0⟩;rcases h.cash67 with F|⟨F,P⟩;clear * - A F;omega;linarith only[S,I,V,U,E,N0,uv,m,lm,high.eq,high.w2,B,J,f,N,P];obtain F|F:=h.byR74 20;exfalso;linarith only[I,W,A0,B0,hg,lm,F];rcases h.vCases with j|⟨j,O0,V0,W0,X0,S0⟩;obtain E0|E0:=step53 a 0;obtain C0|C0:=step53 k 53;obtain G0|G0:=step53 r 42;exfalso;linarith only[B0,hg,high.eq,D,F,G0];exfalso;linarith only[high.eq,B,J,E0,C0,G0];linarith only[S,I,V,B0,U,E,O,high.eq,B,J,f,N,A,n,j,C0];obtain C0|C0:=step53 p 158;linarith only[S,I,W,A0,U,E,O,high.eq,B,J,f,N,A,D,n,C0];obtain G0|G0:=step53 b 0;linarith only[S,E,O,high.eq,B,J,f,N,A,D,D0,n,j,E0,C0,G0];linarith only[S,I,U,E,O,high.eq,B,J,f,N,A,D,F,j,C0,G0];linarith only[S,I,V,U,E,H0,high.eq,high.w2,B,J,f,N,n,j,O0,S0];rcases h.vCases with F|⟨F,P,F0,o,M0,Y0⟩;obtain j|j:=step53 b 0;obtain E0|E0:=step53 i 0;obtain C0|C0:=step53 k 53;exfalso;linarith only[lm,high.eq,B,J,D,F,E0,C0];linarith only[S,I,V,B0,E,O,high.eq,B,J,f,N,A,n,F,j,C0];exfalso;linarith only[I,D,F,E0];exfalso;linarith only[I,U,D,F,j];exfalso;linarith only[I,V,high.w2,D0,F,P];linarith only[S,W,A0,U,E,O,ie,lm,high.eq,B,J,f,N,A,D,n];linarith only[S,W,A0,U,E,O,ie,lm,high.eq,B,J,f,N,A,D,n]
 rcases se B J with ⟨eq7,y7⟩|ge8;simp only at y7;rcases h.ubv high with ⟨C,K⟩|⟨C,K,N,g⟩|⟨C,K,N,g⟩|⟨C,K,N,g,K0⟩|⟨C,K,N,g,K0⟩;rcases h.cash67 with A|⟨A,D⟩;clear * - C A;omega
 obtain ⟨F,P⟩:=mixCell;linarith only[S,Q,I,V,U,E,N0,uv,m,lm,high.eq,high.w2,B,J,D,P]
 obtain ⟨A,D⟩:=mixCell;linarith only[S,Q,I,W,A0,U,E,O,high.eq,high.w2,B,J,C,N,g,D];rcases h.vCases with A|⟨A,D,D0,n,J0,T0⟩
 obtain ⟨F,P⟩:=mixCell;linarith only[S,Q,I,B0,U,E,O,lm,high.eq,B,J,C,K,g,A,P];exfalso;linarith only[I,V,high.w2,N,A,D]
 obtain ⟨A,D⟩:=mixCell;linarith only[S,Q,I,W,U,E,O,ie,lm,high.eq,B,J,C,K,g,D]
 obtain ⟨A,D⟩:=mixCell;linarith only[S,Q,W,A0,U,E,O,ie,lm,high.eq,B,J,C,K,g,D];rcases h.ubv high with ⟨C,K⟩|⟨C,K,N,g⟩|⟨C,K,N,g⟩|⟨C,K,N,g,K0⟩|⟨C,K,N,g,K0⟩;rcases h.cash67 with A|⟨A,D⟩;clear * - C A;omega
 obtain ⟨F,P⟩:=mixCell;linarith only[S,Q,I,V,U,E,N0,uv,m,lm,high.eq,high.w2,B,ge8,D,P]
 obtain ⟨A,D⟩:=mixCell;linarith only[S,Q,I,W,A0,U,E,O,high.eq,high.w2,B,ge8,C,N,g,D];rcases h.vCases with A|⟨A,D,D0,n,J0,T0⟩
 obtain ⟨F,P⟩:=mixCell;linarith only[S,Q,I,B0,U,E,O,lm,high.eq,B,ge8,C,K,g,A,P];exfalso;linarith only[I,V,high.w2,N,A,D]
 obtain ⟨A,D⟩:=mixCell;linarith only[S,Q,I,W,U,E,O,ie,lm,high.eq,B,ge8,C,K,g,D]
 obtain ⟨A,D⟩:=mixCell;linarith only[S,Q,W,A0,U,E,O,ie,lm,high.eq,B,ge8,C,K,g,D]
 have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
 have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;rcases h.vCases with C|⟨C,K,N,g,K0,P0⟩;rcases hb2 B with A|⟨A,D⟩|A;linarith only[Q,I,V,W,l,x,E,s,O,m,la,high.eq,B,d,y2,A];linarith only[I,V,W,l,x,E,s,O,m,la,high.eq,B,d,y2,A,D];rcases h.ubv high with ⟨F,P⟩|⟨F,P,F0,o⟩|⟨F,P,F0,o⟩|⟨F,P,F0,o,M0⟩|⟨F,P,F0,o,M0⟩;rcases h.cash67 with j|⟨j,O0⟩;clear * - F j;omega;linarith only[Q,I,B0,U,E,s,N0,m,lm,high.eq,B,d,y2,C,A,O0];obtain j|j:=step53 p 53;linarith only[Q,W,A0,U,E,O,high.eq,B,d,y2,A,F,P,F0,o,j];obtain E0|E0:=step53 b 0;linarith only[Q,B0,E,O,lm,high.eq,B,d,y2,C,A,F,F0,o,j,E0];linarith only[Q,I,B0,U,E,O,high.eq,B,d,y2,C,A,F,P,j,E0];linarith only[Q,I,B0,U,E,O,lm,high.eq,B,d,y2,C,A,F,P,o];linarith only[Q,W,A0,U,E,O,ie,lm,high.eq,B,d,y2,A,F,P,o];linarith only[Q,W,A0,U,E,O,ie,lm,high.eq,B,d,y2,A,F,P,o];rcases hb2 B with A|⟨A,D⟩|A;linarith only[Q,I,V,l,x,E,s,H0,high.eq,B,d,y2,C,K,P0,A];linarith only[I,V,l,x,E,s,H0,high.eq,B,d,y2,C,K,P0,A,D];rcases h.ubv high with ⟨F,P⟩|⟨F,P,F0,o⟩|⟨F,P,F0,o⟩|⟨F,P,F0,o,M0⟩|⟨F,P,F0,o,M0⟩;clear * - K0 F;omega;linarith only[Q,I,V,U,E,H0,high.eq,high.w2,B,d,y2,C,K,P0,A,o];exfalso;linarith only[I,V,high.w2,C,K,F0];exfalso;linarith only[ie,high.w2,C,K,P];exfalso;linarith only[ie,high.w2,C,K,P]
 have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
 have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;rcases hb3 B with C|⟨C,K,N⟩|C;linarith only[Q,I,V,W,l,x,E,s,O,m,la,high.eq,B,d,y2,C];linarith only[I,V,l,x,E,s,O,m,lm,la,high.eq,B,d,y2,C,K];linarith only[Q,I,A0,U,E,H0,N0,O,m,lm,high.eq,high.w2,B,d,y2,C]
 have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
 have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;linarith only[Q,I,V,l,x,E,s,O,m,lm,la,high.eq,high.w2,B,d,y2]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
