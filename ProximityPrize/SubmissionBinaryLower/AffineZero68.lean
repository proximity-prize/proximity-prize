import ProximityPrize.SubmissionBinaryLower.ScoreSiteE32x60
set_option linter.all false

set_option Elab.async false

local notation "oQ" => (by decide)
local notation "oT" => (by omega)
set_option Elab.async false
set_option linter.all false
section UnitPriceSiteF128y60
namespace ProximityPrize.SubmissionBinaryLower.jZ.jY.uba
section
open ubQ
set_option maxHeartbeats 2000000
variable {k r e w a H G c b v i p T u z L xT:ℤ}
lemma cV4(h:uba k r e w a H 0 c b v i p T u z L xT):
 2<=T\/k<=a-2*w\/e<=0\/a<=2*r:=by
 rcases h.fix with t|⟨t,_,_⟩
 ·right
  by_cases d:k<=a-2*w
  ·exact .inl d
  right
  have f:=(h.pay.litZ rfl (le_antisymm t h.pay.OY.1)).resolve_left d
  have s:=f.2.1
  have g:=h.q.he.2
  omega
 exact .inl t
lemma ucJ(h:uba k r e w a H 0 c b v i p T u z L xT):
 (2<=T/\5*(8*k-4*w+a+e)-18*T+10*u<=p) \/
 (T<=0/\k<=a-2*w) \/
 (T<=0/\a-2*w+1<=k/\r+2*w<=2*a/\5*(8*k-4*w+a+e)-42*i-16-15*a-20*(3+v-2*i)<=2*p) \/
 (T<=0/\a-2*w+1<=k/\r+2*w<=2*a/\5*(8*k-4*w+a+e)-42*i-16-15*a-20*(a+3-4*w)<=2*p) \/
 (T<=0/\a-2*w+1<=k/\r+2*w<=2*a/\5*(8*k-4*w+a+e)-42*i-16-15*a-20*(3*r-2*a+3)<=2*p) \/
 (T<=0/\a-2*w+1<=k/\r+2*w<=2*a/\5*(8*k-4*w+a+e)-42*i-16-15*a-10*(7*a-12*w-4*r+3)<=2*p) \/
 (T<=0/\a-2*w+1<=k/\r+2*w<=2*a/\5*(8*k-4*w+a+e)-42*i-16-15*a-20*(3*a-5*w-2*r+1)<=2*p):=by
 rcases h.fix with t|⟨t,_,g⟩
 ·right
  by_cases f:k<=a-2*w
  ·exact .inl ⟨t,f⟩
  right
  have l:=h.pay.litZ rfl (le_antisymm t h.pay.OY.1)
  obtain⟨d,_,hc⟩:=l.resolve_left f
  unfold uct.gAr uct.dyj at hc
  simp only[max_def] at hc
  split_ifs at hc<;>omega
 exact .inl ⟨t,g⟩
lemma ubv(h:uba k r e w a H G c b v i p T u z L xT)(q:High53 k r e w a H G b v i):
 (2<=T/\5*(8*k-4*w+a+e)-18*T+10*u<=p) \/
 (T<=0/\0<=2*r-w+e-a/\3*e+v-2*i<=2*r-w+1+e-a/\
  5*(8*k-4*w+a+e)+15*e-42*i-31-15*a-20*(2*r-w+1+e-a)<=2*p) \/
 (T<=0/\2<=3*e+v-2*i/\2*r-w+1+e-a<=3*e+v-2*i/\
  5*(8*k-4*w+a+e)+15*e-42*i-31-15*a-20*(3*e+v-2*i)<=2*p) \/
 (T<=0/\2*r-w+1+e-a<=0/\3*e+v-2*i<=1/\5*(8*k-4*w+a+e)+35*e-25-21*i<=p/\
  5*(8*k-4*w+a+e)+15*e-42*i-31-15*a-20*(2*r-w+1+e-a)<=2*p) \/
 (T<=0/\2*r-w+1+e-a<=0/\3*e+v-2*i<=1/\5*(8*k-4*w+a+e)+35*e-25-21*i<=p/\
  5*(8*k-4*w+a+e)+15*e-42*i-31-15*a-20*(3*e+v-2*i)<=2*p):=by
 rcases h.fix with t|⟨t,_,g⟩
 ·right
  obtain⟨l,extra,_⟩:=h.pay.litH (by have:=q.hi;have:=h.q.hH;omega) q.hw q.eq (le_antisymm t h.pay.OY.1)
  unfold uct.byV at l
  simp only[max_def] at l
  split_ifs at l<;>omega
 exact .inl ⟨t,g⟩
lemma hUT(h:uba k r e w a H G c b v i p T u z L xT)(q:High53 k r e w a H G b v i):
 2<=T\/1<=i\/a<=1\/e=0\/a<=2*r-w\/80*k+5*w+40*a<=4*p+90*r+152:=by
 rcases h.fix with t|⟨t,_,_⟩
 ·have d:=(h.pay.litH (by have:=q.hi;have:=h.q.hH;omega) q.hw q.eq (le_antisymm t h.pay.OY.1)).2.2
  have he:=h.q.he
  have hi:=h.q.hi
  omega
 exact .inl t
lemma ueM(h:uba k r e w a H G c b v i p T u z L xT)(q:High53 k r e w a H G b v i):
 (2<=T/\5*(8*k-4*w+a+e)-18*T+10*u<=p)\/(a<=1) \/
 (T<=0/\2<=a/\3*e+v-2*i<=2*r-w+1+e-a/\
  5*(8*k-4*w+a+e)+15*e-42*i-21-15*a-20*(2*r-w+1+e-a)<=2*p) \/
 (T<=0/\2<=a/\2*r-w+1+e-a<=3*e+v-2*i/\
  5*(8*k-4*w+a+e)+15*e-42*i-21-15*a-20*(3*e+v-2*i)<=2*p):=by
 rcases h.fix with t|⟨t,_,g⟩
 ·right
  by_cases d:a<=1
  ·exact .inl d
  right
  obtain⟨l,_⟩:=h.pay.litH (by have:=q.hi;have:=h.q.hH;omega) q.hw q.eq (le_antisymm t h.pay.OY.1)
  unfold uct.byV at l
  simp only[max_def] at l
  split_ifs at l<;>omega
 exact .inl ⟨t,g⟩
lemma i84(h:uba k r e w a H G c b v i p T u z L xT)(q:High53 k r e w a H G b v i):
 (2<=T/\5*(8*k-4*w+a+e)-18*T+10*u<=p)\/(a=1) \/
 (T<=0/\3*e+v-2*i<=2*r-w+1+e-a/\
  5*(8*k-4*w+a+e)+15*e-42*i-21-15*a-20*(2*r-w+1+e-a)<=2*p) \/
 (T<=0/\2*r-w+1+e-a<=3*e+v-2*i/\
  5*(8*k-4*w+a+e)+15*e-42*i-21-15*a-20*(3*e+v-2*i)<=2*p):=by
 rcases h.fix with t|⟨t,_,g⟩
 ·right
  by_cases d:a=1
  ·exact .inl d
  right
  obtain⟨l,_⟩:=h.pay.litH (by have:=q.hi;have:=h.q.hH;omega) q.hw q.eq (le_antisymm t h.pay.OY.1)
  unfold uct.byV at l
  simp only[max_def] at l
  split_ifs at l<;>omega
 exact .inl ⟨t,g⟩
end
section
lemma neg{k r e w a H c b v i p T u z L f:ℤ}
 (h:uba k r e w a H 0 c b v i p T u z L f)(q:aUU k r e w v i):
 0<=w\/(w<=-1/\v<=k+w):=by
 by_cases m:0<=w
 ·exact .inl m
 have hi:=h.q.hi
 have hv:=h.q.hv
 have g:=q.neg oT
 by_cases d:v=1
 ·have:=(q.hv d).2.2.2 oT
  omega
 omega
end
end jZ.jY.uba
namespace jZ.jY
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
lemma k3G{P:ℤ}(hp:128<=P):Rules53 .f P ⟨6303629368,4733421882,-15039093880,3383300220,4147641493,-5840605311,-1327324355,0,1289531002,3312955932,0,2960,-2927359912,2120,191274374,0,72727795⟩:=by
 constructor
 intro k r e w a H c b v i p T u z L xT yT h j wg hz E
 have A:=h.pay.OY.1
 have B:=h.q.hc
 have D:=h.q.hi
 have F:=h.q.hL
 have I:=h.q.he.2
 have J:=h.bi
 have K:=h.cz
 obtain⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.aCM
 have j:128<=H:=by unfold ubJ at j;split at j<;>omega
 simp only[jA.MS,jA.val,zero_mul,mul_zero,add_zero,zero_add]
 obtain⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz;change udL _ _ _ _ _ at E;rcases E with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩;linarith only[j,D,J,A,un,B,K,ezr,erz,kz,kwz,t,l,y];linarith only[j,D,J,h.q.he.1,A,un,uv,yn,B,K,F,ezr,erz,t,y,h.bGs]
 have U:4*(k-r+w)<=-H:=by have:=h.q.hH;omega
 rcases h.ucJ with ⟨m,o⟩|⟨m,o⟩|⟨m,o,s,O⟩|⟨m,o,s,O⟩|⟨m,o,s,O⟩|⟨m,o,s,O⟩|⟨m,o,s,O⟩;rcases h.fix with n|⟨n,C,wa⟩;linarith only[j,D,J,h.so,uv,B,K,F,ez,kz,kwz,U,y,m,n];linarith only[j,J,I,h.so,uv,uk,B,K,F,ez,kwz,U,y,m,C];linarith only[j,D,J,ut,uv,uk,B,K,F,ez,kz,kwz,U,y,m];linarith only[j,D,J,I,A,uv,B,K,F,ez,kz,kwz,U,y,o,s];linarith only[j,D,J,I,A,uv,B,K,F,ez,kz,kwz,U,y,o,s];linarith only[j,D,J,I,A,uv,B,K,F,ez,kz,kwz,U,y,o,s];linarith only[j,D,J,I,A,uv,B,K,F,ez,kz,kwz,U,y,o,s];linarith only[j,D,J,I,A,uv,B,K,F,ez,kz,kwz,U,y,o,s]
 intro k r e w a H G c b v i p T u z L xT yT h j wg S ie hw hf hp E
 have A:=h.pay.OY.1
 have B:=h.bGs
 have D:=h.q.hL
 have F:=h.q.hv.2
 have I:=h.b0
 have J:=h.so
 have K:=h.cz
 obtain⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.aCM
 have j:128<=H:=by unfold ubJ at j;split at j<;>omega
 simp only[jA.MS,jA.val,zero_mul,mul_zero,add_zero,zero_add]
 obtain⟨ef,gr,her,lf⟩:=h.outside S hw hf
 obtain⟨qf,fx⟩:=E;change cd3 _ _ _ at qf;rcases qf with ⟨t,y⟩|⟨t,y⟩;rcases fx (by have:=h.q.hH;omega) with x|x;linarith only[j,I,F,h.q.ha,h.q.he.2,J,A,un,uv,ue,h.q.hc,K,D,S,her,y,x];linarith only[j,I,F,J,A,un,uv,ue,yn,h.q.hc,K,D,S,her,y,x,B];rcases hp with a1|⟨a1,l⟩|a1;linarith only[j,h.q.hi,I,J,A,un,uv,yn,cm,K,D,ie,gr,her,t,y,B];linarith only[j,h.q.hi,I,J,A,un,uv,ue,yn,cm,K,D,gr,her,a1,y,B];linarith only[j,h.q.hi,I,F,J,A,uv,ue,yn,cm,K,D,gr,her,a1,y,B]
 intro k r e w a H G c b v i p T u z L xT yT h j S ie hk hs hv hL hX E
 have A:=h.pay.OY.1
 have B:=h.q.he.2
 have D:=h.q.hv.2
 have F:=h.b0
 have I:=h.so
 have J:=h.cz
 have K:=h.q.hi
 have N:=h.q.hc
 have Q:=h.q.ha
 obtain⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.aCM
 have j:128<=H:=by unfold ubJ at j;split at j<;>omega
 simp only[jA.MS,jA.val,zero_mul,mul_zero,add_zero,zero_add]
 have V:2*v<=r:=by have:=h.q.hv;have:=K;have:=h.q.hr;by_cases t:v=1<;>[have:=hv t;skip]<;>omega
 obtain⟨M,nu,lmu,xmu,nuq,Tj,eqn⟩:=E;obtain g|g:=h.step S;specialize eqn g;simp only[TU.spec,ubL,ubM] at eqn;rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩;rcases nu with m|m;linarith only[j,F,D,Q,B,I,A,un,uv,N,J,S,hs,V,lmu,t,y,m];linarith only[j,F,D,B,I,A,un,uv,N,J,S,hk,V,lmu,t,y,m];rcases nu with m|m;linarith only[j,F,D,Q,B,I,A,un,uv,N,J,S,hs,V,t,l,y,m];linarith only[j,F,D,B,I,A,un,uv,N,J,S,hk,V,t,l,y,m];rcases nu with m|m;linarith only[j,F,D,Q,B,I,A,un,uv,N,J,S,hs,V,lmu,t,y,m];obtain n|n:=h.avm 31;linarith only[j,F,D,B,I,A,un,uv,N,J,S,hk,lmu,t,y,m,n];linarith only[j,F,D,B,I,A,un,uv,N,J,S,hk,V,lmu,t,y,m,n];rcases h.fix with m|⟨m,o,s⟩;rcases h.alj with n|⟨n,C,wa,wc,wd,wb⟩;linarith only[j,F,re,I,A,uv,ue,cm,J,hk,V,hL,l,y,g,n]
 have we:1<=e:=by have:=K;omega
 have wi:=hv n;linarith only[j,K,F,B,I,ut,uv,ue,cm,J,hk,V,l,y,g,wi];linarith only[j,F,re,I,uv,ue,cm,J,hk,V,hL,l,y,g,m,o]
 have y:=Tj (by have:=h.q.hH;omega);simp only[TU.spec,ubL,ubM] at y;rcases nu with m|m;linarith only[j,K,F,Q,B,I,A,un,uv,N,cm,J,hs,V,hL,g,y,m];rcases uca nuq with n|⟨n,C⟩;linarith only[j,F,D,B,I,A,un,uv,cm,J,hk,V,lmu,g,y,m,n];rcases h.bucket S with W|⟨W,R⟩|⟨W,R⟩|⟨W,R⟩;linarith only[j,K,F,B,I,A,uv,ue,cm,J,hk,V,g,y,m,n,W];linarith only[j,K,F,B,I,A,uv,ue,J,hk,V,hL,g,y,m,n,R];rcases h.fix with wj|⟨wj,wk,wp⟩;rcases h.alj with wf|⟨wf,wq,wr,ws,wt,wu⟩;linarith only[j,F,re,I,A,uv,ue,J,hk,V,hL,y,n,C,W,R,wf]
 have wv:1<=e:=by have:=K;omega
 have wl:=hv wf;linarith only[j,K,F,B,I,ut,uv,ue,J,hk,V,y,n,C,W,R,wl];linarith only[j,F,re,I,uv,ue,J,hk,V,hL,y,n,C,W,R,wj,wk];linarith only[j,K,F,B,I,A,uv,ue,cm,J,hk,V,hL,y,m,n,R]
 intro k r e w a H G c b v i p T u z L xT yT h j wg d E
 have A:=h.q.hv.2
 have B:=h.q.he.2
 have D:=h.pay.OY.1
 have F:=h.cz
 have I:=h.q.hL
 have J:=h.q.hc
 have K:=h.b0
 have M:=h.so
 have N:=h.bi
 have Q:=h.q.hi
 obtain⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.aCM
 have j:128<=H:=by unfold ubJ at j;split at j<;>omega
 simp only[jA.MS,jA.val,zero_mul,mul_zero,add_zero,zero_add]
 have S:=d.hi
 have ie:=d.src
 obtain⟨lm,la,lb⟩:=h.amH d
 have hw:r+1<=w:=d.hw
 obtain⟨Tj,hb2,hb3,one,se⟩:=E;rcases h.bucket S with g|⟨g,cg⟩|⟨g,cg⟩|⟨g,cg⟩;specialize one g;simp only[ase,TU.spec,ubL,ubM] at one;rcases one with ⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y⟩|⟨t,y⟩|⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y,_⟩|⟨t,y⟩;linarith only[j,K,A,B,D,uv,ue,J,F,S,d.eq,d.w2,lm,la,y,t,l];linarith only[j,K,A,h.q.ha,B,D,uv,J,F,I,S,d.eq,d.w2,lm,la,y,t];linarith only[j,K,A,B,re,M,D,uv,J,F,d.eq,d.w2,lm,la,y,t,l];linarith only[j,K,A,B,M,ut,uv,av,J,F,I,S,d.eq,lm,la,y,t];linarith only[j,K,A,h.q.ha,B,D,uv,J,cm,F,d.eq,d.w2,lm,la,y,t,l];linarith only[j,K,A,B,M,ut,uv,av,J,F,I,S,d.eq,lm,la,y,t];rcases h.ubv d with ⟨m,o⟩|⟨m,o,s,O⟩|⟨m,o,s,O⟩|⟨m,o,s,O,wh⟩|⟨m,o,s,O,wh⟩;rcases h.fix with n|⟨n,C,wa⟩;linarith only[j,N,A,B,uv,av,cm,F,d.w2,d.w5,lm,g,y,t,l,m,n];linarith only[j,N,A,B,av,cm,F,d.eq,d.w2,d.w5,lm,g,y,t,l,m,C];rcases h.alj with n|⟨n,C,wa,wc,wd,wb⟩;linarith only[j,N,A,ut,uv,av,cm,F,ie,d.eq,d.w2,g,y,t,l,s,n]
 have we:1<=e:=by have:=Q;omega
 linarith only[j,Q,N,B,ut,cm,F,d.eq,d.w2,g,y,t,l,s,n,C,wb];rcases h.alj with n|⟨n,C,wa,wc,wd,wb⟩;linarith only[j,N,B,ut,av,cm,F,d.eq,d.w2,d.w5,lm,g,y,t,l,m,n]
 have we:1<=e:=by have:=Q;omega
 linarith only[j,Q,N,B,ut,cm,F,d.eq,d.w2,d.w5,g,y,t,l,n,C,wb];linarith only[j,N,A,ut,cm,F,ie,d.eq,d.w2,d.w5,lm,g,y,t,l,m,s];linarith only[j,N,A,ut,cm,F,ie,d.eq,d.w2,d.w5,lm,g,y,t,l,m,s];rcases se g t with ⟨wm,y7⟩|wn;simp only at y7;linarith only[j,K,A,B,M,D,uv,cm,F,I,d.eq,d.w2,lm,la,g,y7,wm];linarith only[j,K,A,B,M,D,uv,cm,F,I,d.eq,d.w2,lm,la,g,y,wn]
 have y:=Tj (by have:=h.q.hH;omega);simp only[TU.spec,ubL,ubM] at y
 have wo:=hb2 g;linarith only[j,K,A,B,M,D,uv,ue,F,I,d.eq,hw,d.w2,la,g,cg,y]
 have y:=Tj (by have:=h.q.hH;omega);simp only[TU.spec,ubL,ubM] at y
 have wo:=hb3 g;linarith only[j,K,A,B,M,D,uv,ue,F,I,d.eq,hw,d.w2,la,g,cg,y]
 have y:=Tj (by have:=h.q.hH;omega);simp only[TU.spec,ubL,ubM] at y;linarith only[j,K,A,B,M,D,uv,ue,J,cm,F,I,d.eq,d.w2,la,cg,y]
end ProximityPrize.SubmissionBinaryLower.jZ.jY
end UnitPriceSiteF128y60
section UnitSiteMargin67
namespace ProximityPrize.SubmissionBinaryLower.jZ.jY.uba
open ubQ
set_option maxHeartbeats 2000000
variable {k r e w a H G c b v i p T u z L xT:ℤ}
lemma btz(h:uba k r e w a H G c b v i p T u z L xT):
 T<=0\/(2<=T/\5*(8*k-4*w+a+e)-4*T+10*u+48*i-28<=p):=by
 rcases h.fix with t|⟨t,_,_⟩
 ·exact .inl t
 exact .inr ⟨t,h.pay.fixed67 oT⟩
private lemma wO(q x y z r s t:ℤ)
 (d:0<=q+20*max x (max (min y z) (max r (max (s/6) (t/12))))):
 0<=q+20*x\/(0<=q+20*y/\0<=q+20*z)\/0<=q+20*r \/
 0<=6*q+20*s\/0<=12*q+20*t:=by omega
lemma cfj(h:uba k r e w a H 0 c b v i p T u z L xT):
 2<=T\/k<=a-2*w \/
 0<=2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+31+15*a+20*(3*(1-e)+v-2*i) \/
 (0<=2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+31+15*a+20*(a+3*(1-e)+e-4*w) /\
  0<=2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+31+15*a+20*(2*(1-e)+r+1-2*w)) \/
 0<=2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+31+15*a+20*(3*r-2*a+2*(1-e)-e+1) \/
 0<=6*(2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+31+15*a)+20*(-a-12*w+8*r+10*(1-e)-3*e+i+8) \/
 0<=12*(2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+31+15*a)+20*(-4*a-20*w+16*r+19*(1-e)-7*e+16):=by
 rcases h.fix with t|⟨t,_,_⟩
 ·right
  rcases h.pay.litZ67 rfl (le_antisymm t h.pay.OY.1) with l|d
  ·exact .inl l
  right
  apply wO
  change 0<=2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+31+15*a+20*uct.b4i a w r e i v
  split at d<;>omega
 exact .inl t
lemma zero81(h:uba k r e w a H 0 c b v i p T u z L xT):
 2<=T\/k<=a-2*w \/
 0<=2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+31+15*(2*r+3-a)+20*(3*(1-e)+v-2*i) \/
 (0<=2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+31+15*(2*r+3-a)+20*(a+3*(1-e)+e-4*w) /\
  0<=2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+31+15*(2*r+3-a)+20*(2*(1-e)+r+1-2*w)) \/
 0<=2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+31+15*(2*r+3-a)+20*(3*r-2*a+2*(1-e)-e+1) \/
 0<=6*(2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+31+15*(2*r+3-a))+20*(-a-12*w+8*r+10*(1-e)-3*e+i+8) \/
 0<=12*(2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+31+15*(2*r+3-a))+20*(-4*a-20*w+16*r+19*(1-e)-7*e+16):=by
 rcases h.fix with t|⟨t,_,_⟩
 ·right
  rcases h.pay.litZ67 rfl (le_antisymm t h.pay.OY.1) with l|d
  ·exact .inl l
  right
  apply wO
  change 0<=2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+31+15*(2*r+3-a)+20*uct.b4i a w r e i v
  split at d<;>omega
 exact .inl t
end ProximityPrize.SubmissionBinaryLower.jZ.jY.uba
end UnitSiteMargin67
section UnitAffineZero68
namespace ProximityPrize.SubmissionBinaryLower.jZ.jY.uba
open ubQ
set_option maxHeartbeats 2000000
variable {k r e w a H G c b v i p T u z L xT:ℤ}
private lemma wP(q x y z r s t:ℤ)
 (d:0<=q+20*max x (max (min y z) (max r (max (s/6) (t/12))))):
 0<=q+20*x\/(0<=q+20*y/\0<=q+20*z)\/0<=q+20*r \/
 0<=6*q+20*s\/0<=12*q+20*t:=by omega
lemma ucM(h:uba k r e w a H 0 c b v i p T u z L xT):
 2<=T\/k<=a-2*w\/a<=1 \/
 0<=2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+21+15*a+20*(3*(1-e)+v-2*i) \/
 (0<=2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+21+15*a+20*(a+3*(1-e)+e-4*w) /\
  0<=2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+21+15*a+20*(2*(1-e)+r+1-2*w)) \/
 0<=2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+21+15*a+20*(3*r-2*a+2*(1-e)-e+1) \/
 0<=6*(2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+21+15*a)+20*(-a-12*w+8*r+10*(1-e)-3*e+i+8) \/
 0<=12*(2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+21+15*a)+20*(-4*a-20*w+16*r+19*(1-e)-7*e+16):=by
 rcases h.fix with t|⟨t,_,_⟩
 ·right
  rcases h.pay.litZ67 rfl (le_antisymm t h.pay.OY.1) with l|d
  ·exact .inl l
  right
  by_cases f:a<=1
  ·exact .inl f
  right
  apply wP
  change 0<=2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+21+15*a+20*uct.b4i a w r e i v
  split at d<;>omega
 exact .inl t
end ProximityPrize.SubmissionBinaryLower.jZ.jY.uba
end UnitAffineZero68
section ZW2Engine
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace ProximityPrize.SubmissionBinaryLower.MO
open ProximityPrize.SubmissionBinaryLower.jZ.jY
inductive Row:Type
 | nil:Row
 | cons (v:Nat)(neg:Bool)(mag:Nat)(tl:Row):Row
private abbrev r0:Row:=Row.nil
private abbrev rp(v m:Nat)(a:Row):Row:=Row.cons v false m a
private abbrev rn(v m:Nat)(a:Row):Row:=Row.cons v true m a
def getI:List Int->Nat->Int
 | [],_=>0
 | x::_,0=>x
 | _::xs,n+1=>getI xs n
def evalR(env:List Int):Row->Int
 | .nil=>0
 | .cons v false m tl=>(m:Int)*getI env v+evalR env tl
 | .cons v true m tl=>-(m:Int)*getI env v+evalR env tl
def PK(env:List Int):List Row->Prop
 | []=>True
 | r::rs=>0<=evalR env r/\PK env rs
def b1e:Int->Bool
 | .ofNat 0=>true
 | _=>false
def agI(v:Nat)(x:Int)(a:Row):Row:=
 match x with
 | .ofNat 0=>a
 | .ofNat n=> .cons v false n a
 | .negSucc n=> .cons v true (Nat.add n 1) a
def isContra:Row->Bool
 | .cons 0 true m .nil=>Nat.ble 1 m
 | _=>false
noncomputable def cQQ (a:Nat):Row->Row:=
 @Row.rec (fun _=>Row) .nil (fun u n m _ b=> .cons u n (Nat.mul a m) b)
noncomputable def cxV (a:Nat)(r:Row):Row:=
 @Bool.casesOn (fun _=>Row) (Nat.beq a 1) (cQQ a r) r
def aRa(u:Nat)(n1:Bool)(a:Nat)(d:Bool)(b:Nat)(c:Row):Row:=
  @Bool.casesOn (fun _=>Row) n1
    (@Bool.casesOn (fun _=>Row) d
      (.cons u false (Nat.add a b) c)
      (@Bool.casesOn (fun _=>Row) (Nat.beq a b)
        (@Bool.casesOn (fun _=>Row) (Nat.ble b a)
          (.cons u true (Nat.sub b a) c)
          (.cons u false (Nat.sub a b) c))
        c))
    (@Bool.casesOn (fun _=>Row) d
      (@Bool.casesOn (fun _=>Row) (Nat.beq a b)
        (@Bool.casesOn (fun _=>Row) (Nat.ble b a)
          (.cons u false (Nat.sub b a) c)
          (.cons u true (Nat.sub a b) c))
        c)
      (.cons u true (Nat.add a b) c))
noncomputable def comb (a b:Nat):Row->Row->Row:=
  @Row.rec (fun _=>Row->Row)
    (fun l=>cxV b l)
    (fun u g e k j=>
      @Row.rec (fun _=>Row)
        (cxV a (.cons u g e k))
        (fun v h f c d=>
          @Bool.casesOn (fun _=>Row) (Nat.beq u v)
            (@Bool.casesOn (fun _=>Row) (Nat.ble u v)
              (.cons v h (Nat.mul b f) d)
              (.cons u g (Nat.mul a e) (j (.cons v h f c))))
            (aRa u g (Nat.mul a e) h (Nat.mul b f) (j c))))
noncomputable def coeff (v:Nat):Row->Nat:=
  @Row.rec (fun _=>Nat) 0 (fun u _ m _ a=>
    @Bool.casesOn (fun _=>Nat) (Nat.beq u v)
      (@Bool.casesOn (fun _=>Nat) (Nat.ble u v) 0 a)
      m)
noncomputable def elim (a b:Row)(v:Nat):Row:=
 comb (coeff v b) (coeff v a) a b
noncomputable def bfH:List Row->Nat->Row:=
  @List.rec Row (fun _=>Nat->Row) (fun _=> .nil) (fun r _ a n=>
    @Nat.casesOn (fun _=>Row) n r (fun m=>a m))
def cVi(u:Nat):Int:=
 @Bool.casesOn (fun _=>Int) (Nat.beq (Nat.mod u 2) 0)
  (Int.negSucc (Nat.div u 2))
  (Int.ofNat (Nat.div u 2))
def cVh(a:Nat):Int×Nat:=
 let w:=Nat.mod a 524288
 @Bool.casesOn (fun _=>Int×Nat) (Nat.beq (Nat.mod w 2) 0)
  (cVi (Nat.div w 2),Nat.div a 524288)
  (cVi (Nat.mod (Nat.div w 2) 256),Nat.div a 512)
noncomputable def bzo:Nat->List Row->Row->Nat->Bool:=
  @Nat.rec (fun _=>List Row->Row->Nat->Bool)
    (fun _ e _=>isContra e)
    (fun _ f c e d=>
      @Bool.casesOn (fun _=>Bool) (Nat.beq d 0)
        (let w:=Nat.mod d 1048576
         @Bool.casesOn (fun _=>Bool) (Nat.beq (Nat.mod w 2) 0)
           (let a:=Nat.mod (Nat.div w 2) 128
            let b:=Nat.mod (Nat.div w 256) 128
            let v:=Nat.mod (Nat.div w 32768) 32
            let g:=elim (bfH c a) (bfH c b) v
            f (g::c) g (Nat.div d 1048576))
           (let b:=Nat.mod (Nat.div w 2) 128
            let v:=Nat.mod (Nat.div w 256) 32
            f c (elim e (bfH c b) v) (Nat.div d 8192)))
        (isContra e))
noncomputable def btg (b:List Row)(a:Nat):Bool:=
 bzo 64 b (bfH b (Nat.mod a 128)) (Nat.div a 128)
noncomputable def ctn (f:List Row->Nat->List Nat->Option (Nat×List Nat))
    (a:List Row):List (List Row)->Nat->List Nat->Option (Nat×List Nat):=
  @List.rec (List Row) (fun _=>Nat->List Nat->Option (Nat×List Nat))
    (fun t b=>some (t,b))
    (fun c _ d t b=>
      @Option.casesOn (Nat×List Nat) (fun _=>Option (Nat×List Nat))
        (f (c ++ a) t b) none (fun p=>d p.1 p.2))
noncomputable def aJV (b:Nat->List (List Row))(c:Nat->Int->List (List Row)):
    Nat->List Row->Nat->List Nat->Option (Nat×List Nat):=
  @Nat.rec (fun _=>List Row->Nat->List Nat->Option (Nat×List Nat))
    (fun _ _ _=>none)
    (fun _ f a t g=>
      let w:=Nat.mod t 256
      let j:=Nat.mod w 4
      @Bool.casesOn (fun _=>Option (Nat×List Nat)) (Nat.beq j 0)
        (@Bool.casesOn (fun _=>Option (Nat×List Nat)) (Nat.beq j 1)
          (@Bool.casesOn (fun _=>Option (Nat×List Nat)) (Nat.beq j 2)
            (let k:=Nat.mod (Nat.div w 4) 16
             let p:=cVh (Nat.div t 64)
             ctn f a (c k p.1) p.2 g)
            (let v:=Nat.mod (Nat.div w 4) 32
             let p:=cVh (Nat.div t 128)
             let l:Row:=agI 0 p.1 (.cons v true 1 .nil)
             let m:Row:=agI 0 (Int.sub (Int.neg p.1) 1) (.cons v false 1 .nil)
             @Option.casesOn (Nat×List Nat) (fun _=>Option (Nat×List Nat))
               (f (l::a) p.2 g) none (fun q=>f (m::a) q.1 q.2)))
          (let h:=Nat.mod (Nat.div w 4) 32
           ctn f a (b h) (Nat.div t 128) g))
        (@List.casesOn Nat (fun _=>Option (Nat×List Nat)) g none
          (fun d e=>
            @Bool.casesOn (fun _=>Option (Nat×List Nat)) (btg a d)
              none (some (Nat.div t 4,e)))))
section Sound
def ce4(a:Bool)(m:Nat):Int:=if a then -(m:Int) else (m:Int)
lemma ctG(env:List Int)(u:Nat)(n:Bool)(m:Nat)(a:Row):
  evalR env (.cons u n m a)=ce4 n m*getI env u+evalR env a:=by
 cases n<;>rfl
lemma abi(env:List Int)(v:Nat)(x:Int)(a:Row):
  evalR env (agI v x a)=x*getI env v+evalR env a:=by
 match x with
 | .ofNat 0=>change evalR env a=0*getI env v+evalR env a;simp
 | .ofNat (_+1)=>rfl
 | .negSucc n=>
  change -((Nat.add n 1:Nat):Int)*getI env v+evalR env a=_
  simp only[Int.negSucc_eq,Nat.add_eq];push_cast;ring
lemma elS(env:List Int)(a:Nat):
  ∀ xs:Row,evalR env (cQQ a xs)=(a:Int)*evalR env xs
 | .nil=>by simp[cQQ,evalR]
 | .cons u false m tl=>by
  change (Nat.mul a m:Int)*getI env u+evalR env (cQQ a tl)=_
  rw[elS env a tl];simp only[evalR,Nat.mul_eq,Nat.cast_mul];ring
 | .cons u true m tl=>by
  change -(Nat.mul a m:Int)*getI env u+evalR env (cQQ a tl)=_
  rw[elS env a tl];simp only[evalR,Nat.mul_eq,Nat.cast_mul];ring
lemma fH9(env:List Int)(a:Nat)(r:Row):
    evalR env (cxV a r)=(a:Int)*evalR env r:=by
  unfold cxV
  cases h:Nat.beq a 1
  ·exact elS env a r
  · have b:a=1:=Nat.eq_of_beq_eq_true h
    subst b;simp
lemma ikR(env:List Int)(u:Nat)(n1:Bool)(a:Nat)(h:Bool)(b:Nat)(d:Row):
    evalR env (aRa u n1 a h b d)=(ce4 n1 a+ce4 h b)*getI env u+evalR env d:=by
  unfold aRa ce4
  cases n1<;>cases h
  · change (Nat.add a b:Int)*getI env u+evalR env d=_
    simp only[Bool.false_eq_true, ↓reduceIte,Nat.add_eq,Nat.cast_add]
  · dsimp only
    cases h1:Nat.beq a b
    · cases h2:Nat.ble b a
      · have g:a < b:=by
          by_contra c;exact Bool.false_ne_true (h2.symm.trans (Nat.ble_eq.mpr oT))
        change -(Nat.sub b a:Int)*getI env u+evalR env d=_
        simp only[Bool.false_eq_true, ↓reduceIte,Nat.sub_eq]
        have e:((b-a:Nat):Int)=(b:Int)-(a:Int):=Int.ofNat_sub oT
        rw[e];ring
      · have c:b<=a:=Nat.le_of_ble_eq_true h2
        change (Nat.sub a b:Int)*getI env u+evalR env d=_
        simp only[Bool.false_eq_true, ↓reduceIte,Nat.sub_eq]
        have e:((a-b:Nat):Int)=(a:Int)-(b:Int):=Int.ofNat_sub c
        rw[e];ring
    · have f:a=b:=Nat.eq_of_beq_eq_true h1
      subst f;simp
  · dsimp only
    cases h1:Nat.beq a b
    · cases h2:Nat.ble b a
      · have g:a < b:=by
          by_contra c;exact Bool.false_ne_true (h2.symm.trans (Nat.ble_eq.mpr oT))
        change (Nat.sub b a:Int)*getI env u+evalR env d=_
        simp only[Bool.false_eq_true, ↓reduceIte,Nat.sub_eq]
        have e:((b-a:Nat):Int)=(b:Int)-(a:Int):=Int.ofNat_sub oT
        rw[e];ring
      · have c:b<=a:=Nat.le_of_ble_eq_true h2
        change -(Nat.sub a b:Int)*getI env u+evalR env d=_
        simp only[Bool.false_eq_true, ↓reduceIte,Nat.sub_eq]
        have e:((a-b:Nat):Int)=(a:Int)-(b:Int):=Int.ofNat_sub c
        rw[e];ring
    · have f:a=b:=Nat.eq_of_beq_eq_true h1
      subst f;simp
  · change -(Nat.add a b:Int)*getI env u+evalR env d=_
    simp only[↓reduceIte,Nat.add_eq,Nat.cast_add];ring
lemma epf(env:List Int)(a b:Nat):
    ∀ xs ys:Row,evalR env (comb a b xs ys)=(a:Int)*evalR env xs+(b:Int)*evalR env ys
  | .nil,ys=>by change evalR env (cxV b ys)=_;rw[fH9];simp[evalR]
  | .cons u n1 m1 xs,ys=>by
    induction ys with
    | nil=>
      change evalR env (cxV a (.cons u n1 m1 xs))=_
      rw[fH9];simp[evalR]
    | cons v n2 m2 ys' ihy=>
      change evalR env (@Bool.casesOn (fun _=>Row) (Nat.beq u v)
        (@Bool.casesOn (fun _=>Row) (Nat.ble u v)
          (.cons v n2 (Nat.mul b m2) (comb a b (.cons u n1 m1 xs) ys'))
          (.cons u n1 (Nat.mul a m1) (comb a b xs (.cons v n2 m2 ys'))))
        (aRa u n1 (Nat.mul a m1) n2 (Nat.mul b m2) (comb a b xs ys')))=_
      cases h1:Nat.beq u v
      · cases h2:Nat.ble u v
        · rw[ctG,ihy,ctG env v n2 m2 ys']
          cases n2<;>simp only[ce4,Bool.false_eq_true, ↓reduceIte,Nat.mul_eq,Nat.cast_mul]<;>ring
        · rw[ctG,epf env a b xs (.cons v n2 m2 ys'),ctG env u n1 m1 xs]
          cases n1<;>simp only[ce4,Bool.false_eq_true, ↓reduceIte,Nat.mul_eq,Nat.cast_mul]<;>ring
      · have c:u=v:=Nat.eq_of_beq_eq_true h1
        subst c
        rw[ikR,epf env a b xs ys',ctG env u n1 m1 xs,ctG env u n2 m2 ys']
        cases n1<;>cases n2<;>simp only[ce4,Bool.false_eq_true, ↓reduceIte,Nat.mul_eq,Nat.cast_mul]<;>ring
lemma fNZ(env:List Int)(a b:Row)(v:Nat)
  (h1:0<=evalR env a)(h2:0<=evalR env b):0<=evalR env (elim a b v):=by
 unfold elim;rw[epf]
 exact add_nonneg (mul_nonneg (Int.natCast_nonneg _) h1) (mul_nonneg (Int.natCast_nonneg _) h2)
lemma cP8(env:List Int): ∀ (aiz:List Row)(i:Nat),PK env aiz->0<=evalR env (bfH aiz i)
 | [],_,_=>by simp[bfH,evalR]
 | r::_,0,⟨hr,_⟩ => hr
 | _::rs,i+1,⟨_,hrs⟩ => cP8 env rs i hrs
lemma aZd(env:List Int): ∀ (a b:List Row),PK env a->PK env b->PK env (a ++ b)
 | [],_,_,hb=>hb
 | _::as,b,⟨ha,has⟩,hb=>⟨ha,aZd env as b has hb⟩
lemma fEt(env:List Int)(h0:getI env 0=1)(r:Row)
  (b:0<=evalR env r)(a:isContra r=true):False:=by
 match r with
 | .cons 0 true m .nil=>
  have c:1<=m:=Nat.le_of_ble_eq_true a
  simp only[evalR,h0,mul_one,add_zero] at b;omega
 | .nil | .cons 0 false _ _ | .cons (_+1) _ _ _ | .cons 0 true _ (.cons _ _ _ _)=>
  exact Bool.false_ne_true a
lemma cbf(env:List Int)(h0:getI env 0=1):
    ∀ (n:Nat)(aiz:List Row)(acc:Row)(code:Nat),
      PK env aiz->0<=evalR env acc->bzo n aiz acc code=true->False
  | 0,_,acc,_,_,hacc,hok=>fEt env h0 acc hacc hok
  | n+1,aiz,acc,code,hpool,hacc,hok=>by
    change (@Bool.casesOn (fun _=>Bool) (Nat.beq code 0)
      (let w:=Nat.mod code 1048576
       @Bool.casesOn (fun _=>Bool) (Nat.beq (Nat.mod w 2) 0)
         (let a:=Nat.mod (Nat.div w 2) 128
          let b:=Nat.mod (Nat.div w 256) 128
          let v:=Nat.mod (Nat.div w 32768) 32
          let d:=elim (bfH aiz a) (bfH aiz b) v
          bzo n (d::aiz) d (Nat.div code 1048576))
         (let b:=Nat.mod (Nat.div w 2) 128
          let v:=Nat.mod (Nat.div w 256) 32
          bzo n aiz (elim acc (bfH aiz b) v) (Nat.div code 8192)))
      (isContra acc))=true at hok
    cases hz:Nat.beq code 0
    · rw[hz] at hok;dsimp only at hok
      set w:=Nat.mod code 1048576
      cases ht:Nat.beq (Nat.mod w 2) 0
      · rw[ht] at hok;dsimp only at hok
        set a:=Nat.mod (Nat.div w 2) 128
        set b:=Nat.mod (Nat.div w 256) 128
        set v:=Nat.mod (Nat.div w 32768) 32
        have c:=fNZ env (bfH aiz a) (bfH aiz b) v
          (cP8 env aiz a hpool) (cP8 env aiz b hpool)
        exact cbf env h0 n (elim (bfH aiz a) (bfH aiz b) v::aiz)
          (elim (bfH aiz a) (bfH aiz b) v) (Nat.div code 1048576) ⟨c,hpool⟩ c hok
      · rw[ht] at hok;dsimp only at hok
        exact cbf env h0 n aiz _ _ hpool
          (fNZ env acc _ _ hacc (cP8 env aiz _ hpool)) hok
    ·rw[hz] at hok;exact fEt env h0 acc hacc hok
lemma dwc(env:List Int)(h0:getI env 0=1)(a:List Row)(c:Nat)
  (b:PK env a)(d:btg a c=true):False:=
 cbf env h0 64 a _ _ b (cP8 env a _ b) d
lemma elw(env:List Int)
    (f:List Row->Nat->List Nat->Option (Nat×List Nat))
    (e: ∀ a t ls,PK env a->(f a t ls).isSome=true->False)
    (a:List Row)(b:PK env a):
    ∀ (brs:List (List Row))(t:Nat)(ls:List Nat),
      (∃ br∈brs,PK env br)->(ctn f a brs t ls).isSome=true->False
  | [],_,_,⟨_,hmem,_⟩,_=>nomatch hmem
  | br::brs',t,ls,⟨br0,hmem,hbr0⟩,hok=>by
    change (@Option.casesOn (Nat×List Nat) (fun _=>Option (Nat×List Nat))
      (f (br ++ a) t ls) none (fun p=>ctn f a brs' p.1 p.2)).isSome=true at hok
    cases hm:f (br ++ a) t ls with
    | none=>rw[hm] at hok;exact Bool.false_ne_true hok
    | some p=>
      rw[hm] at hok
      rcases List.mem_cons.mp hmem with d | c
      ·subst d;exact e (br0 ++ a) t ls (aZd env br0 a hbr0 b) (by rw[hm];rfl)
      ·exact elw env f e a b brs' p.1 p.2 ⟨br0,c,hbr0⟩ hok
lemma aWC(env:List Int)(h0:getI env 0=1)
    (a:Nat->List (List Row))
    (c: ∀ h, ∃ br∈a h,PK env br)
    (b:Nat->Int->List (List Row))
    (e: ∀ k val, ∃ br∈b k val,PK env br):
    ∀ (d:Nat)(aiz:List Row)(t:Nat)(ls:List Nat),
      PK env aiz->(aJV a b d aiz t ls).isSome=true->False
  | 0,_,_,_,_,hok=>Bool.false_ne_true hok
  | d+1,aiz,t,ls,hpool,hok=>by
    change (let w:=Nat.mod t 256
      let l:=Nat.mod w 4
      @Bool.casesOn (fun _=>Option (Nat×List Nat)) (Nat.beq l 0)
        (@Bool.casesOn (fun _=>Option (Nat×List Nat)) (Nat.beq l 1)
          (@Bool.casesOn (fun _=>Option (Nat×List Nat)) (Nat.beq l 2)
            (let k:=Nat.mod (Nat.div w 4) 16
             let p:=cVh (Nat.div t 64)
             ctn (aJV a b d) aiz (b k p.1) p.2 ls)
            (let v:=Nat.mod (Nat.div w 4) 32
             let p:=cVh (Nat.div t 128)
             let u:Row:=agI 0 p.1 (.cons v true 1 .nil)
             let x:Row:=agI 0 (Int.sub (Int.neg p.1) 1) (.cons v false 1 .nil)
             @Option.casesOn (Nat×List Nat) (fun _=>Option (Nat×List Nat))
               (aJV a b d (u::aiz) p.2 ls) none
               (fun q=>aJV a b d (x::aiz) q.1 q.2)))
          (let h:=Nat.mod (Nat.div w 4) 32
           ctn (aJV a b d) aiz (a h) (Nat.div t 128) ls))
        (@List.casesOn Nat (fun _=>Option (Nat×List Nat)) ls none
          (fun f g=>
            @Bool.casesOn (fun _=>Option (Nat×List Nat)) (btg aiz f)
              none (some (Nat.div t 4,g))))).isSome=true at hok
    dsimp only at hok
    set w:=Nat.mod t 256
    set l:=Nat.mod w 4
    cases h0op:Nat.beq l 0
    · rw[h0op] at hok;dsimp only at hok
      cases h1op:Nat.beq l 1
      · rw[h1op] at hok;dsimp only at hok
        cases h2op:Nat.beq l 2
        · rw[h2op] at hok;dsimp only at hok
          exact elw env (aJV a b d)
            (fun p o j n m=>aWC env h0 a c b e d p o j n m)
            aiz hpool (b _ _) _ _ (e _ _) hok
        · rw[h2op] at hok;dsimp only at hok
          set v:=Nat.mod (Nat.div w 4) 32
          set p:=cVh (Nat.div t 128)
          cases hm:aJV a b d (agI 0 p.1 (.cons v true 1 .nil)::aiz) p.2 ls with
          | none=>rw[hm] at hok;exact Bool.false_ne_true hok
          | some q=>
            rw[hm] at hok
            rcases le_or_gt (getI env v) p.1 with s | r
            · apply aWC env h0 a c b e d
                (agI 0 p.1 (.cons v true 1 .nil)::aiz) p.2 ls
              ·refine⟨?_,hpool⟩;rw[abi];dsimp only[evalR];rw[h0];omega
              ·rw[hm];rfl
            · apply aWC env h0 a c b e d
                (agI 0 (Int.sub (Int.neg p.1) 1) (.cons v false 1 .nil)::aiz) q.1 q.2
              · refine⟨?_,hpool⟩
                rw[abi];dsimp only[evalR];rw[h0]
                have:Int.sub (Int.neg p.1) 1=-p.1-1:=rfl
                rw[this];omega
              ·exact hok
      · rw[h1op] at hok;dsimp only at hok
        exact elw env (aJV a b d)
          (fun p o j n m=>aWC env h0 a c b e d p o j n m)
          aiz hpool (a _) _ _ (c _) hok
    · rw[h0op] at hok;dsimp only at hok
      cases ls with
      | nil=>exact Bool.false_ne_true hok
      | cons f g=>
        dsimp only at hok
        cases hl:btg aiz f
        ·rw[hl] at hok;exact Bool.false_ne_true hok
        ·exact dwc env h0 aiz f hpool hl
end Sound
def aRb(d:jA)(f:Bool):Row:=
 .cons 0 true 1 (
 agI 1 (-d.k) (
 agI 2 (-d.r) (
 agI 3 (-(d.e+if f then 0 else d.j)) (
 agI 4 (-d.w) (
 agI 7 (-d.g) (
 agI 8 (-d.c) (
 agI 9 (-(d.b-d.n)) (
 agI 10 (-d.v) (
 agI 11 (-d.n) (
 agI 12 (-d.p) (
 agI 13 (-(d.t+2*d.a)) (
 agI 14 (d.r+d.w+2*d.a) (
 agI 15 (-d.z) (
 agI 16 (-d.l) (
 agI 17 (-d.x) (
 agI 18 (-d.s) (
 agI 19 (-d.a) .nil)))))))))))))))))
lemma cbw(d:jA)(f:Bool)(k r e w a H G c b v i p T u z L g h M j:Int):
  evalR [1,k,r,e,w,a,H,G,c,b,v,i,p,T,u,z,L,g,h,a-a % 2,M,j] (aRb d f)=
  -(d.MS k r e w a G c b v i p T u z L g h (if f then 0 else e))-1:=by
 unfold aRb
 cases f<;>simp only[evalR,abi,getI,jA.MS,jA.val,Bool.false_eq_true, ↓reduceIte]<;>ring
def a8Q:List Row:=[
 rp 2 1 (rn 3 1 r0),
 rp 14 1 r0,
 rp 0 1 (rn 14 1 r0),
 rp 13 1 (rn 14 2 r0),
 rp 0 1 (rn 10 1 (rn 14 1 r0)),
 rp 5 1 (rn 10 1 (rn 14 3 r0)),
 rp 1 1 (rp 11 1 (rn 14 1 r0)),
 rp 2 1 (rp 11 1 (rn 14 2 r0)),
 rp 2 1 (rn 3 1 (rp 11 1 (rn 14 1 r0))),
 rp 19 1 r0,
 rp 5 1 (rn 19 1 r0),
 rp 0 1 (rn 5 1 (rp 19 1 r0)),
 rp 6 1 (rn 7 1 (rp 8 1 r0)),
 rp 0 170 (rn 1 40 (rp 2 40 (rp 4 20 (rp 11 155 (rp 12 3 (rp 13 24 (rp 14 12 r0))))))),
 rp 8 1 r0,
 rp 15 1 r0,
 rp 6 1 (rp 16 1 r0),
 rn 9 1 (rp 11 1 r0),
 rp 10 1 r0,
 rp 11 1 r0,
 rp 1 2 (rn 4 1 (rn 9 1 (rn 10 4 (rp 11 3 r0)))),
 rp 0 1 (rn 3 1 r0),
 rp 6 2 (rp 17 1 r0),
 rp 3 1 r0,
 rp 0 1 (rn 10 1 (rn 11 1 r0)),
 rp 13 1 r0,
 rp 9 1 r0,
 rp 12 1 r0,
 rp 2 1 r0,
 rp 0 1 (rp 2 2 (rn 5 1 (rp 11 1 r0))),
 rp 5 1 r0,
 rp 0 34 (rn 1 8 (rn 3 1 (rp 4 4 (rn 5 1 (rp 11 31 (rp 12 1 r0)))))),
 rp 1 4 (rp 2 1 (rn 4 2 (rp 11 6 r0))),
 rp 1 1 (rp 11 1 r0),
 rp 2 2 (rp 11 2 (rn 19 1 r0)),
 rn 0 16 (rp 6 1 r0)
]
def bz6(a:Int)(b:Bool):List Row:=
 if b then [agI 0 (-a) (rp 6 1 r0),agI 0 (a) (rn 6 1 r0)] else [agI 0 (-a) (rp 6 1 r0)]
def b1i:List Row:=[
 rp 7 1 r0,rn 7 1 r0,
 rp 0 1 (rn 3 1 (rn 10 1 (rn 11 1 r0))),
 rp 2 1 (rn 3 1 (rn 10 2 (rn 14 2 r0))),
 rp 2 1 (rn 3 1 (rn 4 1 (rn 10 2 (rp 11 1 r0)))),
 rp 1 1 (rn 10 2 (rp 11 1 r0)),
 rp 1 1 (rp 4 1 (rp 11 1 r0)),
 rn 4 2 (rp 5 1 (rp 11 2 r0))
]
def dw9:List Row:=[
 rn 6 1 (rp 7 1 r0),
 rp 3 1 (rn 10 1 (rn 11 1 r0)),
 rp 2 1 (rn 4 1 r0),
 rp 1 2 (rp 2 1 (rn 3 1 (rn 4 2 (rn 9 1 (rn 10 4 (rp 11 4 r0)))))),
 rp 2 1 (rn 7 1 r0),
 rp 2 1 (rn 3 1 (rn 6 1 r0)),
 rp 0 104 (rn 1 40 (rp 2 40 (rp 4 20 (rp 11 155 (rp 12 3 (rp 13 24 (rp 14 12 r0)))))))
]
def dwK:List Row:=[
 rn 6 1 (rp 7 1 r0),
 rp 3 1 (rn 10 1 (rn 11 1 r0)),
 rp 1 1 (rn 2 1 (rp 4 1 r0)),rn 1 1 (rp 2 1 (rn 4 1 r0)),
 rp 2 2 (rn 4 3 (rn 10 4 (rp 11 3 r0))),
 rp 2 1 (rn 10 2 r0),
 rp 16 1 r0,
 rp 6 1 (rp 17 1 r0),
 rp 6 1 (rp 16 1 (rn 20 1 r0)),
 rp 6 2 (rp 17 1 (rn 20 1 r0))
]
def bYF:List Row:=[
 rn 6 1 (rp 7 1 r0),
 rp 3 1 (rn 10 1 (rn 11 1 r0)),
 rn 0 1 (rn 2 1 (rp 4 1 r0)),
 rp 2 1 (rp 4 1 (rn 5 1 (rn 7 2 r0))),rn 2 1 (rn 4 1 (rp 5 1 (rp 7 2 r0))),
 rp 2 2 (rn 4 1 (rn 10 4 (rp 11 1 r0))),
 rp 0 2 (rp 2 4 (rn 3 2 (rn 4 5 (rp 7 4 (rp 11 5 r0))))),
 rp 2 6 (rn 3 1 (rn 5 3 (rn 7 4 (rp 11 3 r0)))),
 rp 1 2 (rn 3 1 (rn 4 1 (rp 5 1 (rn 9 2 (rn 10 4 (rp 11 4 r0)))))),
 rp 0 104 (rn 1 40 (rp 2 40 (rp 4 20 (rp 11 155 (rp 12 3 (rp 13 24 (rp 14 12 r0)))))))
]
def brI:List Row:=[
 rp 15 1 r0,rn 15 1 r0,rp 16 1 r0,rn 16 1 r0,rp 17 1 r0,rn 17 1 r0,rp 18 1 r0,rn 18 1 r0
]
def dvW:List Row:=[
 rn 6 1 (rp 7 1 r0),
 rp 3 1 (rn 10 1 (rn 11 1 r0)),
 rp 2 1 (rn 4 1 (rp 11 1 r0))
]
def bOS:List (List Row):=[
 [rn 10 1 r0],
 [rn 0 1 (rp 10 1 r0),rp 0 1 (rn 10 1 r0),rn 0 1 (rp 5 1 r0),rp 0 1 (rn 5 1 r0),rn 0 1 (rp 2 1 r0),rn 0 4 (rp 1 2 (rn 4 1 r0)),rn 13 1 r0,rn 14 1 r0]
]
def dwG:List (List Row):=[
 [rn 10 1 r0],
 [rn 0 1 (rp 10 1 r0),rp 0 1 (rn 10 1 r0),rn 0 1 (rp 5 1 r0),rp 0 1 (rn 5 1 r0),rn 0 2 (rp 2 1 r0),rn 0 4 (rp 1 2 (rn 4 1 r0)),rn 13 1 r0,rn 14 1 r0,
  rp 3 1 r0,rn 3 1 r0,rn 4 1 r0]
]
def dwF:List (List Row):=[
 [rn 10 1 r0],
 [rn 0 1 (rp 10 1 r0),rp 0 1 (rn 10 1 r0),rn 0 1 (rp 5 1 r0),rp 0 1 (rn 5 1 r0),rn 0 2 (rp 2 1 r0),rn 0 4 (rp 1 2 (rn 4 1 r0)),rn 13 1 r0,rn 14 1 r0]
]
def bmC:List (List Row):=[
 [rn 14 1 r0],
 [rn 0 1 (rp 14 1 r0),rn 0 2 (rp 13 1 r0),rn 0 3 (rp 5 1 r0),rn 0 2 (rp 2 1 (rp 11 1 r0)),rn 0 1 (rp 1 1 (rp 11 1 r0))]
]
def bn5:List (List Row):=[
 [rn 13 1 r0],
 [rn 0 2 (rp 13 1 r0),rn 10 1 r0,rn 1 40 (rn 3 5 (rp 4 20 (rn 5 5 (rp 12 1 (rp 13 18 (rn 14 10 r0))))))]
]
def bmB:List (List Row):=[
 [rn 13 1 r0],
 [rn 0 2 (rp 13 1 r0),rp 0 28 (rn 1 40 (rn 3 5 (rp 4 20 (rn 5 5 (rn 11 48 (rp 12 1 (rp 13 4 (rn 14 10 r0))))))))]
]
def dLM:List (List Row):=[
 [rn 0 2 (rp 13 1 r0),rn 1 40 (rn 3 5 (rp 4 20 (rn 5 5 (rp 12 1 (rp 13 18 (rn 14 10 r0))))))],
 [rn 13 1 r0,rn 1 1 (rn 4 2 (rp 5 1 r0))],
 [rn 13 1 r0,rn 0 1 (rp 1 1 (rp 4 2 (rn 5 1 r0))),rn 2 1 (rn 4 2 (rp 5 2 r0)),rp 0 76 (rn 1 40 (rn 3 5 (rp 4 20 (rp 5 10 (rp 10 20 (rp 11 2 (rp 12 2 r0)))))))],
 [rn 13 1 r0,rn 0 1 (rp 1 1 (rp 4 2 (rn 5 1 r0))),rn 2 1 (rn 4 2 (rp 5 2 r0)),rp 0 76 (rn 1 40 (rn 3 5 (rn 4 60 (rp 5 30 (rp 11 42 (rp 12 2 r0))))))],
 [rn 13 1 r0,rn 0 1 (rp 1 1 (rp 4 2 (rn 5 1 r0))),rn 2 1 (rn 4 2 (rp 5 2 r0)),rp 0 76 (rn 1 40 (rp 2 60 (rn 3 5 (rp 4 20 (rn 5 30 (rp 11 42 (rp 12 2 r0)))))))],
 [rn 13 1 r0,rn 0 1 (rp 1 1 (rp 4 2 (rn 5 1 r0))),rn 2 1 (rn 4 2 (rp 5 2 r0)),rp 0 46 (rn 1 40 (rn 2 40 (rn 3 5 (rn 4 100 (rp 5 80 (rp 11 42 (rp 12 2 r0)))))))],
 [rn 13 1 r0,rn 0 1 (rp 1 1 (rp 4 2 (rn 5 1 r0))),rn 2 1 (rn 4 2 (rp 5 2 r0)),rp 0 36 (rn 1 40 (rn 2 40 (rn 3 5 (rn 4 80 (rp 5 70 (rp 11 42 (rp 12 2 r0)))))))]
]
def dLK:List (List Row):=[
 [rp 4 1 r0],
 [rn 0 1 (rn 4 1 r0),rp 1 1 (rp 4 1 (rn 10 1 r0))]
]
def dzz:List (List Row):=[
 [rp 0 33 (rn 1 8 (rn 3 1 (rp 4 4 (rn 5 1 (rp 11 31 r0)))))],
 [rn 0 2 (rp 13 1 r0),rn 1 40 (rn 3 5 (rp 4 20 (rn 5 5 (rp 12 1 (rp 13 18 (rn 14 10 r0))))))],
 [rp 0 104 (rn 1 40 (rp 2 40 (rn 3 5 (rp 4 20 (rn 5 15 (rp 11 93 (rp 12 3 r0)))))))]
]
def bzi:List (List Row):=[
 [rp 6 1 (rn 7 1 r0),rn 6 1 (rp 7 1 r0)],
 [rp 6 2 (rn 7 1 r0),rn 6 2 (rp 7 1 r0),rp 7 1 (rn 8 1 r0),rn 7 1 (rp 8 1 r0)],
 [rp 6 3 (rn 7 1 r0),rn 6 3 (rp 7 1 r0),rn 7 2 (rp 8 3 r0)],
 [rn 6 4 (rp 7 1 r0),rn 6 4 (rp 8 1 r0)]
]
def cAf:List (List Row):=[
 [rn 0 2 (rp 13 1 r0),rn 1 40 (rn 3 5 (rp 4 20 (rn 5 5 (rp 12 1 (rp 13 18 (rn 14 10 r0))))))],
 [rn 13 1 r0,rp 2 2 (rp 3 1 (rn 4 1 (rn 5 1 r0))),rp 0 1 (rp 2 2 (rn 3 2 (rn 4 1 (rn 5 1 (rn 10 1 (rp 11 2 r0)))))),
  rp 0 51 (rn 1 40 (rp 2 40 (rn 5 10 (rp 11 42 (rp 12 2 r0)))))],
 [rn 13 1 r0,rn 0 2 (rp 3 3 (rp 10 1 (rn 11 2 r0))),rn 0 1 (rn 2 2 (rp 3 2 (rp 4 1 (rp 5 1 (rp 10 1 (rn 11 2 r0)))))),
  rp 0 31 (rn 1 40 (rp 3 40 (rp 4 20 (rp 5 10 (rp 10 20 (rp 11 2 (rp 12 2 r0)))))))],
 [rn 13 1 r0,rn 0 1 (rn 2 2 (rn 3 1 (rp 4 1 (rp 5 1 r0)))),rp 0 1 (rn 3 3 (rn 10 1 (rp 11 2 r0))),
  rp 0 25 (rn 1 40 (rn 3 40 (rp 4 20 (rn 5 5 (rp 11 21 (rp 12 1 r0)))))),
  rp 0 51 (rn 1 40 (rp 2 40 (rn 5 10 (rp 11 42 (rp 12 2 r0)))))],
 [rn 13 1 r0,rn 0 1 (rn 2 2 (rn 3 1 (rp 4 1 (rp 5 1 r0)))),rp 0 1 (rn 3 3 (rn 10 1 (rp 11 2 r0))),
  rp 0 25 (rn 1 40 (rn 3 40 (rp 4 20 (rn 5 5 (rp 11 21 (rp 12 1 r0)))))),
  rp 0 31 (rn 1 40 (rp 3 40 (rp 4 20 (rp 5 10 (rp 10 20 (rp 11 2 (rp 12 2 r0)))))))]
]
def cAg:List (List Row):=[
 [rn 0 2 (rp 13 1 r0),rn 1 40 (rn 3 5 (rp 4 20 (rn 5 5 (rp 12 1 (rp 13 18 (rn 14 10 r0))))))],
 [rp 0 1 (rn 5 1 r0)],
 [rn 13 1 r0,rn 0 2 (rp 5 1 r0),rp 0 1 (rp 2 2 (rn 3 2 (rn 4 1 (rn 5 1 (rn 10 1 (rp 11 2 r0)))))),
  rp 0 41 (rn 1 40 (rp 2 40 (rn 5 10 (rp 11 42 (rp 12 2 r0)))))],
 [rn 13 1 r0,rn 0 2 (rp 5 1 r0),rn 0 1 (rn 2 2 (rp 3 2 (rp 4 1 (rp 5 1 (rp 10 1 (rn 11 2 r0)))))),
  rp 0 21 (rn 1 40 (rp 3 40 (rp 4 20 (rp 5 10 (rp 10 20 (rp 11 2 (rp 12 2 r0)))))))]
]
def cxo:List (List Row):=[
 [rn 0 2 (rp 13 1 r0)],
 [rn 0 1 (rp 11 1 r0)],
 [rp 0 1 (rn 5 1 r0)],
 [rp 3 1 r0,rn 3 1 r0],
 [rp 2 2 (rn 4 1 (rn 5 1 r0))],
 [rp 0 152 (rn 1 80 (rp 2 90 (rn 4 5 (rn 5 40 (rp 12 4 r0)))))]
]
def dzB:List (List Row):=[
 [rn 0 2 (rp 13 1 r0)],
 [rn 1 1 (rn 4 2 (rp 5 1 r0))],
 [rn 3 1 r0],
 [rp 2 2 (rn 5 1 r0)]
]
def dzC:List (List Row):=[
 [rn 0 2 (rp 13 1 r0)],
 [rn 1 1 (rn 4 2 (rp 5 1 r0))],
 [rp 0 76 (rn 1 40 (rn 3 50 (rp 4 20 (rp 5 10 (rp 10 20 (rp 11 2 (rp 12 2 r0)))))))],
 [rp 0 76 (rn 1 40 (rn 3 30 (rn 4 60 (rp 5 30 (rp 11 42 (rp 12 2 r0)))))),
  rp 0 76 (rn 1 40 (rp 2 20 (rn 3 30 (rn 4 20 (rp 5 10 (rp 11 42 (rp 12 2 r0)))))))],
 [rp 0 76 (rn 1 40 (rp 2 60 (rn 3 50 (rp 4 20 (rn 5 30 (rp 11 42 (rp 12 2 r0)))))))],
 [rp 0 456 (rn 1 240 (rp 2 160 (rn 3 200 (rn 4 120 (rp 5 40 (rp 11 272 (rp 12 12 r0)))))))],
 [rp 0 892 (rn 1 480 (rp 2 320 (rn 3 400 (rn 4 160 (rp 5 40 (rp 11 504 (rp 12 24 r0)))))))]
]
def dLN:List (List Row):=[
 [rn 0 2 (rp 13 1 r0)],
 [rn 1 1 (rn 4 2 (rp 5 1 r0))],
 [rp 0 1 (rn 5 1 r0)],
 [rp 0 66 (rn 1 40 (rn 3 50 (rp 4 20 (rp 5 10 (rp 10 20 (rp 11 2 (rp 12 2 r0)))))))],
 [rp 0 66 (rn 1 40 (rn 3 30 (rn 4 60 (rp 5 30 (rp 11 42 (rp 12 2 r0)))))),
  rp 0 66 (rn 1 40 (rp 2 20 (rn 3 30 (rn 4 20 (rp 5 10 (rp 11 42 (rp 12 2 r0)))))))],
 [rp 0 66 (rn 1 40 (rp 2 60 (rn 3 50 (rp 4 20 (rn 5 30 (rp 11 42 (rp 12 2 r0)))))))],
 [rp 0 396 (rn 1 240 (rp 2 160 (rn 3 200 (rn 4 120 (rp 5 40 (rp 11 272 (rp 12 12 r0)))))))],
 [rp 0 772 (rn 1 480 (rp 2 320 (rn 3 400 (rn 4 160 (rp 5 40 (rp 11 504 (rp 12 24 r0)))))))]
]
def iyJ(m:TU):List (List Row):=
 match m with
 | .g=>[
   [rp 1 1 (rn 2 1 (rp 4 1 r0)),rn 1 1 (rp 2 1 (rn 4 1 r0)),rp 16 1 r0,rp 17 1 r0,rp 18 1 r0],
   [rp 1 4 (rn 2 4 (rp 4 4 (rn 6 1 r0))),rn 1 4 (rp 2 4 (rn 4 4 (rp 6 1 r0))),rp 6 4 (rp 18 1 r0)],
   [rp 1 4 (rn 2 4 (rp 4 4 (rn 6 2 r0))),rn 1 4 (rp 2 4 (rn 4 4 (rp 6 2 r0))),rp 6 8 (rp 18 1 r0)],
   [rp 1 4 (rn 2 4 (rp 4 4 (rn 6 3 r0))),rp 6 12 (rp 18 1 r0)],
   [rn 1 4 (rp 2 4 (rn 4 4 (rn 6 1 r0))),rn 1 12 (rp 2 12 (rn 4 12 (rp 18 1 r0)))]
  ]
 | .f=>[
   [rp 1 1 (rn 2 1 (rp 4 1 r0)),rn 1 1 (rp 2 1 (rn 4 1 r0)),rp 16 1 r0,rp 17 1 r0,rp 18 1 r0],
   [rp 1 4 (rn 2 4 (rp 4 4 (rn 6 1 r0))),rp 1 36 (rn 2 36 (rp 4 36 (rp 18 1 r0)))],
   [rn 1 4 (rp 2 4 (rn 4 4 (rn 6 1 r0))),rn 1 44 (rp 2 44 (rn 4 44 (rp 18 1 r0)))]
  ]
 | .even=>[
   [rp 1 1 (rn 2 1 (rp 4 1 r0)),rn 1 1 (rp 2 1 (rn 4 1 r0))],
   [rp 1 2 (rn 2 2 (rp 4 2 (rn 6 1 r0)))],
   [rn 1 2 (rp 2 2 (rn 4 2 (rn 6 1 r0)))]
  ]
 | _=>
  let a:=m.spec
  [
   [rp 1 1 (rn 2 1 (rp 4 1 r0)),rn 1 1 (rp 2 1 (rn 4 1 r0)),rp 16 1 r0,rp 17 1 r0,rp 18 1 r0],
   [rp 1 1 (rn 2 1 (rp 4 1 r0)),rn 1 1 (rp 2 1 (rn 4 1 r0)),rp 16 1 r0,rp 17 1 r0,rn 6 1 (rp 15 1 r0),agI 6 (-a.zero) (rp 18 1 r0)],
   [rp 1 4 (rn 2 4 (rp 4 4 (rn 6 1 r0))),rn 1 4 (rp 2 4 (rn 4 4 (rp 6 1 r0))),agI 6 (-a.one) (rp 18 1 r0)],
   [rp 1 4 (rn 2 4 (rp 4 4 (rn 6 1 r0))),rn 1 4 (rp 2 4 (rn 4 4 (rp 6 1 r0))),rn 6 1 (rp 15 1 r0),agI 6 (-a.zero) (rp 18 1 r0)],
   [rp 1 4 (rn 2 4 (rp 4 4 (rn 6 2 r0))),agI 6 (-a.low) (rp 18 1 r0)],
   [rp 1 4 (rn 2 4 (rp 4 4 (rp 6 1 r0))),rn 1 4 (rp 2 4 (rn 4 4 (rn 6 1 r0))),rp 6 1 (rp 17 1 r0),agI 6 (-a.minus) (rp 18 1 r0)],
   [rp 1 4 (rn 2 4 (rp 4 4 (rp 6 1 r0))),rn 1 4 (rp 2 4 (rn 4 4 (rn 6 1 r0))),rn 6 1 (rp 15 1 r0),agI 6 (-a.zero) (rp 18 1 r0)],
   [rn 1 4 (rp 2 4 (rn 4 4 (rn 6 2 r0))),agI 1 (-4*a.penalty) (agI 2 (4*a.penalty) (agI 4 (-4*a.penalty) (agI 6 (-a.low) (rp 18 1 r0))))]
  ]
def iFx(m:TU):List (List Row):=
 match m with
 | .g=>[
   [rn 1 4 (rp 2 4 (rn 4 4 r0)),rn 1 12 (rp 2 12 (rn 4 12 (rp 6 12 (rp 18 1 r0))))],
   [rp 1 4 (rn 2 4 (rp 4 4 (rn 6 1 r0))),rn 1 4 (rp 2 4 (rn 4 4 (rp 6 1 r0))),rp 6 12 (rp 18 1 r0)],
   [rp 1 4 (rn 2 4 (rp 4 4 (rn 6 2 r0))),rn 1 4 (rp 2 4 (rn 4 4 (rp 6 4 r0))),rn 1 12 (rp 2 12 (rn 4 12 (rp 6 15 (rp 18 1 r0))))],
   [rp 1 4 (rn 2 4 (rp 4 4 (rn 6 5 r0))),rn 1 4 (rp 2 4 (rn 4 4 (rp 6 6 r0))),rp 6 4 (rp 18 1 r0)],
   [rp 1 4 (rn 2 4 (rp 4 4 (rn 6 7 r0))),rp 6 12 (rp 18 1 r0)]
  ]
 | .f=>[
   [rn 1 4 (rp 2 4 (rn 4 4 (rn 6 1 r0))),rn 1 44 (rp 2 44 (rn 4 44 (rp 6 15 (rp 18 1 r0))))],
   [rp 1 4 (rn 2 4 (rp 4 4 r0)),rp 6 15 (rp 18 1 r0)]
  ]
 | _=>
  let a:=m.spec
  [
   [rn 1 4 (rp 2 4 (rn 4 4 r0)),agI 1 (-4*a.penalty) (agI 2 (4*a.penalty) (agI 4 (-4*a.penalty) (agI 6 (-a.low) (rp 18 1 r0))))],
   [rp 1 4 (rn 2 4 (rp 4 4 r0)),rn 1 4 (rp 2 4 (rn 4 4 (rp 6 1 r0))),agI 6 (-a.low) (rp 18 1 r0)],
   [rp 1 4 (rn 2 4 (rp 4 4 (rn 6 2 r0))),rn 1 4 (rp 2 4 (rn 4 4 (rp 6 2 r0))),rp 16 1 r0,agI 6 (-a.low) (rp 18 1 r0)],
   [rp 1 4 (rn 2 4 (rp 4 4 (rn 6 3 r0))),agI 6 (-a.low) (rp 18 1 r0)]
  ]
def cTu:List (List Row):=[
 [rp 2 1 (rn 7 2 (rp 11 1 r0))],
 [rp 2 1 (rp 4 1 (rn 5 1 (rn 7 2 r0)))]
]
def cvw:List (List Row):=[
 [rn 1 4 (rp 2 4 (rn 4 4 (rp 6 1 r0)))],
 [rp 1 4 (rn 2 4 (rp 4 4 (rn 6 2 r0))),rn 1 4 (rp 2 4 (rn 4 4 (rp 6 2 r0))),rp 16 1 r0],
 [rp 1 4 (rn 2 4 (rp 4 4 (rn 6 3 r0)))]
]
def cuJ:List (List Row):=[
 [rp 1 1 (rn 2 1 (rp 4 1 r0))],
 [rp 1 1 (rp 4 2 (rn 5 1 (rn 7 2 r0)))],
 [rp 1 2 (rn 2 1 (rp 4 2 (rn 7 2 (rp 11 1 r0))))]
]
def cew:List (List Row):=[
 [rn 0 1 (rn 1 4 (rp 2 4 (rn 4 4 (rp 6 1 r0))))],
 [rn 0 1 (rp 1 4 (rn 2 4 (rp 4 4 (rn 6 1 r0))))],
 [rp 17 1 r0],
 [rn 6 2 (rp 7 1 r0)]
]
def cRE:List (List Row):=[
 [rp 2 4 (rp 4 4 (rn 5 4 (rn 7 8 (rp 20 1 r0))))],
 [rp 2 2 (rn 7 4 (rp 11 2 (rp 20 1 r0)))]
]
def cQC:List (List Row):=[
 [rn 6 1 (rp 7 4 (rn 20 1 r0))],
 [rn 7 4 (rp 16 1 r0),rn 7 4 (rp 20 1 r0)]
]
def iyI(m:TU):List (List Row):=
 let a:=m.spec
 [
  [rp 6 1 (rn 7 1 r0),rn 6 1 (rp 7 1 r0),rp 6 1 (rn 20 1 r0),agI 6 (-a.near1) (rp 18 1 r0)],
  [rp 6 1 (rn 7 1 r0),rn 6 1 (rp 7 1 r0),rp 6 2 (rn 20 1 r0),rn 6 2 (rp 16 1 r0),rp 17 1 r0,agI 6 (-a.near2) (rp 18 1 r0)],
  [rp 6 1 (rn 7 1 r0),rn 6 1 (rp 7 1 r0),rp 6 3 (rn 20 1 r0),rn 6 2 (rp 16 1 r0),rn 6 1 (rp 17 1 r0),agI 6 (-a.near3) (rp 18 1 r0)],
  [rp 6 1 (rn 7 1 r0),rn 6 1 (rp 7 1 r0),rn 6 4 (rp 16 1 r0),rn 6 3 (rp 17 1 r0),agI 6 (-a.near4) (rp 18 1 r0)],
  [rn 6 2 (rp 7 1 r0),agI 6 (-a.Tj) (rp 18 1 (agI 20 (-a.multi) r0))]
 ]
def iod(m:TU):List (List Row):=
 let a:=m.spec
 let b:Int:=match m with | .g=>8 | .f=>9 | _=>6
 [
  [rp 6 1 (rn 7 1 r0),rn 6 1 (rp 7 1 r0),rp 1 4 (rn 2 4 (rp 4 4 r0)),rn 1 4 (rp 2 4 (rn 4 4 r0)),rp 16 1 r0,rp 6 1 (rp 17 1 r0),agI 6 (-a.main0) (rp 18 1 r0)],
  [rp 6 1 (rn 7 1 r0),rn 6 1 (rp 7 1 r0),rp 1 4 (rn 2 4 (rp 4 4 (rn 6 1 r0))),rn 1 4 (rp 2 4 (rn 4 4 (rp 6 1 r0))),rp 17 1 r0,agI 6 (-a.main1) (rp 18 1 r0)],
  [rp 6 1 (rn 7 1 r0),rn 6 1 (rp 7 1 r0),rp 1 4 (rn 2 4 (rp 4 4 (rn 6 2 r0))),rn 1 4 (rp 2 4 (rn 4 4 (rp 6 2 r0))),rp 16 1 r0,agI 6 (-a.main2) (rp 18 1 r0)],
  [rp 6 1 (rn 7 1 r0),rn 6 1 (rp 7 1 r0),rp 1 4 (rn 2 4 (rp 4 4 (rn 6 3 r0))),rn 1 4 (rp 2 4 (rn 4 4 (rp 6 3 r0))),agI 6 (-a.main3) (rp 18 1 r0)],
  [rp 6 1 (rn 7 1 r0),rn 6 1 (rp 7 1 r0),rp 1 4 (rn 2 4 (rp 4 4 (rn 6 4 r0))),rn 1 4 (rp 2 4 (rn 4 4 (rp 6 4 r0))),rp 16 1 r0,rp 6 1 (rp 17 1 r0),agI 6 (-a.main4) (rp 18 1 r0)],
  [rp 6 1 (rn 7 1 r0),rn 6 1 (rp 7 1 r0),rp 1 4 (rn 2 4 (rp 4 4 (rn 6 5 r0))),rn 1 4 (rp 2 4 (rn 4 4 (rp 6 5 r0))),rp 17 1 r0,agI 6 (-a.main5) (rp 18 1 r0)],
  [rp 6 1 (rn 7 1 r0),rn 6 1 (rp 7 1 r0),rp 1 4 (rn 2 4 (rp 4 4 (rn 6 6 r0))),rn 1 4 (rp 2 4 (rn 4 4 (rp 6 6 r0))),rp 16 1 r0,agI 6 (-a.main6) (rp 18 1 r0)],
  [rp 6 1 (rn 7 1 r0),rn 6 1 (rp 7 1 r0),rp 1 4 (rn 2 4 (rp 4 4 (rn 6 7 r0))),rn 1 4 (rp 2 4 (rn 4 4 (rp 6 7 r0))),agI 6 (-a.main7) (rp 18 1 r0),agI 6 (b) (rp 18 1 r0)],
  [rp 6 1 (rn 7 1 r0),rn 6 1 (rp 7 1 r0),rp 1 4 (rn 2 4 (rp 4 4 (rn 6 8 r0))),agI 6 (-a.main7) (rp 18 1 r0)],
  [rp 6 2 (rn 7 1 r0),rn 6 2 (rp 7 1 r0),rp 7 1 (rn 8 1 r0),rn 7 1 (rp 8 1 r0),agI 6 (-a.Tj) (rp 18 1 r0)],
  [rp 6 3 (rn 7 1 r0),rn 6 3 (rp 7 1 r0),rn 7 2 (rp 8 3 r0),agI 6 (-a.Tj) (rp 18 1 r0)],
  [rn 6 4 (rp 7 1 r0),rn 6 4 (rp 8 1 r0),agI 6 (-a.Tj) (rp 18 1 r0)]
 ]
def b4k:List (List Row):=[
 [rn 0 1 (rp 6 2 (rn 7 1 r0))],
 [rn 0 1 (rn 6 2 (rp 7 1 r0))],
 [rn 1 4 (rp 2 4 (rn 4 4 (rp 6 9 r0)))],
 [rp 1 4 (rn 2 4 (rp 4 4 (rn 6 10 r0))),rn 1 4 (rp 2 4 (rn 4 4 (rp 6 10 r0))),rp 16 1 r0],
 [rp 1 4 (rn 2 4 (rp 4 4 (rn 6 11 r0)))]
]
def b4l:List (List Row):=[
 [rn 0 1 (rp 6 3 (rn 7 1 r0))],
 [rn 0 1 (rn 6 3 (rp 7 1 r0))],
 [rn 1 4 (rp 2 4 (rn 4 4 (rp 6 15 r0)))],
 [rp 1 4 (rn 2 4 (rp 4 4 (rn 6 16 r0))),rn 1 4 (rp 2 4 (rn 4 4 (rp 6 16 r0))),rp 16 1 r0,rp 6 1 (rp 17 1 r0)],
 [rp 1 4 (rn 2 4 (rp 4 4 (rn 6 17 r0)))]
]
def glk:List (List Row):=[
 [rn 0 2 (rp 13 1 r0)],
 [rn 1 1 (rn 4 2 (rp 5 1 r0))],
 [rp 0 1 (rn 5 1 r0),rp 0 76 (rn 1 40 (rn 3 50 (rp 4 20 (rp 5 10 (rp 10 20 (rp 11 2 (rp 12 2 r0)))))))],
 [rn 0 2 (rp 5 1 r0),rp 0 66 (rn 1 40 (rn 3 50 (rp 4 20 (rp 5 10 (rp 10 20 (rp 11 2 (rp 12 2 r0)))))))],
 [rp 0 1 (rn 5 1 r0),rp 0 76 (rn 1 40 (rn 3 30 (rn 4 60 (rp 5 30 (rp 11 42 (rp 12 2 r0)))))),rp 0 76 (rn 1 40 (rp 2 20 (rn 3 30 (rn 4 20 (rp 5 10 (rp 11 42 (rp 12 2 r0)))))))],
 [rn 0 2 (rp 5 1 r0),rp 0 66 (rn 1 40 (rn 3 30 (rn 4 60 (rp 5 30 (rp 11 42 (rp 12 2 r0)))))),rp 0 66 (rn 1 40 (rp 2 20 (rn 3 30 (rn 4 20 (rp 5 10 (rp 11 42 (rp 12 2 r0)))))))],
 [rp 0 1 (rn 5 1 r0),rp 0 76 (rn 1 40 (rp 2 60 (rn 3 50 (rp 4 20 (rn 5 30 (rp 11 42 (rp 12 2 r0)))))))],
 [rn 0 2 (rp 5 1 r0),rp 0 66 (rn 1 40 (rp 2 60 (rn 3 50 (rp 4 20 (rn 5 30 (rp 11 42 (rp 12 2 r0)))))))],
 [rp 0 1 (rn 5 1 r0),rp 0 456 (rn 1 240 (rp 2 160 (rn 3 200 (rn 4 120 (rp 5 40 (rp 11 272 (rp 12 12 r0)))))))],
 [rn 0 2 (rp 5 1 r0),rp 0 396 (rn 1 240 (rp 2 160 (rn 3 200 (rn 4 120 (rp 5 40 (rp 11 272 (rp 12 12 r0)))))))],
 [rp 0 1 (rn 5 1 r0),rp 0 892 (rn 1 480 (rp 2 320 (rn 3 400 (rn 4 160 (rp 5 40 (rp 11 504 (rp 12 24 r0)))))))],
 [rn 0 2 (rp 5 1 r0),rp 0 772 (rn 1 480 (rp 2 320 (rn 3 400 (rn 4 160 (rp 5 40 (rp 11 504 (rp 12 24 r0)))))))]
]
def er3:List (List Row):=[
 [rn 0 2 (rp 13 1 r0),rn 1 40 (rn 3 5 (rp 4 20 (rn 5 5 (rp 12 1 (rp 13 18 (rn 14 10 r0))))))],
 [rn 0 1 (rp 5 1 r0),rp 0 1 (rn 5 1 r0)],
 [rn 13 1 r0,rp 0 1 (rp 2 2 (rn 3 2 (rn 4 1 (rn 5 1 (rn 10 1 (rp 11 2 r0)))))),rp 0 41 (rn 1 40 (rp 2 40 (rn 5 10 (rp 11 42 (rp 12 2 r0)))))],
 [rn 13 1 r0,rn 0 1 (rn 2 2 (rp 3 2 (rp 4 1 (rp 5 1 (rp 10 1 (rn 11 2 r0)))))),rp 0 21 (rn 1 40 (rp 3 40 (rp 4 20 (rp 5 10 (rp 10 20 (rp 11 2 (rp 12 2 r0)))))))]
]
def dLL:List (List Row):=[
 [rn 1 4 (rp 2 4 (rn 4 4 (rp 6 4 r0)))],
 [rp 1 4 (rn 2 4 (rp 4 4 (rn 6 6 r0))),rn 1 4 (rp 2 4 (rn 4 4 (rp 6 6 r0)))],
 [rp 1 4 (rn 2 4 (rp 4 4 (rn 6 8 r0)))]
]
def aSH(b:Int)(c d:Bool)(k:Nat)(a:Int):List (List Row):=
 match k with
 | 0=>[[agI 0 (2*a) (rn 2 1 (rp 3 1 r0))],[agI 0 (-2*(a+1)) (rp 2 1 (rn 3 1 r0))]]
 | 1=>[[agI 0 (4*a) (rn 13 1 (rp 14 2 r0))],[agI 0 (-4*(a+1)) (rp 13 1 (rn 14 2 r0))]]
 | 2=>[[agI 0 (16*a) (rn 6 1 r0)],[agI 0 (-16*(a+1)) (rp 6 1 r0)]]
 | 3=>[[agI 0 (2*a) (rn 19 1 r0)],[agI 0 (-2*(a+1)) (rp 19 1 r0)]]
 | 4=>
  if b1e b then [[]] else
  [[agI 1 (-b) (agI 2 (b) (agI 4 (-b) (agI 6 (a) r0)))],
   [agI 1 (b) (agI 2 (-b) (agI 4 (b) (agI 6 (-(a+1)) r0)))]]
 | 5=>
  if d then
    [[rp 2 4 (rn 4 5 (rp 7 4 (rp 11 7 (rp 13 2 r0))))],
     [agI 0 (4*a) (rn 5 1 r0)],
     [agI 0 (-(4*a+4)) (rp 5 1 r0)]]
  else [[]]
 | 6=>
  if b1e b then [[]] else
  [[agI 0 (4*a) (rn 1 1 (rp 2 1 (rn 4 1 r0)))],[agI 0 (-4*(a+1)) (rp 1 1 (rn 2 1 (rp 4 1 r0)))]]
 | 7=>
  if b1e b then [[]] else
  [[agI 0 (2*a) (rn 1 1 (rp 3 1 (rn 4 1 r0)))],[agI 0 (-2*(a+1)) (rp 1 1 (rn 3 1 (rp 4 1 r0)))]]
 | 8=>[[agI 0 (2*a) (rn 2 1 (rp 3 1 (rp 7 1 r0)))],[agI 0 (-2*(a+1)) (rp 2 1 (rn 3 1 (rn 7 1 r0)))]]
 | 9=>[[agI 0 (2*a) (rn 2 3 (rp 3 1 (rp 7 2 r0)))],[agI 0 (-2*(a+1)) (rp 2 3 (rn 3 1 (rn 7 2 r0)))]]
 | 10=>
  if c then
    [[agI 0 (4*a) (rp 2 1 (rn 3 2 (rn 4 1 (rp 5 1 r0))))],[agI 0 (-4*(a+1)) (rn 2 1 (rp 3 2 (rp 4 1 (rn 5 1 r0))))]]
  else [[]]
 | 11=>
  if c && !b1e b then
    [[agI 0 (4*a) (rn 1 1 (rn 3 2 (rn 5 1 r0)))],[agI 0 (-4*(a+1)) (rp 1 1 (rp 3 2 (rp 5 1 r0)))]]
  else [[]]
 | 12=>
  if c then
    [[agI 0 (2*a) (rp 2 2 (rn 3 3 (rn 4 1 (rp 5 1 r0))))],[agI 0 (-2*(a+1)) (rn 2 2 (rp 3 3 (rp 4 1 (rn 5 1 r0))))]]
  else [[]]
 | 13=>[[agI 0 (16*a) (rn 7 1 r0)],[agI 0 (-16*(a+1)) (rp 7 1 r0)]]
 | _=>[[]]
def dzG(m:TU)(a:Nat):List (List Row):=
 match a with
 | 0=>dwG
 | 1=>bmC
 | 2=>bn5
 | 3=>bmB
 | 4=>dLM
 | 5=>dLK
 | 6=>dzz
 | 7=>dzB
 | 8=>dzC
 | 9=>dLN
 | 10=>iyJ m
 | 11=>glk
  | _=>[[]]
def eye(m:TU)(a:Nat):List (List Row):=
 match a with
 | 0=>bOS
 | 1=>bmC
 | 2=>bn5
 | 3=>bmB
 | 4=>bzi
 | 5=>cTu
 | 6=>cvw
 | 7=>iFx m
 | 8=>match m with | .g | .f=>cuJ | _=>[[]]
 | 9=>match m with | .g=>cew | _=>[[]]
 | _=>[[]]
def er8(m:TU)(a:Nat):List (List Row):=
 match a with
 | 0=>dwF
 | 1=>bmC
 | 2=>bn5
 | 3=>bmB
 | 4=>bzi
 | 5=>cRE
 | 6=>cQC
 | 7=>iyI m
 | _=>[[]]
def er7(m:TU)(a:Nat):List (List Row):=
 match a with
 | 0=>bOS
 | 1=>bmC
 | 2=>bn5
 | 3=>bmB
 | 4=>bzi
 | 5=>cAf
 | 6=>cAg
 | 7=>cxo
 | 8=>iod m
 | 9=>b4k
 | 10=>b4l
 | 11=>er3
 | _=>[[]]
def dwH(a:Nat):List (List Row):=
 if Nat.beq a 12 then dLL else dzG .even a
def enm(a:Nat):List (List Row):=
 match a with
 | 0=>bOS
 | 1=>bmC
 | 2=>bn5
 | 3=>bmB
 | 4=>bzi
 | 5=>dLL
 | _=>[[]]
def enZ(a:Nat):List (List Row):=
 match a with
 | 0=>bOS
 | 1=>bmC
 | 2=>bn5
 | 3=>bmB
 | 4=>bzi
 | 5=>cAf
 | 6=>cAg
 | 7=>cxo
 | 8=>er3
 | 9=>dLL
 | _=>[[]]
noncomputable def fH4 (m:TU)(c:Int)(a:Bool)(d:jA)
  (r:Nat)(h:List Nat)(o:Nat)(e:List Nat)
  (q:Nat)(g:List Nat)(p:Nat)(f:List Nat):Bool:=
 let b:=bz6 c a
 let n:=aRb d true::(b1i ++ b ++ a8Q)
 let j:=aRb d false::(dw9 ++ b ++ a8Q)
 let l:=aRb d false::(dwK ++ b ++ a8Q)
 let k:=aRb d false::(bYF ++ b ++ a8Q)
 (aJV (dzG m) (aSH 4 false false) 48 n r h).isSome &&
 (aJV (eye m) (aSH 4 false false) 48 j o e).isSome &&
 (aJV (er8 m) (aSH 0 false false) 48 l q g).isSome &&
 (aJV (er7 m) (aSH 4 true false) 48 k p f).isSome
noncomputable def cqW (c:Int)(a:Bool)(d:jA)
  (n:Nat)(g:List Nat)(m:Nat)(f:List Nat)(l:Nat)(e:List Nat):Bool:=
 let b:=bz6 c a
 let k:=aRb d true::(brI ++ b1i ++ b ++ a8Q)
 let j:=aRb d false::(brI ++ dvW ++ b ++ a8Q)
 let h:=aRb d false::(brI ++ bYF ++ b ++ a8Q)
 (aJV dwH (aSH 2 false false) 48 k n g).isSome &&
 (aJV enm (aSH 2 false false) 48 j m f).isSome &&
 (aJV enZ (aSH 2 true true) 48 h l e).isSome
section aW2
private lemma m0{α:Type}{a:α}{l:List α}:a∈a::l:= .head _
private lemma mt{α:Type}{a b:α}{l:List α}(h:a∈l):a∈b::l:= .tail _ h
private lemma wx{k r e w a H G c b v i p T u z L d j M l:Int}
    (h:uba k r e w a H G c b v i p T u z L d):
    PK [1,k,r,e,w,a,H,G,c,b,v,i,p,T,u,z,L,d,j,a-a % 2,M,l] a8Q:=by
  obtain⟨⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,rR,lW,qG,DW⟩,BO,Gh,Cl,mD,lO,sU,tV,lJ,BT,My,HM,GD,NN,h27,NK,EB,Ki,OQ,Si,MD⟩ := h.udq
  have f:=h.bGs;have g:=h.q.hH
  dsimp only[a8Q,PK,evalR,getI]
  exact⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,
         by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,
         by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,
         by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,
         by omega,by omega,by omega,by omega,trivial⟩
private lemma wy{k r e w a H G c b v i p T u z L j l M m g P:Int}{d:Bool}
    (f:ubJ P H)(h:if d then P=g/\P≠2048 else g<=P):
    PK [1,k,r,e,w,a,H,G,c,b,v,i,p,T,u,z,L,j,l,a-a % 2,M,m] (bz6 g d):=by
  unfold bz6 ubJ at *
  cases d
  · simp only[Bool.false_eq_true, ↓reduceIte,PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat] at *
    split at f<;>exact⟨by omega,trivial⟩
  · simp only[↓reduceIte,PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat] at *
    rw[if_neg h.2] at f
    exact⟨by omega,by omega,trivial⟩
private lemma ww{k r e w a H G c b v i p T u z L J K M N d:Int}{f g:Bool}
    (h:uba k r e w a H G c b v i p T u z L J)
    (B:d=0\/((d=4\/d=2)/\H∣d*(k-r+w)))
    (x:f=true->w=2*G+a-r)
    (E:g=true -> ∀ val:Int,5*w<=4*G+4*r+7*i+2*T\/a<=4*val\/4*val+4<=a):
    ∀ (dk:Nat)(val:Int),
      ∃ br∈aSH d f g dk val,
        PK [1,k,r,e,w,a,H,G,c,b,v,i,p,T,u,z,L,J,K,a-a % 2,M,N] br
  | 0,val=>by
    rcases h.avm val with s | t
    ·exact⟨_,m0,by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,trivial⟩⟩
    ·exact⟨_,mt m0,by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,trivial⟩⟩
  | 1,val=>by
    rcases h.cAc val with s | t
    ·exact⟨_,m0,by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,trivial⟩⟩
    ·exact⟨_,mt m0,by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,trivial⟩⟩
  | 2,val=>by
    rcases h.bIY val with s | t
    ·exact⟨_,m0,by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,trivial⟩⟩
    ·exact⟨_,mt m0,by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,trivial⟩⟩
  | 3,val=>by
    rcases a2L a val with s | t
    ·exact⟨_,m0,by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,trivial⟩⟩
    ·exact⟨_,mt m0,by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,trivial⟩⟩
  | 4,val=>by
    simp only[aSH]
    by_cases A:b1e d=true
    ·rw[if_pos A];exact⟨[],m0,trivial⟩
    · rw[if_neg A]
      have n:d≠0:=by intro C;subst C;exact A rfl
      have j:H∣d*(k-r+w):=(B.resolve_left n).2
      have hH:0 < H:=by have:=h.q.hH;omega
      rcases ubV j hH val with s | t
      ·exact⟨_,m0,by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by linarith only[s],trivial⟩⟩
      ·exact⟨_,mt m0,by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by linarith only[t],trivial⟩⟩
  | 5,val=>by
    simp only[aSH]
    by_cases I:g=true
    · rw[if_pos I]
      rcases E I val with O | P | Q
      ·exact⟨_,m0,by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,trivial⟩⟩
      ·exact⟨_,mt m0,by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,trivial⟩⟩
      ·exact⟨_,mt (mt m0),by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,trivial⟩⟩
    ·rw[if_neg I];exact⟨[],m0,trivial⟩
  | 6,val=>by
    simp only[aSH]
    by_cases A:b1e d=true
    ·rw[if_pos A];exact⟨[],m0,trivial⟩
    · rw[if_neg A]
      have n:d≠0:=by intro C;subst C;exact A rfl
      obtain⟨hm,j⟩ := B.resolve_left n
      have m:(4:Int)∣k-r+w:=by
        obtain⟨q,o⟩ := dvd_trans h.hd j
        rcases hm with rfl | rfl
        ·exact⟨q,by omega⟩
        ·exact⟨2*q,by omega⟩
      rcases ubV m oQ val with s | t
      ·exact⟨_,m0,by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,trivial⟩⟩
      ·exact⟨_,mt m0,by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,trivial⟩⟩
  | 7,val=>by
    simp only[aSH]
    by_cases A:b1e d=true
    ·rw[if_pos A];exact⟨[],m0,trivial⟩
    · rw[if_neg A]
      have n:d≠0:=by intro C;subst C;exact A rfl
      obtain⟨hm,j⟩ := B.resolve_left n
      have m:(4:Int)∣k-r+w:=by
        obtain⟨q,o⟩ := dvd_trans h.hd j
        rcases hm with rfl | rfl
        ·exact⟨q,by omega⟩
        ·exact⟨2*q,by omega⟩
      have y:=h.q.hp
      have hd:(2:Int)∣k+w-e:=by omega
      rcases ubV hd oQ val with s | t
      ·exact⟨_,m0,by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,trivial⟩⟩
      ·exact⟨_,mt m0,by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,trivial⟩⟩
  | 8,val=>by
    have l:(16:Int)∣G:=dvd_trans h.hd h.hg
    have y:=h.q.hp
    have hd:(2:Int)∣r-G-e:=by omega
    rcases ubV hd oQ val with s | t
    ·exact⟨_,m0,by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,trivial⟩⟩
    ·exact⟨_,mt m0,by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,trivial⟩⟩
  | 9,val=>by
    have l:(16:Int)∣G:=dvd_trans h.hd h.hg
    have y:=h.q.hp
    have hd:(2:Int)∣3*r-2*G-e:=by omega
    rcases ubV hd oQ val with s | t
    ·exact⟨_,m0,by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,trivial⟩⟩
    ·exact⟨_,mt m0,by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,trivial⟩⟩
  | 10,val=>by
    simp only[aSH]
    by_cases o:f=true
    · rw[if_pos o]
      have l:(16:Int)∣G:=dvd_trans h.hd h.hg
      have y:=h.q.hp
      have D:=x o
      have hd:(4:Int)∣w-r-a+2*e:=by omega
      rcases ubV hd oQ val with s | t
      ·exact⟨_,m0,by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,trivial⟩⟩
      ·exact⟨_,mt m0,by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,trivial⟩⟩
    ·rw[if_neg o];exact⟨[],m0,trivial⟩
  | 11,val=>by
    simp only[aSH]
    by_cases o:(f && !b1e d)=true
    · rw[if_pos o]
      simp only[Bool.and_eq_true,Bool.not_eq_true'] at o
      have n:d≠0:=by intro C;subst C;exact Bool.false_ne_true o.2.symm
      obtain⟨hm,j⟩ := B.resolve_left n
      have m:(4:Int)∣k-r+w:=by
        obtain⟨q,hq'⟩ := dvd_trans h.hd j
        rcases hm with rfl | rfl
        ·exact⟨q,by omega⟩
        ·exact⟨2*q,by omega⟩
      have l:(16:Int)∣G:=dvd_trans h.hd h.hg
      have y:=h.q.hp
      have D:=x o.1
      have hd:(4:Int)∣k+a+2*e:=by omega
      rcases ubV hd oQ val with s | t
      ·exact⟨_,m0,by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,trivial⟩⟩
      ·exact⟨_,mt m0,by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,trivial⟩⟩
    ·rw[if_neg o];exact⟨[],m0,trivial⟩
  | 12,val=>by
    simp only[aSH]
    by_cases o:f=true
    · rw[if_pos o]
      have l:(16:Int)∣G:=dvd_trans h.hd h.hg
      have y:=h.q.hp
      have D:=x o
      have hd:(2:Int)∣w-2*r-a+3*e:=by omega
      rcases ubV hd oQ val with s | t
      ·exact⟨_,m0,by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,trivial⟩⟩
      ·exact⟨_,mt m0,by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,trivial⟩⟩
    ·rw[if_neg o];exact⟨[],m0,trivial⟩
  | 13,val=>by
    have l:(16:Int)∣G:=dvd_trans h.hd h.hg
    rcases ubV l oQ val with s | t
    ·exact⟨_,m0,by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,trivial⟩⟩
    ·exact⟨_,mt m0,by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,trivial⟩⟩
  | _+14,_=>⟨[],m0,trivial⟩
private lemma wN{k r e w a H c b v i p T u z L f x M y:Int}
    (h:uba k r e w a H 0 c b v i p T u z L f):
    ∃ br∈glk,PK [1,k,r,e,w,a,H,0,c,b,v,i,p,T,u,z,L,f,x,a-a % 2,M,y] br:=by
  by_cases t:a<=1
  · rcases h.cfj with g | j | d | ⟨l,m⟩ | B | q | s
    ·exact⟨_,m0,by simp only[PK,evalR,getI];exact⟨by omega,trivial⟩⟩
    ·exact⟨_,mt m0,by simp only[PK,evalR,getI];exact⟨by omega,trivial⟩⟩
    ·exact⟨_,mt (mt m0),by simp only[PK,evalR,getI];exact⟨by omega,by omega,trivial⟩⟩
    ·exact⟨_,mt (mt (mt (mt m0))),by simp only[PK,evalR,getI];exact⟨by omega,by omega,by omega,trivial⟩⟩
    ·exact⟨_,mt (mt (mt (mt (mt (mt m0))))),by simp only[PK,evalR,getI];exact⟨by omega,by omega,trivial⟩⟩
    ·exact⟨_,mt (mt (mt (mt (mt (mt (mt (mt m0))))))),by simp only[PK,evalR,getI];exact⟨by omega,by omega,trivial⟩⟩
    ·exact⟨_,mt (mt (mt (mt (mt (mt (mt (mt (mt (mt m0))))))))),by simp only[PK,evalR,getI];exact⟨by omega,by omega,trivial⟩⟩
  · rcases h.ucM with g | j | d | A | ⟨n,o⟩ | q | s | C
    ·exact⟨_,m0,by simp only[PK,evalR,getI];exact⟨by omega,trivial⟩⟩
    ·exact⟨_,mt m0,by simp only[PK,evalR,getI];exact⟨by omega,trivial⟩⟩
    ·exact absurd d t
    ·exact⟨_,mt (mt (mt m0)),by simp only[PK,evalR,getI];exact⟨by omega,by omega,trivial⟩⟩
    ·exact⟨_,mt (mt (mt (mt (mt m0)))),by simp only[PK,evalR,getI];exact⟨by omega,by omega,by omega,trivial⟩⟩
    ·exact⟨_,mt (mt (mt (mt (mt (mt (mt m0)))))),by simp only[PK,evalR,getI];exact⟨by omega,by omega,trivial⟩⟩
    ·exact⟨_,mt (mt (mt (mt (mt (mt (mt (mt (mt m0)))))))),by simp only[PK,evalR,getI];exact⟨by omega,by omega,trivial⟩⟩
    ·exact⟨_,mt (mt (mt (mt (mt (mt (mt (mt (mt (mt (mt m0)))))))))),by simp only[PK,evalR,getI];exact⟨by omega,by omega,trivial⟩⟩
private lemma wF{k r e w a H G c b v i p T u z L g l M m:Int}
  (h:uba k r e w a H G c b v i p T u z L g)(q:High53 k r e w a H G b v i):
  ∃ br∈er3,PK [1,k,r,e,w,a,H,G,c,b,v,i,p,T,u,z,L,g,l,a-a % 2,M,m] br:=by
 rcases h.i84 q with ⟨d,f⟩ | d | ⟨d,f,j⟩ | ⟨d,f,j⟩
 ·exact⟨_,m0,by simp only[PK,evalR,getI];exact⟨by omega,by omega,trivial⟩⟩
 ·exact⟨_,mt m0,by simp only[PK,evalR,getI];exact⟨by omega,by omega,trivial⟩⟩
 ·exact⟨_,mt (mt m0),by simp only[PK,evalR,getI];exact⟨by omega,by omega,by omega,trivial⟩⟩
 ·exact⟨_,mt (mt (mt m0)),by simp only[PK,evalR,getI];exact⟨by omega,by omega,by omega,trivial⟩⟩
private lemma wE{k r e w a H G c b v i p T u z L f g M j:Int}
  (h:uba k r e w a H G c b v i p T u z L f)(d:H∣2*(k-r+w)):
  ∃ br∈dLL,PK [1,k,r,e,w,a,H,G,c,b,v,i,p,T,u,z,L,f,g,a-a % 2,M,j] br:=by
 rcases u7H h.q.hH d with l | m | n
 ·exact⟨_,m0,by simp only[PK,evalR,getI];exact⟨by omega,trivial⟩⟩
 ·exact⟨_,mt m0,by simp only[PK,evalR,getI];exact⟨by omega,by omega,trivial⟩⟩
 ·exact⟨_,mt (mt m0),by simp only[PK,evalR,getI];exact⟨by omega,trivial⟩⟩
private lemma wD{k r e w a H G c b v i p T u z L d f M g:Int}
  (h:uba k r e w a H G c b v i p T u z L d):
  ∃ br∈bOS,PK [1,k,r,e,w,a,H,G,c,b,v,i,p,T,u,z,L,d,f,a-a % 2,M,g] br:=by
 rcases h.alj with j | ⟨l,m,n,o,q,s⟩
 ·exact⟨_,m0,by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,trivial⟩⟩
 ·exact⟨_,mt m0,by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,trivial⟩⟩
private lemma wA{k r e w a H G c b v i p T u z L d f M g:Int}
  (h:uba k r e w a H G c b v i p T u z L d):
  ∃ br∈bmC,PK [1,k,r,e,w,a,H,G,c,b,v,i,p,T,u,z,L,d,f,a-a % 2,M,g] br:=by
 rcases h.bH7 with j | ⟨l,m,n,o,q⟩
 ·exact⟨_,m0,by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,trivial⟩⟩
 ·exact⟨_,mt m0,by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,by omega,by omega,by omega,by omega,trivial⟩⟩
private lemma wB{k r e w a H G c b v i p T u z L d f M g:Int}
  (h:uba k r e w a H G c b v i p T u z L d):
  ∃ br∈bn5,PK [1,k,r,e,w,a,H,G,c,b,v,i,p,T,u,z,L,d,f,a-a % 2,M,g] br:=by
 rcases h.fix with j | ⟨l,m,n⟩
 ·exact⟨_,m0,by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,trivial⟩⟩
 ·exact⟨_,mt m0,by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,by omega,by omega,trivial⟩⟩
private lemma wz{k r e w a H G c b v i p T u z L d f M g:Int}
  (h:uba k r e w a H G c b v i p T u z L d):
  ∃ br∈bmB,PK [1,k,r,e,w,a,H,G,c,b,v,i,p,T,u,z,L,d,f,a-a % 2,M,g] br:=by
 rcases h.btz with j | ⟨l,m⟩
 ·exact⟨_,m0,by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,trivial⟩⟩
 ·exact⟨_,mt m0,by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,by omega,trivial⟩⟩
private lemma wC{k r e w a H G c b v i p T u z L d q M s:Int}
  (h:uba k r e w a H G c b v i p T u z L d)(o:H<=G):
  ∃ br∈bzi,PK [1,k,r,e,w,a,H,G,c,b,v,i,p,T,u,z,L,d,q,a-a % 2,M,s] br:=by
 rcases h.bucket o with t | ⟨f,g⟩ | ⟨j,l⟩ | ⟨m,n⟩
 ·exact⟨_,m0,by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,by omega,trivial⟩⟩
 ·exact⟨_,mt m0,by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,by omega,by omega,by omega,trivial⟩⟩
 ·exact⟨_,mt (mt m0),by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,by omega,by omega,trivial⟩⟩
 ·exact⟨_,mt (mt (mt m0)),by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,by omega,trivial⟩⟩
private lemma wI{k r e w a H G c b v i p T u z L l n M o:Int}
  (h:uba k r e w a H G c b v i p T u z L l)(q:High53 k r e w a H G b v i):
  ∃ br∈cAf,PK [1,k,r,e,w,a,H,G,c,b,v,i,p,T,u,z,L,l,n,a-a % 2,M,o] br:=by
 rcases h.ubv q with ⟨d,f⟩ | ⟨d,f,g,j⟩ | ⟨d,f,g,j⟩ | ⟨d,f,g,j,m⟩ | ⟨d,f,g,j,m⟩
 ·exact⟨_,m0,by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,by omega,trivial⟩⟩
 ·exact⟨_,mt m0,by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,by omega,by omega,by omega,trivial⟩⟩
 ·exact⟨_,mt (mt m0),by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,by omega,by omega,by omega,trivial⟩⟩
 ·exact⟨_,mt (mt (mt m0)),by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,by omega,by omega,by omega,by omega,trivial⟩⟩
 ·exact⟨_,mt (mt (mt (mt m0))),by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,by omega,by omega,by omega,by omega,trivial⟩⟩
private lemma wJ{k r e w a H G c b v i p T u z L g m M n:Int}
  (h:uba k r e w a H G c b v i p T u z L g)(q:High53 k r e w a H G b v i):
  ∃ br∈cAg,PK [1,k,r,e,w,a,H,G,c,b,v,i,p,T,u,z,L,g,m,a-a % 2,M,n] br:=by
 rcases h.ueM q with ⟨d,f⟩ | d | ⟨d,f,j,l⟩ | ⟨d,f,j,l⟩
 ·exact⟨_,m0,by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,by omega,trivial⟩⟩
 ·exact⟨_,mt m0,by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,trivial⟩⟩
 ·exact⟨_,mt (mt m0),by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,by omega,by omega,by omega,trivial⟩⟩
 ·exact⟨_,mt (mt (mt m0)),by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,by omega,by omega,by omega,trivial⟩⟩
private lemma wH{k r e w a H G c b v i p T u z L d f M g:Int}
  (h:uba k r e w a H G c b v i p T u z L d)(q:High53 k r e w a H G b v i):
  ∃ br∈cxo,PK [1,k,r,e,w,a,H,G,c,b,v,i,p,T,u,z,L,d,f,a-a % 2,M,g] br:=by
 rcases h.hUT q with j | l | m | n | o | s
 ·exact⟨_,m0,by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,trivial⟩⟩
 ·exact⟨_,mt m0,by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,trivial⟩⟩
 ·exact⟨_,mt (mt m0),by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,trivial⟩⟩
 ·exact⟨_,mt (mt (mt m0)),by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,by omega,trivial⟩⟩
 ·exact⟨_,mt (mt (mt (mt m0))),by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,trivial⟩⟩
 ·exact⟨_,mt (mt (mt (mt (mt m0)))),by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,trivial⟩⟩
private lemma wG{m:TU}{k r e w a H c b v i p T u z L B I:Int}
    (h:uba k r e w a H 0 c b v i p T u z L B)(G:aUU k r e w v i)
    (j:m.zero H (k-r+w) z L B I)(x:Nat):
    ∃ br∈dzG m x,
      PK [1,k,r,e,w,a,H,0,c,b,v,i,p,T,u,z,L,B,I,a-a % 2,0,0] br:=by
  match x with
  | 0=>
    rcases h.alj with C | ⟨t,y,A,D,N,E⟩
    ·exact⟨_,m0,by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,trivial⟩⟩
    · obtain⟨ve,vr,vw,_⟩ := G.hv t
      exact⟨_,mt m0,by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,trivial⟩⟩
  | 1=>exact wA h
  | 2=>exact wB h
  | 3=>exact wz h
  | 4=>
    rcases h.ucJ with ⟨n,l⟩ | ⟨n,l⟩ | ⟨n,l,o,s⟩ | ⟨n,l,o,s⟩ | ⟨n,l,o,s⟩ | ⟨n,l,o,s⟩ | ⟨n,l,o,s⟩
    ·exact⟨_,m0,by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,by omega,trivial⟩⟩
    ·exact⟨_,mt m0,by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,by omega,trivial⟩⟩
    ·exact⟨_,mt (mt m0),by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,by omega,by omega,by omega,trivial⟩⟩
    ·exact⟨_,mt (mt (mt m0)),by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,by omega,by omega,by omega,trivial⟩⟩
    ·exact⟨_,mt (mt (mt (mt m0))),by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,by omega,by omega,by omega,trivial⟩⟩
    ·exact⟨_,mt (mt (mt (mt (mt m0)))),by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,by omega,by omega,by omega,trivial⟩⟩
    ·exact⟨_,mt (mt (mt (mt (mt (mt m0))))),by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,by omega,by omega,by omega,trivial⟩⟩
  | 5=>
    rcases h.neg G with C | ⟨t,y⟩
    ·exact⟨_,m0,by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,trivial⟩⟩
    ·exact⟨_,mt m0,by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,by omega,trivial⟩⟩
  | 6=>
    rcases h.ceM with C | ⟨t,y⟩ | A
    ·exact⟨_,m0,by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,trivial⟩⟩
    ·exact⟨_,mt m0,by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,by omega,trivial⟩⟩
    ·exact⟨_,mt (mt m0),by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,trivial⟩⟩
  | 7=>
    rcases h.cV4 with t | y | A | D
    ·exact⟨_,m0,by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,trivial⟩⟩
    ·exact⟨_,mt m0,by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,trivial⟩⟩
    ·exact⟨_,mt (mt m0),by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,trivial⟩⟩
    ·exact⟨_,mt (mt (mt m0)),by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,trivial⟩⟩
  | 8=>
    rcases h.cfj with t | y | A | ⟨K,M⟩ | N | E | Q
    ·exact⟨_,m0,by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,trivial⟩⟩
    ·exact⟨_,mt m0,by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,trivial⟩⟩
    ·exact⟨_,mt (mt m0),by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,trivial⟩⟩
    ·exact⟨_,mt (mt (mt m0)),by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,by omega,trivial⟩⟩
    ·exact⟨_,mt (mt (mt (mt m0))),by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,trivial⟩⟩
    ·exact⟨_,mt (mt (mt (mt (mt m0)))),by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,trivial⟩⟩
    ·exact⟨_,mt (mt (mt (mt (mt (mt m0))))),by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,trivial⟩⟩
  | 9=>
    rcases h.ucM with t | y | A | D | ⟨O,P⟩ | E | Q | R
    ·exact⟨_,m0,by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,trivial⟩⟩
    ·exact⟨_,mt m0,by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,trivial⟩⟩
    ·exact⟨_,mt (mt m0),by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,trivial⟩⟩
    ·exact⟨_,mt (mt (mt m0)),by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,trivial⟩⟩
    ·exact⟨_,mt (mt (mt (mt m0))),by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,by omega,trivial⟩⟩
    ·exact⟨_,mt (mt (mt (mt (mt m0)))),by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,trivial⟩⟩
    ·exact⟨_,mt (mt (mt (mt (mt (mt m0))))),by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,trivial⟩⟩
    ·exact⟨_,mt (mt (mt (mt (mt (mt (mt m0)))))),by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,trivial⟩⟩
  | 10=>
    cases m with
    | g=>
      simp only[TU.zero,aS9] at j
      rcases j with ⟨a,b,c,d⟩ | ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩
      ·exact⟨_,m0,by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,by omega,by omega,by omega,by omega,trivial⟩⟩
      ·exact⟨_,mt m0,by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,by omega,by omega,trivial⟩⟩
      ·exact⟨_,mt (mt m0),by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,by omega,by omega,trivial⟩⟩
      ·exact⟨_,mt (mt (mt m0)),by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,by omega,trivial⟩⟩
      ·exact⟨_,mt (mt (mt (mt m0))),by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,by omega,trivial⟩⟩
    | f=>
      simp only[TU.zero,udL] at j
      rcases j with ⟨a,b,c,d⟩ | ⟨a,b⟩ | ⟨a,b⟩
      ·exact⟨_,m0,by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,by omega,by omega,by omega,by omega,trivial⟩⟩
      ·exact⟨_,mt m0,by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,by omega,trivial⟩⟩
      ·exact⟨_,mt (mt m0),by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by have:=h.q.hH;rcases a with a|a<;>omega,by omega,trivial⟩⟩
    | even=>
      simp only[TU.zero] at j
      rcases j with a | a | a
      ·exact⟨_,m0,by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,by omega,trivial⟩⟩
      ·exact⟨_,mt m0,by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,trivial⟩⟩
      ·exact⟨_,mt (mt m0),by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,trivial⟩⟩
    | p | a=>
      simp only[TU.zero,jZ.jY.Zero] at j
      rcases j with ⟨n,l,o,s⟩ | ⟨n,l,o,s,J⟩ | ⟨n,l⟩ | ⟨n,l,o⟩ | ⟨n,l⟩ | ⟨n,l,o⟩ | ⟨n,l,o⟩ | ⟨n,l⟩
      ·exact⟨_,m0,by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,by omega,by omega,by omega,by omega,trivial⟩⟩
      ·exact⟨_,mt m0,by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,by omega,by omega,by omega,by omega,by linarith only[J],trivial⟩⟩
      ·exact⟨_,mt (mt m0),by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,by omega,by linarith only[l],trivial⟩⟩
      ·exact⟨_,mt (mt (mt m0)),by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,by omega,by omega,by linarith only[o],trivial⟩⟩
      ·exact⟨_,mt (mt (mt (mt m0))),by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,by linarith only[l],trivial⟩⟩
      ·exact⟨_,mt (mt (mt (mt (mt m0)))),by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,by omega,by omega,by linarith only[o],trivial⟩⟩
      ·exact⟨_,mt (mt (mt (mt (mt (mt m0))))),by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,by omega,by omega,by linarith only[o],trivial⟩⟩
      ·exact⟨_,mt (mt (mt (mt (mt (mt (mt m0)))))),by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,by linarith only[l],trivial⟩⟩
  | 11=>exact wN h
  | _+12=>exact⟨[],m0,trivial⟩
private lemma wM{m:TU}{k r e w a H G c b v i p T u z L q y:Int}
    (h:uba k r e w a H G c b v i p T u z L q)(t:H<=G)
    (C:2*G-i<=r\/2*G+a<=w+r)
    (x:4*(k-r+w)<=H\/(4*(k-r+w)=2*H/\0<=L)\/3*H<=4*(k-r+w))
    (d:m.HZ H (k-r+w) G a k r w i q y)(j:Nat):
    ∃ br∈eye m j,
      PK [1,k,r,e,w,a,H,G,c,b,v,i,p,T,u,z,L,q,y,a-a % 2,0,0] br:=by
  match j with
  | 0=>exact wD h
  | 1=>exact wA h
  | 2=>exact wB h
  | 3=>exact wz h
  | 4=>exact wC h t
  | 5=>
    rcases C with n | s
    ·exact⟨_,m0,by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,trivial⟩⟩
    ·exact⟨_,mt m0,by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,trivial⟩⟩
  | 6=>
    rcases x with n | ⟨A,B⟩ | J
    ·exact⟨_,m0,by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,trivial⟩⟩
    ·exact⟨_,mt m0,by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,by omega,by omega,trivial⟩⟩
    ·exact⟨_,mt (mt m0),by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,trivial⟩⟩
  | 7=>
    cases m with
    | g=>
      simp only[TU.HZ,bt7] at d
      rcases d.1 with ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b⟩
      ·exact⟨_,m0,by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,by omega,trivial⟩⟩
      ·exact⟨_,mt m0,by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,by omega,by omega,trivial⟩⟩
      ·exact⟨_,mt (mt m0),by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,by omega,by omega,trivial⟩⟩
      ·exact⟨_,mt (mt (mt m0)),by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,by omega,by omega,trivial⟩⟩
      ·exact⟨_,mt (mt (mt (mt m0))),by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,by omega,trivial⟩⟩
    | f=>
      simp only[TU.HZ,cd3] at d
      rcases d.1 with ⟨a,b⟩ | ⟨a,b⟩
      ·exact⟨_,m0,by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,by omega,trivial⟩⟩
      ·exact⟨_,mt m0,by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,by omega,trivial⟩⟩
    | p | a | even=>
      simp only[TU.HZ] at d
      rcases ucN d x with ⟨a,b⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b⟩
      ·exact⟨_,m0,by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,by linarith only[b],trivial⟩⟩
      ·exact⟨_,mt m0,by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,by omega,by linarith only[c],trivial⟩⟩
      ·exact⟨_,mt (mt m0),by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,by omega,by omega,by linarith only[c],trivial⟩⟩
      ·exact⟨_,mt (mt (mt m0)),by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,by linarith only[b],trivial⟩⟩
  | 8=>
    cases m with
    | g=>
      by_cases o:k-r+w < 0
      · rcases d.2.2 o with n | s
        ·exact⟨_,mt m0,by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,trivial⟩⟩
        ·exact⟨_,mt (mt m0),by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,trivial⟩⟩
      ·exact⟨_,m0,by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,trivial⟩⟩
    | f=>
      by_cases o:k-r+w < 0
      · rcases d.2 o with n | s
        ·exact⟨_,mt m0,by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,trivial⟩⟩
        ·exact⟨_,mt (mt m0),by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,trivial⟩⟩
      ·exact⟨_,m0,by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,trivial⟩⟩
    | p | a | even=>exact⟨[],m0,trivial⟩
  | 9=>
    cases m with
    | g=>
      by_cases l:4*(k-r+w)=H
      · rcases h.cEE t d.2 l with K | D
        ·exact⟨_,mt (mt m0),by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,trivial⟩⟩
        ·exact⟨_,mt (mt (mt m0)),by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,trivial⟩⟩
      · rcases lt_or_gt_of_ne l with I | E
        ·exact⟨_,m0,by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,trivial⟩⟩
        ·exact⟨_,mt m0,by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,trivial⟩⟩
    | f | p | a | even=>exact⟨[],m0,trivial⟩
  | _+10=>exact⟨[],m0,trivial⟩
private lemma wL{m:TU}{k r e w a H G c b v i p T u z L j f M:Int}
    (h:uba k r e w a H G c b v i p T u z L j)(s:H<=G)
    (D:v=1->2<=r)
    (nu:4*(a+2*G-w-r)<=M\/4*G-2*(r+i)<=M)
    (o:4*G-H < M->4*G<=L/\4*G<=M)
    (Tj:G≠H->m.spec.Tj*H+m.spec.multi*M<=f)
    (l:G=H->((M<=H/\m.spec.near1*H<=f) \/
      (M<=2*H/\2*H<=L/\0<=j/\m.spec.near2*H<=f) \/
      (M<=3*H/\2*H<=L/\H<=j/\m.spec.near3*H<=f) \/
      (4*H<=L/\3*H<=j/\m.spec.near4*H<=f)))
    (g:Nat):
    ∃ br∈er8 m g,
      PK [1,k,r,e,w,a,H,G,c,b,v,i,p,T,u,z,L,j,f,a-a % 2,M,0] br:=by
  match g with
  | 0=>
    rcases h.alj with I | ⟨n,t,J,K,N,O⟩
    ·exact⟨_,m0,by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,trivial⟩⟩
    · have E:=D n
      exact⟨_,mt m0,by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,trivial⟩⟩
  | 1=>exact wA h
  | 2=>exact wB h
  | 3=>exact wz h
  | 4=>exact wC h s
  | 5=>
    rcases nu with n | t
    ·exact⟨_,m0,by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,trivial⟩⟩
    ·exact⟨_,mt m0,by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,trivial⟩⟩
  | 6=>
    rcases uca o with n | ⟨x,y⟩
    ·exact⟨_,m0,by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,trivial⟩⟩
    ·exact⟨_,mt m0,by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,by omega,trivial⟩⟩
  | 7=>
    rcases h.step s with A | B
    · rcases l A with ⟨a,b⟩ | ⟨a,b,c,d⟩ | ⟨a,b,c,d⟩ | ⟨a,b,c⟩
      ·exact⟨_,m0,by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,by omega,by omega,by linarith only[b],trivial⟩⟩
      ·exact⟨_,mt m0,by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,by omega,by omega,by omega,by omega,by linarith only[d],trivial⟩⟩
      ·exact⟨_,mt (mt m0),by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,by omega,by omega,by omega,by omega,by linarith only[d],trivial⟩⟩
      ·exact⟨_,mt (mt (mt m0)),by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,by omega,by omega,by omega,by linarith only[c],trivial⟩⟩
    · have hH:=h.q.hH
      have C:=Tj oT
      exact⟨_,mt (mt (mt (mt m0))),by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,by linarith only[C],trivial⟩⟩
  | _+8=>exact⟨[],m0,trivial⟩
private lemma wK{m:TU}{k r e w a H G c b v i p T u z L C I:Int}
    (h:uba k r e w a H G c b v i p T u z L C)(d:High53 k r e w a H G b v i)
    (n:m.main H (k-r+w) G L C I)(o:Nat):
    ∃ br∈er7 m o,
      PK [1,k,r,e,w,a,H,G,c,b,v,i,p,T,u,z,L,C,I,a-a % 2,0,0] br:=by
  obtain⟨Tj,hb2,hb3,one,se⟩ := n
  match o with
  | 0=>exact wD h
  | 1=>exact wA h
  | 2=>exact wB h
  | 3=>exact wz h
  | 4=>exact wC h d.hi
  | 5=>exact wI h d
  | 6=>exact wJ h d
  | 7=>exact wH h d
  | 8=>
    have hH:=h.q.hH
    rcases h.bucket d.hi with f | ⟨f,D⟩ | ⟨f,D⟩ | ⟨f,D⟩
    · rcases one f with ⟨l,g,j,t⟩ | ⟨l,g,j⟩ | ⟨l,g,j⟩ | ⟨l,g⟩ | ⟨l,g,j,t⟩ | ⟨l,g,j⟩ | ⟨l,g,j,_⟩ | ⟨l,g⟩
      ·exact⟨_,m0,by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,by omega,by omega,by omega,by omega,by omega,by linarith only[t],trivial⟩⟩
      ·exact⟨_,mt m0,by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,by omega,by omega,by omega,by omega,by linarith only[j],trivial⟩⟩
      ·exact⟨_,mt (mt m0),by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,by omega,by omega,by omega,by omega,by linarith only[j],trivial⟩⟩
      ·exact⟨_,mt (mt (mt m0)),by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,by omega,by omega,by omega,by linarith only[g],trivial⟩⟩
      ·exact⟨_,mt (mt (mt (mt m0))),by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,by omega,by omega,by omega,by omega,by omega,by linarith only[t],trivial⟩⟩
      ·exact⟨_,mt (mt (mt (mt (mt m0)))),by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,by omega,by omega,by omega,by omega,by linarith only[j],trivial⟩⟩
      ·exact⟨_,mt (mt (mt (mt (mt (mt m0))))),by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,by omega,by omega,by omega,by omega,by linarith only[j],trivial⟩⟩
      · rcases se f l with ⟨J,E⟩ | K
        ·exact⟨_,mt (mt (mt (mt (mt (mt (mt m0)))))),by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,by omega,by omega,by omega,by linarith only[g],by cases m<;>dsimp at E ⊢<;>linarith only[E],trivial⟩⟩
        ·exact⟨_,mt (mt (mt (mt (mt (mt (mt (mt m0))))))),by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,by omega,by omega,by linarith only[g],trivial⟩⟩
    · have s:=Tj oT
      exact⟨_,mt (mt (mt (mt (mt (mt (mt (mt (mt m0)))))))),by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,by omega,by omega,by omega,by linarith only[s],trivial⟩⟩
    · have s:=Tj oT
      exact⟨_,mt (mt (mt (mt (mt (mt (mt (mt (mt (mt m0))))))))),by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,by omega,by omega,by linarith only[s],trivial⟩⟩
    · have s:=Tj oT
      exact⟨_,mt (mt (mt (mt (mt (mt (mt (mt (mt (mt (mt m0)))))))))),by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,by omega,by linarith only[s],trivial⟩⟩
  | 9=>
    by_cases f:G=2*H
    · rcases hb2 f with M | ⟨x,y⟩ | O
      ·exact⟨_,mt (mt m0),by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,trivial⟩⟩
      ·exact⟨_,mt (mt (mt m0)),by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,by omega,by omega,trivial⟩⟩
      ·exact⟨_,mt (mt (mt (mt m0))),by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,trivial⟩⟩
    · rcases lt_or_gt_of_ne f with B | A
      ·exact⟨_,m0,by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,trivial⟩⟩
      ·exact⟨_,mt m0,by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,trivial⟩⟩
  | 10=>
    by_cases f:G=3*H
    · rcases hb3 f with M | ⟨x,y,N⟩ | O
      ·exact⟨_,mt (mt m0),by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,trivial⟩⟩
      ·exact⟨_,mt (mt (mt m0)),by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,by omega,by omega,by omega,trivial⟩⟩
      ·exact⟨_,mt (mt (mt (mt m0))),by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,trivial⟩⟩
    · rcases lt_or_gt_of_ne f with B | A
      ·exact⟨_,m0,by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,trivial⟩⟩
      ·exact⟨_,mt m0,by simp only[PK,evalR,abi,getI,Nat.cast_one,Nat.cast_ofNat];exact⟨by omega,trivial⟩⟩
  | 11=>exact wF h d
  | _+12=>exact⟨[],m0,trivial⟩
lemma anJ(m:TU)(P q:Int)(l:Bool)(d:jA)
    (tz:Nat)(W:List Nat)(F:Nat)(S:List Nat)
    (tn:Nat)(V:List Nat)(tm:Nat)(U:List Nat)
    (E:if l then P=q/\P≠2048 else q<=P)
    (x:fH4 m q l d tz W F S tn V tm U=true):Rules53 m P d:=by
  unfold fH4 at x
  simp only[Bool.and_eq_true] at x
  obtain⟨⟨⟨hZ,hF⟩,hN⟩,hM⟩ := x
  refine⟨?_, ?_, ?_, ?_⟩
  · intro k r e w a H c b v i p T u z L y A h o s R j
    apply Int.not_lt.mp;intro t
    let f:List Int:=[1,k,r,e,w,a,H,0,c,b,v,i,p,T,u,z,L,y,A,a-a % 2,0,0]
    have n:0<=evalR f (aRb d true):=by rw[cbw];simp;omega
    obtain⟨ez,ezr,erz,kz,kwz,az,_⟩ := h.noG R
    have B:PK f b1i:=by
      dsimp only[f,b1i,PK,evalR,getI]
      exact⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,trivial⟩
    exact aWC f rfl (dzG m) (wG h R j)
      (aSH 4 false false) (ww h (.inr ⟨.inl rfl,s⟩) (fun h=>by simp at h) (fun h=>by simp at h)) 48
      (aRb d true::(b1i ++ bz6 q l ++ a8Q)) tz W
      ⟨n,aZd f _ _ (aZd f _ _ B (wy o E)) (wx h)⟩ hZ
  · intro k r e w a H G c b v i p T u z L y A h o s D ie hw N K j
    apply Int.not_lt.mp;intro t
    let f:List Int:=[1,k,r,e,w,a,H,G,c,b,v,i,p,T,u,z,L,y,A,a-a % 2,0,0]
    have n:0<=evalR f (aRb d false):=by rw[cbw];simp;omega
    obtain⟨ef,gr,her,lf_⟩ := h.outside D hw N
    have C:PK f dw9:=by
      dsimp only[f,dw9,PK,evalR,getI]
      exact⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,trivial⟩
    exact aWC f rfl (eye m) (wM h D N K j)
      (aSH 4 false false) (ww h (.inr ⟨.inl rfl,s⟩) (fun h=>by simp at h) (fun h=>by simp at h)) 48
      (aRb d false::(dw9 ++ bz6 q l ++ a8Q)) F S
      ⟨n,aZd f _ _ (aZd f _ _ C (wy o E)) (wx h)⟩ hF
  · intro k r e w a H G c b v i p T u z L y A h o D ie hk hs Q hL hX j
    apply Int.not_lt.mp;intro t
    obtain⟨M,nu,lmu,xmu,nuq,Tj,eqn⟩ := j
    let f:List Int:=[1,k,r,e,w,a,H,G,c,b,v,i,p,T,u,z,L,y,A,a-a % 2,M,0]
    have n:0<=evalR f (aRb d false):=by rw[cbw];simp;omega
    have rv:=h.cVX Q
    have I:PK f dwK:=by
      dsimp only[f,dwK,PK,evalR,getI]
      exact⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,trivial⟩
    exact aWC f rfl (er8 m) (wL h D Q nu nuq Tj eqn)
      (aSH 0 false false) (ww h (.inl rfl) (fun h=>by simp at h) (fun h=>by simp at h)) 48
      (aRb d false::(dwK ++ bz6 q l ++ a8Q)) tn V
      ⟨n,aZd f _ _ (aZd f _ _ I (wy o E)) (wx h)⟩ hN
  · intro k r e w a H G c b v i p T u z L y A h o s g j
    apply Int.not_lt.mp;intro t
    let f:List Int:=[1,k,r,e,w,a,H,G,c,b,v,i,p,T,u,z,L,y,A,a-a % 2,0,0]
    have n:0<=evalR f (aRb d false):=by rw[cbw];simp;omega
    obtain⟨lm_,la,lb⟩ := h.amH g
    have wb:=g.hi;have O:=g.src;have wc:=g.hw;have wa:=g.eq;have wd:=g.w2;have we:=g.w5
    have J:PK f bYF:=by
      dsimp only[f,bYF,PK,evalR,getI]
      exact⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,trivial⟩
    exact aWC f rfl (er7 m) (wK h g j)
      (aSH 4 true false) (ww h (.inr ⟨.inl rfl,s⟩) (fun _=>g.eq) (fun h=>by simp at h)) 48
      (aRb d false::(bYF ++ bz6 q l ++ a8Q)) tm U
      ⟨n,aZd f _ _ (aZd f _ _ J (wy o E)) (wx h)⟩ hM
lemma bcp(P n:Int)(m:Bool)(d:jA)
    (U:Nat)(Q:List Nat)(S:Nat)(O:List Nat)(R:Nat)(N:List Nat)
    (E:if m then P=n/\P≠2048 else n<=P)
    (x:cqW n m d U Q S O R N=true):aeO P d:=by
  unfold cqW at x
  simp only[Bool.and_eq_true] at x
  obtain⟨⟨hZ,hS⟩,hM⟩ := x
  refine⟨?_, ?_, ?_⟩
  · intro k r e w a H c b v i p T u h t l M y
    apply Int.not_lt.mp;intro A
    let f:List Int:=[1,k,r,e,w,a,H,0,c,b,v,i,p,T,u,0,0,0,0,a-a % 2,0,0]
    have s:0<=evalR f (aRb d true):=by rw[cbw];simp;omega
    obtain⟨ez,ezr,erz,kz,kwz,az,_⟩ := h.noG M
    have B:PK f b1i:=by
      dsimp only[f,b1i,PK,evalR,getI]
      exact⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,trivial⟩
    have o:PK f brI:=by dsimp only[f,brI,PK,evalR,getI];simp
    have z: ∀ j, ∃ br∈dwH j,PK f br:=by
      intro j;unfold dwH;split_ifs
      ·exact wE h l
      ·exact wG h M y j
    exact aWC f rfl dwH z
      (aSH 2 false false) (ww h (.inr ⟨.inr rfl,l⟩) (fun h=>by simp at h) (fun h=>by simp at h)) 48
      (aRb d true::(brI ++ b1i ++ bz6 n m ++ a8Q)) U Q
      ⟨s,aZd f _ _ (aZd f _ _ (aZd f _ _ o B) (wy t E)) (wx h)⟩ hZ
  · intro k r e w a H G c b v i p T u h t l W ie hw
    apply Int.not_lt.mp;intro A
    let f:List Int:=[1,k,r,e,w,a,H,G,c,b,v,i,p,T,u,0,0,0,0,a-a % 2,0,0]
    have s:0<=evalR f (aRb d false):=by rw[cbw];simp;omega
    have o:PK f brI:=by dsimp only[f,brI,PK,evalR,getI];simp
    have J:PK f dvW:=by
      dsimp only[f,dvW,PK,evalR,getI];exact⟨by omega,by omega,by omega,trivial⟩
    have D: ∀ j, ∃ br∈enm j,PK f br:=by
      intro j;match j with
      | 0=>exact wD h
      | 1=>exact wA h
      | 2=>exact wB h
      | 3=>exact wz h
      | 4=>exact wC h W
      | 5=>exact wE h l
      | _+6=>exact⟨[],m0,trivial⟩
    exact aWC f rfl enm D
      (aSH 2 false false) (ww h (.inr ⟨.inr rfl,l⟩) (fun h=>by simp at h) (fun h=>by simp at h)) 48
      (aRb d false::(brI ++ dvW ++ bz6 n m ++ a8Q)) S O
      ⟨s,aZd f _ _ (aZd f _ _ (aZd f _ _ o J) (wy t E)) (wx h)⟩ hS
  · intro k r e w a H G c b v i p T u h t l g
    apply Int.not_lt.mp;intro A
    let f:List Int:=[1,k,r,e,w,a,H,G,c,b,v,i,p,T,u,0,0,0,0,a-a % 2,0,0]
    have s:0<=evalR f (aRb d false):=by rw[cbw];simp;omega
    have o:PK f brI:=by dsimp only[f,brI,PK,evalR,getI];simp
    obtain⟨lm_,la,lb⟩ := h.amH g.toHigh53
    have F:=g.hi;have L:=g.src;have wa:=g.hw;have V:=g.eq;have wb:=g.w2;have wc:=g.w5
    have I:PK f bYF:=by
      dsimp only[f,bYF,PK,evalR,getI]
      exact⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,trivial⟩
    have C: ∀ j, ∃ br∈enZ j,PK f br:=by
      intro j;match j with
      | 0=>exact wD h
      | 1=>exact wA h
      | 2=>exact wB h
      | 3=>exact wz h
      | 4=>exact wC h g.hi
      | 5=>exact wI h g.toHigh53
      | 6=>exact wJ h g.toHigh53
      | 7=>exact wH h g.toHigh53
      | 8=>exact wF h g.toHigh53
      | 9=>exact wE h l
      | _+10=>exact⟨[],m0,trivial⟩
    exact aWC f rfl enZ C
      (aSH 2 true true) (ww h (.inr ⟨.inr rfl,l⟩) (fun _=>g.eq) (fun _ K=>g.gbH K h.q.hi h.q.he.1 h.pay.OY.1)) 48
      (aRb d false::(brI ++ bYF ++ bz6 n m ++ a8Q)) R N
      ⟨s,aZd f _ _ (aZd f _ _ (aZd f _ _ o I) (wy t E)) (wx h)⟩ hM
end aW2
noncomputable def i9G (l:Nat×Nat):Nat×Nat:=
  @Prod.casesOn Nat Nat (fun _=>Nat×Nat) l fun a c=>
    @Bool.casesOn (fun _=>Nat×Nat) (Nat.ble a 1)
      (let h:=Nat.land a 3
       @Bool.casesOn (fun _=>Nat×Nat) (Nat.beq h 0)
         (@Bool.casesOn (fun _=>Nat×Nat) (Nat.beq h 1)
           (let d:=Nat.add (Nat.land (Nat.shiftRight a 2) 8191) 1
            let f:=Nat.add (Nat.land (Nat.shiftRight a 15) 63) 6
            let e:=Nat.mul f 4
            let g:=Nat.mul (Nat.sub d f) 4
            let b:=Nat.land (Nat.shiftRight c g) (Nat.sub (Nat.shiftLeft 1 e) 1)
            (Nat.shiftRight a 21,Nat.add (Nat.shiftLeft c e) b))
           (let d:=Nat.add (Nat.land (Nat.shiftRight a 2) 511) 1
            let f:=Nat.add (Nat.land (Nat.shiftRight a 11) 15) 4
            let e:=Nat.mul f 4
            let g:=Nat.mul (Nat.sub d f) 4
            let b:=Nat.land (Nat.shiftRight c g) (Nat.sub (Nat.shiftLeft 1 e) 1)
            (Nat.shiftRight a 15,Nat.add (Nat.shiftLeft c e) b)))
         (let f:=Nat.add (Nat.land (Nat.shiftRight a 2) 31) 1
          let k:=Nat.mul f 4
          let j:=Nat.land (Nat.shiftRight a 7) (Nat.sub (Nat.shiftLeft 1 k) 1)
          (Nat.shiftRight a (Nat.add 7 k),Nat.add (Nat.shiftLeft c k) j)))
      (a,c)
noncomputable def iWU:Nat->Nat×Nat->Nat×Nat:=
 @Nat.rec (fun _=>Nat×Nat->Nat×Nat) (fun s=>s)
  (fun _ a s=> @Bool.casesOn (fun _=>Nat×Nat) (Nat.ble s.1 1) (a (i9G s)) s)
noncomputable def iNs (a:Nat):Nat:=
  (@Nat.rec (fun _=>Nat×Nat->Nat×Nat) (fun s=>s)
    (fun _ b s=> @Bool.casesOn (fun _=>Nat×Nat) (Nat.ble s.1 1) (b (iWU 64 s)) s)
    64 (a,0)).2
noncomputable def jeb (o:Nat×Nat×Nat×List Nat):Nat×Nat×Nat×List Nat:=
  @Prod.casesOn Nat (Nat×Nat×List Nat) (fun _=>Nat×Nat×Nat×List Nat) o fun e k=>
    @Bool.casesOn (fun _=>Nat×Nat×Nat×List Nat) (Nat.beq e 0)
      (@Prod.casesOn Nat (Nat×List Nat) (fun _=>Nat×Nat×Nat×List Nat) k fun c n=>
        @Prod.casesOn Nat (List Nat) (fun _=>Nat×Nat×Nat×List Nat) n fun g f=>
          let l:=Nat.land c 3
          @Bool.casesOn (fun _=>Nat×Nat×Nat×List Nat) (Nat.beq l 0)
            (@Bool.casesOn (fun _=>Nat×Nat×Nat×List Nat) (Nat.beq l 1)
              (let m:=Nat.land c 15
               @Bool.casesOn (fun _=>Nat×Nat×Nat×List Nat) (Nat.beq (Nat.land m 7) 2)
                 (@Bool.casesOn (fun _=>Nat×Nat×Nat×List Nat) (Nat.beq m 6)
                   (let a:=Nat.land (Nat.shiftRight c 5) 127
                    let b:=Nat.land (Nat.shiftRight c 12) 127
                    let v:=Nat.land (Nat.shiftRight c 19) 31
                    let d:=Nat.add (Nat.shiftLeft g 20)
                      (Nat.add 1 (Nat.add (Nat.shiftLeft a 1) (Nat.add (Nat.shiftLeft b 8) (Nat.shiftLeft v 15))))
                    (Nat.sub e 6,Nat.shiftRight c 24,d,f))
                   (let b:=Nat.land (Nat.shiftRight c 4) 127
                    let v:=Nat.land (Nat.shiftRight c 11) 31
                    let d:=Nat.add (Nat.shiftLeft g 13)
                      (Nat.add (Nat.shiftLeft b 1) (Nat.shiftLeft v 8))
                    (Nat.sub e 4,Nat.shiftRight c 16,d,f)))
                 (let j:=Nat.land (Nat.shiftRight c 3) 127
                  let h:=Nat.add (Nat.shiftLeft g 7) j
                  (Nat.sub e 3,Nat.shiftRight c 12,0,h::f)))
              (let a:=Nat.land (Nat.shiftRight c 2) 63
               let b:=Nat.land (Nat.shiftRight c 8) 63
               let v:=Nat.land (Nat.shiftRight c 14) 15
               let d:=Nat.add (Nat.shiftLeft g 20)
                 (Nat.add 1 (Nat.add (Nat.shiftLeft a 1) (Nat.add (Nat.shiftLeft b 8) (Nat.shiftLeft v 15))))
               (Nat.sub e 5,Nat.shiftRight c 20,d,f)))
            (let b:=Nat.land (Nat.shiftRight c 2) 63
             let v:=Nat.land (Nat.shiftRight c 8) 15
             let d:=Nat.add (Nat.shiftLeft g 13)
               (Nat.add (Nat.shiftLeft b 1) (Nat.shiftLeft v 8))
             (Nat.sub e 3,Nat.shiftRight c 12,d,f)))
      (0,k)
noncomputable def iPW:Nat->Nat×Nat×Nat×List Nat->Nat×Nat×Nat×List Nat:=
 @Nat.rec (fun _=>Nat×Nat×Nat×List Nat->Nat×Nat×Nat×List Nat) (fun s=>s)
  (fun _ a s=> @Bool.casesOn (fun _=>Nat×Nat×Nat×List Nat) (Nat.beq s.1 0) (a (jeb s)) s)
noncomputable def dL (n a:Nat):List Nat:=
  (@Nat.rec (fun _=>Nat×Nat×Nat×List Nat->Nat×Nat×Nat×List Nat) (fun s=>s)
    (fun _ b s=> @Bool.casesOn (fun _=>Nat×Nat×Nat×List Nat) (Nat.beq s.1 0) (b (iPW 128 s)) s)
    64 (n,iNs a,0,[])).2.2.2
