import ProximityPrize.SubmissionBinaryLower.ScoreSiteE32x60
set_option Elab.async false
set_option linter.all false
section UnitPriceSiteF128y60
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf.uba
section
open ubQ
set_option maxHeartbeats 2000000
variable {k r e w a H G c b v i p T u z L xT:ℤ}
theorem zero66 (h:uba k r e w a H 0 c b v i p T u z L xT):
 2<=T \/ k<=a-2*w \/ e<=0 \/ a<=2*r:=by
 rcases h.fix with t|⟨t,_,_⟩
 .right
  by_cases sz:k<=a-2*w
  .exact .inl sz
  right
  have eq:=(h.pay.litZ rfl (le_antisymm t h.pay.pole.1)).resolve_left sz
  have s:=eq.2.1
  have u0:=h.q.he.2
  omega
 exact .inl t
theorem ucJ (h:uba k r e w a H 0 c b v i p T u z L xT):
 (2<=T/\5*(8*k-4*w+a+e)-18*T+10*u<=p) \/
 (T<=0/\k<=a-2*w) \/
 (T<=0/\a-2*w+1<=k/\r+2*w<=2*a/\5*(8*k-4*w+a+e)-42*i-16-15*a-20*(3+v-2*i)<=2*p) \/
 (T<=0/\a-2*w+1<=k/\r+2*w<=2*a/\5*(8*k-4*w+a+e)-42*i-16-15*a-20*(a+3-4*w)<=2*p) \/
 (T<=0/\a-2*w+1<=k/\r+2*w<=2*a/\5*(8*k-4*w+a+e)-42*i-16-15*a-20*(3*r-2*a+3)<=2*p) \/
 (T<=0/\a-2*w+1<=k/\r+2*w<=2*a/\5*(8*k-4*w+a+e)-42*i-16-15*a-10*(7*a-12*w-4*r+3)<=2*p) \/
 (T<=0/\a-2*w+1<=k/\r+2*w<=2*a/\5*(8*k-4*w+a+e)-42*i-16-15*a-20*(3*a-5*w-2*r+1)<=2*p):=by
 rcases h.fix with t|⟨t,_,g⟩
 .right
  by_cases sz:k<=a-2*w
  .exact .inl ⟨t,sz⟩
  right
  have l:=h.pay.litZ rfl (le_antisymm t h.pay.pole.1)
  obtain ⟨d,_,hc⟩:=l.resolve_left sz
  unfold uct.Cost uct.ZeroLimit at hc
  simp only[max_def] at hc
  split_ifs at hc<;>omega
 exact .inl ⟨t,g⟩
theorem ubv (h:uba k r e w a H G c b v i p T u z L xT) (q:High53 k r e w a H G b v i):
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
 .right
  obtain ⟨l,extra,_⟩:=h.pay.litH (by have:=q.hi;have:=h.q.hH;omega) q.hw q.eq (le_antisymm t h.pay.pole.1)
  unfold uct.HighLimit at l
  simp only[max_def] at l
  split_ifs at l<;>omega
 exact .inl ⟨t,g⟩
theorem uBVI (h:uba k r e w a H G c b v i p T u z L xT) (q:High53 k r e w a H G b v i):
 2 <= T \/ 1 <= i \/ a <= 1 \/ e = 0 \/ a <= 2*r-w \/ 80*k+5*w+40*a<=4*p+90*r+152:=by
 rcases h.fix with t|⟨t,_,_⟩
 .have hh:=(h.pay.litH (by have:=q.hi;have:=h.q.hH;omega) q.hw q.eq (le_antisymm t h.pay.pole.1)).2.2
  have he:=h.q.he
  have hi:=h.q.hi
  omega
 exact .inl t
theorem ueM (h:uba k r e w a H G c b v i p T u z L xT) (q:High53 k r e w a H G b v i):
 (2<=T/\5*(8*k-4*w+a+e)-18*T+10*u<=p) \/ (a<=1) \/
 (T<=0/\2<=a/\3*e+v-2*i<=2*r-w+1+e-a/\
  5*(8*k-4*w+a+e)+15*e-42*i-21-15*a-20*(2*r-w+1+e-a)<=2*p) \/
 (T<=0/\2<=a/\2*r-w+1+e-a<=3*e+v-2*i/\
  5*(8*k-4*w+a+e)+15*e-42*i-21-15*a-20*(3*e+v-2*i)<=2*p):=by
 rcases h.fix with t|⟨t,_,g⟩
 .right
  by_cases low:a<=1
  .exact .inl low
  right
  obtain ⟨l,_⟩:=h.pay.litH (by have:=q.hi;have:=h.q.hH;omega) q.hw q.eq (le_antisymm t h.pay.pole.1)
  unfold uct.HighLimit at l
  simp only[max_def] at l
  split_ifs at l<;>omega
 exact .inl ⟨t,g⟩
theorem high72 (h:uba k r e w a H G c b v i p T u z L xT) (q:High53 k r e w a H G b v i):
 (2<=T/\5*(8*k-4*w+a+e)-18*T+10*u<=p) \/ (a=1) \/
 (T<=0/\3*e+v-2*i<=2*r-w+1+e-a/\
  5*(8*k-4*w+a+e)+15*e-42*i-21-15*a-20*(2*r-w+1+e-a)<=2*p) \/
 (T<=0/\2*r-w+1+e-a<=3*e+v-2*i/\
  5*(8*k-4*w+a+e)+15*e-42*i-21-15*a-20*(3*e+v-2*i)<=2*p):=by
 rcases h.fix with t|⟨t,_,g⟩
 .right
  by_cases low:a=1
  .exact .inl low
  right
  obtain ⟨l,_⟩:=h.pay.litH (by have:=q.hi;have:=h.q.hH;omega) q.hw q.eq (le_antisymm t h.pay.pole.1)
  unfold uct.HighLimit at l
  simp only[max_def] at l
  split_ifs at l<;>omega
 exact .inl ⟨t,g⟩
end
section
theorem neg {k r e w a H c b v i p T u z L xT:ℤ}
 (h:uba k r e w a H 0 c b v i p T u z L xT) (q:Zero53 k r e w v i):
 0<=w\/(w<= -1/\v<=k+w):=by
 by_cases m:0<=w
 .exact .inl m
 have hi:=h.q.hi
 have hv:=h.q.hv
 have ng:=q.neg (by omega)
 by_cases h1:v=1
 .have :=(q.hv h1).2.2.2 (by omega)
  omega
 omega
end
end ProximityPrize.SubmissionBinaryLower.ube.ubf.uba
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem uAHW {P:ℤ} (hp:128<=P):Rules53 .f P ⟨6303629368,4733421882,-15039093880,3383300220,4147641493,-5840605311,-1327324355,0,1289531002,3312955932,0,2960,-2927359912,2120,191274374,0,72727795⟩:=by
 constructor
 intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
 have A:=h.pay.pole.1
 have B:=h.q.hc
 have D:=h.q.hi
 have F:=h.q.hL
 have I:=h.q.he.2
 have J:=h.bi
 have K:=h.cz
 obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
 have lev:128<=H:=by unfold ubJ at lev;split at lev<;>omega
 simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
 obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz;change udL _ _ _ _ _ at cost;rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩;linarith only[lev,D,J,A,un,B,K,ezr,erz,kz,kwz,t,l,y];linarith only[lev,D,J,h.q.he.1,A,un,uv,yn,B,K,F,ezr,erz,t,y,h.oddLimit]
 have low:4*(k-r+w)<= -H:=by have:=h.q.hH;omega
 rcases h.ucJ with ⟨s0x,s0x1⟩|⟨s0x,s0x1⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩;rcases h.fix with s1x|⟨s1x,s1x1,s1x2⟩;linarith only[lev,D,J,h.so,uv,B,K,F,ez,kz,kwz,low,y,s0x,s1x];linarith only[lev,J,I,h.so,uv,uk,B,K,F,ez,kwz,low,y,s0x,s1x1];linarith only[lev,D,J,ut,uv,uk,B,K,F,ez,kz,kwz,low,y,s0x];linarith only[lev,D,J,I,A,uv,B,K,F,ez,kz,kwz,low,y,s0x1,s0x2];linarith only[lev,D,J,I,A,uv,B,K,F,ez,kz,kwz,low,y,s0x1,s0x2];linarith only[lev,D,J,I,A,uv,B,K,F,ez,kz,kwz,low,y,s0x1,s0x2];linarith only[lev,D,J,I,A,uv,B,K,F,ez,kz,kwz,low,y,s0x1,s0x2];linarith only[lev,D,J,I,A,uv,B,K,F,ez,kz,kwz,low,y,s0x1,s0x2]
 intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
 have A:=h.pay.pole.1
 have B:=h.oddLimit
 have D:=h.q.hL
 have F:=h.q.hv.2
 have I:=h.b0
 have J:=h.so
 have K:=h.cz
 obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
 have lev:128<=H:=by unfold ubJ at lev;split at lev<;>omega
 simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
 obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
 obtain ⟨qf,fx⟩:=cost;change FarP45 _ _ _ at qf;rcases qf with ⟨t,y⟩|⟨t,y⟩;rcases fx (by have:=h.q.hH;omega) with x|x;linarith only[lev,I,F,h.q.ha,h.q.he.2,J,A,un,uv,ue,h.q.hc,K,D,hg,her,y,x];linarith only[lev,I,F,J,A,un,uv,ue,yn,h.q.hc,K,D,hg,her,y,x,B];rcases hp with a1|⟨a1,l⟩|a1;linarith only[lev,h.q.hi,I,J,A,un,uv,yn,cm,K,D,ie,gr,her,t,y,B];linarith only[lev,h.q.hi,I,J,A,un,uv,ue,yn,cm,K,D,gr,her,a1,y,B];linarith only[lev,h.q.hi,I,F,J,A,uv,ue,yn,cm,K,D,gr,her,a1,y,B]
 intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
 have A:=h.pay.pole.1
 have B:=h.q.he.2
 have D:=h.q.hv.2
 have F:=h.b0
 have I:=h.so
 have J:=h.cz
 have K:=h.q.hi
 have N:=h.q.hc
 have Q:=h.q.ha
 obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
 have lev:128<=H:=by unfold ubJ at lev;split at lev<;>omega
 simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
 have rv:2*v<=r:=by have :=h.q.hv;have :=K;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
 obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost;obtain g|g:=h.step hg;specialize eqn g;simp only[Mode53.spec,ubL,ubM] at eqn;rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩;rcases nu with s0x|s0x;linarith only[lev,F,D,Q,B,I,A,un,uv,N,J,hg,hs,rv,lmu,t,y,s0x];linarith only[lev,F,D,B,I,A,un,uv,N,J,hg,hk,rv,lmu,t,y,s0x];rcases nu with s0x|s0x;linarith only[lev,F,D,Q,B,I,A,un,uv,N,J,hg,hs,rv,t,l,y,s0x];linarith only[lev,F,D,B,I,A,un,uv,N,J,hg,hk,rv,t,l,y,s0x];rcases nu with s0x|s0x;linarith only[lev,F,D,Q,B,I,A,un,uv,N,J,hg,hs,rv,lmu,t,y,s0x];obtain s1x|s1x:=h.byR74 31;linarith only[lev,F,D,B,I,A,un,uv,N,J,hg,hk,lmu,t,y,s0x,s1x];linarith only[lev,F,D,B,I,A,un,uv,N,J,hg,hk,rv,lmu,t,y,s0x,s1x];rcases h.fix with s0x|⟨s0x,s0x1,s0x2⟩;rcases h.vCases with s1x|⟨s1x,s1x1,s1x2,s1x3,s1x4,s1x5⟩;linarith only[lev,F,re,I,A,uv,ue,cm,J,hk,rv,hL,l,y,g,s1x]
 have s1x6:1<=e:=by have:=K;omega
 have s1x7:=hv s1x;linarith only[lev,K,F,B,I,ut,uv,ue,cm,J,hk,rv,l,y,g,s1x7];linarith only[lev,F,re,I,uv,ue,cm,J,hk,rv,hL,l,y,g,s0x,s0x1]
 have y:=rest (by have:=h.q.hH;omega);simp only[Mode53.spec,ubL,ubM] at y;rcases nu with s0x|s0x;linarith only[lev,K,F,Q,B,I,A,un,uv,N,cm,J,hs,rv,hL,g,y,s0x];rcases uca nuq with s1x|⟨s1x,s1x1⟩;linarith only[lev,F,D,B,I,A,un,uv,cm,J,hk,rv,lmu,g,y,s0x,s1x];rcases h.bucket hg with s2x|⟨s2x,s2x1⟩|⟨s2x,s2x1⟩|⟨s2x,s2x1⟩;linarith only[lev,K,F,B,I,A,uv,ue,cm,J,hk,rv,g,y,s0x,s1x,s2x];linarith only[lev,K,F,B,I,A,uv,ue,J,hk,rv,hL,g,y,s0x,s1x,s2x1];rcases h.fix with s3x|⟨s3x,s3x1,s3x2⟩;rcases h.vCases with s4x|⟨s4x,s4x1,s4x2,s4x3,s4x4,s4x5⟩;linarith only[lev,F,re,I,A,uv,ue,J,hk,rv,hL,y,s1x,s1x1,s2x,s2x1,s4x]
 have s4x6:1<=e:=by have:=K;omega
 have s4x7:=hv s4x;linarith only[lev,K,F,B,I,ut,uv,ue,J,hk,rv,y,s1x,s1x1,s2x,s2x1,s4x7];linarith only[lev,F,re,I,uv,ue,J,hk,rv,hL,y,s1x,s1x1,s2x,s2x1,s3x,s3x1];linarith only[lev,K,F,B,I,A,uv,ue,cm,J,hk,rv,hL,y,s0x,s1x,s2x1]
 intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
 have A:=h.q.hv.2
 have B:=h.q.he.2
 have D:=h.pay.pole.1
 have F:=h.cz
 have I:=h.q.hL
 have J:=h.q.hc
 have K:=h.b0
 have M:=h.so
 have N:=h.bi
 have Q:=h.q.hi
 obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
 have lev:128<=H:=by unfold ubJ at lev;split at lev<;>omega
 simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
 have hg:=high.hi
 have ie:=high.src
 obtain ⟨lm,la,lb⟩:=h.peak high
 have hw:r+1<=w:=high.hw
 obtain ⟨rest,hb2,hb3,one,se⟩:=cost;rcases h.bucket hg with g|⟨g,cg⟩|⟨g,cg⟩|⟨g,cg⟩;specialize one g;simp only[Main,Mode53.spec,ubL,ubM] at one;rcases one with ⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y⟩|⟨t,y⟩|⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y,_⟩|⟨t,y⟩;linarith only[lev,K,A,B,D,uv,ue,J,F,hg,high.eq,high.w2,lm,la,y,t,l];linarith only[lev,K,A,h.q.ha,B,D,uv,J,F,I,hg,high.eq,high.w2,lm,la,y,t];linarith only[lev,K,A,B,re,M,D,uv,J,F,high.eq,high.w2,lm,la,y,t,l];linarith only[lev,K,A,B,M,ut,uv,av,J,F,I,hg,high.eq,lm,la,y,t];linarith only[lev,K,A,h.q.ha,B,D,uv,J,cm,F,high.eq,high.w2,lm,la,y,t,l];linarith only[lev,K,A,B,M,ut,uv,av,J,F,I,hg,high.eq,lm,la,y,t];rcases h.ubv high with ⟨s0x,s0x1⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩;rcases h.fix with s1x|⟨s1x,s1x1,s1x2⟩;linarith only[lev,N,A,B,uv,av,cm,F,high.w2,high.w5,lm,g,y,t,l,s0x,s1x];linarith only[lev,N,A,B,av,cm,F,high.eq,high.w2,high.w5,lm,g,y,t,l,s0x,s1x1];rcases h.vCases with s1x|⟨s1x,s1x1,s1x2,s1x3,s1x4,s1x5⟩;linarith only[lev,N,A,ut,uv,av,cm,F,ie,high.eq,high.w2,g,y,t,l,s0x2,s1x]
 have s1x6:1<=e:=by have:=Q;omega
 linarith only[lev,Q,N,B,ut,cm,F,high.eq,high.w2,g,y,t,l,s0x2,s1x,s1x1,s1x5];rcases h.vCases with s1x|⟨s1x,s1x1,s1x2,s1x3,s1x4,s1x5⟩;linarith only[lev,N,B,ut,av,cm,F,high.eq,high.w2,high.w5,lm,g,y,t,l,s0x,s1x]
 have s1x6:1<=e:=by have:=Q;omega
 linarith only[lev,Q,N,B,ut,cm,F,high.eq,high.w2,high.w5,g,y,t,l,s1x,s1x1,s1x5];linarith only[lev,N,A,ut,cm,F,ie,high.eq,high.w2,high.w5,lm,g,y,t,l,s0x,s0x2];linarith only[lev,N,A,ut,cm,F,ie,high.eq,high.w2,high.w5,lm,g,y,t,l,s0x,s0x2];rcases se g t with ⟨eq7,y7⟩|ge8;simp only at y7;linarith only[lev,K,A,B,M,D,uv,cm,F,I,high.eq,high.w2,lm,la,g,y7,eq7];linarith only[lev,K,A,B,M,D,uv,cm,F,I,high.eq,high.w2,lm,la,g,y,ge8]
 have y:=rest (by have:=h.q.hH;omega);simp only[Mode53.spec,ubL,ubM] at y
 have top:=hb2 g;linarith only[lev,K,A,B,M,D,uv,ue,F,I,high.eq,hw,high.w2,la,g,cg,y]
 have y:=rest (by have:=h.q.hH;omega);simp only[Mode53.spec,ubL,ubM] at y
 have top:=hb3 g;linarith only[lev,K,A,B,M,D,uv,ue,F,I,high.eq,hw,high.w2,la,g,cg,y]
 have y:=rest (by have:=h.q.hH;omega);simp only[Mode53.spec,ubL,ubM] at y;linarith only[lev,K,A,B,M,D,uv,ue,J,cm,F,I,high.eq,high.w2,la,cg,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end UnitPriceSiteF128y60
section UnitSiteMargin67
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf.uba
open ubQ
set_option maxHeartbeats 2000000
variable {k r e w a H G c b v i p T u z L xT:ℤ}
theorem cash67 (h:uba k r e w a H G c b v i p T u z L xT):
 T<=0 \/ (2<=T /\ 5*(8*k-4*w+a+e)-4*T+10*u+48*i-28<=p):=by
 rcases h.fix with t|⟨t,_,_⟩
 .exact .inl t
 exact .inr ⟨t,h.pay.fixed67 (by omega)⟩
private theorem uDK4 (q x y z r s t:ℤ)
 (d:0<=q+20*max x (max (min y z) (max r (max (s/6) (t/12))))):
 0<=q+20*x \/ (0<=q+20*y /\ 0<=q+20*z) \/ 0<=q+20*r \/
 0<=6*q+20*s \/ 0<=12*q+20*t:=by omega
theorem zero67 (h:uba k r e w a H 0 c b v i p T u z L xT):
 2<=T \/ k<=a-2*w \/
 0<=2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+31+15*a+20*(3*(1-e)+v-2*i) \/
 (0<=2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+31+15*a+20*(a+3*(1-e)+e-4*w) /\
  0<=2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+31+15*a+20*(2*(1-e)+r+1-2*w)) \/
 0<=2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+31+15*a+20*(3*r-2*a+2*(1-e)-e+1) \/
 0<=6*(2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+31+15*a)+20*(-a-12*w+8*r+10*(1-e)-3*e+i+8) \/
 0<=12*(2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+31+15*a)+20*(-4*a-20*w+16*r+19*(1-e)-7*e+16):=by
 rcases h.fix with t|⟨t,_,_⟩
 .right
  rcases h.pay.litZ67 rfl (le_antisymm t h.pay.pole.1) with l|d
  .exact .inl l
  right
  apply uDK4
  change 0<=2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+31+15*a+20*uct.cap67 a w r e i v
  split at d <;> omega
 exact .inl t
end ProximityPrize.SubmissionBinaryLower.ube.ubf.uba
end UnitSiteMargin67
section UnitAffineZero68
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf.uba
open ubQ
set_option maxHeartbeats 2000000
variable {k r e w a H G c b v i p T u z L xT:ℤ}
private theorem uDK5 (q x y z r s t:ℤ)
 (d:0<=q+20*max x (max (min y z) (max r (max (s/6) (t/12))))):
 0<=q+20*x \/ (0<=q+20*y /\ 0<=q+20*z) \/ 0<=q+20*r \/
 0<=6*q+20*s \/ 0<=12*q+20*t:=by omega
theorem ucM (h:uba k r e w a H 0 c b v i p T u z L xT):
 2<=T \/ k<=a-2*w \/ a<=1 \/
 0<=2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+21+15*a+20*(3*(1-e)+v-2*i) \/
 (0<=2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+21+15*a+20*(a+3*(1-e)+e-4*w) /\
  0<=2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+21+15*a+20*(2*(1-e)+r+1-2*w)) \/
 0<=2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+21+15*a+20*(3*r-2*a+2*(1-e)-e+1) \/
 0<=6*(2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+21+15*a)+20*(-a-12*w+8*r+10*(1-e)-3*e+i+8) \/
 0<=12*(2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+21+15*a)+20*(-4*a-20*w+16*r+19*(1-e)-7*e+16):=by
 rcases h.fix with t|⟨t,_,_⟩
 .right
  rcases h.pay.litZ67 rfl (le_antisymm t h.pay.pole.1) with l|d
  .exact .inl l
  right
  by_cases sm:a<=1
  .exact .inl sm
  right
  apply uDK5
  change 0<=2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+21+15*a+20*uct.cap67 a w r e i v
  split at d <;> omega
 exact .inl t
end ProximityPrize.SubmissionBinaryLower.ube.ubf.uba
end UnitAffineZero68
section ZW2Engine
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace ProximityPrize.SubmissionBinaryLower.ZW2
open ProximityPrize.SubmissionBinaryLower.ube.ubf
inductive Row : Type
  | nil : Row
  | cons (v : Nat) (neg : Bool) (mag : Nat) (tl : Row) : Row
private abbrev r0 : Row := Row.nil
private abbrev rp (v m : Nat) (tl : Row) : Row := Row.cons v false m tl
private abbrev rn (v m : Nat) (tl : Row) : Row := Row.cons v true m tl
def getI : List Int -> Nat -> Int
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, n + 1 => getI xs n
def evalR (env : List Int) : Row -> Int
  | .nil => 0
  | .cons v false m tl => (m : Int) * getI env v + evalR env tl
  | .cons v true m tl => -(m : Int) * getI env v + evalR env tl
def AllValid (env : List Int) : List Row -> Prop
  | [] => True
  | r :: rs => 0 <= evalR env r /\ AllValid env rs
def isZeroI : Int -> Bool
  | .ofNat 0 => true
  | _ => false
def consI (v : Nat) (x : Int) (tl : Row) : Row :=
  match x with
  | .ofNat 0 => tl
  | .ofNat n => .cons v false n tl
  | .negSucc n => .cons v true (Nat.add n 1) tl
def isContra : Row -> Bool
  | .cons 0 true m .nil => Nat.ble 1 m
  | _ => false
noncomputable def scaleRPos (a : Nat) : Row -> Row :=
  @Row.rec (fun _ => Row) .nil (fun u n m _ ih => .cons u n (Nat.mul a m) ih)
noncomputable def scaleR (a : Nat) (r : Row) : Row :=
  @Bool.casesOn (fun _ => Row) (Nat.beq a 1) (scaleRPos a r) r
def addTerm (u : Nat) (n1 : Bool) (am : Nat) (n2 : Bool) (bm : Nat) (tl : Row) : Row :=
  @Bool.casesOn (fun _ => Row) n1
    (@Bool.casesOn (fun _ => Row) n2
      (.cons u false (Nat.add am bm) tl)
      (@Bool.casesOn (fun _ => Row) (Nat.beq am bm)
        (@Bool.casesOn (fun _ => Row) (Nat.ble bm am)
          (.cons u true (Nat.sub bm am) tl)
          (.cons u false (Nat.sub am bm) tl))
        tl))
    (@Bool.casesOn (fun _ => Row) n2
      (@Bool.casesOn (fun _ => Row) (Nat.beq am bm)
        (@Bool.casesOn (fun _ => Row) (Nat.ble bm am)
          (.cons u false (Nat.sub bm am) tl)
          (.cons u true (Nat.sub am bm) tl))
        tl)
      (.cons u true (Nat.add am bm) tl))
noncomputable def comb (a b : Nat) : Row -> Row -> Row :=
  @Row.rec (fun _ => Row -> Row)
    (fun ys => scaleR b ys)
    (fun u n1 m1 xs ih =>
      @Row.rec (fun _ => Row)
        (scaleR a (.cons u n1 m1 xs))
        (fun v n2 m2 ys' ihy =>
          @Bool.casesOn (fun _ => Row) (Nat.beq u v)
            (@Bool.casesOn (fun _ => Row) (Nat.ble u v)
              (.cons v n2 (Nat.mul b m2) ihy)
              (.cons u n1 (Nat.mul a m1) (ih (.cons v n2 m2 ys'))))
            (addTerm u n1 (Nat.mul a m1) n2 (Nat.mul b m2) (ih ys'))))
noncomputable def coeff (v : Nat) : Row -> Nat :=
  @Row.rec (fun _ => Nat) 0 (fun u _ m _ ih =>
    @Bool.casesOn (fun _ => Nat) (Nat.beq u v)
      (@Bool.casesOn (fun _ => Nat) (Nat.ble u v) 0 ih)
      m)
noncomputable def elim (r1 r2 : Row) (v : Nat) : Row :=
  comb (coeff v r2) (coeff v r1) r1 r2
noncomputable def getR : List Row -> Nat -> Row :=
  @List.rec Row (fun _ => Nat -> Row) (fun _ => .nil) (fun r _ ih n =>
    @Nat.casesOn (fun _ => Row) n r (fun m => ih m))
def decZig (u : Nat) : Int :=
  @Bool.casesOn (fun _ => Int) (Nat.beq (Nat.mod u 2) 0)
    (Int.negSucc (Nat.div u 2))
    (Int.ofNat (Nat.div u 2))
def decInt (code : Nat) : Int × Nat :=
  let w := Nat.mod code 524288
  @Bool.casesOn (fun _ => Int × Nat) (Nat.beq (Nat.mod w 2) 0)
    (decZig (Nat.div w 2), Nat.div code 524288)
    (decZig (Nat.mod (Nat.div w 2) 256), Nat.div code 512)
noncomputable def runSteps : Nat -> List Row -> Row -> Nat -> Bool :=
  @Nat.rec (fun _ => List Row -> Row -> Nat -> Bool)
    (fun _ acc _ => isContra acc)
    (fun _ ih pool acc code =>
      @Bool.casesOn (fun _ => Bool) (Nat.beq code 0)
        (let w := Nat.mod code 1048576
         @Bool.casesOn (fun _ => Bool) (Nat.beq (Nat.mod w 2) 0)
           (let a := Nat.mod (Nat.div w 2) 128
            let b := Nat.mod (Nat.div w 256) 128
            let v := Nat.mod (Nat.div w 32768) 32
            let r' := elim (getR pool a) (getR pool b) v
            ih (r' :: pool) r' (Nat.div code 1048576))
           (let b := Nat.mod (Nat.div w 2) 128
            let v := Nat.mod (Nat.div w 256) 32
            ih pool (elim acc (getR pool b) v) (Nat.div code 8192)))
        (isContra acc))
noncomputable def runLeaf (pool : List Row) (code : Nat) : Bool :=
  runSteps 64 pool (getR pool (Nat.mod code 128)) (Nat.div code 128)
noncomputable def runBranches (f : List Row -> Nat -> List Nat -> Option (Nat × List Nat))
    (pool : List Row) : List (List Row) -> Nat -> List Nat -> Option (Nat × List Nat) :=
  @List.rec (List Row) (fun _ => Nat -> List Nat -> Option (Nat × List Nat))
    (fun t ls => some (t, ls))
    (fun br _ ih t ls =>
      @Option.casesOn (Nat × List Nat) (fun _ => Option (Nat × List Nat))
        (f (br ++ pool) t ls) none (fun p => ih p.1 p.2))
noncomputable def runTree (disjTable : Nat -> List (List Row)) (divRow : Nat -> Int -> List (List Row)) :
    Nat -> List Row -> Nat -> List Nat -> Option (Nat × List Nat) :=
  @Nat.rec (fun _ => List Row -> Nat -> List Nat -> Option (Nat × List Nat))
    (fun _ _ _ => none)
    (fun _ ih pool t ls =>
      let w := Nat.mod t 256
      let op := Nat.mod w 4
      @Bool.casesOn (fun _ => Option (Nat × List Nat)) (Nat.beq op 0)
        (@Bool.casesOn (fun _ => Option (Nat × List Nat)) (Nat.beq op 1)
          (@Bool.casesOn (fun _ => Option (Nat × List Nat)) (Nat.beq op 2)
            (let k := Nat.mod (Nat.div w 4) 16
             let p := decInt (Nat.div t 64)
             runBranches ih pool (divRow k p.1) p.2 ls)
            (let v := Nat.mod (Nat.div w 4) 32
             let p := decInt (Nat.div t 128)
             let r1 : Row := consI 0 p.1 (.cons v true 1 .nil)
             let r2 : Row := consI 0 (Int.sub (Int.neg p.1) 1) (.cons v false 1 .nil)
             @Option.casesOn (Nat × List Nat) (fun _ => Option (Nat × List Nat))
               (ih (r1 :: pool) p.2 ls) none (fun q => ih (r2 :: pool) q.1 q.2)))
          (let did := Nat.mod (Nat.div w 4) 32
           runBranches ih pool (disjTable did) (Nat.div t 128) ls))
        (@List.casesOn Nat (fun _ => Option (Nat × List Nat)) ls none
          (fun leaf rest =>
            @Bool.casesOn (fun _ => Option (Nat × List Nat)) (runLeaf pool leaf)
              none (some (Nat.div t 4, rest)))))
section Sound
def sgnInt (neg : Bool) (m : Nat) : Int := if neg then -(m : Int) else (m : Int)
theorem evalR_cons (env : List Int) (u : Nat) (n : Bool) (m : Nat) (tl : Row) :
    evalR env (.cons u n m tl) = sgnInt n m * getI env u + evalR env tl := by
  cases n <;> rfl
theorem evalR_consI (env : List Int) (v : Nat) (x : Int) (tl : Row) :
    evalR env (consI v x tl) = x * getI env v + evalR env tl := by
  match x with
  | .ofNat 0 => change evalR env tl = 0 * getI env v + evalR env tl; simp
  | .ofNat (_ + 1) => rfl
  | .negSucc n =>
    change -((Nat.add n 1 : Nat) : Int) * getI env v + evalR env tl = _
    simp only [Int.negSucc_eq, Nat.add_eq]; push_cast; ring
theorem evalR_scaleRPos (env : List Int) (a : Nat) :
    ∀ xs : Row, evalR env (scaleRPos a xs) = (a : Int) * evalR env xs
  | .nil => by simp [scaleRPos, evalR]
  | .cons u false m tl => by
    change (Nat.mul a m : Int) * getI env u + evalR env (scaleRPos a tl) = _
    rw [evalR_scaleRPos env a tl]; simp only [evalR, Nat.mul_eq, Nat.cast_mul]; ring
  | .cons u true m tl => by
    change -(Nat.mul a m : Int) * getI env u + evalR env (scaleRPos a tl) = _
    rw [evalR_scaleRPos env a tl]; simp only [evalR, Nat.mul_eq, Nat.cast_mul]; ring
theorem evalR_scaleR (env : List Int) (a : Nat) (r : Row) :
    evalR env (scaleR a r) = (a : Int) * evalR env r := by
  unfold scaleR
  cases h : Nat.beq a 1
  . exact evalR_scaleRPos env a r
  . have ha : a = 1 := Nat.eq_of_beq_eq_true h
    subst ha; simp
theorem evalR_addTerm (env : List Int) (u : Nat) (n1 : Bool) (am : Nat) (n2 : Bool) (bm : Nat) (tl : Row) :
    evalR env (addTerm u n1 am n2 bm tl) = (sgnInt n1 am + sgnInt n2 bm) * getI env u + evalR env tl := by
  unfold addTerm sgnInt
  cases n1 <;> cases n2
  . change (Nat.add am bm : Int) * getI env u + evalR env tl = _
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_eq, Nat.cast_add]
  . dsimp only
    cases h1 : Nat.beq am bm
    . cases h2 : Nat.ble bm am
      . have hlt : am < bm := by
          by_contra hle; exact Bool.false_ne_true (h2.symm.trans (Nat.ble_eq.mpr (by omega)))
        change -(Nat.sub bm am : Int) * getI env u + evalR env tl = _
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.sub_eq]
        have hc : ((bm - am : Nat) : Int) = (bm : Int) - (am : Int) := Int.ofNat_sub (by omega)
        rw [hc]; ring
      . have hle : bm <= am := Nat.le_of_ble_eq_true h2
        change (Nat.sub am bm : Int) * getI env u + evalR env tl = _
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.sub_eq]
        have hc : ((am - bm : Nat) : Int) = (am : Int) - (bm : Int) := Int.ofNat_sub hle
        rw [hc]; ring
    . have heq : am = bm := Nat.eq_of_beq_eq_true h1
      subst heq; simp
  . dsimp only
    cases h1 : Nat.beq am bm
    . cases h2 : Nat.ble bm am
      . have hlt : am < bm := by
          by_contra hle; exact Bool.false_ne_true (h2.symm.trans (Nat.ble_eq.mpr (by omega)))
        change (Nat.sub bm am : Int) * getI env u + evalR env tl = _
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.sub_eq]
        have hc : ((bm - am : Nat) : Int) = (bm : Int) - (am : Int) := Int.ofNat_sub (by omega)
        rw [hc]; ring
      . have hle : bm <= am := Nat.le_of_ble_eq_true h2
        change -(Nat.sub am bm : Int) * getI env u + evalR env tl = _
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.sub_eq]
        have hc : ((am - bm : Nat) : Int) = (am : Int) - (bm : Int) := Int.ofNat_sub hle
        rw [hc]; ring
    . have heq : am = bm := Nat.eq_of_beq_eq_true h1
      subst heq; simp
  . change -(Nat.add am bm : Int) * getI env u + evalR env tl = _
    simp only [↓reduceIte, Nat.add_eq, Nat.cast_add]; ring
theorem evalR_comb (env : List Int) (a b : Nat) :
    ∀ xs ys : Row, evalR env (comb a b xs ys) = (a : Int) * evalR env xs + (b : Int) * evalR env ys
  | .nil, ys => by change evalR env (scaleR b ys) = _; rw [evalR_scaleR]; simp [evalR]
  | .cons u n1 m1 xs, ys => by
    induction ys with
    | nil =>
      change evalR env (scaleR a (.cons u n1 m1 xs)) = _
      rw [evalR_scaleR]; simp [evalR]
    | cons v n2 m2 ys' ihy =>
      change evalR env (@Bool.casesOn (fun _ => Row) (Nat.beq u v)
        (@Bool.casesOn (fun _ => Row) (Nat.ble u v)
          (.cons v n2 (Nat.mul b m2) (comb a b (.cons u n1 m1 xs) ys'))
          (.cons u n1 (Nat.mul a m1) (comb a b xs (.cons v n2 m2 ys'))))
        (addTerm u n1 (Nat.mul a m1) n2 (Nat.mul b m2) (comb a b xs ys'))) = _
      cases h1 : Nat.beq u v
      . cases h2 : Nat.ble u v
        . rw [evalR_cons, ihy, evalR_cons env v n2 m2 ys']
          cases n2 <;> simp only [sgnInt, Bool.false_eq_true, ↓reduceIte, Nat.mul_eq, Nat.cast_mul] <;> ring
        . rw [evalR_cons, evalR_comb env a b xs (.cons v n2 m2 ys'), evalR_cons env u n1 m1 xs]
          cases n1 <;> simp only [sgnInt, Bool.false_eq_true, ↓reduceIte, Nat.mul_eq, Nat.cast_mul] <;> ring
      . have huv : u = v := Nat.eq_of_beq_eq_true h1
        subst huv
        rw [evalR_addTerm, evalR_comb env a b xs ys', evalR_cons env u n1 m1 xs, evalR_cons env u n2 m2 ys']
        cases n1 <;> cases n2 <;> simp only [sgnInt, Bool.false_eq_true, ↓reduceIte, Nat.mul_eq, Nat.cast_mul] <;> ring
theorem elim_valid (env : List Int) (r1 r2 : Row) (v : Nat)
    (h1 : 0 <= evalR env r1) (h2 : 0 <= evalR env r2) : 0 <= evalR env (elim r1 r2 v) := by
  unfold elim; rw [evalR_comb]
  exact add_nonneg (mul_nonneg (Int.natCast_nonneg _) h1) (mul_nonneg (Int.natCast_nonneg _) h2)
theorem getR_valid (env : List Int) : ∀ (pool : List Row) (i : Nat), AllValid env pool -> 0 <= evalR env (getR pool i)
  | [], _, _ => by simp [getR, evalR]
  | r :: _, 0, ⟨hr, _⟩ => hr
  | _ :: rs, i + 1, ⟨_, hrs⟩ => getR_valid env rs i hrs
theorem allValid_append (env : List Int) : ∀ (a b : List Row), AllValid env a -> AllValid env b -> AllValid env (a ++ b)
  | [], _, _, hb => hb
  | _ :: as, b, ⟨ha, has⟩, hb => ⟨ha, allValid_append env as b has hb⟩
theorem isContra_sound (env : List Int) (h0 : getI env 0 = 1) (r : Row)
    (hr : 0 <= evalR env r) (hc : isContra r = true) : False := by
  match r with
  | .cons 0 true m .nil =>
    have hm : 1 <= m := Nat.le_of_ble_eq_true hc
    simp only [evalR, h0, mul_one, add_zero] at hr; omega
  | .nil | .cons 0 false _ _ | .cons (_ + 1) _ _ _ | .cons 0 true _ (.cons _ _ _ _) =>
    exact Bool.false_ne_true hc
theorem runSteps_sound (env : List Int) (h0 : getI env 0 = 1) :
    ∀ (n : Nat) (pool : List Row) (acc : Row) (code : Nat),
      AllValid env pool -> 0 <= evalR env acc -> runSteps n pool acc code = true -> False
  | 0, _, acc, _, _, hacc, hok => isContra_sound env h0 acc hacc hok
  | n + 1, pool, acc, code, hpool, hacc, hok => by
    change (@Bool.casesOn (fun _ => Bool) (Nat.beq code 0)
      (let w := Nat.mod code 1048576
       @Bool.casesOn (fun _ => Bool) (Nat.beq (Nat.mod w 2) 0)
         (let a := Nat.mod (Nat.div w 2) 128
          let b := Nat.mod (Nat.div w 256) 128
          let v := Nat.mod (Nat.div w 32768) 32
          let r' := elim (getR pool a) (getR pool b) v
          runSteps n (r' :: pool) r' (Nat.div code 1048576))
         (let b := Nat.mod (Nat.div w 2) 128
          let v := Nat.mod (Nat.div w 256) 32
          runSteps n pool (elim acc (getR pool b) v) (Nat.div code 8192)))
      (isContra acc)) = true at hok
    cases hz : Nat.beq code 0
    . rw [hz] at hok; dsimp only at hok
      set w := Nat.mod code 1048576
      cases ht : Nat.beq (Nat.mod w 2) 0
      . rw [ht] at hok; dsimp only at hok
        set a := Nat.mod (Nat.div w 2) 128
        set b := Nat.mod (Nat.div w 256) 128
        set v := Nat.mod (Nat.div w 32768) 32
        have hr' := elim_valid env (getR pool a) (getR pool b) v
          (getR_valid env pool a hpool) (getR_valid env pool b hpool)
        exact runSteps_sound env h0 n (elim (getR pool a) (getR pool b) v :: pool)
          (elim (getR pool a) (getR pool b) v) (Nat.div code 1048576) ⟨hr', hpool⟩ hr' hok
      . rw [ht] at hok; dsimp only at hok
        exact runSteps_sound env h0 n pool _ _ hpool
          (elim_valid env acc _ _ hacc (getR_valid env pool _ hpool)) hok
    . rw [hz] at hok; exact isContra_sound env h0 acc hacc hok
theorem runLeaf_sound (env : List Int) (h0 : getI env 0 = 1) (pool : List Row) (code : Nat)
    (hpool : AllValid env pool) (hok : runLeaf pool code = true) : False :=
  runSteps_sound env h0 64 pool _ _ hpool (getR_valid env pool _ hpool) hok
theorem runBranches_sound (env : List Int)
    (f : List Row -> Nat -> List Nat -> Option (Nat × List Nat))
    (hf : ∀ pool t ls, AllValid env pool -> (f pool t ls).isSome = true -> False)
    (pool : List Row) (hpool : AllValid env pool) :
    ∀ (brs : List (List Row)) (t : Nat) (ls : List Nat),
      (∃ br ∈ brs, AllValid env br) -> (runBranches f pool brs t ls).isSome = true -> False
  | [], _, _, ⟨_, hmem, _⟩, _ => nomatch hmem
  | br :: brs', t, ls, ⟨br0, hmem, hbr0⟩, hok => by
    change (@Option.casesOn (Nat × List Nat) (fun _ => Option (Nat × List Nat))
      (f (br ++ pool) t ls) none (fun p => runBranches f pool brs' p.1 p.2)).isSome = true at hok
    cases hm : f (br ++ pool) t ls with
    | none => rw [hm] at hok; exact Bool.false_ne_true hok
    | some p =>
      rw [hm] at hok
      rcases List.mem_cons.mp hmem with hEq | htail
      . subst hEq; exact hf (br0 ++ pool) t ls (allValid_append env br0 pool hbr0 hpool) (by rw [hm]; rfl)
      . exact runBranches_sound env f hf pool hpool brs' p.1 p.2 ⟨br0, htail, hbr0⟩ hok
theorem runTree_sound (env : List Int) (h0 : getI env 0 = 1)
    (disjTable : Nat -> List (List Row))
    (hDisj : ∀ did, ∃ br ∈ disjTable did, AllValid env br)
    (divRow : Nat -> Int -> List (List Row))
    (hDiv : ∀ k val, ∃ br ∈ divRow k val, AllValid env br) :
    ∀ (d : Nat) (pool : List Row) (t : Nat) (ls : List Nat),
      AllValid env pool -> (runTree disjTable divRow d pool t ls).isSome = true -> False
  | 0, _, _, _, _, hok => Bool.false_ne_true hok
  | d + 1, pool, t, ls, hpool, hok => by
    change (let w := Nat.mod t 256
      let op := Nat.mod w 4
      @Bool.casesOn (fun _ => Option (Nat × List Nat)) (Nat.beq op 0)
        (@Bool.casesOn (fun _ => Option (Nat × List Nat)) (Nat.beq op 1)
          (@Bool.casesOn (fun _ => Option (Nat × List Nat)) (Nat.beq op 2)
            (let k := Nat.mod (Nat.div w 4) 16
             let p := decInt (Nat.div t 64)
             runBranches (runTree disjTable divRow d) pool (divRow k p.1) p.2 ls)
            (let v := Nat.mod (Nat.div w 4) 32
             let p := decInt (Nat.div t 128)
             let r1 : Row := consI 0 p.1 (.cons v true 1 .nil)
             let r2 : Row := consI 0 (Int.sub (Int.neg p.1) 1) (.cons v false 1 .nil)
             @Option.casesOn (Nat × List Nat) (fun _ => Option (Nat × List Nat))
               (runTree disjTable divRow d (r1 :: pool) p.2 ls) none
               (fun q => runTree disjTable divRow d (r2 :: pool) q.1 q.2)))
          (let did := Nat.mod (Nat.div w 4) 32
           runBranches (runTree disjTable divRow d) pool (disjTable did) (Nat.div t 128) ls))
        (@List.casesOn Nat (fun _ => Option (Nat × List Nat)) ls none
          (fun leaf rest =>
            @Bool.casesOn (fun _ => Option (Nat × List Nat)) (runLeaf pool leaf)
              none (some (Nat.div t 4, rest))))).isSome = true at hok
    dsimp only at hok
    set w := Nat.mod t 256
    set op := Nat.mod w 4
    cases h0op : Nat.beq op 0
    . rw [h0op] at hok; dsimp only at hok
      cases h1op : Nat.beq op 1
      . rw [h1op] at hok; dsimp only at hok
        cases h2op : Nat.beq op 2
        . rw [h2op] at hok; dsimp only at hok
          exact runBranches_sound env (runTree disjTable divRow d)
            (fun p t' ls' hp ho => runTree_sound env h0 disjTable hDisj divRow hDiv d p t' ls' hp ho)
            pool hpool (divRow _ _) _ _ (hDiv _ _) hok
        . rw [h2op] at hok; dsimp only at hok
          set v := Nat.mod (Nat.div w 4) 32
          set p := decInt (Nat.div t 128)
          cases hm : runTree disjTable divRow d (consI 0 p.1 (.cons v true 1 .nil) :: pool) p.2 ls with
          | none => rw [hm] at hok; exact Bool.false_ne_true hok
          | some q =>
            rw [hm] at hok
            rcases le_or_gt (getI env v) p.1 with hle | hgt
            . apply runTree_sound env h0 disjTable hDisj divRow hDiv d
                (consI 0 p.1 (.cons v true 1 .nil) :: pool) p.2 ls
              . refine ⟨?_, hpool⟩; rw [evalR_consI]; dsimp only [evalR]; rw [h0]; omega
              . rw [hm]; rfl
            . apply runTree_sound env h0 disjTable hDisj divRow hDiv d
                (consI 0 (Int.sub (Int.neg p.1) 1) (.cons v false 1 .nil) :: pool) q.1 q.2
              . refine ⟨?_, hpool⟩
                rw [evalR_consI]; dsimp only [evalR]; rw [h0]
                have : Int.sub (Int.neg p.1) 1 = -p.1 - 1 := rfl
                rw [this]; omega
              . exact hok
      . rw [h1op] at hok; dsimp only at hok
        exact runBranches_sound env (runTree disjTable divRow d)
          (fun p t' ls' hp ho => runTree_sound env h0 disjTable hDisj divRow hDiv d p t' ls' hp ho)
          pool hpool (disjTable _) _ _ (hDisj _) hok
    . rw [h0op] at hok; dsimp only at hok
      cases ls with
      | nil => exact Bool.false_ne_true hok
      | cons leaf rest =>
        dsimp only at hok
        cases hl : runLeaf pool leaf
        . rw [hl] at hok; exact Bool.false_ne_true hok
        . exact runLeaf_sound env h0 pool leaf hpool hl
end Sound
def goalRow (d : Line53) (isZero : Bool) : Row :=
  .cons 0 true 1 (
  consI 1 (-d.k) (
  consI 2 (-d.r) (
  consI 3 (-(d.e + if isZero then 0 else d.j)) (
  consI 4 (-d.w) (
  consI 7 (-d.g) (
  consI 8 (-d.c) (
  consI 9 (-(d.b - d.n)) (
  consI 10 (-d.v) (
  consI 11 (-d.n) (
  consI 12 (-d.p) (
  consI 13 (-(d.t + 2 * d.a)) (
  consI 14 (d.r + d.w + 2 * d.a) (
  consI 15 (-d.z) (
  consI 16 (-d.l) (
  consI 17 (-d.x) (
  consI 18 (-d.s) (
  consI 19 (-d.a) .nil)))))))))))))))))
theorem goalRow_eval (d : Line53) (isZero : Bool) (k r e w a H G c b v i p T u z L xT yT M yW : Int) :
    evalR [1, k, r, e, w, a, H, G, c, b, v, i, p, T, u, z, L, xT, yT, a - a % 2, M, yW] (goalRow d isZero) =
    -(d.price k r e w a G c b v i p T u z L xT yT (if isZero then 0 else e)) - 1 := by
  unfold goalRow
  cases isZero <;> simp only [evalR, evalR_consI, getI, Line53.price, Line53.val, Bool.false_eq_true, ↓reduceIte] <;> ring
def baseUbaRows : List Row := [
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
def levRows (pLo : Int) (isEq : Bool) : List Row :=
  if isEq then [consI 0 (-pLo) (rp 6 1 r0), consI 0 (pLo) (rn 6 1 r0)] else [consI 0 (-pLo) (rp 6 1 r0)]
def noGRows : List Row := [
  rp 7 1 r0, rn 7 1 r0,
  rp 0 1 (rn 3 1 (rn 10 1 (rn 11 1 r0))),
  rp 2 1 (rn 3 1 (rn 10 2 (rn 14 2 r0))),
  rp 2 1 (rn 3 1 (rn 4 1 (rn 10 2 (rp 11 1 r0)))),
  rp 1 1 (rn 10 2 (rp 11 1 r0)),
  rp 1 1 (rp 4 1 (rp 11 1 r0)),
  rn 4 2 (rp 5 1 (rp 11 2 r0))
]
def outsideRows : List Row := [
  rn 6 1 (rp 7 1 r0),
  rp 3 1 (rn 10 1 (rn 11 1 r0)),
  rp 2 1 (rn 4 1 r0),
  rp 1 2 (rp 2 1 (rn 3 1 (rn 4 2 (rn 9 1 (rn 10 4 (rp 11 4 r0)))))),
  rp 2 1 (rn 7 1 r0),
  rp 2 1 (rn 3 1 (rn 6 1 r0)),
  rp 0 104 (rn 1 40 (rp 2 40 (rp 4 20 (rp 11 155 (rp 12 3 (rp 13 24 (rp 14 12 r0)))))))
]
def nearBaseRows : List Row := [
  rn 6 1 (rp 7 1 r0),
  rp 3 1 (rn 10 1 (rn 11 1 r0)),
  rp 1 1 (rn 2 1 (rp 4 1 r0)), rn 1 1 (rp 2 1 (rn 4 1 r0)),
  rp 2 2 (rn 4 3 (rn 10 4 (rp 11 3 r0))),
  rp 2 1 (rn 10 2 r0),
  rp 16 1 r0,
  rp 6 1 (rp 17 1 r0),
  rp 6 1 (rp 16 1 (rn 20 1 r0)),
  rp 6 2 (rp 17 1 (rn 20 1 r0))
]
def peakBaseRows : List Row := [
  rn 6 1 (rp 7 1 r0),
  rp 3 1 (rn 10 1 (rn 11 1 r0)),
  rn 0 1 (rn 2 1 (rp 4 1 r0)),
  rp 2 1 (rp 4 1 (rn 5 1 (rn 7 2 r0))), rn 2 1 (rn 4 1 (rp 5 1 (rp 7 2 r0))),
  rp 2 2 (rn 4 1 (rn 10 4 (rp 11 1 r0))),
  rp 0 2 (rp 2 4 (rn 3 2 (rn 4 5 (rp 7 4 (rp 11 5 r0))))),
  rp 2 6 (rn 3 1 (rn 5 3 (rn 7 4 (rp 11 3 r0)))),
  rp 1 2 (rn 3 1 (rn 4 1 (rp 5 1 (rn 9 2 (rn 10 4 (rp 11 4 r0)))))),
  rp 0 104 (rn 1 40 (rp 2 40 (rp 4 20 (rp 11 155 (rp 12 3 (rp 13 24 (rp 14 12 r0)))))))
]
def evenZerosRows : List Row := [
  rp 15 1 r0,rn 15 1 r0,rp 16 1 r0,rn 16 1 r0,rp 17 1 r0,rn 17 1 r0,rp 18 1 r0,rn 18 1 r0
]
def evenSmallRows : List Row := [
  rn 6 1 (rp 7 1 r0),
  rp 3 1 (rn 10 1 (rn 11 1 r0)),
  rp 2 1 (rn 4 1 (rp 11 1 r0))
]
def d_vCases : List (List Row) := [
  [rn 10 1 r0],
  [rn 0 1 (rp 10 1 r0),rp 0 1 (rn 10 1 r0),rn 0 1 (rp 5 1 r0),rp 0 1 (rn 5 1 r0),rn 0 1 (rp 2 1 r0),rn 0 4 (rp 1 2 (rn 4 1 r0)),rn 13 1 r0,rn 14 1 r0]
]
def d_vCasesZero : List (List Row) := [
  [rn 10 1 r0],
  [rn 0 1 (rp 10 1 r0),rp 0 1 (rn 10 1 r0),rn 0 1 (rp 5 1 r0),rp 0 1 (rn 5 1 r0),rn 0 2 (rp 2 1 r0),rn 0 4 (rp 1 2 (rn 4 1 r0)),rn 13 1 r0,rn 14 1 r0,
   rp 3 1 r0,rn 3 1 r0,rn 4 1 r0]
]
def d_vCasesNear : List (List Row) := [
  [rn 10 1 r0],
  [rn 0 1 (rp 10 1 r0),rp 0 1 (rn 10 1 r0),rn 0 1 (rp 5 1 r0),rp 0 1 (rn 5 1 r0),rn 0 2 (rp 2 1 r0),rn 0 4 (rp 1 2 (rn 4 1 r0)),rn 13 1 r0,rn 14 1 r0]
]
def d_uCases : List (List Row) := [
  [rn 14 1 r0],
  [rn 0 1 (rp 14 1 r0),rn 0 2 (rp 13 1 r0),rn 0 3 (rp 5 1 r0),rn 0 2 (rp 2 1 (rp 11 1 r0)),rn 0 1 (rp 1 1 (rp 11 1 r0))]
]
def d_fix : List (List Row) := [
  [rn 13 1 r0],
  [rn 0 2 (rp 13 1 r0),rn 10 1 r0,rn 1 40 (rn 3 5 (rp 4 20 (rn 5 5 (rp 12 1 (rp 13 18 (rn 14 10 r0))))))]
]
def d_cash67 : List (List Row) := [
  [rn 13 1 r0],
  [rn 0 2 (rp 13 1 r0),rp 0 28 (rn 1 40 (rn 3 5 (rp 4 20 (rn 5 5 (rn 11 48 (rp 12 1 (rp 13 4 (rn 14 10 r0))))))))]
]
def d_ucJ : List (List Row) := [
  [rn 0 2 (rp 13 1 r0),rn 1 40 (rn 3 5 (rp 4 20 (rn 5 5 (rp 12 1 (rp 13 18 (rn 14 10 r0))))))],
  [rn 13 1 r0,rn 1 1 (rn 4 2 (rp 5 1 r0))],
  [rn 13 1 r0,rn 0 1 (rp 1 1 (rp 4 2 (rn 5 1 r0))),rn 2 1 (rn 4 2 (rp 5 2 r0)),rp 0 76 (rn 1 40 (rn 3 5 (rp 4 20 (rp 5 10 (rp 10 20 (rp 11 2 (rp 12 2 r0)))))))],
  [rn 13 1 r0,rn 0 1 (rp 1 1 (rp 4 2 (rn 5 1 r0))),rn 2 1 (rn 4 2 (rp 5 2 r0)),rp 0 76 (rn 1 40 (rn 3 5 (rn 4 60 (rp 5 30 (rp 11 42 (rp 12 2 r0))))))],
  [rn 13 1 r0,rn 0 1 (rp 1 1 (rp 4 2 (rn 5 1 r0))),rn 2 1 (rn 4 2 (rp 5 2 r0)),rp 0 76 (rn 1 40 (rp 2 60 (rn 3 5 (rp 4 20 (rn 5 30 (rp 11 42 (rp 12 2 r0)))))))],
  [rn 13 1 r0,rn 0 1 (rp 1 1 (rp 4 2 (rn 5 1 r0))),rn 2 1 (rn 4 2 (rp 5 2 r0)),rp 0 46 (rn 1 40 (rn 2 40 (rn 3 5 (rn 4 100 (rp 5 80 (rp 11 42 (rp 12 2 r0)))))))],
  [rn 13 1 r0,rn 0 1 (rp 1 1 (rp 4 2 (rn 5 1 r0))),rn 2 1 (rn 4 2 (rp 5 2 r0)),rp 0 36 (rn 1 40 (rn 2 40 (rn 3 5 (rn 4 80 (rp 5 70 (rp 11 42 (rp 12 2 r0)))))))]
]
def d_neg : List (List Row) := [
  [rp 4 1 r0],
  [rn 0 1 (rn 4 1 r0),rp 1 1 (rp 4 1 (rn 10 1 r0))]
]
def d_noGPay : List (List Row) := [
  [rp 0 33 (rn 1 8 (rn 3 1 (rp 4 4 (rn 5 1 (rp 11 31 r0)))))],
  [rn 0 2 (rp 13 1 r0),rn 1 40 (rn 3 5 (rp 4 20 (rn 5 5 (rp 12 1 (rp 13 18 (rn 14 10 r0))))))],
  [rp 0 104 (rn 1 40 (rp 2 40 (rn 3 5 (rp 4 20 (rn 5 15 (rp 11 93 (rp 12 3 r0)))))))]
]
def d_bucket : List (List Row) := [
  [rp 6 1 (rn 7 1 r0),rn 6 1 (rp 7 1 r0)],
  [rp 6 2 (rn 7 1 r0),rn 6 2 (rp 7 1 r0),rp 7 1 (rn 8 1 r0),rn 7 1 (rp 8 1 r0)],
  [rp 6 3 (rn 7 1 r0),rn 6 3 (rp 7 1 r0),rn 7 2 (rp 8 3 r0)],
  [rn 6 4 (rp 7 1 r0),rn 6 4 (rp 8 1 r0)]
]
def d_ubv : List (List Row) := [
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
def d_ueM : List (List Row) := [
  [rn 0 2 (rp 13 1 r0),rn 1 40 (rn 3 5 (rp 4 20 (rn 5 5 (rp 12 1 (rp 13 18 (rn 14 10 r0))))))],
  [rp 0 1 (rn 5 1 r0)],
  [rn 13 1 r0,rn 0 2 (rp 5 1 r0),rp 0 1 (rp 2 2 (rn 3 2 (rn 4 1 (rn 5 1 (rn 10 1 (rp 11 2 r0)))))),
   rp 0 41 (rn 1 40 (rp 2 40 (rn 5 10 (rp 11 42 (rp 12 2 r0)))))],
  [rn 13 1 r0,rn 0 2 (rp 5 1 r0),rn 0 1 (rn 2 2 (rp 3 2 (rp 4 1 (rp 5 1 (rp 10 1 (rn 11 2 r0)))))),
   rp 0 21 (rn 1 40 (rp 3 40 (rp 4 20 (rp 5 10 (rp 10 20 (rp 11 2 (rp 12 2 r0)))))))]
]
def d_uBVI : List (List Row) := [
  [rn 0 2 (rp 13 1 r0)],
  [rn 0 1 (rp 11 1 r0)],
  [rp 0 1 (rn 5 1 r0)],
  [rp 3 1 r0,rn 3 1 r0],
  [rp 2 2 (rn 4 1 (rn 5 1 r0))],
  [rp 0 152 (rn 1 80 (rp 2 90 (rn 4 5 (rn 5 40 (rp 12 4 r0)))))]
]
def d_zero66 : List (List Row) := [
  [rn 0 2 (rp 13 1 r0)],
  [rn 1 1 (rn 4 2 (rp 5 1 r0))],
  [rn 3 1 r0],
  [rp 2 2 (rn 5 1 r0)]
]
def d_zero67 : List (List Row) := [
  [rn 0 2 (rp 13 1 r0)],
  [rn 1 1 (rn 4 2 (rp 5 1 r0))],
  [rp 0 76 (rn 1 40 (rn 3 50 (rp 4 20 (rp 5 10 (rp 10 20 (rp 11 2 (rp 12 2 r0)))))))],
  [rp 0 76 (rn 1 40 (rn 3 30 (rn 4 60 (rp 5 30 (rp 11 42 (rp 12 2 r0)))))),
   rp 0 76 (rn 1 40 (rp 2 20 (rn 3 30 (rn 4 20 (rp 5 10 (rp 11 42 (rp 12 2 r0)))))))],
  [rp 0 76 (rn 1 40 (rp 2 60 (rn 3 50 (rp 4 20 (rn 5 30 (rp 11 42 (rp 12 2 r0)))))))],
  [rp 0 456 (rn 1 240 (rp 2 160 (rn 3 200 (rn 4 120 (rp 5 40 (rp 11 272 (rp 12 12 r0)))))))],
  [rp 0 892 (rn 1 480 (rp 2 320 (rn 3 400 (rn 4 160 (rp 5 40 (rp 11 504 (rp 12 24 r0)))))))]
]
def d_ucM : List (List Row) := [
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
def d_zeroCost (m : Mode53) : List (List Row) :=
  match m with
  | .g => [
      [rp 1 1 (rn 2 1 (rp 4 1 r0)),rn 1 1 (rp 2 1 (rn 4 1 r0)),rp 16 1 r0,rp 17 1 r0,rp 18 1 r0],
      [rp 1 4 (rn 2 4 (rp 4 4 (rn 6 1 r0))),rn 1 4 (rp 2 4 (rn 4 4 (rp 6 1 r0))),rp 6 4 (rp 18 1 r0)],
      [rp 1 4 (rn 2 4 (rp 4 4 (rn 6 2 r0))),rn 1 4 (rp 2 4 (rn 4 4 (rp 6 2 r0))),rp 6 8 (rp 18 1 r0)],
      [rp 1 4 (rn 2 4 (rp 4 4 (rn 6 3 r0))),rp 6 12 (rp 18 1 r0)],
      [rn 1 4 (rp 2 4 (rn 4 4 (rn 6 1 r0))),rn 1 12 (rp 2 12 (rn 4 12 (rp 18 1 r0)))]
    ]
  | .f => [
      [rp 1 1 (rn 2 1 (rp 4 1 r0)),rn 1 1 (rp 2 1 (rn 4 1 r0)),rp 16 1 r0,rp 17 1 r0,rp 18 1 r0],
      [rp 1 4 (rn 2 4 (rp 4 4 (rn 6 1 r0))),rp 1 36 (rn 2 36 (rp 4 36 (rp 18 1 r0)))],
      [rn 1 4 (rp 2 4 (rn 4 4 (rn 6 1 r0))),rn 1 44 (rp 2 44 (rn 4 44 (rp 18 1 r0)))]
    ]
  | .even => [
      [rp 1 1 (rn 2 1 (rp 4 1 r0)),rn 1 1 (rp 2 1 (rn 4 1 r0))],
      [rp 1 2 (rn 2 2 (rp 4 2 (rn 6 1 r0)))],
      [rn 1 2 (rp 2 2 (rn 4 2 (rn 6 1 r0)))]
    ]
  | _ =>
    let sp := m.spec
    [
      [rp 1 1 (rn 2 1 (rp 4 1 r0)),rn 1 1 (rp 2 1 (rn 4 1 r0)),rp 16 1 r0,rp 17 1 r0,rp 18 1 r0],
      [rp 1 1 (rn 2 1 (rp 4 1 r0)),rn 1 1 (rp 2 1 (rn 4 1 r0)),rp 16 1 r0,rp 17 1 r0,rn 6 1 (rp 15 1 r0),consI 6 (-sp.zero) (rp 18 1 r0)],
      [rp 1 4 (rn 2 4 (rp 4 4 (rn 6 1 r0))),rn 1 4 (rp 2 4 (rn 4 4 (rp 6 1 r0))),consI 6 (-sp.one) (rp 18 1 r0)],
      [rp 1 4 (rn 2 4 (rp 4 4 (rn 6 1 r0))),rn 1 4 (rp 2 4 (rn 4 4 (rp 6 1 r0))),rn 6 1 (rp 15 1 r0),consI 6 (-sp.zero) (rp 18 1 r0)],
      [rp 1 4 (rn 2 4 (rp 4 4 (rn 6 2 r0))),consI 6 (-sp.low) (rp 18 1 r0)],
      [rp 1 4 (rn 2 4 (rp 4 4 (rp 6 1 r0))),rn 1 4 (rp 2 4 (rn 4 4 (rn 6 1 r0))),rp 6 1 (rp 17 1 r0),consI 6 (-sp.minus) (rp 18 1 r0)],
      [rp 1 4 (rn 2 4 (rp 4 4 (rp 6 1 r0))),rn 1 4 (rp 2 4 (rn 4 4 (rn 6 1 r0))),rn 6 1 (rp 15 1 r0),consI 6 (-sp.zero) (rp 18 1 r0)],
      [rn 1 4 (rp 2 4 (rn 4 4 (rn 6 2 r0))),consI 1 (-4*sp.penalty) (consI 2 (4*sp.penalty) (consI 4 (-4*sp.penalty) (consI 6 (-sp.low) (rp 18 1 r0))))]
    ]
def d_farCost (m : Mode53) : List (List Row) :=
  match m with
  | .g => [
      [rn 1 4 (rp 2 4 (rn 4 4 r0)),rn 1 12 (rp 2 12 (rn 4 12 (rp 6 12 (rp 18 1 r0))))],
      [rp 1 4 (rn 2 4 (rp 4 4 (rn 6 1 r0))),rn 1 4 (rp 2 4 (rn 4 4 (rp 6 1 r0))),rp 6 12 (rp 18 1 r0)],
      [rp 1 4 (rn 2 4 (rp 4 4 (rn 6 2 r0))),rn 1 4 (rp 2 4 (rn 4 4 (rp 6 4 r0))),rn 1 12 (rp 2 12 (rn 4 12 (rp 6 15 (rp 18 1 r0))))],
      [rp 1 4 (rn 2 4 (rp 4 4 (rn 6 5 r0))),rn 1 4 (rp 2 4 (rn 4 4 (rp 6 6 r0))),rp 6 4 (rp 18 1 r0)],
      [rp 1 4 (rn 2 4 (rp 4 4 (rn 6 7 r0))),rp 6 12 (rp 18 1 r0)]
    ]
  | .f => [
      [rn 1 4 (rp 2 4 (rn 4 4 (rn 6 1 r0))),rn 1 44 (rp 2 44 (rn 4 44 (rp 6 15 (rp 18 1 r0))))],
      [rp 1 4 (rn 2 4 (rp 4 4 r0)),rp 6 15 (rp 18 1 r0)]
    ]
  | _ =>
    let sp := m.spec
    [
      [rn 1 4 (rp 2 4 (rn 4 4 r0)),consI 1 (-4*sp.penalty) (consI 2 (4*sp.penalty) (consI 4 (-4*sp.penalty) (consI 6 (-sp.low) (rp 18 1 r0))))],
      [rp 1 4 (rn 2 4 (rp 4 4 r0)),rn 1 4 (rp 2 4 (rn 4 4 (rp 6 1 r0))),consI 6 (-sp.low) (rp 18 1 r0)],
      [rp 1 4 (rn 2 4 (rp 4 4 (rn 6 2 r0))),rn 1 4 (rp 2 4 (rn 4 4 (rp 6 2 r0))),rp 16 1 r0,consI 6 (-sp.low) (rp 18 1 r0)],
      [rp 1 4 (rn 2 4 (rp 4 4 (rn 6 3 r0))),consI 6 (-sp.low) (rp 18 1 r0)]
    ]
def d_farHf : List (List Row) := [
  [rp 2 1 (rn 7 2 (rp 11 1 r0))],
  [rp 2 1 (rp 4 1 (rn 5 1 (rn 7 2 r0)))]
]
def d_farHp : List (List Row) := [
  [rn 1 4 (rp 2 4 (rn 4 4 (rp 6 1 r0)))],
  [rp 1 4 (rn 2 4 (rp 4 4 (rn 6 2 r0))),rn 1 4 (rp 2 4 (rn 4 4 (rp 6 2 r0))),rp 16 1 r0],
  [rp 1 4 (rn 2 4 (rp 4 4 (rn 6 3 r0)))]
]
def d_farNeg : List (List Row) := [
  [rp 1 1 (rn 2 1 (rp 4 1 r0))],
  [rp 1 1 (rp 4 2 (rn 5 1 (rn 7 2 r0)))],
  [rp 1 2 (rn 2 1 (rp 4 2 (rn 7 2 (rp 11 1 r0))))]
]
def d_far1 : List (List Row) := [
  [rn 0 1 (rn 1 4 (rp 2 4 (rn 4 4 (rp 6 1 r0))))],
  [rn 0 1 (rp 1 4 (rn 2 4 (rp 4 4 (rn 6 1 r0))))],
  [rp 17 1 r0],
  [rn 6 2 (rp 7 1 r0)]
]
def d_nearNu : List (List Row) := [
  [rp 2 4 (rp 4 4 (rn 5 4 (rn 7 8 (rp 20 1 r0))))],
  [rp 2 2 (rn 7 4 (rp 11 2 (rp 20 1 r0)))]
]
def d_nearUca : List (List Row) := [
  [rn 6 1 (rp 7 4 (rn 20 1 r0))],
  [rn 7 4 (rp 16 1 r0),rn 7 4 (rp 20 1 r0)]
]
def d_nearStep (m : Mode53) : List (List Row) :=
  let sp := m.spec
  [
    [rp 6 1 (rn 7 1 r0),rn 6 1 (rp 7 1 r0),rp 6 1 (rn 20 1 r0),consI 6 (-sp.near1) (rp 18 1 r0)],
    [rp 6 1 (rn 7 1 r0),rn 6 1 (rp 7 1 r0),rp 6 2 (rn 20 1 r0),rn 6 2 (rp 16 1 r0),rp 17 1 r0,consI 6 (-sp.near2) (rp 18 1 r0)],
    [rp 6 1 (rn 7 1 r0),rn 6 1 (rp 7 1 r0),rp 6 3 (rn 20 1 r0),rn 6 2 (rp 16 1 r0),rn 6 1 (rp 17 1 r0),consI 6 (-sp.near3) (rp 18 1 r0)],
    [rp 6 1 (rn 7 1 r0),rn 6 1 (rp 7 1 r0),rn 6 4 (rp 16 1 r0),rn 6 3 (rp 17 1 r0),consI 6 (-sp.near4) (rp 18 1 r0)],
    [rn 6 2 (rp 7 1 r0),consI 6 (-sp.rest) (rp 18 1 (consI 20 (-sp.multi) r0))]
  ]
def d_mainBucket (m : Mode53) : List (List Row) :=
  let sp := m.spec
  let seC : Int := match m with | .g => 8 | .f => 9 | _ => 6
  [
    [rp 6 1 (rn 7 1 r0),rn 6 1 (rp 7 1 r0),rp 1 4 (rn 2 4 (rp 4 4 r0)),rn 1 4 (rp 2 4 (rn 4 4 r0)),rp 16 1 r0,rp 6 1 (rp 17 1 r0),consI 6 (-sp.main0) (rp 18 1 r0)],
    [rp 6 1 (rn 7 1 r0),rn 6 1 (rp 7 1 r0),rp 1 4 (rn 2 4 (rp 4 4 (rn 6 1 r0))),rn 1 4 (rp 2 4 (rn 4 4 (rp 6 1 r0))),rp 17 1 r0,consI 6 (-sp.main1) (rp 18 1 r0)],
    [rp 6 1 (rn 7 1 r0),rn 6 1 (rp 7 1 r0),rp 1 4 (rn 2 4 (rp 4 4 (rn 6 2 r0))),rn 1 4 (rp 2 4 (rn 4 4 (rp 6 2 r0))),rp 16 1 r0,consI 6 (-sp.main2) (rp 18 1 r0)],
    [rp 6 1 (rn 7 1 r0),rn 6 1 (rp 7 1 r0),rp 1 4 (rn 2 4 (rp 4 4 (rn 6 3 r0))),rn 1 4 (rp 2 4 (rn 4 4 (rp 6 3 r0))),consI 6 (-sp.main3) (rp 18 1 r0)],
    [rp 6 1 (rn 7 1 r0),rn 6 1 (rp 7 1 r0),rp 1 4 (rn 2 4 (rp 4 4 (rn 6 4 r0))),rn 1 4 (rp 2 4 (rn 4 4 (rp 6 4 r0))),rp 16 1 r0,rp 6 1 (rp 17 1 r0),consI 6 (-sp.main4) (rp 18 1 r0)],
    [rp 6 1 (rn 7 1 r0),rn 6 1 (rp 7 1 r0),rp 1 4 (rn 2 4 (rp 4 4 (rn 6 5 r0))),rn 1 4 (rp 2 4 (rn 4 4 (rp 6 5 r0))),rp 17 1 r0,consI 6 (-sp.main5) (rp 18 1 r0)],
    [rp 6 1 (rn 7 1 r0),rn 6 1 (rp 7 1 r0),rp 1 4 (rn 2 4 (rp 4 4 (rn 6 6 r0))),rn 1 4 (rp 2 4 (rn 4 4 (rp 6 6 r0))),rp 16 1 r0,consI 6 (-sp.main6) (rp 18 1 r0)],
    [rp 6 1 (rn 7 1 r0),rn 6 1 (rp 7 1 r0),rp 1 4 (rn 2 4 (rp 4 4 (rn 6 7 r0))),rn 1 4 (rp 2 4 (rn 4 4 (rp 6 7 r0))),consI 6 (-sp.main7) (rp 18 1 r0),consI 6 (seC) (rp 18 1 r0)],
    [rp 6 1 (rn 7 1 r0),rn 6 1 (rp 7 1 r0),rp 1 4 (rn 2 4 (rp 4 4 (rn 6 8 r0))),consI 6 (-sp.main7) (rp 18 1 r0)],
    [rp 6 2 (rn 7 1 r0),rn 6 2 (rp 7 1 r0),rp 7 1 (rn 8 1 r0),rn 7 1 (rp 8 1 r0),consI 6 (-sp.rest) (rp 18 1 r0)],
    [rp 6 3 (rn 7 1 r0),rn 6 3 (rp 7 1 r0),rn 7 2 (rp 8 3 r0),consI 6 (-sp.rest) (rp 18 1 r0)],
    [rn 6 4 (rp 7 1 r0),rn 6 4 (rp 8 1 r0),consI 6 (-sp.rest) (rp 18 1 r0)]
  ]
def d_hb2 : List (List Row) := [
  [rn 0 1 (rp 6 2 (rn 7 1 r0))],
  [rn 0 1 (rn 6 2 (rp 7 1 r0))],
  [rn 1 4 (rp 2 4 (rn 4 4 (rp 6 9 r0)))],
  [rp 1 4 (rn 2 4 (rp 4 4 (rn 6 10 r0))),rn 1 4 (rp 2 4 (rn 4 4 (rp 6 10 r0))),rp 16 1 r0],
  [rp 1 4 (rn 2 4 (rp 4 4 (rn 6 11 r0)))]
]
def d_hb3 : List (List Row) := [
  [rn 0 1 (rp 6 3 (rn 7 1 r0))],
  [rn 0 1 (rn 6 3 (rp 7 1 r0))],
  [rn 1 4 (rp 2 4 (rn 4 4 (rp 6 15 r0)))],
  [rp 1 4 (rn 2 4 (rp 4 4 (rn 6 16 r0))),rn 1 4 (rp 2 4 (rn 4 4 (rp 6 16 r0))),rp 16 1 r0,rp 6 1 (rp 17 1 r0)],
  [rp 1 4 (rn 2 4 (rp 4 4 (rn 6 17 r0)))]
]
def d_ufO : List (List Row) := [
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
def d_high72 : List (List Row) := [
  [rn 0 2 (rp 13 1 r0),rn 1 40 (rn 3 5 (rp 4 20 (rn 5 5 (rp 12 1 (rp 13 18 (rn 14 10 r0))))))],
  [rn 0 1 (rp 5 1 r0),rp 0 1 (rn 5 1 r0)],
  [rn 13 1 r0,rp 0 1 (rp 2 2 (rn 3 2 (rn 4 1 (rn 5 1 (rn 10 1 (rp 11 2 r0)))))),rp 0 41 (rn 1 40 (rp 2 40 (rn 5 10 (rp 11 42 (rp 12 2 r0)))))],
  [rn 13 1 r0,rn 0 1 (rn 2 2 (rp 3 2 (rp 4 1 (rp 5 1 (rp 10 1 (rn 11 2 r0)))))),rp 0 21 (rn 1 40 (rp 3 40 (rp 4 20 (rp 5 10 (rp 10 20 (rp 11 2 (rp 12 2 r0)))))))]
]
def d_u7H : List (List Row) := [
  [rn 1 4 (rp 2 4 (rn 4 4 (rp 6 4 r0)))],
  [rp 1 4 (rn 2 4 (rp 4 4 (rn 6 6 r0))),rn 1 4 (rp 2 4 (rn 4 4 (rp 6 6 r0)))],
  [rp 1 4 (rn 2 4 (rp 4 4 (rn 6 8 r0)))]
]
def divRowCommon (hbMul : Int) (hasHighEq hasStep66 : Bool) (k : Nat) (val : Int) : List (List Row) :=
  match k with
  | 0 => [[consI 0 (2*val) (rn 2 1 (rp 3 1 r0))], [consI 0 (-2*(val+1)) (rp 2 1 (rn 3 1 r0))]]
  | 1 => [[consI 0 (4*val) (rn 13 1 (rp 14 2 r0))], [consI 0 (-4*(val+1)) (rp 13 1 (rn 14 2 r0))]]
  | 2 => [[consI 0 (16*val) (rn 6 1 r0)], [consI 0 (-16*(val+1)) (rp 6 1 r0)]]
  | 3 => [[consI 0 (2*val) (rn 19 1 r0)], [consI 0 (-2*(val+1)) (rp 19 1 r0)]]
  | 4 =>
    if isZeroI hbMul then [[]] else
    [[consI 1 (-hbMul) (consI 2 (hbMul) (consI 4 (-hbMul) (consI 6 (val) r0)))],
     [consI 1 (hbMul) (consI 2 (-hbMul) (consI 4 (hbMul) (consI 6 (-(val+1)) r0)))]]
  | 5 =>
    if hasStep66 then
      [[rp 2 4 (rn 4 5 (rp 7 4 (rp 11 7 (rp 13 2 r0))))],
       [consI 0 (4*val) (rn 5 1 r0)],
       [consI 0 (-(4*val+4)) (rp 5 1 r0)]]
    else [[]]
  | 6 =>
    if isZeroI hbMul then [[]] else
    [[consI 0 (4*val) (rn 1 1 (rp 2 1 (rn 4 1 r0)))], [consI 0 (-4*(val+1)) (rp 1 1 (rn 2 1 (rp 4 1 r0)))]]
  | 7 =>
    if isZeroI hbMul then [[]] else
    [[consI 0 (2*val) (rn 1 1 (rp 3 1 (rn 4 1 r0)))], [consI 0 (-2*(val+1)) (rp 1 1 (rn 3 1 (rp 4 1 r0)))]]
  | 8 => [[consI 0 (2*val) (rn 2 1 (rp 3 1 (rp 7 1 r0)))], [consI 0 (-2*(val+1)) (rp 2 1 (rn 3 1 (rn 7 1 r0)))]]
  | 9 => [[consI 0 (2*val) (rn 2 3 (rp 3 1 (rp 7 2 r0)))], [consI 0 (-2*(val+1)) (rp 2 3 (rn 3 1 (rn 7 2 r0)))]]
  | 10 =>
    if hasHighEq then
      [[consI 0 (4*val) (rp 2 1 (rn 3 2 (rn 4 1 (rp 5 1 r0))))], [consI 0 (-4*(val+1)) (rn 2 1 (rp 3 2 (rp 4 1 (rn 5 1 r0))))]]
    else [[]]
  | 11 =>
    if hasHighEq && !isZeroI hbMul then
      [[consI 0 (4*val) (rn 1 1 (rn 3 2 (rn 5 1 r0)))], [consI 0 (-4*(val+1)) (rp 1 1 (rp 3 2 (rp 5 1 r0)))]]
    else [[]]
  | 12 =>
    if hasHighEq then
      [[consI 0 (2*val) (rp 2 2 (rn 3 3 (rn 4 1 (rp 5 1 r0))))], [consI 0 (-2*(val+1)) (rn 2 2 (rp 3 3 (rp 4 1 (rn 5 1 r0))))]]
    else [[]]
  | 13 => [[consI 0 (16*val) (rn 7 1 r0)], [consI 0 (-16*(val+1)) (rp 7 1 r0)]]
  | _ => [[]]
def disjZero (m : Mode53) (did : Nat) : List (List Row) :=
  match did with
  | 0 => d_vCasesZero
  | 1 => d_uCases
  | 2 => d_fix
  | 3 => d_cash67
  | 4 => d_ucJ
  | 5 => d_neg
  | 6 => d_noGPay
  | 7 => d_zero66
  | 8 => d_zero67
  | 9 => d_ucM
  | 10 => d_zeroCost m
  | 11 => d_ufO
    | _ => [[]]
def disjFar (m : Mode53) (did : Nat) : List (List Row) :=
  match did with
  | 0 => d_vCases
  | 1 => d_uCases
  | 2 => d_fix
  | 3 => d_cash67
  | 4 => d_bucket
  | 5 => d_farHf
  | 6 => d_farHp
  | 7 => d_farCost m
  | 8 => match m with | .g | .f => d_farNeg | _ => [[]]
  | 9 => match m with | .g => d_far1 | _ => [[]]
  | _ => [[]]
def disjNear (m : Mode53) (did : Nat) : List (List Row) :=
  match did with
  | 0 => d_vCasesNear
  | 1 => d_uCases
  | 2 => d_fix
  | 3 => d_cash67
  | 4 => d_bucket
  | 5 => d_nearNu
  | 6 => d_nearUca
  | 7 => d_nearStep m
  | _ => [[]]
def disjMain (m : Mode53) (did : Nat) : List (List Row) :=
  match did with
  | 0 => d_vCases
  | 1 => d_uCases
  | 2 => d_fix
  | 3 => d_cash67
  | 4 => d_bucket
  | 5 => d_ubv
  | 6 => d_ueM
  | 7 => d_uBVI
  | 8 => d_mainBucket m
  | 9 => d_hb2
  | 10 => d_hb3
  | 11 => d_high72
  | _ => [[]]
def disjEvenZero (did : Nat) : List (List Row) :=
  if Nat.beq did 12 then d_u7H else disjZero .even did
def disjEvenSmall (did : Nat) : List (List Row) :=
  match did with
  | 0 => d_vCases
  | 1 => d_uCases
  | 2 => d_fix
  | 3 => d_cash67
  | 4 => d_bucket
  | 5 => d_u7H
  | _ => [[]]
def disjEvenMain (did : Nat) : List (List Row) :=
  match did with
  | 0 => d_vCases
  | 1 => d_uCases
  | 2 => d_fix
  | 3 => d_cash67
  | 4 => d_bucket
  | 5 => d_ubv
  | 6 => d_ueM
  | 7 => d_uBVI
  | 8 => d_high72
  | 9 => d_u7H
  | _ => [[]]
noncomputable def checkRules53 (m : Mode53) (pLo : Int) (isEq : Bool) (d : Line53)
    (tz : Nat) (lz : List Nat) (tf : Nat) (lf : List Nat)
    (tn : Nat) (ln : List Nat) (tm : Nat) (lm : List Nat) : Bool :=
  let lv := levRows pLo isEq
  let pZ := goalRow d true :: (noGRows ++ lv ++ baseUbaRows)
  let pF := goalRow d false :: (outsideRows ++ lv ++ baseUbaRows)
  let pN := goalRow d false :: (nearBaseRows ++ lv ++ baseUbaRows)
  let pM := goalRow d false :: (peakBaseRows ++ lv ++ baseUbaRows)
  (runTree (disjZero m) (divRowCommon 4 false false) 48 pZ tz lz).isSome &&
  (runTree (disjFar m) (divRowCommon 4 false false) 48 pF tf lf).isSome &&
  (runTree (disjNear m) (divRowCommon 0 false false) 48 pN tn ln).isSome &&
  (runTree (disjMain m) (divRowCommon 4 true false) 48 pM tm lm).isSome
noncomputable def checkEvenRules53 (pLo : Int) (isEq : Bool) (d : Line53)
    (tz : Nat) (lz : List Nat) (ts : Nat) (ls : List Nat) (tm : Nat) (lm : List Nat) : Bool :=
  let lv := levRows pLo isEq
  let pZ := goalRow d true :: (evenZerosRows ++ noGRows ++ lv ++ baseUbaRows)
  let pS := goalRow d false :: (evenZerosRows ++ evenSmallRows ++ lv ++ baseUbaRows)
  let pM := goalRow d false :: (evenZerosRows ++ peakBaseRows ++ lv ++ baseUbaRows)
  (runTree disjEvenZero (divRowCommon 2 false false) 48 pZ tz lz).isSome &&
  (runTree disjEvenSmall (divRowCommon 2 false false) 48 pS ts ls).isSome &&
  (runTree disjEvenMain (divRowCommon 2 true true) 48 pM tm lm).isSome
section Bridge
private theorem m0 {α : Type} {a : α} {l : List α} : a ∈ a :: l := .head _
private theorem mt {α : Type} {a b : α} {l : List α} (h : a ∈ l) : a ∈ b :: l := .tail _ h
private theorem baseUba_ok {k r e w a H G c b v i p T u z L xT yT M yW : Int}
    (h : uba k r e w a H G c b v i p T u z L xT) :
    AllValid [1, k, r, e, w, a, H, G, c, b, v, i, p, T, u, z, L, xT, yT, a - a % 2, M, yW] baseUbaRows := by
  obtain ⟨⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13⟩,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,h26,h27,h28,h29,h30,h31,h32,h33⟩ := h.udq
  have h34 := h.oddLimit; have h35 := h.q.hH
  dsimp only [baseUbaRows, AllValid, evalR, getI]
  exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,
         by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,
         by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,
         by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,
         by omega,by omega,by omega,by omega,trivial⟩
private theorem lev_ok {k r e w a H G c b v i p T u z L xT yT M yW pLo P : Int} {isEq : Bool}
    (hlev : ubJ P H) (hp : if isEq then P = pLo /\ P ≠ 2048 else pLo <= P) :
    AllValid [1, k, r, e, w, a, H, G, c, b, v, i, p, T, u, z, L, xT, yT, a - a % 2, M, yW] (levRows pLo isEq) := by
  unfold levRows ubJ at *
  cases isEq
  . simp only [Bool.false_eq_true, ↓reduceIte, AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat] at *
    split at hlev <;> exact ⟨by omega, trivial⟩
  . simp only [↓reduceIte, AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat] at *
    rw [if_neg hp.2] at hlev
    exact ⟨by omega, by omega, trivial⟩
private theorem divCommon_ok {k r e w a H G c b v i p T u z L xT yT M yW hbMul : Int} {hasHighEq hasStep66 : Bool}
    (h : uba k r e w a H G c b v i p T u z L xT)
    (hhb : hbMul = 0 \/ ((hbMul = 4 \/ hbMul = 2) /\ H ∣ hbMul * (k - r + w)))
    (hheq : hasHighEq = true -> w = 2 * G + a - r)
    (hs66 : hasStep66 = true -> ∀ val : Int, 5*w <= 4*G+4*r+7*i+2*T \/ a <= 4*val \/ 4*val+4 <= a) :
    ∀ (dk : Nat) (val : Int),
      ∃ br ∈ divRowCommon hbMul hasHighEq hasStep66 dk val,
        AllValid [1, k, r, e, w, a, H, G, c, b, v, i, p, T, u, z, L, xT, yT, a - a % 2, M, yW] br
  | 0, val => by
    rcases h.byR74 val with hL | hR
    . exact ⟨_, m0, by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega, trivial⟩⟩
    . exact ⟨_, mt m0, by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega, trivial⟩⟩
  | 1, val => by
    rcases h.byT74 val with hL | hR
    . exact ⟨_, m0, by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega, trivial⟩⟩
    . exact ⟨_, mt m0, by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega, trivial⟩⟩
  | 2, val => by
    rcases h.byH74 val with hL | hR
    . exact ⟨_, m0, by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega, trivial⟩⟩
    . exact ⟨_, mt m0, by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega, trivial⟩⟩
  | 3, val => by
    rcases byA74 a val with hL | hR
    . exact ⟨_, m0, by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega, trivial⟩⟩
    . exact ⟨_, mt m0, by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega, trivial⟩⟩
  | 4, val => by
    simp only [divRowCommon]
    by_cases hz : isZeroI hbMul = true
    . rw [if_pos hz]; exact ⟨[], m0, trivial⟩
    . rw [if_neg hz]
      have hnz : hbMul ≠ 0 := by intro h0; subst h0; exact hz rfl
      have hdiv : H ∣ hbMul * (k - r + w) := (hhb.resolve_left hnz).2
      have hH : 0 < H := by have := h.q.hH; omega
      rcases ubV hdiv hH val with hL | hR
      . exact ⟨_, m0, by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by linarith only [hL], trivial⟩⟩
      . exact ⟨_, mt m0, by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by linarith only [hR], trivial⟩⟩
  | 5, val => by
    simp only [divRowCommon]
    by_cases hs : hasStep66 = true
    . rw [if_pos hs]
      rcases hs66 hs val with hA | hB | hC
      . exact ⟨_, m0, by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega, trivial⟩⟩
      . exact ⟨_, mt m0, by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega, trivial⟩⟩
      . exact ⟨_, mt (mt m0), by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega, trivial⟩⟩
    . rw [if_neg hs]; exact ⟨[], m0, trivial⟩
  | 6, val => by
    simp only [divRowCommon]
    by_cases hz : isZeroI hbMul = true
    . rw [if_pos hz]; exact ⟨[], m0, trivial⟩
    . rw [if_neg hz]
      have hnz : hbMul ≠ 0 := by intro h0; subst h0; exact hz rfl
      obtain ⟨hm, hdiv⟩ := hhb.resolve_left hnz
      have h4krw : (4 : Int) ∣ k - r + w := by
        obtain ⟨q, hq⟩ := dvd_trans h.hd hdiv
        rcases hm with rfl | rfl
        . exact ⟨q, by omega⟩
        . exact ⟨2 * q, by omega⟩
      rcases ubV h4krw (by decide) val with hL | hR
      . exact ⟨_, m0, by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega, trivial⟩⟩
      . exact ⟨_, mt m0, by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega, trivial⟩⟩
  | 7, val => by
    simp only [divRowCommon]
    by_cases hz : isZeroI hbMul = true
    . rw [if_pos hz]; exact ⟨[], m0, trivial⟩
    . rw [if_neg hz]
      have hnz : hbMul ≠ 0 := by intro h0; subst h0; exact hz rfl
      obtain ⟨hm, hdiv⟩ := hhb.resolve_left hnz
      have h4krw : (4 : Int) ∣ k - r + w := by
        obtain ⟨q, hq⟩ := dvd_trans h.hd hdiv
        rcases hm with rfl | rfl
        . exact ⟨q, by omega⟩
        . exact ⟨2 * q, by omega⟩
      have hhp := h.q.hp
      have hd : (2 : Int) ∣ k + w - e := by omega
      rcases ubV hd (by decide) val with hL | hR
      . exact ⟨_, m0, by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega, trivial⟩⟩
      . exact ⟨_, mt m0, by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega, trivial⟩⟩
  | 8, val => by
    have h16G : (16 : Int) ∣ G := dvd_trans h.hd h.hg
    have hhp := h.q.hp
    have hd : (2 : Int) ∣ r - G - e := by omega
    rcases ubV hd (by decide) val with hL | hR
    . exact ⟨_, m0, by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega, trivial⟩⟩
    . exact ⟨_, mt m0, by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega, trivial⟩⟩
  | 9, val => by
    have h16G : (16 : Int) ∣ G := dvd_trans h.hd h.hg
    have hhp := h.q.hp
    have hd : (2 : Int) ∣ 3 * r - 2 * G - e := by omega
    rcases ubV hd (by decide) val with hL | hR
    . exact ⟨_, m0, by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega, trivial⟩⟩
    . exact ⟨_, mt m0, by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega, trivial⟩⟩
  | 10, val => by
    simp only [divRowCommon]
    by_cases hq : hasHighEq = true
    . rw [if_pos hq]
      have h16G : (16 : Int) ∣ G := dvd_trans h.hd h.hg
      have hhp := h.q.hp
      have heq := hheq hq
      have hd : (4 : Int) ∣ w - r - a + 2 * e := by omega
      rcases ubV hd (by decide) val with hL | hR
      . exact ⟨_, m0, by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega, trivial⟩⟩
      . exact ⟨_, mt m0, by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega, trivial⟩⟩
    . rw [if_neg hq]; exact ⟨[], m0, trivial⟩
  | 11, val => by
    simp only [divRowCommon]
    by_cases hq : (hasHighEq && !isZeroI hbMul) = true
    . rw [if_pos hq]
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hq
      have hnz : hbMul ≠ 0 := by intro h0; subst h0; exact Bool.false_ne_true hq.2.symm
      obtain ⟨hm, hdiv⟩ := hhb.resolve_left hnz
      have h4krw : (4 : Int) ∣ k - r + w := by
        obtain ⟨q, hq'⟩ := dvd_trans h.hd hdiv
        rcases hm with rfl | rfl
        . exact ⟨q, by omega⟩
        . exact ⟨2 * q, by omega⟩
      have h16G : (16 : Int) ∣ G := dvd_trans h.hd h.hg
      have hhp := h.q.hp
      have heq := hheq hq.1
      have hd : (4 : Int) ∣ k + a + 2 * e := by omega
      rcases ubV hd (by decide) val with hL | hR
      . exact ⟨_, m0, by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega, trivial⟩⟩
      . exact ⟨_, mt m0, by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega, trivial⟩⟩
    . rw [if_neg hq]; exact ⟨[], m0, trivial⟩
  | 12, val => by
    simp only [divRowCommon]
    by_cases hq : hasHighEq = true
    . rw [if_pos hq]
      have h16G : (16 : Int) ∣ G := dvd_trans h.hd h.hg
      have hhp := h.q.hp
      have heq := hheq hq
      have hd : (2 : Int) ∣ w - 2 * r - a + 3 * e := by omega
      rcases ubV hd (by decide) val with hL | hR
      . exact ⟨_, m0, by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega, trivial⟩⟩
      . exact ⟨_, mt m0, by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega, trivial⟩⟩
    . rw [if_neg hq]; exact ⟨[], m0, trivial⟩
  | 13, val => by
    have h16G : (16 : Int) ∣ G := dvd_trans h.hd h.hg
    rcases ubV h16G (by decide) val with hL | hR
    . exact ⟨_, m0, by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega, trivial⟩⟩
    . exact ⟨_, mt m0, by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega, trivial⟩⟩
  | _ + 14, _ => ⟨[], m0, trivial⟩
private theorem d_ufO_ok {k r e w a H c b v i p T u z L xT yT M yW : Int}
    (h : uba k r e w a H 0 c b v i p T u z L xT) :
    ∃ br ∈ d_ufO, AllValid [1, k, r, e, w, a, H, 0, c, b, v, i, p, T, u, z, L, xT, yT, a - a % 2, M, yW] br := by
  by_cases ha : a <= 1
  . rcases h.zero67 with h1 | h2 | h3 | ⟨h4a,h4b⟩ | h5 | h6 | h7
    . exact ⟨_, m0, by simp only [AllValid, evalR, getI]; exact ⟨by omega, trivial⟩⟩
    . exact ⟨_, mt m0, by simp only [AllValid, evalR, getI]; exact ⟨by omega, trivial⟩⟩
    . exact ⟨_, mt (mt m0), by simp only [AllValid, evalR, getI]; exact ⟨by omega, by omega, trivial⟩⟩
    . exact ⟨_, mt (mt (mt (mt m0))), by simp only [AllValid, evalR, getI]; exact ⟨by omega, by omega, by omega, trivial⟩⟩
    . exact ⟨_, mt (mt (mt (mt (mt (mt m0))))), by simp only [AllValid, evalR, getI]; exact ⟨by omega, by omega, trivial⟩⟩
    . exact ⟨_, mt (mt (mt (mt (mt (mt (mt (mt m0))))))), by simp only [AllValid, evalR, getI]; exact ⟨by omega, by omega, trivial⟩⟩
    . exact ⟨_, mt (mt (mt (mt (mt (mt (mt (mt (mt (mt m0))))))))), by simp only [AllValid, evalR, getI]; exact ⟨by omega, by omega, trivial⟩⟩
  . rcases h.ucM with h1 | h2 | h3 | h4 | ⟨h5a,h5b⟩ | h6 | h7 | h8
    . exact ⟨_, m0, by simp only [AllValid, evalR, getI]; exact ⟨by omega, trivial⟩⟩
    . exact ⟨_, mt m0, by simp only [AllValid, evalR, getI]; exact ⟨by omega, trivial⟩⟩
    . exact absurd h3 ha
    . exact ⟨_, mt (mt (mt m0)), by simp only [AllValid, evalR, getI]; exact ⟨by omega, by omega, trivial⟩⟩
    . exact ⟨_, mt (mt (mt (mt (mt m0)))), by simp only [AllValid, evalR, getI]; exact ⟨by omega, by omega, by omega, trivial⟩⟩
    . exact ⟨_, mt (mt (mt (mt (mt (mt (mt m0)))))), by simp only [AllValid, evalR, getI]; exact ⟨by omega, by omega, trivial⟩⟩
    . exact ⟨_, mt (mt (mt (mt (mt (mt (mt (mt (mt m0)))))))), by simp only [AllValid, evalR, getI]; exact ⟨by omega, by omega, trivial⟩⟩
    . exact ⟨_, mt (mt (mt (mt (mt (mt (mt (mt (mt (mt (mt m0)))))))))), by simp only [AllValid, evalR, getI]; exact ⟨by omega, by omega, trivial⟩⟩
private theorem d_high72_ok {k r e w a H G c b v i p T u z L xT yT M yW : Int}
    (h : uba k r e w a H G c b v i p T u z L xT) (q : High53 k r e w a H G b v i) :
    ∃ br ∈ d_high72, AllValid [1, k, r, e, w, a, H, G, c, b, v, i, p, T, u, z, L, xT, yT, a - a % 2, M, yW] br := by
  rcases h.high72 q with ⟨a1,a2⟩ | a1 | ⟨a1,a2,a3⟩ | ⟨a1,a2,a3⟩
  . exact ⟨_, m0, by simp only [AllValid, evalR, getI]; exact ⟨by omega, by omega, trivial⟩⟩
  . exact ⟨_, mt m0, by simp only [AllValid, evalR, getI]; exact ⟨by omega, by omega, trivial⟩⟩
  . exact ⟨_, mt (mt m0), by simp only [AllValid, evalR, getI]; exact ⟨by omega, by omega, by omega, trivial⟩⟩
  . exact ⟨_, mt (mt (mt m0)), by simp only [AllValid, evalR, getI]; exact ⟨by omega, by omega, by omega, trivial⟩⟩
private theorem d_u7H_ok {k r e w a H G c b v i p T u z L xT yT M yW : Int}
    (h : uba k r e w a H G c b v i p T u z L xT) (hb0 : H ∣ 2 * (k - r + w)) :
    ∃ br ∈ d_u7H, AllValid [1, k, r, e, w, a, H, G, c, b, v, i, p, T, u, z, L, xT, yT, a - a % 2, M, yW] br := by
  rcases u7H h.q.hH hb0 with h1 | h2 | h3
  . exact ⟨_, m0, by simp only [AllValid, evalR, getI]; exact ⟨by omega, trivial⟩⟩
  . exact ⟨_, mt m0, by simp only [AllValid, evalR, getI]; exact ⟨by omega, by omega, trivial⟩⟩
  . exact ⟨_, mt (mt m0), by simp only [AllValid, evalR, getI]; exact ⟨by omega, trivial⟩⟩
private theorem d_vCases_ok {k r e w a H G c b v i p T u z L xT yT M yW : Int}
    (h : uba k r e w a H G c b v i p T u z L xT) :
    ∃ br ∈ d_vCases, AllValid [1, k, r, e, w, a, H, G, c, b, v, i, p, T, u, z, L, xT, yT, a - a % 2, M, yW] br := by
  rcases h.vCases with h0 | ⟨h1,h2,h3,h4,h5,h6⟩
  . exact ⟨_, m0, by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega, trivial⟩⟩
  . exact ⟨_, mt m0, by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,trivial⟩⟩
private theorem d_uCases_ok {k r e w a H G c b v i p T u z L xT yT M yW : Int}
    (h : uba k r e w a H G c b v i p T u z L xT) :
    ∃ br ∈ d_uCases, AllValid [1, k, r, e, w, a, H, G, c, b, v, i, p, T, u, z, L, xT, yT, a - a % 2, M, yW] br := by
  rcases h.uCases with h0 | ⟨h1,h2,h3,h4,h5⟩
  . exact ⟨_, m0, by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega, trivial⟩⟩
  . exact ⟨_, mt m0, by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,by omega,by omega,by omega,by omega,trivial⟩⟩
private theorem d_fix_ok {k r e w a H G c b v i p T u z L xT yT M yW : Int}
    (h : uba k r e w a H G c b v i p T u z L xT) :
    ∃ br ∈ d_fix, AllValid [1, k, r, e, w, a, H, G, c, b, v, i, p, T, u, z, L, xT, yT, a - a % 2, M, yW] br := by
  rcases h.fix with h0 | ⟨h1,h2,h3⟩
  . exact ⟨_, m0, by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega, trivial⟩⟩
  . exact ⟨_, mt m0, by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,by omega,by omega,trivial⟩⟩
private theorem d_cash67_ok {k r e w a H G c b v i p T u z L xT yT M yW : Int}
    (h : uba k r e w a H G c b v i p T u z L xT) :
    ∃ br ∈ d_cash67, AllValid [1, k, r, e, w, a, H, G, c, b, v, i, p, T, u, z, L, xT, yT, a - a % 2, M, yW] br := by
  rcases h.cash67 with h0 | ⟨h1,h2⟩
  . exact ⟨_, m0, by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega, trivial⟩⟩
  . exact ⟨_, mt m0, by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,by omega,trivial⟩⟩
private theorem d_bucket_ok {k r e w a H G c b v i p T u z L xT yT M yW : Int}
    (h : uba k r e w a H G c b v i p T u z L xT) (hg : H <= G) :
    ∃ br ∈ d_bucket, AllValid [1, k, r, e, w, a, H, G, c, b, v, i, p, T, u, z, L, xT, yT, a - a % 2, M, yW] br := by
  rcases h.bucket hg with h1 | ⟨h2a,h2b⟩ | ⟨h3a,h3b⟩ | ⟨h4a,h4b⟩
  . exact ⟨_, m0, by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,by omega,trivial⟩⟩
  . exact ⟨_, mt m0, by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,by omega,by omega,by omega,trivial⟩⟩
  . exact ⟨_, mt (mt m0), by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,by omega,by omega,trivial⟩⟩
  . exact ⟨_, mt (mt (mt m0)), by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,by omega,trivial⟩⟩
private theorem d_ubv_ok {k r e w a H G c b v i p T u z L xT yT M yW : Int}
    (h : uba k r e w a H G c b v i p T u z L xT) (q : High53 k r e w a H G b v i) :
    ∃ br ∈ d_ubv, AllValid [1, k, r, e, w, a, H, G, c, b, v, i, p, T, u, z, L, xT, yT, a - a % 2, M, yW] br := by
  rcases h.ubv q with ⟨a1,a2⟩ | ⟨a1,a2,a3,a4⟩ | ⟨a1,a2,a3,a4⟩ | ⟨a1,a2,a3,a4,a5⟩ | ⟨a1,a2,a3,a4,a5⟩
  . exact ⟨_, m0, by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,by omega,trivial⟩⟩
  . exact ⟨_, mt m0, by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,by omega,by omega,by omega,trivial⟩⟩
  . exact ⟨_, mt (mt m0), by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,by omega,by omega,by omega,trivial⟩⟩
  . exact ⟨_, mt (mt (mt m0)), by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,by omega,by omega,by omega,by omega,trivial⟩⟩
  . exact ⟨_, mt (mt (mt (mt m0))), by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,by omega,by omega,by omega,by omega,trivial⟩⟩
private theorem d_ueM_ok {k r e w a H G c b v i p T u z L xT yT M yW : Int}
    (h : uba k r e w a H G c b v i p T u z L xT) (q : High53 k r e w a H G b v i) :
    ∃ br ∈ d_ueM, AllValid [1, k, r, e, w, a, H, G, c, b, v, i, p, T, u, z, L, xT, yT, a - a % 2, M, yW] br := by
  rcases h.ueM q with ⟨a1,a2⟩ | a1 | ⟨a1,a2,a3,a4⟩ | ⟨a1,a2,a3,a4⟩
  . exact ⟨_, m0, by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,by omega,trivial⟩⟩
  . exact ⟨_, mt m0, by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,trivial⟩⟩
  . exact ⟨_, mt (mt m0), by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,by omega,by omega,by omega,trivial⟩⟩
  . exact ⟨_, mt (mt (mt m0)), by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,by omega,by omega,by omega,trivial⟩⟩
private theorem d_uBVI_ok {k r e w a H G c b v i p T u z L xT yT M yW : Int}
    (h : uba k r e w a H G c b v i p T u z L xT) (q : High53 k r e w a H G b v i) :
    ∃ br ∈ d_uBVI, AllValid [1, k, r, e, w, a, H, G, c, b, v, i, p, T, u, z, L, xT, yT, a - a % 2, M, yW] br := by
  rcases h.uBVI q with h1 | h2 | h3 | h4 | h5 | h6
  . exact ⟨_, m0, by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,trivial⟩⟩
  . exact ⟨_, mt m0, by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,trivial⟩⟩
  . exact ⟨_, mt (mt m0), by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,trivial⟩⟩
  . exact ⟨_, mt (mt (mt m0)), by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,by omega,trivial⟩⟩
  . exact ⟨_, mt (mt (mt (mt m0))), by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,trivial⟩⟩
  . exact ⟨_, mt (mt (mt (mt (mt m0)))), by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,trivial⟩⟩
private theorem disjZero_ok {m : Mode53} {k r e w a H c b v i p T u z L xT yT : Int}
    (h : uba k r e w a H 0 c b v i p T u z L xT) (hz : Zero53 k r e w v i)
    (cost : m.zero H (k - r + w) z L xT yT) (did : Nat) :
    ∃ br ∈ disjZero m did,
      AllValid [1, k, r, e, w, a, H, 0, c, b, v, i, p, T, u, z, L, xT, yT, a - a % 2, 0, 0] br := by
  match did with
  | 0 =>
    rcases h.vCases with h0 | ⟨h1,h2,h3,h4,h5,h6⟩
    . exact ⟨_, m0, by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,trivial⟩⟩
    . obtain ⟨ve,vr,vw,_⟩ := hz.hv h1
      exact ⟨_, mt m0, by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,trivial⟩⟩
  | 1 => exact d_uCases_ok h
  | 2 => exact d_fix_ok h
  | 3 => exact d_cash67_ok h
  | 4 =>
    rcases h.ucJ with ⟨a1,a2⟩ | ⟨a1,a2⟩ | ⟨a1,a2,a3,a4⟩ | ⟨a1,a2,a3,a4⟩ | ⟨a1,a2,a3,a4⟩ | ⟨a1,a2,a3,a4⟩ | ⟨a1,a2,a3,a4⟩
    . exact ⟨_, m0, by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,by omega,trivial⟩⟩
    . exact ⟨_, mt m0, by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,by omega,trivial⟩⟩
    . exact ⟨_, mt (mt m0), by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,by omega,by omega,by omega,trivial⟩⟩
    . exact ⟨_, mt (mt (mt m0)), by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,by omega,by omega,by omega,trivial⟩⟩
    . exact ⟨_, mt (mt (mt (mt m0))), by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,by omega,by omega,by omega,trivial⟩⟩
    . exact ⟨_, mt (mt (mt (mt (mt m0)))), by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,by omega,by omega,by omega,trivial⟩⟩
    . exact ⟨_, mt (mt (mt (mt (mt (mt m0))))), by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,by omega,by omega,by omega,trivial⟩⟩
  | 5 =>
    rcases h.neg hz with h0 | ⟨h1,h2⟩
    . exact ⟨_, m0, by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,trivial⟩⟩
    . exact ⟨_, mt m0, by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,by omega,trivial⟩⟩
  | 6 =>
    rcases h.noGPay with h0 | ⟨h1,h2⟩ | h3
    . exact ⟨_, m0, by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,trivial⟩⟩
    . exact ⟨_, mt m0, by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,by omega,trivial⟩⟩
    . exact ⟨_, mt (mt m0), by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,trivial⟩⟩
  | 7 =>
    rcases h.zero66 with h1 | h2 | h3 | h4
    . exact ⟨_, m0, by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,trivial⟩⟩
    . exact ⟨_, mt m0, by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,trivial⟩⟩
    . exact ⟨_, mt (mt m0), by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,trivial⟩⟩
    . exact ⟨_, mt (mt (mt m0)), by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,trivial⟩⟩
  | 8 =>
    rcases h.zero67 with h1 | h2 | h3 | ⟨h4a,h4b⟩ | h5 | h6 | h7
    . exact ⟨_, m0, by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,trivial⟩⟩
    . exact ⟨_, mt m0, by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,trivial⟩⟩
    . exact ⟨_, mt (mt m0), by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,trivial⟩⟩
    . exact ⟨_, mt (mt (mt m0)), by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,by omega,trivial⟩⟩
    . exact ⟨_, mt (mt (mt (mt m0))), by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,trivial⟩⟩
    . exact ⟨_, mt (mt (mt (mt (mt m0)))), by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,trivial⟩⟩
    . exact ⟨_, mt (mt (mt (mt (mt (mt m0))))), by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,trivial⟩⟩
  | 9 =>
    rcases h.ucM with h1 | h2 | h3 | h4 | ⟨h5a,h5b⟩ | h6 | h7 | h8
    . exact ⟨_, m0, by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,trivial⟩⟩
    . exact ⟨_, mt m0, by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,trivial⟩⟩
    . exact ⟨_, mt (mt m0), by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,trivial⟩⟩
    . exact ⟨_, mt (mt (mt m0)), by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,trivial⟩⟩
    . exact ⟨_, mt (mt (mt (mt m0))), by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,by omega,trivial⟩⟩
    . exact ⟨_, mt (mt (mt (mt (mt m0)))), by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,trivial⟩⟩
    . exact ⟨_, mt (mt (mt (mt (mt (mt m0))))), by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,trivial⟩⟩
    . exact ⟨_, mt (mt (mt (mt (mt (mt (mt m0)))))), by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,trivial⟩⟩
  | 10 =>
    cases m with
    | g =>
      simp only [Mode53.zero, Zero45] at cost
      rcases cost with ⟨a,b,c,d⟩ | ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩
      . exact ⟨_, m0, by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,by omega,by omega,by omega,by omega,trivial⟩⟩
      . exact ⟨_, mt m0, by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,by omega,by omega,trivial⟩⟩
      . exact ⟨_, mt (mt m0), by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,by omega,by omega,trivial⟩⟩
      . exact ⟨_, mt (mt (mt m0)), by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,by omega,trivial⟩⟩
      . exact ⟨_, mt (mt (mt (mt m0))), by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,by omega,trivial⟩⟩
    | f =>
      simp only [Mode53.zero, udL] at cost
      rcases cost with ⟨a,b,c,d⟩ | ⟨a,b⟩ | ⟨a,b⟩
      . exact ⟨_, m0, by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,by omega,by omega,by omega,by omega,trivial⟩⟩
      . exact ⟨_, mt m0, by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,by omega,trivial⟩⟩
      . exact ⟨_, mt (mt m0), by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by have := h.q.hH; rcases a with a|a <;> omega,by omega,trivial⟩⟩
    | even =>
      simp only [Mode53.zero] at cost
      rcases cost with a | a | a
      . exact ⟨_, m0, by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,by omega,trivial⟩⟩
      . exact ⟨_, mt m0, by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,trivial⟩⟩
      . exact ⟨_, mt (mt m0), by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,trivial⟩⟩
    | p | a =>
      simp only [Mode53.zero, ube.ubf.Zero] at cost
      rcases cost with ⟨a1,a2,a3,a4⟩ | ⟨a1,a2,a3,a4,a5⟩ | ⟨a1,a2⟩ | ⟨a1,a2,a3⟩ | ⟨a1,a2⟩ | ⟨a1,a2,a3⟩ | ⟨a1,a2,a3⟩ | ⟨a1,a2⟩
      . exact ⟨_, m0, by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,by omega,by omega,by omega,by omega,trivial⟩⟩
      . exact ⟨_, mt m0, by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,by omega,by omega,by omega,by omega,by linarith only [a5],trivial⟩⟩
      . exact ⟨_, mt (mt m0), by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,by omega,by linarith only [a2],trivial⟩⟩
      . exact ⟨_, mt (mt (mt m0)), by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,by omega,by omega,by linarith only [a3],trivial⟩⟩
      . exact ⟨_, mt (mt (mt (mt m0))), by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,by linarith only [a2],trivial⟩⟩
      . exact ⟨_, mt (mt (mt (mt (mt m0)))), by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,by omega,by omega,by linarith only [a3],trivial⟩⟩
      . exact ⟨_, mt (mt (mt (mt (mt (mt m0))))), by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,by omega,by omega,by linarith only [a3],trivial⟩⟩
      . exact ⟨_, mt (mt (mt (mt (mt (mt (mt m0)))))), by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,by linarith only [a2],trivial⟩⟩
  | 11 => exact d_ufO_ok h
  | _ + 12 => exact ⟨[], m0, trivial⟩
private theorem disjFar_ok {m : Mode53} {k r e w a H G c b v i p T u z L xT yT : Int}
    (h : uba k r e w a H G c b v i p T u z L xT) (hg : H <= G)
    (hf : 2*G-i <= r \/ 2*G+a <= w+r)
    (hp : 4*(k-r+w) <= H \/ (4*(k-r+w) = 2*H /\ 0 <= L) \/ 3*H <= 4*(k-r+w))
    (cost : m.far H (k-r+w) G a k r w i xT yT) (did : Nat) :
    ∃ br ∈ disjFar m did,
      AllValid [1, k, r, e, w, a, H, G, c, b, v, i, p, T, u, z, L, xT, yT, a - a % 2, 0, 0] br := by
  match did with
  | 0 => exact d_vCases_ok h
  | 1 => exact d_uCases_ok h
  | 2 => exact d_fix_ok h
  | 3 => exact d_cash67_ok h
  | 4 => exact d_bucket_ok h hg
  | 5 =>
    rcases hf with h1 | h2
    . exact ⟨_, m0, by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,trivial⟩⟩
    . exact ⟨_, mt m0, by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,trivial⟩⟩
  | 6 =>
    rcases hp with h1 | ⟨h2a,h2b⟩ | h3
    . exact ⟨_, m0, by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,trivial⟩⟩
    . exact ⟨_, mt m0, by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,by omega,by omega,trivial⟩⟩
    . exact ⟨_, mt (mt m0), by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,trivial⟩⟩
  | 7 =>
    cases m with
    | g =>
      simp only [Mode53.far, Far45] at cost
      rcases cost.1 with ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b⟩
      . exact ⟨_, m0, by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,by omega,trivial⟩⟩
      . exact ⟨_, mt m0, by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,by omega,by omega,trivial⟩⟩
      . exact ⟨_, mt (mt m0), by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,by omega,by omega,trivial⟩⟩
      . exact ⟨_, mt (mt (mt m0)), by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,by omega,by omega,trivial⟩⟩
      . exact ⟨_, mt (mt (mt (mt m0))), by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,by omega,trivial⟩⟩
    | f =>
      simp only [Mode53.far, FarP45] at cost
      rcases cost.1 with ⟨a,b⟩ | ⟨a,b⟩
      . exact ⟨_, m0, by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,by omega,trivial⟩⟩
      . exact ⟨_, mt m0, by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,by omega,trivial⟩⟩
    | p | a | even =>
      simp only [Mode53.far] at cost
      rcases ucN cost hp with ⟨a,b⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b⟩
      . exact ⟨_, m0, by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,by linarith only [b],trivial⟩⟩
      . exact ⟨_, mt m0, by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,by omega,by linarith only [c],trivial⟩⟩
      . exact ⟨_, mt (mt m0), by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,by omega,by omega,by linarith only [c],trivial⟩⟩
      . exact ⟨_, mt (mt (mt m0)), by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,by linarith only [b],trivial⟩⟩
  | 8 =>
    cases m with
    | g =>
      by_cases ht : k - r + w < 0
      . rcases cost.2.2 ht with h1 | h2
        . exact ⟨_, mt m0, by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,trivial⟩⟩
        . exact ⟨_, mt (mt m0), by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,trivial⟩⟩
      . exact ⟨_, m0, by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,trivial⟩⟩
    | f =>
      by_cases ht : k - r + w < 0
      . rcases cost.2 ht with h1 | h2
        . exact ⟨_, mt m0, by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,trivial⟩⟩
        . exact ⟨_, mt (mt m0), by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,trivial⟩⟩
      . exact ⟨_, m0, by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,trivial⟩⟩
    | p | a | even => exact ⟨[], m0, trivial⟩
  | 9 =>
    cases m with
    | g =>
      by_cases heq : 4 * (k - r + w) = H
      . rcases h.far1 hg cost.2 heq with hx | hg2
        . exact ⟨_, mt (mt m0), by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,trivial⟩⟩
        . exact ⟨_, mt (mt (mt m0)), by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,trivial⟩⟩
      . rcases lt_or_gt_of_ne heq with hlt | hgt
        . exact ⟨_, m0, by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,trivial⟩⟩
        . exact ⟨_, mt m0, by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,trivial⟩⟩
    | f | p | a | even => exact ⟨[], m0, trivial⟩
  | _ + 10 => exact ⟨[], m0, trivial⟩
private theorem disjNear_ok {m : Mode53} {k r e w a H G c b v i p T u z L xT yT M : Int}
    (h : uba k r e w a H G c b v i p T u z L xT) (hg : H <= G)
    (hv : v = 1 -> 2 <= r)
    (nu : 4*(a+2*G-w-r) <= M \/ 4*G-2*(r+i) <= M)
    (nuq : 4*G-H < M -> 4*G <= L /\ 4*G <= M)
    (rest : G ≠ H -> m.spec.rest*H + m.spec.multi*M <= yT)
    (eqn : G = H -> ((M <= H /\ m.spec.near1*H <= yT) \/
      (M <= 2*H /\ 2*H <= L /\ 0 <= xT /\ m.spec.near2*H <= yT) \/
      (M <= 3*H /\ 2*H <= L /\ H <= xT /\ m.spec.near3*H <= yT) \/
      (4*H <= L /\ 3*H <= xT /\ m.spec.near4*H <= yT)))
    (did : Nat) :
    ∃ br ∈ disjNear m did,
      AllValid [1, k, r, e, w, a, H, G, c, b, v, i, p, T, u, z, L, xT, yT, a - a % 2, M, 0] br := by
  match did with
  | 0 =>
    rcases h.vCases with h0 | ⟨h1,h2,h3,h4,h5,h6⟩
    . exact ⟨_, m0, by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,trivial⟩⟩
    . have hvr := hv h1
      exact ⟨_, mt m0, by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,trivial⟩⟩
  | 1 => exact d_uCases_ok h
  | 2 => exact d_fix_ok h
  | 3 => exact d_cash67_ok h
  | 4 => exact d_bucket_ok h hg
  | 5 =>
    rcases nu with h1 | h2
    . exact ⟨_, m0, by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,trivial⟩⟩
    . exact ⟨_, mt m0, by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,trivial⟩⟩
  | 6 =>
    rcases uca nuq with h1 | ⟨h2a,h2b⟩
    . exact ⟨_, m0, by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,trivial⟩⟩
    . exact ⟨_, mt m0, by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,by omega,trivial⟩⟩
  | 7 =>
    rcases h.step hg with hG | hG2
    . rcases eqn hG with ⟨a,b⟩ | ⟨a,b,c,d⟩ | ⟨a,b,c,d⟩ | ⟨a,b,c⟩
      . exact ⟨_, m0, by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,by omega,by omega,by linarith only [b],trivial⟩⟩
      . exact ⟨_, mt m0, by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,by omega,by omega,by omega,by omega,by linarith only [d],trivial⟩⟩
      . exact ⟨_, mt (mt m0), by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,by omega,by omega,by omega,by omega,by linarith only [d],trivial⟩⟩
      . exact ⟨_, mt (mt (mt m0)), by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,by omega,by omega,by omega,by linarith only [c],trivial⟩⟩
    . have hH := h.q.hH
      have hr := rest (by omega)
      exact ⟨_, mt (mt (mt (mt m0))), by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,by linarith only [hr],trivial⟩⟩
  | _ + 8 => exact ⟨[], m0, trivial⟩
private theorem disjMain_ok {m : Mode53} {k r e w a H G c b v i p T u z L xT yT : Int}
    (h : uba k r e w a H G c b v i p T u z L xT) (high : High53 k r e w a H G b v i)
    (cost : m.main H (k - r + w) G L xT yT) (did : Nat) :
    ∃ br ∈ disjMain m did,
      AllValid [1, k, r, e, w, a, H, G, c, b, v, i, p, T, u, z, L, xT, yT, a - a % 2, 0, 0] br := by
  obtain ⟨rest, hb2, hb3, one, se⟩ := cost
  match did with
  | 0 => exact d_vCases_ok h
  | 1 => exact d_uCases_ok h
  | 2 => exact d_fix_ok h
  | 3 => exact d_cash67_ok h
  | 4 => exact d_bucket_ok h high.hi
  | 5 => exact d_ubv_ok h high
  | 6 => exact d_ueM_ok h high
  | 7 => exact d_uBVI_ok h high
  | 8 =>
    have hH := h.q.hH
    rcases h.bucket high.hi with hG | ⟨hG,hc⟩ | ⟨hG,hc⟩ | ⟨hG,hc⟩
    . rcases one hG with ⟨a1,a2,a3,a4⟩ | ⟨a1,a2,a3⟩ | ⟨a1,a2,a3⟩ | ⟨a1,a2⟩ | ⟨a1,a2,a3,a4⟩ | ⟨a1,a2,a3⟩ | ⟨a1,a2,a3,_⟩ | ⟨a1,a2⟩
      . exact ⟨_, m0, by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by linarith only [a4],trivial⟩⟩
      . exact ⟨_, mt m0, by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,by omega,by omega,by omega,by omega,by linarith only [a3],trivial⟩⟩
      . exact ⟨_, mt (mt m0), by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,by omega,by omega,by omega,by omega,by linarith only [a3],trivial⟩⟩
      . exact ⟨_, mt (mt (mt m0)), by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,by omega,by omega,by omega,by linarith only [a2],trivial⟩⟩
      . exact ⟨_, mt (mt (mt (mt m0))), by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by linarith only [a4],trivial⟩⟩
      . exact ⟨_, mt (mt (mt (mt (mt m0)))), by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,by omega,by omega,by omega,by omega,by linarith only [a3],trivial⟩⟩
      . exact ⟨_, mt (mt (mt (mt (mt (mt m0))))), by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,by omega,by omega,by omega,by omega,by linarith only [a3],trivial⟩⟩
      . rcases se hG a1 with ⟨eq7,y7⟩ | ge8
        . exact ⟨_, mt (mt (mt (mt (mt (mt (mt m0)))))), by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,by omega,by omega,by omega,by linarith only [a2],by cases m <;> dsimp at y7 ⊢ <;> linarith only [y7],trivial⟩⟩
        . exact ⟨_, mt (mt (mt (mt (mt (mt (mt (mt m0))))))), by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,by omega,by omega,by linarith only [a2],trivial⟩⟩
    . have hr := rest (by omega)
      exact ⟨_, mt (mt (mt (mt (mt (mt (mt (mt (mt m0)))))))), by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,by omega,by omega,by omega,by linarith only [hr],trivial⟩⟩
    . have hr := rest (by omega)
      exact ⟨_, mt (mt (mt (mt (mt (mt (mt (mt (mt (mt m0))))))))), by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,by omega,by omega,by linarith only [hr],trivial⟩⟩
    . have hr := rest (by omega)
      exact ⟨_, mt (mt (mt (mt (mt (mt (mt (mt (mt (mt (mt m0)))))))))), by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,by omega,by linarith only [hr],trivial⟩⟩
  | 9 =>
    by_cases hG : G = 2 * H
    . rcases hb2 hG with h1 | ⟨h2a,h2b⟩ | h3
      . exact ⟨_, mt (mt m0), by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,trivial⟩⟩
      . exact ⟨_, mt (mt (mt m0)), by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,by omega,by omega,trivial⟩⟩
      . exact ⟨_, mt (mt (mt (mt m0))), by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,trivial⟩⟩
    . rcases lt_or_gt_of_ne hG with hlt | hgt
      . exact ⟨_, m0, by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,trivial⟩⟩
      . exact ⟨_, mt m0, by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,trivial⟩⟩
  | 10 =>
    by_cases hG : G = 3 * H
    . rcases hb3 hG with h1 | ⟨h2a,h2b,h2c⟩ | h3
      . exact ⟨_, mt (mt m0), by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,trivial⟩⟩
      . exact ⟨_, mt (mt (mt m0)), by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,by omega,by omega,by omega,trivial⟩⟩
      . exact ⟨_, mt (mt (mt (mt m0))), by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,trivial⟩⟩
    . rcases lt_or_gt_of_ne hG with hlt | hgt
      . exact ⟨_, m0, by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,trivial⟩⟩
      . exact ⟨_, mt m0, by simp only [AllValid, evalR, evalR_consI, getI, Nat.cast_one, Nat.cast_ofNat]; exact ⟨by omega,trivial⟩⟩
  | 11 => exact d_high72_ok h high
  | _ + 12 => exact ⟨[], m0, trivial⟩
theorem rules53_ofZW (m : Mode53) (P pLo : Int) (isEq : Bool) (d : Line53)
    (tz : Nat) (lz : List Nat) (tf : Nat) (lf : List Nat)
    (tn : Nat) (ln : List Nat) (tm : Nat) (lm : List Nat)
    (hp : if isEq then P = pLo /\ P ≠ 2048 else pLo <= P)
    (hok : checkRules53 m pLo isEq d tz lz tf lf tn ln tm lm = true) : Rules53 m P d := by
  unfold checkRules53 at hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨hZ, hF⟩, hN⟩, hM⟩ := hok
  refine ⟨?_, ?_, ?_, ?_⟩
  . intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
    apply Int.not_lt.mp; intro hlt
    let env : List Int := [1, k, r, e, w, a, H, 0, c, b, v, i, p, T, u, z, L, xT, yT, a - a % 2, 0, 0]
    have hgR : 0 <= evalR env (goalRow d true) := by rw [goalRow_eval]; simp; omega
    obtain ⟨ez,ezr,erz,kz,kwz,az,_⟩ := h.noG hz
    have hnoG : AllValid env noGRows := by
      dsimp only [env, noGRows, AllValid, evalR, getI]
      exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,trivial⟩
    exact runTree_sound env rfl (disjZero m) (disjZero_ok h hz cost)
      (divRowCommon 4 false false) (divCommon_ok h (.inr ⟨.inl rfl, hb0⟩) (fun h => by simp at h) (fun h => by simp at h)) 48
      (goalRow d true :: (noGRows ++ levRows pLo isEq ++ baseUbaRows)) tz lz
      ⟨hgR, allValid_append env _ _ (allValid_append env _ _ hnoG (lev_ok lev hp)) (baseUba_ok h)⟩ hZ
  . intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hpc cost
    apply Int.not_lt.mp; intro hlt
    let env : List Int := [1, k, r, e, w, a, H, G, c, b, v, i, p, T, u, z, L, xT, yT, a - a % 2, 0, 0]
    have hgR : 0 <= evalR env (goalRow d false) := by rw [goalRow_eval]; simp; omega
    obtain ⟨ef,gr,her,lf_⟩ := h.outside hg hw hf
    have hout : AllValid env outsideRows := by
      dsimp only [env, outsideRows, AllValid, evalR, getI]
      exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,trivial⟩
    exact runTree_sound env rfl (disjFar m) (disjFar_ok h hg hf hpc cost)
      (divRowCommon 4 false false) (divCommon_ok h (.inr ⟨.inl rfl, hb0⟩) (fun h => by simp at h) (fun h => by simp at h)) 48
      (goalRow d false :: (outsideRows ++ levRows pLo isEq ++ baseUbaRows)) tf lf
      ⟨hgR, allValid_append env _ _ (allValid_append env _ _ hout (lev_ok lev hp)) (baseUba_ok h)⟩ hF
  . intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
    apply Int.not_lt.mp; intro hlt
    obtain ⟨M, nu, lmu, xmu, nuq, rest, eqn⟩ := cost
    let env : List Int := [1, k, r, e, w, a, H, G, c, b, v, i, p, T, u, z, L, xT, yT, a - a % 2, M, 0]
    have hgR : 0 <= evalR env (goalRow d false) := by rw [goalRow_eval]; simp; omega
    have rv := h.twoV73 hv
    have hnb : AllValid env nearBaseRows := by
      dsimp only [env, nearBaseRows, AllValid, evalR, getI]
      exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,trivial⟩
    exact runTree_sound env rfl (disjNear m) (disjNear_ok h hg hv nu nuq rest eqn)
      (divRowCommon 0 false false) (divCommon_ok h (.inl rfl) (fun h => by simp at h) (fun h => by simp at h)) 48
      (goalRow d false :: (nearBaseRows ++ levRows pLo isEq ++ baseUbaRows)) tn ln
      ⟨hgR, allValid_append env _ _ (allValid_append env _ _ hnb (lev_ok lev hp)) (baseUba_ok h)⟩ hN
  . intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
    apply Int.not_lt.mp; intro hlt
    let env : List Int := [1, k, r, e, w, a, H, G, c, b, v, i, p, T, u, z, L, xT, yT, a - a % 2, 0, 0]
    have hgR : 0 <= evalR env (goalRow d false) := by rw [goalRow_eval]; simp; omega
    obtain ⟨lm_, la, lb⟩ := h.peak high
    have hhi := high.hi; have hsrc := high.src; have hhw := high.hw; have heq := high.eq; have hw2 := high.w2; have hw5 := high.w5
    have hpb : AllValid env peakBaseRows := by
      dsimp only [env, peakBaseRows, AllValid, evalR, getI]
      exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,trivial⟩
    exact runTree_sound env rfl (disjMain m) (disjMain_ok h high cost)
      (divRowCommon 4 true false) (divCommon_ok h (.inr ⟨.inl rfl, hb0⟩) (fun _ => high.eq) (fun h => by simp at h)) 48
      (goalRow d false :: (peakBaseRows ++ levRows pLo isEq ++ baseUbaRows)) tm lm
      ⟨hgR, allValid_append env _ _ (allValid_append env _ _ hpb (lev_ok lev hp)) (baseUba_ok h)⟩ hM
theorem evenRules53_ofZW (P pLo : Int) (isEq : Bool) (d : Line53)
    (tz : Nat) (lz : List Nat) (ts : Nat) (ls : List Nat) (tm : Nat) (lm : List Nat)
    (hp : if isEq then P = pLo /\ P ≠ 2048 else pLo <= P)
    (hok : checkEvenRules53 pLo isEq d tz lz ts ls tm lm = true) : EvenRules53 P d := by
  unfold checkEvenRules53 at hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨hZ, hS⟩, hM⟩ := hok
  refine ⟨?_, ?_, ?_⟩
  . intro k r e w a H c b v i p T u h lev hb0 hz cost
    apply Int.not_lt.mp; intro hlt
    let env : List Int := [1, k, r, e, w, a, H, 0, c, b, v, i, p, T, u, 0, 0, 0, 0, a - a % 2, 0, 0]
    have hgR : 0 <= evalR env (goalRow d true) := by rw [goalRow_eval]; simp; omega
    obtain ⟨ez,ezr,erz,kz,kwz,az,_⟩ := h.noG hz
    have hnoG : AllValid env noGRows := by
      dsimp only [env, noGRows, AllValid, evalR, getI]
      exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,trivial⟩
    have h0s : AllValid env evenZerosRows := by dsimp only [env, evenZerosRows, AllValid, evalR, getI]; simp
    have hdez : ∀ did, ∃ br ∈ disjEvenZero did, AllValid env br := by
      intro did; unfold disjEvenZero; split_ifs
      . exact d_u7H_ok h hb0
      . exact disjZero_ok h hz cost did
    exact runTree_sound env rfl disjEvenZero hdez
      (divRowCommon 2 false false) (divCommon_ok h (.inr ⟨.inr rfl, hb0⟩) (fun h => by simp at h) (fun h => by simp at h)) 48
      (goalRow d true :: (evenZerosRows ++ noGRows ++ levRows pLo isEq ++ baseUbaRows)) tz lz
      ⟨hgR, allValid_append env _ _ (allValid_append env _ _ (allValid_append env _ _ h0s hnoG) (lev_ok lev hp)) (baseUba_ok h)⟩ hZ
  . intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
    apply Int.not_lt.mp; intro hlt
    let env : List Int := [1, k, r, e, w, a, H, G, c, b, v, i, p, T, u, 0, 0, 0, 0, a - a % 2, 0, 0]
    have hgR : 0 <= evalR env (goalRow d false) := by rw [goalRow_eval]; simp; omega
    have h0s : AllValid env evenZerosRows := by dsimp only [env, evenZerosRows, AllValid, evalR, getI]; simp
    have hsm : AllValid env evenSmallRows := by
      dsimp only [env, evenSmallRows, AllValid, evalR, getI]; exact ⟨by omega,by omega,by omega,trivial⟩
    have hds : ∀ did, ∃ br ∈ disjEvenSmall did, AllValid env br := by
      intro did; match did with
      | 0 => exact d_vCases_ok h
      | 1 => exact d_uCases_ok h
      | 2 => exact d_fix_ok h
      | 3 => exact d_cash67_ok h
      | 4 => exact d_bucket_ok h hg
      | 5 => exact d_u7H_ok h hb0
      | _ + 6 => exact ⟨[], m0, trivial⟩
    exact runTree_sound env rfl disjEvenSmall hds
      (divRowCommon 2 false false) (divCommon_ok h (.inr ⟨.inr rfl, hb0⟩) (fun h => by simp at h) (fun h => by simp at h)) 48
      (goalRow d false :: (evenZerosRows ++ evenSmallRows ++ levRows pLo isEq ++ baseUbaRows)) ts ls
      ⟨hgR, allValid_append env _ _ (allValid_append env _ _ (allValid_append env _ _ h0s hsm) (lev_ok lev hp)) (baseUba_ok h)⟩ hS
  . intro k r e w a H G c b v i p T u h lev hb0 high
    apply Int.not_lt.mp; intro hlt
    let env : List Int := [1, k, r, e, w, a, H, G, c, b, v, i, p, T, u, 0, 0, 0, 0, a - a % 2, 0, 0]
    have hgR : 0 <= evalR env (goalRow d false) := by rw [goalRow_eval]; simp; omega
    have h0s : AllValid env evenZerosRows := by dsimp only [env, evenZerosRows, AllValid, evalR, getI]; simp
    obtain ⟨lm_, la, lb⟩ := h.peak high.toHigh53
    have hhi := high.hi; have hsrc := high.src; have hhw := high.hw; have heq := high.eq; have hw2 := high.w2; have hw5 := high.w5
    have hpb : AllValid env peakBaseRows := by
      dsimp only [env, peakBaseRows, AllValid, evalR, getI]
      exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,trivial⟩
    have hdm : ∀ did, ∃ br ∈ disjEvenMain did, AllValid env br := by
      intro did; match did with
      | 0 => exact d_vCases_ok h
      | 1 => exact d_uCases_ok h
      | 2 => exact d_fix_ok h
      | 3 => exact d_cash67_ok h
      | 4 => exact d_bucket_ok h high.hi
      | 5 => exact d_ubv_ok h high.toHigh53
      | 6 => exact d_ueM_ok h high.toHigh53
      | 7 => exact d_uBVI_ok h high.toHigh53
      | 8 => exact d_high72_ok h high.toHigh53
      | 9 => exact d_u7H_ok h hb0
      | _ + 10 => exact ⟨[], m0, trivial⟩
    exact runTree_sound env rfl disjEvenMain hdm
      (divRowCommon 2 true true) (divCommon_ok h (.inr ⟨.inr rfl, hb0⟩) (fun _ => high.eq) (fun _ val => high.step66 val h.q.hi h.q.he.1 h.pay.pole.1)) 48
      (goalRow d false :: (evenZerosRows ++ peakBaseRows ++ levRows pLo isEq ++ baseUbaRows)) tm lm
      ⟨hgR, allValid_append env _ _ (allValid_append env _ _ (allValid_append env _ _ h0s hpb) (lev_ok lev hp)) (baseUba_ok h)⟩ hM
end Bridge
noncomputable def lzStep (st : Nat × Nat) : Nat × Nat :=
  @Prod.casesOn Nat Nat (fun _ => Nat × Nat) st fun code out =>
    @Bool.casesOn (fun _ => Nat × Nat) (Nat.ble code 1)
      (let tag := Nat.land code 3
       @Bool.casesOn (fun _ => Nat × Nat) (Nat.beq tag 0)
         (@Bool.casesOn (fun _ => Nat × Nat) (Nat.beq tag 1)
           (let dist := Nat.add (Nat.land (Nat.shiftRight code 2) 8191) 1
            let ln := Nat.add (Nat.land (Nat.shiftRight code 15) 63) 6
            let shL := Nat.mul ln 4
            let shD := Nat.mul (Nat.sub dist ln) 4
            let chunk := Nat.land (Nat.shiftRight out shD) (Nat.sub (Nat.shiftLeft 1 shL) 1)
            (Nat.shiftRight code 21, Nat.add (Nat.shiftLeft out shL) chunk))
           (let dist := Nat.add (Nat.land (Nat.shiftRight code 2) 511) 1
            let ln := Nat.add (Nat.land (Nat.shiftRight code 11) 15) 4
            let shL := Nat.mul ln 4
            let shD := Nat.mul (Nat.sub dist ln) 4
            let chunk := Nat.land (Nat.shiftRight out shD) (Nat.sub (Nat.shiftLeft 1 shL) 1)
            (Nat.shiftRight code 15, Nat.add (Nat.shiftLeft out shL) chunk)))
         (let ln := Nat.add (Nat.land (Nat.shiftRight code 2) 31) 1
          let sh := Nat.mul ln 4
          let lit := Nat.land (Nat.shiftRight code 7) (Nat.sub (Nat.shiftLeft 1 sh) 1)
          (Nat.shiftRight code (Nat.add 7 sh), Nat.add (Nat.shiftLeft out sh) lit)))
      (code, out)
noncomputable def lzRun64 : Nat -> Nat × Nat -> Nat × Nat :=
  @Nat.rec (fun _ => Nat × Nat -> Nat × Nat) (fun s => s)
    (fun _ ih s => @Bool.casesOn (fun _ => Nat × Nat) (Nat.ble s.1 1) (ih (lzStep s)) s)
noncomputable def lzDecode (code : Nat) : Nat :=
  (@Nat.rec (fun _ => Nat × Nat -> Nat × Nat) (fun s => s)
    (fun _ ih s => @Bool.casesOn (fun _ => Nat × Nat) (Nat.ble s.1 1) (ih (lzRun64 64 s)) s)
    64 (code, 0)).2
noncomputable def upStep (st : Nat × Nat × Nat × List Nat) : Nat × Nat × Nat × List Nat :=
  @Prod.casesOn Nat (Nat × Nat × List Nat) (fun _ => Nat × Nat × Nat × List Nat) st fun rem s1 =>
    @Bool.casesOn (fun _ => Nat × Nat × Nat × List Nat) (Nat.beq rem 0)
      (@Prod.casesOn Nat (Nat × List Nat) (fun _ => Nat × Nat × Nat × List Nat) s1 fun raw s2 =>
        @Prod.casesOn Nat (List Nat) (fun _ => Nat × Nat × Nat × List Nat) s2 fun cur acc =>
          let t2 := Nat.land raw 3
          @Bool.casesOn (fun _ => Nat × Nat × Nat × List Nat) (Nat.beq t2 0)
            (@Bool.casesOn (fun _ => Nat × Nat × Nat × List Nat) (Nat.beq t2 1)
              (let t4 := Nat.land raw 15
               @Bool.casesOn (fun _ => Nat × Nat × Nat × List Nat) (Nat.beq (Nat.land t4 7) 2)
                 (@Bool.casesOn (fun _ => Nat × Nat × Nat × List Nat) (Nat.beq t4 6)
                   (let a := Nat.land (Nat.shiftRight raw 5) 127
                    let b := Nat.land (Nat.shiftRight raw 12) 127
                    let v := Nat.land (Nat.shiftRight raw 19) 31
                    let cur' := Nat.add (Nat.shiftLeft cur 20)
                      (Nat.add 1 (Nat.add (Nat.shiftLeft a 1) (Nat.add (Nat.shiftLeft b 8) (Nat.shiftLeft v 15))))
                    (Nat.sub rem 6, Nat.shiftRight raw 24, cur', acc))
                   (let b := Nat.land (Nat.shiftRight raw 4) 127
                    let v := Nat.land (Nat.shiftRight raw 11) 31
                    let cur' := Nat.add (Nat.shiftLeft cur 13)
                      (Nat.add (Nat.shiftLeft b 1) (Nat.shiftLeft v 8))
                    (Nat.sub rem 4, Nat.shiftRight raw 16, cur', acc)))
                 (let seed := Nat.land (Nat.shiftRight raw 3) 127
                  let leaf := Nat.add (Nat.shiftLeft cur 7) seed
                  (Nat.sub rem 3, Nat.shiftRight raw 12, 0, leaf :: acc)))
              (let a := Nat.land (Nat.shiftRight raw 2) 63
               let b := Nat.land (Nat.shiftRight raw 8) 63
               let v := Nat.land (Nat.shiftRight raw 14) 15
               let cur' := Nat.add (Nat.shiftLeft cur 20)
                 (Nat.add 1 (Nat.add (Nat.shiftLeft a 1) (Nat.add (Nat.shiftLeft b 8) (Nat.shiftLeft v 15))))
               (Nat.sub rem 5, Nat.shiftRight raw 20, cur', acc)))
            (let b := Nat.land (Nat.shiftRight raw 2) 63
             let v := Nat.land (Nat.shiftRight raw 8) 15
             let cur' := Nat.add (Nat.shiftLeft cur 13)
               (Nat.add (Nat.shiftLeft b 1) (Nat.shiftLeft v 8))
             (Nat.sub rem 3, Nat.shiftRight raw 12, cur', acc)))
      (0, s1)
noncomputable def upRun128 : Nat -> Nat × Nat × Nat × List Nat -> Nat × Nat × Nat × List Nat :=
  @Nat.rec (fun _ => Nat × Nat × Nat × List Nat -> Nat × Nat × Nat × List Nat) (fun s => s)
    (fun _ ih s => @Bool.casesOn (fun _ => Nat × Nat × Nat × List Nat) (Nat.beq s.1 0) (ih (upStep s)) s)
noncomputable def dL (n code : Nat) : List Nat :=
  (@Nat.rec (fun _ => Nat × Nat × Nat × List Nat -> Nat × Nat × Nat × List Nat) (fun s => s)
    (fun _ ih s => @Bool.casesOn (fun _ => Nat × Nat × Nat × List Nat) (Nat.beq s.1 0) (ih (upRun128 128 s)) s)
    64 (n, lzDecode code, 0, [])).2.2.2
end ProximityPrize.SubmissionBinaryLower.ZW2
end ZW2Engine
