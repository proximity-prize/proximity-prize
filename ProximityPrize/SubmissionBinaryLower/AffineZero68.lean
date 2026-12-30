import ProximityPrize.SubmissionBinaryLower.ScoreSiteE32x60
set_option Elab.async false
set_option linter.all false
section UnitPriceSiteF128y60
namespace ProximityPrize.SubmissionBinaryLower.ube.MY.uba
section
open ubQ
set_option maxHeartbeats 2000000
variable {k r e w a H G c b v i p T u z L xT:ℤ}
theorem GZo (h:uba k r e w a H 0 c b v i p T u z L xT):
 2<=T \/k<=a-2*w \/e<=0 \/a<=2*r:=by
 rcases h.fix with t|⟨t,_,_⟩
 .right
  by_cases sz:k<=a-2*w
  .exact .inl sz
  right
  have eq:=(h.KX.Mo2 rfl (le_antisymm t h.KX.Qw.1)).resolve_left sz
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
  have l:=h.KX.Mo2 rfl (le_antisymm t h.KX.Qw.1)
  obtain ⟨d,_,hc⟩:=l.resolve_left sz
  unfold uct.Cost uct.HTT at hc
  simp only[max_def] at hc
  split_ifs at hc<;>omega
 exact .inl ⟨t,g⟩
theorem ubv (h:uba k r e w a H G c b v i p T u z L xT) (q:B1H k r e w a H G b v i):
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
  obtain ⟨l,extra,_⟩:=h.KX.E1l (by have:=q.hi;have:=h.q.hH;omega) q.hw q.eq (le_antisymm t h.KX.Qw.1)
  unfold uct.EWC at l
  simp only[max_def] at l
  split_ifs at l<;>omega
 exact .inl ⟨t,g⟩
theorem M7O (h:uba k r e w a H G c b v i p T u z L xT) (q:B1H k r e w a H G b v i):
 2<=T \/1<=i \/a<=1 \/e=0 \/a<=2*r-w \/80*k+5*w+40*a<=4*p+90*r+152:=by
 rcases h.fix with t|⟨t,_,_⟩
 .have hh:=(h.KX.E1l (by have:=q.hi;have:=h.q.hH;omega) q.hw q.eq (le_antisymm t h.KX.Qw.1)).2.2
  have he:=h.q.he
  have hi:=h.q.hi
  omega
 exact .inl t
theorem ueM (h:uba k r e w a H G c b v i p T u z L xT) (q:B1H k r e w a H G b v i):
 (2<=T/\5*(8*k-4*w+a+e)-18*T+10*u<=p) \/(a<=1) \/
 (T<=0/\2<=a/\3*e+v-2*i<=2*r-w+1+e-a/\
  5*(8*k-4*w+a+e)+15*e-42*i-21-15*a-20*(2*r-w+1+e-a)<=2*p) \/
 (T<=0/\2<=a/\2*r-w+1+e-a<=3*e+v-2*i/\
  5*(8*k-4*w+a+e)+15*e-42*i-21-15*a-20*(3*e+v-2*i)<=2*p):=by
 rcases h.fix with t|⟨t,_,g⟩
 .right
  by_cases low:a<=1
  .exact .inl low
  right
  obtain ⟨l,_⟩:=h.KX.E1l (by have:=q.hi;have:=h.q.hH;omega) q.hw q.eq (le_antisymm t h.KX.Qw.1)
  unfold uct.EWC at l
  simp only[max_def] at l
  split_ifs at l<;>omega
 exact .inl ⟨t,g⟩
theorem O1n (h:uba k r e w a H G c b v i p T u z L xT) (q:B1H k r e w a H G b v i):
 (2<=T/\5*(8*k-4*w+a+e)-18*T+10*u<=p) \/(a=1) \/
 (T<=0/\3*e+v-2*i<=2*r-w+1+e-a/\
  5*(8*k-4*w+a+e)+15*e-42*i-21-15*a-20*(2*r-w+1+e-a)<=2*p) \/
 (T<=0/\2*r-w+1+e-a<=3*e+v-2*i/\
  5*(8*k-4*w+a+e)+15*e-42*i-21-15*a-20*(3*e+v-2*i)<=2*p):=by
 rcases h.fix with t|⟨t,_,g⟩
 .right
  by_cases low:a=1
  .exact .inl low
  right
  obtain ⟨l,_⟩:=h.KX.E1l (by have:=q.hi;have:=h.q.hH;omega) q.hw q.eq (le_antisymm t h.KX.Qw.1)
  unfold uct.EWC at l
  simp only[max_def] at l
  split_ifs at l<;>omega
 exact .inl ⟨t,g⟩
end
section
theorem neg {k r e w a H c b v i p T u z L xT:ℤ}
 (h:uba k r e w a H 0 c b v i p T u z L xT) (q:Ccs k r e w v i):
 0<=w\/(w<= -1/\v<=k+w):=by
 by_cases m:0<=w
 .exact .inl m
 have hi:=h.q.hi
 have hv:=h.q.hv
 have ng:=q.neg (by omega)
 by_cases h1:v=1
 .have:=(q.hv h1).2.2.2 (by omega)
  omega
 omega
end
end ProximityPrize.SubmissionBinaryLower.ube.MY.uba
namespace ProximityPrize.SubmissionBinaryLower.ube.MY
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem G3s {P:ℤ} (hp:128<=P):vG .f P ⟨6303629368,4733421882,-15039093880,3383300220,4147641493,-5840605311,-1327324355,0,1289531002,3312955932,0,2960,-2927359912,2120,191274374,0,72727795⟩:=by
 constructor
 intro k r e w a H c b v i p T u z L xT yT h OA hb0 hz cost
 have A:=h.KX.Qw.1
 have B:=h.q.hc
 have D:=h.q.hi
 have F:=h.q.hL
 have I:=h.q.he.2
 have J:=h.bi
 have K:=h.cz
 obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.CC0
 have OA:128<=H:=by unfold ubJ at OA;split at OA<;>omega
 simp only[Ka.X7,Ka.val,zero_mul,mul_zero,add_zero,zero_add]
 obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz;change udL _ _ _ _ _ at cost;rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩;linarith only[OA,D,J,A,un,B,K,ezr,erz,kz,kwz,t,l,y];linarith only[OA,D,J,h.q.he.1,A,un,uv,yn,B,K,F,ezr,erz,t,y,h.oddLimit]
 have low:4*(k-r+w)<= -H:=by have:=h.q.hH;omega
 rcases h.ucJ with ⟨s0x,s0x1⟩|⟨s0x,s0x1⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩;rcases h.fix with s1x|⟨s1x,s1x1,s1x2⟩;linarith only[OA,D,J,h.so,uv,B,K,F,ez,kz,kwz,low,y,s0x,s1x];linarith only[OA,J,I,h.so,uv,uk,B,K,F,ez,kwz,low,y,s0x,s1x1];linarith only[OA,D,J,ut,uv,uk,B,K,F,ez,kz,kwz,low,y,s0x];linarith only[OA,D,J,I,A,uv,B,K,F,ez,kz,kwz,low,y,s0x1,s0x2];linarith only[OA,D,J,I,A,uv,B,K,F,ez,kz,kwz,low,y,s0x1,s0x2];linarith only[OA,D,J,I,A,uv,B,K,F,ez,kz,kwz,low,y,s0x1,s0x2];linarith only[OA,D,J,I,A,uv,B,K,F,ez,kz,kwz,low,y,s0x1,s0x2];linarith only[OA,D,J,I,A,uv,B,K,F,ez,kz,kwz,low,y,s0x1,s0x2]
 intro k r e w a H G c b v i p T u z L xT yT h OA hb0 hg ie hw hf hp cost
 have A:=h.KX.Qw.1
 have B:=h.oddLimit
 have D:=h.q.hL
 have F:=h.q.hv.2
 have I:=h.b0
 have J:=h.so
 have K:=h.cz
 obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.CC0
 have OA:128<=H:=by unfold ubJ at OA;split at OA<;>omega
 simp only[Ka.X7,Ka.val,zero_mul,mul_zero,add_zero,zero_add]
 obtain ⟨ef,gr,her,lf⟩:=h.AOM hg hw hf
 obtain ⟨qf,fx⟩:=cost;change FHH _ _ _ at qf;rcases qf with ⟨t,y⟩|⟨t,y⟩;rcases fx (by have:=h.q.hH;omega) with x|x;linarith only[OA,I,F,h.q.ha,h.q.he.2,J,A,un,uv,ue,h.q.hc,K,D,hg,her,y,x];linarith only[OA,I,F,J,A,un,uv,ue,yn,h.q.hc,K,D,hg,her,y,x,B];rcases hp with a1|⟨a1,l⟩|a1;linarith only[OA,h.q.hi,I,J,A,un,uv,yn,cm,K,D,ie,gr,her,t,y,B];linarith only[OA,h.q.hi,I,J,A,un,uv,ue,yn,cm,K,D,gr,her,a1,y,B];linarith only[OA,h.q.hi,I,F,J,A,uv,ue,yn,cm,K,D,gr,her,a1,y,B]
 intro k r e w a H G c b v i p T u z L xT yT h OA hg ie hk hs hv hL hX cost
 have A:=h.KX.Qw.1
 have B:=h.q.he.2
 have D:=h.q.hv.2
 have F:=h.b0
 have I:=h.so
 have J:=h.cz
 have K:=h.q.hi
 have N:=h.q.hc
 have Q:=h.q.ha
 obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.CC0
 have OA:128<=H:=by unfold ubJ at OA;split at OA<;>omega
 simp only[Ka.X7,Ka.val,zero_mul,mul_zero,add_zero,zero_add]
 have rv:2*v<=r:=by have:=h.q.hv;have:=K;have:=h.q.hr;by_cases t:v=1<;>[have:=hv t;skip]<;>omega
 obtain ⟨M,nu,lmu,xmu,nuq,ADd,eqn⟩:=cost;obtain g|g:=h.step hg;specialize eqn g;simp only[ALz.spec,ubL,ubM] at eqn;rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩;rcases nu with s0x|s0x;linarith only[OA,F,D,Q,B,I,A,un,uv,N,J,hg,hs,rv,lmu,t,y,s0x];linarith only[OA,F,D,B,I,A,un,uv,N,J,hg,hk,rv,lmu,t,y,s0x];rcases nu with s0x|s0x;linarith only[OA,F,D,Q,B,I,A,un,uv,N,J,hg,hs,rv,t,l,y,s0x];linarith only[OA,F,D,B,I,A,un,uv,N,J,hg,hk,rv,t,l,y,s0x];rcases nu with s0x|s0x;linarith only[OA,F,D,Q,B,I,A,un,uv,N,J,hg,hs,rv,lmu,t,y,s0x];obtain s1x|s1x:=h.Bru 31;linarith only[OA,F,D,B,I,A,un,uv,N,J,hg,hk,lmu,t,y,s0x,s1x];linarith only[OA,F,D,B,I,A,un,uv,N,J,hg,hk,rv,lmu,t,y,s0x,s1x];rcases h.fix with s0x|⟨s0x,s0x1,s0x2⟩;rcases h.A8P with s1x|⟨s1x,s1x1,s1x2,s1x3,s1x4,s1x5⟩;linarith only[OA,F,re,I,A,uv,ue,cm,J,hk,rv,hL,l,y,g,s1x]
 have LI:1<=e:=by have:=K;omega
 have Lq:=hv s1x;linarith only[OA,K,F,B,I,ut,uv,ue,cm,J,hk,rv,l,y,g,Lq];linarith only[OA,F,re,I,uv,ue,cm,J,hk,rv,hL,l,y,g,s0x,s0x1]
 have y:=ADd (by have:=h.q.hH;omega);simp only[ALz.spec,ubL,ubM] at y;rcases nu with s0x|s0x;linarith only[OA,K,F,Q,B,I,A,un,uv,N,cm,J,hs,rv,hL,g,y,s0x];rcases uca nuq with s1x|⟨s1x,s1x1⟩;linarith only[OA,F,D,B,I,A,un,uv,cm,J,hk,rv,lmu,g,y,s0x,s1x];rcases h.bucket hg with s2x|⟨s2x,s2x1⟩|⟨s2x,s2x1⟩|⟨s2x,s2x1⟩;linarith only[OA,K,F,B,I,A,uv,ue,cm,J,hk,rv,g,y,s0x,s1x,s2x];linarith only[OA,K,F,B,I,A,uv,ue,J,hk,rv,hL,g,y,s0x,s1x,s2x1];rcases h.fix with s3x|⟨s3x,s3x1,s3x2⟩;rcases h.A8P with s4x|⟨s4x,s4x1,s4x2,s4x3,s4x4,s4x5⟩;linarith only[OA,F,re,I,A,uv,ue,J,hk,rv,hL,y,s1x,s1x1,s2x,s2x1,s4x]
 have M8:1<=e:=by have:=K;omega
 have Ls:=hv s4x;linarith only[OA,K,F,B,I,ut,uv,ue,J,hk,rv,y,s1x,s1x1,s2x,s2x1,Ls];linarith only[OA,F,re,I,uv,ue,J,hk,rv,hL,y,s1x,s1x1,s2x,s2x1,s3x,s3x1];linarith only[OA,K,F,B,I,A,uv,ue,cm,J,hk,rv,hL,y,s0x,s1x,s2x1]
 intro k r e w a H G c b v i p T u z L xT yT h OA hb0 high cost
 have A:=h.q.hv.2
 have B:=h.q.he.2
 have D:=h.KX.Qw.1
 have F:=h.cz
 have I:=h.q.hL
 have J:=h.q.hc
 have K:=h.b0
 have M:=h.so
 have N:=h.bi
 have Q:=h.q.hi
 obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.CC0
 have OA:128<=H:=by unfold ubJ at OA;split at OA<;>omega
 simp only[Ka.X7,Ka.val,zero_mul,mul_zero,add_zero,zero_add]
 have hg:=high.hi
 have ie:=high.src
 obtain ⟨lm,la,lb⟩:=h.AY9 high
 have hw:r+1<=w:=high.hw
 obtain ⟨ADd,hb2,hb3,one,se⟩:=cost;rcases h.bucket hg with g|⟨g,cg⟩|⟨g,cg⟩|⟨g,cg⟩;specialize one g;simp only[Main,ALz.spec,ubL,ubM] at one;rcases one with ⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y⟩|⟨t,y⟩|⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y,_⟩|⟨t,y⟩;linarith only[OA,K,A,B,D,uv,ue,J,F,hg,high.eq,high.w2,lm,la,y,t,l];linarith only[OA,K,A,h.q.ha,B,D,uv,J,F,I,hg,high.eq,high.w2,lm,la,y,t];linarith only[OA,K,A,B,re,M,D,uv,J,F,high.eq,high.w2,lm,la,y,t,l];linarith only[OA,K,A,B,M,ut,uv,av,J,F,I,hg,high.eq,lm,la,y,t];linarith only[OA,K,A,h.q.ha,B,D,uv,J,cm,F,high.eq,high.w2,lm,la,y,t,l];linarith only[OA,K,A,B,M,ut,uv,av,J,F,I,hg,high.eq,lm,la,y,t];rcases h.ubv high with ⟨s0x,s0x1⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩;rcases h.fix with s1x|⟨s1x,s1x1,s1x2⟩;linarith only[OA,N,A,B,uv,av,cm,F,high.w2,high.w5,lm,g,y,t,l,s0x,s1x];linarith only[OA,N,A,B,av,cm,F,high.eq,high.w2,high.w5,lm,g,y,t,l,s0x,s1x1];rcases h.A8P with s1x|⟨s1x,s1x1,s1x2,s1x3,s1x4,s1x5⟩;linarith only[OA,N,A,ut,uv,av,cm,F,ie,high.eq,high.w2,g,y,t,l,s0x2,s1x]
 have LI:1<=e:=by have:=Q;omega
 linarith only[OA,Q,N,B,ut,cm,F,high.eq,high.w2,g,y,t,l,s0x2,s1x,s1x1,s1x5];rcases h.A8P with s1x|⟨s1x,s1x1,s1x2,s1x3,s1x4,s1x5⟩;linarith only[OA,N,B,ut,av,cm,F,high.eq,high.w2,high.w5,lm,g,y,t,l,s0x,s1x]
 have LI:1<=e:=by have:=Q;omega
 linarith only[OA,Q,N,B,ut,cm,F,high.eq,high.w2,high.w5,g,y,t,l,s1x,s1x1,s1x5];linarith only[OA,N,A,ut,cm,F,ie,high.eq,high.w2,high.w5,lm,g,y,t,l,s0x,s0x2];linarith only[OA,N,A,ut,cm,F,ie,high.eq,high.w2,high.w5,lm,g,y,t,l,s0x,s0x2];rcases se g t with ⟨eq7,y7⟩|ge8;simp only at y7;linarith only[OA,K,A,B,M,D,uv,cm,F,I,high.eq,high.w2,lm,la,g,y7,eq7];linarith only[OA,K,A,B,M,D,uv,cm,F,I,high.eq,high.w2,lm,la,g,y,ge8]
 have y:=ADd (by have:=h.q.hH;omega);simp only[ALz.spec,ubL,ubM] at y
 have top:=hb2 g;linarith only[OA,K,A,B,M,D,uv,ue,F,I,high.eq,hw,high.w2,la,g,cg,y]
 have y:=ADd (by have:=h.q.hH;omega);simp only[ALz.spec,ubL,ubM] at y
 have top:=hb3 g;linarith only[OA,K,A,B,M,D,uv,ue,F,I,high.eq,hw,high.w2,la,g,cg,y]
 have y:=ADd (by have:=h.q.hH;omega);simp only[ALz.spec,ubL,ubM] at y;linarith only[OA,K,A,B,M,D,uv,ue,J,cm,F,I,high.eq,high.w2,la,cg,y]
end ProximityPrize.SubmissionBinaryLower.ube.MY
end UnitPriceSiteF128y60
section UnitSiteMargin67
namespace ProximityPrize.SubmissionBinaryLower.ube.MY.uba
open ubQ
set_option maxHeartbeats 2000000
variable {k r e w a H G c b v i p T u z L xT:ℤ}
theorem Dnp (h:uba k r e w a H G c b v i p T u z L xT):
 T<=0 \/(2<=T/\ 5*(8*k-4*w+a+e)-4*T+10*u+48*i-28<=p):=by
 rcases h.fix with t|⟨t,_,_⟩
 .exact .inl t
 exact .inr ⟨t,h.KX.OsV (by omega)⟩
private theorem Lw (q x y z r s t:ℤ)
 (d:0<=q+20*max x (max (min y z) (max r (max (s/6) (t/12))))):
 0<=q+20*x \/(0<=q+20*y/\ 0<=q+20*z) \/0<=q+20*r \/
 0<=6*q+20*s \/0<=12*q+20*t:=by omega
theorem FIl (h:uba k r e w a H 0 c b v i p T u z L xT):
 2<=T \/k<=a-2*w \/
 0<=2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+31+15*a+20*(3*(1-e)+v-2*i) \/
 (0<=2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+31+15*a+20*(a+3*(1-e)+e-4*w)/\
  0<=2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+31+15*a+20*(2*(1-e)+r+1-2*w)) \/
 0<=2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+31+15*a+20*(3*r-2*a+2*(1-e)-e+1) \/
 0<=6*(2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+31+15*a)+20*(-a-12*w+8*r+10*(1-e)-3*e+i+8) \/
 0<=12*(2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+31+15*a)+20*(-4*a-20*w+16*r+19*(1-e)-7*e+16):=by
 rcases h.fix with t|⟨t,_,_⟩
 .right
  rcases h.KX.LXf rfl (le_antisymm t h.KX.Qw.1) with l|d
  .exact .inl l
  right
  apply Lw
  change 0<=2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+31+15*a+20*uct.Eti a w r e i v
  split at d<;>omega
 exact .inl t
end ProximityPrize.SubmissionBinaryLower.ube.MY.uba
end UnitSiteMargin67
section UnitAffineZero68
namespace ProximityPrize.SubmissionBinaryLower.ube.MY.uba
open ubQ
set_option maxHeartbeats 2000000
variable {k r e w a H G c b v i p T u z L xT:ℤ}
private theorem Lx (q x y z r s t:ℤ)
 (d:0<=q+20*max x (max (min y z) (max r (max (s/6) (t/12))))):
 0<=q+20*x \/(0<=q+20*y/\ 0<=q+20*z) \/0<=q+20*r \/
 0<=6*q+20*s \/0<=12*q+20*t:=by omega
theorem ucM (h:uba k r e w a H 0 c b v i p T u z L xT):
 2<=T \/k<=a-2*w \/a<=1 \/
 0<=2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+21+15*a+20*(3*(1-e)+v-2*i) \/
 (0<=2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+21+15*a+20*(a+3*(1-e)+e-4*w)/\
  0<=2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+21+15*a+20*(2*(1-e)+r+1-2*w)) \/
 0<=2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+21+15*a+20*(3*r-2*a+2*(1-e)-e+1) \/
 0<=6*(2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+21+15*a)+20*(-a-12*w+8*r+10*(1-e)-3*e+i+8) \/
 0<=12*(2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+21+15*a)+20*(-4*a-20*w+16*r+19*(1-e)-7*e+16):=by
 rcases h.fix with t|⟨t,_,_⟩
 .right
  rcases h.KX.LXf rfl (le_antisymm t h.KX.Qw.1) with l|d
  .exact .inl l
  right
  by_cases sm:a<=1
  .exact .inl sm
  right
  apply Lx
  change 0<=2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+21+15*a+20*uct.Eti a w r e i v
  split at d<;>omega
 exact .inl t
end ProximityPrize.SubmissionBinaryLower.ube.MY.uba
end UnitAffineZero68
section ZW2Engine
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace ProximityPrize.SubmissionBinaryLower.ZW2
open ProximityPrize.SubmissionBinaryLower.ube.MY
inductive Row:Type
  | nil:Row
  | cons (v:Nat) (neg:Bool) (mag:Nat) (tl:Row):Row
private abbrev r0:Row:=Row.nil
private abbrev rp (v m:Nat) (tl:Row):Row:=Row.cons v false m tl
private abbrev rn (v m:Nat) (tl:Row):Row:=Row.cons v true m tl
def getI:List Int ->Nat ->Int
  | [],_=>0
  | x::_,0=>x
  | _::xs,n+1=>getI xs n
def ACD (env:List Int):Row ->Int
  | .nil=>0
  | .cons v false m tl=>(m:Int)*getI env v+ACD env tl
  | .cons v true m tl=> -(m:Int)*getI env v+ACD env tl
def AF4 (env:List Int):List Row ->Prop
  | []=>True
  | r::rs=>0<=ACD env r/\ AF4 env rs
def Eq3:Int ->Bool
  | .ofNat 0=>true
  | _=>false
def Aiz (v:Nat) (x:Int) (tl:Row):Row:=
  match x with
  | .ofNat 0=>tl
  | .ofNat n=> .cons v false n tl
  | .negSucc n=> .cons v true (Nat.add n 1) tl
def isContra:Row ->Bool
  | .cons 0 true m .nil=>Nat.ble 1 m
  | _=>false
noncomputable def GTu (a:Nat):Row ->Row:=
  @Row.rec (fun _=>Row) .nil (fun u n m _ ih=> .cons u n (Nat.mul a m) ih)
noncomputable def FpR (a:Nat) (r:Row):Row:=
  @Bool.casesOn (fun _=>Row) (Nat.beq a 1) (GTu a r) r
def Buj (u:Nat) (n1:Bool) (am:Nat) (n2:Bool) (bm:Nat) (tl:Row):Row:=
  @Bool.casesOn (fun _=>Row) n1
    (@Bool.casesOn (fun _=>Row) n2
      (.cons u false (Nat.add am bm) tl)
      (@Bool.casesOn (fun _=>Row) (Nat.beq am bm)
        (@Bool.casesOn (fun _=>Row) (Nat.ble bm am)
          (.cons u true (Nat.sub bm am) tl)
          (.cons u false (Nat.sub am bm) tl))
        tl))
    (@Bool.casesOn (fun _=>Row) n2
      (@Bool.casesOn (fun _=>Row) (Nat.beq am bm)
        (@Bool.casesOn (fun _=>Row) (Nat.ble bm am)
          (.cons u false (Nat.sub bm am) tl)
          (.cons u true (Nat.sub am bm) tl))
        tl)
      (.cons u true (Nat.add am bm) tl))
noncomputable def comb (a b:Nat):Row ->Row ->Row:=
  @Row.rec (fun _=>Row ->Row)
    (fun ys=>FpR b ys)
    (fun u n1 m1 xs ih=>
      @Row.rec (fun _=>Row)
        (FpR a (.cons u n1 m1 xs))
        (fun v n2 m2 ys' ihy=>
          @Bool.casesOn (fun _=>Row) (Nat.beq u v)
            (@Bool.casesOn (fun _=>Row) (Nat.ble u v)
              (.cons v n2 (Nat.mul b m2) ihy)
              (.cons u n1 (Nat.mul a m1) (ih (.cons v n2 m2 ys'))))
            (Buj u n1 (Nat.mul a m1) n2 (Nat.mul b m2) (ih ys'))))
noncomputable def coeff (v:Nat):Row ->Nat:=
  @Row.rec (fun _=>Nat) 0 (fun u _ m _ ih=>
    @Bool.casesOn (fun _=>Nat) (Nat.beq u v)
      (@Bool.casesOn (fun _=>Nat) (Nat.ble u v) 0 ih)
      m)
noncomputable def elim (r1 r2:Row) (v:Nat):Row:=
  comb (coeff v r2) (coeff v r1) r1 r2
noncomputable def DIW:List Row ->Nat ->Row:=
  @List.rec Row (fun _=>Nat ->Row) (fun _=> .nil) (fun r _ ih n=>
    @Nat.casesOn (fun _=>Row) n r (fun m=>ih m))
def GX4 (u:Nat):Int:=
  @Bool.casesOn (fun _=>Int) (Nat.beq (Nat.mod u 2) 0)
    (Int.negSucc (Nat.div u 2))
    (Int.ofNat (Nat.div u 2))
def GX3 (code:Nat):Int × Nat:=
  let w:=Nat.mod code 524288
  @Bool.casesOn (fun _=>Int × Nat) (Nat.beq (Nat.mod w 2) 0)
    (GX4 (Nat.div w 2),Nat.div code 524288)
    (GX4 (Nat.mod (Nat.div w 2) 256),Nat.div code 512)
noncomputable def D0l:Nat ->List Row ->Row ->Nat ->Bool:=
  @Nat.rec (fun _=>List Row ->Row ->Nat ->Bool)
    (fun _ acc _=>isContra acc)
    (fun _ ih ASZ acc code=>
      @Bool.casesOn (fun _=>Bool) (Nat.beq code 0)
        (let w:=Nat.mod code 1048576
         @Bool.casesOn (fun _=>Bool) (Nat.beq (Nat.mod w 2) 0)
           (let a:=Nat.mod (Nat.div w 2) 128
            let b:=Nat.mod (Nat.div w 256) 128
            let v:=Nat.mod (Nat.div w 32768) 32
            let r':=elim (DIW ASZ a) (DIW ASZ b) v
            ih (r'::ASZ) r' (Nat.div code 1048576))
           (let b:=Nat.mod (Nat.div w 2) 128
            let v:=Nat.mod (Nat.div w 256) 32
            ih ASZ (elim acc (DIW ASZ b) v) (Nat.div code 8192)))
        (isContra acc))
noncomputable def DPi (ASZ:List Row) (code:Nat):Bool:=
  D0l 64 ASZ (DIW ASZ (Nat.mod code 128)) (Nat.div code 128)
noncomputable def Fku (f:List Row ->Nat ->List Nat ->Option (Nat × List Nat))
    (ASZ:List Row):List (List Row) ->Nat ->List Nat ->Option (Nat × List Nat):=
  @List.rec (List Row) (fun _=>Nat ->List Nat ->Option (Nat × List Nat))
    (fun t ls=>some (t,ls))
    (fun br _ ih t ls=>
      @Option.casesOn (Nat × List Nat) (fun _=>Option (Nat × List Nat))
        (f (br++ASZ) t ls) none (fun p=>ih p.1 p.2))
noncomputable def B48 (K3:Nat ->List (List Row)) (BfZ:Nat ->Int ->List (List Row)):
    Nat ->List Row ->Nat ->List Nat ->Option (Nat × List Nat):=
  @Nat.rec (fun _=>List Row ->Nat ->List Nat ->Option (Nat × List Nat))
    (fun _ _ _=>none)
    (fun _ ih ASZ t ls=>
      let w:=Nat.mod t 256
      let op:=Nat.mod w 4
      @Bool.casesOn (fun _=>Option (Nat × List Nat)) (Nat.beq op 0)
        (@Bool.casesOn (fun _=>Option (Nat × List Nat)) (Nat.beq op 1)
          (@Bool.casesOn (fun _=>Option (Nat × List Nat)) (Nat.beq op 2)
            (let k:=Nat.mod (Nat.div w 4) 16
             let p:=GX3 (Nat.div t 64)
             Fku ih ASZ (BfZ k p.1) p.2 ls)
            (let v:=Nat.mod (Nat.div w 4) 32
             let p:=GX3 (Nat.div t 128)
             let r1:Row:=Aiz 0 p.1 (.cons v true 1 .nil)
             let r2:Row:=Aiz 0 (Int.sub (Int.neg p.1) 1) (.cons v false 1 .nil)
             @Option.casesOn (Nat × List Nat) (fun _=>Option (Nat × List Nat))
               (ih (r1::ASZ) p.2 ls) none (fun q=>ih (r2::ASZ) q.1 q.2)))
          (let did:=Nat.mod (Nat.div w 4) 32
           Fku ih ASZ (K3 did) (Nat.div t 128) ls))
        (@List.casesOn Nat (fun _=>Option (Nat × List Nat)) ls none
          (fun leaf ADd=>
            @Bool.casesOn (fun _=>Option (Nat × List Nat)) (DPi ASZ leaf)
              none (some (Nat.div t 4,ADd)))))
section Sound
def FIE (neg:Bool) (m:Nat):Int:=if neg then -(m:Int) else (m:Int)
theorem FlA (env:List Int) (u:Nat) (n:Bool) (m:Nat) (tl:Row):
    ACD env (.cons u n m tl)=FIE n m*getI env u+ACD env tl:=by
  cases n<;>rfl
theorem AP6 (env:List Int) (v:Nat) (x:Int) (tl:Row):
    ACD env (Aiz v x tl)=x*getI env v+ACD env tl:=by
  match x with
  | .ofNat 0=>change ACD env tl=0*getI env v+ACD env tl;simp
  | .ofNat (_+1)=>rfl
  | .negSucc n=>
    change -((Nat.add n 1:Nat):Int)*getI env v+ACD env tl=_
    simp only [Int.negSucc_eq,Nat.add_eq];push_cast;ring
theorem IZs (env:List Int) (a:Nat):
    ∀ xs:Row,ACD env (GTu a xs)=(a:Int)*ACD env xs
  | .nil=>by simp [GTu,ACD]
  | .cons u false m tl=>by
    change (Nat.mul a m:Int)*getI env u+ACD env (GTu a tl)=_
    rw [IZs env a tl];simp only [ACD,Nat.mul_eq,Nat.cast_mul];ring
  | .cons u true m tl=>by
    change -(Nat.mul a m:Int)*getI env u+ACD env (GTu a tl)=_
    rw [IZs env a tl];simp only [ACD,Nat.mul_eq,Nat.cast_mul];ring
theorem LFf (env:List Int) (a:Nat) (r:Row):
    ACD env (FpR a r)=(a:Int)*ACD env r:=by
  unfold FpR
  cases h:Nat.beq a 1
  . exact IZs env a r
  . have ha:a=1:=Nat.eq_of_beq_eq_true h
    subst ha;simp
theorem ORL (env:List Int) (u:Nat) (n1:Bool) (am:Nat) (n2:Bool) (bm:Nat) (tl:Row):
    ACD env (Buj u n1 am n2 bm tl)=(FIE n1 am+FIE n2 bm)*getI env u+ACD env tl:=by
  unfold Buj FIE
  cases n1<;>cases n2
  . change (Nat.add am bm:Int)*getI env u+ACD env tl=_
    simp only [Bool.false_eq_true,↓reduceIte,Nat.add_eq,Nat.cast_add]
  . dsimp only
    cases h1:Nat.beq am bm
    . cases h2:Nat.ble bm am
      . have hlt:am<bm:=by
          by_contra hle;exact Bool.false_ne_true (h2.symm.trans (Nat.ble_eq.mpr (by omega)))
        change -(Nat.sub bm am:Int)*getI env u+ACD env tl=_
        simp only [Bool.false_eq_true,↓reduceIte,Nat.sub_eq]
        have hc:((bm -am:Nat):Int)=(bm:Int) -(am:Int):=Int.ofNat_sub (by omega)
        rw [hc];ring
      . have hle:bm<=am:=Nat.le_of_ble_eq_true h2
        change (Nat.sub am bm:Int)*getI env u+ACD env tl=_
        simp only [Bool.false_eq_true,↓reduceIte,Nat.sub_eq]
        have hc:((am -bm:Nat):Int)=(am:Int) -(bm:Int):=Int.ofNat_sub hle
        rw [hc];ring
    . have heq:am=bm:=Nat.eq_of_beq_eq_true h1
      subst heq;simp
  . dsimp only
    cases h1:Nat.beq am bm
    . cases h2:Nat.ble bm am
      . have hlt:am<bm:=by
          by_contra hle;exact Bool.false_ne_true (h2.symm.trans (Nat.ble_eq.mpr (by omega)))
        change (Nat.sub bm am:Int)*getI env u+ACD env tl=_
        simp only [Bool.false_eq_true,↓reduceIte,Nat.sub_eq]
        have hc:((bm -am:Nat):Int)=(bm:Int) -(am:Int):=Int.ofNat_sub (by omega)
        rw [hc];ring
      . have hle:bm<=am:=Nat.le_of_ble_eq_true h2
        change -(Nat.sub am bm:Int)*getI env u+ACD env tl=_
        simp only [Bool.false_eq_true,↓reduceIte,Nat.sub_eq]
        have hc:((am -bm:Nat):Int)=(am:Int) -(bm:Int):=Int.ofNat_sub hle
        rw [hc];ring
    . have heq:am=bm:=Nat.eq_of_beq_eq_true h1
      subst heq;simp
  . change -(Nat.add am bm:Int)*getI env u+ACD env tl=_
    simp only [↓reduceIte,Nat.add_eq,Nat.cast_add];ring
theorem Ibz (env:List Int) (a b:Nat):
    ∀ xs ys:Row,ACD env (comb a b xs ys)=(a:Int)*ACD env xs+(b:Int)*ACD env ys
  | .nil,ys=>by change ACD env (FpR b ys)=_;rw [LFf];simp [ACD]
  | .cons u n1 m1 xs,ys=>by
    induction ys with
    | nil=>
      change ACD env (FpR a (.cons u n1 m1 xs))=_
      rw [LFf];simp [ACD]
    | cons v n2 m2 ys' ihy=>
      change ACD env (@Bool.casesOn (fun _=>Row) (Nat.beq u v)
        (@Bool.casesOn (fun _=>Row) (Nat.ble u v)
          (.cons v n2 (Nat.mul b m2) (comb a b (.cons u n1 m1 xs) ys'))
          (.cons u n1 (Nat.mul a m1) (comb a b xs (.cons v n2 m2 ys'))))
        (Buj u n1 (Nat.mul a m1) n2 (Nat.mul b m2) (comb a b xs ys')))=_
      cases h1:Nat.beq u v
      . cases h2:Nat.ble u v
        . rw [FlA,ihy,FlA env v n2 m2 ys']
          cases n2<;>simp only [FIE,Bool.false_eq_true,↓reduceIte,Nat.mul_eq,Nat.cast_mul]<;>ring
        . rw [FlA,Ibz env a b xs (.cons v n2 m2 ys'),FlA env u n1 m1 xs]
          cases n1<;>simp only [FIE,Bool.false_eq_true,↓reduceIte,Nat.mul_eq,Nat.cast_mul]<;>ring
      . have huv:u=v:=Nat.eq_of_beq_eq_true h1
        subst huv
        rw [ORL,Ibz env a b xs ys',FlA env u n1 m1 xs,FlA env u n2 m2 ys']
        cases n1<;>cases n2<;>simp only [FIE,Bool.false_eq_true,↓reduceIte,Nat.mul_eq,Nat.cast_mul]<;>ring
theorem LHK (env:List Int) (r1 r2:Row) (v:Nat)
    (h1:0<=ACD env r1) (h2:0<=ACD env r2):0<=ACD env (elim r1 r2 v):=by
  unfold elim;rw [Ibz]
  exact add_nonneg (mul_nonneg (Int.natCast_nonneg _) h1) (mul_nonneg (Int.natCast_nonneg _) h2)
theorem GSy (env:List Int):∀ (ASZ:List Row) (i:Nat),AF4 env ASZ ->0<=ACD env (DIW ASZ i)
  | [],_,_=>by simp [DIW,ACD]
  | r::_,0,⟨hr,_⟩=>hr
  | _::rs,i+1,⟨_,hrs⟩=>GSy env rs i hrs
theorem CiC (env:List Int):∀ (a b:List Row),AF4 env a ->AF4 env b ->AF4 env (a++b)
  | [],_,_,hb=>hb
  | _::as,b,⟨ha,has⟩,hb=>⟨ha,CiC env as b has hb⟩
theorem LEo (env:List Int) (h0:getI env 0=1) (r:Row)
    (hr:0<=ACD env r) (hc:isContra r=true):False:=by
  match r with
  | .cons 0 true m .nil=>
    have hm:1<=m:=Nat.le_of_ble_eq_true hc
    simp only [ACD,h0,mul_one,add_zero] at hr;omega
  | .nil | .cons 0 false _ _ | .cons (_+1) _ _ _ | .cons 0 true _ (.cons _ _ _ _)=>
    exact Bool.false_ne_true hc
theorem FDD (env:List Int) (h0:getI env 0=1):
    ∀ (n:Nat) (ASZ:List Row) (acc:Row) (code:Nat),
      AF4 env ASZ ->0<=ACD env acc ->D0l n ASZ acc code=true ->False
  | 0,_,acc,_,_,hacc,RI=>LEo env h0 acc hacc RI
  | n+1,ASZ,acc,code,Bfj,hacc,RI=>by
    change (@Bool.casesOn (fun _=>Bool) (Nat.beq code 0)
      (let w:=Nat.mod code 1048576
       @Bool.casesOn (fun _=>Bool) (Nat.beq (Nat.mod w 2) 0)
         (let a:=Nat.mod (Nat.div w 2) 128
          let b:=Nat.mod (Nat.div w 256) 128
          let v:=Nat.mod (Nat.div w 32768) 32
          let r':=elim (DIW ASZ a) (DIW ASZ b) v
          D0l n (r'::ASZ) r' (Nat.div code 1048576))
         (let b:=Nat.mod (Nat.div w 2) 128
          let v:=Nat.mod (Nat.div w 256) 32
          D0l n ASZ (elim acc (DIW ASZ b) v) (Nat.div code 8192)))
      (isContra acc))=true at RI
    cases hz:Nat.beq code 0
    . rw [hz] at RI;dsimp only at RI
      set w:=Nat.mod code 1048576
      cases ht:Nat.beq (Nat.mod w 2) 0
      . rw [ht] at RI;dsimp only at RI
        set a:=Nat.mod (Nat.div w 2) 128
        set b:=Nat.mod (Nat.div w 256) 128
        set v:=Nat.mod (Nat.div w 32768) 32
        have hr':=LHK env (DIW ASZ a) (DIW ASZ b) v
          (GSy env ASZ a Bfj) (GSy env ASZ b Bfj)
        exact FDD env h0 n (elim (DIW ASZ a) (DIW ASZ b) v::ASZ)
          (elim (DIW ASZ a) (DIW ASZ b) v) (Nat.div code 1048576) ⟨hr',Bfj⟩ hr' RI
      . rw [ht] at RI;dsimp only at RI
        exact FDD env h0 n ASZ _ _ Bfj
          (LHK env acc _ _ hacc (GSy env ASZ _ Bfj)) RI
    . rw [hz] at RI;exact LEo env h0 acc hacc RI
theorem HSB (env:List Int) (h0:getI env 0=1) (ASZ:List Row) (code:Nat)
    (Bfj:AF4 env ASZ) (RI:DPi ASZ code=true):False:=
  FDD env h0 64 ASZ _ _ Bfj (GSy env ASZ _ Bfj) RI
theorem IZX (env:List Int)
    (f:List Row ->Nat ->List Nat ->Option (Nat × List Nat))
    (hf:∀ ASZ t ls,AF4 env ASZ ->(f ASZ t ls).isSome=true ->False)
    (ASZ:List Row) (Bfj:AF4 env ASZ):
    ∀ (brs:List (List Row)) (t:Nat) (ls:List Nat),
      (∃ br∈brs,AF4 env br) ->(Fku f ASZ brs t ls).isSome=true ->False
  | [],_,_,⟨_,AEr,_⟩,_=>nomatch AEr
  | br::brs',t,ls,⟨br0,AEr,hbr0⟩,RI=>by
    change (@Option.casesOn (Nat × List Nat) (fun _=>Option (Nat × List Nat))
      (f (br++ASZ) t ls) none (fun p=>Fku f ASZ brs' p.1 p.2)).isSome=true at RI
    cases hm:f (br++ASZ) t ls with
    | none=>rw [hm] at RI;exact Bool.false_ne_true RI
    | some p=>
      rw [hm] at RI
      rcases List.mem_cons.mp AEr with hEq | DFk
      . subst hEq;exact hf (br0++ASZ) t ls (CiC env br0 ASZ hbr0 Bfj) (by rw [hm];rfl)
      . exact IZX env f hf ASZ Bfj brs' p.1 p.2 ⟨br0,DFk,hbr0⟩ RI
theorem CcX (env:List Int) (h0:getI env 0=1)
    (K3:Nat ->List (List Row))
    (DQQ:∀ did,∃ br∈K3 did,AF4 env br)
    (BfZ:Nat ->Int ->List (List Row))
    (hDiv:∀ k val,∃ br∈BfZ k val,AF4 env br):
    ∀ (d:Nat) (ASZ:List Row) (t:Nat) (ls:List Nat),
      AF4 env ASZ ->(B48 K3 BfZ d ASZ t ls).isSome=true ->False
  | 0,_,_,_,_,RI=>Bool.false_ne_true RI
  | d+1,ASZ,t,ls,Bfj,RI=>by
    change (let w:=Nat.mod t 256
      let op:=Nat.mod w 4
      @Bool.casesOn (fun _=>Option (Nat × List Nat)) (Nat.beq op 0)
        (@Bool.casesOn (fun _=>Option (Nat × List Nat)) (Nat.beq op 1)
          (@Bool.casesOn (fun _=>Option (Nat × List Nat)) (Nat.beq op 2)
            (let k:=Nat.mod (Nat.div w 4) 16
             let p:=GX3 (Nat.div t 64)
             Fku (B48 K3 BfZ d) ASZ (BfZ k p.1) p.2 ls)
            (let v:=Nat.mod (Nat.div w 4) 32
             let p:=GX3 (Nat.div t 128)
             let r1:Row:=Aiz 0 p.1 (.cons v true 1 .nil)
             let r2:Row:=Aiz 0 (Int.sub (Int.neg p.1) 1) (.cons v false 1 .nil)
             @Option.casesOn (Nat × List Nat) (fun _=>Option (Nat × List Nat))
               (B48 K3 BfZ d (r1::ASZ) p.2 ls) none
               (fun q=>B48 K3 BfZ d (r2::ASZ) q.1 q.2)))
          (let did:=Nat.mod (Nat.div w 4) 32
           Fku (B48 K3 BfZ d) ASZ (K3 did) (Nat.div t 128) ls))
        (@List.casesOn Nat (fun _=>Option (Nat × List Nat)) ls none
          (fun leaf ADd=>
            @Bool.casesOn (fun _=>Option (Nat × List Nat)) (DPi ASZ leaf)
              none (some (Nat.div t 4,ADd))))).isSome=true at RI
    dsimp only at RI
    set w:=Nat.mod t 256
    set op:=Nat.mod w 4
    cases h0op:Nat.beq op 0
    . rw [h0op] at RI;dsimp only at RI
      cases h1op:Nat.beq op 1
      . rw [h1op] at RI;dsimp only at RI
        cases h2op:Nat.beq op 2
        . rw [h2op] at RI;dsimp only at RI
          exact IZX env (B48 K3 BfZ d)
            (fun p t' ls' hp ho=>CcX env h0 K3 DQQ BfZ hDiv d p t' ls' hp ho)
            ASZ Bfj (BfZ _ _) _ _ (hDiv _ _) RI
        . rw [h2op] at RI;dsimp only at RI
          set v:=Nat.mod (Nat.div w 4) 32
          set p:=GX3 (Nat.div t 128)
          cases hm:B48 K3 BfZ d (Aiz 0 p.1 (.cons v true 1 .nil)::ASZ) p.2 ls with
          | none=>rw [hm] at RI;exact Bool.false_ne_true RI
          | some q=>
            rw [hm] at RI
            rcases le_or_gt (getI env v) p.1 with hle | hgt
            . apply CcX env h0 K3 DQQ BfZ hDiv d
                (Aiz 0 p.1 (.cons v true 1 .nil)::ASZ) p.2 ls
              . refine ⟨?_,Bfj⟩;rw [AP6];dsimp only [ACD];rw [h0];omega
              . rw [hm];rfl
            . apply CcX env h0 K3 DQQ BfZ hDiv d
                (Aiz 0 (Int.sub (Int.neg p.1) 1) (.cons v false 1 .nil)::ASZ) q.1 q.2
              . refine ⟨?_,Bfj⟩
                rw [AP6];dsimp only [ACD];rw [h0]
                have:Int.sub (Int.neg p.1) 1= -p.1 -1:=rfl
                rw [this];omega
              . exact RI
      . rw [h1op] at RI;dsimp only at RI
        exact IZX env (B48 K3 BfZ d)
          (fun p t' ls' hp ho=>CcX env h0 K3 DQQ BfZ hDiv d p t' ls' hp ho)
          ASZ Bfj (K3 _) _ _ (DQQ _) RI
    . rw [h0op] at RI;dsimp only at RI
      cases ls with
      | nil=>exact Bool.false_ne_true RI
      | cons leaf ADd=>
        dsimp only at RI
        cases hl:DPi ASZ leaf
        . rw [hl] at RI;exact Bool.false_ne_true RI
        . exact HSB env h0 ASZ leaf Bfj hl
end Sound
def CL7 (d:Ka) (isZero:Bool):Row:=
  .cons 0 true 1 (
  Aiz 1 (-d.k) (
  Aiz 2 (-d.r) (
  Aiz 3 (-(d.e+if isZero then 0 else d.j)) (
  Aiz 4 (-d.w) (
  Aiz 7 (-d.g) (
  Aiz 8 (-d.c) (
  Aiz 9 (-(d.b -d.n)) (
  Aiz 10 (-d.v) (
  Aiz 11 (-d.n) (
  Aiz 12 (-d.p) (
  Aiz 13 (-(d.t+2*d.a)) (
  Aiz 14 (d.r+d.w+2*d.a) (
  Aiz 15 (-d.z) (
  Aiz 16 (-d.l) (
  Aiz 17 (-d.x) (
  Aiz 18 (-d.s) (
  Aiz 19 (-d.a) .nil)))))))))))))))))
theorem FDO (d:Ka) (isZero:Bool) (k r e w a H G c b v i p T u z L xT yT M yW:Int):
    ACD [1,k,r,e,w,a,H,G,c,b,v,i,p,T,u,z,L,xT,yT,a -a % 2,M,yW] (CL7 d isZero)=
    -(d.X7 k r e w a G c b v i p T u z L xT yT (if isZero then 0 else e)) -1:=by
  unfold CL7
  cases isZero<;>simp only [ACD,AP6,getI,Ka.X7,Ka.val,Bool.false_eq_true,↓reduceIte]<;>ring
def C50:List Row:=[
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
def Dab (pLo:Int) (isEq:Bool):List Row:=
  if isEq then [Aiz 0 (-pLo) (rp 6 1 r0),Aiz 0 (pLo) (rn 6 1 r0)] else [Aiz 0 (-pLo) (rp 6 1 r0)]
def Eq5:List Row:=[
  rp 7 1 r0,rn 7 1 r0,
  rp 0 1 (rn 3 1 (rn 10 1 (rn 11 1 r0))),
  rp 2 1 (rn 3 1 (rn 10 2 (rn 14 2 r0))),
  rp 2 1 (rn 3 1 (rn 4 1 (rn 10 2 (rp 11 1 r0)))),
  rp 1 1 (rn 10 2 (rp 11 1 r0)),
  rp 1 1 (rp 4 1 (rp 11 1 r0)),
  rn 4 2 (rp 5 1 (rp 11 2 r0))
]
def HSo:List Row:=[
  rn 6 1 (rp 7 1 r0),
  rp 3 1 (rn 10 1 (rn 11 1 r0)),
  rp 2 1 (rn 4 1 r0),
  rp 1 2 (rp 2 1 (rn 3 1 (rn 4 2 (rn 9 1 (rn 10 4 (rp 11 4 r0)))))),
  rp 2 1 (rn 7 1 r0),
  rp 2 1 (rn 3 1 (rn 6 1 r0)),
  rp 0 104 (rn 1 40 (rp 2 40 (rp 4 20 (rp 11 155 (rp 12 3 (rp 13 24 (rp 14 12 r0)))))))
]
def HSS:List Row:=[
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
def Epc:List Row:=[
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
def DmO:List Row:=[
  rp 15 1 r0,rn 15 1 r0,rp 16 1 r0,rn 16 1 r0,rp 17 1 r0,rn 17 1 r0,rp 18 1 r0,rn 18 1 r0
]
def HR5:List Row:=[
  rn 6 1 (rp 7 1 r0),
  rp 3 1 (rn 10 1 (rn 11 1 r0)),
  rp 2 1 (rn 4 1 (rp 11 1 r0))
]
def EWd:List (List Row):=[
  [rn 10 1 r0],
  [rn 0 1 (rp 10 1 r0),rp 0 1 (rn 10 1 r0),rn 0 1 (rp 5 1 r0),rp 0 1 (rn 5 1 r0),rn 0 1 (rp 2 1 r0),rn 0 4 (rp 1 2 (rn 4 1 r0)),rn 13 1 r0,rn 14 1 r0]
]
def HSQ:List (List Row):=[
  [rn 10 1 r0],
  [rn 0 1 (rp 10 1 r0),rp 0 1 (rn 10 1 r0),rn 0 1 (rp 5 1 r0),rp 0 1 (rn 5 1 r0),rn 0 2 (rp 2 1 r0),rn 0 4 (rp 1 2 (rn 4 1 r0)),rn 13 1 r0,rn 14 1 r0,
   rp 3 1 r0,rn 3 1 r0,rn 4 1 r0]
]
def HSP:List (List Row):=[
  [rn 10 1 r0],
  [rn 0 1 (rp 10 1 r0),rp 0 1 (rn 10 1 r0),rn 0 1 (rp 5 1 r0),rp 0 1 (rn 5 1 r0),rn 0 2 (rp 2 1 r0),rn 0 4 (rp 1 2 (rn 4 1 r0)),rn 13 1 r0,rn 14 1 r0]
]
def DZu:List (List Row):=[
  [rn 14 1 r0],
  [rn 0 1 (rp 14 1 r0),rn 0 2 (rp 13 1 r0),rn 0 3 (rp 5 1 r0),rn 0 2 (rp 2 1 (rp 11 1 r0)),rn 0 1 (rp 1 1 (rp 11 1 r0))]
]
def Dbh:List (List Row):=[
  [rn 13 1 r0],
  [rn 0 2 (rp 13 1 r0),rn 10 1 r0,rn 1 40 (rn 3 5 (rp 4 20 (rn 5 5 (rp 12 1 (rp 13 18 (rn 14 10 r0))))))]
]
def DZt:List (List Row):=[
  [rn 13 1 r0],
  [rn 0 2 (rp 13 1 r0),rp 0 28 (rn 1 40 (rn 3 5 (rp 4 20 (rn 5 5 (rn 11 48 (rp 12 1 (rp 13 4 (rn 14 10 r0))))))))]
]
def HeM:List (List Row):=[
  [rn 0 2 (rp 13 1 r0),rn 1 40 (rn 3 5 (rp 4 20 (rn 5 5 (rp 12 1 (rp 13 18 (rn 14 10 r0))))))],
  [rn 13 1 r0,rn 1 1 (rn 4 2 (rp 5 1 r0))],
  [rn 13 1 r0,rn 0 1 (rp 1 1 (rp 4 2 (rn 5 1 r0))),rn 2 1 (rn 4 2 (rp 5 2 r0)),rp 0 76 (rn 1 40 (rn 3 5 (rp 4 20 (rp 5 10 (rp 10 20 (rp 11 2 (rp 12 2 r0)))))))],
  [rn 13 1 r0,rn 0 1 (rp 1 1 (rp 4 2 (rn 5 1 r0))),rn 2 1 (rn 4 2 (rp 5 2 r0)),rp 0 76 (rn 1 40 (rn 3 5 (rn 4 60 (rp 5 30 (rp 11 42 (rp 12 2 r0))))))],
  [rn 13 1 r0,rn 0 1 (rp 1 1 (rp 4 2 (rn 5 1 r0))),rn 2 1 (rn 4 2 (rp 5 2 r0)),rp 0 76 (rn 1 40 (rp 2 60 (rn 3 5 (rp 4 20 (rn 5 30 (rp 11 42 (rp 12 2 r0)))))))],
  [rn 13 1 r0,rn 0 1 (rp 1 1 (rp 4 2 (rn 5 1 r0))),rn 2 1 (rn 4 2 (rp 5 2 r0)),rp 0 46 (rn 1 40 (rn 2 40 (rn 3 5 (rn 4 100 (rp 5 80 (rp 11 42 (rp 12 2 r0)))))))],
  [rn 13 1 r0,rn 0 1 (rp 1 1 (rp 4 2 (rn 5 1 r0))),rn 2 1 (rn 4 2 (rp 5 2 r0)),rp 0 36 (rn 1 40 (rn 2 40 (rn 3 5 (rn 4 80 (rp 5 70 (rp 11 42 (rp 12 2 r0)))))))]
]
def HeK:List (List Row):=[
  [rp 4 1 r0],
  [rn 0 1 (rn 4 1 r0),rp 1 1 (rp 4 1 (rn 10 1 r0))]
]
def HUM:List (List Row):=[
  [rp 0 33 (rn 1 8 (rn 3 1 (rp 4 4 (rn 5 1 (rp 11 31 r0)))))],
  [rn 0 2 (rp 13 1 r0),rn 1 40 (rn 3 5 (rp 4 20 (rn 5 5 (rp 12 1 (rp 13 18 (rn 14 10 r0))))))],
  [rp 0 104 (rn 1 40 (rp 2 40 (rn 3 5 (rp 4 20 (rn 5 15 (rp 11 93 (rp 12 3 r0)))))))]
]
def Dz3:List (List Row):=[
  [rp 6 1 (rn 7 1 r0),rn 6 1 (rp 7 1 r0)],
  [rp 6 2 (rn 7 1 r0),rn 6 2 (rp 7 1 r0),rp 7 1 (rn 8 1 r0),rn 7 1 (rp 8 1 r0)],
  [rp 6 3 (rn 7 1 r0),rn 6 3 (rp 7 1 r0),rn 7 2 (rp 8 3 r0)],
  [rn 6 4 (rp 7 1 r0),rn 6 4 (rp 8 1 r0)]
]
def Frr:List (List Row):=[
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
def Frs:List (List Row):=[
  [rn 0 2 (rp 13 1 r0),rn 1 40 (rn 3 5 (rp 4 20 (rn 5 5 (rp 12 1 (rp 13 18 (rn 14 10 r0))))))],
  [rp 0 1 (rn 5 1 r0)],
  [rn 13 1 r0,rn 0 2 (rp 5 1 r0),rp 0 1 (rp 2 2 (rn 3 2 (rn 4 1 (rn 5 1 (rn 10 1 (rp 11 2 r0)))))),
   rp 0 41 (rn 1 40 (rp 2 40 (rn 5 10 (rp 11 42 (rp 12 2 r0)))))],
  [rn 13 1 r0,rn 0 2 (rp 5 1 r0),rn 0 1 (rn 2 2 (rp 3 2 (rp 4 1 (rp 5 1 (rp 10 1 (rn 11 2 r0)))))),
   rp 0 21 (rn 1 40 (rp 3 40 (rp 4 20 (rp 5 10 (rp 10 20 (rp 11 2 (rp 12 2 r0)))))))]
]
def Fon:List (List Row):=[
  [rn 0 2 (rp 13 1 r0)],
  [rn 0 1 (rp 11 1 r0)],
  [rp 0 1 (rn 5 1 r0)],
  [rp 3 1 r0,rn 3 1 r0],
  [rp 2 2 (rn 4 1 (rn 5 1 r0))],
  [rp 0 152 (rn 1 80 (rp 2 90 (rn 4 5 (rn 5 40 (rp 12 4 r0)))))]
]
def HUP:List (List Row):=[
  [rn 0 2 (rp 13 1 r0)],
  [rn 1 1 (rn 4 2 (rp 5 1 r0))],
  [rn 3 1 r0],
  [rp 2 2 (rn 5 1 r0)]
]
def HUQ:List (List Row):=[
  [rn 0 2 (rp 13 1 r0)],
  [rn 1 1 (rn 4 2 (rp 5 1 r0))],
  [rp 0 76 (rn 1 40 (rn 3 50 (rp 4 20 (rp 5 10 (rp 10 20 (rp 11 2 (rp 12 2 r0)))))))],
  [rp 0 76 (rn 1 40 (rn 3 30 (rn 4 60 (rp 5 30 (rp 11 42 (rp 12 2 r0)))))),
   rp 0 76 (rn 1 40 (rp 2 20 (rn 3 30 (rn 4 20 (rp 5 10 (rp 11 42 (rp 12 2 r0)))))))],
  [rp 0 76 (rn 1 40 (rp 2 60 (rn 3 50 (rp 4 20 (rn 5 30 (rp 11 42 (rp 12 2 r0)))))))],
  [rp 0 456 (rn 1 240 (rp 2 160 (rn 3 200 (rn 4 120 (rp 5 40 (rp 11 272 (rp 12 12 r0)))))))],
  [rp 0 892 (rn 1 480 (rp 2 320 (rn 3 400 (rn 4 160 (rp 5 40 (rp 11 504 (rp 12 24 r0)))))))]
]
def HeN:List (List Row):=[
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
def Odg (m:ALz):List (List Row):=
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
    let sp:=m.spec
    [
      [rp 1 1 (rn 2 1 (rp 4 1 r0)),rn 1 1 (rp 2 1 (rn 4 1 r0)),rp 16 1 r0,rp 17 1 r0,rp 18 1 r0],
      [rp 1 1 (rn 2 1 (rp 4 1 r0)),rn 1 1 (rp 2 1 (rn 4 1 r0)),rp 16 1 r0,rp 17 1 r0,rn 6 1 (rp 15 1 r0),Aiz 6 (-sp.zero) (rp 18 1 r0)],
      [rp 1 4 (rn 2 4 (rp 4 4 (rn 6 1 r0))),rn 1 4 (rp 2 4 (rn 4 4 (rp 6 1 r0))),Aiz 6 (-sp.one) (rp 18 1 r0)],
      [rp 1 4 (rn 2 4 (rp 4 4 (rn 6 1 r0))),rn 1 4 (rp 2 4 (rn 4 4 (rp 6 1 r0))),rn 6 1 (rp 15 1 r0),Aiz 6 (-sp.zero) (rp 18 1 r0)],
      [rp 1 4 (rn 2 4 (rp 4 4 (rn 6 2 r0))),Aiz 6 (-sp.low) (rp 18 1 r0)],
      [rp 1 4 (rn 2 4 (rp 4 4 (rp 6 1 r0))),rn 1 4 (rp 2 4 (rn 4 4 (rn 6 1 r0))),rp 6 1 (rp 17 1 r0),Aiz 6 (-sp.minus) (rp 18 1 r0)],
      [rp 1 4 (rn 2 4 (rp 4 4 (rp 6 1 r0))),rn 1 4 (rp 2 4 (rn 4 4 (rn 6 1 r0))),rn 6 1 (rp 15 1 r0),Aiz 6 (-sp.zero) (rp 18 1 r0)],
      [rn 1 4 (rp 2 4 (rn 4 4 (rn 6 2 r0))),Aiz 1 (-4*sp.penalty) (Aiz 2 (4*sp.penalty) (Aiz 4 (-4*sp.penalty) (Aiz 6 (-sp.low) (rp 18 1 r0))))]
    ]
def OiB (m:ALz):List (List Row):=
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
    let sp:=m.spec
    [
      [rn 1 4 (rp 2 4 (rn 4 4 r0)),Aiz 1 (-4*sp.penalty) (Aiz 2 (4*sp.penalty) (Aiz 4 (-4*sp.penalty) (Aiz 6 (-sp.low) (rp 18 1 r0))))],
      [rp 1 4 (rn 2 4 (rp 4 4 r0)),rn 1 4 (rp 2 4 (rn 4 4 (rp 6 1 r0))),Aiz 6 (-sp.low) (rp 18 1 r0)],
      [rp 1 4 (rn 2 4 (rp 4 4 (rn 6 2 r0))),rn 1 4 (rp 2 4 (rn 4 4 (rp 6 2 r0))),rp 16 1 r0,Aiz 6 (-sp.low) (rp 18 1 r0)],
      [rp 1 4 (rn 2 4 (rp 4 4 (rn 6 3 r0))),Aiz 6 (-sp.low) (rp 18 1 r0)]
    ]
def GWK:List (List Row):=[
  [rp 2 1 (rn 7 2 (rp 11 1 r0))],
  [rp 2 1 (rp 4 1 (rn 5 1 (rn 7 2 r0)))]
]
def FnA:List (List Row):=[
  [rn 1 4 (rp 2 4 (rn 4 4 (rp 6 1 r0)))],
  [rp 1 4 (rn 2 4 (rp 4 4 (rn 6 2 r0))),rn 1 4 (rp 2 4 (rn 4 4 (rp 6 2 r0))),rp 16 1 r0],
  [rp 1 4 (rn 2 4 (rp 4 4 (rn 6 3 r0)))]
]
def Fl1:List (List Row):=[
  [rp 1 1 (rn 2 1 (rp 4 1 r0))],
  [rp 1 1 (rp 4 2 (rn 5 1 (rn 7 2 r0)))],
  [rp 1 2 (rn 2 1 (rp 4 2 (rn 7 2 (rp 11 1 r0))))]
]
def FHf:List (List Row):=[
  [rn 0 1 (rn 1 4 (rp 2 4 (rn 4 4 (rp 6 1 r0))))],
  [rn 0 1 (rp 1 4 (rn 2 4 (rp 4 4 (rn 6 1 r0))))],
  [rp 17 1 r0],
  [rn 6 2 (rp 7 1 r0)]
]
def GUS:List (List Row):=[
  [rp 2 4 (rp 4 4 (rn 5 4 (rn 7 8 (rp 20 1 r0))))],
  [rp 2 2 (rn 7 4 (rp 11 2 (rp 20 1 r0)))]
]
def GTW:List (List Row):=[
  [rn 6 1 (rp 7 4 (rn 20 1 r0))],
  [rn 7 4 (rp 16 1 r0),rn 7 4 (rp 20 1 r0)]
]
def Odf (m:ALz):List (List Row):=
  let sp:=m.spec
  [
    [rp 6 1 (rn 7 1 r0),rn 6 1 (rp 7 1 r0),rp 6 1 (rn 20 1 r0),Aiz 6 (-sp.BdK) (rp 18 1 r0)],
    [rp 6 1 (rn 7 1 r0),rn 6 1 (rp 7 1 r0),rp 6 2 (rn 20 1 r0),rn 6 2 (rp 16 1 r0),rp 17 1 r0,Aiz 6 (-sp.CDK) (rp 18 1 r0)],
    [rp 6 1 (rn 7 1 r0),rn 6 1 (rp 7 1 r0),rp 6 3 (rn 20 1 r0),rn 6 2 (rp 16 1 r0),rn 6 1 (rp 17 1 r0),Aiz 6 (-sp.Dbw) (rp 18 1 r0)],
    [rp 6 1 (rn 7 1 r0),rn 6 1 (rp 7 1 r0),rn 6 4 (rp 16 1 r0),rn 6 3 (rp 17 1 r0),Aiz 6 (-sp.Doh) (rp 18 1 r0)],
    [rn 6 2 (rp 7 1 r0),Aiz 6 (-sp.ADd) (rp 18 1 (Aiz 20 (-sp.DQa) r0))]
  ]
def OTR (m:ALz):List (List Row):=
  let sp:=m.spec
  let M5:Int:=match m with | .g=>8 | .f=>9 | _=>6
  [
    [rp 6 1 (rn 7 1 r0),rn 6 1 (rp 7 1 r0),rp 1 4 (rn 2 4 (rp 4 4 r0)),rn 1 4 (rp 2 4 (rn 4 4 r0)),rp 16 1 r0,rp 6 1 (rp 17 1 r0),Aiz 6 (-sp.FKb) (rp 18 1 r0)],
    [rp 6 1 (rn 7 1 r0),rn 6 1 (rp 7 1 r0),rp 1 4 (rn 2 4 (rp 4 4 (rn 6 1 r0))),rn 1 4 (rp 2 4 (rn 4 4 (rp 6 1 r0))),rp 17 1 r0,Aiz 6 (-sp.FKc) (rp 18 1 r0)],
    [rp 6 1 (rn 7 1 r0),rn 6 1 (rp 7 1 r0),rp 1 4 (rn 2 4 (rp 4 4 (rn 6 2 r0))),rn 1 4 (rp 2 4 (rn 4 4 (rp 6 2 r0))),rp 16 1 r0,Aiz 6 (-sp.FKd) (rp 18 1 r0)],
    [rp 6 1 (rn 7 1 r0),rn 6 1 (rp 7 1 r0),rp 1 4 (rn 2 4 (rp 4 4 (rn 6 3 r0))),rn 1 4 (rp 2 4 (rn 4 4 (rp 6 3 r0))),Aiz 6 (-sp.FKe) (rp 18 1 r0)],
    [rp 6 1 (rn 7 1 r0),rn 6 1 (rp 7 1 r0),rp 1 4 (rn 2 4 (rp 4 4 (rn 6 4 r0))),rn 1 4 (rp 2 4 (rn 4 4 (rp 6 4 r0))),rp 16 1 r0,rp 6 1 (rp 17 1 r0),Aiz 6 (-sp.FKf) (rp 18 1 r0)],
    [rp 6 1 (rn 7 1 r0),rn 6 1 (rp 7 1 r0),rp 1 4 (rn 2 4 (rp 4 4 (rn 6 5 r0))),rn 1 4 (rp 2 4 (rn 4 4 (rp 6 5 r0))),rp 17 1 r0,Aiz 6 (-sp.FKg) (rp 18 1 r0)],
    [rp 6 1 (rn 7 1 r0),rn 6 1 (rp 7 1 r0),rp 1 4 (rn 2 4 (rp 4 4 (rn 6 6 r0))),rn 1 4 (rp 2 4 (rn 4 4 (rp 6 6 r0))),rp 16 1 r0,Aiz 6 (-sp.FKh) (rp 18 1 r0)],
    [rp 6 1 (rn 7 1 r0),rn 6 1 (rp 7 1 r0),rp 1 4 (rn 2 4 (rp 4 4 (rn 6 7 r0))),rn 1 4 (rp 2 4 (rn 4 4 (rp 6 7 r0))),Aiz 6 (-sp.D29) (rp 18 1 r0),Aiz 6 (M5) (rp 18 1 r0)],
    [rp 6 1 (rn 7 1 r0),rn 6 1 (rp 7 1 r0),rp 1 4 (rn 2 4 (rp 4 4 (rn 6 8 r0))),Aiz 6 (-sp.D29) (rp 18 1 r0)],
    [rp 6 2 (rn 7 1 r0),rn 6 2 (rp 7 1 r0),rp 7 1 (rn 8 1 r0),rn 7 1 (rp 8 1 r0),Aiz 6 (-sp.ADd) (rp 18 1 r0)],
    [rp 6 3 (rn 7 1 r0),rn 6 3 (rp 7 1 r0),rn 7 2 (rp 8 3 r0),Aiz 6 (-sp.ADd) (rp 18 1 r0)],
    [rn 6 4 (rp 7 1 r0),rn 6 4 (rp 8 1 r0),Aiz 6 (-sp.ADd) (rp 18 1 r0)]
  ]
def Etk:List (List Row):=[
  [rn 0 1 (rp 6 2 (rn 7 1 r0))],
  [rn 0 1 (rn 6 2 (rp 7 1 r0))],
  [rn 1 4 (rp 2 4 (rn 4 4 (rp 6 9 r0)))],
  [rp 1 4 (rn 2 4 (rp 4 4 (rn 6 10 r0))),rn 1 4 (rp 2 4 (rn 4 4 (rp 6 10 r0))),rp 16 1 r0],
  [rp 1 4 (rn 2 4 (rp 4 4 (rn 6 11 r0)))]
]
def Etl:List (List Row):=[
  [rn 0 1 (rp 6 3 (rn 7 1 r0))],
  [rn 0 1 (rn 6 3 (rp 7 1 r0))],
  [rn 1 4 (rp 2 4 (rn 4 4 (rp 6 15 r0)))],
  [rp 1 4 (rn 2 4 (rp 4 4 (rn 6 16 r0))),rn 1 4 (rp 2 4 (rn 4 4 (rp 6 16 r0))),rp 16 1 r0,rp 6 1 (rp 17 1 r0)],
  [rp 1 4 (rn 2 4 (rp 4 4 (rn 6 17 r0)))]
]
def LdB:List (List Row):=[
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
def IeL:List (List Row):=[
  [rn 0 2 (rp 13 1 r0),rn 1 40 (rn 3 5 (rp 4 20 (rn 5 5 (rp 12 1 (rp 13 18 (rn 14 10 r0))))))],
  [rn 0 1 (rp 5 1 r0),rp 0 1 (rn 5 1 r0)],
  [rn 13 1 r0,rp 0 1 (rp 2 2 (rn 3 2 (rn 4 1 (rn 5 1 (rn 10 1 (rp 11 2 r0)))))),rp 0 41 (rn 1 40 (rp 2 40 (rn 5 10 (rp 11 42 (rp 12 2 r0)))))],
  [rn 13 1 r0,rn 0 1 (rn 2 2 (rp 3 2 (rp 4 1 (rp 5 1 (rp 10 1 (rn 11 2 r0)))))),rp 0 21 (rn 1 40 (rp 3 40 (rp 4 20 (rp 5 10 (rp 10 20 (rp 11 2 (rp 12 2 r0)))))))]
]
def HeL:List (List Row):=[
  [rn 1 4 (rp 2 4 (rn 4 4 (rp 6 4 r0)))],
  [rp 1 4 (rn 2 4 (rp 4 4 (rn 6 6 r0))),rn 1 4 (rp 2 4 (rn 4 4 (rp 6 6 r0)))],
  [rp 1 4 (rn 2 4 (rp 4 4 (rn 6 8 r0)))]
]
def CRA (K2:Int) (hasHighEq hasStep66:Bool) (k:Nat) (val:Int):List (List Row):=
  match k with
  | 0=>[[Aiz 0 (2*val) (rn 2 1 (rp 3 1 r0))],[Aiz 0 (-2*(val+1)) (rp 2 1 (rn 3 1 r0))]]
  | 1=>[[Aiz 0 (4*val) (rn 13 1 (rp 14 2 r0))],[Aiz 0 (-4*(val+1)) (rp 13 1 (rn 14 2 r0))]]
  | 2=>[[Aiz 0 (16*val) (rn 6 1 r0)],[Aiz 0 (-16*(val+1)) (rp 6 1 r0)]]
  | 3=>[[Aiz 0 (2*val) (rn 19 1 r0)],[Aiz 0 (-2*(val+1)) (rp 19 1 r0)]]
  | 4=>
    if Eq3 K2 then [[]] else
    [[Aiz 1 (-K2) (Aiz 2 (K2) (Aiz 4 (-K2) (Aiz 6 (val) r0)))],
     [Aiz 1 (K2) (Aiz 2 (-K2) (Aiz 4 (K2) (Aiz 6 (-(val+1)) r0)))]]
  | 5=>
    if hasStep66 then
      [[rp 2 4 (rn 4 5 (rp 7 4 (rp 11 7 (rp 13 2 r0))))],
       [Aiz 0 (4*val) (rn 5 1 r0)],
       [Aiz 0 (-(4*val+4)) (rp 5 1 r0)]]
    else [[]]
  | 6=>
    if Eq3 K2 then [[]] else
    [[Aiz 0 (4*val) (rn 1 1 (rp 2 1 (rn 4 1 r0)))],[Aiz 0 (-4*(val+1)) (rp 1 1 (rn 2 1 (rp 4 1 r0)))]]
  | 7=>
    if Eq3 K2 then [[]] else
    [[Aiz 0 (2*val) (rn 1 1 (rp 3 1 (rn 4 1 r0)))],[Aiz 0 (-2*(val+1)) (rp 1 1 (rn 3 1 (rp 4 1 r0)))]]
  | 8=>[[Aiz 0 (2*val) (rn 2 1 (rp 3 1 (rp 7 1 r0)))],[Aiz 0 (-2*(val+1)) (rp 2 1 (rn 3 1 (rn 7 1 r0)))]]
  | 9=>[[Aiz 0 (2*val) (rn 2 3 (rp 3 1 (rp 7 2 r0)))],[Aiz 0 (-2*(val+1)) (rp 2 3 (rn 3 1 (rn 7 2 r0)))]]
  | 10=>
    if hasHighEq then
      [[Aiz 0 (4*val) (rp 2 1 (rn 3 2 (rn 4 1 (rp 5 1 r0))))],[Aiz 0 (-4*(val+1)) (rn 2 1 (rp 3 2 (rp 4 1 (rn 5 1 r0))))]]
    else [[]]
  | 11=>
    if hasHighEq && !Eq3 K2 then
      [[Aiz 0 (4*val) (rn 1 1 (rn 3 2 (rn 5 1 r0)))],[Aiz 0 (-4*(val+1)) (rp 1 1 (rp 3 2 (rp 5 1 r0)))]]
    else [[]]
  | 12=>
    if hasHighEq then
      [[Aiz 0 (2*val) (rp 2 2 (rn 3 3 (rn 4 1 (rp 5 1 r0))))],[Aiz 0 (-2*(val+1)) (rn 2 2 (rp 3 3 (rp 4 1 (rn 5 1 r0))))]]
    else [[]]
  | 13=>[[Aiz 0 (16*val) (rn 7 1 r0)],[Aiz 0 (-16*(val+1)) (rp 7 1 r0)]]
  | _=>[[]]
def HUV (m:ALz) (did:Nat):List (List Row):=
  match did with
  | 0=>HSQ
  | 1=>DZu
  | 2=>Dbh
  | 3=>DZt
  | 4=>HeM
  | 5=>HeK
  | 6=>HUM
  | 7=>HUP
  | 8=>HUQ
  | 9=>HeN
  | 10=>Odg m
  | 11=>LdB
    | _=>[[]]
def Ih9 (m:ALz) (did:Nat):List (List Row):=
  match did with
  | 0=>EWd
  | 1=>DZu
  | 2=>Dbh
  | 3=>DZt
  | 4=>Dz3
  | 5=>GWK
  | 6=>FnA
  | 7=>OiB m
  | 8=>match m with | .g | .f=>Fl1 | _=>[[]]
  | 9=>match m with | .g=>FHf | _=>[[]]
  | _=>[[]]
def IeR (m:ALz) (did:Nat):List (List Row):=
  match did with
  | 0=>HSP
  | 1=>DZu
  | 2=>Dbh
  | 3=>DZt
  | 4=>Dz3
  | 5=>GUS
  | 6=>GTW
  | 7=>Odf m
  | _=>[[]]
def IeQ (m:ALz) (did:Nat):List (List Row):=
  match did with
  | 0=>EWd
  | 1=>DZu
  | 2=>Dbh
  | 3=>DZt
  | 4=>Dz3
  | 5=>Frr
  | 6=>Frs
  | 7=>Fon
  | 8=>OTR m
  | 9=>Etk
  | 10=>Etl
  | 11=>IeL
  | _=>[[]]
def HSR (did:Nat):List (List Row):=
  if Nat.beq did 12 then HeL else HUV .even did
def Iaa (did:Nat):List (List Row):=
  match did with
  | 0=>EWd
  | 1=>DZu
  | 2=>Dbh
  | 3=>DZt
  | 4=>Dz3
  | 5=>HeL
  | _=>[[]]
def Iao (did:Nat):List (List Row):=
  match did with
  | 0=>EWd
  | 1=>DZu
  | 2=>Dbh
  | 3=>DZt
  | 4=>Dz3
  | 5=>Frr
  | 6=>Frs
  | 7=>Fon
  | 8=>IeL
  | 9=>HeL
  | _=>[[]]
noncomputable def LFd (m:ALz) (pLo:Int) (isEq:Bool) (d:Ka)
    (tz:Nat) (lz:List Nat) (tf:Nat) (lf:List Nat)
    (tn:Nat) (ln:List Nat) (tm:Nat) (lm:List Nat):Bool:=
  let lv:=Dab pLo isEq
  let pZ:=CL7 d true::(Eq5++lv++C50)
  let pF:=CL7 d false::(HSo++lv++C50)
  let pN:=CL7 d false::(HSS++lv++C50)
  let pM:=CL7 d false::(Epc++lv++C50)
  (B48 (HUV m) (CRA 4 false false) 48 pZ tz lz).isSome &&
  (B48 (Ih9 m) (CRA 4 false false) 48 pF tf lf).isSome &&
  (B48 (IeR m) (CRA 0 false false) 48 pN tn ln).isSome &&
  (B48 (IeQ m) (CRA 4 true false) 48 pM tm lm).isSome
noncomputable def Fj7 (pLo:Int) (isEq:Bool) (d:Ka)
    (tz:Nat) (lz:List Nat) (ts:Nat) (ls:List Nat) (tm:Nat) (lm:List Nat):Bool:=
  let lv:=Dab pLo isEq
  let pZ:=CL7 d true::(DmO++Eq5++lv++C50)
  let pS:=CL7 d false::(DmO++HR5++lv++C50)
  let pM:=CL7 d false::(DmO++Epc++lv++C50)
  (B48 HSR (CRA 2 false false) 48 pZ tz lz).isSome &&
  (B48 Iaa (CRA 2 false false) 48 pS ts ls).isSome &&
  (B48 Iao (CRA 2 true true) 48 pM tm lm).isSome
section Bridge
private theorem m0 {α:Type} {a:α} {l:List α}:a∈a::l:= .head _
private theorem mt {α:Type} {a b:α} {l:List α} (h:a∈l):a∈b::l:= .tail _ h
private theorem K5 {k r e w a H G c b v i p T u z L xT yT M yW:Int}
    (h:uba k r e w a H G c b v i p T u z L xT):
    AF4 [1,k,r,e,w,a,H,G,c,b,v,i,p,T,u,z,L,xT,yT,a -a % 2,M,yW] C50:=by
  obtain ⟨⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,TD,Qr,UJ,yR⟩,Zl,vX,YF,Vd,Qe,Wr,W3,Pb,YH,h23,h24,h25,h26,h27,h28,h29,h30,h31,h32,h33⟩:=h.udq
  have h34:=h.oddLimit;have h35:=h.q.hH
  dsimp only [C50,AF4,ACD,getI]
  exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,
         by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,
         by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,
         by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,
         by omega,by omega,by omega,by omega,trivial⟩
private theorem K6 {k r e w a H G c b v i p T u z L xT yT M yW pLo P:Int} {isEq:Bool}
    (Gp2:ubJ P H) (hp:if isEq then P=pLo/\ P ≠ 2048 else pLo<=P):
    AF4 [1,k,r,e,w,a,H,G,c,b,v,i,p,T,u,z,L,xT,yT,a -a % 2,M,yW] (Dab pLo isEq):=by
  unfold Dab ubJ at*
  cases isEq
  . simp only [Bool.false_eq_true,↓reduceIte,AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat] at*
    split at Gp2<;>exact ⟨by omega,trivial⟩
  . simp only [↓reduceIte,AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat] at*
    rw [if_neg hp.2] at Gp2
    exact ⟨by omega,by omega,trivial⟩
private theorem K4 {k r e w a H G c b v i p T u z L xT yT M yW K2:Int} {hasHighEq hasStep66:Bool}
    (h:uba k r e w a H G c b v i p T u z L xT)
    (hhb:K2=0 \/((K2=4 \/K2=2)/\ H∣K2*(k -r+w)))
    (L7:hasHighEq=true ->w=2*G+a -r)
    (Lo:hasStep66=true ->∀ val:Int,5*w<=4*G+4*r+7*i+2*T \/a<=4*val \/4*val+4<=a):
    ∀ (dk:Nat) (val:Int),
      ∃ br∈CRA K2 hasHighEq hasStep66 dk val,
        AF4 [1,k,r,e,w,a,H,G,c,b,v,i,p,T,u,z,L,xT,yT,a -a % 2,M,yW] br
  | 0,val=>by
    rcases h.Bru val with hL | hR
    . exact ⟨_,m0,by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,trivial⟩⟩
    . exact ⟨_,mt m0,by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,trivial⟩⟩
  | 1,val=>by
    rcases h.Gbj val with hL | hR
    . exact ⟨_,m0,by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,trivial⟩⟩
    . exact ⟨_,mt m0,by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,trivial⟩⟩
  | 2,val=>by
    rcases h.EIq val with hL | hR
    . exact ⟨_,m0,by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,trivial⟩⟩
    . exact ⟨_,mt m0,by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,trivial⟩⟩
  | 3,val=>by
    rcases CyU a val with hL | hR
    . exact ⟨_,m0,by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,trivial⟩⟩
    . exact ⟨_,mt m0,by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,trivial⟩⟩
  | 4,val=>by
    simp only [CRA]
    by_cases hz:Eq3 K2=true
    . rw [if_pos hz];exact ⟨[],m0,trivial⟩
    . rw [if_neg hz]
      have hnz:K2 ≠ 0:=by intro h0;subst h0;exact hz rfl
      have hdiv:H∣K2*(k -r+w):=(hhb.resolve_left hnz).2
      have hH:0<H:=by have:=h.q.hH;omega
      rcases ubV hdiv hH val with hL | hR
      . exact ⟨_,m0,by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by linarith only [hL],trivial⟩⟩
      . exact ⟨_,mt m0,by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by linarith only [hR],trivial⟩⟩
  | 5,val=>by
    simp only [CRA]
    by_cases hs:hasStep66=true
    . rw [if_pos hs]
      rcases Lo hs val with hA | hB | hC
      . exact ⟨_,m0,by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,trivial⟩⟩
      . exact ⟨_,mt m0,by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,trivial⟩⟩
      . exact ⟨_,mt (mt m0),by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,trivial⟩⟩
    . rw [if_neg hs];exact ⟨[],m0,trivial⟩
  | 6,val=>by
    simp only [CRA]
    by_cases hz:Eq3 K2=true
    . rw [if_pos hz];exact ⟨[],m0,trivial⟩
    . rw [if_neg hz]
      have hnz:K2 ≠ 0:=by intro h0;subst h0;exact hz rfl
      obtain ⟨hm,hdiv⟩:=hhb.resolve_left hnz
      have L6:(4:Int)∣k -r+w:=by
        obtain ⟨q,hq⟩:=dvd_trans h.hd hdiv
        rcases hm with rfl | rfl
        . exact ⟨q,by omega⟩
        . exact ⟨2*q,by omega⟩
      rcases ubV L6 (by decide) val with hL | hR
      . exact ⟨_,m0,by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,trivial⟩⟩
      . exact ⟨_,mt m0,by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,trivial⟩⟩
  | 7,val=>by
    simp only [CRA]
    by_cases hz:Eq3 K2=true
    . rw [if_pos hz];exact ⟨[],m0,trivial⟩
    . rw [if_neg hz]
      have hnz:K2 ≠ 0:=by intro h0;subst h0;exact hz rfl
      obtain ⟨hm,hdiv⟩:=hhb.resolve_left hnz
      have L6:(4:Int)∣k -r+w:=by
        obtain ⟨q,hq⟩:=dvd_trans h.hd hdiv
        rcases hm with rfl | rfl
        . exact ⟨q,by omega⟩
        . exact ⟨2*q,by omega⟩
      have hhp:=h.q.hp
      have hd:(2:Int)∣k+w -e:=by omega
      rcases ubV hd (by decide) val with hL | hR
      . exact ⟨_,m0,by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,trivial⟩⟩
      . exact ⟨_,mt m0,by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,trivial⟩⟩
  | 8,val=>by
    have K8:(16:Int)∣G:=dvd_trans h.hd h.hg
    have hhp:=h.q.hp
    have hd:(2:Int)∣r -G -e:=by omega
    rcases ubV hd (by decide) val with hL | hR
    . exact ⟨_,m0,by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,trivial⟩⟩
    . exact ⟨_,mt m0,by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,trivial⟩⟩
  | 9,val=>by
    have K8:(16:Int)∣G:=dvd_trans h.hd h.hg
    have hhp:=h.q.hp
    have hd:(2:Int)∣3*r -2*G -e:=by omega
    rcases ubV hd (by decide) val with hL | hR
    . exact ⟨_,m0,by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,trivial⟩⟩
    . exact ⟨_,mt m0,by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,trivial⟩⟩
  | 10,val=>by
    simp only [CRA]
    by_cases hq:hasHighEq=true
    . rw [if_pos hq]
      have K8:(16:Int)∣G:=dvd_trans h.hd h.hg
      have hhp:=h.q.hp
      have heq:=L7 hq
      have hd:(4:Int)∣w -r -a+2*e:=by omega
      rcases ubV hd (by decide) val with hL | hR
      . exact ⟨_,m0,by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,trivial⟩⟩
      . exact ⟨_,mt m0,by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,trivial⟩⟩
    . rw [if_neg hq];exact ⟨[],m0,trivial⟩
  | 11,val=>by
    simp only [CRA]
    by_cases hq:(hasHighEq && !Eq3 K2)=true
    . rw [if_pos hq]
      simp only [Bool.and_eq_true,Bool.not_eq_true'] at hq
      have hnz:K2 ≠ 0:=by intro h0;subst h0;exact Bool.false_ne_true hq.2.symm
      obtain ⟨hm,hdiv⟩:=hhb.resolve_left hnz
      have L6:(4:Int)∣k -r+w:=by
        obtain ⟨q,hq'⟩:=dvd_trans h.hd hdiv
        rcases hm with rfl | rfl
        . exact ⟨q,by omega⟩
        . exact ⟨2*q,by omega⟩
      have K8:(16:Int)∣G:=dvd_trans h.hd h.hg
      have hhp:=h.q.hp
      have heq:=L7 hq.1
      have hd:(4:Int)∣k+a+2*e:=by omega
      rcases ubV hd (by decide) val with hL | hR
      . exact ⟨_,m0,by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,trivial⟩⟩
      . exact ⟨_,mt m0,by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,trivial⟩⟩
    . rw [if_neg hq];exact ⟨[],m0,trivial⟩
  | 12,val=>by
    simp only [CRA]
    by_cases hq:hasHighEq=true
    . rw [if_pos hq]
      have K8:(16:Int)∣G:=dvd_trans h.hd h.hg
      have hhp:=h.q.hp
      have heq:=L7 hq
      have hd:(2:Int)∣w -2*r -a+3*e:=by omega
      rcases ubV hd (by decide) val with hL | hR
      . exact ⟨_,m0,by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,trivial⟩⟩
      . exact ⟨_,mt m0,by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,trivial⟩⟩
    . rw [if_neg hq];exact ⟨[],m0,trivial⟩
  | 13,val=>by
    have K8:(16:Int)∣G:=dvd_trans h.hd h.hg
    rcases ubV K8 (by decide) val with hL | hR
    . exact ⟨_,m0,by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,trivial⟩⟩
    . exact ⟨_,mt m0,by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,trivial⟩⟩
  | _+14,_=>⟨[],m0,trivial⟩
private theorem Lg {k r e w a H c b v i p T u z L xT yT M yW:Int}
    (h:uba k r e w a H 0 c b v i p T u z L xT):
    ∃ br∈LdB,AF4 [1,k,r,e,w,a,H,0,c,b,v,i,p,T,u,z,L,xT,yT,a -a % 2,M,yW] br:=by
  by_cases ha:a<=1
  . rcases h.FIl with h1 | h2 | h3 | ⟨h4a,h4b⟩ | h5 | h6 | h7
    . exact ⟨_,m0,by simp only [AF4,ACD,getI];exact ⟨by omega,trivial⟩⟩
    . exact ⟨_,mt m0,by simp only [AF4,ACD,getI];exact ⟨by omega,trivial⟩⟩
    . exact ⟨_,mt (mt m0),by simp only [AF4,ACD,getI];exact ⟨by omega,by omega,trivial⟩⟩
    . exact ⟨_,mt (mt (mt (mt m0))),by simp only [AF4,ACD,getI];exact ⟨by omega,by omega,by omega,trivial⟩⟩
    . exact ⟨_,mt (mt (mt (mt (mt (mt m0))))),by simp only [AF4,ACD,getI];exact ⟨by omega,by omega,trivial⟩⟩
    . exact ⟨_,mt (mt (mt (mt (mt (mt (mt (mt m0))))))),by simp only [AF4,ACD,getI];exact ⟨by omega,by omega,trivial⟩⟩
    . exact ⟨_,mt (mt (mt (mt (mt (mt (mt (mt (mt (mt m0))))))))),by simp only [AF4,ACD,getI];exact ⟨by omega,by omega,trivial⟩⟩
  . rcases h.ucM with h1 | h2 | h3 | h4 | ⟨h5a,h5b⟩ | h6 | h7 | h8
    . exact ⟨_,m0,by simp only [AF4,ACD,getI];exact ⟨by omega,trivial⟩⟩
    . exact ⟨_,mt m0,by simp only [AF4,ACD,getI];exact ⟨by omega,trivial⟩⟩
    . exact absurd h3 ha
    . exact ⟨_,mt (mt (mt m0)),by simp only [AF4,ACD,getI];exact ⟨by omega,by omega,trivial⟩⟩
    . exact ⟨_,mt (mt (mt (mt (mt m0)))),by simp only [AF4,ACD,getI];exact ⟨by omega,by omega,by omega,trivial⟩⟩
    . exact ⟨_,mt (mt (mt (mt (mt (mt (mt m0)))))),by simp only [AF4,ACD,getI];exact ⟨by omega,by omega,trivial⟩⟩
    . exact ⟨_,mt (mt (mt (mt (mt (mt (mt (mt (mt m0)))))))),by simp only [AF4,ACD,getI];exact ⟨by omega,by omega,trivial⟩⟩
    . exact ⟨_,mt (mt (mt (mt (mt (mt (mt (mt (mt (mt (mt m0)))))))))),by simp only [AF4,ACD,getI];exact ⟨by omega,by omega,trivial⟩⟩
private theorem L9 {k r e w a H G c b v i p T u z L xT yT M yW:Int}
    (h:uba k r e w a H G c b v i p T u z L xT) (q:B1H k r e w a H G b v i):
    ∃ br∈IeL,AF4 [1,k,r,e,w,a,H,G,c,b,v,i,p,T,u,z,L,xT,yT,a -a % 2,M,yW] br:=by
  rcases h.O1n q with ⟨a1,a2⟩ | a1 | ⟨a1,a2,a3⟩ | ⟨a1,a2,a3⟩
  . exact ⟨_,m0,by simp only [AF4,ACD,getI];exact ⟨by omega,by omega,trivial⟩⟩
  . exact ⟨_,mt m0,by simp only [AF4,ACD,getI];exact ⟨by omega,by omega,trivial⟩⟩
  . exact ⟨_,mt (mt m0),by simp only [AF4,ACD,getI];exact ⟨by omega,by omega,by omega,trivial⟩⟩
  . exact ⟨_,mt (mt (mt m0)),by simp only [AF4,ACD,getI];exact ⟨by omega,by omega,by omega,trivial⟩⟩
private theorem L5 {k r e w a H G c b v i p T u z L xT yT M yW:Int}
    (h:uba k r e w a H G c b v i p T u z L xT) (hb0:H∣2*(k -r+w)):
    ∃ br∈HeL,AF4 [1,k,r,e,w,a,H,G,c,b,v,i,p,T,u,z,L,xT,yT,a -a % 2,M,yW] br:=by
  rcases u7H h.q.hH hb0 with h1 | h2 | h3
  . exact ⟨_,m0,by simp only [AF4,ACD,getI];exact ⟨by omega,trivial⟩⟩
  . exact ⟨_,mt m0,by simp only [AF4,ACD,getI];exact ⟨by omega,by omega,trivial⟩⟩
  . exact ⟨_,mt (mt m0),by simp only [AF4,ACD,getI];exact ⟨by omega,trivial⟩⟩
private theorem FDe {k r e w a H G c b v i p T u z L xT yT M yW:Int}
    (h:uba k r e w a H G c b v i p T u z L xT):
    ∃ br∈EWd,AF4 [1,k,r,e,w,a,H,G,c,b,v,i,p,T,u,z,L,xT,yT,a -a % 2,M,yW] br:=by
  rcases h.A8P with h0 | ⟨h1,h2,h3,h4,h5,h6⟩
  . exact ⟨_,m0,by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,trivial⟩⟩
  . exact ⟨_,mt m0,by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,trivial⟩⟩
private theorem DzO {k r e w a H G c b v i p T u z L xT yT M yW:Int}
    (h:uba k r e w a H G c b v i p T u z L xT):
    ∃ br∈DZu,AF4 [1,k,r,e,w,a,H,G,c,b,v,i,p,T,u,z,L,xT,yT,a -a % 2,M,yW] br:=by
  rcases h.EsS with h0 | ⟨h1,h2,h3,h4,h5⟩
  . exact ⟨_,m0,by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,trivial⟩⟩
  . exact ⟨_,mt m0,by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,by omega,by omega,by omega,by omega,trivial⟩⟩
private theorem Dz4 {k r e w a H G c b v i p T u z L xT yT M yW:Int}
    (h:uba k r e w a H G c b v i p T u z L xT):
    ∃ br∈Dbh,AF4 [1,k,r,e,w,a,H,G,c,b,v,i,p,T,u,z,L,xT,yT,a -a % 2,M,yW] br:=by
  rcases h.fix with h0 | ⟨h1,h2,h3⟩
  . exact ⟨_,m0,by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,trivial⟩⟩
  . exact ⟨_,mt m0,by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,by omega,by omega,trivial⟩⟩
private theorem DzN {k r e w a H G c b v i p T u z L xT yT M yW:Int}
    (h:uba k r e w a H G c b v i p T u z L xT):
    ∃ br∈DZt,AF4 [1,k,r,e,w,a,H,G,c,b,v,i,p,T,u,z,L,xT,yT,a -a % 2,M,yW] br:=by
  rcases h.Dnp with h0 | ⟨h1,h2⟩
  . exact ⟨_,m0,by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,trivial⟩⟩
  . exact ⟨_,mt m0,by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,by omega,trivial⟩⟩
private theorem EVw {k r e w a H G c b v i p T u z L xT yT M yW:Int}
    (h:uba k r e w a H G c b v i p T u z L xT) (hg:H<=G):
    ∃ br∈Dz3,AF4 [1,k,r,e,w,a,H,G,c,b,v,i,p,T,u,z,L,xT,yT,a -a % 2,M,yW] br:=by
  rcases h.bucket hg with h1 | ⟨h2a,h2b⟩ | ⟨h3a,h3b⟩ | ⟨h4a,h4b⟩
  . exact ⟨_,m0,by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,by omega,trivial⟩⟩
  . exact ⟨_,mt m0,by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,by omega,by omega,by omega,trivial⟩⟩
  . exact ⟨_,mt (mt m0),by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,by omega,by omega,trivial⟩⟩
  . exact ⟨_,mt (mt (mt m0)),by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,by omega,trivial⟩⟩
private theorem HUN {k r e w a H G c b v i p T u z L xT yT M yW:Int}
    (h:uba k r e w a H G c b v i p T u z L xT) (q:B1H k r e w a H G b v i):
    ∃ br∈Frr,AF4 [1,k,r,e,w,a,H,G,c,b,v,i,p,T,u,z,L,xT,yT,a -a % 2,M,yW] br:=by
  rcases h.ubv q with ⟨a1,a2⟩ | ⟨a1,a2,a3,a4⟩ | ⟨a1,a2,a3,a4⟩ | ⟨a1,a2,a3,a4,a5⟩ | ⟨a1,a2,a3,a4,a5⟩
  . exact ⟨_,m0,by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,by omega,trivial⟩⟩
  . exact ⟨_,mt m0,by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,by omega,by omega,by omega,trivial⟩⟩
  . exact ⟨_,mt (mt m0),by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,by omega,by omega,by omega,trivial⟩⟩
  . exact ⟨_,mt (mt (mt m0)),by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,by omega,by omega,by omega,by omega,trivial⟩⟩
  . exact ⟨_,mt (mt (mt (mt m0))),by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,by omega,by omega,by omega,by omega,trivial⟩⟩
private theorem HUO {k r e w a H G c b v i p T u z L xT yT M yW:Int}
    (h:uba k r e w a H G c b v i p T u z L xT) (q:B1H k r e w a H G b v i):
    ∃ br∈Frs,AF4 [1,k,r,e,w,a,H,G,c,b,v,i,p,T,u,z,L,xT,yT,a -a % 2,M,yW] br:=by
  rcases h.ueM q with ⟨a1,a2⟩ | a1 | ⟨a1,a2,a3,a4⟩ | ⟨a1,a2,a3,a4⟩
  . exact ⟨_,m0,by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,by omega,trivial⟩⟩
  . exact ⟨_,mt m0,by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,trivial⟩⟩
  . exact ⟨_,mt (mt m0),by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,by omega,by omega,by omega,trivial⟩⟩
  . exact ⟨_,mt (mt (mt m0)),by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,by omega,by omega,by omega,trivial⟩⟩
private theorem HTZ {k r e w a H G c b v i p T u z L xT yT M yW:Int}
    (h:uba k r e w a H G c b v i p T u z L xT) (q:B1H k r e w a H G b v i):
    ∃ br∈Fon,AF4 [1,k,r,e,w,a,H,G,c,b,v,i,p,T,u,z,L,xT,yT,a -a % 2,M,yW] br:=by
  rcases h.M7O q with h1 | h2 | h3 | h4 | h5 | h6
  . exact ⟨_,m0,by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,trivial⟩⟩
  . exact ⟨_,mt m0,by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,trivial⟩⟩
  . exact ⟨_,mt (mt m0),by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,trivial⟩⟩
  . exact ⟨_,mt (mt (mt m0)),by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,by omega,trivial⟩⟩
  . exact ⟨_,mt (mt (mt (mt m0))),by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,trivial⟩⟩
  . exact ⟨_,mt (mt (mt (mt (mt m0)))),by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,trivial⟩⟩
private theorem LC {m:ALz} {k r e w a H c b v i p T u z L xT yT:Int}
    (h:uba k r e w a H 0 c b v i p T u z L xT) (hz:Ccs k r e w v i)
    (cost:m.zero H (k -r+w) z L xT yT) (did:Nat):
    ∃ br∈HUV m did,
      AF4 [1,k,r,e,w,a,H,0,c,b,v,i,p,T,u,z,L,xT,yT,a -a % 2,0,0] br:=by
  match did with
  | 0=>
    rcases h.A8P with h0 | ⟨h1,h2,h3,h4,h5,h6⟩
    . exact ⟨_,m0,by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,trivial⟩⟩
    . obtain ⟨ve,vr,vw,_⟩:=hz.hv h1
      exact ⟨_,mt m0,by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,trivial⟩⟩
  | 1=>exact DzO h
  | 2=>exact Dz4 h
  | 3=>exact DzN h
  | 4=>
    rcases h.ucJ with ⟨a1,a2⟩ | ⟨a1,a2⟩ | ⟨a1,a2,a3,a4⟩ | ⟨a1,a2,a3,a4⟩ | ⟨a1,a2,a3,a4⟩ | ⟨a1,a2,a3,a4⟩ | ⟨a1,a2,a3,a4⟩
    . exact ⟨_,m0,by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,by omega,trivial⟩⟩
    . exact ⟨_,mt m0,by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,by omega,trivial⟩⟩
    . exact ⟨_,mt (mt m0),by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,by omega,by omega,by omega,trivial⟩⟩
    . exact ⟨_,mt (mt (mt m0)),by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,by omega,by omega,by omega,trivial⟩⟩
    . exact ⟨_,mt (mt (mt (mt m0))),by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,by omega,by omega,by omega,trivial⟩⟩
    . exact ⟨_,mt (mt (mt (mt (mt m0)))),by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,by omega,by omega,by omega,trivial⟩⟩
    . exact ⟨_,mt (mt (mt (mt (mt (mt m0))))),by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,by omega,by omega,by omega,trivial⟩⟩
  | 5=>
    rcases h.neg hz with h0 | ⟨h1,h2⟩
    . exact ⟨_,m0,by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,trivial⟩⟩
    . exact ⟨_,mt m0,by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,by omega,trivial⟩⟩
  | 6=>
    rcases h.FH7 with h0 | ⟨h1,h2⟩ | h3
    . exact ⟨_,m0,by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,trivial⟩⟩
    . exact ⟨_,mt m0,by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,by omega,trivial⟩⟩
    . exact ⟨_,mt (mt m0),by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,trivial⟩⟩
  | 7=>
    rcases h.GZo with h1 | h2 | h3 | h4
    . exact ⟨_,m0,by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,trivial⟩⟩
    . exact ⟨_,mt m0,by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,trivial⟩⟩
    . exact ⟨_,mt (mt m0),by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,trivial⟩⟩
    . exact ⟨_,mt (mt (mt m0)),by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,trivial⟩⟩
  | 8=>
    rcases h.FIl with h1 | h2 | h3 | ⟨h4a,h4b⟩ | h5 | h6 | h7
    . exact ⟨_,m0,by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,trivial⟩⟩
    . exact ⟨_,mt m0,by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,trivial⟩⟩
    . exact ⟨_,mt (mt m0),by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,trivial⟩⟩
    . exact ⟨_,mt (mt (mt m0)),by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,by omega,trivial⟩⟩
    . exact ⟨_,mt (mt (mt (mt m0))),by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,trivial⟩⟩
    . exact ⟨_,mt (mt (mt (mt (mt m0)))),by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,trivial⟩⟩
    . exact ⟨_,mt (mt (mt (mt (mt (mt m0))))),by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,trivial⟩⟩
  | 9=>
    rcases h.ucM with h1 | h2 | h3 | h4 | ⟨h5a,h5b⟩ | h6 | h7 | h8
    . exact ⟨_,m0,by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,trivial⟩⟩
    . exact ⟨_,mt m0,by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,trivial⟩⟩
    . exact ⟨_,mt (mt m0),by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,trivial⟩⟩
    . exact ⟨_,mt (mt (mt m0)),by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,trivial⟩⟩
    . exact ⟨_,mt (mt (mt (mt m0))),by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,by omega,trivial⟩⟩
    . exact ⟨_,mt (mt (mt (mt (mt m0)))),by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,trivial⟩⟩
    . exact ⟨_,mt (mt (mt (mt (mt (mt m0))))),by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,trivial⟩⟩
    . exact ⟨_,mt (mt (mt (mt (mt (mt (mt m0)))))),by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,trivial⟩⟩
  | 10=>
    cases m with
    | g=>
      simp only [ALz.zero,CRY] at cost
      rcases cost with ⟨a,b,c,d⟩ | ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩
      . exact ⟨_,m0,by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,by omega,by omega,by omega,by omega,trivial⟩⟩
      . exact ⟨_,mt m0,by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,by omega,by omega,trivial⟩⟩
      . exact ⟨_,mt (mt m0),by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,by omega,by omega,trivial⟩⟩
      . exact ⟨_,mt (mt (mt m0)),by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,by omega,trivial⟩⟩
      . exact ⟨_,mt (mt (mt (mt m0))),by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,by omega,trivial⟩⟩
    | f=>
      simp only [ALz.zero,udL] at cost
      rcases cost with ⟨a,b,c,d⟩ | ⟨a,b⟩ | ⟨a,b⟩
      . exact ⟨_,m0,by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,by omega,by omega,by omega,by omega,trivial⟩⟩
      . exact ⟨_,mt m0,by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,by omega,trivial⟩⟩
      . exact ⟨_,mt (mt m0),by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by have:=h.q.hH;rcases a with a|a<;>omega,by omega,trivial⟩⟩
    | even=>
      simp only [ALz.zero] at cost
      rcases cost with a | a | a
      . exact ⟨_,m0,by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,by omega,trivial⟩⟩
      . exact ⟨_,mt m0,by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,trivial⟩⟩
      . exact ⟨_,mt (mt m0),by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,trivial⟩⟩
    | p | a=>
      simp only [ALz.zero,ube.MY.Zero] at cost
      rcases cost with ⟨a1,a2,a3,a4⟩ | ⟨a1,a2,a3,a4,a5⟩ | ⟨a1,a2⟩ | ⟨a1,a2,a3⟩ | ⟨a1,a2⟩ | ⟨a1,a2,a3⟩ | ⟨a1,a2,a3⟩ | ⟨a1,a2⟩
      . exact ⟨_,m0,by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,by omega,by omega,by omega,by omega,trivial⟩⟩
      . exact ⟨_,mt m0,by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,by omega,by omega,by omega,by omega,by linarith only [a5],trivial⟩⟩
      . exact ⟨_,mt (mt m0),by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,by omega,by linarith only [a2],trivial⟩⟩
      . exact ⟨_,mt (mt (mt m0)),by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,by omega,by omega,by linarith only [a3],trivial⟩⟩
      . exact ⟨_,mt (mt (mt (mt m0))),by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,by linarith only [a2],trivial⟩⟩
      . exact ⟨_,mt (mt (mt (mt (mt m0)))),by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,by omega,by omega,by linarith only [a3],trivial⟩⟩
      . exact ⟨_,mt (mt (mt (mt (mt (mt m0))))),by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,by omega,by omega,by linarith only [a3],trivial⟩⟩
      . exact ⟨_,mt (mt (mt (mt (mt (mt (mt m0)))))),by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,by linarith only [a2],trivial⟩⟩
  | 11=>exact Lg h
  | _+12=>exact ⟨[],m0,trivial⟩
private theorem LR {m:ALz} {k r e w a H G c b v i p T u z L xT yT:Int}
    (h:uba k r e w a H G c b v i p T u z L xT) (hg:H<=G)
    (hf:2*G-i<=r \/2*G+a<=w+r)
    (hp:4*(k-r+w)<=H \/(4*(k-r+w)=2*H/\ 0<=L) \/3*H<=4*(k-r+w))
    (cost:m.X4 H (k-r+w) G a k r w i xT yT) (did:Nat):
    ∃ br∈Ih9 m did,
      AF4 [1,k,r,e,w,a,H,G,c,b,v,i,p,T,u,z,L,xT,yT,a -a % 2,0,0] br:=by
  match did with
  | 0=>exact FDe h
  | 1=>exact DzO h
  | 2=>exact Dz4 h
  | 3=>exact DzN h
  | 4=>exact EVw h hg
  | 5=>
    rcases hf with h1 | h2
    . exact ⟨_,m0,by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,trivial⟩⟩
    . exact ⟨_,mt m0,by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,trivial⟩⟩
  | 6=>
    rcases hp with h1 | ⟨h2a,h2b⟩ | h3
    . exact ⟨_,m0,by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,trivial⟩⟩
    . exact ⟨_,mt m0,by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,by omega,by omega,trivial⟩⟩
    . exact ⟨_,mt (mt m0),by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,trivial⟩⟩
  | 7=>
    cases m with
    | g=>
      simp only [ALz.X4,DoO] at cost
      rcases cost.1 with ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b⟩
      . exact ⟨_,m0,by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,by omega,trivial⟩⟩
      . exact ⟨_,mt m0,by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,by omega,by omega,trivial⟩⟩
      . exact ⟨_,mt (mt m0),by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,by omega,by omega,trivial⟩⟩
      . exact ⟨_,mt (mt (mt m0)),by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,by omega,by omega,trivial⟩⟩
      . exact ⟨_,mt (mt (mt (mt m0))),by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,by omega,trivial⟩⟩
    | f=>
      simp only [ALz.X4,FHH] at cost
      rcases cost.1 with ⟨a,b⟩ | ⟨a,b⟩
      . exact ⟨_,m0,by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,by omega,trivial⟩⟩
      . exact ⟨_,mt m0,by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,by omega,trivial⟩⟩
    | p | a | even=>
      simp only [ALz.X4] at cost
      rcases ucN cost hp with ⟨a,b⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b⟩
      . exact ⟨_,m0,by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,by linarith only [b],trivial⟩⟩
      . exact ⟨_,mt m0,by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,by omega,by linarith only [c],trivial⟩⟩
      . exact ⟨_,mt (mt m0),by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,by omega,by omega,by linarith only [c],trivial⟩⟩
      . exact ⟨_,mt (mt (mt m0)),by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,by linarith only [b],trivial⟩⟩
  | 8=>
    cases m with
    | g=>
      by_cases ht:k -r+w<0
      . rcases cost.2.2 ht with h1 | h2
        . exact ⟨_,mt m0,by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,trivial⟩⟩
        . exact ⟨_,mt (mt m0),by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,trivial⟩⟩
      . exact ⟨_,m0,by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,trivial⟩⟩
    | f=>
      by_cases ht:k -r+w<0
      . rcases cost.2 ht with h1 | h2
        . exact ⟨_,mt m0,by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,trivial⟩⟩
        . exact ⟨_,mt (mt m0),by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,trivial⟩⟩
      . exact ⟨_,m0,by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,trivial⟩⟩
    | p | a | even=>exact ⟨[],m0,trivial⟩
  | 9=>
    cases m with
    | g=>
      by_cases heq:4*(k -r+w)=H
      . rcases h.EMp hg cost.2 heq with hx | hg2
        . exact ⟨_,mt (mt m0),by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,trivial⟩⟩
        . exact ⟨_,mt (mt (mt m0)),by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,trivial⟩⟩
      . rcases lt_or_gt_of_ne heq with hlt | hgt
        . exact ⟨_,m0,by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,trivial⟩⟩
        . exact ⟨_,mt m0,by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,trivial⟩⟩
    | f | p | a | even=>exact ⟨[],m0,trivial⟩
  | _+10=>exact ⟨[],m0,trivial⟩
private theorem LP {m:ALz} {k r e w a H G c b v i p T u z L xT yT M:Int}
    (h:uba k r e w a H G c b v i p T u z L xT) (hg:H<=G)
    (hv:v=1 ->2<=r)
    (nu:4*(a+2*G-w-r)<=M \/4*G-2*(r+i)<=M)
    (nuq:4*G-H<M ->4*G<=L/\ 4*G<=M)
    (ADd:G ≠ H ->m.spec.ADd*H+m.spec.DQa*M<=yT)
    (eqn:G=H ->((M<=H/\ m.spec.BdK*H<=yT) \/
      (M<=2*H/\ 2*H<=L/\ 0<=xT/\ m.spec.CDK*H<=yT) \/
      (M<=3*H/\ 2*H<=L/\ H<=xT/\ m.spec.Dbw*H<=yT) \/
      (4*H<=L/\ 3*H<=xT/\ m.spec.Doh*H<=yT)))
    (did:Nat):
    ∃ br∈IeR m did,
      AF4 [1,k,r,e,w,a,H,G,c,b,v,i,p,T,u,z,L,xT,yT,a -a % 2,M,0] br:=by
  match did with
  | 0=>
    rcases h.A8P with h0 | ⟨h1,h2,h3,h4,h5,h6⟩
    . exact ⟨_,m0,by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,trivial⟩⟩
    . have hvr:=hv h1
      exact ⟨_,mt m0,by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,trivial⟩⟩
  | 1=>exact DzO h
  | 2=>exact Dz4 h
  | 3=>exact DzN h
  | 4=>exact EVw h hg
  | 5=>
    rcases nu with h1 | h2
    . exact ⟨_,m0,by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,trivial⟩⟩
    . exact ⟨_,mt m0,by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,trivial⟩⟩
  | 6=>
    rcases uca nuq with h1 | ⟨h2a,h2b⟩
    . exact ⟨_,m0,by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,trivial⟩⟩
    . exact ⟨_,mt m0,by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,by omega,trivial⟩⟩
  | 7=>
    rcases h.step hg with hG | hG2
    . rcases eqn hG with ⟨a,b⟩ | ⟨a,b,c,d⟩ | ⟨a,b,c,d⟩ | ⟨a,b,c⟩
      . exact ⟨_,m0,by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,by omega,by omega,by linarith only [b],trivial⟩⟩
      . exact ⟨_,mt m0,by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,by omega,by omega,by omega,by omega,by linarith only [d],trivial⟩⟩
      . exact ⟨_,mt (mt m0),by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,by omega,by omega,by omega,by omega,by linarith only [d],trivial⟩⟩
      . exact ⟨_,mt (mt (mt m0)),by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,by omega,by omega,by omega,by linarith only [c],trivial⟩⟩
    . have hH:=h.q.hH
      have hr:=ADd (by omega)
      exact ⟨_,mt (mt (mt (mt m0))),by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,by linarith only [hr],trivial⟩⟩
  | _+8=>exact ⟨[],m0,trivial⟩
private theorem LL {m:ALz} {k r e w a H G c b v i p T u z L xT yT:Int}
    (h:uba k r e w a H G c b v i p T u z L xT) (high:B1H k r e w a H G b v i)
    (cost:m.main H (k -r+w) G L xT yT) (did:Nat):
    ∃ br∈IeQ m did,
      AF4 [1,k,r,e,w,a,H,G,c,b,v,i,p,T,u,z,L,xT,yT,a -a % 2,0,0] br:=by
  obtain ⟨ADd,hb2,hb3,one,se⟩:=cost
  match did with
  | 0=>exact FDe h
  | 1=>exact DzO h
  | 2=>exact Dz4 h
  | 3=>exact DzN h
  | 4=>exact EVw h high.hi
  | 5=>exact HUN h high
  | 6=>exact HUO h high
  | 7=>exact HTZ h high
  | 8=>
    have hH:=h.q.hH
    rcases h.bucket high.hi with hG | ⟨hG,hc⟩ | ⟨hG,hc⟩ | ⟨hG,hc⟩
    . rcases one hG with ⟨a1,a2,a3,a4⟩ | ⟨a1,a2,a3⟩ | ⟨a1,a2,a3⟩ | ⟨a1,a2⟩ | ⟨a1,a2,a3,a4⟩ | ⟨a1,a2,a3⟩ | ⟨a1,a2,a3,_⟩ | ⟨a1,a2⟩
      . exact ⟨_,m0,by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by linarith only [a4],trivial⟩⟩
      . exact ⟨_,mt m0,by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,by omega,by omega,by omega,by omega,by linarith only [a3],trivial⟩⟩
      . exact ⟨_,mt (mt m0),by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,by omega,by omega,by omega,by omega,by linarith only [a3],trivial⟩⟩
      . exact ⟨_,mt (mt (mt m0)),by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,by omega,by omega,by omega,by linarith only [a2],trivial⟩⟩
      . exact ⟨_,mt (mt (mt (mt m0))),by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by linarith only [a4],trivial⟩⟩
      . exact ⟨_,mt (mt (mt (mt (mt m0)))),by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,by omega,by omega,by omega,by omega,by linarith only [a3],trivial⟩⟩
      . exact ⟨_,mt (mt (mt (mt (mt (mt m0))))),by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,by omega,by omega,by omega,by omega,by linarith only [a3],trivial⟩⟩
      . rcases se hG a1 with ⟨eq7,y7⟩ | ge8
        . exact ⟨_,mt (mt (mt (mt (mt (mt (mt m0)))))),by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,by omega,by omega,by omega,by linarith only [a2],by cases m<;>dsimp at y7 ⊢<;>linarith only [y7],trivial⟩⟩
        . exact ⟨_,mt (mt (mt (mt (mt (mt (mt (mt m0))))))),by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,by omega,by omega,by linarith only [a2],trivial⟩⟩
    . have hr:=ADd (by omega)
      exact ⟨_,mt (mt (mt (mt (mt (mt (mt (mt (mt m0)))))))),by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,by omega,by omega,by omega,by linarith only [hr],trivial⟩⟩
    . have hr:=ADd (by omega)
      exact ⟨_,mt (mt (mt (mt (mt (mt (mt (mt (mt (mt m0))))))))),by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,by omega,by omega,by linarith only [hr],trivial⟩⟩
    . have hr:=ADd (by omega)
      exact ⟨_,mt (mt (mt (mt (mt (mt (mt (mt (mt (mt (mt m0)))))))))),by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,by omega,by linarith only [hr],trivial⟩⟩
  | 9=>
    by_cases hG:G=2*H
    . rcases hb2 hG with h1 | ⟨h2a,h2b⟩ | h3
      . exact ⟨_,mt (mt m0),by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,trivial⟩⟩
      . exact ⟨_,mt (mt (mt m0)),by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,by omega,by omega,trivial⟩⟩
      . exact ⟨_,mt (mt (mt (mt m0))),by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,trivial⟩⟩
    . rcases lt_or_gt_of_ne hG with hlt | hgt
      . exact ⟨_,m0,by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,trivial⟩⟩
      . exact ⟨_,mt m0,by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,trivial⟩⟩
  | 10=>
    by_cases hG:G=3*H
    . rcases hb3 hG with h1 | ⟨h2a,h2b,h2c⟩ | h3
      . exact ⟨_,mt (mt m0),by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,trivial⟩⟩
      . exact ⟨_,mt (mt (mt m0)),by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,by omega,by omega,by omega,trivial⟩⟩
      . exact ⟨_,mt (mt (mt (mt m0))),by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,trivial⟩⟩
    . rcases lt_or_gt_of_ne hG with hlt | hgt
      . exact ⟨_,m0,by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,trivial⟩⟩
      . exact ⟨_,mt m0,by simp only [AF4,ACD,AP6,getI,Nat.cast_one,Nat.cast_ofNat];exact ⟨by omega,trivial⟩⟩
  | 11=>exact L9 h high
  | _+12=>exact ⟨[],m0,trivial⟩
theorem Aem (m:ALz) (P pLo:Int) (isEq:Bool) (d:Ka)
    (tz:Nat) (lz:List Nat) (tf:Nat) (lf:List Nat)
    (tn:Nat) (ln:List Nat) (tm:Nat) (lm:List Nat)
    (hp:if isEq then P=pLo/\ P ≠ 2048 else pLo<=P)
    (RI:LFd m pLo isEq d tz lz tf lf tn ln tm lm=true):vG m P d:=by
  unfold LFd at RI
  simp only [Bool.and_eq_true] at RI
  obtain ⟨⟨⟨hZ,hF⟩,hN⟩,hM⟩:=RI
  refine ⟨?_,?_,?_,?_⟩
  . intro k r e w a H c b v i p T u z L xT yT h OA hb0 hz cost
    apply Int.not_lt.mp;intro hlt
    let env:List Int:=[1,k,r,e,w,a,H,0,c,b,v,i,p,T,u,z,L,xT,yT,a -a % 2,0,0]
    have hgR:0<=ACD env (CL7 d true):=by rw [FDO];simp;omega
    obtain ⟨ez,ezr,erz,kz,kwz,az,_⟩:=h.noG hz
    have Gp5:AF4 env Eq5:=by
      dsimp only [env,Eq5,AF4,ACD,getI]
      exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,trivial⟩
    exact CcX env rfl (HUV m) (LC h hz cost)
      (CRA 4 false false) (K4 h (.inr ⟨.inl rfl,hb0⟩) (fun h=>by simp at h) (fun h=>by simp at h)) 48
      (CL7 d true::(Eq5++Dab pLo isEq++C50)) tz lz
      ⟨hgR,CiC env _ _ (CiC env _ _ Gp5 (K6 OA hp)) (K5 h)⟩ hZ
  . intro k r e w a H G c b v i p T u z L xT yT h OA hb0 hg ie hw hf hpc cost
    apply Int.not_lt.mp;intro hlt
    let env:List Int:=[1,k,r,e,w,a,H,G,c,b,v,i,p,T,u,z,L,xT,yT,a -a % 2,0,0]
    have hgR:0<=ACD env (CL7 d false):=by rw [FDO];simp;omega
    obtain ⟨ef,gr,her,lf_⟩:=h.AOM hg hw hf
    have COl:AF4 env HSo:=by
      dsimp only [env,HSo,AF4,ACD,getI]
      exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,trivial⟩
    exact CcX env rfl (Ih9 m) (LR h hg hf hpc cost)
      (CRA 4 false false) (K4 h (.inr ⟨.inl rfl,hb0⟩) (fun h=>by simp at h) (fun h=>by simp at h)) 48
      (CL7 d false::(HSo++Dab pLo isEq++C50)) tf lf
      ⟨hgR,CiC env _ _ (CiC env _ _ COl (K6 OA hp)) (K5 h)⟩ hF
  . intro k r e w a H G c b v i p T u z L xT yT h OA hg ie hk hs hv hL hX cost
    apply Int.not_lt.mp;intro hlt
    obtain ⟨M,nu,lmu,xmu,nuq,ADd,eqn⟩:=cost
    let env:List Int:=[1,k,r,e,w,a,H,G,c,b,v,i,p,T,u,z,L,xT,yT,a -a % 2,M,0]
    have hgR:0<=ACD env (CL7 d false):=by rw [FDO];simp;omega
    have rv:=h.GZS hv
    have hnb:AF4 env HSS:=by
      dsimp only [env,HSS,AF4,ACD,getI]
      exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,trivial⟩
    exact CcX env rfl (IeR m) (LP h hg hv nu nuq ADd eqn)
      (CRA 0 false false) (K4 h (.inl rfl) (fun h=>by simp at h) (fun h=>by simp at h)) 48
      (CL7 d false::(HSS++Dab pLo isEq++C50)) tn ln
      ⟨hgR,CiC env _ _ (CiC env _ _ hnb (K6 OA hp)) (K5 h)⟩ hN
  . intro k r e w a H G c b v i p T u z L xT yT h OA hb0 high cost
    apply Int.not_lt.mp;intro hlt
    let env:List Int:=[1,k,r,e,w,a,H,G,c,b,v,i,p,T,u,z,L,xT,yT,a -a % 2,0,0]
    have hgR:0<=ACD env (CL7 d false):=by rw [FDO];simp;omega
    obtain ⟨lm_,la,lb⟩:=h.AY9 high
    have hhi:=high.hi;have MD8:=high.src;have hhw:=high.hw;have heq:=high.eq;have hw2:=high.w2;have hw5:=high.w5
    have hpb:AF4 env Epc:=by
      dsimp only [env,Epc,AF4,ACD,getI]
      exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,trivial⟩
    exact CcX env rfl (IeQ m) (LL h high cost)
      (CRA 4 true false) (K4 h (.inr ⟨.inl rfl,hb0⟩) (fun _=>high.eq) (fun h=>by simp at h)) 48
      (CL7 d false::(Epc++Dab pLo isEq++C50)) tm lm
      ⟨hgR,CiC env _ _ (CiC env _ _ hpb (K6 OA hp)) (K5 h)⟩ hM
theorem BBl (P pLo:Int) (isEq:Bool) (d:Ka)
    (tz:Nat) (lz:List Nat) (ts:Nat) (ls:List Nat) (tm:Nat) (lm:List Nat)
    (hp:if isEq then P=pLo/\ P ≠ 2048 else pLo<=P)
    (RI:Fj7 pLo isEq d tz lz ts ls tm lm=true):ALa P d:=by
  unfold Fj7 at RI
  simp only [Bool.and_eq_true] at RI
  obtain ⟨⟨hZ,hS⟩,hM⟩:=RI
  refine ⟨?_,?_,?_⟩
  . intro k r e w a H c b v i p T u h OA hb0 hz cost
    apply Int.not_lt.mp;intro hlt
    let env:List Int:=[1,k,r,e,w,a,H,0,c,b,v,i,p,T,u,0,0,0,0,a -a % 2,0,0]
    have hgR:0<=ACD env (CL7 d true):=by rw [FDO];simp;omega
    obtain ⟨ez,ezr,erz,kz,kwz,az,_⟩:=h.noG hz
    have Gp5:AF4 env Eq5:=by
      dsimp only [env,Eq5,AF4,ACD,getI]
      exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,trivial⟩
    have K9:AF4 env DmO:=by dsimp only [env,DmO,AF4,ACD,getI];simp
    have Ln:∀ did,∃ br∈HSR did,AF4 env br:=by
      intro did;unfold HSR;split_ifs
      . exact L5 h hb0
      . exact LC h hz cost did
    exact CcX env rfl HSR Ln
      (CRA 2 false false) (K4 h (.inr ⟨.inr rfl,hb0⟩) (fun h=>by simp at h) (fun h=>by simp at h)) 48
      (CL7 d true::(DmO++Eq5++Dab pLo isEq++C50)) tz lz
      ⟨hgR,CiC env _ _ (CiC env _ _ (CiC env _ _ K9 Gp5) (K6 OA hp)) (K5 h)⟩ hZ
  . intro k r e w a H G c b v i p T u h OA hb0 hg ie hw
    apply Int.not_lt.mp;intro hlt
    let env:List Int:=[1,k,r,e,w,a,H,G,c,b,v,i,p,T,u,0,0,0,0,a -a % 2,0,0]
    have hgR:0<=ACD env (CL7 d false):=by rw [FDO];simp;omega
    have K9:AF4 env DmO:=by dsimp only [env,DmO,AF4,ACD,getI];simp
    have hsm:AF4 env HR5:=by
      dsimp only [env,HR5,AF4,ACD,getI];exact ⟨by omega,by omega,by omega,trivial⟩
    have hds:∀ did,∃ br∈Iaa did,AF4 env br:=by
      intro did;match did with
      | 0=>exact FDe h
      | 1=>exact DzO h
      | 2=>exact Dz4 h
      | 3=>exact DzN h
      | 4=>exact EVw h hg
      | 5=>exact L5 h hb0
      | _+6=>exact ⟨[],m0,trivial⟩
    exact CcX env rfl Iaa hds
      (CRA 2 false false) (K4 h (.inr ⟨.inr rfl,hb0⟩) (fun h=>by simp at h) (fun h=>by simp at h)) 48
      (CL7 d false::(DmO++HR5++Dab pLo isEq++C50)) ts ls
      ⟨hgR,CiC env _ _ (CiC env _ _ (CiC env _ _ K9 hsm) (K6 OA hp)) (K5 h)⟩ hS
  . intro k r e w a H G c b v i p T u h OA hb0 high
    apply Int.not_lt.mp;intro hlt
    let env:List Int:=[1,k,r,e,w,a,H,G,c,b,v,i,p,T,u,0,0,0,0,a -a % 2,0,0]
    have hgR:0<=ACD env (CL7 d false):=by rw [FDO];simp;omega
    have K9:AF4 env DmO:=by dsimp only [env,DmO,AF4,ACD,getI];simp
    obtain ⟨lm_,la,lb⟩:=h.AY9 high.toB1H
    have hhi:=high.hi;have MD8:=high.src;have hhw:=high.hw;have heq:=high.eq;have hw2:=high.w2;have hw5:=high.w5
    have hpb:AF4 env Epc:=by
      dsimp only [env,Epc,AF4,ACD,getI]
      exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,trivial⟩
    have hdm:∀ did,∃ br∈Iao did,AF4 env br:=by
      intro did;match did with
      | 0=>exact FDe h
      | 1=>exact DzO h
      | 2=>exact Dz4 h
      | 3=>exact DzN h
      | 4=>exact EVw h high.hi
      | 5=>exact HUN h high.toB1H
      | 6=>exact HUO h high.toB1H
      | 7=>exact HTZ h high.toB1H
      | 8=>exact L9 h high.toB1H
      | 9=>exact L5 h hb0
      | _+10=>exact ⟨[],m0,trivial⟩
    exact CcX env rfl Iao hdm
      (CRA 2 true true) (K4 h (.inr ⟨.inr rfl,hb0⟩) (fun _=>high.eq) (fun _ val=>high.step66 val h.q.hi h.q.he.1 h.KX.Qw.1)) 48
      (CL7 d false::(DmO++Epc++Dab pLo isEq++C50)) tm lm
      ⟨hgR,CiC env _ _ (CiC env _ _ (CiC env _ _ K9 hpb) (K6 OA hp)) (K5 h)⟩ hM
end Bridge
noncomputable def O2C (st:Nat × Nat):Nat × Nat:=
  @Prod.casesOn Nat Nat (fun _=>Nat × Nat) st fun code out=>
    @Bool.casesOn (fun _=>Nat × Nat) (Nat.ble code 1)
      (let tag:=Nat.land code 3
       @Bool.casesOn (fun _=>Nat × Nat) (Nat.beq tag 0)
         (@Bool.casesOn (fun _=>Nat × Nat) (Nat.beq tag 1)
           (let dist:=Nat.add (Nat.land (Nat.shiftRight code 2) 8191) 1
            let ln:=Nat.add (Nat.land (Nat.shiftRight code 15) 63) 6
            let Kj:=Nat.mul ln 4
            let L8:=Nat.mul (Nat.sub dist ln) 4
            let chunk:=Nat.land (Nat.shiftRight out L8) (Nat.sub (Nat.shiftLeft 1 Kj) 1)
            (Nat.shiftRight code 21,Nat.add (Nat.shiftLeft out Kj) chunk))
           (let dist:=Nat.add (Nat.land (Nat.shiftRight code 2) 511) 1
            let ln:=Nat.add (Nat.land (Nat.shiftRight code 11) 15) 4
            let Kj:=Nat.mul ln 4
            let L8:=Nat.mul (Nat.sub dist ln) 4
            let chunk:=Nat.land (Nat.shiftRight out L8) (Nat.sub (Nat.shiftLeft 1 Kj) 1)
            (Nat.shiftRight code 15,Nat.add (Nat.shiftLeft out Kj) chunk)))
         (let ln:=Nat.add (Nat.land (Nat.shiftRight code 2) 31) 1
          let sh:=Nat.mul ln 4
          let lit:=Nat.land (Nat.shiftRight code 7) (Nat.sub (Nat.shiftLeft 1 sh) 1)
          (Nat.shiftRight code (Nat.add 7 sh),Nat.add (Nat.shiftLeft out sh) lit)))
      (code,out)
noncomputable def OtA:Nat ->Nat × Nat ->Nat × Nat:=
  @Nat.rec (fun _=>Nat × Nat ->Nat × Nat) (fun s=>s)
    (fun _ ih s=>@Bool.casesOn (fun _=>Nat × Nat) (Nat.ble s.1 1) (ih (O2C s)) s)
noncomputable def On0 (code:Nat):Nat:=
  (@Nat.rec (fun _=>Nat × Nat ->Nat × Nat) (fun s=>s)
    (fun _ ih s=>@Bool.casesOn (fun _=>Nat × Nat) (Nat.ble s.1 1) (ih (OtA 64 s)) s)
    64 (code,0)).2
noncomputable def O5r (st:Nat × Nat × Nat × List Nat):Nat × Nat × Nat × List Nat:=
  @Prod.casesOn Nat (Nat × Nat × List Nat) (fun _=>Nat × Nat × Nat × List Nat) st fun rem s1=>
    @Bool.casesOn (fun _=>Nat × Nat × Nat × List Nat) (Nat.beq rem 0)
      (@Prod.casesOn Nat (Nat × List Nat) (fun _=>Nat × Nat × Nat × List Nat) s1 fun raw s2=>
        @Prod.casesOn Nat (List Nat) (fun _=>Nat × Nat × Nat × List Nat) s2 fun cur acc=>
          let t2:=Nat.land raw 3
          @Bool.casesOn (fun _=>Nat × Nat × Nat × List Nat) (Nat.beq t2 0)
            (@Bool.casesOn (fun _=>Nat × Nat × Nat × List Nat) (Nat.beq t2 1)
              (let t4:=Nat.land raw 15
               @Bool.casesOn (fun _=>Nat × Nat × Nat × List Nat) (Nat.beq (Nat.land t4 7) 2)
                 (@Bool.casesOn (fun _=>Nat × Nat × Nat × List Nat) (Nat.beq t4 6)
                   (let a:=Nat.land (Nat.shiftRight raw 5) 127
                    let b:=Nat.land (Nat.shiftRight raw 12) 127
                    let v:=Nat.land (Nat.shiftRight raw 19) 31
                    let K7:=Nat.add (Nat.shiftLeft cur 20)
                      (Nat.add 1 (Nat.add (Nat.shiftLeft a 1) (Nat.add (Nat.shiftLeft b 8) (Nat.shiftLeft v 15))))
                    (Nat.sub rem 6,Nat.shiftRight raw 24,K7,acc))
                   (let b:=Nat.land (Nat.shiftRight raw 4) 127
                    let v:=Nat.land (Nat.shiftRight raw 11) 31
                    let K7:=Nat.add (Nat.shiftLeft cur 13)
                      (Nat.add (Nat.shiftLeft b 1) (Nat.shiftLeft v 8))
                    (Nat.sub rem 4,Nat.shiftRight raw 16,K7,acc)))
                 (let AAq:=Nat.land (Nat.shiftRight raw 3) 127
                  let leaf:=Nat.add (Nat.shiftLeft cur 7) AAq
                  (Nat.sub rem 3,Nat.shiftRight raw 12,0,leaf::acc)))
              (let a:=Nat.land (Nat.shiftRight raw 2) 63
               let b:=Nat.land (Nat.shiftRight raw 8) 63
               let v:=Nat.land (Nat.shiftRight raw 14) 15
               let K7:=Nat.add (Nat.shiftLeft cur 20)
                 (Nat.add 1 (Nat.add (Nat.shiftLeft a 1) (Nat.add (Nat.shiftLeft b 8) (Nat.shiftLeft v 15))))
               (Nat.sub rem 5,Nat.shiftRight raw 20,K7,acc)))
            (let b:=Nat.land (Nat.shiftRight raw 2) 63
             let v:=Nat.land (Nat.shiftRight raw 8) 15
             let K7:=Nat.add (Nat.shiftLeft cur 13)
               (Nat.add (Nat.shiftLeft b 1) (Nat.shiftLeft v 8))
             (Nat.sub rem 3,Nat.shiftRight raw 12,K7,acc)))
      (0,s1)
noncomputable def Opn:Nat ->Nat × Nat × Nat × List Nat ->Nat × Nat × Nat × List Nat:=
  @Nat.rec (fun _=>Nat × Nat × Nat × List Nat ->Nat × Nat × Nat × List Nat) (fun s=>s)
    (fun _ ih s=>@Bool.casesOn (fun _=>Nat × Nat × Nat × List Nat) (Nat.beq s.1 0) (ih (O5r s)) s)
noncomputable def dL (n code:Nat):List Nat:=
  (@Nat.rec (fun _=>Nat × Nat × Nat × List Nat ->Nat × Nat × Nat × List Nat) (fun s=>s)
    (fun _ ih s=>@Bool.casesOn (fun _=>Nat × Nat × Nat × List Nat) (Nat.beq s.1 0) (ih (Opn 128 s)) s)
    64 (n,On0 code,0,[])).2.2.2
end ProximityPrize.SubmissionBinaryLower.ZW2
end ZW2Engine
