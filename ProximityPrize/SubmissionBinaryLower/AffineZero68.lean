import ProximityPrize.SubmissionBinaryLower.ScoreSiteE32x60
set_option Elab.async false

set_option linter.all false

section UnitPriceSiteF128y60
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39.Frame53
section
open B6407NativePlace
set_option maxHeartbeats 2000000
variable {k r e w a H G c b v i p T u z L xT:ℤ}
theorem zero66 (h:Frame53 k r e w a H 0 c b v i p T u z L xT):
 2≤T ∨ k≤a-2*w ∨ e≤0 ∨ a≤2*r:=by
 rcases h.fix with t|⟨t,_,_⟩
 ·right
  by_cases sz:k≤a-2*w
  ·exact .inl sz
  right
  have eq:=(h.pay.litZ rfl (le_antisymm t h.pay.pole.1)).resolve_left sz
  have s:=eq.2.1
  have u0:=h.q.he.2
  omega
 exact .inl t
theorem zeros60 (h:Frame53 k r e w a H 0 c b v i p T u z L xT):
 (2≤T∧5*(8*k-4*w+a+e)-18*T+10*u≤p) ∨
 (T≤0∧k≤a-2*w) ∨
 (T≤0∧a-2*w+1≤k∧r+2*w≤2*a∧5*(8*k-4*w+a+e)-42*i-16-15*a-20*(3+v-2*i)≤2*p) ∨
 (T≤0∧a-2*w+1≤k∧r+2*w≤2*a∧5*(8*k-4*w+a+e)-42*i-16-15*a-20*(a+3-4*w)≤2*p) ∨
 (T≤0∧a-2*w+1≤k∧r+2*w≤2*a∧5*(8*k-4*w+a+e)-42*i-16-15*a-20*(3*r-2*a+3)≤2*p) ∨
 (T≤0∧a-2*w+1≤k∧r+2*w≤2*a∧5*(8*k-4*w+a+e)-42*i-16-15*a-10*(7*a-12*w-4*r+3)≤2*p) ∨
 (T≤0∧a-2*w+1≤k∧r+2*w≤2*a∧5*(8*k-4*w+a+e)-42*i-16-15*a-20*(3*a-5*w-2*r+1)≤2*p):=by
 rcases h.fix with t|⟨t,_,g⟩
 ·right
  by_cases sz:k≤a-2*w
  ·exact .inl ⟨t,sz⟩
  right
  have l:=h.pay.litZ rfl (le_antisymm t h.pay.pole.1)
  obtain ⟨d,_,hc⟩:=l.resolve_left sz
  unfold Light54.Cost Light54.ZeroLimit at hc
  simp only[max_def] at hc
  split_ifs at hc<;>omega
 exact .inl ⟨t,g⟩
theorem mains60 (h:Frame53 k r e w a H G c b v i p T u z L xT) (q:High53 k r e w a H G b v i):
 (2≤T∧5*(8*k-4*w+a+e)-18*T+10*u≤p) ∨
 (T≤0∧0≤2*r-w+e-a∧3*e+v-2*i≤2*r-w+1+e-a∧
  5*(8*k-4*w+a+e)+15*e-42*i-31-15*a-20*(2*r-w+1+e-a)≤2*p) ∨
 (T≤0∧2≤3*e+v-2*i∧2*r-w+1+e-a≤3*e+v-2*i∧
  5*(8*k-4*w+a+e)+15*e-42*i-31-15*a-20*(3*e+v-2*i)≤2*p) ∨
 (T≤0∧2*r-w+1+e-a≤0∧3*e+v-2*i≤1∧5*(8*k-4*w+a+e)+35*e-25-21*i≤p∧
  5*(8*k-4*w+a+e)+15*e-42*i-31-15*a-20*(2*r-w+1+e-a)≤2*p) ∨
 (T≤0∧2*r-w+1+e-a≤0∧3*e+v-2*i≤1∧5*(8*k-4*w+a+e)+35*e-25-21*i≤p∧
  5*(8*k-4*w+a+e)+15*e-42*i-31-15*a-20*(3*e+v-2*i)≤2*p):=by
 rcases h.fix with t|⟨t,_,g⟩
 ·right
  obtain ⟨l,extra,_⟩:=h.pay.litH (by have:=q.hi;have:=h.q.hH;omega) q.hw q.eq (le_antisymm t h.pay.pole.1)
  unfold Light54.HighLimit at l
  simp only[max_def] at l
  split_ifs at l<;>omega
 exact .inl ⟨t,g⟩
theorem better72 (h:Frame53 k r e w a H G c b v i p T u z L xT) (q:High53 k r e w a H G b v i):
 2 ≤ T ∨ 1 ≤ i ∨ a ≤ 1 ∨ e = 0 ∨ a ≤ 2*r-w ∨ 80*k+5*w+40*a≤4*p+90*r+152:=by
 rcases h.fix with t|⟨t,_,_⟩
 ·have hh:=(h.pay.litH (by have:=q.hi;have:=h.q.hH;omega) q.hw q.eq (le_antisymm t h.pay.pole.1)).2.2
  have he:=h.q.he
  have hi:=h.q.hi
  omega
 exact .inl t
theorem highCash64 (h:Frame53 k r e w a H G c b v i p T u z L xT) (q:High53 k r e w a H G b v i):
 (2≤T∧5*(8*k-4*w+a+e)-18*T+10*u≤p) ∨ (a≤1) ∨
 (T≤0∧2≤a∧3*e+v-2*i≤2*r-w+1+e-a∧
  5*(8*k-4*w+a+e)+15*e-42*i-21-15*a-20*(2*r-w+1+e-a)≤2*p) ∨
 (T≤0∧2≤a∧2*r-w+1+e-a≤3*e+v-2*i∧
  5*(8*k-4*w+a+e)+15*e-42*i-21-15*a-20*(3*e+v-2*i)≤2*p):=by
 rcases h.fix with t|⟨t,_,g⟩
 ·right
  by_cases low:a≤1
  ·exact .inl low
  right
  obtain ⟨l,_⟩:=h.pay.litH (by have:=q.hi;have:=h.q.hH;omega) q.hw q.eq (le_antisymm t h.pay.pole.1)
  unfold Light54.HighLimit at l
  simp only[max_def] at l
  split_ifs at l<;>omega
 exact .inl ⟨t,g⟩
theorem high72 (h:Frame53 k r e w a H G c b v i p T u z L xT) (q:High53 k r e w a H G b v i):
 (2≤T∧5*(8*k-4*w+a+e)-18*T+10*u≤p) ∨ (a=1) ∨
 (T≤0∧3*e+v-2*i≤2*r-w+1+e-a∧
  5*(8*k-4*w+a+e)+15*e-42*i-21-15*a-20*(2*r-w+1+e-a)≤2*p) ∨
 (T≤0∧2*r-w+1+e-a≤3*e+v-2*i∧
  5*(8*k-4*w+a+e)+15*e-42*i-21-15*a-20*(3*e+v-2*i)≤2*p):=by
 rcases h.fix with t|⟨t,_,g⟩
 ·right
  by_cases low:a=1
  ·exact .inl low
  right
  obtain ⟨l,_⟩:=h.pay.litH (by have:=q.hi;have:=h.q.hH;omega) q.hw q.eq (le_antisymm t h.pay.pole.1)
  unfold Light54.HighLimit at l
  simp only[max_def] at l
  split_ifs at l<;>omega
 exact .inl ⟨t,g⟩
end
section
theorem neg {k r e w a H c b v i p T u z L xT:ℤ}
 (h:Frame53 k r e w a H 0 c b v i p T u z L xT) (q:Zero53 k r e w v i):
 0≤w∨(w≤ -1∧v≤k+w):=by
 by_cases m:0≤w
 ·exact .inl m
 have hi:=h.q.hi
 have hv:=h.q.hv
 have ng:=q.neg (by omega)
 by_cases h1:v=1
 ·have :=(q.hv h1).2.2.2 (by omega)
  omega
 omega
end
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39.Frame53
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem rF128y60p0 {P:ℤ} (hp:128≤P):Rules53 .f P ⟨1435187905,1418135201,-1331614180,328356080,771644160,-498200764,-103206010,0,229413410,0,20000000,262491137,-544513445,2120,34649176,6146917,12915938⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have D:=h.q.hc
  have F:=h.q.hL
  have I:=h.q.hX
  have J:=h.pay.floor
  have K:=h.cz
  have M:=h.q.he.1
  have N:=h.q.he.2
  have Q:=h.oddLimit
  have R:=h.q.hr
  have S:=h.so
  have U:=h.bi
  have V:=h.q.hi
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩
  ·linarith only[lev,V,S,B,A,ur,ue,yn,D,K,ezr,erz,kz,l,x,y,Q]
  ·rcases h.zeros60 with ⟨s0x,s0x1⟩|⟨s0x,s0x1⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩
   ·linarith only[lev,U,R,M,B,A,ur,D,rb,K,F,I,erz,az,ar,t,y,s0x,s0x1]
   ·linarith only[lev,U,R,M,B,A,ur,D,rb,K,F,I,ezr,erz,ar,t,y,s0x1]
   ·linarith only[lev,U,R,M,B,A,ut,ur,D,K,F,I,erz,az,ar,t,y,s0x3]
   ·linarith only[lev,U,R,M,A,ur,yn,D,rb,K,F,I,ezr,erz,ar,t,y,Q,s0x3]
   ·linarith only[lev,U,R,M,S,B,A,ur,D,K,F,I,ezr,erz,az,t,y,s0x3]
   ·linarith only[lev,V,U,h.q.hv.2,A,un,D,rb,K,F,I,ez,ezr,erz,ar,t,y,s0x3]
   ·linarith only[lev,V,U,M,A,un,yn,D,rb,K,F,I,ezr,erz,ar,t,y,Q,s0x3]
  ·have low:4*(k-r+w)≤ -H:=by have:=h.q.hH;omega
   rcases h.zeros60 with ⟨s0x,s0x1⟩|⟨s0x,s0x1⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩
   ·linarith only[lev,h.q.ha,N,S,B,uv,uk,D,K,F,I,kz,kwz,az,low,y,s0x,s0x1]
   ·linarith only[lev,V,U,B,ut,uv,uk,D,K,F,I,ez,kz,kwz,low,y,s0x]
   ·linarith only[lev,N,S,B,A,uv,uk,D,J,K,F,I,kz,kwz,low,y,s0x1,s0x2]
   ·linarith only[lev,N,S,B,A,uv,uk,D,J,K,F,I,kz,kwz,low,y,s0x1,s0x2]
   ·linarith only[lev,N,S,B,A,uv,uk,D,J,K,F,I,kz,kwz,low,y,s0x1,s0x2]
   ·linarith only[lev,N,S,B,A,uv,uk,D,J,K,F,I,kz,kwz,low,y,s0x1,s0x3]
   ·linarith only[lev,N,S,B,A,uv,uk,D,J,K,F,I,kz,kwz,low,y,s0x1,s0x3]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.pay.floor
  have D:=h.q.hX
  have F:=h.pay.pos
  have I:=h.q.hc
  have J:=h.q.hL
  have K:=h.b0
  have M:=h.cz
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨qf,fx⟩:=cost
  change FarP45 _ _ _ at qf
  rcases qf with ⟨t,y⟩|⟨t,y⟩
  ·rcases fx (by have:=h.q.hH;omega) with x|x
   ·linarith only[lev,K,h.q.ha,h.q.he.2,h.so,F,A,uv,uk,ue,I,B,M,J,D,hg,her,y,x]
   ·linarith only[lev,K,h.q.hv.2,h.q.he.2,h.so,F,A,uv,ue,I,M,J,D,hg,her,lf,y,x]
  ·rcases hp with a1|⟨a1,l⟩|a1
   ·linarith only[lev,h.q.hi,K,h.so,F,A,uv,av,uk,cm,B,M,J,D,ef,gr,her,t,y]
   ·linarith only[lev,h.q.hi,K,h.q.ha,A,uv,uk,I,cm,B,M,D,ef,gr,her,lf,a1,l,y]
   ·linarith only[lev,K,A,ut,uv,av,uk,I,cm,B,M,J,D,ef,gr,her,lf,a1,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have D:=h.q.he.2
  have F:=h.b0
  have I:=h.so
  have J:=h.cz
  have K:=h.pay.floor
  have N:=h.q.hi
  have Q:=h.q.ha
  have R:=h.q.hc
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=N;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g|g
  ·specialize eqn g
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
   ·rcases nu with s0x|s0x
    ·linarith only[lev,F,Q,D,I,B,A,uv,uk,ue,R,K,J,hg,hs,lmu,xmu,t,y,s0x]
    ·linarith only[lev,F,D,I,B,A,uv,ue,R,rb,J,hg,hk,rv,lmu,xmu,t,y,s0x]
   ·rcases nu with s0x|s0x
    ·linarith only[lev,F,Q,D,I,B,A,uv,uk,ue,R,K,J,hg,hs,xmu,t,l,y,s0x]
    ·linarith only[lev,F,D,I,B,A,uv,ue,R,rb,J,hg,hk,rv,xmu,t,l,y,s0x]
   ·rcases nu with s0x|s0x
    ·linarith only[lev,F,Q,D,I,B,A,uv,uk,ue,R,K,J,hg,hs,lmu,xmu,t,y,s0x]
    ·linarith only[lev,F,Q,D,I,B,A,uv,ue,R,K,J,hg,hk,rv,lmu,xmu,t,y,s0x]
   ·rcases h.fix with s0x|⟨s0x,s0x1,s0x2⟩
    ·rcases h.vCases with s1x|⟨s1x,s1x1,s1x2,s1x3,s1x4,s1x5⟩
     ·linarith only[lev,N,F,I,B,A,uv,uk,ur,ue,cm,J,rv,l,x,y,g,s1x]
     ·have s1x6:1≤e:=by have:=N;omega
      have s1x7:=hv s1x
      linarith only[lev,N,F,D,I,B,A,uv,ue,cm,J,hk,rv,l,x,y,g,s1x7]
    ·linarith only[lev,F,Q,I,B,uv,uk,ue,cm,rb,J,hk,rv,l,x,y,g,s0x,s0x2]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0x|s0x
   ·linarith only[lev,F,Q,D,I,B,A,uv,uk,ue,R,cm,K,J,hs,hL,hX,g,y,s0x]
   ·rcases nearDiv53 nuq with s1x|⟨s1x,s1x1⟩
    ·linarith only[lev,F,D,I,B,A,uv,ue,cm,rb,J,hk,rv,lmu,xmu,g,y,s0x,s1x]
    ·rcases h.bucket hg with s2x|⟨s2x,s2x1⟩|⟨s2x,s2x1⟩|⟨s2x,s2x1⟩
     ·linarith only[lev,F,D,I,B,A,uv,ue,cm,rb,J,hk,rv,xmu,g,y,s0x,s1x,s2x]
     ·linarith only[lev,F,D,I,B,A,uv,ue,rb,J,hk,rv,hL,hX,g,y,s0x,s1x,s2x1]
     ·rcases h.fix with s3x|⟨s3x,s3x1,s3x2⟩
      ·rcases h.vCases with s4x|⟨s4x,s4x1,s4x2,s4x3,s4x4,s4x5⟩
       ·linarith only[lev,N,F,I,B,A,ut,uv,uk,ue,J,rv,xmu,y,s0x,s1x,s2x,s2x1,s4x]
       ·have s4x6:1≤e:=by have:=N;omega
        have s4x7:=hv s4x
        linarith only[lev,N,F,D,I,B,A,uv,ue,J,hk,rv,xmu,y,s1x,s1x1,s2x,s2x1,s4x7]
      ·linarith only[lev,F,Q,I,B,uv,ue,rb,J,hk,rv,xmu,y,s0x,s1x,s2x,s2x1,s3x,s3x1,s3x2]
     ·linarith only[lev,F,D,I,B,A,uv,ue,cm,rb,J,hk,rv,hL,hX,y,s0x,s1x,s2x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hX
  have F:=h.pay.pos
  have I:=h.q.ha
  have J:=h.cz
  have K:=h.pay.floor
  have M:=h.q.hi
  have N:=h.bi
  have Q:=h.q.hc
  have R:=h.q.hL
  have S:=h.b0
  have U:=h.q.hp
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  obtain ⟨lm,la,lb⟩:=h.peak high
  have hw:r+1≤w:=high.hw
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g|⟨g,cg⟩|⟨g,cg⟩|⟨g,cg⟩
  ·specialize one g
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y⟩|⟨t,y⟩|⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y,_⟩|⟨t,y⟩
   ·linarith only[lev,S,F,A,ut,uv,av,ue,Q,K,J,hg,high.eq,la,lb,y,t,l,x]
   ·linarith only[lev,S,I,F,A,uv,av,ue,Q,K,J,R,hg,high.eq,lm,la,y,t,x]
   ·linarith only[lev,S,I,B,F,A,uv,av,ue,Q,K,J,D,hg,high.eq,lm,la,y,l]
   ·linarith only[lev,M,S,I,B,F,A,ut,av,Q,K,J,R,D,hg,high.eq,la,y,t]
   ·linarith only[lev,S,I,B,F,A,uv,av,Q,K,J,hg,high.eq,lm,la,y,t,l,x]
   ·linarith only[lev,M,S,I,B,F,A,ut,av,Q,J,R,hg,high.eq,lm,la,y,t,x]
   ·rcases h.mains60 high with ⟨s0x,s0x1⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩
    ·linarith only[lev,S,I,B,F,av,cm,J,D,high.w2,high.w5,lm,la,g,y,t,l,s0x,s0x1]
    ·rcases h.vCases with s1x|⟨s1x,s1x1,s1x2,s1x3,s1x4,s1x5⟩
     ·linarith only[lev,M,N,I,A,av,cm,J,D,high.eq,high.w2,lm,g,y,t,l,s0x2,s0x3,s1x]
     ·have s1x6:1≤e:=by have:=M;omega
      linarith only[lev,M,N,A,ut,av,cm,J,D,high.eq,high.w2,high.w5,g,y,t,l,s0x2,s0x3,s1x1]
    ·rcases h.vCases with s1x|⟨s1x,s1x1,s1x2,s1x3,s1x4,s1x5⟩
     ·rcases splitGap53 U (by decide) (42) with s2x|s2x
      ·linarith only[lev,N,I,B,A,av,cm,J,D,high.eq,high.w2,high.w5,lm,g,y,t,l,s0x3,s2x]
      ·rcases step53 k (108) with s3x|s3x
       ·linarith only[lev,N,B,ut,av,cm,J,D,high.eq,high.w5,lm,g,y,t,l,s0x,s0x3,s1x,s2x,s3x]
       ·rcases splitGap53 U (by decide) (43) with s4x|s4x
        ·linarith only[lev,M,N,I,B,A,av,Q,J,D,hg,high.eq,lm,y,t,l,s0x3,s1x,s3x,s4x]
        ·rcases step53 k (111) with s5x|s5x
         ·linarith only[lev,M,N,B,ut,av,cm,J,D,high.eq,lm,g,y,t,l,s0x,s0x3,s1x,s4x,s5x]
         ·rcases splitGap53 U (by decide) (44) with s6x|s6x
          ·linarith only[lev,M,N,I,B,A,av,Q,cm,J,D,high.w2,high.w5,lm,y,t,l,s0x3,s5x,s6x]
          ·rcases step53 k (113) with s7x|s7x
           ·linarith only[lev,N,B,ut,av,cm,J,D,high.eq,high.w5,lm,g,y,t,l,s0x,s0x3,s1x,s6x,s7x]
           ·rcases splitGap53 U (by decide) (45) with s8x|s8x
            ·linarith only[lev,M,N,I,B,A,av,Q,J,D,high.eq,high.w5,lm,y,t,l,s0x3,s1x,s7x,s8x]
            ·rcases step53 k (116) with s9x|s9x
             ·linarith only[lev,M,N,B,A,ut,av,cm,J,D,high.eq,lm,g,y,t,l,s0x3,s1x,s8x,s9x]
             ·rcases splitGap53 U (by decide) (46) with s10x|s10x
              ·linarith only[lev,M,N,I,B,A,av,cm,J,D,high.w2,high.w5,lm,g,y,t,l,s0x3,s9x,s10x]
              ·rcases step53 k (118) with s11x|s11x
               ·linarith only[lev,N,B,ut,av,cm,J,D,high.eq,high.w5,lm,g,y,t,l,s0x,s0x3,s1x,s10x,s11x]
               ·rcases splitGap53 U (by decide) (47) with s12x|s12x
                ·linarith only[lev,M,N,I,B,A,av,Q,J,D,high.eq,high.w5,lm,y,t,l,s0x3,s1x,s11x,s12x]
                ·rcases step53 k (121) with s13x|s13x
                 ·linarith only[lev,M,N,B,A,ut,av,cm,J,D,high.eq,lm,g,y,t,l,s0x3,s1x,s12x,s13x]
                 ·rcases splitGap53 U (by decide) (48) with s14x|s14x
                  ·linarith only[lev,M,N,I,B,A,av,cm,J,D,high.w2,high.w5,lm,g,y,t,l,s0x3,s13x,s14x]
                  ·linarith only[lev,M,N,B,A,ut,av,cm,J,D,high.eq,high.w5,lm,g,y,t,l,s0x3,s1x,s14x]
     ·have s1x6:1≤e:=by have:=M;omega
      linarith only[lev,M,N,B,ut,cm,J,D,high.w2,high.w5,lm,g,y,t,l,s0x3,s1x,s1x1,s1x5]
    ·linarith only[lev,I,F,ut,av,cm,J,D,high.w2,high.w5,lm,la,g,y,t,l,s0x2,s0x3,s0x4]
    ·linarith only[lev,I,F,ut,av,cm,K,J,D,high.w2,high.w5,lm,la,g,y,t,l,s0x3,s0x4]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[lev,S,B,F,A,uv,av,cm,K,J,R,D,high.w2,high.w5,lm,la,g,y7,eq7]
    ·linarith only[lev,S,B,F,A,uv,av,cm,K,J,R,D,high.w2,high.w5,lm,la,g,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   linarith only[lev,S,I,F,A,uv,uk,ue,J,R,D,high.eq,high.w2,lm,la,lb,g,cg,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   linarith only[lev,S,I,F,A,uv,ue,K,J,R,D,high.eq,high.w2,lm,la,lb,g,cg,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[lev,S,I,F,A,uv,uk,ue,cm,J,R,D,high.eq,high.w2,lm,la,lb,cg,y]
theorem rF128y60p1 {P:ℤ} (hp:128≤P):Rules53 .f P ⟨6303629368,4733421882,-15039093880,3383300220,4147641493,-5840605311,-1327324355,0,1289531002,3312955932,0,2960,-2927359912,2120,191274374,0,72727795⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.q.hc
  have D:=h.q.hi
  have F:=h.q.hL
  have I:=h.q.he.2
  have J:=h.bi
  have K:=h.cz
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩
  ·linarith only[lev,D,J,A,un,B,K,ezr,erz,kz,kwz,t,l,y]
  ·linarith only[lev,D,J,h.q.he.1,A,un,uv,yn,B,K,F,ezr,erz,t,y,h.oddLimit]
  ·have low:4*(k-r+w)≤ -H:=by have:=h.q.hH;omega
   rcases h.zeros60 with ⟨s0x,s0x1⟩|⟨s0x,s0x1⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩
   ·rcases h.fix with s1x|⟨s1x,s1x1,s1x2⟩
    ·linarith only[lev,D,J,h.so,uv,B,K,F,ez,kz,kwz,low,y,s0x,s1x]
    ·linarith only[lev,J,I,h.so,uv,uk,B,K,F,ez,kwz,low,y,s0x,s1x1]
   ·linarith only[lev,D,J,ut,uv,uk,B,K,F,ez,kz,kwz,low,y,s0x]
   ·linarith only[lev,D,J,I,A,uv,B,K,F,ez,kz,kwz,low,y,s0x1,s0x2]
   ·linarith only[lev,D,J,I,A,uv,B,K,F,ez,kz,kwz,low,y,s0x1,s0x2]
   ·linarith only[lev,D,J,I,A,uv,B,K,F,ez,kz,kwz,low,y,s0x1,s0x2]
   ·linarith only[lev,D,J,I,A,uv,B,K,F,ez,kz,kwz,low,y,s0x1,s0x2]
   ·linarith only[lev,D,J,I,A,uv,B,K,F,ez,kz,kwz,low,y,s0x1,s0x2]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  have D:=h.q.hL
  have F:=h.q.hv.2
  have I:=h.b0
  have J:=h.so
  have K:=h.cz
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨qf,fx⟩:=cost
  change FarP45 _ _ _ at qf
  rcases qf with ⟨t,y⟩|⟨t,y⟩
  ·rcases fx (by have:=h.q.hH;omega) with x|x
   ·linarith only[lev,I,F,h.q.ha,h.q.he.2,J,A,un,uv,ue,h.q.hc,K,D,hg,her,y,x]
   ·linarith only[lev,I,F,J,A,un,uv,ue,yn,h.q.hc,K,D,hg,her,y,x,B]
  ·rcases hp with a1|⟨a1,l⟩|a1
   ·linarith only[lev,h.q.hi,I,J,A,un,uv,yn,cm,K,D,ie,gr,her,t,y,B]
   ·linarith only[lev,h.q.hi,I,J,A,un,uv,ue,yn,cm,K,D,gr,her,a1,y,B]
   ·linarith only[lev,h.q.hi,I,F,J,A,uv,ue,yn,cm,K,D,gr,her,a1,y,B]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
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
  have lev:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=K;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g|g
  ·specialize eqn g
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
   ·rcases nu with s0x|s0x
    ·linarith only[lev,F,D,Q,B,I,A,un,uv,N,J,hg,hs,rv,lmu,t,y,s0x]
    ·linarith only[lev,F,D,B,I,A,un,uv,N,J,hg,hk,rv,lmu,t,y,s0x]
   ·rcases nu with s0x|s0x
    ·linarith only[lev,F,D,Q,B,I,A,un,uv,N,J,hg,hs,rv,t,l,y,s0x]
    ·linarith only[lev,F,D,B,I,A,un,uv,N,J,hg,hk,rv,t,l,y,s0x]
   ·rcases nu with s0x|s0x
    ·linarith only[lev,F,D,Q,B,I,A,un,uv,N,J,hg,hs,rv,lmu,t,y,s0x]
    ·rcases splitGap53 h.q.hp (by decide) (31) with s1x|s1x
     ·linarith only[lev,F,D,B,I,A,un,uv,N,J,hg,hk,lmu,t,y,s0x,s1x]
     ·linarith only[lev,F,D,B,I,A,un,uv,N,J,hg,hk,rv,lmu,t,y,s0x,s1x]
   ·rcases h.fix with s0x|⟨s0x,s0x1,s0x2⟩
    ·rcases h.vCases with s1x|⟨s1x,s1x1,s1x2,s1x3,s1x4,s1x5⟩
     ·linarith only[lev,F,re,I,A,uv,ue,cm,J,hk,rv,hL,l,y,g,s1x]
     ·have s1x6:1≤e:=by have:=K;omega
      have s1x7:=hv s1x
      linarith only[lev,K,F,B,I,ut,uv,ue,cm,J,hk,rv,l,y,g,s1x7]
    ·linarith only[lev,F,re,I,uv,ue,cm,J,hk,rv,hL,l,y,g,s0x,s0x1]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0x|s0x
   ·linarith only[lev,K,F,Q,B,I,A,un,uv,N,cm,J,hs,rv,hL,g,y,s0x]
   ·rcases nearDiv53 nuq with s1x|⟨s1x,s1x1⟩
    ·linarith only[lev,F,D,B,I,A,un,uv,cm,J,hk,rv,lmu,g,y,s0x,s1x]
    ·rcases h.bucket hg with s2x|⟨s2x,s2x1⟩|⟨s2x,s2x1⟩|⟨s2x,s2x1⟩
     ·linarith only[lev,K,F,B,I,A,uv,ue,cm,J,hk,rv,g,y,s0x,s1x,s2x]
     ·linarith only[lev,K,F,B,I,A,uv,ue,J,hk,rv,hL,g,y,s0x,s1x,s2x1]
     ·rcases h.fix with s3x|⟨s3x,s3x1,s3x2⟩
      ·rcases h.vCases with s4x|⟨s4x,s4x1,s4x2,s4x3,s4x4,s4x5⟩
       ·linarith only[lev,F,re,I,A,uv,ue,J,hk,rv,hL,y,s1x,s1x1,s2x,s2x1,s4x]
       ·have s4x6:1≤e:=by have:=K;omega
        have s4x7:=hv s4x
        linarith only[lev,K,F,B,I,ut,uv,ue,J,hk,rv,y,s1x,s1x1,s2x,s2x1,s4x7]
      ·linarith only[lev,F,re,I,uv,ue,J,hk,rv,hL,y,s1x,s1x1,s2x,s2x1,s3x,s3x1]
     ·linarith only[lev,K,F,B,I,A,uv,ue,cm,J,hk,rv,hL,y,s0x,s1x,s2x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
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
  have lev:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  obtain ⟨lm,la,lb⟩:=h.peak high
  have hw:r+1≤w:=high.hw
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g|⟨g,cg⟩|⟨g,cg⟩|⟨g,cg⟩
  ·specialize one g
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y⟩|⟨t,y⟩|⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y,_⟩|⟨t,y⟩
   ·linarith only[lev,K,A,B,D,uv,ue,J,F,hg,high.eq,high.w2,lm,la,y,t,l]
   ·linarith only[lev,K,A,h.q.ha,B,D,uv,J,F,I,hg,high.eq,high.w2,lm,la,y,t]
   ·linarith only[lev,K,A,B,re,M,D,uv,J,F,high.eq,high.w2,lm,la,y,t,l]
   ·linarith only[lev,K,A,B,M,ut,uv,av,J,F,I,hg,high.eq,lm,la,y,t]
   ·linarith only[lev,K,A,h.q.ha,B,D,uv,J,cm,F,high.eq,high.w2,lm,la,y,t,l]
   ·linarith only[lev,K,A,B,M,ut,uv,av,J,F,I,hg,high.eq,lm,la,y,t]
   ·rcases h.mains60 high with ⟨s0x,s0x1⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩
    ·rcases h.fix with s1x|⟨s1x,s1x1,s1x2⟩
     ·linarith only[lev,N,A,B,uv,av,cm,F,high.w2,high.w5,lm,g,y,t,l,s0x,s1x]
     ·linarith only[lev,N,A,B,av,cm,F,high.eq,high.w2,high.w5,lm,g,y,t,l,s0x,s1x1]
    ·rcases h.vCases with s1x|⟨s1x,s1x1,s1x2,s1x3,s1x4,s1x5⟩
     ·linarith only[lev,N,A,ut,uv,av,cm,F,ie,high.eq,high.w2,g,y,t,l,s0x2,s1x]
     ·have s1x6:1≤e:=by have:=Q;omega
      linarith only[lev,Q,N,B,ut,cm,F,high.eq,high.w2,g,y,t,l,s0x2,s1x,s1x1,s1x5]
    ·rcases h.vCases with s1x|⟨s1x,s1x1,s1x2,s1x3,s1x4,s1x5⟩
     ·linarith only[lev,N,B,ut,av,cm,F,high.eq,high.w2,high.w5,lm,g,y,t,l,s0x,s1x]
     ·have s1x6:1≤e:=by have:=Q;omega
      linarith only[lev,Q,N,B,ut,cm,F,high.eq,high.w2,high.w5,g,y,t,l,s1x,s1x1,s1x5]
    ·linarith only[lev,N,A,ut,cm,F,ie,high.eq,high.w2,high.w5,lm,g,y,t,l,s0x,s0x2]
    ·linarith only[lev,N,A,ut,cm,F,ie,high.eq,high.w2,high.w5,lm,g,y,t,l,s0x,s0x2]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[lev,K,A,B,M,D,uv,cm,F,I,high.eq,high.w2,lm,la,g,y7,eq7]
    ·linarith only[lev,K,A,B,M,D,uv,cm,F,I,high.eq,high.w2,lm,la,g,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   linarith only[lev,K,A,B,M,D,uv,ue,F,I,high.eq,hw,high.w2,la,g,cg,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   linarith only[lev,K,A,B,M,D,uv,ue,F,I,high.eq,hw,high.w2,la,g,cg,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[lev,K,A,B,M,D,uv,ue,J,cm,F,I,high.eq,high.w2,la,cg,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitPriceSiteF128y60

section UnitSiteMargin67
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39.Frame53
open B6407NativePlace
set_option maxHeartbeats 2000000
variable {k r e w a H G c b v i p T u z L xT:ℤ}

theorem cash67 (h:Frame53 k r e w a H G c b v i p T u z L xT):
 T≤0 ∨ (2≤T ∧ 5*(8*k-4*w+a+e)-4*T+10*u+48*i-28≤p):=by
 rcases h.fix with t|⟨t,_,_⟩
 ·exact .inl t
 exact .inr ⟨t,h.pay.fixed67 (by omega)⟩

private theorem share67 (q x y z r s t:ℤ)
 (d:0≤q+20*max x (max (min y z) (max r (max (s/6) (t/12))))):
 0≤q+20*x ∨ (0≤q+20*y ∧ 0≤q+20*z) ∨ 0≤q+20*r ∨
 0≤6*q+20*s ∨ 0≤12*q+20*t:=by omega

theorem zero67 (h:Frame53 k r e w a H 0 c b v i p T u z L xT):
 2≤T ∨ k≤a-2*w ∨
 0≤2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+31+15*a+20*(3*(1-e)+v-2*i) ∨
 (0≤2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+31+15*a+20*(a+3*(1-e)+e-4*w) ∧
  0≤2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+31+15*a+20*(2*(1-e)+r+1-2*w)) ∨
 0≤2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+31+15*a+20*(3*r-2*a+2*(1-e)-e+1) ∨
 0≤6*(2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+31+15*a)+20*(-a-12*w+8*r+10*(1-e)-3*e+i+8) ∨
 0≤12*(2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+31+15*a)+20*(-4*a-20*w+16*r+19*(1-e)-7*e+16):=by
 rcases h.fix with t|⟨t,_,_⟩
 ·right
  rcases h.pay.litZ67 rfl (le_antisymm t h.pay.pole.1) with l|d
  ·exact .inl l
  right
  apply share67
  change 0≤2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+31+15*a+20*Light54.cap67 a w r e i v
  split at d <;> omega
 exact .inl t
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39.Frame53
end UnitSiteMargin67

section UnitAffineZero68
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39.Frame53
open B6407NativePlace
set_option maxHeartbeats 2000000
variable {k r e w a H G c b v i p T u z L xT:ℤ}

private theorem sharePlus68 (q x y z r s t:ℤ)
 (d:0≤q+20*max x (max (min y z) (max r (max (s/6) (t/12))))):
 0≤q+20*x ∨ (0≤q+20*y ∧ 0≤q+20*z) ∨ 0≤q+20*r ∨
 0≤6*q+20*s ∨ 0≤12*q+20*t:=by omega

theorem zero67plus (h:Frame53 k r e w a H 0 c b v i p T u z L xT):
 2≤T ∨ k≤a-2*w ∨ a≤1 ∨
 0≤2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+21+15*a+20*(3*(1-e)+v-2*i) ∨
 (0≤2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+21+15*a+20*(a+3*(1-e)+e-4*w) ∧
  0≤2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+21+15*a+20*(2*(1-e)+r+1-2*w)) ∨
 0≤2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+21+15*a+20*(3*r-2*a+2*(1-e)-e+1) ∨
 0≤6*(2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+21+15*a)+20*(-a-12*w+8*r+10*(1-e)-3*e+i+8) ∨
 0≤12*(2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+21+15*a)+20*(-4*a-20*w+16*r+19*(1-e)-7*e+16):=by
 rcases h.fix with t|⟨t,_,_⟩
 ·right
  rcases h.pay.litZ67 rfl (le_antisymm t h.pay.pole.1) with l|d
  ·exact .inl l
  right
  by_cases sm:a≤1
  ·exact .inl sm
  right
  apply sharePlus68
  change 0≤2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+21+15*a+20*Light54.cap67 a w r e i v
  split at d <;> omega
 exact .inl t
theorem zero72 (h:Frame53 k r e w a H 0 c b v i p T u z L xT):
 2≤T ∨ k≤a-2*w ∨ a=1 ∨
 0≤2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+21+15*a+20*(3*(1-e)+v-2*i) ∨
 (0≤2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+21+15*a+20*(a+3*(1-e)+e-4*w) ∧
  0≤2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+21+15*a+20*(2*(1-e)+r+1-2*w)) ∨
 0≤2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+21+15*a+20*(3*r-2*a+2*(1-e)-e+1) ∨
 0≤6*(2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+21+15*a)+20*(-a-12*w+8*r+10*(1-e)-3*e+i+8) ∨
 0≤12*(2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+21+15*a)+20*(-4*a-20*w+16*r+19*(1-e)-7*e+16):=by
 rcases h.fix with t|⟨t,_,_⟩
 ·right
  rcases h.pay.litZ67 rfl (le_antisymm t h.pay.pole.1) with l|d
  ·exact .inl l
  right
  by_cases sm:a=1
  ·exact .inl sm
  right
  apply sharePlus68
  change 0≤2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+21+15*a+20*Light54.cap67 a w r e i v
  split at d <;> omega
 exact .inl t
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39.Frame53
end UnitAffineZero68
