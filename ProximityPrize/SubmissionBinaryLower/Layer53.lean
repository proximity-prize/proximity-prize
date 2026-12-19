import ProximityPrize.SubmissionBinaryLower.Lane53
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
open B6407NativePlace
set_option maxHeartbeats 1700000
set_option maxRecDepth 5200
namespace Frame53
variable {k r e w a H G c b v i p T u z L xT:ℤ}
theorem basics (h:Frame53 k r e w a H G c b v i p T u z L xT):
  e≤r∧0≤u∧u≤1∧2*u≤T∧v+u≤1∧v+3*u≤a∧u≤k+i∧2*u≤r+i ∧
  e+u≤r+i∧0≤a-a%2∧a-a%2≤a∧a≤1+(a-a%2)∧G-H≤c ∧
  5*(8*k-4*w-34-31*i)-40*r≤3*(p+8*T+4*u):=by
 have hh:=h.q.hH
 have gi:G-H≤c:=by
  have m0:(G/H)%2≤1:=by omega
  nlinarith only [h.hc,hh,m0]
 have he:=h.q.he
 have hr:=h.q.hr
 have hv:=h.q.hv
 have ha:=h.q.ha
 have hi:=h.q.hi
 have hk:=h.q.hK
 have hp:=h.q.hp
 have va:v≤a:=by
  by_cases y:v=1
  ·have :=(h.q.hv1 y).1;omega
  omega
 obtain ⟨n,_,vz,dis,t1,_⟩:=h.pay.pole
 have uv:v+u≤1:=by
  rcases dis with z|⟨z,_⟩
  ·omega
  have :=vz (by omega)
  omega
 have paid:=h.pay.pos
 have big:=h.pay.large
 clear * - gi he hr hv ha hi hk hp va n dis t1 uv paid big
 refine ⟨by omega,by omega,by omega,by omega,uv,by omega,by omega,by omega,
  by omega,by omega,by omega,by omega,gi,?_⟩
 by_cases y:0<8*k-4*w-34-31*i
 ·have :=big y;omega
 omega
theorem modT (h:Frame53 k r e w a H G c b v i p T u z L xT):(T-2*u)%4=0:=by
 obtain ⟨_,_,_,d,h1,h0⟩:=h.pay.pole
 omega
theorem fix (h:Frame53 k r e w a H G c b v i p T u z L xT):
  T≤0∨(2≤T∧v≤0∧5*(8*k-4*w+a+e)-18*T+10*u≤p) :=by
 obtain ⟨_,even,v0,_⟩:=h.pay.pole
 by_cases z:0<T
 ·exact .inr ⟨by omega,(v0 z).le,h.pay.fixed z⟩
 exact .inl (by omega)

theorem z54 (h:Frame53 k r e w a H 0 c b v i p T u z L xT):
 (T≤0∧5*(8*k-4*w+a+e)+15-62*i-31-15*a-20*4≤2*p) ∨
 (T≤0∧5*(8*k-4*w+a+e)+15-62*i-31-15*a-20*(a+4-4*w)≤2*p) ∨
 (T≤0∧5*(8*k-4*w+a+e)+15-62*i-31-15*a-20*(3*r-2*a+3)≤2*p) ∨
 (T≤0∧5*(8*k-4*w+a+e)+15-62*i-31-15*a-20*(4*a-6*w-2*r+2)≤2*p) ∨
 (T≤0∧5*(8*k-4*w+a+e)+15-62*i-31-15*a-20*(3*a-5*w-2*r+1)≤2*p) ∨
 (T≤0∧k≤a-2*w)∨(2≤T∧5*(8*k-4*w+a+e)-18*T+10*u≤p)∨(T≤0∧8*k-4*w+a+e≤24+9+31*i):=by
 rcases h.fix with t|⟨t,_,g⟩
 ·have l:=h.pay.litZ rfl (le_antisymm t h.pay.pole.1)
  dsimp only [Light54.Cost,Light54.ZeroLimit] at l
  omega
 exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨t,g⟩))))))
theorem m54 (h:Frame53 k r e w a H G c b v i p T u z L xT) (q:High53 k r e w a H G b v i):
 (T≤0∧5*(8*k-4*w+a+e)+15*e-62*i-31-15*a-20*(2*r-w+1+e-a)≤2*p) ∨
 (T≤0∧5*(8*k-4*w+a+e)+15*e-62*i-31-15*a-20*(1+3*e)≤2*p) ∨
 (2≤T∧5*(8*k-4*w+a+e)-18*T+10*u≤p)∨(T≤0∧8*k-4*w+a+e≤24+9*e+31*i):=by
 rcases h.fix with t|⟨t,_,g⟩
 ·have l:=h.pay.litH (by have:=q.hi;have:=h.q.hH;omega) q.hw q.eq (le_antisymm t h.pay.pole.1)
  dsimp only [Light54.Cost,Light54.HighLimit] at l
  omega
 exact .inr (.inr (.inl ⟨t,g⟩))
theorem large (h:Frame53 k r e w a H G c b v i p T u z L xT) (hr:2≤r) :
  5*(8*k-4*w-34-31*i)-40*r+66≤3*(p+8*T+4*u):=by
 by_cases x:0<8*k-4*w-34-31*i
 ·exact h.pay.large x
 have pos:=h.pay.pos
 obtain ⟨tn,_,_,dis,_⟩:=h.pay.pole
 omega
theorem bucket (h:Frame53 k r e w a H G c b v i p T u z L xT) (hg:H≤G):
  G=H∨(G=2*H∧c=G)∨(G=3*H∧2*G≤3*c)∨(4*H≤G∧4*H≤c) :=by
 have hh:=h.q.hH
 rcases charge37 hh h.hg h.hc hg with h1|h2|h3|⟨h4,_⟩
 ·exact .inl h1
 ·exact .inr (.inl h2)
 ·exact .inr (.inr (.inl h3))
 refine .inr (.inr (.inr ⟨h4,?_⟩))
 have hc:=h.hc
 obtain ⟨m,eq⟩:=h.hg
 rw [eq,Int.mul_ediv_cancel_left m (by omega:H≠0)] at hc
 have hp:4≤m:=by by_contra! t; nlinarith only [t,h4,hh,eq]
 have mm:4≤m - m%2:=by omega
 nlinarith only [mm,hh,hc]
theorem noG (h:Frame53 k r e w a H 0 c b v i p T u z L xT) (q:Zero53 k r e w v i):
  e+i+v≤1∧e+2*v+2*u≤r∧e+2*v≤r-w+i∧2*v≤k+i∧0≤k+w+i∧2*w-2*i≤a∧a≤2*r+1+i:=by
 obtain ⟨_,rw,vk,vw⟩:=numZero50 h.q q.hw q.gap q.neg q.hv
 have he:=h.q.he
 have hr:=h.q.hr
 have hi:=h.q.hi
 have hv:=h.q.hv
 have hp:=h.q.hp
 have src:=q.src
 have vv:=q.hv
 obtain ⟨_,_,_,_,uv,_,_,ru,_⟩:=h.basics
 have pole:=h.pay.pole.2.2.2.1
 refine ⟨?_,?_,by omega,by omega,by omega,h.pay.tight rfl⟩
 all_goals
  by_cases hv0:v=1
  ·have :=vv hv0;omega
  by_cases hi0:i=1
  ·have :=src hi0;omega
  omega
theorem noGPay (h:Frame53 k r e w a H 0 c b v i p T u z L xT):
  8*k-4*w+a+e≤34+31*i-1 ∨
  (2≤T∧5*(8*k-4*w+a+e)-18*T+10*u≤p) ∨
  5*(8*k-4*w+a+e)-40*r+10*a-2≤3*(p+34+31*i):=by
 by_cases lo:0≤8*k-4*w-34-31*i+a+e
 ·rcases h.fix with t|⟨t,_,g⟩
  ·exact .inr (.inr (h.pay.zero rfl (le_antisymm t h.pay.pole.1) lo))
  exact .inr (.inl ⟨t,g⟩)
 omega
theorem outside (h:Frame53 k r e w a H G c b v i p T u z L xT)
  (hg:H≤G) (hw:w≤r) (hc:2*G-i≤r∨2*G+a≤w+r):
  e≤2*k-w+4*i-4*v-b+r-w∧G≤r∧H+e≤r ∧
  5*(8*k-4*w-34-31*i)-40*r+66≤3*(p+8*T+4*u) :=by
 obtain ⟨_,co,rg,re⟩:=numFar50 h.q h.b0 h.bi h.so h.hd hg hw hc
 exact ⟨co,rg,re,h.large (by have :=h.q.hH;omega)⟩
theorem peak (h:Frame53 k r e w a H G c b v i p T u z L xT) (q:High53 k r e w a H G b v i):
  2*(3*r-2*G)≥3*(a-i)+e∧e+b≤(2*k-w+3*i-4*v-b)+a+i ∧
  5*(8*k-4*w-34-31*i)-40*r+66≤3*(p+8*T+4*u) :=by
 have hv:=h.q.hv
 have hi:=h.q.hi
 have he:=h.q.he
 have src:=q.src
 obtain ⟨_,_,_,_,t1,t2,_⟩:=numMain50 h.q h.b0 h.bi h.so (by omega) (by omega) q.eq q.w2 q.w5 _ _ rfl rfl
 have rc:2≤r:=by have :=q.hi;have :=h.q.hH;have :=q.eq;have :=q.w2;have :=h.q.ha;omega
 exact ⟨t1,t2,h.large rc⟩
theorem mid (h:Frame53 k r e w a H G c b v i p T u z L xT) (hg:H≤G):
  w≤r+i∨2*(w-G-i)≤r-e∨8*k-4*w+a+e≤34+31*i-1 ∨
  5*(8*k-4*w-34-31*i)-20*r+10*w-5*a+66≤3*(p+8*T) :=by
 have hp:0<G:=by have:=h.q.hH;omega
 have hm:=h.pay.mid hp
 by_cases h1:r+i<w
 ·by_cases h2:r-e<2*(w-G-i)
  ·by_cases h3:0≤8*k-4*w-34-31*i+a+e
   ·exact .inr (.inr (.inr (hm h1 h2 h3)))
   omega
  omega
 omega
theorem direct (h:Frame53 k r e w a H G c b v i p T u z L xT) (hg:H≤G):
  w≤r+i∨(2≤T∧5*(8*k-4*w+a+e)-18*T+10*u≤p)∨1≤e∨8*k-4*w+a+e≤33 ∨
  5*(8*k-4*w+a+e)-104-20*(2*r-w)-10*a≤3*p :=by
 have hp:0<G:=by have:=h.q.hH;omega
 by_cases h1:r+i<w
 ·rcases h.fix with t|⟨t,_,g⟩
  ·by_cases he:e=0
   ·by_cases big:34≤8*k-4*w+a+e
    ·exact .inr (.inr (.inr (.inr (h.pay.direct hp h1 (le_antisymm t h.pay.pole.1) he big))))
    omega
   have :=h.q.he;omega
  exact .inr (.inl ⟨t,g⟩)
 omega
end Frame53
theorem evenDelta53 {H s:ℤ} (hp:16≤H) (hd:H∣2*s):
  4*s≤4*H∨4*s=6*H∨8*H≤4*s:=by
 obtain ⟨m,hm⟩:=hd
 rcases (show m≤2∨m=3∨4≤m by omega) with l|e|g
 ·left;nlinarith only [l,hp,hm]
 ·right;left;rw [e] at hm;omega
 right;right;nlinarith only [g,hp,hm]
