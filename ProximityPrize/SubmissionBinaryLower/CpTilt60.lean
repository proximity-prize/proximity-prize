import ProximityPrize.SubmissionBinaryLower.CpSecond60
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 6400
set_option maxHeartbeats 1000000
namespace Cp60
open Jet60
local notation "∂" => rationalDerivative
local notation "deg" => spatialDegree
variable {F:Type} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "Q" => FractionRing F[X]
set_option linter.unusedSectionVars false
open Companion32
variable {g h x y u z R T ν:FractionRing F[X]} {n d m:ℤ}
open Quad
variable {g₁ h₁ x₁ y₁ u₁ z₁:FractionRing F[X]}
variable (s:Quad g₁ h₁ x₁ y₁ u₁ z₁)
 (ag:g=g₁^2) (ah:h=h₁^2) (ax:x=x₁^2) (ay:y=y₁^2) (au:u=u₁^2) (az:z=z₁^2)
 (rt:h=R/T) (rn:R≠0) (tn:T≠0)
private theorem derivative64 {g ν V:Q} {u:ℤ}
  (gu:g+ν≠0→deg (g+ν)≤u) (u0:0≤u)
  (low: ∃ h:Q,deg (ν+h^8)<8) (ve:g=V^4) (dv:∂ V≠0):
  deg ((∂ V)^4)≤u+7:=by
 obtain ⟨h,hh⟩:=low
 let L:=V+h^2
 have dl:∂ L=∂ V:=by unfold L;rw[rationalDerivative_add,rationalDerivative_square,add_zero]
 have ln:L≠0:=by
  intro z;apply dv;rw[←dl,z]
  exact (rational_derivative_eq_zero_iff_square _).mpr ⟨0,by simp⟩
 have form:L^4=(g+ν)+(ν+h^8):=by
  unfold L
  rw[show (V+h^2)^4=V^4+(h^2)^4 from add_pow_char_pow _ _ 2 2,
   ←pow_mul,←ve,add_assoc,←add_assoc ν,CharTwo.add_self_eq_zero,zero_add]
 have cap:deg (L^4)≤u+7:=by
  have n:=pow_ne_zero 4 ln
  rw[form] at n ⊢
  exact cap_add (fun z=>by have:=gu z;omega) (fun _=>by omega) n
 have bound:=rational_derivative_spatial_degree_le L (dl ▸ dv)
 rw[dl] at bound
 rw[spatialDegree_pow ln] at cap
 rw[spatialDegree_pow dv]
 omega
include s ag ah ax ay au az rt rn tn
theorem tilt (dh:∂ h₁=0) (dg:∂ g₁=0) (dx:∂ x₁≠0)
 (td:4*deg T≤n):
 Chosen true g h x y u z R T n d m:=by
 have dy:∂ y₁≠0:=(dlextra s.base) ▸ dx
 have ly:dl y₁≠0:=div_ne_zero dy s.yn
 have lu:dl u₁≠0:=by rw[s.both dg dh];exact ly
 have lc:=dlmax y₁ s.yn dy
 have vc:deg (T*dl y₁)≤(n/2+2*deg T)/4:=by
  rw[spatialDegree_mul tn ly]
  omega
 refine ⟨.tilt,_,dl y₁,plain63 (by simp),⟨rfl,mul_ne_zero tn ly,ly,vc,lc,?_,by simp⟩⟩
 intro t
 obtain ⟨a,b⟩:=s.liftO ag ah ax ay au az t
 have t1:=flat_order s.gn dg t
 have t2:=flat_order s.hn dh t
 rw[b.ag.2] at t1
 rw[b.ah.2] at t2
 have gu:ord t g%4=0:=by have:=a.a;omega
 have hu:ord t h%4=0:=by have:=a.b;omega
 have hh:=hu
 rw[rt,ord_div t rn tn] at hh
 obtain ⟨o,p⟩:=s.yLow b dy
 have un: -((ord t u/2)%2)≤ord t (dl y₁):=by
  rw[←s.both dg dh]
  exact (lowL b.au).low lu
 refine ⟨?_,⟨a,gu,hu,o,p,un⟩,by simp,by simp⟩
 intro _
 have e:=a.c
 have f:=a.d
 rw[ord_mul t tn ly]
 exact ⟨by omega,hh,gu,ord t x/2,ord t y/2,by omega,by omega,by omega,by omega⟩
theorem lowBoth (dh:∂ h₁=0) (dg:∂ g₁=0) (dx:∂ x₁=0)
 (td:4*deg T≤n) (rd:R+ν*T=0∨4*deg (R+ν*T)≤n)
 (low: ∃ b:Q,deg (ν+b^8)<8) (tr:deg R=deg T+524288) (dd:d=deg (g+h)+deg R)
 (gu:g+ν≠0→deg (g+ν)≤m) (m0:0≤m):
 Chosen true g h x y u z R T n d m:=by
 obtain ⟨g₂,h₂,x₂,y₂,u₂,z₂,b,fg,fh,fx,fy,fu,fz⟩:=s.lift dg dh dx
 have eq:R/T=h₂^4:=by rw[←rt,ah,fh,←pow_mul]
 have oo (t:F):ord t R-ord t T=4*ord t h₂:=by
  rw[←ord_div t rn tn,eq,ord_pow t b.hn];rfl
 have old (t:F):ord t g%4=0∧ord t x%4=0∧ord t y%4=0∧ord t u%2=0:=by
  rw[ag,ax,ay,au,fg,fx,fy,ord_pow t (pow_ne_zero _ b.gn),ord_pow t (pow_ne_zero _ b.xn),
   ord_pow t (pow_ne_zero _ b.yn),ord_pow t b.gn,ord_pow t b.xn,ord_pow t b.yn,ord_pow t s.un]
  refine ⟨by omega,by omega,by omega,by omega⟩
 have half63 (t:F):
    ord t g=4*ord t g₂ ∧ ord t h=4*ord t h₂ ∧ ord t x=4*ord t x₂ ∧
    ord t y=4*ord t y₂ ∧ ord t u=4*ord t u₂ ∧ ord t z=4*ord t z₂:=by
  simp only[ag,ah,ax,ay,au,az,ord_pow t s.gn,ord_pow t s.hn,ord_pow t s.xn,ord_pow t s.yn,
    ord_pow t s.un,ord_pow t s.zn,fg,fh,fx,fy,fu,fz,ord_pow t b.gn,ord_pow t b.hn,
    ord_pow t b.xn,ord_pow t b.yn,ord_pow t b.un,ord_pow t b.zn,ord_pow t (pow_ne_zero _ b.gn),
    ord_pow t (pow_ne_zero _ b.hn),ord_pow t (pow_ne_zero _ b.xn),ord_pow t (pow_ne_zero _ b.yn),
    ord_pow t (pow_ne_zero _ b.un),ord_pow t (pow_ne_zero _ b.zn)]
  omega
 by_cases dz:∂ h₂=0
 ·have pick (l:Q) (t:F):Pick .eight (ord t g) (ord t h) (ord t x) (ord t y)
     (ord t u) (ord t z) (ord t R) (ord t T) (ord t R) (ord t l):=by
   obtain ⟨a1,a2,a3,a4⟩:=old t
   have e:=oo t
   have f:=flat_order b.hn dz t
   exact ⟨fun _=>⟨by omega,by omega,by omega,by omega,a1,by omega,by omega⟩,a4,by simp,by simp⟩
  by_cases g0:∂ g₂=0
  ·refine ⟨.eight,R,1,?_,⟨rfl,rn,one_ne_zero,le_rfl,?_,pick 1,by simp⟩⟩
   ·refine ⟨false,false,1,one_ne_zero,by simp[cap63,spatialDegree],?_⟩
    intro t
    have e:=half63 t
    have f:=flat_order b.gn g0 t
    simp only[detail64,Bool.false_eq_true,if_false]
    omega
   simp only[Tag.limit,spatialDegree,map_one,RatFunc.intDegree_one]
   omega
  have eg:g=g₂^4:=by rw[ag,fg,←pow_mul]
  have bd:=derivative64 gu m0 low eg g0
  refine ⟨.eight,R,(∂ g₂)^4,?_,⟨rfl,rn,pow_ne_zero _ g0,le_rfl,bd,pick _,by simp⟩⟩
  by_cases mf:mix g₂ h₂ x₂ u₂=0
  ·have nf:∂ (x₂*u₂)=0:=(dlzero (mul_ne_zero b.xn b.un)).mp ((b.hf dz).symm.trans mf)
   refine ⟨false,true,1,one_ne_zero,by simp[cap63,spatialDegree],?_⟩
   intro t
   have f:=flat_order (mul_ne_zero b.xn b.un) nf t
   rw[ord_mul t b.xn b.un] at f
   obtain ⟨c₁,c₂⟩:=b.mixG (b.here t) mf g0
   have h₀:=rational_derivative_lower_order t b.gn g0
   obtain ⟨q1,q2,q3,q4,q5,q6⟩:=half63 t
   simp only[detail64,Bool.false_eq_true,if_false,if_true,ord_pow t g0,q1,q3,q4,q5,q6]
   omega
  have mu:dl (x₂*u₂)≠0:=(b.hf dz) ▸ mf
  have lim:=dlmax _ (mul_ne_zero b.xn b.un) (mt (dlzero (mul_ne_zero b.xn b.un)).mpr mu)
  refine ⟨true,true,_,mu,lim,?_⟩
  intro t
  obtain ⟨q1,q2,q3,q4,q5,q6⟩:=half63 t
  have h₀:=rational_derivative_lower_order t b.gn g0
  simp only[detail64,if_true,ord_pow t g0,q1,q2,q3,q4,q5,q6]
  refine ⟨by omega,by omega,by omega,?_⟩
  rw[←b.hf dz]
  convert b.mixLow (b.here t) mf using 1<;>first | rfl | omega
 have vc:=derivative_ratio52 tn td rd low eq dz
 have vn:=mul_ne_zero (pow_ne_zero 4 dz) (pow_ne_zero 2 tn)
 refine ⟨.four,_,1,?_,⟨rfl,vn,one_ne_zero,vc,by simp[Tag.limit,spatialDegree],?_,by simp⟩⟩
 ·by_cases mf:mix g₂ h₂ x₂ u₂=0
  ·obtain ⟨gflat,xflat,yflat⟩:=(b.vanish mf).resolve_left (fun a=> dz a.1)
   have du:∂ u₂≠0:=by
    intro d0
    have iz:∂ z₂=0:=by rw[←b.link,rationalDerivative_add,d0,zero_add] at yflat;exact yflat
    have t:=congrArg rationalDerivative b.ratio
    rw[rationalDerivative_mul,rationalDerivative_mul,iz,d0,gflat,zero_mul,mul_zero,add_zero,zero_mul,zero_add] at t
    exact mul_ne_zero b.un dz t.symm
   refine ⟨false,false,_,div_ne_zero du b.un,dlmax _ b.un du,?_⟩
   intro t
   obtain ⟨q1,q2,q3,q4,q5,q6⟩:=half63 t
   obtain ⟨a₁,a₂,a₃⟩:=b.uLow (b.here t) du
   have A:=flat_order b.gn gflat t
   have X₁:=flat_order b.xn xflat t
   have Y₁:=flat_order b.yn yflat t
   simp only[detail64,detail63,Bool.false_eq_true,if_false,q1,q3,q4,q5,q6]
   refine ⟨by omega,by omega,by omega,by omega,by omega,?_⟩
   have l:ULow (ord t x₂) (ord t y₂) (ord t u₂) (ord t z₂) (ord t (dl u₂)):=⟨a₁,a₂,a₃⟩
   convert l using 1<;> first | rfl | omega
  have hlim:deg (mix g₂ h₂ x₂ u₂)≤max 0 ((n+2097152-4*d+28)/16):=by
   have eqg:g+h=(g₂+h₂)^4:=by
    rw[ag,ah,fg,fh,←pow_mul,←pow_mul]
    exact (add_pow_char_pow _ _ 2 2).symm
   rw[eqg,spatialDegree_pow b.fn] at dd
   have conv:=vc
   rw[spatialDegree_mul (pow_ne_zero 4 dz) (pow_ne_zero 2 tn),
    spatialDegree_pow dz,spatialDegree_pow tn] at conv
   refine cap_add (fun e=>(dlmax _ (mul_ne_zero b.xn b.un)
     (mt (dlzero (mul_ne_zero b.xn b.un)).mpr e)).trans (le_max_left _ _)) ?_ mf
   intro _
   rw[spatialDegree_div dz b.fn]
   omega
  refine ⟨true,false,_,mf,hlim,?_⟩
  intro t
  obtain ⟨q1,q2,q3,q4,q5,q6⟩:=half63 t
  have e:=b.mixLow (b.here t) mf
  simp only[detail64,detail63,if_true,q1,q2,q3,q4,q5,q6]
  refine ⟨by omega,by omega,?_⟩
  convert e using 1<;>omega
 intro t
 obtain ⟨a1,a2,a3,a4⟩:=old t
 have e:=oo t
 have f:=rational_derivative_lower_order t b.hn dz
 refine ⟨fun _=>⟨by omega,by omega,by omega,?_,a1,by omega,by omega⟩,a4,by simp,by simp⟩
 rw[ord_mul t (pow_ne_zero _ dz) (pow_ne_zero _ tn),ord_pow t dz,ord_pow t tn]
 omega
