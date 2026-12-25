import ProximityPrize.SubmissionBinaryLower.CpFirst60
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
include s ag ah ax ay au az rt rn tn
theorem highH (dh:∂ h₁≠0)
 (gu:g+ν≠0→deg (g+ν)≤m) (m0:0≤m)
 (td:4*deg T≤n) (rd:R+ν*T=0∨4*deg (R+ν*T)≤n)
 (low: ∃ b:Q,deg (ν+b^4)<4)
 (tr:deg R=deg T+524288) (dd:d=deg (g+h)+deg R):
 Chosen true g h x y u z R T n d m:=by
 have vc:deg (T*∂ h₁)≤(n/2+2*deg T)/4:=by
  have l:=square_degree39 R T ν h₁ n tn td rd low (rt.symm.trans ah) dh
  omega
 have nz:=mul_ne_zero tn dh
 have old (t:F):Route.even.point (ord t g) (ord t y-ord t g+2*ord t R) (ord t x+2*ord t R)
    (ord t R) (ord t T) (ord t (T*∂ h₁)):=by
  obtain ⟨a,b⟩:=s.liftO ag ah ax ay au az t
  obtain ⟨a1,a2,a3,a4,_,_⟩:=a
  have b2:=(lowD b.ah).low dh
  rw[ord_mul t tn dh]
  rw[rt,ord_div t rn tn] at a2 b2
  exact ⟨by omega,by omega,by omega,by omega,(ord t R-ord t T)/2,by omega,by omega⟩
 by_cases mf:mix g₁ h₁ x₁ u₁=0
 ·obtain ⟨dg,dx,dy⟩:=(s.vanish mf).resolve_left (fun p=>dh p.1)
  refine ⟨.eb,_,1,plain63 (by simp),⟨rfl,nz,one_ne_zero,vc,by simp[Tag.limit,spatialDegree],?_,by simp⟩⟩
  intro t
  obtain ⟨a,b⟩:=s.liftO ag ah ax ay au az t
  have q1:=flat_order s.gn dg t
  have q2:=flat_order s.xn dx t
  have q3:=flat_order s.yn dy t
  rw[b.ag.2] at q1
  rw[b.ax.2] at q2
  rw[b.ay.2] at q3
  refine ⟨fun _=>old t,⟨a,?_⟩,by simp,by simp⟩
  obtain ⟨a1,a2,a3,a4,_,_⟩:=a
  exact ⟨by omega,by omega,by omega⟩
 have fs:2*deg (g₁+h₁)=deg (g+h):=by
  rw[ag,ah,←add_pow_char _ _ 2,spatialDegree_pow s.fn];rfl
 have df:2*deg (g₁+h₁)≤m+n/4-deg T:=by
  rw[fs]
  have eq:g+h=(g+ν)+(R+ν*T)/T:=by
   rw[rt,add_div,mul_div_cancel_right₀ _ tn,add_assoc,add_comm (R/T),←add_assoc ν,
    CharTwo.add_self_eq_zero,zero_add]
  have t0:g+h≠0:=by rw[ag,ah,←add_pow_char _ _ 2];exact pow_ne_zero _ s.fn
  rw[eq] at t0 ⊢
  refine cap_add (fun b=>by have:=gu b;omega) ?_ t0
  intro b
  have c:R+ν*T≠0:=fun e=>b (by rw[e,zero_div])
  rw[spatialDegree_div c tn]
  have:=rd.resolve_left c
  omega
 have ch:∂ h₁≠0→2*deg (∂ h₁)≤m+n/4-deg T:=by
  rw[spatialDegree_mul tn dh] at vc
  omega
 have lc:deg (mix g₁ h₁ x₁ u₁)≤(m+(n+2097152)/4-d)/2:=by
  have cc:=s.mix_cap _ _ df ch fs mf
  omega
 refine ⟨.ea,_,_,plain63 (by simp),⟨rfl,nz,mf,vc,lc,?_,by simp⟩⟩
 intro t
 obtain ⟨a,b⟩:=s.liftO ag ah ax ay au az t
 exact ⟨fun _=>old t,⟨a,s.mixLow b mf⟩,by simp,by simp⟩
