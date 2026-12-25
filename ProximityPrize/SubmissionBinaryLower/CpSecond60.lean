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
theorem stationary63 {g h x y u z:Q} (r:Quad g h x y u z)
    (dh:∂ h=0) (du:∂ u=0) (ng:∂ g≠0) (q:F):
 let gord:=ord q g
 let xord:=ord q x
 let yord:=ord q y
 let zord:=ord q z
 gord-zord+xord-xord%2≤ord q (∂ g) ∧ gord-zord+yord-yord%2≤ord q (∂ g) ∧ gord-zord%2≤ord q (∂ g):=by
 have ab:=congrArg rationalDerivative r.ratio
 rw[rationalDerivative_mul,rationalDerivative_mul,dh,du,zero_mul,mul_zero,add_zero] at ab
 have eq:∂ z*g=z*∂ g:=(eq_neg_of_add_eq_zero_left ab).trans (CharTwo.neg_eq _)
 have zn:∂ z≠0:=left_ne_zero_of_mul (eq.symm ▸ mul_ne_zero r.zn ng)
 have yz:∂ y=∂ z:=by rw[←r.link,rationalDerivative_add,du,zero_add]
 have xz:∂ x=∂ z:=(dlextra r.base).trans yz
 have xo:=rational_derivative_lower_order q r.xn (xz ▸ zn)
 have yo:=rational_derivative_lower_order q r.yn (yz ▸ zn)
 have zo:=rational_derivative_lower_order q r.zn zn
 have pr:=congrArg (ord q) eq
 rw[ord_mul q zn r.gn,ord_mul q r.zn ng] at pr
 rw[xz] at xo
 rw[yz] at yo
 dsimp only
 omega
variable {g₁ h₁ x₁ y₁ u₁ z₁:FractionRing F[X]}
private theorem derivative_root41 {g ν V:Q} {u:ℤ}
  (gu:g+ν≠0→deg (g+ν)≤ u) (u0:0≤ u)
  (low: ∃ h:Q,deg (ν+h^4)<4) (ve:g=V^2) (dv: ∂ V≠0):
  deg ((∂ V)^2)≤ u+3:=by
 obtain ⟨h,hh⟩:=low
 let L:=V+h^2
 have dl: ∂ L=∂ V:=by unfold L;rw[rationalDerivative_add,rationalDerivative_square,add_zero]
 have ln:L≠0:=by
  intro z;apply dv;rw[←dl,z]
  exact (rational_derivative_eq_zero_iff_square _).mpr ⟨0,by simp⟩
 have form:L^2=(g+ν)+(ν+h^4):=by
  unfold L
  rw[add_pow_char _ _ 2,←pow_mul,←ve,add_assoc,←add_assoc ν,CharTwo.add_self_eq_zero,zero_add]
 have cap:deg (L^2)≤ u+3:=by
  have n:=pow_ne_zero 2 ln
  rw[form] at n ⊢
  exact cap_add (fun z=> by have:=gu z;omega) (fun _=> by omega) n
 have bound:=rational_derivative_spatial_degree_le L (dl ▸ dv)
 rw[dl] at bound
 rw[spatialDegree_pow ln] at cap
 rw[spatialDegree_pow dv]
 omega
theorem derivative_ratio52 {R T ν U:Q} {n:ℤ} (tn:T≠0)
  (td:4*deg T≤n) (rd:R+ν*T=0∨4*deg (R+ν*T)≤n)
  (low: ∃ h:Q,deg (ν+h^8)<8) (ue:R/T=U^4) (du: ∂ U≠0):
  deg ((∂ U)^4*T^2)≤(n/2+2*deg T)/2+7:=by
 obtain ⟨h,hh⟩:=low
 let L:=U+h^2
 have dl: ∂ L=∂ U:=by unfold L;rw[rationalDerivative_add,rationalDerivative_square,add_zero]
 have ln:L≠0:=by
  intro z;apply du;rw[←dl,z]
  exact (rational_derivative_eq_zero_iff_square _).mpr ⟨0,by simp⟩
 have form:L^4=(R+ν*T)/T+(ν+h^8):=by
  have f:(R+ν*T)/T=R/T+ν:=by rw[add_div,mul_div_cancel_right₀ _ tn]
  unfold L
  rw[show (U+h^2)^4=U^4+(h^2)^4 from add_pow_char_pow _ _ 2 2,←pow_mul,←ue,f,
   add_assoc,←add_assoc ν,CharTwo.add_self_eq_zero,zero_add]
 have cap:deg (L^4)≤ n/4-deg T+7:=by
  have nn:=pow_ne_zero 4 ln
  rw[form] at nn ⊢
  apply cap_add _ (fun _=> by omega) nn
  intro z
  have rn:R+ν*T≠0:=fun hh=>z (by rw[hh,zero_div])
  rw[spatialDegree_div rn tn]
  have h:=rd.resolve_left rn
  omega
 have bound:=rational_derivative_spatial_degree_le L (dl ▸ du)
 rw[dl] at bound
 rw[spatialDegree_pow ln] at cap
 rw[spatialDegree_mul (pow_ne_zero _ du) (pow_ne_zero _ tn),spatialDegree_pow du,spatialDegree_pow tn]
 omega
variable (s:Quad g₁ h₁ x₁ y₁ u₁ z₁)
 (ag:g=g₁^2) (ah:h=h₁^2) (ax:x=x₁^2) (ay:y=y₁^2) (au:u=u₁^2) (az:z=z₁^2)
 (rt:h=R/T) (rn:R≠0) (tn:T≠0)
include s ag ah ax ay au az rt rn tn
theorem flatH (dh:∂ h₁=0) (ng:∂ g₁≠0)
 (gu:g+ν≠0→deg (g+ν)≤m) (m0:0≤m) (low: ∃ b:Q,deg (ν+b^4)<4):
 Chosen true g h x y u z R T n d m:=by
 have vc:=derivative_root41 gu m0 low ag ng
 have nz:=pow_ne_zero 2 ng
 have old (t:F):Route.root41.point (ord t g) (ord t y-ord t g+2*ord t R) (ord t x+2*ord t R)
    (ord t R) (ord t T) (ord t ((∂ g₁)^2)):=by
  obtain ⟨a,b⟩:=s.liftO ag ah ax ay au az t
  have a1:=a.a
  have a2:=a.b
  have a3:=a.c
  have a4:=flat_order s.hn dh t
  have b1:=b.ah.2
  rw[rt,ord_div t rn tn] at b1 a2
  have b2:=(lowD b.ag).low ng
  rw[ord_pow t ng]
  unfold Route.point
  refine ⟨by omega,by omega,by omega,?_⟩
  omega
 by_cases mf:mix g₁ h₁ x₁ u₁=0
 ·have nf:∂ (x₁*u₁)=0:=(dlzero (mul_ne_zero s.xn s.un)).mp ((s.hf dh).symm.trans mf)
  refine ⟨.hb,_,1,plain63 (by simp),⟨rfl,nz,one_ne_zero,vc,by simp[Tag.limit,spatialDegree],?_,by simp⟩⟩
  intro t
  obtain ⟨a,b⟩:=s.liftO ag ah ax ay au az t
  have c:=flat_order (mul_ne_zero s.xn s.un) nf t
  rw[ord_mul t s.xn s.un,b.ax.2,b.au.2] at c
  obtain ⟨d₁,d₂⟩:=s.mixG b mf ng
  refine ⟨fun _=>old t,⟨a,?_,?_⟩,by simp,by simp⟩
  ·have ax:=a.c;have au:=a.e;omega
  rw[ord_pow t ng]
  constructor<;>omega
 have mu:dl (x₁*u₁)≠0:=(s.hf dh) ▸ mf
 have uc:=dlmax _ (mul_ne_zero s.xn s.un) (mt (dlzero (mul_ne_zero s.xn s.un)).mpr mu)
 refine ⟨.ha,_,dl (x₁*u₁),?_,⟨rfl,nz,mu,vc,uc,?_,by simp⟩⟩
 ·by_cases du:∂ u₁=0
  ·refine ⟨false,false,1,one_ne_zero,by simp[cap63,spatialDegree],?_⟩
   intro t
   have f:=flat_order s.un du t
   obtain ⟨a,b,c⟩:=stationary63 s dh du ng t
   simp only[detail64,detail63,Bool.false_eq_true,if_false,ag,ax,ay,az,au,ord_pow t s.gn,
      ord_pow t s.xn,ord_pow t s.yn,ord_pow t s.zn,ord_pow t s.un,ord_pow t ng]
   omega
  refine ⟨true,false,_,div_ne_zero du s.un,dlmax _ s.un du,?_⟩
  intro t
  obtain ⟨_,o⟩:=s.liftO ag ah ax ay au az t
  obtain ⟨a,b,c⟩:=s.uLow o du
  exact ⟨a,b,c⟩
 intro t
 obtain ⟨a,b⟩:=s.liftO ag ah ax ay au az t
 refine ⟨fun _=>old t,⟨a,?_,(lowL (b.ax.prod b.au)).low mu⟩,by simp,by simp⟩
 rw[←s.hf dh]
 exact s.mixLow b mf
