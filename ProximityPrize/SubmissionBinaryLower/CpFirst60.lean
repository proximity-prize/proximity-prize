import ProximityPrize.SubmissionBinaryLower.CpSignal60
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
open Companion32 Quad
variable {g h x y u z R T ν:FractionRing F[X]} {n d m:ℤ}
theorem bound64 (r:Quad g h x y u z) (rel:R*T=h*T^2) (tn:T≠0)
 (nh:∂ h≠0) (du:∂ u=0) (gc:∂ g≠0→deg (∂ g)≤m):
 deg (∂ (R*T))≤2*deg T+max (deg x+deg g-deg u) (m+deg h-deg g):=by
 have dz:=congrArg rationalDerivative r.link
 rw[rationalDerivative_add,du,zero_add,←dlextra r.base] at dz
 have dh:=congrArg rationalDerivative r.ratio
 rw[rationalDerivative_mul,rationalDerivative_mul,du,zero_mul,zero_add,dz] at dh
 have degz:=congrArg spatialDegree r.ratio
 rw[spatialDegree_mul r.zn r.gn,spatialDegree_mul r.un r.hn] at degz
 have step:deg (u*∂ h)≤max (deg x+deg g) (deg z+m):=by
  have ne:=mul_ne_zero r.un nh
  rw[←dh] at ne ⊢
  refine cap_add ?_ ?_ ne
  ·intro t
   have dx:=left_ne_zero_of_mul t
   rw[spatialDegree_mul dx r.gn]
   have dx' :=rational_derivative_spatial_degree_le _ dx
   omega
  intro t
  have dg:=right_ne_zero_of_mul t
  rw[spatialDegree_mul r.zn dg]
  have dg' :=gc dg
  omega
 rw[spatialDegree_mul r.un nh] at step
 rw[rel,ds,spatialDegree_mul nh (pow_ne_zero _ tn),spatialDegree_pow tn]
 omega
theorem product (r:Quad g h x y u z) (en:Bool)
 (rt:h=R/T) (rn:R≠0) (tn:T≠0) (nh:∂ h≠0)
 (nb:∂ ν≠0→deg (∂ ν)≤0) (gc:∂ g≠0→deg (∂ g)≤m)
 (td:4*deg T≤n) (rd:R+ν*T=0∨4*deg (R+ν*T)≤n):
 Chosen en g h x y u z R T n d m:=by
 have rel:R*T=h*T^2:=by rw[rt];field_simp
 have dn:∂ (R*T)≠0:=by rw[rel,ds];exact mul_ne_zero nh (pow_ne_zero _ tn)
 have cap:deg (∂ (R*T))≤(n/2+2*deg T)/2:=by
  have c:=product_degree39 R T ν n tn nb td rd dn
  omega
 have lo (t:F):ord t R+ord t T-(ord t R+ord t T)%2≤ord t (∂ (R*T)):=by
  rw[←ord_mul t rn tn]
  exact rational_derivative_lower_order t (mul_ne_zero rn tn) dn
 cases en
 ·refine ⟨.np,_,1,plain63 (by simp),⟨rfl,dn,one_ne_zero,cap,by simp[Tag.limit,spatialDegree],?_,by simp⟩⟩
  intro t;exact ⟨by simp[Tag.zero],trivial,fun _=>lo t,by simp⟩
 by_cases du:∂ u=0
 ·refine ⟨.pb,_,1,plain63 (by simp),⟨rfl,dn,one_ne_zero,cap,by simp[Tag.limit,spatialDegree],?_,fun _=>bound64 r rel tn nh du gc⟩⟩
  intro t;exact ⟨fun _=>lo t,flat_order r.un du t,by simp,by simp⟩
 refine ⟨.pa,_,_,plain63 (by simp),⟨rfl,dn,div_ne_zero du r.un,cap,dlmax _ r.un du,?_,by simp⟩⟩
 intro t
 obtain ⟨a,b,c⟩:=r.uLow (r.here t) du
 exact ⟨fun _=>lo t,⟨a,b,c⟩,by simp,by simp⟩
theorem bothActive (r:Quad g h x y u z) (en:Bool)
 (rt:h=R/T) (rn:R≠0) (tn:T≠0) (dh:∂ h=0) (ng:∂ g≠0)
 (gc:deg (∂ g)≤m):
 Chosen en g h x y u z R T n d m:=by
 have hg (t:F):ord t g-(ord t g)%2≤ord t (∂ g):=rational_derivative_lower_order t r.gn ng
 have ph (t:F):ord t h%2=0:=flat_order r.hn dh t
 have pn (t:F):(ord t R+ord t T)%2=0:=by
  have w:=ph t
  rw[rt,ord_div t rn tn] at w
  omega
 by_cases mf:mix g h x u=0
 ·have nf:∂ (x*u)=0:=(dlzero (mul_ne_zero r.xn r.un)).mp ((r.hf dh).symm.trans mf)
  have low (t:F):(ord t x+ord t u)%2=0∧
    GPay (ord t g) (ord t x) (ord t y) (ord t z) (ord t (∂ g)):=by
   have a:=flat_order (mul_ne_zero r.xn r.un) nf t
   rw[ord_mul t r.xn r.un] at a
   obtain ⟨b,c⟩:=r.mixG (r.here t) mf ng
   exact ⟨a,b,c⟩
  cases en
  ·refine ⟨.nr,_,1,plain63 (by simp),⟨rfl,ng,one_ne_zero,gc,by simp[Tag.limit,spatialDegree],?_,by simp⟩⟩
   intro t;exact ⟨by simp[Tag.zero],⟨ph t,low t⟩,by simp,fun _=>hg t⟩
  refine ⟨.qb,_,1,plain63 (by simp),⟨rfl,ng,one_ne_zero,gc,by simp[Tag.limit,spatialDegree],?_,by simp⟩⟩
  intro t;exact ⟨fun _=>⟨pn t,hg t⟩,⟨ph t,low t⟩,by simp,by simp⟩
 have mu:dl (x*u)≠0:=(r.hf dh) ▸ mf
 have uc:=dlmax _ (mul_ne_zero r.xn r.un) (mt (dlzero (mul_ne_zero r.xn r.un)).mpr mu)
 have low (t:F): -((ord t x+ord t u)%2)≤ord t (dl (x*u)) ∧
   MixOrd (ord t g) (ord t h) (ord t x) (ord t y) (ord t u) (ord t z) (ord t (dl (x*u))):=by
  refine ⟨(lowL ((r.here t).ax.prod (r.here t).au)).low mu,?_⟩
  rw[←r.hf dh]
  exact r.mixLow (r.here t) mf
 cases en
 ·refine ⟨.nq,1,dl (x*u),plain63 (by simp),⟨rfl,one_ne_zero,mu,by simp[Tag.route,Route.cap,spatialDegree],uc,?_,by simp⟩⟩
  intro t;exact ⟨by simp[Tag.zero],⟨ph t,low t⟩,by simp,by simp⟩
 refine ⟨.qa,_,dl (x*u),plain63 (by simp),⟨rfl,ng,mu,gc,uc,?_,by simp⟩⟩
 intro t;exact ⟨fun _=>⟨pn t,hg t⟩,⟨ph t,low t⟩,by simp,by simp⟩
theorem pure (r:Quad g h x y u z)
 (dg:∂ g=0) (dh:∂ h=0) (dx:∂ x≠0) (en:Bool):
 Chosen en g h x y u z R T n d m:=by
 have yn:∂ y≠0:=(dlextra r.base) ▸ dx
 have nz:dl y≠0:=div_ne_zero yn r.yn
 have yl:=dlmax y r.yn yn
 cases en
 ·have eq:dl (x*u)=dl (x*y):=by rw[dlprod r.xn r.un,dlprod r.xn r.yn,r.both dg dh]
  have mn:mix g h x u≠0:=by rw[r.hf dh,eq,r.xy];exact div_ne_zero (div_ne_zero dx r.xn) r.yn
  have mu:dl (x*u)≠0:=(r.hf dh) ▸ mn
  have t0:=dlmax _ (mul_ne_zero r.xn r.un) (mt (dlzero (mul_ne_zero r.xn r.un)).mpr mu)
  refine ⟨.nq,1,dl (x*u),plain63 (by simp),⟨rfl,one_ne_zero,mu,by simp[Tag.route,Route.cap,spatialDegree],t0,?_,by simp⟩⟩
  intro t
  refine ⟨by simp[Tag.zero],⟨flat_order r.hn dh t,(lowL ((r.here t).ax.prod (r.here t).au)).low mu,?_⟩,by simp,by simp⟩
  rw[←r.hf dh]
  exact r.mixLow (r.here t) mn
 refine ⟨.lg,dl y,1,plain63 (by simp),⟨rfl,nz,one_ne_zero,yl,by simp[Tag.limit,spatialDegree],?_,by simp⟩⟩
 intro t
 obtain ⟨a,b⟩:=r.yLow (r.here t) yn
 have eq:=flat_order r.gn dg t
 exact ⟨fun _=>⟨eq,by omega,by omega⟩,trivial,by simp,by simp⟩
