import ProximityPrize.SubmissionBinaryLower.CpOrder60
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
private theorem sqinj {a b:Q} (e:a^2=b^2):a=b:=
 (sq_eq_sq_iff_eq_or_eq_neg.mp e).elim id (fun h=>h.trans (CharTwo.neg_eq b))
private theorem snz {a b:Q} (e:a=b^2) (hn:a≠0):b≠0:=by
 intro h;rw[h,zero_pow (by decide)] at e;exact hn e
theorem ds (v w:Q):∂ (v*w^2)=∂ v*w^2:=by
 rw[rationalDerivative_mul,rationalDerivative_square,mul_zero,add_zero]
theorem dlmax (v:Q) (nz:v≠0) (nd:∂ v≠0):deg (dl v)≤0:=by
 unfold dl
 rw[spatialDegree_div nd nz]
 have l:=rational_derivative_spatial_degree_le _ nd
 omega
namespace Quad
variable {g h x y u z:FractionRing F[X]} {m n i j k l:ℤ}
variable (r:Quad g h x y u z)
include r
theorem hf (flat:∂ h=0):mix g h x u=dl (x*u):=by rw[mix,flat,zero_div,add_zero]
theorem both (dg:∂ g=0) (dh:∂ h=0):dl u=dl y:=by
 have e:=r.lu
 have a:∂ (g+h)=0:=by rw[rationalDerivative_add,dg,dh,zero_add]
 rwa [(dlzero r.fn).mpr a,(dlzero r.gn).mpr dg,add_zero,add_zero] at e
theorem lift (dg:∂ g=0) (dh:∂ h=0) (dx:∂ x=0):
 ∃ g₁ h₁ x₁ y₁ u₁ z₁:Q,Quad g₁ h₁ x₁ y₁ u₁ z₁ ∧
  g=g₁^2∧h=h₁^2∧x=x₁^2∧y=y₁^2∧u=u₁^2∧z=z₁^2:=by
 have dy:∂ y=0:=(dlextra r.base).symm.trans dx
 have du:∂ u=0:=(dlzero r.un).mp ((r.both dg dh).trans ((dlzero r.yn).mpr dy))
 have dz:∂ z=0:=by rw[←r.link,rationalDerivative_add,du,zero_add] at dy;exact dy
 obtain ⟨g₁,ag⟩:=(rational_derivative_eq_zero_iff_square g).mp dg
 obtain ⟨h₁,ah⟩:=(rational_derivative_eq_zero_iff_square h).mp dh
 obtain ⟨x₁,ax⟩:=(rational_derivative_eq_zero_iff_square x).mp dx
 obtain ⟨y₁,ay⟩:=(rational_derivative_eq_zero_iff_square y).mp dy
 obtain ⟨u₁,au⟩:=(rational_derivative_eq_zero_iff_square u).mp du
 obtain ⟨z₁,az⟩:=(rational_derivative_eq_zero_iff_square z).mp dz
 refine ⟨g₁,h₁,x₁,y₁,u₁,z₁,⟨snz ag r.gn,snz ah r.hn,snz ax r.xn,snz ay r.yn,
  snz au r.un,snz az r.zn,sqinj ?_,sqinj ?_,sqinj ?_⟩,ag,ah,ax,ay,au,az⟩
 ·rw[add_pow_char _ _ 2,←ax,←ay,one_pow,r.base]
 ·rw[add_pow_char _ _ 2,←au,←az,←ay,r.link]
 ·rw[mul_pow,mul_pow,←az,←ag,←au,←ah,r.ratio]
theorem qdeg (rG:deg g=524288) (dY dU:ℤ)
  (yr:deg y=dY) (ur:deg u=dU):
 deg (g+h)=dY+524288-dU:=by
 have p:=congrArg spatialDegree r.line
 rw[spatialDegree_mul r.yn r.gn,spatialDegree_mul r.un r.fn,rG,yr,ur] at p
 omega
theorem mix_cap (m d:ℤ)
 (df:2*deg (g+h)≤m) (ch:∂ h≠0→2*deg (∂ h)≤m)
 (s:2*deg (g+h)=d) (mn:mix g h x u≠0):2*deg (mix g h x u)≤m-d:=by
 have ab:=mul_ne_zero r.xn r.un
 have low₁:dl (x*u)≠0→deg (dl (x*u))≤(m-d)/2:=by
  intro n
  have k:=dlmax _ ab (mt (dlzero ab).mpr n)
  omega
 have low₂:∂ h/(g+h)≠0→deg (∂ h/(g+h))≤(m-d)/2:=by
  intro n
  have a:∂ h≠0:=fun he=>n (by rw[he,zero_div])
  rw[spatialDegree_div a r.fn]
  have h:=ch a
  omega
 have cap:=Companion32.cap_add low₁ low₂ mn
 change deg (mix g h x u)≤(m-d)/2 at cap
 omega
