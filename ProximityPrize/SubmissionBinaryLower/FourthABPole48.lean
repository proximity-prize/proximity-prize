import ProximityPrize.SubmissionBinaryLower.FourthABHigh48
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X

variable {D : KerD45Data}


attribute [local irreducible] Ndom
open Family47 B6430Wall1R
namespace AbForce48
noncomputable section
set_option maxHeartbeats 2600000
variable {s : KerD45Syzygy D} {t:K[X]}

def base (a b c:K[X]) := (a*c).derivative^2+(a*b).derivative*(b*c).derivative
def mix (a b c l m n:K[X]) := (a*l+c*n)^2+(a*m+b*n)*(b*l+c*m)

theorem base_pow (t h A B F:K[X]) :
    base (t^4*(h*A)) (t^2*(h*B)) (h*F) =
    t^8*h^4*base A B F := by
  have law (v W:K[X]) : (v^2*W).derivative=v^2*W.derivative :=
    by rw [derivative_mul,derivative_square,zero_mul,zero_add]
  unfold base
  rw [show t^4*(h*A)*(h*F)=(t^2*h)^2*(A*F) by ring,
      show t^4*(h*A)*(t^2*(h*B))=(t^3*h)^2*(A*B) by ring,
      show t^2*(h*B)*(h*F)=(t*h)^2*(B*F) by ring,law,law,law]
  ring

theorem mix_pow (t h A B F l m n:K[X]) :
    mix (t^4*(h*A)) (t^2*(h*B)) (h*F) l (t*m) (t^3*n) =
      t^6*h^2*mix A B F (t*l) m n := by
  unfold mix
  ring

theorem main_pow (t h A B F l m n N κ:K[X]) :
    let a:=t^4*(h*A)
    let b:=t^2*(h*B)
    let c:=h*F
    t^16*h^3 ∣ op a κ (N*(b*mix a b c l (t*m) (t^3*n)+c*base a b c)) := by
  dsimp only
  rw [mix_pow,base_pow]
  let J:=N*h^2*(B*mix A B F (t*l) m n + h^2*F*base A B F)
  have e : N*(t^2*(h*B)*(t^6*h^2*mix A B F (t*l) m n)+h*F*(t^8*h^4*base A B F)) =
      (t^2)^4*(h*J) := by unfold J;ring
  rw [e,LinearJet.Pencil.Reduced.Equiv.op_power,op_mul_flat _ _ _
    _ (derivative_fourth _) (hasse2_fourth _),mul_comm h A,Span47.Square.op_scale47]
  exact ⟨op A κ J, by ring⟩

theorem jet (s:KerD45Syzygy D) (i j:Fin 3) :
    (D.gj i*D.gj j).derivative*s.R = delta s*(D.gj i*Mi D j+D.gj j*Mi D i) := by
  have u := syzygy_derivative s i
  have v := syzygy_derivative s j
  rw [derivative_mul] at u v
  rw [derivative_mul]
  unfold delta Mi
  linear_combination D.gj i*v+D.gj j*u-CharTwo.two_eq_zero (R:=K[X])*D.gj i*D.gj j*s.R.derivative

def cap (s:KerD45Syzygy D) (f:Twin s) := loc (highPlaneSites s)^2*loc (off s)^4*f.C0

theorem flat_cap (f:Twin s) (fc:f.C0.derivative=0) :
    (cap s f).derivative=0:=by
  simp only [cap,derivative_mul,derivative_square,derivative_fourth,fc,mul_zero,
    zero_mul,zero_add]

theorem base_wit (f:Twin s) : base (D.gj 2) (D.gj 1) (D.gj 0)=(delta s)^2*(cap s f)^2 := by
  rw [base,←f.p2,←f.q2,←f.r2,←mul_pow,←add_pow_char _ _ 2,f.ck]
  unfold cap
  ring

theorem mix_wit (f:Twin s) :
    mix (D.gj 2) (D.gj 1) (D.gj 0) (Mi D 0) (Mi D 1) (Mi D 2)=s.R^2*(cap s f)^2 := by
  have e:base (D.gj 2) (D.gj 1) (D.gj 0)*s.R^2=(delta s)^2*
      mix (D.gj 2) (D.gj 1) (D.gj 0) (Mi D 0) (Mi D 1) (Mi D 2):=by
    unfold base mix
    rw [add_mul,←mul_pow,show ∀a b r:K[X],a*b*r^2=(a*r)*(b*r) from fun a b r=>by ring,
      jet s 2 0,jet s 2 1,jet s 1 0]
    ring
  apply mul_left_cancel₀ (pow_ne_zero 2 (delta_nonzero s))
  rw [←e,base_wit]
  ring

end
end AbForce48
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
