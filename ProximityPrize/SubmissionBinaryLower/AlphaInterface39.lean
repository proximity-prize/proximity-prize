import ProximityPrize.SubmissionBinaryLower.Jet39
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option Elab.async false
structure Weight where
  A : ℤ
  B : ℤ
  C : ℤ
  D : ℤ
  F : ℤ
  E : ℤ
  L : ℤ
  X : ℤ
  V : ℤ
  T : ℤ
  P : ℤ
  I : ℤ
  N : ℤ
  J : ℤ
  S : ℤ

def Weight.score (t : Weight) (K r w G e c Λ X V z v i b joint S : ℤ) : ℤ :=
  t.A*K+t.B*r-t.C*w-t.D*G-t.F*e+t.E*c+t.L*Λ+t.X*X+t.V*V+
    t.T*z-t.P*v+t.I*i-t.N*b+t.J*joint+t.S*S

inductive Window where
  | h16 | h32 | h64 | h128 | h512 | sp

def Window.bound (t : Window) (H : ℤ) : Prop :=
  match t with
  | .h16 => H=16
  | .h32 => H=32
  | .h64 => H=64
  | .h128 => H=128 ∨ H=256
  | .h512 => 512≤H
  | .sp => H=512

inductive Method where
  | simple | psi0 | psi1 | aux | skip

def Method.uses (m : Method) (k : FifthJet.Trial) : Prop :=
  match m with
  | .simple => True
  | .psi0 => k = .psi
  | .psi1 => k = .psi
  | .aux => k = .aux
  | .skip => k = .skip

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
