import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalPointNative6407
set_option Elab.async false
section
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical
set_option maxHeartbeats 2300000
set_option maxRecDepth 5200
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
open scoped BigOperators
attribute [local irreducible] Ndom
noncomputable section
namespace Light54

def form (p:K[X][X]) (P:EL):EL:=((p.map planeMap).map ext).eval P
def quad (D:KerD45Data) (P:EL):EL:=
 ext (planeMap (D.f0.coeff 2))+rationalDerivative (ext (planeMap (D.gj 1))*P)
def Valid (D:KerD45Data) (x:L) (O:ℕ):Prop:=
 4*(Ndom.map jK).rootMultiplicity x≤O∧D.gj 1≠0 ∧
 ∀P:EL,form D.f1 P≠0→form D.f0 P=form D.f1 P*rationalDerivative P→
 ord x (form D.f1 P)≤O ∨
 ord x (form D.f1 P)+ord x (ext (planeMap (D.gj 1)))≤2*O ∨
 (quad D P≠0∧ord x (quad D P)<O)
def amount (D:KerD45Data) (x:L) (R:ℕ):ℕ:=
 if h:∃O,Valid D x O then (3*R+20-(20*Nat.find h+15*((D.gj 2).map jK).rootMultiplicity x))/2 else 0
def cash (D:KerD45Data) (x:L) (R due:ℕ):ℕ:=
 if due≤R then R-due+amount D x R else 0
theorem cash_le (D:KerD45Data) (x:L) {R due:ℕ} (h:25≤due):cash D x R due≤5*R:=by
 unfold cash amount
 split_ifs<;>omega
theorem cash_bound {D:KerD45Data} {x:L} {O R due:ℕ} (h:Valid D x O) (en:due≤R):
 5*(R:ℤ)+19-2*due-20*O-15*(((D.gj 2).map jK).rootMultiplicity x:ℤ)≤2*(cash D x R due:ℤ):=by
 have z:∃u,Valid D x u:=⟨O,h⟩
 have lo:=Nat.find_min' z h
 rw [cash,ite_eq_left en,amount,dif_pos z]
 omega
theorem amount_spec (D:KerD45Data) (x:L) (R:ℕ):
 amount D x R=0∨∃O,Valid D x O ∧
 2*amount D x R+20*O+15*((D.gj 2).map jK).rootMultiplicity x≤3*R+20:=by
 by_cases zero:amount D x R=0
 ·exact Or.inl zero
 right
 by_cases ex:∃u,Valid D x u
 ·refine ⟨_,Nat.find_spec ex,?_⟩
  rw [amount,dif_pos ex] at zero ⊢
  omega
 simp [amount,ex] at zero
