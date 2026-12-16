import ProximityPrize.SubmissionLower.Layer89Data
/- Modified from gunjoh001 8991a39f (Apache-2.0) for the 69.90 directional estimate. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Layer89.Ninety
open Finset Polynomial
open K1_14 (Shape Jet Seeds FX Equation)
open K1_14_2 (Ambient toJet UsesSeed)
open K1_14_2_2 (RowCaps Active dual orderOn FixedPart fixedOn mass sectionDegree)
open K1_14_2_2R (chainCompatible)
open K1_14_3 (NoMovingCommon)
open P1_7_4_1 (factorDegree own_J_le_B own_caps irreducible_cut caps_iff factorDegree_add ownShape)
open K1_14_2_2_4 (pairCap)
open K1_14_2_2_2_1 (divisor_caps jetDegree seedDegree)
open scoped Classical
variable {I:Ideal Ambient} {P Q f:Jet} {s t b:Shape} {S:Finset (Ideal Ambient)} {k:Fin 4} {q:ℕ}
open K1_14 (L)
open K1_14_1 (PoleData CRTLift)
open Research6969.PhysicalWindow (Request Cover covered)
open Lower6960.HelperSource (cutoffCount WidthGuard)
open Research6966
open Oct86
variable {h:ℕ} {D:PoleData h} {Crt:CRTLift D} {word:K1.I→L}

structure Point where
  b:ℕ
  j:ℕ
  u:ℕ

structure Probe where
  dir:Point
  x:ℕ
  y:ℕ
  ends:List ℕ

abbrev charge (b:P1_7.Bank) (q:ℕ) (g:Point):Request :=
  ⟨b,q-1,g.b,g.j,128451*g.b,g.u⟩

abbrev ceiling (t:Shape) (q h:ℕ):ℕ:=cutoffCount t 179526 h (q-1)

structure Bank where
  base:P1_7.Bank
  side:ℕ

abbrev Bank.shape (u:Bank):Shape:=u.base.shape

abbrev Bank.value (u:Bank) (q:ℕ) (Crt:CRTLift D) (word:K1.I→L) : Jet→Prop :=
  band Crt word u.shape (ceiling u.shape q h) u.side

abbrev Bank.push (u:Bank) (q:ℕ) (Crt:CRTLift D) (word:K1.I→L):Jet→Prop:=
  Force Crt word u.shape (ceiling u.shape q h) u.side

def Bank.Fit (u:Bank) (q:ℕ):Prop :=
  u.shape.J<128452 ∧ u.shape.U<K1.p ∧ q≤u.shape.J ∧
  2*(q-1)≤u.shape.B ∧ WidthGuard u.base 179526 2390 (q-1)

instance (u:Bank) (q:ℕ):Decidable (u.Fit q):=by unfold Bank.Fit WidthGuard;infer_instance

def Above (x y:Point):Prop:=x.b≤y.b∧x.j≤y.j∧x.u≤y.u
instance (x y:Point):Decidable (Above x y):=by unfold Above;infer_instance

def grade (P:Jet):Point:=⟨jetDegree P,P.natDegree,seedDegree P⟩

theorem grade_mul (p:P≠0) (q:Q≠0):grade (P*Q)=
    ⟨jetDegree P+jetDegree Q,P.natDegree+Q.natDegree,seedDegree P+seedDegree Q⟩:=by
  simp only [grade,K1_14_2_2_2_1.jetDegree_mul p q,natDegree_mul p q,K1_14_2_2_2_1.seedDegree_mul p q]

end Layer89.Ninety
end
