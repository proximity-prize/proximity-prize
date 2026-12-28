import ProximityPrize.SubmissionLower.FibreGrants
set_option Elab.async false

set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}
open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H F : Form k} {D : Polynomial k} {S : Axis k}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}
variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
local notation "jets" => fieldJet E ρ fam
local notation "pd" => MvPolynomial.pderiv
open Aster71.Contact.Triple Bevel


open Aster71.Fibre Aster71.Fibre.Ledger


theorem Trace.fibreNine (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H=6) (ht : Clipped.endWeight H=2)
    (hb : H.totalDegree ≤ 12) (hs : topSlope H ≤ 14)
    (hp : ∀ i, Precision (grid ρ i) (word ρ fam i) H (μ i)) :
    1586625 ≤ (∑ i, (9-μ i)) + altitude (131071+D.natDegree) H + 9*(1007-D.natDegree) := by
  rcases τ.fibreLow g hh hu ht hb hs hp with h9 | h10
  · omega
  have hsum : (∑ i, (10-μ i)) ≤ (∑ i, (9-μ i)) + 262144 := by
    have h := sum_le_sum (s := univ) fun i _ => show 10-μ i ≤ (9-μ i)+1 by omega
    rw [sum_add_distrib] at h
    simpa only [sum_const, card_univ, IRSProfile.card_index, smul_eq_mul, mul_one] using h
  omega


end Aster71.Swell
end
