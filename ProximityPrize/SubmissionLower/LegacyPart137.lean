-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart136
import ArkLib.ToMathlib.RingTheory.MvPolynomial.StandardMonomials

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
section Merged_Pack_K1_14_2_2Split
set_option autoImplicit true
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 8
set_option maxHeartbeats 1500000
namespace K1_14_2_2
noncomputable section
open K1 K1_14 K1_14_2 Polynomial
open scoped Classical
def c1 : Prop :=
  ∀ P s, P ≠ 0 → RowCaps P s → Nonempty (FixedPart P s)
end
end K1_14_2_2
end
end Merged_Pack_K1_14_2_2Split
section Merged_Pack_K1_14_2_2_4Split
set_option autoImplicit true
section
set_option backward.isDefEq.respectTransparency false
namespace K1_14_2_2_4
noncomputable section
open K1 K1_14 K1_14_2 K1_14_2_2 Polynomial
def seedDegree (H : Equation) : ℕ :=
  H.support.sup fun j => (H.coeff j).totalDegree
def residualShape (s : Shape) (x z : ℕ) : Shape :=
  ⟨s.m, s.B - z, min s.J (s.B - z), s.U - x⟩
def HighOn (H : Equation) (r : ℕ) (I : Ideal Ambient) : Prop :=
  ∃ f : Equation, Irreducible f ∧ 0 < f.natDegree ∧ f ^ r ∣ H ∧ toJet (C f) ∈ I
def highScale (r : ℕ) (k : Fin 4) : ℕ :=
  ![r, r, r ^ 2, r ^ 2] k
def highCap (x z : ℕ) (k : Fin 4) : ℕ :=
  ![z, x, 2 * x * z, x * x] k
def pairCap (s t : Shape) (k : Fin 4) : ℕ :=
  ![s.B * t.J + t.B * s.J - s.J * t.J, s.U * t.J + t.U * s.J,
    s.U * t.B + t.U * s.B, s.U * t.U] k
def localLength (P Q : Jet) (I : Ideal Ambient) (hp : I.IsPrime) : ℕ∞ :=
  letI : I.IsPrime := hp
  let R := Localization.AtPrime I
  letI : CommRing R := inferInstanceAs (CommRing (Localization.AtPrime I))
  let J : Ideal Ambient := Ideal.span {toJet P, toJet Q}
  let A : Ideal R := J.map (algebraMap Ambient R)
  Module.length R (R ⧸ (A : Submodule R R))
end
end K1_14_2_2_4
end
section
set_option maxHeartbeats 1000000
namespace K1_14_2_2_4
noncomputable section
open K1 K1_14 K1_14_2 K1_14_2_2 Polynomial
open scoped Classical BigOperators
def c3 : Prop :=
  ∀ (H : Equation) (P : Jet) (I : Ideal Ambient) (m r : ℕ),
    H ≠ 0 → seedDegree H < p → H.natDegree < p →
    Active I → 0 < r → r ≤ m → ¬ HighOn H r I →
    orderOn I (C H * P) m → orderOn I P (m + 1 - r)
def c4 : Prop :=
  ∀ (P Q : Jet) (I : Ideal Ambient) (hI : Active I) (n : ℕ),
    0 < n → orderOn I P n → orderOn I Q n →
    ((if dual I then n ^ 2 else n : ℕ) : ℕ∞) ≤ localLength P Q I hI.prime
def c5 : Prop :=
  ∀ (P Q : Jet) (s t : Shape) (S : Finset (Ideal Ambient)) (k : Fin 4) (d : ℕ),
    P ≠ 0 → Q ≠ 0 → IsRelPrime (toJet P) (toJet Q) →
    s.J ≤ s.B → t.J ≤ t.B → RowCaps P s → RowCaps Q t → 0 < d →
    (∀ I ∈ S, ∃ hI : Active I,
      sectionDegree I k ≠ 0 → (d : ℕ∞) ≤ localLength P Q I hI.prime) →
    d * mass S k ≤ pairCap s t k
theorem cancel_fixed {I : Ideal Ambient} (hp : I.IsPrime) (G : ODE) (P : Jet)
    (m : ℕ) (hG : ¬ fixedOn G I) (ho : orderOn I (fixedIncl G * P) m) :
    orderOn I P m := by
  obtain ⟨a, ha, h⟩ := ho
  refine ⟨a * toJet (fixedIncl G), fun hn => (hp.mem_or_mem hn).elim ha hG, ?_⟩
  simpa only [map_mul, mul_assoc] using h
end
end K1_14_2_2_4
end
end Merged_Pack_K1_14_2_2_4Split
section Merged_Fast049
set_option autoImplicit true
section
namespace K1_14_2_2_7
noncomputable section
open K1_14 K1_14_2 K1_14_2_2
open scoped Classical
def cutComponents (I : Ideal Ambient) (P : Jet) : Finset (Ideal Ambient) :=
  (I ⊔ Ideal.span {toJet P}).minimalPrimesFinset
def ConstantSeed (Q : Ideal Ambient) : Prop :=
  ∀ i : Fin 2, IsAlgebraic FX
    (Ideal.Quotient.mk Q (MvPolynomial.X (Fin.castLE (by decide : 2 ≤ 4) i)))
def movingComponents (I : Ideal Ambient) (P : Jet) : Finset (Ideal Ambient) :=
  (cutComponents I P).filter fun Q => ¬ ConstantSeed Q
def constantComponents (I : Ideal Ambient) (P : Jet) : Finset (Ideal Ambient) :=
  (cutComponents I P).filter ConstantSeed
end
end K1_14_2_2_7
end
end Merged_Fast049
end
