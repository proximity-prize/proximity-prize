import ProximityPrize.SubmissionLower.Deep7101
import ProximityPrize.SubmissionLower.Reduction7101

/- A common box for the positive excess cases. The source estimate follows
   the change of degree argument of Estuary006. All contact orders in the
   budget are allowed simultaneously for the same family. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2400000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Pivot7101.Tail
open Finset
private theorem entry (d : ℕ) (hd : 131072 ≤ d) {i : ℕ} (hi : i ≤ 8082) :
    (1070760000-131072*i)*d ≤
      (1070760000-d*i)*131072 + (1-0*i)*(1070760000*d-1070760000*131072) := by
  have ha : 131072*i ≤ 1070760000 := by omega
  have hb : 1070760000*131072 ≤ 1070760000*d := by omega
  have ht := Nat.mul_le_mul_right 131072 (by omega : 1070760000 ≤ (1070760000-d*i)+d*i)
  rw [zero_mul,Nat.sub_zero,one_mul]
  zify [ha,hb] at ht ⊢
  linarith only [ht]

theorem source (d : ℕ) (hd : 131072 ≤ d) :
    2926707031951024614784 ≤ srcCost 3 3300 8082 1070760000 d +
      31422923976094753*(d-131072) := by
  have he : srcCost 3 3300 8082 1070760000 131072 * d ≤
      srcCost 3 3300 8082 1070760000 d * 131072 +
      srcCost 3 3300 8082 1 0 * (1070760000*d-1070760000*131072) := by
    unfold srcCost
    rw [sum_mul,sum_mul,sum_mul,←sum_add_distrib]
    apply sum_le_sum
    intro i hi
    rw [mul_assoc,mul_assoc,mul_assoc,←mul_add]
    exact Nat.mul_le_mul_left _ (entry d hd (Nat.lt_succ_iff.mp (mem_range.mp hi)))
  rw [mass,size] at he
  omega
end Koala73.Pivot7101.Tail

namespace Koala73.Slices.Orbit.Hemlock7101
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol Filtration
open Filtration.Third7101 Pivot7101.Tail
open scoped Polynomial Classical
variable {r : I → K} {g F : Decoders} {t : Finset K} {a d k : ℕ}
variable {w : K} {B V : Polynomial K}
attribute [local irreducible] srcCost Pivot7101.Tail.low

def Room (d k : ℕ) : Prop :=
  31422923976094753*(d-131072) + (178460-d)*(k*6579786808758) < 51451117911431212416

theorem interpolate (hg : Sprig7101 r g t d) (hd : 131072 ≤ d)
    (hm : ∀ z ∈ t, 178460 ≤ (marks r (g z)).card) (hr : Room d k) :
    ∃ f : Forms, f ≠ 0 ∧ cap 3300 8082 f ∧ ∀ x ∈ strand 3 g '' (t : Set K), f ∈ thick x (k+1) := by
  apply deep_form (m:=6000) (B:=8082) (W:=3300) (M:=k) (g:=178460-d)
    pins_away (hg.exactSample71 hm) (by omega)
  rw [show Fintype.card I = 262144 from IRSProfile.card_index, Pivot7101.Tail.mass]
  have h := Pivot7101.Tail.reduced
  have hs := Pivot7101.Tail.source d hd
  unfold Room at hr
  change _ < srcCost 3 3300 8082 1070760000 d
  omega

theorem below941 (hd : 131072 ≤ d) (hu : d ≤ 132011) : Room d 71 := by
  unfold Room
  omega

def Jets (g : Decoders) (t : Finset K) (d : ℕ) : Prop :=
  ∀ k, Room d k → ∃ f : Forms, f ≠ 0 ∧ cap 3300 8082 f ∧
    ∀ x ∈ strand 3 g '' (t : Set K), f ∈ thick x (k+1)

def WithJets : Prop :=
  ∀ (r : I → K) (g : Decoders) (t : Finset K) (B V : Polynomial K) (F : Decoders)
    (a : ℕ) (w : K), Chord r g t B V F a w → 186150464405449706 ≤ t.card →
    (∀ z ∈ t, 178460 ≤ (marks r (g z)).card) →
    a < B.natDegree → B.natDegree + a ≤ 11219 →
    Jets g t (131071+B.natDegree-a) → False

theorem drop_jets (hj : WithJets) : Exclusion := by
  intro r g t B V F a w h ht hm ha hb
  apply hj r g t B V F a w h ht hm ha hb
  intro k hk
  exact interpolate (r:=r) ⟨h.inj,h.degree⟩ (by omega) hm hk
end Koala73.Slices.Orbit.Hemlock7101
end
