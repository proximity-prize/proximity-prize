-- ArcOrigin
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.Gate7101
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.ToLin
set_option linter.all false

set_option Elab.async false
section
set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false

/- AsterFamily71 -/
section
/-! Scalar families and their true and designated miss sets. -/

set_option maxHeartbeats 800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71
open Finset Polynomial ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices
open Koala73.Slices.Orbit
open scoped Classical

structure Family where
  r : I → K
  g : Decoders
  labels : Finset K
  many : 1 < labels.card
  mass : ∀ z ∈ labels, 178363 ≤ (marks r (g z)).card
  degree : ∀ {z}, z ∈ labels → (g z).natDegree ≤ 132050
  inj : Set.InjOn g (labels : Set K)

namespace Family
variable (f : Family) {z y : K} {i : I}

theorem distinct (hz : z ∈ f.labels) (hy : y ∈ f.labels) (hne : z ≠ y) :
    f.g z ≠ f.g y := fun h => hne (f.inj hz hy h)

def hits (z : K) := marks f.r (f.g z)
def misses (z : K) := (f.hits z)ᶜ

theorem mem_hits : i ∈ f.hits z ↔ eval (P1.node i) (f.g z) = f.r i := by
  simp only [hits, marks, mem_filter, mem_univ, true_and]

theorem mem_misses : i ∈ f.misses z ↔ eval (P1.node i) (f.g z) ≠ f.r i := by
  rw [misses, mem_compl, mem_hits]

theorem size_misses (hz : z ∈ f.labels) : (f.misses z).card ≤ 83781 := by
  have hh : 178363 ≤ (f.hits z).card := f.mass z hz
  rw [misses, card_compl, IRSProfile.card_index]
  omega

theorem choose_hits (hz : z ∈ f.labels) :
    ∃ s ⊆ f.hits z, s.card = 178363 :=
  exists_subset_card_eq (f.mass z hz)

theorem pair_hits (hz : z ∈ f.labels) (hy : y ∈ f.labels) (hne : z ≠ y) :
    (f.hits z ∩ f.hits y).card ≤ 132050 := by
  have h : (f.hits z ∩ f.hits y).card ≤ (f.g z - f.g y).natDegree := by
    apply Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero
      (sub_ne_zero.mpr (f.distinct hz hy hne)) P1.node.injective.injOn
    intro i hi
    rw [eval_sub, f.mem_hits.mp (mem_inter.mp hi).1,
      f.mem_hits.mp (mem_inter.mp hi).2, sub_self]
  exact h.trans ((natDegree_sub_le ..).trans (max_le (f.degree hz) (f.degree hy)))

theorem pair_misses (hz : z ∈ f.labels) (hy : y ∈ f.labels) (hne : z ≠ y) :
    130094 ≤ (f.misses z ∪ f.misses y).card := by
  have h := f.pair_hits hz hy hne
  rw [misses, misses, ← compl_inter, card_compl, IRSProfile.card_index]
  omega

theorem outside_misses (hz : z ∈ f.labels) (hy : y ∈ f.labels) (hne : z ≠ y)
    {zeros : Finset I} (hzero : f.misses y ⊆ zeros) (hsmall : zeros.card ≤ 102332) :
    27762 ≤ (f.misses z \ zeros).card := by
  have h := f.pair_misses hz hy hne
  have sub : f.misses z ∪ f.misses y ⊆ f.misses z \ zeros ∪ zeros := by
    intro i hi
    rcases mem_union.mp hi with hi | hi
    · by_cases he : i ∈ zeros
      · exact mem_union_right _ he
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hi,he⟩)
    · exact mem_union_right _ (hzero hi)
  have ht := (card_le_card sub).trans (card_union_le ..)
  omega

theorem pair : ∃ z ∈ f.labels, ∃ y ∈ f.labels, z ≠ y := by
  exact Finset.one_lt_card.mp f.many

end Family

section SiteProduct

variable {E J : Type} [Field E] (x : J → E) (s : Finset J)

def locator : Polynomial E := ∏ i ∈ s, (Polynomial.X - C (x i))

theorem locator_monic : (locator x s).Monic :=
  monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)

theorem locator_ne : locator x s ≠ 0 := (locator_monic x s).ne_zero

theorem locator_degree : (locator x s).natDegree = s.card := by
  unfold locator
  rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
  simp

theorem locator_eval (hx : Function.Injective x) (i : J) :
    eval (x i) (locator x s) = 0 ↔ i ∈ s := by
  simp [locator, eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero, hx.eq_iff]

theorem locator_dvd (hx : Function.Injective x) {P : Polynomial E} :
    locator x s ∣ P ↔ ∀ i ∈ s, eval (x i) P = 0 := by
  constructor
  · rintro ⟨F,rfl⟩ i hi
    rw [eval_mul, (locator_eval x s hx i).mpr hi, zero_mul]
  intro h
  apply Finset.prod_dvd_of_coprime
  · intro i _ j _ hij
    exact pairwise_coprime_X_sub_C hx hij
  intro i hi
  exact dvd_iff_isRoot.mpr (h i hi)

end SiteProduct

namespace Family

variable (f : Family) {z : K}

def missLoc (z : K) : Polynomial K := locator P1.node (f.misses z)

theorem miss_ne (z : K) : f.missLoc z ≠ 0 := locator_ne _ _

theorem miss_eval (z : K) (i : I) :
    eval (P1.node i) (f.missLoc z) = 0 ↔ i ∈ f.misses z :=
  locator_eval P1.node _ P1.node.injective i

theorem miss_degree (hz : z ∈ f.labels) : (f.missLoc z).natDegree ≤ 83781 := by
  rw [missLoc, locator_degree]
  exact f.size_misses hz

theorem interpolate (z : K) (i : I) :
    eval (P1.node i) (f.g z * f.missLoc z) = f.r i * eval (P1.node i) (f.missLoc z) := by
  rw [eval_mul]
  by_cases h : i ∈ f.misses z
  · rw [(f.miss_eval z i).mpr h, mul_zero, mul_zero]
  · rw [not_not.mp (mt f.mem_misses.mpr h)]

end Family

end Aster71
end
end

/- AsterBasis71 -/
section
/-! Shifted order bases for the interpolation module.  Adjoin sites one at a
time, increasing the weighted degree of a cheapest nonzero discrepancy. -/

set_option maxHeartbeats 1000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71
open Finset Polynomial
open scoped Classical

variable {E J : Type} [Field E] {D a b n : ℕ}
variable {P Q R S : Polynomial E}

/-- The two component weights are zero and D. -/
structure Fit (D n : ℕ) (P Q : Polynomial E) : Prop where
  num : P.natDegree ≤ n
  den : Q = 0 ∨ Q.natDegree + D ≤ n

namespace Fit

theorem mono (h : Fit D a P Q) (hab : a ≤ b) : Fit D b P Q :=
  ⟨h.num.trans hab, h.den.imp_right (fun x => x.trans hab)⟩

theorem neg (h : Fit D a P Q) : Fit D a (-P) (-Q) := by
  exact ⟨by simpa using h.num, by simpa using h.den⟩

theorem lower (h : Fit D a P Q) (hne : Q ≠ 0) : D ≤ a :=
  le_trans (Nat.le_add_left _ _) (h.den.resolve_left hne)

theorem scale (h : Fit D a P Q) (c : E) : Fit D a (C c * P) (C c * Q) := by
  refine ⟨(natDegree_C_mul_le ..).trans h.num, ?_⟩
  rcases h.den with hq|hq
  · exact Or.inl (by rw [hq,mul_zero])
  exact Or.inr (le_trans (Nat.add_le_add_right (natDegree_C_mul_le ..) _) hq)

theorem sub (h : Fit D a P Q) (g : Fit D a R S) : Fit D a (P-R) (Q-S) := by
  refine ⟨(natDegree_sub_le ..).trans (max_le h.num g.num), ?_⟩
  rcases h.den with hq|hq
  · rw [hq, zero_sub, natDegree_neg, neg_eq_zero]
    exact g.den
  rcases g.den with hs|hs
  · rw [hs, sub_zero]
    exact .inr hq
  right
  have h' := natDegree_sub_le Q S
  omega

theorem mul (h : Fit D a P Q) (A : Polynomial E) :
    Fit D (a+A.natDegree) (P*A) (Q*A) := by
  refine ⟨(natDegree_mul_le ..).trans (Nat.add_le_add_right h.num _), ?_⟩
  rcases h.den with hq | hq
  · exact Or.inl (by rw [hq,zero_mul])
  right
  have := show (Q*A).natDegree ≤ Q.natDegree + A.natDegree from natDegree_mul_le
  omega

theorem step (h : Fit D a P Q) (x : E) :
    Fit D (a+1) (P*(Polynomial.X-C x)) (Q*(Polynomial.X-C x)) := by
  have hg : (Polynomial.X-C x).natDegree = 1 := Polynomial.natDegree_X_sub_C x
  exact (h.mul _).mono (Nat.add_le_add_left hg.le _)

theorem det (h : Fit D a P Q) (g : Fit D b R S) (hne : P*S-Q*R ≠ 0) :
    (P*S-Q*R).natDegree + D ≤ a+b := by
  have hp := h.num
  have hr := g.num
  have ht := natDegree_sub_le (P*S) (Q*R)
  have h₁ := show (P*S).natDegree ≤ P.natDegree + S.natDegree from natDegree_mul_le
  have h₂ := show (Q*R).natDegree ≤ Q.natDegree + R.natDegree from natDegree_mul_le
  rcases h.den with hq | hq <;> rcases g.den with hs | hs
  · simp [hq,hs] at hne
  · rw [hq,zero_mul,sub_zero]
    omega
  · rw [hs,mul_zero,zero_sub,natDegree_neg]
    omega
  · omega

end Fit

def Matches (x w : J → E) (s : Finset J) (P Q : Polynomial E) : Prop :=
  ∀ i ∈ s, eval (x i) P = w i * eval (x i) Q

variable {x w : J → E} {s : Finset J}

structure Duo (x w : J → E) (s : Finset J) (D : ℕ) where
  P : Polynomial E
  Q : Polynomial E
  R : Polynomial E
  S : Polynomial E
  a : ℕ
  b : ℕ
  fitL : Fit D a P Q
  fitR : Fit D b R S
  sum : a+b = D+s.card
  det : P*S-Q*R = locator x s
  left : Matches x w s P Q
  right : Matches x w s R S

namespace Duo

variable (d : Duo x w s D)

def swap : Duo x w s D where
  P := d.R
  Q := d.S
  R := -d.P
  S := -d.Q
  a := d.b
  b := d.a
  fitL := d.fitR
  fitR := d.fitL.neg
  sum := (add_comm ..).trans d.sum
  det := by rw [← d.det]; ring
  left := d.right
  right := by
    intro i hi
    rw [eval_neg,eval_neg,d.left i hi,mul_neg]

def diff (x v : E) (P Q : Polynomial E) := eval x P - v * eval x Q

theorem diff_ne (hx : Function.Injective x) {i : J} (hi : i ∉ s) :
    diff (x i) (w i) d.P d.Q ≠ 0 ∨ diff (x i) (w i) d.R d.S ≠ 0 := by
  by_contra! h
  have h₁ := sub_eq_zero.mp h.1
  have h₂ := sub_eq_zero.mp h.2
  apply hi
  apply (locator_eval x s hx i).mp
  rw [← d.det, eval_sub, eval_mul, eval_mul, h₁, h₂]
  ring

def addLeft {i : J} (hi : i ∉ s) (c : E)
    (hc : diff (x i) (w i) d.R d.S = c * diff (x i) (w i) d.P d.Q)
    (hab : c = 0 ∨ d.a ≤ d.b) : Duo x w (insert i s) D where
  P := d.P * (Polynomial.X-C (x i))
  Q := d.Q * (Polynomial.X-C (x i))
  R := d.R-C c*d.P
  S := d.S-C c*d.Q
  a := d.a+1
  b := d.b
  fitL := d.fitL.step _
  fitR := by
    apply d.fitR.sub
    rcases hab with hc|hle
    · simp only [hc, map_zero, zero_mul]
      exact ⟨by simp, .inl rfl⟩
    · exact (d.fitL.scale _).mono hle
  sum := by
    rw [card_insert_of_notMem hi]
    have := d.sum
    omega
  det := by
    rw [locator,prod_insert hi,← locator,← d.det]
    ring
  left := by
    intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · simp
    · rw [eval_mul,eval_mul,d.left j hj,mul_assoc]
  right := by
    intro j hj
    rw [eval_sub,eval_sub,eval_mul,eval_mul,eval_C]
    rcases mem_insert.mp hj with rfl|hj
    · unfold diff at hc
      linear_combination hc
    · rw [d.right j hj,d.left j hj]
      ring

include d in
theorem extend {i : J} (hi : i ∉ s) :
    Nonempty (Duo x w (insert i s) D) := by
  let u := diff (x i) (w i) d.P d.Q
  let v := diff (x i) (w i) d.R d.S
  have neg : diff (x i) (w i) d.swap.R d.swap.S = -u := by
    simp only [swap, diff, u, eval_neg, mul_neg]
    ring
  by_cases hv : v = 0
  · exact ⟨d.addLeft hi 0 (by rw [zero_mul]; exact hv) (.inl rfl)⟩
  by_cases hu : u = 0
  · exact ⟨d.swap.addLeft hi 0 (by rw [neg, hu, neg_zero, zero_mul]) (.inl rfl)⟩
  rcases Nat.le_total d.a d.b with h|h
  · exact ⟨d.addLeft hi (v/u) (div_mul_cancel₀ v hu).symm (.inr h)⟩
  · exact ⟨d.swap.addLeft hi (-u/v) (neg.trans (div_mul_cancel₀ (-u) hv).symm) (.inr h)⟩

theorem exists_duo (x w : J → E) (s : Finset J) (D : ℕ) :
    Nonempty (Duo x w s D) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨⟨1,0,0,1,0,D,⟨by simp, .inl rfl⟩, ⟨by simp, .inr (by simp)⟩,
      by simp, by simp [locator], ?_, ?_⟩⟩ <;> intro i hi <;> simp at hi
  | @insert i s hi ih =>
    obtain ⟨d⟩ := ih
    exact d.extend hi

theorem ordered (x w : J → E) (s : Finset J) (D : ℕ) :
    ∃ d : Duo x w s D, d.a ≤ d.b := by
  obtain ⟨d⟩ := exists_duo x w s D
  rcases Nat.le_total d.a d.b with h|h
  · exact ⟨d,h⟩
  · exact ⟨d.swap,h⟩

end Duo
end Aster71
end
end

/- AsterCramer71 -/
section
/-! Cramer's rule gives all the shifted coefficient bounds, including for
bases on a proper subset of the evaluation sites. -/

set_option maxHeartbeats 1200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace Aster71
open Finset Polynomial
open scoped Classical

variable {E J : Type} [Field E] {D a b n : ℕ} {x w : J → E} {s : Finset J}
variable {P Q R S A B : Polynomial E}

def Small (a n : ℕ) (P : Polynomial E) : Prop :=
  P = 0 ∨ P.natDegree + a ≤ n

theorem Small.le (h : Small a n P) (hp : P ≠ 0) : a ≤ n :=
  le_trans (Nat.le_add_left _ _) (h.resolve_left hp)

theorem Small.mul (h : Small a n P) (Q : Polynomial E) :
    Small a (n+Q.natDegree) (P*Q) := by
  rcases h with rfl|h
  · exact Or.inl (zero_mul _)
  right
  have hh : (P*Q).natDegree ≤ P.natDegree+Q.natDegree := natDegree_mul_le
  omega

theorem Matches.det_dvd (h : Matches x w s P Q) (g : Matches x w s R S)
    (hx : Function.Injective x) : locator x s ∣ P*S-Q*R := by
  apply (locator_dvd x s hx).mpr
  intro i hi
  rw [eval_sub,eval_mul,eval_mul,h i hi,g i hi]
  ring

namespace Duo

variable (d : Duo x w s D)

theorem det_ne : d.P*d.S-d.Q*d.R ≠ 0 := d.det.symm ▸ locator_ne x s

include d in
theorem clean (hx : Function.Injective x) {i : J} (hi : i ∈ s) :
    eval (x i) d.Q ≠ 0 ∨ eval (x i) d.S ≠ 0 := by
  by_contra! hn
  have hq := dvd_iff_isRoot.mpr (show IsRoot d.Q (x i) from hn.1)
  have hs := dvd_iff_isRoot.mpr (show IsRoot d.S (x i) from hn.2)
  have hp := dvd_iff_isRoot.mpr (show IsRoot d.P (x i) by
    rw [IsRoot,d.left i hi,hn.1,mul_zero])
  have hr := dvd_iff_isRoot.mpr (show IsRoot d.R (x i) by
    rw [IsRoot,d.right i hi,hn.2,mul_zero])
  have hd : (Polynomial.X-C (x i)) * (Polynomial.X-C (x i)) ∣ locator x s :=
    d.det ▸ dvd_sub (mul_dvd_mul hp hs) (mul_dvd_mul hq hr)
  have dec : locator x s = (Polynomial.X-C (x i))*locator x (s.erase i) :=
    (Finset.mul_prod_erase _ (fun j => Polynomial.X-C (x j)) hi).symm
  rw [dec,mul_dvd_mul_iff_left (X_sub_C_ne_zero _)] at hd
  exact notMem_erase i s ((locator_eval x (s.erase i) hx i).mp (dvd_iff_isRoot.mp hd))

theorem solve (hx : Function.Injective x)
    (h : Matches x w s P Q) (hn : Fit D n P Q) :
    ∃ A B : Polynomial E, Small d.a n A ∧ Small d.b n B ∧
      P = A*d.P+B*d.R ∧ Q = A*d.Q+B*d.S := by
  obtain ⟨A,hA⟩ := h.det_dvd d.right hx
  obtain ⟨B,hB⟩ := d.left.det_dvd h hx
  have h0 := locator_ne x s
  have ht := d.sum
  refine ⟨A,B,?_,?_,?_,?_⟩
  · by_cases ha : A = 0
    · exact .inl ha
    right
    have hc := hn.det d.fitR (by rw [hA]; exact mul_ne_zero h0 ha)
    rw [hA,natDegree_mul h0 ha,locator_degree] at hc
    omega
  · by_cases hb : B = 0
    · exact .inl hb
    right
    have hc := d.fitL.det hn (by rw [hB]; exact mul_ne_zero h0 hb)
    rw [hB,natDegree_mul h0 hb,locator_degree] at hc
    omega
  · apply mul_left_cancel₀ h0
    rw [mul_add,← mul_assoc,← mul_assoc _ B,← hA,← hB,← d.det]
    ring
  · apply mul_left_cancel₀ h0
    rw [mul_add,← mul_assoc,← mul_assoc _ B,← hA,← hB,← d.det]
    ring

theorem independent (hp : A*d.P+B*d.R = 0) (hq : A*d.Q+B*d.S = 0) :
    A = 0 ∧ B = 0 := by
  constructor
  · apply mul_right_cancel₀ d.det_ne
    rw [zero_mul]
    linear_combination d.S * hp - d.R * hq
  · apply mul_right_cancel₀ d.det_ne
    rw [zero_mul]
    linear_combination d.P * hq - d.Q * hp

theorem bound (hx : Function.Injective x)
    (hm : Matches x w s P Q) (hn : Fit D n P Q)
    (gm : Matches x w s R S) (gn : Fit D n R S) (hne : P*S-Q*R ≠ 0) :
    d.a ≤ n ∧ d.b ≤ n := by
  obtain ⟨A,B,ha,hb,hp,hq⟩ := d.solve hx hm hn
  obtain ⟨A',B',ha',hb',hr,hs⟩ := d.solve hx gm gn
  rw [hp,hq,hr,hs] at hne
  constructor
  · by_contra! hn'
    have h0 : A = 0 := Classical.byContradiction (fun h => hn'.not_ge (ha.le h))
    have h1 : A' = 0 := Classical.byContradiction (fun h => hn'.not_ge (ha'.le h))
    apply hne
    rw [h0,h1]
    ring
  · by_contra! hn'
    have h0 : B = 0 := Classical.byContradiction (fun h => hn'.not_ge (hb.le h))
    have h1 : B' = 0 := Classical.byContradiction (fun h => hn'.not_ge (hb'.le h))
    apply hne
    rw [h0,h1]
    ring

theorem restrict_bound (hx : Function.Injective x)
    {t : Finset J} (d' : Duo x w t D) (ht : t ⊆ s) :
    d'.a ≤ max d.a d.b ∧ d'.b ≤ max d.a d.b := by
  exact d'.bound hx (fun i hi => d.left i (ht hi)) (d.fitL.mono (le_max_left ..))
    (fun i hi => d.right i (ht hi)) (d.fitR.mono (le_max_right ..)) d.det_ne

end Duo
end Aster71
end
end

end
