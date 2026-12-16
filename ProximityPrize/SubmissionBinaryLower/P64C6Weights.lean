import ProximityPrize.SubmissionBinaryLower.P64C6Step
import ProximityPrize.SubmissionBinaryLower.P64FoundSupp
set_option Elab.async false

-- merged module P64C6Flat
section Merged_P64C6Flat
set_option Elab.async false

/-!
# The flat auxiliary kernel and uniqueness of its local cofactors

The unknowns are the global auxiliary coefficients and one bounded cofactor
per line. Cofactor uniqueness makes every nonzero kernel vector have a
nonzero global auxiliary component.
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace P64C6Flat

open Polynomial P64Found P64LineOrder Module

variable {F : Type*} [Field F]

local notation "Tri" => Polynomial (Polynomial (Polynomial F))

noncomputable def lineShiftLM (x : F) (y : F[X]) : Tri →ₗ[F] Tri where
  toFun R := lineShift R x y
  map_add' R H := by simp [lineShift, Polynomial.Bivariate.shift]
  map_smul' a R := by simp [lineShift, Polynomial.Bivariate.shift, Algebra.smul_def]

section Kernel

variable {ι : Type*} [Fintype ι]

noncomputable def constraints (R : Tri) (B : Finset (ℕ × ℕ × ℕ))
    (C T : ι → Finset (ℕ × ℕ × ℕ)) (x : ι → F) (y : ι → F[X]) :
    ((B → F) × (∀ i, C i → F)) →ₗ[F] (∀ i, T i → F) :=
  LinearMap.pi fun i =>
    let first : ((B → F) × (∀ i, C i → F)) →ₗ[F] Tri :=
      (lineShiftLM (x i) (y i)).comp
        ((comb3 B).comp (LinearMap.fst F (B → F) (∀ i, C i → F)))
    let second : ((B → F) × (∀ i, C i → F)) →ₗ[F] Tri :=
      (LinearMap.mulLeft F (lineShift R (x i) (y i))).comp
        ((comb3 (C i)).comp
          ((LinearMap.proj i : (∀ i, C i → F) →ₗ[F] (C i → F)).comp
            (LinearMap.snd F (B → F) (∀ i, C i → F))))
    (extr3 (T i)).comp
      ((first + second) : ((B → F) × (∀ i, C i → F)) →ₗ[F] Tri)


/-- More unknowns than equations, together with cofactor uniqueness, gives a nonzero auxiliary. -/
theorem exists_flat_coefficients (R : Tri) (B : Finset (ℕ × ℕ × ℕ))
    (C T : ι → Finset (ℕ × ℕ × ℕ)) (x : ι → F) (y : ι → F[X])
    (hcard : (∑ i, (T i).card) < B.card + ∑ i, (C i).card)
    (huniq : ∀ i (c : C i → F),
      extr3 (T i) (lineShift R (x i) (y i) * comb3 (C i) c) = 0 → c = 0) :
    ∃ (c : B → F) (g : ∀ i, C i → F), c ≠ 0 ∧
      ∀ i, extr3 (T i) (lineShift (comb3 B c) (x i) (y i) +
        lineShift R (x i) (y i) * comb3 (C i) (g i)) = 0 := by
  classical
  have hdim : finrank F (∀ i, T i → F) < finrank F ((B → F) × (∀ i, C i → F)) := by
    simpa [Module.finrank_prod, Module.finrank_pi_fintype] using hcard
  have hk := LinearMap.ker_ne_bot_of_finrank_lt
    (f := constraints R B C T x y) hdim
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  change constraints R B C T x y v = 0 at hv
  have hvi : ∀ i, extr3 (T i) (lineShift (comb3 B v.1) (x i) (y i) +
      lineShift R (x i) (y i) * comb3 (C i) (v.2 i)) = 0 :=
    fun i => congrFun hv i
  refine ⟨v.1, v.2, ?_, hvi⟩
  intro hzero
  have hg : v.2 = 0 := by
    funext i
    apply huniq i
    have hi := hvi i
    rw [hzero, map_zero, show lineShift 0 (x i) (y i) = 0 by
      simp [lineShift, Polynomial.Bivariate.shift], zero_add] at hi
    exact hi
  exact hv0 (Prod.ext hzero hg)

end Kernel

/-- A supported cofactor cannot disappear in the truncated product constraints. -/
theorem cofactor_unique (S : Tri) (hS : S ≠ 0) (s q d g : ℕ)
    (hSw : WtLE 0 q 1 d S) (C T : Finset (ℕ × ℕ × ℕ))
    (hCo : ∀ p ∈ C, p.1 + p.2.1 < s - tord S)
    (hCw : ∀ p ∈ C, q * p.2.1 + p.2.2 ≤ g)
    (hT : ∀ a b l, a + b < s → q * b + l ≤ d + g → (a, b, l) ∈ T)
    (c : C → F) (hc : extr3 T (S * comb3 C c) = 0) : c = 0 := by
  classical
  let G := comb3 C c
  have hGmem : G ∈ supp C := comb3_mem_supp C c
  by_cases hG : G = 0
  · apply comb3_injective C
    simpa [G] using hG
  have hGw : WtLE 0 q 1 g G := by
    intro a b l hn
    have hp : (a, b, l) ∈ C := by
      by_contra hnot
      exact hn (hGmem a b l hnot)
    simpa using hCw _ hp
  have hSGw := hSw.mul hGw
  have hSG : S * G ≠ 0 := mul_ne_zero hS hG
  have ho : s ≤ tord (S * G) := by
    apply (le_tord_iff hSG).mpr
    intro a b hab
    ext l
    change c3 (S * G) a b l = 0
    by_cases hp : (a, b, l) ∈ T
    · exact congrFun hc ⟨(a, b, l), hp⟩
    · by_contra hn
      apply hp
      apply hT a b l hab
      simpa using hSGw a b l hn
  rw [tord_mul hS hG] at ho
  have hGo := (le_tord_iff hG).mp (show s - tord S ≤ tord G by omega)
  funext p
  have hpair := hGo p.1.1 p.1.2.1 (hCo p.1 p.2)
  have hentry := c3_comb3 C c p.1.1 p.1.2.1 p.1.2.2
  rw [dite_eq_left p.2] at hentry
  have hz : c3 G p.1.1 p.1.2.1 p.1.2.2 = 0 := by simp [c3, hpair]
  exact hentry.symm.trans hz

end P64C6Flat
end ProximityPrize.SubmissionBinaryLower

end Merged_P64C6Flat

-- merged module P64C6Boxes
section Merged_P64C6Boxes
set_option Elab.async false

/-!
# Finite coefficient boxes for flat interpolation

Exponent triples are `(a,b,l)` for `X^a Y^b Z^l`. The parameter `q` is the
weight of `Y` in the `(Y,Z)` cap, including the Frobenius-twisted case.
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace P64C6Boxes

private def tag (b : ℕ) : ℕ × ℕ ↪ ℕ × ℕ × ℕ where
  toFun p := (p.1, b, p.2)
  inj' p r h := Prod.ext
    (congrArg (fun t : ℕ × ℕ × ℕ => t.1) h)
    (congrArg (fun t : ℕ × ℕ × ℕ => t.2.2) h)

def slice (b A L : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.range A ×ˢ Finset.range L).map (tag b)

lemma mem_slice (b A L a b' l : ℕ) :
    (a, b', l) ∈ slice b A L ↔ b' = b ∧ a < A ∧ l < L := by
  simp only [slice, Finset.mem_map, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨⟨a', l'⟩, ⟨ha, hl⟩, he⟩
    have h := Prod.mk.inj he
    have h' := Prod.mk.inj h.2
    exact ⟨h'.1.symm, h.1 ▸ ha, h'.2 ▸ hl⟩
  · rintro ⟨rfl, ha, hl⟩
    exact ⟨(a, l), ⟨ha, hl⟩, rfl⟩

lemma card_slice (b A L : ℕ) : (slice b A L).card = A * L := by
  simp [slice]

def box (h : ℕ) (A L : ℕ → ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.range h).biUnion fun b => slice b (A b) (L b)

lemma mem_box (h : ℕ) (A L : ℕ → ℕ) (a b l : ℕ) :
    (a, b, l) ∈ box h A L ↔ b < h ∧ a < A b ∧ l < L b := by
  simp only [box, Finset.mem_biUnion, Finset.mem_range, mem_slice]
  constructor
  · rintro ⟨b', hb, he, ha, hl⟩
    subst b'
    exact ⟨hb, ha, hl⟩
  · rintro ⟨hb, ha, hl⟩
    exact ⟨b, hb, rfl, ha, hl⟩

theorem card_box (h : ℕ) (A L : ℕ → ℕ) :
    (box h A L).card = ∑ b ∈ Finset.range h, A b * L b := by
  rw [box, Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun b _ => card_slice b (A b) (L b)
  · intro b _ b' _ hne
    apply Finset.disjoint_left.mpr
    rintro ⟨a, c, l⟩ h1 h2
    have he1 := (mem_slice b (A b) (L b) a c l).mp h1
    have he2 := (mem_slice b' (A b') (L b') a c l).mp h2
    exact hne (he1.1.symm.trans he2.1)

/-- Global auxiliary: outer degree `< h`, spatial weight `≤ W`, parameter weight `≤ e`. -/
def auxiliary (D W q e h : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  box h (fun b => W + 1 - D * b) (fun b => e + 1 - q * b)

lemma mem_auxiliary (D W q e h a b l : ℕ) :
    (a, b, l) ∈ auxiliary D W q e h ↔
      b < h ∧ a + D * b ≤ W ∧ q * b + l ≤ e := by
  rw [auxiliary, mem_box]
  omega

theorem card_auxiliary (D W q e h : ℕ) :
    (auxiliary D W q e h).card =
      ∑ b ∈ Finset.range h, (W + 1 - D * b) * (e + 1 - q * b) := card_box _ _ _

/-- Line equations: total normal order `< s`, parameter weight `≤ e`. -/
def conditions (s q e : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  box s (fun b => s - b) (fun b => e + 1 - q * b)

lemma mem_conditions (s q e a b l : ℕ) :
    (a, b, l) ∈ conditions s q e ↔ a + b < s ∧ q * b + l ≤ e := by
  rw [conditions, mem_box]
  omega

theorem card_conditions (s q e : ℕ) :
    (conditions s q e).card = ∑ b ∈ Finset.range s, (s - b) * (e + 1 - q * b) :=
  card_box _ _ _

/-- A rectangle inside the auxiliary box gives its leading quadratic lower bound. -/
theorem auxiliary_lower (D W q e h : ℕ) :
    h * (W - h * D) * (e - q * h) ≤ (auxiliary D W q e h).card := by
  rw [card_auxiliary]
  calc h * (W - h * D) * (e - q * h) =
        ∑ b ∈ Finset.range h, (W - h * D) * (e - q * h) := by simp [Nat.mul_assoc]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro b hb
      have hbh : b ≤ h := Nat.le_of_lt (Finset.mem_range.mp hb)
      have hD := Nat.mul_le_mul_left D hbh
      have hq := Nat.mul_le_mul_left q hbh
      apply Nat.mul_le_mul
      · rw [Nat.mul_comm h D]
        omega
      · omega

end P64C6Boxes
end ProximityPrize.SubmissionBinaryLower

end Merged_P64C6Boxes

-- merged module P64C6Weights
section Merged_P64C6Weights
set_option Elab.async false

/-!
# Support and line-shift bounds for the flat interpolation boxes
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace P64C6Weights

open Polynomial P64Found P64C6Flow P64C6Coordinates P64C6Boxes

variable {F : Type*} [Field F]

local notation "Tri" => Polynomial (Polynomial (Polynomial F))

lemma weight_of_supp {T : Finset (ℕ × ℕ × ℕ)} {R : Tri} {α β γ k : ℕ}
    (hR : R ∈ supp T) (hT : ∀ p ∈ T, α * p.1 + β * p.2.1 + γ * p.2.2 ≤ k) :
    WtLE α β γ k R := by
  intro a b l hn
  apply hT (a, b, l)
  by_contra ht
  exact hn (hR a b l ht)

lemma weight_add {R H : Tri} {α β γ k : ℕ}
    (hR : WtLE α β γ k R) (hH : WtLE α β γ k H) : WtLE α β γ k (R + H) := by
  intro a b l hn
  by_cases hr : c3 R a b l = 0
  · apply hH a b l
    simpa [c3_add, hr] using hn
  · exact hR a b l hr

lemma parameter_weight_iff (R : Tri) (q e : ℕ) :
    WtLE 0 q 1 e R ↔ (((degGrading F).poly 0).poly q).mem e R := by
  constructor
  · intro h b a
    by_cases hz : (R.coeff b).coeff a = 0
    · exact Or.inl hz
    right
    have hl : c3 R a b ((R.coeff b).coeff a).natDegree ≠ 0 := by
      simpa [c3] using Polynomial.leadingCoeff_ne_zero.mpr hz
    have hb := h a b _ hl
    have hbi : (q : ℤ) * b + ((R.coeff b).coeff a).natDegree ≤ e := by
      exact_mod_cast (by simpa using hb : q * b + ((R.coeff b).coeff a).natDegree ≤ e)
    change (((R.coeff b).coeff a).natDegree : ℤ) ≤ (e : ℤ) - b * q - a * 0
    nlinarith
  · intro h a b l hn
    have hz : (R.coeff b).coeff a ≠ 0 := by
      intro hz
      simp [c3, hz] at hn
    have hb := (h b a).resolve_left hz
    have hl : l ≤ ((R.coeff b).coeff a).natDegree := Polynomial.le_natDegree_of_ne_zero hn
    have hli : (l : ℤ) ≤ ((R.coeff b).coeff a).natDegree := by exact_mod_cast hl
    have he : (q : ℤ) * b + l ≤ e := by
      change (((R.coeff b).coeff a).natDegree : ℤ) ≤ (e : ℤ) - b * q - a * 0 at hb
      nlinarith
    simpa using (show q * b + l ≤ e by exact_mod_cast he)

/-- A line with parameter degree at most `q` preserves the weighted parameter cap. -/
lemma lineShift_weight (R : Tri) (x : F) (y : F[X]) (q e : ℕ)
    (hR : WtLE 0 q 1 e R) (hy : y.natDegree ≤ q) :
    WtLE 0 q 1 e (P64LineOrder.lineShift R x y) := by
  apply (parameter_weight_iff _ q e).mpr
  change (((degGrading F).poly 0).poly q).mem e (shiftHom (Polynomial.C x) y R)
  apply shift_mem ((parameter_weight_iff R q e).mp hR)
  · exact Or.inr (by simp)
  · exact Or.inr (by exact_mod_cast hy)

lemma spatial_weight (R : Tri) (D W : ℕ) (hR : WtLE 1 D 0 W R) :
    P64Caps.Weighted.weightedSupportDegree R D ≤ W := by
  classical
  unfold P64Caps.Weighted.weightedSupportDegree
  apply Finset.sup_le
  intro b hb
  have hb0 : R.coeff b ≠ 0 := Polynomial.mem_support_iff.mp hb
  have ha0 : (R.coeff b).coeff (R.coeff b).natDegree ≠ 0 := by
    simpa using Polynomial.leadingCoeff_ne_zero.mpr hb0
  obtain ⟨l, hl⟩ := Polynomial.nonempty_support_iff.mpr ha0
  have h := hR (R.coeff b).natDegree b l (Polynomial.mem_support_iff.mp hl)
  simpa using h

lemma outer_degree_of_supp {T : Finset (ℕ × ℕ × ℕ)} {R : Tri} {h : ℕ}
    (hne : R ≠ 0) (hR : R ∈ supp T) (hT : ∀ p ∈ T, p.2.1 < h) : R.natDegree < h := by
  have hb0 : R.coeff R.natDegree ≠ 0 := by simpa using Polynomial.leadingCoeff_ne_zero.mpr hne
  obtain ⟨a, ha⟩ := Polynomial.nonempty_support_iff.mpr hb0
  obtain ⟨l, hl⟩ := Polynomial.nonempty_support_iff.mpr (Polynomial.mem_support_iff.mp ha)
  apply hT (a, R.natDegree, l)
  by_contra ht
  exact (Polynomial.mem_support_iff.mp hl) (hR a R.natDegree l ht)

lemma auxiliary_caps {R : Tri} (D W q e h : ℕ) (hne : R ≠ 0)
    (hR : R ∈ supp (auxiliary D W q e h)) :
    P64Caps.Weighted.weightedSupportDegree R D ≤ W ∧ R.natDegree < h ∧ WtLE 0 q 1 e R := by
  refine ⟨spatial_weight R D W (weight_of_supp hR ?_), outer_degree_of_supp hne hR ?_,
    weight_of_supp hR ?_⟩
  · rintro ⟨a, b, l⟩ hp
    simpa using ((mem_auxiliary D W q e h a b l).mp hp).2.1
  · rintro ⟨a, b, l⟩ hp
    exact ((mem_auxiliary D W q e h a b l).mp hp).1
  · rintro ⟨a, b, l⟩ hp
    simpa using ((mem_auxiliary D W q e h a b l).mp hp).2.2

/-- All coefficients of normal order below `s` are among the selected constraints. -/
lemma order_of_constraints (R : Tri) (s q e : ℕ) (hR : WtLE 0 q 1 e R)
    (hc : extr3 (conditions s q e) R = 0) :
    ∀ a b, a + b < s → (R.coeff b).coeff a = 0 := by
  intro a b hab
  ext l
  change c3 R a b l = 0
  by_contra hn
  have hwt := hR a b l hn
  have hp : (a, b, l) ∈ conditions s q e :=
    (mem_conditions s q e a b l).mpr ⟨hab, by simpa using hwt⟩
  exact hn (congrFun hc ⟨(a, b, l), hp⟩)

section Inverse

variable {B : Type*} [CommRing B]

lemma shiftHom_inverse (u v : B) (R : Polynomial (Polynomial B)) :
    shiftHom u v (shiftHom (-u) (-v) R) = R := by
  have hh : (shiftHom u v).comp (shiftHom (-u) (-v)) = RingHom.id _ := by
    apply Polynomial.ringHom_ext
    · intro p
      simp [shiftHom, Polynomial.taylor_taylor]
    · simp [shiftHom, Polynomial.taylor_apply]
  exact RingHom.congr_fun hh R

end Inverse

end P64C6Weights
end ProximityPrize.SubmissionBinaryLower

end Merged_P64C6Weights
