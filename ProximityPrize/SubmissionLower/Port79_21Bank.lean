import ProximityPrize.SubmissionLower.Link09Rank24
/-!
Four-jet contact filtration for agreement 179244. The weight cutoff on a
bank is exclusive, so the zero bank really is zero. Layer numbers start at
one. The same spaces are used for the dimension and order estimates.
-/

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000

namespace Koala6979.Part21
noncomputable section

open Polynomial Finset
open K1 (K I node)
open K1_13 (Geom Row embed extend jet atJet shiftJet OrderAt)
open K1_13_2 (SourceExponent Local topWeight toRow)
open K1_13_2_2 (JetExp gradeWeight oldWeight)
open K1_13_6 (GenericField)
open Koala6978.Jet4.Row4Bank24000
open scoped BigOperators

abbrev agreement : ℕ := 179244
/-- Pad the actual degree bound 131071 + 1400 to keep the physical weight
within the existing Taylor bounds. The extra width still fits 92313 layers. -/
abbrev degreeCap : ℕ := 132615
abbrev width : ℕ := 46632
abbrev cutoff : ℕ := 4301855999
abbrev layers : ℕ := 92313
abbrev mass : ℕ := 588000000000000000
abbrev slots : ℕ := 1911342284634230
abbrev sourceNeed : ℕ := 43229763075649485369900
abbrev Jets := MvPolynomial (Fin 4) GenericField
abbrev coeffMap := algebraMap (Polynomial Geom) GenericField
def generic : Row 4 →+* Jets := MvPolynomial.map coeffMap

def wt (m : JetExp) : ℕ := m.sum (fun i a => (degreeCap - i.val) * a)

def Contact (w : I → K) (P : Row 4) : Prop :=
  ∀ i : I, ∀ S : Polynomial Geom, S.eval (embed (node i)) = embed (w i) →
    (Polynomial.X - Polynomial.C (embed (node i))) ^ 24000 ∣ atJet P S

def Bounded (t : ℕ) (P : Row 4) : Prop :=
  ∀ m ∈ P.support, (P.coeff m).natDegree + wt m < t

theorem bounded_iff (t : ℕ) (P : Row 4) :
    Bounded t P ↔ ∀ (m : JetExp) (k : ℕ), t ≤ k + wt m → (P.coeff m).coeff k = 0 := by
  constructor
  · intro h m k hk
    by_cases hm : m ∈ P.support
    · have := h m hm
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    · rw [MvPolynomial.notMem_support_iff.mp hm, Polynomial.coeff_zero]
  · intro h m hm
    by_contra! hn
    have hz := h m (P.coeff m).natDegree hn
    rw [Polynomial.coeff_natDegree] at hz
    exact (Polynomial.leadingCoeff_ne_zero.mpr (MvPolynomial.mem_support_iff.mp hm)) hz

/-- All rows on the taper that obey word contact and have weight strictly below t. -/
def bank (w : I → K) (t : ℕ) : Submodule Geom (Row 4) where
  carrier := {P | (∀ m ∈ P.support, m ∈ jetExponents24000) ∧ Bounded t P ∧ Contact w P}
  zero_mem' := by
    refine ⟨fun m hm => by simp at hm, fun m hm => by simp at hm, ?_⟩
    intro i S _
    simp [atJet]
  add_mem' := by
    intro P Q hP hQ
    refine ⟨?_, (bounded_iff t _).2 ?_, ?_⟩
    · intro m hm
      exact (Finset.mem_union.mp (MvPolynomial.support_add hm)).elim (hP.1 m) (hQ.1 m)
    · intro m k hk
      rw [MvPolynomial.coeff_add, Polynomial.coeff_add, (bounded_iff t P).1 hP.2.1 m k hk,
        (bounded_iff t Q).1 hQ.2.1 m k hk, add_zero]
    · intro i S hS
      rw [atJet, map_add]
      exact dvd_add (hP.2.2 i S hS) (hQ.2.2 i S hS)
  smul_mem' := by
    intro c P hP
    refine ⟨fun m hm => hP.1 m (MvPolynomial.support_smul hm), ?_, ?_⟩
    · intro m hm
      rw [MvPolynomial.coeff_smul]
      exact lt_of_le_of_lt (Nat.add_le_add_right (Polynomial.natDegree_smul_le c (P.coeff m)) _)
        (hP.2.1 m (MvPolynomial.support_smul hm))
    · intro i S hS
      have eq : c • P = MvPolynomial.C (Polynomial.C c) * P := by
        ext m
        simp [MvPolynomial.coeff_C_mul, Polynomial.smul_eq_C_mul]
      rw [atJet, eq, map_mul, MvPolynomial.eval_C]
      exact dvd_mul_of_dvd_right (hP.2.2 i S hS) _

instance bankFinite (w : I → K) (t : ℕ) : Module.Finite Geom (bank w t) := by
  classical
  let f : bank w t →ₗ[Geom] ((↥jetColumns24000 × Fin t) → Geom) :=
    { toFun := fun P u => (P.val.coeff u.1.val).coeff u.2.val
      map_add' := fun P Q => by ext u; simp
      map_smul' := fun c P => by ext u; simp }
  apply Module.Finite.of_injective f
  intro P Q h
  have hz := f.map_sub P Q
  rw [h, sub_self] at hz
  apply sub_eq_zero.mp
  apply Subtype.ext
  change (P - Q).val = 0
  apply MvPolynomial.ext
  intro m
  rw [MvPolynomial.coeff_zero]
  by_contra hne
  have hm := MvPolynomial.mem_support_iff.mpr hne
  have hc : m ∈ jetColumns24000 :=
    jetExponents24000_finite.mem_toFinset.mpr ((P - Q).property.1 m hm)
  have hd : ((P - Q).val.coeff m).natDegree < t :=
    lt_of_le_of_lt (Nat.le_add_right _ _) ((P - Q).property.2.1 m hm)
  have hs : ((P - Q).val.coeff m).coeff ((P - Q).val.coeff m).natDegree = 0 :=
    congrFun hz (⟨m, hc⟩, ⟨_, hd⟩)
  rw [Polynomial.coeff_natDegree] at hs
  exact hne (Polynomial.leadingCoeff_eq_zero.mp hs)

theorem bank_mono (w : I → K) : Monotone (bank w) := by
  intro a b hab P hP
  exact ⟨hP.1, fun m hm => (hP.2.1 m hm).trans_le hab, hP.2.2⟩

theorem bank_zero (w : I → K) : bank w 0 = ⊥ := by
  apply eq_bot_iff.mpr
  intro P hP
  change P = 0
  apply MvPolynomial.ext
  intro m
  rw [MvPolynomial.coeff_zero]
  exact MvPolynomial.notMem_support_iff.mp (fun hm => Nat.not_lt_zero _ (hP.2.1 m hm))

/-- Full span over the function field, including rows of every smaller weight. -/
def spanAt (w : I → K) (t : ℕ) : Submodule GenericField Jets :=
  Submodule.span GenericField (Set.range (fun P : bank w t => generic P.val))

def limit (r : ℕ) : ℕ := cutoff + 1 - (r - 1) * width

def U (w : I → K) (r : ℕ) : Submodule GenericField Jets := spanAt w (limit r)

theorem generator_mem {w : I → K} {t : ℕ} {P : Row 4} (h : P ∈ bank w t) :
    generic P ∈ spanAt w t :=
  Submodule.subset_span ⟨⟨P, h⟩, rfl⟩

theorem spanAt_mono (w : I → K) : Monotone (spanAt w) := by
  intro t v h
  unfold spanAt
  apply Submodule.span_le.mpr
  rintro _ ⟨P, rfl⟩
  exact generator_mem (bank_mono w h P.property)

theorem nested (w : I → K) : Antitone (U w) := by
  intro i j h
  unfold U
  apply spanAt_mono w
  exact Nat.sub_le_sub_left (Nat.mul_le_mul_right width (Nat.sub_le_sub_right h 1)) _

theorem support_spanAt {w : I → K} {t : ℕ} {Q : Jets} (h : Q ∈ spanAt w t) :
    Q.support ⊆ jetColumns24000 := by
  unfold spanAt at h
  refine Submodule.span_induction ?_ ?_ ?_ ?_ h
  · rintro _ ⟨P, rfl⟩ m hm
    exact jetExponents24000_finite.mem_toFinset.mpr
      (P.property.1 m (MvPolynomial.support_map_subset _ _ hm))
  · intro m hm
    simp at hm
  · intro P R _ _ hP hR m hm
    exact (Finset.mem_union.mp (MvPolynomial.support_add hm)).elim (hP ·) (hR ·)
  · intro c P _ hP m hm
    exact hP (MvPolynomial.support_smul hm)

private def ambient : Submodule GenericField Jets :=
  MvPolynomial.restrictSupport GenericField (jetColumns24000 : Set JetExp)

private instance ambientFinite : Module.Finite GenericField ambient :=
  MvPolynomial.restrictSupport_finite jetColumns24000.finite_toSet

private theorem span_le_ambient (w : I → K) (t : ℕ) : spanAt w t ≤ ambient := by
  intro P hP
  exact (MvPolynomial.mem_restrictSupport_iff GenericField).mpr
    (fun _ h => support_spanAt hP h)

instance spanAtFinite (w : I → K) (t : ℕ) : Module.Finite GenericField (spanAt w t) := by
  have : IsNoetherian GenericField ambient := isNoetherian_of_isNoetherianRing_of_finite GenericField ambient
  exact Module.Finite.of_injective (Submodule.inclusion (span_le_ambient w t))
    (Submodule.inclusion_injective _)

instance layerFinite (w : I → K) (r : ℕ) : Module.Finite GenericField (U w r) :=
  spanAtFinite w (limit r)

theorem dim_le (w : I → K) (r : ℕ) : Module.finrank GenericField (U w r) ≤ slots := by
  have h := Submodule.finrank_mono (span_le_ambient w (limit r))
  rw [ambient, MvPolynomial.finrank_restrictSupport_finset, jetColumns24000_card] at h
  exact h

theorem exhausted (w : I → K) {r : ℕ} (h : layers < r) : U w r = ⊥ := by
  have hz : limit r = 0 := by
    change 92313 < r at h
    change 4301855999 + 1 - (r - 1) * 46632 = 0
    omega
  unfold U
  rw [hz]
  unfold spanAt
  apply eq_bot_iff.mpr
  apply Submodule.span_le.mpr
  rintro _ ⟨P, rfl⟩
  have he : P.val = 0 := (bank_zero w).le P.property
  change generic P.val = 0
  rw [he, map_zero]


#print axioms exhausted
end
end Koala6979.Part21
