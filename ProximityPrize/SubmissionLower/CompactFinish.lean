import ProximityPrize.SubmissionLower.Link09Pole
import ProximityPrize.SubmissionLower.CompactRestore5000

section CompactPrefix
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

namespace Koala6992.CompactSource
noncomputable section
open Polynomial K1 K1_13 K1_13_4 K1_13_4_4
open Koala6992.CompactRestore5000 (Source5000)
open Low6969Fat (Caps27)
open Low6969FatSlots (mem_capSpace27 toGeneric_caps27)
open K1_13_4_4_1 (polePower weight)
open scoped BigOperators

-- The compact banks have contact order 5000. Their spans and rank witnesses
-- use that order throughout, including after differentiation and restoration.
def Source27 {Γ s} (w : I → K) (P : K1_13.PoleData Γ s) (L : ResidueChart P)
    (a : K1_13.Shape) (t : ℕ) (F : PhysicalRow) : Prop :=
  Source5000 w P L a t F ∧ seedDegree F ≤ Low6969Fat.seedCap a
def HasRank27 {Γ s} (w : I → K) (P : K1_13.PoleData Γ s) (L : ResidueChart P)
    (a : K1_13.Shape) (t n : ℕ) : Prop :=
  ∃ e : Fin n → PhysicalRow, LinearIndependent Geom e ∧ ∀ i, Source27 w P L a t (e i)

def layerSpan {Γ s} (w : I → K) (P : PoleData Γ s) (L : ResidueChart P)
    (t : ℕ) : Submodule GenericX GenericRow :=
  Submodule.span GenericX {R | ∃ F, Source27 w P L secondBox t F ∧ toGeneric F = R}
theorem layerSpan_caps {Γ s} {w : I → K} {P : PoleData Γ s} {L : ResidueChart P}
    {t : ℕ} {F : GenericRow} (hF : F ∈ layerSpan w P L t) : Caps27 secondBox F := by
  apply mem_capSpace27.mp
  apply (Submodule.span_le.mpr ?_) hF
  rintro _ ⟨Q, hQ, rfl⟩
  exact mem_capSpace27.mpr (toGeneric_caps27 ⟨hQ.1.1, hQ.2⟩)

private theorem caps_generic (F : PhysicalRow) :
    Caps secondBox (toGeneric F) ↔ Caps secondBox F := by
  have hs : (toGeneric F).support = F.support :=
    MvPolynomial.support_map_of_injective F (IsFractionRing.injective (Polynomial Geom) GenericX)
  simp only [Caps, jetTotal, jetIndex, seedDegree, MvPolynomial.weightedTotalDegree,
    MvPolynomial.degreeOf_eq_sup, hs]
private def cutoff (h T : ℕ) : Submodule Geom PhysicalRow where
  carrier := {F | TrueCut h T F}
  zero_mem' := by simp [TrueCut]
  add_mem' {F G} hF hG := by
    change TrueCut h T F at hF
    change TrueCut h T G at hG
    intro m hm
    have hor := Finset.mem_union.mp (MvPolynomial.support_add hm)
    have hbound : weight h m ≤ T := by
      rcases hor with hf | hg
      · exact (Nat.le_add_left ..).trans (hF m hf)
      · exact (Nat.le_add_left ..).trans (hG m hg)
    have hd (Q : PhysicalRow) (hQ : TrueCut h T Q) :
        (Q.coeff m).natDegree ≤ T - weight h m := by
      by_cases hmem : m ∈ Q.support
      · have hh : (Q.coeff m).natDegree + weight h m ≤ T := hQ m hmem
        omega
      · simp [MvPolynomial.notMem_support_iff.mp hmem]
    change ((F + G).coeff m).natDegree + weight h m ≤ T
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    have hh := (natDegree_add_le (F.coeff m) (G.coeff m)).trans (max_le (hd F hF) (hd G hG))
    omega
  smul_mem' c F hF := by
    intro m hm
    have hh : (F.coeff m).natDegree + weight h m ≤ T :=
      hF m (MvPolynomial.support_smul hm)
    rw [MvPolynomial.coeff_smul]
    exact (Nat.add_le_add_right (natDegree_smul_le c (F.coeff m)) _).trans hh
def bank {Γ s} (w : I → K) (P : PoleData Γ s) (L : ResidueChart P) (t : ℕ) :
    Submodule Geom PhysicalRow :=
  ((capSpace secondBox).restrictScalars Geom).comap rowMap ⊓
  cutoff P.H.natDegree (t + polePower * P.H.natDegree) ⊓
  (⨅ i : I, K1_13_4_2.contactAt (embed (node i)) (embed (w i)) 5000) ⊓
  K1_13_4_2.poleCondition P L secondBox (liftX P.H)
theorem mem_bank {Γ s} (w : I → K) (P : PoleData Γ s) (L : ResidueChart P)
    (t : ℕ) (F : PhysicalRow) : F ∈ bank w P L t ↔ Source5000 w P L secondBox t F := by
  simp only [bank, Submodule.mem_inf, Submodule.mem_comap, Submodule.restrictScalars_mem,
    rowMap_apply, mem_capSpace, caps_generic, Submodule.mem_iInf,
    K1_13_4_2.mem_contactAt, K1_13_4_2.mem_poleCondition, Source5000, PhysicalContact]
  change ((_ ∧ TrueCut _ _ F) ∧ _) ∧ _ ↔ _
  tauto
instance finiteBank {Γ s} (w : I → K) (P : PoleData Γ s) (L : ResidueChart P) (t : ℕ) :
    Module.Finite Geom (bank w P L t) := by
  classical
  let T := t + polePower * P.H.natDegree
  let E := SeedVar → Fin 70001
  let f : bank w P L t →ₗ[Geom] ((E × Fin (T + 1)) → Geom) := LinearMap.pi fun u =>
    (Polynomial.lcoeff Geom u.2.val).comp
      (((MvPolynomial.lcoeff (Polynomial Geom) (Finsupp.equivFunOnFinite.symm (fun i => (u.1 i).val))
        : PhysicalRow →ₗ[(Polynomial Geom)] (Polynomial Geom)).restrictScalars Geom).comp (bank w P L t).subtype)
  have hzero (Q : bank w P L t) (hQ : f Q = 0) : Q = 0 := by
    obtain ⟨F, hF⟩ := Q
    have hsrc := (mem_bank w P L t F).mp hF
    apply Subtype.ext
    change F = 0
    apply MvPolynomial.ext
    intro m
    change F.coeff m = 0
    by_contra hnz
    have hm := MvPolynomial.mem_support_iff.mpr hnz
    have hd : (F.coeff m).natDegree ≤ T := (Nat.le_add_right ..).trans (hsrc.2.1 m hm)
    have he (i : SeedVar) : m i < 70001 := by
      cases i with
      | none =>
        exact Nat.lt_succ_of_le ((MvPolynomial.le_degreeOf_of_mem_support none hm).trans hsrc.1.2.2.2)
      | some i =>
        by_cases hz : m (some i) = 0
        · simp [hz]
        let v : SeedVar → ℕ := fun j => j.elim 0 (fun _ => 1)
        have hi := (MvPolynomial.le_weightedTotalDegree v hm).trans hsrc.1.1
        have hs := Finset.single_le_sum (f := fun j => m j * v j)
          (fun j _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr hz)
        have hsum : Finsupp.weight v m = ∑ j ∈ m.support, m j * v j := by
          simp [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
        rw [hsum] at hi
        change _ ≤ 6820 at hi
        change m (some i) * 1 ≤ _ at hs
        omega
    let u : E := fun i => ⟨m i, he i⟩
    apply hnz
    ext k
    rw [Polynomial.coeff_zero]
    by_cases hk : k < T + 1
    · have hval := congrFun hQ (u, ⟨k, hk⟩)
      change (F.coeff (Finsupp.equivFunOnFinite.symm (fun i => (u i).val))).coeff k = 0 at hval
      have heq : Finsupp.equivFunOnFinite.symm (fun i => (u i).val) = m :=
        Finsupp.equivFunOnFinite.symm_apply_apply m
      rwa [heq] at hval
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  apply Module.Finite.of_injective f
  intro Q R h
  apply sub_eq_zero.mp
  apply hzero
  rw [map_sub, h, sub_self]
end
end Koala6992.CompactSource
end CompactPrefix

section Pack
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
namespace CompactQuotient
noncomputable section
open K1 K1_13
open K1_13_4 hiding secondCut
open K1_13_4_4 (Exponent slotExponent rank_le_coeffs multiples mem_multiples weighted_pow)
open Low6969Fat (Caps27)
open Koala6992.CompactSource (layerSpan layerSpan_caps)
open MvPolynomial
open scoped BigOperators
abbrev smallBox : Shape := ⟨6789,2258,1129⟩
def smallerCaps (F : GenericRow) : Prop := Caps smallBox F ∧ seedDegree F ≤ 14433

def tightSpan {Γ s} (w : I → K) (P : PoleData Γ s) (L : ResidueChart P) (t : ℕ) :=
  layerSpan w P L t ⊓ K1_13_4_4.capSpace smallBox

theorem tight_caps {Γ s} {w : I → K} {P : PoleData Γ s} {L : ResidueChart P}
    {t : ℕ} {F : GenericRow} (h : F ∈ tightSpan w P L t) : smallerCaps F :=
  ⟨K1_13_4_4.mem_capSpace.mp (Submodule.mem_inf.mp h).2,
    (layerSpan_caps (Submodule.mem_inf.mp h).1).2⟩

@[irreducible] def tuples (b j k u : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (Finset.range (1130-k)).biUnion (fun a =>
    (Finset.range (2259-j-2*a)).biUnion (fun q =>
      (Finset.range (6790-b-a-q)).biUnion (fun i =>
        (Finset.range (14434-u)).image (fun z => (a,q,i,z)))))
private theorem exponent_mem {b j k u : ℕ} {m : Exponent}
    (hB : b + (m (some 0) + m (some 1) + m (some 2)) ≤ 6789)
    (hJ : j + (m (some 1) + 2 * m (some 2)) ≤ 2258)
    (hT : k + m (some 2) ≤ 1129)
    (hU : u + m none ≤ 14433) :
    m ∈ (tuples b j k u).image slotExponent := by
  refine Finset.mem_image.mpr ⟨(m (some 2), m (some 1), m (some 0), m none), ?_, ?_⟩
  · simp only [tuples, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
    exact ⟨m (some 2), by omega, m (some 1), by omega, m (some 0), by omega, m none, by omega, rfl⟩
  · ext i
    cases i with
    | none => simp [slotExponent]
    | some i => fin_cases i <;> simp [slotExponent]
private theorem quotient_degree (v : SeedVar → ℕ) {D Q : GenericRow}
    (hD : D ≠ 0) (hQ : Q ≠ 0) (n : ℕ) :
    (D^n*Q).weightedTotalDegree v = n * D.weightedTotalDegree v + Q.weightedTotalDegree v := by
  rw [weightedTotalDegree_mul v _ _ (pow_ne_zero n hD) hQ, weighted_pow _ _ hD]
private theorem quotient_caps {D Q : GenericRow} (hD : D ≠ 0) (hQ : Q ≠ 0)
    {n : ℕ} (hc : smallerCaps (D^n*Q)) :
    n * jetTotal D + jetTotal Q ≤ 6789 ∧
    n * jetIndex D + jetIndex Q ≤ 2258 ∧
    n * D.degreeOf (some 2) + Q.degreeOf (some 2) ≤ 1129 ∧
    n * seedDegree D + seedDegree Q ≤ 14433 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [smallBox, jetTotal, quotient_degree _ hD hQ] using hc.1.1
  · simpa only [smallBox, jetIndex, quotient_degree _ hD hQ] using hc.1.2.1
  · let v : SeedVar → ℕ := Pi.single (some 2) 1
    have eq := quotient_degree v hD hQ n
    simp only [v, weightedTotalDegree_piSingle] at eq
    rw [← eq]
    exact hc.1.2.2.1
  · let v : SeedVar → ℕ := Pi.single none 1
    have eq := quotient_degree v hD hQ n
    simp only [v, weightedTotalDegree_piSingle] at eq
    unfold seedDegree
    rw [← eq]
    exact hc.2
private theorem exponent_caps {Q : GenericRow} {m : Exponent} (hm : m ∈ Q.support) :
    m (some 0) + m (some 1) + m (some 2) ≤ jetTotal Q ∧
    m (some 1) + 2 * m (some 2) ≤ jetIndex Q ∧
    m (some 2) ≤ Q.degreeOf (some 2) ∧ m none ≤ seedDegree Q := by
  refine ⟨?_, ?_, le_degreeOf_of_mem_support _ hm, le_degreeOf_of_mem_support _ hm⟩
  · simpa [jetTotal, Finsupp.weight_apply, Finsupp.sum_fintype, Fintype.sum_option,
      Fin.sum_univ_succ, Nat.add_assoc, Nat.nsmul_eq_mul, Nat.mul_one, Nat.mul_zero] using
        (le_weightedTotalDegree (fun i : SeedVar => i.elim (0 : ℕ) (fun _ => 1)) hm)
  · simpa [jetIndex, Finsupp.weight_apply, Finsupp.sum_fintype, Fintype.sum_option,
      Fin.sum_univ_succ, Nat.nsmul_eq_mul, Nat.mul_comm] using
        (le_weightedTotalDegree (fun i : SeedVar => i.elim 0 Fin.val) hm)
private theorem independent_quotients {V : Submodule GenericX GenericRow} {r : ℕ}
    {f : GenericRow}
    (hb : ∃ u : Fin r → GenericRow, LinearIndependent GenericX u ∧ ∀ i, u i ∈ V)
    (hdvd : V ≤ multiples f) :
    ∃ q : Fin r → GenericRow, LinearIndependent GenericX q ∧
      ∀ Q ∈ Submodule.span GenericX (Set.range q), f * Q ∈ V := by
  obtain ⟨u, hu, hs⟩ := hb
  choose q hq using fun i => mem_multiples.mp (hdvd (hs i))
  let mul := LinearMap.mulLeft GenericX f
  have hmul : mul ∘ q = u := funext (fun i => (hq i).symm)
  have hspan : Submodule.span GenericX (Set.range q) ≤ V.comap mul := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change f * q i ∈ V
    rw [← hq i]
    exact hs i
  exact ⟨q, LinearIndependent.of_comp mul (hmul.symm ▸ hu), fun _ hQ => hspan hQ⟩
@[irreducible] def axisBox : Finset (ℕ × ℕ × ℕ × ℕ) := tuples 0 0 0 0
private theorem coord_disjoint {α β : Type*} [DecidableEq β]
    {S : Finset α} {A : α → Finset β} (coord : β → α)
    (h : ∀ a ∈ S, ∀ b ∈ A a, coord b = a) :
    (↑S : Set α).PairwiseDisjoint A := by
  intro i hi j hj neq
  apply Finset.disjoint_left.mpr
  intro b bi bj
  exact neq ((h i hi b bi).symm.trans (h j hj b bj))
theorem sum_axisBox (F : (ℕ × ℕ × ℕ × ℕ) → ℕ) :
    ∑ x ∈ axisBox, F x =
      ∑ k ∈ Finset.range 1130, ∑ j ∈ Finset.range (2259-2*k),
        ∑ i ∈ Finset.range (6790-k-j), ∑ z ∈ Finset.range 14434, F (k,j,i,z) := by
  classical
  simp only [axisBox, tuples, Nat.sub_zero]
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun i _ => ?_
        exact Finset.sum_image (fun a _ b _ h => congrArg (fun x => x.2.2.2) h)
      · apply coord_disjoint (fun x => x.2.2.1)
        intro i _ x hx
        obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hx
        rfl
    · apply coord_disjoint (fun x => x.2.1)
      intro j _ x hx
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hi
      rfl
  · apply coord_disjoint Prod.fst
    intro k _ x hx
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hj
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hi
    rfl
def axisWeight (v : SeedVar → ℕ) (x : ℕ × ℕ × ℕ × ℕ) : ℕ :=
  Finsupp.weight v (slotExponent x)
def totalAxis : SeedVar → ℕ := fun i => i.elim 0 (fun _ => 1)
def indexAxis : SeedVar → ℕ := fun i => i.elim 0 Fin.val
def seedAxis : SeedVar → ℕ := Pi.single none 1
theorem total_axisWeight (x : ℕ × ℕ × ℕ × ℕ) :
    axisWeight totalAxis x = x.2.2.1 + x.2.1 + x.1 := by
  simp [axisWeight, totalAxis, slotExponent, Finsupp.weight_apply, Finsupp.sum_fintype,
    Fintype.sum_option, Fin.sum_univ_succ, Nat.add_assoc]
theorem index_axisWeight (x : ℕ × ℕ × ℕ × ℕ) :
    axisWeight indexAxis x = x.2.1 + 2 * x.1 := by
  simp [axisWeight, indexAxis, slotExponent, Finsupp.weight_apply, Finsupp.sum_fintype,
    Fintype.sum_option, Fin.sum_univ_succ, Nat.mul_comm]
theorem seed_axisWeight (x : ℕ × ℕ × ℕ × ℕ) :
    axisWeight seedAxis x = x.2.2.2 := by
  simp [axisWeight, seedAxis, slotExponent, Finsupp.weight_apply, Finsupp.sum_fintype,
    Fintype.sum_option]
private theorem axisBox_mem {m : Exponent}
    (hB : m (some 0) + m (some 1) + m (some 2) ≤ 6789)
    (hJ : m (some 1) + 2 * m (some 2) ≤ 2258)
    (hT : m (some 2) ≤ 1129) (hU : m none ≤ 14433) :
    m ∈ axisBox.image slotExponent := by
  unfold axisBox
  exact exponent_mem (b := 0) (j := 0) (k := 0) (u := 0) (m := m)
    (by simpa only [Nat.zero_add] using hB) (by simpa only [Nat.zero_add] using hJ)
    (by simpa only [Nat.zero_add] using hT) (by simpa only [Nat.zero_add] using hU)
/-
A simultaneous quotient count. Shifting the jet-index coordinate by a and
removing d total positions preserves a rectangular seed interval of length
14434-u. The identity for the remaining jet slots uses the fact d ≤ 4531.
The top-derivative specialization is adapted from Mahmoud514, PR 812.
-/
theorem sum_value_choices {k : ℕ} (hk : k ≤ 1129) :
    (∑ j ∈ Finset.range (2259 - 2*k), (6790 - k - j)) = (2259 - 2*k) * 5661 := by
  let n := 2259 - 2*k
  have hpair : (∑ j ∈ Finset.range n, (6790 - k - j)) +
      (∑ j ∈ Finset.range n, (6790 - k - (n - 1 - j))) = n * (5661 + 5661) := by
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _ ∈ Finset.range n, (5661 + 5661) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj' := Finset.mem_range.mp hj
        dsimp [n] at hj' ⊢
        omega
      _ = _ := by simp
  let s := ∑ j ∈ Finset.range n, (6790 - k - j)
  have hs : (∑ j ∈ Finset.range n, (6790 - k - (n - 1 - j))) = s :=
    Finset.sum_range_reflect (fun j => 6790 - k - j) n
  rw [hs, Nat.mul_add] at hpair
  change s + s = n * 5661 + n * 5661 at hpair
  change s = n * 5661
  omega
theorem sum_odds (n : ℕ) : (∑ k ∈ Finset.range n, (2*k + 1)) = n^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring
theorem sum_index_choices (a : ℕ) :
    (∑ k ∈ Finset.Ico a 1130, (2259 - 2*k)) = (1130 - a)^2 := by
  rw [Finset.sum_Ico_eq_sum_range]
  let n := 1130 - a
  calc
    _ = ∑ k ∈ Finset.range n, (2 * (n - 1 - k) + 1) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' := Finset.mem_range.mp hk
      dsimp [n] at hk' ⊢
      omega
    _ = _ := by
      rw [Finset.sum_range_reflect (fun k => 2*k + 1) n, sum_odds]

def jointSlots (a d u : ℕ) := (14434-u) * (5661 - d) * (1130-a)^2
private def jointTuples (a d u : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (Finset.Ico a 1130).biUnion (fun k =>
    (Finset.range (2259 - 2*k)).biUnion (fun j =>
      (Finset.range (6790 - k - j - d)).biUnion (fun i =>
        (Finset.range (14434-u)).image (fun z => (k, j, i, z)))))
private theorem slice_card {k d : ℕ} (hk : k ≤ 1129) (hd : d ≤ 4531) :
    (∑ j ∈ Finset.range (2259 - 2*k), (6790 - k - j - d)) =
      (2259 - 2*k) * (5661 - d) := by
  apply Nat.add_right_cancel (m := (2259 - 2*k) * d)
  rw [← Nat.mul_add, Nat.sub_add_cancel (show d ≤ 5661 by omega), ← sum_value_choices hk]
  conv_lhs =>
    rhs
    rw [← Finset.card_range (2259 - 2*k), ← Nat.nsmul_eq_mul, ← Finset.sum_const]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j hj => by
    have := Finset.mem_range.mp hj
    omega
private theorem joint_card (a d u : ℕ) (hd : d ≤ 4531) :
    (jointTuples a d u).card ≤ jointSlots a d u := by
  unfold jointTuples
  calc
    _ ≤ ∑ k ∈ Finset.Ico a 1130, ∑ j ∈ Finset.range (2259 - 2*k),
        ∑ _ ∈ Finset.range (6790 - k - j - d), (14434-u) := by
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun k _ => ?_)
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j _ => ?_)
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ => ?_)
      exact Finset.card_image_le.trans_eq (Finset.card_range _)
    _ = jointSlots a d u := by
      unfold jointSlots
      simp only [Finset.sum_const, Finset.card_range, Nat.nsmul_eq_mul]
      calc
        _ = ∑ k ∈ Finset.Ico a 1130, ((14434-u) * (5661-d)) * (2259 - 2*k) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have hk' : k ≤ 1129 := by have h := (Finset.mem_Ico.mp hk).2; omega
          rw [← Finset.sum_mul, slice_card hk' hd]
          ring
        _ = _ := by rw [← Finset.mul_sum, sum_index_choices]

theorem joint_rank {Γ s} {w : I → K} {P : PoleData Γ s} {L : ResidueChart P}
    {t r n a d u : ℕ} {D : GenericRow} (hD : D ≠ 0)
    (hb : ∃ v : Fin r → GenericRow, LinearIndependent GenericX v ∧
      ∀ i, v i ∈ tightSpan w P L t)
    (hdvd : layerSpan w P L t ≤ multiples (D ^ n))
    (hB : a + d ≤ n * jetTotal D) (hJ : 2*a ≤ n * jetIndex D)
    (hS : u ≤ n*seedDegree D) (hd : d ≤ 4531) :
    r ≤ jointSlots a d u := by
  classical
  obtain ⟨q, hli, hmap⟩ := independent_quotients hb (le_trans inf_le_left hdvd)
  let pack (x : ℕ × ℕ × ℕ × ℕ) := slotExponent (x.1 - a, x.2)
  refine (rank_le_coeffs ((jointTuples a d u).image pack) q hli ?_).trans
    (Finset.card_image_le.trans (joint_card a d u hd))
  intro Q hQ hn
  obtain ⟨m, hm⟩ := support_nonempty.mpr hn
  have ⟨Qb, Qj, Qk, Qu⟩ := quotient_caps hD hn (tight_caps (hmap Q hQ))
  have ⟨mb, mj, mk, mu⟩ := exponent_caps hm
  refine ⟨m,Finset.mem_image.mpr ⟨(m (some 2)+a,m (some 1),m (some 0),m none),?_,?_⟩,
    mem_support_iff.mp hm⟩
  · simp only [jointTuples, Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_range,
      Finset.mem_image]
    exact ⟨m (some 2)+a, ⟨by omega, by omega⟩, m (some 1), by omega,
      m (some 0), by omega, m none, by omega, rfl⟩
  · simp only [pack, Nat.add_sub_cancel]
    ext i
    cases i with
    | none => simp [slotExponent]
    | some i => fin_cases i <;> simp [slotExponent]

theorem top_axes {D : GenericRow} (hD : D ≠ 0) (ht : 0 < D.degreeOf (some 2)) :
    1 ≤ jetTotal D ∧ 2 ≤ jetIndex D := by
  have aux : ∃ m ∈ D.support, D.degreeOf (some 2) = m (some 2) := by
    obtain ⟨m, hm, he⟩ := Finset.exists_mem_eq_sup D.support
      (MvPolynomial.support_nonempty.mpr hD) (fun u => u (some 2))
    exact ⟨m,hm,by rw [MvPolynomial.degreeOf_eq_sup,he]⟩
  obtain ⟨z,hz,ze⟩ := aux
  obtain ⟨zb,zj,_,_⟩ := exponent_caps hz
  omega

theorem axis_rank {Γ s} {w : I → K} {P : PoleData Γ s} {L : ResidueChart P}
    {t r n : ℕ} {D : GenericRow} (hD : D ≠ 0)
    (hb : ∃ u : Fin r → GenericRow, LinearIndependent GenericX u ∧
      ∀ i, u i ∈ tightSpan w P L t)
    (hdvd : layerSpan w P L t ≤ multiples (D ^ n))
    (v : SeedVar → ℕ) (V : ℕ)
    (fit : ∀ R : GenericRow, smallerCaps R → R.weightedTotalDegree v ≤ V) :
    r ≤ (axisBox.filter (fun x => n * D.weightedTotalDegree v + axisWeight v x ≤ V)).card := by
  classical
  obtain ⟨q, hli, hmap⟩ := independent_quotients hb (le_trans inf_le_left hdvd)
  let good := axisBox.filter (fun x => n * D.weightedTotalDegree v + axisWeight v x ≤ V)
  apply (rank_le_coeffs (good.image slotExponent) q hli ?_).trans Finset.card_image_le
  intro Q hQ hn
  obtain ⟨m, hm⟩ := support_nonempty.mpr hn
  have hcap := tight_caps (hmap Q hQ)
  have ⟨Qb, Qj, Qk, Qu⟩ := quotient_caps hD hn hcap
  have ⟨mb, mj, mk, mu⟩ := exponent_caps hm
  have hbase : m ∈ axisBox.image slotExponent :=
    axisBox_mem (m := m)
      (mb.trans ((Nat.le_add_left _ _).trans Qb))
      (mj.trans ((Nat.le_add_left _ _).trans Qj))
      (mk.trans ((Nat.le_add_left _ _).trans Qk))
      (mu.trans ((Nat.le_add_left _ _).trans Qu))
  have hweight := fit _ hcap
  rw [quotient_degree v hD hn n] at hweight
  have hmq := le_weightedTotalDegree v hm
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hbase
  have hgood : x ∈ good :=
    Finset.mem_filter.mpr ⟨hx, (Nat.add_le_add_left hmq _).trans hweight⟩
  have inImage : slotExponent x ∈ good.image slotExponent :=
    Finset.mem_image_of_mem slotExponent hgood
  exact ⟨slotExponent x, inImage, mem_support_iff.mp hm⟩
end
end CompactQuotient

#print axioms CompactQuotient.joint_rank
#print axioms CompactQuotient.axis_rank
end Pack

section Pack
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace CompactMoments
open Finset
open scoped BigOperators
def jetSum {M : Type*} [AddCommMonoid M] (B : ℕ) (f : ℕ → ℕ → ℕ → M) : M :=
  ∑ q ∈ Finset.range (B + 1), ∑ k ∈ Finset.range (min q 1129 + 1),
    ∑ l ∈ Finset.range (min (q - k) (2258 - 2 * k) + 1), f q k l
def moment (B c a d e : ℕ) : ℕ :=
  jetSum B fun q k l => c + a * (l + 2 * k) + d * (B - q) + e * (B - q) ^ 2
private abbrev Triple := Σ _ : ℕ, Σ _ : ℕ, ℕ
private def byGrade (B : ℕ) : Finset Triple :=
  (range (B + 1)).sigma fun q => (range (min q 1129 + 1)).sigma fun k =>
    range (min (q - k) (2258 - 2 * k) + 1)
private def byDeficit (B : ℕ) : Finset Triple :=
  (range 1130).sigma fun k => (range (2258 - 2 * k + 1)).sigma fun l =>
    range (B - (k + l) + 1)
set_option linter.constructorNameAsVariable false in
private theorem jetSum_deficit {M : Type*} [AddCommMonoid M] {B : ℕ} (hB : 2258 ≤ B)
    (f : ℕ → ℕ → ℕ → M) :
    jetSum B (fun q k l => f k l (B - q)) =
      ∑ k ∈ range 1130, ∑ l ∈ range (2258 - 2 * k + 1),
        ∑ r ∈ range (B - (k + l) + 1), f k l r := by
  calc
    _ = ∑ t ∈ byGrade B, f t.2.1 t.2.2 (B - t.1) := by
      simp only [jetSum, byGrade, sum_sigma]
    _ = ∑ t ∈ byDeficit B, f t.1 t.2.1 t.2.2 := by
      refine sum_nbij' (fun t : Triple => ⟨t.2.1, t.2.2, B - t.1⟩)
        (fun t : Triple => ⟨B - t.2.2, t.1, t.2.1⟩) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
      · rintro ⟨q, k, l⟩ h
        simp only [byGrade, byDeficit, mem_sigma, mem_range, Nat.lt_succ_iff, le_min_iff] at *
        omega
      · rintro ⟨k, l, r⟩ h
        simp only [byGrade, byDeficit, mem_sigma, mem_range, Nat.lt_succ_iff, le_min_iff] at *
        omega
      · rintro ⟨q, k, l⟩ h
        simp only [byGrade, mem_sigma, mem_range] at h
        rw [show B - (B - q) = q by omega]
      · rintro ⟨k, l, r⟩ h
        simp only [byDeficit, mem_sigma, mem_range] at h
        rw [show B - (B - r) = r by omega]
    _ = _ := by simp only [byDeficit, sum_sigma]
private def cubicSum (c d e f n : ℤ) : ℤ :=
  12 * c * n + 6 * d * n * (n - 1) + 2 * e * n * (n - 1) * (2 * n - 1) +
    3 * f * n ^ 2 * (n - 1) ^ 2
private theorem sum_cubic (c d e f : ℤ) (n : ℕ) :
    12 * (∑ i ∈ range n, (c + d * (i : ℤ) + e * i ^ 2 + f * i ^ 3)) =
      cubicSum c d e f n := by
  induction n with
  | zero => simp [cubicSum]
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih]
    push_cast
    unfold cubicSum
    ring
def slice (B c a d e k : ℤ) : ℤ :=
  let N := B - k + 1
  let C := c + 2 * a * k
  cubicSum
    (12 * N * C + 6 * d * N * (N - 1) + 2 * e * N * (N - 1) * (2 * N - 1))
    (12 * N * a - 12 * C + 6 * d * (1 - 2 * N) + 2 * e * (-6 * N ^ 2 + 6 * N - 1))
    (-12 * a + 6 * d + 2 * e * (6 * N - 3))
    (-4 * e)
    (2259 - 2 * k)
private theorem sum_slice {B k : ℕ} (hB : 2258 ≤ B) (hk : k < 1130) (c a d e : ℤ) :
    144 * (∑ l ∈ range (2258 - 2 * k + 1), ∑ r ∈ range (B - (k + l) + 1),
      (c + a * ((l : ℤ) + 2 * k) + d * (r : ℤ) + e * (r : ℤ) ^ 2)) =
      slice B c a d e k := by
  let N : ℤ := (B : ℤ) - k + 1
  let C : ℤ := c + 2 * a * k
  have hn : ((2258 - 2 * k + 1 : ℕ) : ℤ) = 2259 - 2 * (k : ℤ) := by omega
  unfold slice
  rw [← hn, ← sum_cubic]
  rw [show (144 : ℤ) = 12 * 12 by decide, mul_assoc, mul_sum]
  congr 1
  apply sum_congr rfl
  intro l hl
  have hl' := mem_range.mp hl
  have hlen : ((B - (k + l) + 1 : ℕ) : ℤ) = N - l := by dsimp [N]; omega
  have hi := sum_cubic (c + a * ((l : ℤ) + 2 * k)) d e 0 (B - (k + l) + 1)
  simp only [zero_mul, add_zero] at hi
  rw [hi, hlen]
  dsimp [N, C, cubicSum]
  ring
def antidifference (f : ℤ → ℤ) (n : ℤ) : ℤ :=
  n * (120 * f 0 + (n - 1) * (60 * (f 1 - f 0) +
    (n - 2) * (20 * (f 2 - 2 * f 1 + f 0) +
      (n - 3) * (5 * (f 3 - 3 * f 2 + 3 * f 1 - f 0) +
        (n - 4) * (f 4 - 4 * f 3 + 6 * f 2 - 4 * f 1 + f 0)))))
private theorem sum_slices (B c a d e : ℤ) (n : ℕ) :
    120 * (∑ k ∈ range n, slice B c a d e k) =
      antidifference (slice B c a d e) n := by
  have hstep (x : ℤ) :
      antidifference (slice B c a d e) (x + 1) =
        antidifference (slice B c a d e) x + 120 * slice B c a d e x := by
    unfold antidifference slice cubicSum
    ring
  induction n with
  | zero => simp [antidifference]
  | succ n ih => rw [Nat.cast_succ, hstep, sum_range_succ, mul_add, ih]
private theorem evaluate (B c a d e : ℕ) (hB : 2258 ≤ B) :
    17280 * (moment B c a d e : ℤ) =
      antidifference (slice B c a d e) 1130 := by
  have hs : 144 * (moment B c a d e : ℤ) = ∑ k ∈ range 1130, slice B c a d e k := by
    unfold moment
    rw [jetSum_deficit hB (fun k l r => c + a * (l + 2 * k) + d * r + e * r ^ 2)]
    simp only [Nat.cast_sum, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [mul_sum]
    exact sum_congr rfl fun k hk => sum_slice hB (mem_range.mp hk) _ _ _ _
  rw [show (17280 : ℤ) = 120 * 144 by decide, mul_assoc, hs, sum_slices]
  exact congrArg (antidifference (slice B c a d e))
    (show ((1130 : ℕ) : ℤ) = 1130 from by decide)
theorem moment_eq (B c a d e value : ℕ) (hB : 2258 ≤ B)
    (cert : antidifference (slice B c a d e) 1130 = 17280 * (value : ℤ)) :
    moment B c a d e = value := by
  have h := (evaluate B c a d e hB).trans cert
  omega
def sumJets (f : ℕ → ℕ → ℕ → ℕ) : ℕ :=
  ∑ k ∈ range 1130, ∑ j ∈ range (2259-2*k),
    ∑ i ∈ range (6790-k-j), f k j i
private theorem deficit (f : ℕ → ℕ → ℕ → ℕ) :
    sumJets f = jetSum 6789 (fun q k j => f k j (6789-q)) := by
  refine Eq.trans ?_ (jetSum_deficit (B := 6789) (by decide) f).symm
  unfold sumJets
  apply Finset.sum_congr rfl
  intro k hk
  have hk' := Finset.mem_range.mp hk
  rw [show 2259-2*k = 2258-2*k+1 by omega]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  rw [show 6790-k-j = 6789-(k+j)+1 by omega]
theorem from_moment (c a d e value : ℕ)
    (hc : antidifference (slice 6789 c a d e) 1130 = 17280 * (value : ℤ)) :
    sumJets (fun k j i => c + a*(j+2*k) + d*i + e*i^2) = value :=
  (deficit _).trans (moment_eq 6789 c a d e value (by decide) hc)
theorem const_moment (c value : ℕ)
    (hc : antidifference (slice 6789 c 0 0 0) 1130 = 17280 * (value : ℤ)) :
    sumJets (fun _ _ _ => c) = value := by
  simpa only [Nat.zero_mul, Nat.add_zero] using from_moment c 0 0 0 value hc
end CompactMoments
namespace CompactAxes
open Finset CompactMoments
theorem total_room : sumJets (fun k j i => 6789-(i+j+k)) = 20592615141425 := by
  have reflect : sumJets (fun k j i => 6789-(i+j+k)) = sumJets (fun _ _ i => i) := by
    unfold sumJets
    apply Finset.sum_congr rfl
    intro k hk
    apply Finset.sum_congr rfl
    intro j hj
    convert Finset.sum_range_reflect (fun i : ℕ => i) (6790-k-j) using 1
    apply Finset.sum_congr rfl
    intro i hi
    change 6789 - (i+j+k) = 6790 - k - j - 1 - i
    omega
  apply reflect.trans
  simpa only [Nat.zero_mul, Nat.one_mul, Nat.add_zero, Nat.zero_add] using
    from_moment 0 0 1 0 20592615141425 (by decide +kernel)
private theorem add_three (f g h : ℕ → ℕ → ℕ → ℕ)
    (value : ∀ k < 1130, ∀ j < 2259-2*k, ∀ i < 6790-k-j, f k j i + g k j i = h k j i) :
    sumJets f + sumJets g = sumJets h := by
  unfold sumJets
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i hi =>
    value k (mem_range.mp hk) j (mem_range.mp hj) i (mem_range.mp hi)
private theorem complement (k j : ℕ) (hk : k < 1130) (hj : j < 2259-2*k) :
    2258-(j+2*k)+(j+2*k)=2258 := by omega
private theorem index_add :
    sumJets (fun k j _ => 2258-(j+2*k)) + sumJets (fun k j _ => j+2*k)
      = sumJets (fun _ _ _ => 2258) :=
  add_three (fun k j _ => 2258-(j+2*k)) (fun k j _ => j+2*k) (fun _ _ _ => 2258)
    (fun k hk j hj _ _ => complement k j hk hj)
private theorem index_spent : sumJets (fun k j _ => j+2*k) = 10608399436955 := by
  simpa only [Nat.zero_mul, Nat.one_mul, Nat.add_zero, Nat.zero_add] using
    from_moment 0 1 0 0 10608399436955 (by decide +kernel)
private theorem left_of_total {a b c u v : ℕ} (h : a+b=c) (hb : b=u) (hc : c=v+u) :
    a=v := by omega
theorem index_room : sumJets (fun k j _ => 2258-(j+2*k)) = 5713623335245 :=
  left_of_total (a := sumJets (fun k j _ => 2258-(j+2*k)))
    (b := sumJets (fun k j _ => j+2*k)) (c := sumJets (fun _ _ _ => 2258))
    (u := 10608399436955) (v := 5713623335245) index_add index_spent
    (const_moment 2258 (5713623335245+10608399436955) (by decide +kernel))
theorem seed_room : sumJets (fun _ _ _ => ∑ z ∈ range 14434, (14433 - z)) =
    752945182223994900 := by
  have reflect := Finset.sum_range_reflect (fun z : ℕ => z) 14434
  change (∑ z ∈ range 14434, (14433-z)) = ∑ z ∈ range 14434, z at reflect
  have subtotal : (∑ z ∈ range 14434, (14433-z)) = 104162961 :=
    reflect.trans ((Finset.sum_range_id 14434).trans (by decide))
  exact (congrArg (fun n : ℕ => sumJets (fun _ _ _ => n)) subtotal).trans
    (const_moment 104162961 752945182223994900 (by decide +kernel))
theorem with_seed (f : ℕ → ℕ → ℕ → ℕ) :
    (∑ k ∈ range 1130, ∑ j ∈ range (2259-2*k), ∑ i ∈ range (6790-k-j),
       ∑ _z ∈ range 14434, f k j i) = 14434 * sumJets f := by
  simp only [sumJets, Finset.sum_const, Finset.card_range, Nat.nsmul_eq_mul, Finset.mul_sum]
end CompactAxes
#print axioms CompactAxes.total_room
#print axioms CompactAxes.index_room
#print axioms CompactAxes.seed_room
end Pack

section Pack
-- Layer6971HeightContact
set_option Elab.async false
section
set_option Elab.async false
set_option autoImplicit true
set_option Elab.async false
section
namespace Koala6971.HeightContact
noncomputable section
open K1 K1_13 K1_13_4_3 Low6969Fat
open Koala6992.CompactRestore5000 (Source5000)
open K1_13_4 hiding firstOrder secondOrder firstCut secondCut mixedWeight MixedOrder PairOrders CommonPair
open scoped Polynomial BigOperators
open K1_13_4_3_1 (coeff_scalar support_seed weight_shift)
open K1_13_4_3 (coeff_eq_zero_of_lowerOrder)
def weightAt (h : ℕ) (a : SeedVar →₀ ℕ) : ℕ :=
  (3*h) * a none + 48651 * a.some.degree
theorem weightAt_add (h : ℕ) (a b : SeedVar →₀ ℕ) :
    weightAt h (a+b) = weightAt h a + weightAt h b := by
  simp only [weightAt, Finsupp.add_apply, Finsupp.some_add, map_add, Nat.mul_add]
  ac_rfl
def OrderAtHeight (h : ℕ) (F : GenericRow) (z : GenericX) (y : Fin 3 → GenericX) (d : ℕ) : Prop :=
  ∀ a ∈ (K1_13_4.translate (atPoint z y) F).support, d ≤ weightAt h a
def filteredRows {Γ s} (w : I → K) (P : PoleData Γ s) (L : ResidueChart P) (h cut : ℕ) :
    Submodule Geom PhysicalRow := Submodule.span Geom
      {Q | ∃ t F a, Koala6992.CompactSource.Source27 w P L secondBox t F ∧
        t + weightAt h a ≤ cut ∧ Q = mixedHasse a F}
theorem trueCut_seed {cap : ℕ} (H : (Polynomial Geom)) (i t : ℕ) (F : PhysicalRow)
    (hH : H.natDegree ≤ cap) (hF : TrueCut H.natDegree t F) :
    TrueCut H.natDegree (t + (3*cap) * i) (clearedSeed H i F) := by
  intro b hb
  obtain ⟨u, hu⟩ := coeff_scalar F i b
  have hbefore := hF _ (support_seed hb)
  let w : SeedVar → ℕ := fun j => j.elim 0 (fun k => 131071 + H.natDegree - k.val)
  have hw (a : SeedVar →₀ ℕ) :
      a.sum (fun j e => j.elim 0 (fun k => (131071 + H.natDegree - k.val) * e)) =
        Finsupp.weight w a := by
    rw [Finsupp.weight_apply]
    congr 1
    funext j e
    cases j <;> simp [w, Nat.mul_comm]
  rw [hw, weight_shift w rfl] at hbefore
  rw [hw]
  have hcoeff : ((clearedSeed H i F).coeff b).natDegree ≤
      (H ^ (3 * i)).natDegree + (F.coeff (Finsupp.single none i + b)).natDegree := by
    simp only [clearedSeed, ← partial_eq_mixedHasse, MvPolynomial.coeff_C_mul, hu]
    exact Polynomial.natDegree_mul_le.trans
      (Nat.add_le_add_left (Polynomial.natDegree_mul_C_le _ _) _)
  have hp' : (H ^ (3 * i)).natDegree ≤ (3*cap) * i := by
    calc
      _ ≤ (3 * i) * H.natDegree := Polynomial.natDegree_pow_le
      _ ≤ (3 * i) * cap := Nat.mul_le_mul_left _ hH
      _ = (3*cap) * i := by ring
  omega
theorem seed_motion {cap : ℕ} (w : I → K) {Γ s} (P : PoleData Γ s) (L : ResidueChart P)
    (hh : P.H.natDegree ≤ cap) (box : Shape) (t : ℕ) (F : PhysicalRow)
    (hF : Source5000 w P L box t F) (i : ℕ) :
    Source5000 w P L box (t + (3*cap) * i) (clearedSeed P.H i F) := by
  obtain ⟨hcap, hcut, hcontact, hpole⟩ := hF
  refine ⟨K1_13_4_3_1.caps_seed P.H i F box hcap, ?_, K1_13_4_3_1.contact_seed P.H i w F hcontact,
    K1_13_4_3_1.pole_seed P L _ i F hpole⟩
  simpa only [Nat.add_right_comm] using trueCut_seed P.H i _ F hh hcut
theorem mixedOrder_iff_coeff {cap : ℕ} {F : GenericRow} {z : GenericX}
    {y : Fin 3 → GenericX} {d : ℕ} :
    OrderAtHeight cap F z y d ↔
      ∀ a, weightAt cap a < d → (K1_13_4.translate (atPoint z y) F).coeff a = 0 := by
  constructor
  · intro h a ha
    by_contra hz
    exact (not_le_of_gt ha) (h a (MvPolynomial.mem_support_iff.mpr hz))
  · intro h a ha
    by_contra! hlt
    exact (MvPolynomial.mem_support_iff.mp ha) (h a hlt)
theorem mixedHasse_order {cap : ℕ} (F : PhysicalRow) (a : SeedVar →₀ ℕ)
    (z : GenericX) (y : Fin 3 → GenericX) (d : ℕ)
    (hF : OrderAtHeight cap (toGeneric F) z y (d + weightAt cap a)) :
    OrderAtHeight cap (toGeneric (mixedHasse a F)) z y d := by
  apply mixedOrder_iff_coeff.mpr
  intro b hb
  have hlt : weightAt cap (a + b) < d + weightAt cap a := by rw [weightAt_add]; omega
  have hz := mixedOrder_iff_coeff.mp hF _ hlt
  rw [← partial_eq_mixedHasse, toGeneric, map_partial, translate_partial]
  exact coeff_partial_eq_zero _ _ _ hz
end
end Koala6971.HeightContact
end
end
-- Layer6971HeightFactors
section
set_option Elab.async false
set_option autoImplicit true
namespace Koala6971.HeightFactors
noncomputable section
open Koala6971.HeightContact
open K1 K1_13
open K1_13_4 hiding firstCut secondCut mixedWeight CommonPair
open scoped Polynomial BigOperators
def cutMode (i:ℕ) : ℕ := if i=4 then 35402095453002345 else if i=1 then 34455742328718336 else if i=2 then 33386560192481069 else 33040220694391744
private theorem floorMode (i:ℕ) : 33040220694391744 ≤ cutMode i := by
  unfold cutMode; split_ifs <;> decide
structure Profile where
  height : ℕ
  cut : ℕ
  rank : ℕ
  allow : ℕ
  tight : allow = 0 → (3*height)*38478796745562045 < rank
  positive : 0 < 3*height
  top : (3*height)*cutMode allow < rank
  fixB : 48651*(14434*20592615141425) < rank*61
  fixJ : 48651*(14434*5713623335245) < rank*18
  moveB : (3*height)*(14434*20592615141425) < rank*9
  moveJ : (3*height)*(14434*5713623335245) < rank*3
  moveS : (3*height)*752945182223994900 < rank*46
variable (cfg : Profile)
open K1_13_4_4_1 (Exponent polePower weight boundary below_boundary independent_generic)
open Koala6992.CompactSource (HasRank27 bank mem_bank layerSpan layerSpan_caps)
open Low6969FatFactors (seedSpace mem_seedSpace factor_pair27)
open Low6969FatSlots (topSlots capSpace27 mem_capSpace27 toGeneric_caps27)
open K1_13_4_4 (FactorsFor factorProduct mixedHasse_zero toGeneric_caps cutoff_sum_le multiples mem_multiples weighted_pow rowMap toGeneric_ne_zero mixedHasse_caps)
open K1_13_4_4_2 (line line_zero line_toGeneric transverse pow_dvd_of_coeff positive_jet_degree)
open Low6969Fat (Caps27)
open CompactQuotient (axisBox axisWeight axis_rank tightSpan smallBox smallerCaps)
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
def CompactRank {Γ s} (w : I → K) (P : PoleData Γ s) (L : ResidueChart P) (t n : ℕ) : Prop :=
  ∃ e : Fin n → PhysicalRow, LinearIndependent Geom e ∧
    ∀ i, Koala6992.CompactSource.Source27 w P L secondBox t (e i) ∧ Caps smallBox (toGeneric (e i))

theorem forgetCaps {Γ s} {w : I → K} {P : PoleData Γ s} {L : ResidueChart P} {t n : ℕ}
    (h : CompactRank w P L t n) : HasRank27 w P L secondBox t n := by
  obtain ⟨e, he, hs⟩ := h
  exact ⟨e, he, fun i => (hs i).1⟩

private def bank27 {Γ s} (w : I → K) (P : PoleData Γ s) (L : ResidueChart P) (t : ℕ) :
    Submodule Geom PhysicalRow := bank w P L t ⊓
      (seedSpace ⊓ ((K1_13_4_4.capSpace smallBox).restrictScalars Geom).comap rowMap)
private theorem mem_bank27 {Γ s} (w : I → K) (P : PoleData Γ s) (L : ResidueChart P)
    (t : ℕ) (F : PhysicalRow) : F ∈ bank27 w P L t ↔
      Koala6992.CompactSource.Source27 w P L secondBox t F ∧ Caps smallBox (toGeneric F) := by
  rw [bank27, Submodule.mem_inf, Submodule.mem_inf, mem_bank, mem_seedSpace,
    Submodule.mem_comap, Submodule.restrictScalars_mem, K1_13_4_4.mem_capSpace]
  exact and_assoc.symm
private instance finite27 {Γ s} (w : I → K) (P : PoleData Γ s) (L : ResidueChart P) (t : ℕ) :
    Module.Finite Geom (bank27 w P L t) :=
  Submodule.finiteDimensional_of_le (inf_le_left : bank27 w P L t ≤ bank w P L t)
private def bankEval27 {Γ s} (w : I → K) (P : PoleData Γ s) (L : ResidueChart P) (t : ℕ) :
    bank27 w P L t →ₗ[Geom] (K1_13_4_4_1.Exponent → Geom) :=
  (boundary P.H.natDegree t).comp (bank27 w P L t).subtype
private theorem kernel_le27 {Γ s} (w : I → K) (P : PoleData Γ s) (L : ResidueChart P) (t : ℕ) :
    Module.finrank Geom (bankEval27 w P L (t + 1)).ker ≤
      Module.finrank Geom (bank27 w P L t) := by
  let f := (bank27 w P L (t + 1)).subtype.comp (bankEval27 w P L (t + 1)).ker.subtype
  have hm (F : (bankEval27 w P L (t + 1)).ker) : f F ∈ bank27 w P L t := by
    obtain ⟨⟨⟨hc, hcut, hphys, hpole⟩, hseed⟩, hsm⟩ := (mem_bank27 w P L _ _).mp F.val.property
    have hz : boundary P.H.natDegree (t + 1) F.val.val = 0 := LinearMap.mem_ker.mp F.property
    apply (mem_bank27 w P L _ _).mpr
    refine ⟨⟨⟨hc, fun m hm => ?_, hphys, hpole⟩, hseed⟩, hsm⟩
    have h := below_boundary hcut hz m hm
    change ((F.val.val).coeff m).natDegree + weight P.H.natDegree m ≤ t + polePower * P.H.natDegree
    omega
  apply LinearMap.finrank_le_finrank_of_injective (f := f.codRestrict _ hm)
  intro F G he
  have heq := congrArg (fun Q : bank27 w P L t => Q.val) he
  exact Subtype.ext (Subtype.ext heq)
theorem telescope (w : I → K) (Γ : Finset K) (s : K → (Polynomial K)) (P : PoleData Γ s)
    (L : ResidueChart P) (hr : CompactRank w P L cfg.cut cfg.rank) :
    ∃ r : ℕ → ℕ, cfg.rank ≤ ∑ t ∈ Finset.range (cfg.cut + 1), r t ∧
      ∀ t ≤ cfg.cut, ∃ e : Fin (r t) → GenericRow,
        LinearIndependent GenericX e ∧ ∀ i, e i ∈ tightSpan w P L t := by
  classical
  let r (t : ℕ) := Module.finrank Geom (bankEval27 w P L t).range
  refine ⟨r, ?_, fun t _ => ?_⟩
  · have hzero : (bankEval27 w P L 0).ker = ⊥ := by
      apply LinearMap.ker_eq_bot'.mpr
      intro F hz
      have hsrc := ((mem_bank27 w P L _ _).mp F.property).1.1
      refine Subtype.ext (K1_13_4_4_1.endpoint Γ s P L F.val (fun m hm => ?_) hsrc.2.2.2)
      simpa only [Nat.zero_add] using below_boundary hsrc.2.1 hz m hm
    have hsum (t : ℕ) : Module.finrank Geom (bank27 w P L t) ≤
        ∑ v ∈ Finset.range (t + 1), r v := by
      induction t with
      | zero =>
        have h := LinearMap.finrank_range_add_finrank_ker
          (K := Geom) (V := bank27 w P L 0) (V₂ := Exponent → Geom) (bankEval27 w P L 0)
        rw [hzero, finrank_bot, Nat.add_zero] at h
        simpa only [Nat.zero_add, Finset.sum_range_one] using h.ge
      | succ t ih =>
        have h := LinearMap.finrank_range_add_finrank_ker
          (K := Geom) (V := bank27 w P L (t + 1)) (V₂ := Exponent → Geom) (bankEval27 w P L (t + 1))
        rw [Finset.sum_range_succ, ← h, add_comm]
        exact Nat.add_le_add (le_trans (kernel_le27 w P L t) ih) le_rfl
    obtain ⟨e, he, hmem⟩ := hr
    have hi : LinearIndependent Geom
        (fun i => (⟨e i, (mem_bank27 w P L _ _).mpr (hmem i)⟩ : bank27 w P L cfg.cut)) :=
      LinearIndependent.of_comp (bank27 w P L cfg.cut).subtype he
    exact (by simpa only [Fintype.card_fin] using hi.fintype_card_le_finrank :
      cfg.rank ≤ Module.finrank Geom (bank27 w P L cfg.cut)).trans (hsum cfg.cut)
  · let b := Module.finBasis Geom (bankEval27 w P L t).range
    choose e he using fun i : Fin (r t) => LinearMap.mem_range.mp (b i).property
    have hsrc (i : Fin (r t)) : Koala6992.CompactSource.Source27 w P L secondBox t (e i).val :=
      ((mem_bank27 w P L _ _).mp (e i).property).1
    refine ⟨fun i => toGeneric (e i).val,
      independent_generic (fun i => (e i).val) (fun i => (hsrc i).1.2.1) ?_,
      fun i => Submodule.mem_inf.mpr ⟨Submodule.subset_span ⟨(e i).val, hsrc i, rfl⟩,
        K1_13_4_4.mem_capSpace.mpr ((mem_bank27 w P L _ _).mp (e i).property).2⟩⟩
    have h : LinearIndependent Geom (fun i => (b i).val) :=
      b.linearIndependent.map' (bankEval27 w P L t).range.subtype
        (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
    have heq : (fun i => boundary P.H.natDegree t (e i).val) = fun i => (b i).val := funext he
    rwa [heq]
def reserveCost (moving : Bool) : ℕ := if moving then (3*cfg.height) else 48651
def layerPower (e t : ℕ) : ℕ := 1 + (cfg.cut - t) / e
private theorem choose_coordinate {moving : Bool} {A : Finset GenericRow}
    (hA : FactorsFor moving A) {F f : GenericRow} (hF : F ≠ 0) (hcap : Caps secondBox F)
    (hf : f ∈ A) (hd : f ∣ F) :
    ∃ i : SeedVar, (∀ n, weightAt cfg.height (Finsupp.single i n) = n * reserveCost cfg moving) ∧
      ¬ f ∣ (line i f).coeff 1 := by
  classical
  cases moving with
  | false =>
    obtain ⟨j, hj⟩ := positive_jet_degree (hA.jets f hf)
    have hjet : jetTotal f ≤ 6820 :=
      (MvPolynomial.weightedTotalDegree_le_of_dvd _ hd hF).trans hcap.1
    have hdeg : f.degreeOf (some j) ≤ jetTotal f :=
      MvPolynomial.degreeOf_le_weightedTotalDegree
        (fun i : SeedVar => i.elim 0 (fun _ => 1)) (some j) Nat.one_pos f
    refine ⟨some j, ?_, transverse hj (hdeg.trans_lt (hjet.trans_lt (by decide)))⟩
    intro n
    simp [weightAt, reserveCost, mul_comm]
  | true =>
    have hs : 0 < seedDegree f := hA.seed f hf
    have hdeg : seedDegree f ≤ 70000 := by
      simpa only [seedDegree, MvPolynomial.weightedTotalDegree_piSingle] using
        (MvPolynomial.weightedTotalDegree_le_of_dvd (Pi.single (none : SeedVar) 1) hd hF).trans
          (by simpa only [seedDegree, MvPolynomial.weightedTotalDegree_piSingle] using hcap.2.2.2)
    refine ⟨none, ?_, transverse hs (hdeg.trans_lt (by decide))⟩
    intro n
    simp [weightAt, reserveCost, mul_comm]
theorem factor_power (moving : Bool) (A : Finset GenericRow) (F : PhysicalRow) (t : ℕ)
    (hA : FactorsFor moving A) (hcap : Caps secondBox F) (ht : t ≤ cfg.cut)
    (htest : ∀ f ∈ A, ∀ a, t + weightAt cfg.height a ≤ cfg.cut → f ∣ toGeneric (mixedHasse a F)) :
    factorProduct A ^ layerPower cfg (reserveCost cfg moving) t ∣ toGeneric F := by
  classical
  by_cases hF : toGeneric F = 0
  · rw [hF]
    exact dvd_zero _
  unfold factorProduct
  rw [← Finset.prod_pow]
  apply Finset.prod_dvd_of_isRelPrime
  · intro f hf g hg hfg
    refine IsRelPrime.pow ((hA.irreducible f hf).isRelPrime_iff_not_dvd.mpr ?_)
    intro hd
    exact hA.different hf hg hfg ((hA.irreducible f hf).associated_of_dvd (hA.irreducible g hg) hd)
  · intro f hf
    have hdiv : f ∣ toGeneric F := by
      simpa [weightAt, mixedHasse_zero] using htest f hf 0 (by simpa [weightAt] using ht)
    obtain ⟨i, hi, hsep⟩ := choose_coordinate cfg hA hF (toGeneric_caps hcap) hf hdiv
    apply pow_dvd_of_coeff (line i) (line_zero i)
      (UniqueFactorizationMonoid.irreducible_iff_prime.mp (hA.irreducible f hf)) hsep
    intro a ha
    rw [line_toGeneric]
    apply htest f hf
    rw [hi]
    have ha' : a ≤ (cfg.cut - t) / reserveCost cfg moving := by
      unfold layerPower at ha
      omega
    have hm := (Nat.mul_le_mul_right (reserveCost cfg moving) ha').trans
      (Nat.div_mul_le_self (cfg.cut - t) (reserveCost cfg moving))
    omega
set_option maxRecDepth 1024
private theorem filter_tail {ι : Type*} (sites : Finset ι) (w : ι → ℕ)
    {cap d k : ℕ} (hd : 0 < d) (hk : cap/d ≤ k) :
    (sites.filter (fun x => (k+1)*d + w x ≤ cap)).card = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have fit := (Finset.mem_filter.mp hx).2
  have hlt : cap/d < k+1 := by omega
  have above : cap < (k+1)*d := (Nat.div_lt_iff_lt_mul hd).mp hlt
  omega
theorem axis_resource {Γ s} {w : I → K} {P : PoleData Γ s} {L : ResidueChart P}
    {e : ℕ} (he : 0 < e) {r : ℕ → ℕ} {D : GenericRow} (hD : D ≠ 0)
    (hr : cfg.rank ≤ ∑ t ∈ Finset.range (cfg.cut + 1), r t)
    (hb : ∀ t ≤ cfg.cut, ∃ u : Fin (r t) → GenericRow, LinearIndependent GenericX u ∧
      ∀ i, u i ∈ tightSpan w P L t)
    (hdvd : ∀ t ≤ cfg.cut, layerSpan w P L t ≤ multiples (D ^ layerPower cfg e t))
    (v : SeedVar → ℕ) (V : ℕ)
    (hcap : ∀ R : GenericRow, smallerCaps R → R.weightedTotalDegree v ≤ V) :
    cfg.rank * D.weightedTotalDegree v ≤ e * ∑ x ∈ axisBox, (V - axisWeight v x) := by
  classical
  let d := D.weightedTotalDegree v
  change cfg.rank * d ≤ _
  by_cases hdZero : d = 0
  · simp [hdZero]
  have positive : 0 < d := Nat.pos_of_ne_zero hdZero
  let q (k : ℕ) := (axisBox.filter (fun x => (k+1)*d + axisWeight v x ≤ V)).card
  have qtail (k : ℕ) (hk : V/d ≤ k) : q k = 0 :=
    filter_tail axisBox (axisWeight v) positive hk
  have fits : cfg.rank ≤ e * ∑ k ∈ Finset.range (V/d), q k := by
    apply hr.trans
    apply cutoff_sum_le (W := cfg.cut) (n := V/d) he r q _ qtail
    intro t ht
    simpa only [q, d, layerPower, Nat.add_comm 1] using
      axis_rank hD (hb t ht) (hdvd t ht) v V hcap
  exact R6970LayerMass.degree_budget axisBox (axisWeight v) V d (V/d) e cfg.rank fits
private theorem mixedHasse_seed27 (a : SeedVar →₀ ℕ) (F : PhysicalRow)
    (hs : seedDegree F ≤ 14433) : seedDegree (mixedHasse a F) ≤ 14433 := by
  classical
  simpa only [seedDegree, MvPolynomial.weightedTotalDegree_piSingle] using
    (K1_13_4_4.mixedHasse_weightedDegree_le (Pi.single (none : SeedVar) 1) a F).trans
      (by simpa only [seedDegree, MvPolynomial.weightedTotalDegree_piSingle] using hs)
private theorem has_nonzero_necessary {Γ s} {w : I → K} {P : PoleData Γ s}
    {L : ResidueChart P} (hr : HasRank27 w P L secondBox cfg.cut cfg.rank) :
    ∃ G : filteredRows w P L cfg.height cfg.cut, G ≠ 0 := by
  obtain ⟨e, he, hs⟩ := hr
  let i : Fin cfg.rank := ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) cfg.top⟩
  have hmem : e i ∈ filteredRows w P L cfg.height cfg.cut := by
    apply Submodule.subset_span
    exact ⟨cfg.cut, e i, 0, hs i, by simp [weightAt], (mixedHasse_zero _).symm⟩
  refine ⟨⟨e i, hmem⟩, fun h => he.ne_zero i ?_⟩
  exact congrArg (fun Q : filteredRows w P L cfg.height cfg.cut => Q.val) h
private theorem necessary_caps {Γ s} {w : I → K} {P : PoleData Γ s}
    {L : ResidueChart P} {Q : PhysicalRow} (hQ : Q ∈ filteredRows w P L cfg.height cfg.cut) :
    Caps27 secondBox (toGeneric Q) := by
  have hle : filteredRows w P L cfg.height cfg.cut ≤ ((capSpace27 secondBox).restrictScalars Geom).comap rowMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨t, F, a, hF, _, rfl⟩
    exact mem_capSpace27.mpr (toGeneric_caps27 ⟨mixedHasse_caps a F hF.1.1, mixedHasse_seed27 a F hF.2⟩)
  exact mem_capSpace27.mp (hle hQ)
private theorem select_row {Γ s} {w : I → K} {P : PoleData Γ s} {L : ResidueChart P}
    {F : PhysicalRow} (hF : F ≠ 0) (hr : HasRank27 w P L secondBox cfg.cut cfg.rank) :
    ∃ G, G ∈ filteredRows w P L cfg.height cfg.cut ∧ G ≠ 0 ∧
      ∀ f : GenericRow, Irreducible f → f ∣ toGeneric F → f ∣ toGeneric G →
        ∀ Q ∈ filteredRows w P L cfg.height cfg.cut, f ∣ toGeneric Q := by
  classical
  let N := filteredRows w P L cfg.height cfg.cut
  let _ : StrongNormalizationMonoid GenericRow :=
    UniqueFactorizationMonoid.strongNormalizationMonoid
  let bad := (UniqueFactorizationMonoid.normalizedFactors (toGeneric F)).toFinset.filter
    (fun f => ∃ Q ∈ N, ¬ f ∣ toGeneric Q)
  let sub : Option ↥bad → Submodule Geom N
    | none => ⊥
    | some f => ((multiples f.val).restrictScalars Geom).comap (rowMap.comp N.subtype)
  have hproper (i : Option ↥bad) : sub i ≠ ⊤ := by
    cases i with
    | none =>
      obtain ⟨Q, hQ⟩ := has_nonzero_necessary cfg hr
      intro h
      have hm : Q ∈ sub none := h ▸ Submodule.mem_top
      exact hQ ((Submodule.mem_bot Geom).mp hm)
    | some f =>
      obtain ⟨Q, hQ, hnd⟩ := (Finset.mem_filter.mp f.property).2
      intro h
      have hm : (⟨Q, hQ⟩ : N) ∈ sub (some f) := h ▸ Submodule.mem_top
      exact hnd (mem_multiples.mp hm)
  obtain ⟨G, hG⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (ι := Option ↥bad) (K := Geom) (M := N) sub hproper
  refine ⟨G.val, G.property, ?_, fun f hf hdf hdg Q hQ => ?_⟩
  · intro h
    exact hG none ((Submodule.mem_bot Geom).mpr (Subtype.ext h))
  · by_contra hn
    obtain ⟨p, hp, hassoc⟩ :=
      UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd (toGeneric_ne_zero hF) hf hdf
    have hp' : p ∈ bad := Finset.mem_filter.mpr
      ⟨Multiset.mem_toFinset.mpr hp, Q, hQ, fun h => hn (hassoc.dvd_iff_dvd_left.mpr h)⟩
    exact hG (some ⟨p, hp'⟩) (mem_multiples.mpr (hassoc.dvd_iff_dvd_left.mp hdg))
private theorem layer_divides {Γ s} {w : I → K} {P : PoleData Γ s}
    {L : ResidueChart P} {moving : Bool} {A : Finset GenericRow} (hA : FactorsFor moving A)
    (hcommon : ∀ f ∈ A, ∀ Q ∈ filteredRows w P L cfg.height cfg.cut, f ∣ toGeneric Q)
    {t : ℕ} (ht : t ≤ cfg.cut) :
    layerSpan w P L t ≤ multiples (factorProduct A ^ layerPower cfg (reserveCost cfg moving) t) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨F, hF, rfl⟩
  apply mem_multiples.mpr (factor_power cfg moving A F t hA hF.1.1 ht ?_)
  intro f hf a ha
  exact hcommon f hf _ (Submodule.subset_span ⟨t, F, a, hF, ha, rfl⟩)
private theorem product_ne_zero {moving : Bool} {A : Finset GenericRow} (hA : FactorsFor moving A) :
    factorProduct A ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun f hf => (hA.irreducible f hf).ne_zero
open CompactQuotient (jointSlots joint_rank top_axes)

def mixedCost (b j u n : ℕ) :=
  jointSlots (n*j/2) (min 4531 (n*b)) (n*u)

private theorem mixed_bound {Γ s} {w : I → K} {P : PoleData Γ s}
    {L : ResidueChart P} {r : ℕ → ℕ} {D : GenericRow} (hD : D ≠ 0)
    (hr : cfg.rank ≤ ∑ t ∈ Finset.range (cfg.cut + 1), r t)
    (hb : ∀ t ≤ cfg.cut, ∃ v : Fin (r t) → GenericRow,
      LinearIndependent GenericX v ∧ ∀ i, v i ∈ tightSpan w P L t)
    (hdvd : ∀ t ≤ cfg.cut, layerSpan w P L t ≤ multiples (D ^ layerPower cfg (3*cfg.height) t))
    (b j u : ℕ) (hp : 0 < u)
    (hB : 2*b+j ≤ 2*jetTotal D) (hJ : j ≤ jetIndex D) (hU : u ≤ seedDegree D) :
    cutMode cfg.allow < ∑ k ∈ Finset.range ((if j = 2 then 1129 else 14433/u)), mixedCost b j u (1+k) := by
  have cmp (t : ℕ) (ht : t ≤ cfg.cut) :
      r t ≤ mixedCost b j u (1 + (cfg.cut-t)/(3*cfg.height)) := by
    let n := layerPower cfg (3*cfg.height) t
    change r t ≤ jointSlots (n*j/2) (min 4531 (n*b)) (n*u)
    refine joint_rank (n := n) hD (hb t ht) (hdvd t ht) ?_ ?_ (Nat.mul_le_mul_left n hU) (min_le_left _ _)
    · have hbn := Nat.mul_le_mul_left n hB
      have hh : 2*(n*b) + n*j ≤ 2*(n*jetTotal D) := by
        simpa only [Nat.mul_add, Nat.mul_left_comm n 2] using hbn
      dsimp only [n] at *
      omega
    · have hh := Nat.mul_le_mul_left n hJ
      dsimp only [n] at *
      omega
  have ht (k : ℕ) (hk : (if j = 2 then 1129 else 14433/u) ≤ k) : mixedCost b j u (1+k) = 0 := by
    by_cases hj : j = 2
    · simp [hj] at hk
      simp [mixedCost,jointSlots,hj,show 1130-(1+k) = 0 by omega]
    simp [hj] at hk
    have H := (Nat.div_lt_iff_lt_mul hp).mp (show 14433/u < 1+k by omega)
    simp [mixedCost, jointSlots, show 14434-(1+k)*u = 0 by omega]
  have fit := cutoff_sum_le (W := cfg.cut) (n := (if j = 2 then 1129 else 14433/u)) cfg.positive
    r (fun k => mixedCost b j u (1+k)) cmp ht
  exact Nat.lt_of_mul_lt_mul_left (cfg.top.trans_le (hr.trans fit))


set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
private theorem topSum :
    (∑ k ∈ Finset.range 1129, mixedCost 0 2 1 (1+k)) ≤ 38478796745562045 := by
  rw [← Contact83TaperBudget.sumRange_eq]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
private theorem test_4_0 :
    (∑ k ∈ Finset.range (14433/35), mixedCost 4 0 35 (1+k)) ≤ 33040220694391744 := by
  rw [← Contact83TaperBudget.sumRange_eq]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
private theorem test_5_0 :
    (∑ k ∈ Finset.range (14433/28), mixedCost 5 0 28 (1+k)) ≤ 33040220694391744 := by
  rw [← Contact83TaperBudget.sumRange_eq]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
private theorem test_6_0 :
    (∑ k ∈ Finset.range (14433/23), mixedCost 6 0 23 (1+k)) ≤ 33040220694391744 := by
  rw [← Contact83TaperBudget.sumRange_eq]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
private theorem test_7_0 :
    (∑ k ∈ Finset.range (14433/20), mixedCost 7 0 20 (1+k)) ≤ 33040220694391744 := by
  rw [← Contact83TaperBudget.sumRange_eq]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
private theorem test_8_0 :
    (∑ k ∈ Finset.range (14433/18), mixedCost 8 0 18 (1+k)) ≤ 33040220694391744 := by
  rw [← Contact83TaperBudget.sumRange_eq]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
private theorem test_0_1 :
    (∑ k ∈ Finset.range (14433/30), mixedCost 0 1 30 (1+k)) ≤ 33040220694391744 := by
  rw [← Contact83TaperBudget.sumRange_eq]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
private theorem test_0_2 :
    (∑ k ∈ Finset.range 1129, mixedCost 0 2 18 (1+k)) ≤ 33040220694391744 := by
  rw [← Contact83TaperBudget.sumRange_eq]
  decide +kernel


set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
private theorem top_0_5 :
    (∑ k ∈ Finset.range 1129, mixedCost 0 2 5 (1+k)) ≤ 35402095453002345 := by
  rw [← Contact83TaperBudget.sumRange_eq]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
private theorem top_0_7 :
    (∑ k ∈ Finset.range 1129, mixedCost 0 2 7 (1+k)) ≤ 33863744806722495 := by
  rw [← Contact83TaperBudget.sumRange_eq]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
private theorem top_0_8 :
    (∑ k ∈ Finset.range 1129, mixedCost 0 2 8 (1+k)) ≤ 33094569483582570 := by
  rw [← Contact83TaperBudget.sumRange_eq]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
private theorem top_0_9 :
    (∑ k ∈ Finset.range 1129, mixedCost 0 2 9 (1+k)) ≤ 32325394160442645 := by
  rw [← Contact83TaperBudget.sumRange_eq]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
private theorem top_1_3 :
    (∑ k ∈ Finset.range 1129, mixedCost 1 2 3 (1+k)) ≤ 35163503145881632 := by
  rw [← Contact83TaperBudget.sumRange_eq]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
private theorem top_1_4 :
    (∑ k ∈ Finset.range 1129, mixedCost 1 2 4 (1+k)) ≤ 34455742328718336 := by
  rw [← Contact83TaperBudget.sumRange_eq]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
private theorem top_1_5 :
    (∑ k ∈ Finset.range 1129, mixedCost 1 2 5 (1+k)) ≤ 33747981511555040 := by
  rw [← Contact83TaperBudget.sumRange_eq]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
private theorem top_1_6 :
    (∑ k ∈ Finset.range 1129, mixedCost 1 2 6 (1+k)) ≤ 33040220694391744 := by
  rw [← Contact83TaperBudget.sumRange_eq]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
private theorem top_2_2 :
    (∑ k ∈ Finset.range 1129, mixedCost 2 2 2 (1+k)) ≤ 34032906503667736 := by
  rw [← Contact83TaperBudget.sumRange_eq]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
private theorem top_2_3 :
    (∑ k ∈ Finset.range 1129, mixedCost 2 2 3 (1+k)) ≤ 33386560192481069 := by
  rw [← Contact83TaperBudget.sumRange_eq]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
private theorem top_2_4 :
    (∑ k ∈ Finset.range 1129, mixedCost 2 2 4 (1+k)) ≤ 32740213881294402 := by
  rw [← Contact83TaperBudget.sumRange_eq]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
private theorem top_3_1 :
    (∑ k ∈ Finset.range 1129, mixedCost 3 2 1 (1+k)) ≤ 32779480849500582 := by
  rw [← Contact83TaperBudget.sumRange_eq]
  decide +kernel

private theorem mixed_exclusion (strict : cfg.allow = 0) {Γ s} {w : I → K} {P : PoleData Γ s}
    {L : ResidueChart P} {r : ℕ → ℕ} {A : Finset GenericRow} (hA : FactorsFor true A)
    (hr : cfg.rank ≤ ∑ t ∈ Finset.range (cfg.cut + 1), r t)
    (hb : ∀ t ≤ cfg.cut, ∃ v : Fin (r t) → GenericRow,
      LinearIndependent GenericX v ∧ ∀ i, v i ∈ tightSpan w P L t)
    (hdvd : ∀ t ≤ cfg.cut,
      layerSpan w P L t ≤ multiples (factorProduct A ^ layerPower cfg (3*cfg.height) t)) :
    ∀ f ∈ A, f.degreeOf (some 2) = 0 := by
  classical
  let v : SeedVar → ℕ := Pi.single (some 2) 1
  have hzero : (factorProduct A).weightedTotalDegree v = 0 := by
    by_contra hn
    have hp : 0 < seedDegree (factorProduct A) := by
      obtain ⟨f,hf⟩ : A.Nonempty := by
        by_contra hem
        rw [Finset.not_nonempty_iff_eq_empty.mp hem] at hn
        simp [factorProduct, MvPolynomial.weightedTotalDegree] at hn
      have hfd : f ∣ factorProduct A := Finset.dvd_prod_of_mem id hf
      have hh : 0 < seedDegree f := hA.seed f hf
      exact hh.trans_le (by simpa only [seedDegree, MvPolynomial.weightedTotalDegree_piSingle]
        using MvPolynomial.weightedTotalDegree_le_of_dvd (Pi.single (none : SeedVar) 1) hfd (product_ne_zero hA))
    obtain ⟨ht,hj⟩ := top_axes (product_ne_zero hA)
      (by simpa only [v, MvPolynomial.weightedTotalDegree_piSingle] using Nat.pos_of_ne_zero hn)
    have cmp (t : ℕ) (he : t ≤ cfg.cut) :
        r t ≤ mixedCost 0 2 1 (1 + (cfg.cut-t)/(3*cfg.height)) := by
      let n := layerPower cfg (3*cfg.height) t
      change r t ≤ jointSlots (n * 2 / 2) (min 4531 (n * 0)) (n * 1)
      refine joint_rank (n := n) (product_ne_zero hA) (hb t he) (hdvd t he) ?_ ?_
        (Nat.mul_le_mul_left n hp) (min_le_left _ _)
      · have := Nat.mul_le_mul_left n ht
        dsimp only [n] at *
        omega
      · have := Nat.mul_le_mul_left n hj
        dsimp only [n] at *
        omega
    have fit := cutoff_sum_le (W := cfg.cut) (n := 1129) cfg.positive
      r (fun k => mixedCost 0 2 1 (1+k)) cmp (fun k hk => by
        simp [mixedCost,jointSlots,show 1130 - (1+k) = 0 by omega])
    exact (not_le_of_gt (cfg.tight strict)) (hr.trans (fit.trans (Nat.mul_le_mul_left _ topSum)))
  intro f hf
  have hfd : f ∣ factorProduct A := Finset.dvd_prod_of_mem id hf
  have h := (MvPolynomial.weightedTotalDegree_le_of_dvd v hfd (product_ne_zero hA)).trans_eq hzero
  simpa only [v, MvPolynomial.weightedTotalDegree_piSingle, Nat.le_zero] using h

private theorem product_bounds {Γ s} {w : I → K} {P : PoleData Γ s}
    {L : ResidueChart P} {r : ℕ → ℕ} {A : Finset GenericRow} (hA : FactorsFor true A)
    (hr : cfg.rank ≤ ∑ t ∈ Finset.range (cfg.cut + 1), r t)
    (hb : ∀ t ≤ cfg.cut, ∃ v : Fin (r t) → GenericRow,
      LinearIndependent GenericX v ∧ ∀ i, v i ∈ tightSpan w P L t)
    (hdvd : ∀ t ≤ cfg.cut,
      layerSpan w P L t ≤ multiples (factorProduct A ^ layerPower cfg (3*cfg.height) t))
    (ht : jetTotal (factorProduct A) < 9) (hj : jetIndex (factorProduct A) < 3)
    (hs : seedDegree (factorProduct A) < 46) :
    jetTotal (factorProduct A) * seedDegree (factorProduct A) ≤ 136 ∧
    (2 * jetIndex (factorProduct A) + 1) * seedDegree (factorProduct A) ≤ 87 := by
  classical
  let D := factorProduct A
  have hm := mixed_bound cfg (product_ne_zero hA) hr hb hdvd
  have pos (hu : 0 < seedDegree D) : 1 ≤ jetTotal D := by
    obtain ⟨f,hf⟩ : A.Nonempty := by
      by_contra hem
      rw [show D = (1:GenericRow) by simp [D,factorProduct,Finset.not_nonempty_iff_eq_empty.mp hem]] at hu
      simp [seedDegree] at hu
    have hfd : f ∣ D := Finset.dvd_prod_of_mem id hf
    exact (hA.jets f hf).trans_le (MvPolynomial.weightedTotalDegree_le_of_dvd _ hfd (product_ne_zero hA))
  change jetTotal D * seedDegree D ≤ 136 ∧ (2 * jetIndex D + 1) * seedDegree D ≤ 87
  change jetTotal D < 9 at ht
  change jetIndex D < 3 at hj
  change seedDegree D < 46 at hs
  constructor
  · interval_cases h : jetTotal D
    all_goals first | omega | by_contra! hbad
    · exact (not_lt_of_ge (test_4_0.trans (floorMode _))) (hm 4 0 35 (by decide)
        (by decide) (by omega)
        (by change 35 ≤ seedDegree D; omega))
    · exact (not_lt_of_ge (test_5_0.trans (floorMode _))) (hm 5 0 28 (by decide)
        (by decide) (by omega)
        (by change 28 ≤ seedDegree D; omega))
    · exact (not_lt_of_ge (test_6_0.trans (floorMode _))) (hm 6 0 23 (by decide)
        (by decide) (by omega)
        (by change 23 ≤ seedDegree D; omega))
    · exact (not_lt_of_ge (test_7_0.trans (floorMode _))) (hm 7 0 20 (by decide)
        (by decide) (by omega)
        (by change 20 ≤ seedDegree D; omega))
    · exact (not_lt_of_ge (test_8_0.trans (floorMode _))) (hm 8 0 18 (by decide)
        (by decide) (by omega)
        (by change 18 ≤ seedDegree D; omega))
  · interval_cases h : jetIndex D
    all_goals first | omega | by_contra! hbad
    · have hpos := pos (by omega)
      exact (not_lt_of_ge (test_0_1.trans (floorMode _))) (hm 0 1 30 (by decide)
        (by change 2*0+1 ≤ 2*jetTotal D; omega)
        (by decide)
        (by change 30 ≤ seedDegree D; omega))
    · have hpos := pos (by omega)
      exact (not_lt_of_ge (test_0_2.trans (floorMode _))) (hm 0 2 18 (by decide)
        (by change 2*0+2 ≤ 2*jetTotal D; omega)
        (by decide)
        (by change 18 ≤ seedDegree D; omega))
private theorem total_room :
    (∑ x ∈ CompactQuotient.axisBox,
      (6789 - CompactQuotient.axisWeight CompactQuotient.totalAxis x)) =
      14434 * 20592615141425 := by
  rw [CompactQuotient.sum_axisBox]
  simp only [CompactQuotient.total_axisWeight, CompactAxes.with_seed,
    CompactAxes.total_room]
private theorem index_room :
    (∑ x ∈ CompactQuotient.axisBox,
      (2258 - CompactQuotient.axisWeight CompactQuotient.indexAxis x)) =
      14434 * 5713623335245 := by
  rw [CompactQuotient.sum_axisBox]
  simp only [CompactQuotient.index_axisWeight, CompactAxes.with_seed,
    CompactAxes.index_room]
private theorem seed_room :
    (∑ x ∈ CompactQuotient.axisBox,
      (14433 - CompactQuotient.axisWeight CompactQuotient.seedAxis x)) =
      752945182223994900 := by
  rw [CompactQuotient.sum_axisBox]
  simpa only [CompactQuotient.seed_axisWeight, CompactMoments.sumJets]
    using CompactAxes.seed_room
theorem select (w : I → K) (Γ : Finset K) (s : K → Polynomial K)
    (P : PoleData Γ s) (L : ResidueChart P) (F : PhysicalRow) (hF : F ≠ 0)
    (hFCaps : Caps27 firstBox F) (hRank : CompactRank w P L cfg.cut cfg.rank) :
    ∃ G, G ∈ filteredRows w P L cfg.height cfg.cut ∧ Nonempty (Low6969Fat.CommonPair (toGeneric F) (toGeneric G) cfg.allow) := by
  classical
  obtain ⟨r, hr, hb⟩ := telescope cfg w Γ s P L hRank
  obtain ⟨G, hG, hGne, hchoose⟩ := select_row cfg hF (forgetCaps hRank)
  have hdiv (moving : Bool) (A : Finset GenericRow) (hA : FactorsFor moving A)
      (hcomm : ∀ f ∈ A, f ∣ toGeneric F ∧ f ∣ toGeneric G) :
      ∀ t ≤ cfg.cut, layerSpan w P L t ≤
        multiples (factorProduct A ^ layerPower cfg (reserveCost cfg moving) t) :=
    fun _ ht => layer_divides cfg hA
      (fun f hf => hchoose f (hA.irreducible f hf) (hcomm f hf).1 (hcomm f hf).2) ht
  have hbound (moving : Bool) (A : Finset GenericRow) (hA : FactorsFor moving A)
      (hcomm : ∀ f ∈ A, f ∣ toGeneric F ∧ f ∣ toGeneric G)
      (v : SeedVar → ℕ) (V : ℕ)
      (hc : ∀ R : GenericRow, smallerCaps R → R.weightedTotalDegree v ≤ V) :
      cfg.rank * (factorProduct A).weightedTotalDegree v ≤
        reserveCost cfg moving * ∑ x ∈ CompactQuotient.axisBox,
          (V - CompactQuotient.axisWeight v x) :=
    axis_resource cfg (by cases moving; exact (by decide : 0 < 48651); exact cfg.positive) (product_ne_zero hA) hr hb
      (hdiv moving A hA hcomm) v V hc
  have hbcap (R : GenericRow) (h : smallerCaps R) :
      R.weightedTotalDegree CompactQuotient.totalAxis ≤ 6789 := h.1.1
  have hjcap (R : GenericRow) (h : smallerCaps R) :
      R.weightedTotalDegree CompactQuotient.indexAxis ≤ 2258 := h.1.2.1
  have hscap (R : GenericRow) (h : smallerCaps R) :
      R.weightedTotalDegree CompactQuotient.seedAxis ≤ 14433 := by
    rw [CompactQuotient.seedAxis, MvPolynomial.weightedTotalDegree_piSingle]
    exact h.2
  refine ⟨G, hG, factor_pair27 cfg.allow _ _ (toGeneric_ne_zero hF) (toGeneric_ne_zero hGne)
    (toGeneric_caps27 hFCaps) (necessary_caps cfg hG) ?_ ?_⟩
  · intro A hA hcomm
    have hbt := hbound false A hA hcomm _ _ hbcap
    have hji := hbound false A hA hcomm _ _ hjcap
    rw [total_room] at hbt
    rw [index_room] at hji
    change cfg.rank * jetTotal (factorProduct A) ≤ 48651 * (14434 * 20592615141425) at hbt
    change cfg.rank * jetIndex (factorProduct A) ≤ 48651 * (14434 * 5713623335245) at hji
    have ht := Nat.lt_of_mul_lt_mul_left (hbt.trans_lt cfg.fixB)
    have hj := Nat.lt_of_mul_lt_mul_left (hji.trans_lt cfg.fixJ)
    exact ⟨by omega, by omega⟩
  · intro A hA hcomm
    have hbt := hbound true A hA hcomm _ _ hbcap
    have hji := hbound true A hA hcomm _ _ hjcap
    have hse := hbound true A hA hcomm _ _ hscap
    rw [total_room] at hbt
    rw [index_room] at hji
    rw [seed_room, CompactQuotient.seedAxis, MvPolynomial.weightedTotalDegree_piSingle] at hse
    change cfg.rank * jetTotal (factorProduct A) ≤ (3*cfg.height) * (14434 * 20592615141425) at hbt
    change cfg.rank * jetIndex (factorProduct A) ≤ (3*cfg.height) * (14434 * 5713623335245) at hji
    change cfg.rank * seedDegree (factorProduct A) ≤ (3*cfg.height) * 752945182223994900 at hse
    have ht := Nat.lt_of_mul_lt_mul_left (hbt.trans_lt cfg.moveB)
    have hj := Nat.lt_of_mul_lt_mul_left (hji.trans_lt cfg.moveJ)
    have hs := Nat.lt_of_mul_lt_mul_left (hse.trans_lt cfg.moveS)
    obtain ⟨hbt',hji'⟩ := product_bounds cfg hA hr hb (hdiv true A hA hcomm) ht hj hs
    refine ⟨by omega,by omega,by omega,hbt',hji',?_⟩
    by_cases hmode : cfg.allow = 0
    · exact Or.inl (mixed_exclusion cfg hmode hA hr hb (hdiv true A hA hcomm))
    by_cases hlow : ∀ f ∈ A, f.degreeOf (some 2) = 0
    · exact Or.inl hlow
    push Not at hlow
    obtain ⟨f,hf,hpos⟩ := hlow
    let prodD := factorProduct A
    have hZ : prodD ≠ 0 := product_ne_zero hA
    have hfd : f ∣ prodD := Finset.dvd_prod_of_mem id hf
    have ddeg (i:SeedVar) : f.degreeOf i ≤ prodD.degreeOf i := by
      simpa only [MvPolynomial.weightedTotalDegree_piSingle] using
        (MvPolynomial.weightedTotalDegree_le_of_dvd (Pi.single i 1) hfd hZ)
    have hx : 0 < prodD.degreeOf (some 2) := (Nat.pos_of_ne_zero hpos).trans_le (ddeg _)
    obtain ⟨zt,zj⟩ := top_axes hZ hx
    have zp : 0 < seedDegree prodD := (show 0 < seedDegree f from hA.seed f hf).trans_le (ddeg _)
    have cmp := mixed_bound cfg hZ hr hb (hdiv true A hA hcomm)
    have stop (b u : ℕ) (hp:0<u)
        (ch : (∑ k ∈ Finset.range 1129,mixedCost b 2 u (1+k)) ≤ cutMode cfg.allow)
        (h: b+1 ≤ jetTotal prodD) : seedDegree prodD < u := by
      by_contra! hbad
      exact (not_lt_of_ge ch) (cmp b 2 u hp (by omega) zj hbad)
    refine Or.inr ⟨by omega,?_⟩
    change jetTotal prodD ≤ 3 ∧ seedDegree prodD ≤ 8 ∧
      (jetTotal prodD * seedDegree prodD ≤ Low6969Fat.topPay cfg.allow ∨
      (cfg.allow=2 ∧ jetTotal prodD=2 ∧ seedDegree prodD=5))
    have le : jetTotal prodD ≤ 3 := by
      by_contra! h
      exact (not_lt_of_ge zp) (stop 3 1 (by decide)
        (top_3_1.trans ((by decide : _ ≤ 33040220694391744).trans (floorMode _))) h)
    refine ⟨le,?_⟩
    unfold Low6969Fat.topPay
    split_ifs
    · have eq : cutMode cfg.allow = 35402095453002345 := by simp only [cutMode];split_ifs <;> first | rfl | omega
      have h0 := stop 0 5 (by decide) (by rw [eq]; exact top_0_5.trans (by decide))
      have h1 := stop 1 3 (by decide) (by rw [eq]; exact top_1_3.trans (by decide))
      have h2 := stop 2 2 (by decide) (by rw [eq]; exact top_2_2.trans (by decide))
      interval_cases h : jetTotal prodD <;> simp only [h,Nat.zero_mul,one_mul] at * <;> omega
    · have eq : cutMode cfg.allow = 34455742328718336 := by simp only [cutMode];split_ifs <;> first | rfl | omega
      have h0 := stop 0 7 (by decide) (by rw [eq]; exact top_0_7.trans (by decide))
      have h1 := stop 1 4 (by decide) (by rw [eq]; exact top_1_4.trans (by decide))
      have h2 := stop 2 2 (by decide) (by rw [eq]; exact top_2_2.trans (by decide))
      interval_cases h : jetTotal prodD <;> simp only [h,Nat.zero_mul,one_mul] at * <;> omega
    · have eq : cutMode cfg.allow = 33386560192481069 := by simp only [cutMode];split_ifs <;> first | rfl | omega
      have h0 := stop 0 9 (by decide) (by rw [eq]; exact top_0_9.trans (by decide))
      have h1 := stop 1 6 (by decide) (by rw [eq]; exact top_1_6.trans (by decide))
      have h2 := stop 2 3 (by decide) (by rw [eq]; exact top_2_3.trans (by decide))
      have hmode2 : cfg.allow = 2 := by omega
      refine ⟨by omega,?_⟩
      by_cases hjt : jetTotal prodD ≤ 1
      · exact Or.inl ((Nat.mul_le_mul hjt (show seedDegree prodD ≤ 8 by omega)).trans (by decide))
      by_cases hjt' : jetTotal prodD = 2
      · have hb := h1 (by omega)
        by_cases hd' : seedDegree prodD = 5
        · exact Or.inr ⟨hmode2,hjt',hd'⟩
        · exact Or.inl ((Nat.mul_le_mul (Nat.le_of_eq hjt') (show seedDegree prodD ≤ 4 by omega)).trans (by decide))
      have hb := h2 (by omega)
      exact Or.inl ((Nat.mul_le_mul le (show seedDegree prodD ≤ 2 by omega)).trans (by decide))
    · have eq : cutMode cfg.allow = 33040220694391744 := by simp only [cutMode];split_ifs <;> first | rfl | omega
      have h0 := stop 0 9 (by decide) (by rw [eq]; exact top_0_9.trans (by decide))
      have h1 := stop 1 6 (by decide) (by rw [eq]; exact top_1_6.trans (by decide))
      have h2 := stop 2 4 (by decide) (by rw [eq]; exact top_2_4.trans (by decide))
      interval_cases h : jetTotal prodD <;> simp only [h,Nat.zero_mul,one_mul] at * <;> omega
end
end Koala6971.HeightFactors
end

#print axioms Koala6971.HeightFactors.select
end Pack

section Pack
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 30000
namespace CompactLoss
open Finset
open scoped BigOperators

def radial (q : ℕ) := 2258 - (10480-q)/2

private theorem tri (r x a : ℕ) :
    6 * (∑ t ∈ range r, (t+1)*(x+a*t)) =
      r*(r+1)*(3*x+2*a*(r-1)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ, Nat.mul_add, ih]
    cases r <;> simp only [Nat.succ_sub_one, Nat.succ_eq_add_one, Nat.zero_sub] <;> ring

private abbrev Pair := Σ _ : ℕ, ℕ
private def erased (q : ℕ) : Finset Pair :=
  ((range (min q 1129+1)).sigma fun k =>
    range (min (q-k) (2258-2*k)+1)).filter fun p => 10480 < q+2*(p.1+p.2)
private def diagonal (r : ℕ) : Finset Pair :=
  (range r).sigma fun t => range (t+1)

def term (B c a d q k l : ℕ) := c + a*(l+2*k) + d*(B-q)
def loss (B c a d q : ℕ) :=
  let r := radial q
  r*(r+1)*(3*(c+a*(2259-r)+d*(B-q))+2*a*(r-1))

theorem row (B c a d q : ℕ) (hq : q ≤ 6789) :
    6*(∑ k ∈ range (min q 1129+1),
      ∑ l ∈ range (min (q-k) (2258-2*k)+1),
      if 10480 < q+2*(k+l) then term B c a d q k l else 0) = loss B c a d q := by
  let r := radial q
  have hr : r = 2258 - (10480-q)/2 := rfl
  have hz : r ≤ 413 := by omega
  have he : (∑ x ∈ erased q, term B c a d q x.1 x.2) =
      ∑ y ∈ diagonal r, (c+a*(2259-r)+d*(B-q)+a*y.1) := by
    refine sum_nbij' (fun x : Pair => ⟨x.2+2*x.1-(2259-r),x.1⟩)
      (fun y : Pair => ⟨y.2,2259-r+y.1-2*y.2⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨k,l⟩ hx
      simp only [erased, diagonal, mem_filter, mem_sigma, mem_range] at *
      omega
    · rintro ⟨t,k⟩ hy
      simp only [erased, diagonal, mem_filter, mem_sigma, mem_range] at *
      omega
    · rintro ⟨k,l⟩ hx
      simp only [erased, mem_filter, mem_sigma, mem_range] at hx
      have h : 2259-r+(l+2*k-(2259-r))-2*k=l := by omega
      exact congrArg (fun j => (⟨k,j⟩ : Pair)) h
    · rintro ⟨t,k⟩ hy
      simp only [diagonal, mem_sigma, mem_range] at hy
      have h : 2259-r+t-2*k+2*k-(2259-r)=t := by omega
      exact congrArg (fun j => (⟨j,k⟩ : Pair)) h
    · rintro ⟨k,l⟩ hx
      simp only [erased, mem_filter, mem_sigma, mem_range] at hx
      have h : 2259-r+(l+2*k-(2259-r))=l+2*k := by omega
      change c+a*(l+2*k)+d*(B-q) = _ + a*(l+2*k-(2259-r))
      have hh := congrArg (a * ·) h
      rw [Nat.mul_add] at hh
      omega
  simp only [erased, diagonal, sum_filter, sum_sigma, sum_const, card_range, Nat.nsmul_eq_mul] at he
  rw [he]
  exact tri r _ a
end CompactLoss


set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 45000
namespace CompactLoss
open Finset CompactMoments
open scoped BigOperators

def series (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => series f n + f n

theorem series_eq (f : ℕ → ℕ) (n : ℕ) : series f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [series]
  | succ n ih => rw [series,sum_range_succ,ih]

def lost (B c a d : ℕ) := jetSum B fun q k l =>
    if 10480 < q+2*(k+l) then term B c a d q k l else 0

theorem lost_eq (B c a d w : ℕ) (h : 5964 ≤ B) (h' : B ≤ 6789)
    (eval : series (fun i => loss B c a d (5965+i)) (B-5964) = 6*w) :
    lost B c a d = w := by
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 6 by decide)
  rw [← eval, series_eq, lost, jetSum, mul_sum]
  have hx : B+1 = 5965 + (B-5964) := by omega
  rw [hx,sum_range_add]
  have hz : (∑ q ∈ range 5965, 6*(∑ k ∈ range (min q 1129+1),
      ∑ l ∈ range (min (q-k) (2258-2*k)+1),
      if 10480 < q+2*(k+l) then term B c a d q k l else 0)) = 0 := by
    apply sum_eq_zero
    intro q hq
    have := mem_range.mp hq
    rw [row B c a d q (by omega)]
    have he : radial q = 0 := by unfold radial; omega
    simp [loss,he]
  rw [hz,zero_add]
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  exact row B c a d _ (by omega)

theorem leftN : lost 6789 1 0 0 = 23567019 :=
  lost_eq _ _ _ _ _ (by decide) (by decide) (by decide +kernel)
theorem leftV : lost 6789 0 1 0 = 50789861136 :=
  lost_eq _ _ _ _ _ (by decide) (by decide) (by decide +kernel)
theorem leftD : lost 6789 0 0 1 = 4860676296 :=
  lost_eq _ _ _ _ _ (by decide) (by decide) (by decide +kernel)
theorem vanish (B c d : ℕ) :
    lost B c 1 d = c*lost B 1 0 0 + lost B 0 1 0 + d*lost B 0 0 1 := by
  simp only [lost,term,jetSum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun q _ => sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  split <;> ring


theorem linear (B c d : ℕ) :
    moment B c 1 d 0 = c*moment B 1 0 0 0 + moment B 0 1 0 0 + d*moment B 0 0 1 0 := by
  unfold moment jetSum
  simp only [zero_mul,one_mul,zero_add,add_zero,Finset.mul_sum,Finset.sum_add_distrib,mul_one]

theorem retained (c d : ℕ) :
    moment 6789 c 1 d 0 - lost 6789 c 1 d = c*7204963881 + 10557609575819 + d*20587754465129 := by
  rw [linear 6789 c d,
    moment_eq 6789 1 0 0 0 7228530900 (by decide) (by decide +kernel),
    moment_eq 6789 0 1 0 0 10608399436955 (by decide) (by decide +kernel),
    moment_eq 6789 0 0 1 0 20592615141425 (by decide) (by decide +kernel),
    vanish,leftN,leftV,leftD]
  omega
end CompactLoss
#print axioms CompactLoss.retained
end Pack

section Pack
-- Layer6971Tropical
section
set_option Elab.async false
namespace Koala6971.DiscreteResultant
open Polynomial
open scoped BigOperators
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000
def slopeValue (u v c i : ℕ) := (c + v - 1 - u*i)/v
def volumePrefix (v : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => volumePrefix v n + v n
theorem prefix_fin (v : ℕ → ℕ) (n : ℕ) :
    volumePrefix v n = ∑ i ∈ Finset.range n, v i := by
  induction n with
  | zero => simp [volumePrefix]
  | succ n ih => rw [volumePrefix, ih, Finset.sum_range_succ]
theorem sum_trim (v : ℕ → ℕ) (n k cap : ℕ) (hk : k≤n)
    (hv : ∀ (i : ℕ), k ≤ i → v i = 0) (value : volumePrefix v k = cap) :
    (∑ i : Fin n, v i.val) = cap := by
  rw [Fin.sum_univ_eq_sum_range, ← value, prefix_fin]
  symm
  apply Finset.sum_subset (Finset.range_mono hk)
  intro i _ hi
  exact hv i (by simpa using hi)
theorem determinant {R : Type*} [CommRing R] {N D : ℕ}
    (M : Matrix (Fin N) (Fin N) (Polynomial R)) (r c : Fin N → ℕ)
    (hm : ∀ i j, (Polynomial.X : Polynomial R)^(r i-c j) ∣ M i j)
    (hb : (∑ i, c i) + D ≤ ∑ i, r i) :
    (Polynomial.X : Polynomial R)^D ∣ M.det := by
  classical
  rw [Matrix.det_apply']
  apply Finset.dvd_sum
  intro σ _
  let a (j : Fin N) := r (σ j)-c j
  have hp : (Polynomial.X : Polynomial R)^(∑ j, a j) ∣ ∏ j, M (σ j) j := by
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_dvd_prod_of_dvd _ _ (fun j _ => hm (σ j) j)
  have hs : (∑ i, r i) ≤ (∑ j, c j) + ∑ j, a j := by
    rw [← Equiv.sum_comp σ r, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    dsimp [a]
    omega
  exact dvd_mul_of_dvd_right ((pow_dvd_pow _ (show D ≤ ∑ j, a j by omega)).trans hp) _
end Koala6971.DiscreteResultant
end
end Pack

section Pack
namespace CompactPhysical
open K1 K1_13 K1_13_4 K1_13_4_2
open K1_13_4_2_3_1 (grade)
open CompactQuotient (smallBox)
open CompactMoments
open scoped Polynomial BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false

structure Bound where
  cut : ℕ
  seed : ℕ
  room : 131071*6789 ≤ cut+1
  enough : seed ≤ 70000

def rawBase (b : Bound) : ℕ := b.cut + 1 - 131071 * 6789
def width (b : Bound) (h q k l : ℕ) : ℕ :=
  if 10480 < q+2*(k+l) then 0 else
    rawBase b + 131071 * (6789-q) + (l + 2*k) + (2258 + (6789-q))*h

abbrev Column (b : Bound) (h : ℕ) :=
  Σ q : Fin (6789 + 1), Σ k : Fin (min q.val 1129 + 1),
    Σ l : Fin (min (q.val - k.val) (2258 - 2 * k.val) + 1),
      Fin (width b h q.val k.val l.val) × Fin (b.seed+1)
private def exponent (u i l k : ℕ) : SeedVar →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun j => j.elim u (![i, l, k] ·))
@[simp] theorem exponent_none (u i l k : ℕ) : exponent u i l k none = u := by
  simp [exponent]
@[simp] private theorem exponent_zero (u i l k : ℕ) : exponent u i l k (some 0) = i := by
  simp [exponent]
@[simp] private theorem exponent_one (u i l k : ℕ) : exponent u i l k (some 1) = l := by
  simp [exponent]
@[simp] private theorem exponent_two (u i l k : ℕ) : exponent u i l k (some 2) = k := by
  simp [exponent]
def colExp {b : Bound} {h : ℕ} (c : Column b h) : SeedVar →₀ ℕ :=
  exponent c.2.2.2.2.val (c.1.val - c.2.1.val - c.2.2.1.val) c.2.2.1.val c.2.1.val
def colX {b : Bound} {h : ℕ} (c : Column b h) : ℕ := c.2.2.2.1.val
private theorem column_injective (b : Bound) (h : ℕ) :
    Function.Injective (fun c : Column b h => (colExp c, colX c)) := by
  rintro ⟨q,k,l,x,u⟩ ⟨q',k',l',x',u'⟩ he
  have he₀ := congrArg (fun p : (SeedVar →₀ ℕ) × ℕ => p.1 (some 0)) he
  have he₁ := congrArg (fun p : (SeedVar →₀ ℕ) × ℕ => p.1 (some 1)) he
  have he₂ := congrArg (fun p : (SeedVar →₀ ℕ) × ℕ => p.1 (some 2)) he
  have heu := congrArg (fun p : (SeedVar →₀ ℕ) × ℕ => p.1 none) he
  have hex := congrArg Prod.snd he
  simp only [colExp, colX, exponent_zero, exponent_one, exponent_two, exponent_none] at *
  have hk := k.isLt
  have hl := l.isLt
  have hk' := k'.isLt
  have hl' := l'.isLt
  simp only [Nat.lt_succ_iff, le_min_iff] at hk hl hk' hl'
  have hq : q = q' := Fin.ext (by omega)
  subst q'
  have hkk : k = k' := Fin.ext he₂
  subst k'
  have hll : l = l' := Fin.ext he₁
  subst l'
  have hxx : x = x' := Fin.ext hex
  have huu : u = u' := Fin.ext heu
  subst x'
  subst u'
  rfl
def coordinate (e : SeedVar →₀ ℕ) (x : ℕ) : PhysicalRow →ₗ[Geom] Geom :=
  (Polynomial.lcoeff Geom x).comp ((MvPolynomial.lcoeff (Polynomial Geom) e).restrictScalars Geom)
def column {b : Bound} {h : ℕ} (c : Column b h) : PhysicalRow :=
  MvPolynomial.monomial (colExp c) (Polynomial.monomial (colX c) 1)
theorem coordinate_column {b : Bound} {h : ℕ} (c : Column b h)
    (e : SeedVar →₀ ℕ) (x : ℕ) :
    coordinate e x (column c) = if colExp c = e ∧ colX c = x then 1 else 0 := by
  classical
  change ((column c).coeff e).coeff x = _
  by_cases he : colExp c = e <;> simp [column, he, Polynomial.coeff_monomial, Finsupp.single_apply]
theorem column_li (b : Bound) (h : ℕ) :
    LinearIndependent Geom (column (b := b) (h := h)) := by
  classical
  let L : PhysicalRow →ₗ[Geom] (Column b h → Geom) :=
    LinearMap.pi (fun c : Column b h => coordinate (colExp c) (colX c))
  apply LinearIndependent.of_comp L
  have he : L ∘ column = (Pi.basisFun Geom (Column b h) : Column b h → Column b h → Geom) := by
    funext c d
    rw [Function.comp_apply, Pi.basisFun_apply, Pi.single_apply]
    change coordinate (colExp d) (colX d) (column c) = _
    simp only [coordinate_column, ← Prod.mk.injEq, (column_injective b h).eq_iff, eq_comm]
  rw [he]
  exact (Pi.basisFun Geom (Column b h)).linearIndependent
def space (b : Bound) (h : ℕ) : Submodule Geom PhysicalRow :=
  Submodule.span Geom (Set.range (column (b := b) (h := h)))
private theorem occurs_in_column {b : Bound} {h : ℕ} {F : PhysicalRow}
    (hF : F ∈ space b h) {e : SeedVar →₀ ℕ} {x : ℕ} (hne : (F.coeff e).coeff x ≠ 0) :
    ∃ c : Column b h, colExp c = e ∧ colX c = x := by
  classical
  by_contra! hn
  have hle : space b h ≤ LinearMap.ker (coordinate e x) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨c, rfl⟩
    change coordinate e x (column c) = 0
    rw [coordinate_column, ite_eq_right]
    exact fun hc => (hn c hc.1 hc.2).elim
  exact hne (LinearMap.mem_ker.mp (hle hF))
theorem column_bounds {b : Bound} {h : ℕ} (c : Column b h) :
    let e := colExp c
    Finsupp.weight (fun i : SeedVar => i.elim 0 (fun _ => 1)) e ≤ 6789 ∧
    Finsupp.weight (fun i : SeedVar => i.elim 0 Fin.val) e ≤ 2258 ∧
    e (some 2) ≤ 1129 ∧ e none ≤ b.seed ∧
    colX c + e.sum (fun i n => i.elim 0 (fun j => (131071 + h - j.val) * n)) ≤
      b.cut + (6789 + 2258) * h := by
  rcases c with ⟨q,k,l,x,u⟩
  have hq := q.isLt
  have hk := k.isLt
  have hl := l.isLt
  have hx := x.isLt
  have hu := u.isLt
  simp only [Nat.lt_succ_iff, le_min_iff] at hq hk hl
  have hs : q.val - k.val - l.val + l.val + k.val = q.val := by omega
  have hi : l.val + 2 * k.val ≤ 2258 := by omega
  have hraw : rawBase b + 131071 * 6789 = b.cut + 1 := by
    unfold rawBase
    have := b.room
    omega
  have hcredit : (2258 + (6789 - q.val)) * h + h * q.val = (6789 + 2258) * h := by
    rw [mul_comm h q.val, ← Nat.add_mul]
    exact congrArg (fun z : ℕ => z * h) (show 2258+(6789-q.val)+q.val=6789+2258 by omega)
  have hweight :
      (131071 + h - 0) * (q.val - k.val - l.val) +
        (131071 + h - 1) * l.val + (131071 + h - 2) * k.val + (l.val + 2 * k.val) =
      131071 * q.val + h * q.val := by
    have h₁ : 131071 + h - 1 + 1 = 131071 + h := by omega
    have h₂ : 131071 + h - 2 + 2 = 131071 + h := by omega
    calc
      _ = (131071 + h) * (q.val - k.val - l.val) +
          (131071 + h - 1 + 1) * l.val + (131071 + h - 2 + 2) * k.val := by
        simp only [Nat.sub_zero]
        ring
      _ = _ := by rw [h₁, h₂, ← Nat.mul_add, ← Nat.mul_add, hs, Nat.add_mul]
  have hsum :
      (exponent u.val (q.val - k.val - l.val) l.val k.val).sum
        (fun i n => i.elim 0 (fun j => (131071 + h - j.val) * n)) =
      (131071 + h - 0) * (q.val - k.val - l.val) +
        (131071 + h - 1) * l.val + (131071 + h - 2) * k.val := by
    rw [Finsupp.sum_fintype _ _ (fun i => by cases i <;> simp),
      Fintype.sum_option, Fin.sum_univ_three]
    simp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fintype.sum_option, Fin.sum_univ_succ,
      colExp, smul_eq_mul, ← Nat.add_assoc, hs] using hq
  · simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fintype.sum_option, Fin.sum_univ_succ,
      colExp, smul_eq_mul, Nat.mul_comm] using hi
  · simpa [colExp] using hk.2
  · simpa [colExp] using Nat.le_of_lt_succ hu
  · change x.val + (exponent u.val (q.val - k.val - l.val) l.val k.val).sum
      (fun i n => i.elim 0 (fun j => (131071 + h - j.val) * n)) ≤
        b.cut + (6789 + 2258) * h
    rw [hsum]
    change x.val < width b h q.val k.val l.val at hx
    unfold width at hx
    split at hx <;> omega
theorem space_bounds (b : Bound) (h : ℕ) (F : PhysicalRow) (hF : F ∈ space b h) :
    Caps smallBox F ∧ TrueCut h (b.cut + (6789 + 2258) * h) F := by
  have he (e : SeedVar →₀ ℕ) (hm : e ∈ F.support) :
      ∃ c : Column b h, colExp c = e ∧ colX c = (F.coeff e).natDegree := by
    exact occurs_in_column hF (by
      rw [Polynomial.coeff_natDegree, Polynomial.leadingCoeff_ne_zero]
      exact MvPolynomial.mem_support_iff.mp hm)
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · apply Finset.sup_le
    intro e hm
    obtain ⟨c, rfl, _⟩ := he e hm
    exact (column_bounds c).1
  · apply Finset.sup_le
    intro e hm
    obtain ⟨c, rfl, _⟩ := he e hm
    exact (column_bounds c).2.1
  · apply MvPolynomial.degreeOf_le_iff.mpr
    intro e hm
    obtain ⟨c, rfl, _⟩ := he e hm
    exact (column_bounds c).2.2.1
  · apply MvPolynomial.degreeOf_le_iff.mpr
    intro e hm
    obtain ⟨c, rfl, _⟩ := he e hm
    exact (column_bounds c).2.2.2.1.trans b.enough
  · intro e hm
    obtain ⟨c, rfl, hx⟩ := he e hm
    rw [← hx]
    exact (column_bounds c).2.2.2.2

def clipped (F : PhysicalRow) := ∀ e ∈ F.support, grade e.some + 2*(e.some 1 + e.some 2) ≤ 10480

theorem fit (b : Bound) (h : ℕ) (F : PhysicalRow) (hf : F ∈ space b h) :
    seedDegree F ≤ b.seed ∧ clipped F := by
  have he (e : SeedVar →₀ ℕ) (hm : e ∈ F.support) :
      ∃ c : Column b h, colExp c = e ∧ colX c = (F.coeff e).natDegree := by
    exact occurs_in_column hf (by
      rw [Polynomial.coeff_natDegree, Polynomial.leadingCoeff_ne_zero]
      exact MvPolynomial.mem_support_iff.mp hm)
  constructor
  · apply MvPolynomial.degreeOf_le_iff.mpr
    intro e h
    obtain ⟨c,rfl,_⟩ := he e h
    exact (column_bounds c).2.2.2.1
  · intro e hm
    obtain ⟨⟨q,k,l,x,u⟩,rfl,_⟩ := he e hm
    have hk := k.isLt
    have hl := l.isLt
    have hx := x.isLt
    unfold width at hx
    change q.val-k.val-l.val+l.val+k.val + 2*(l.val+k.val) ≤ 10480
    split at hx <;> omega

theorem volume (b : Bound) (h : ℕ) :
    jetSum 6789 (width b h) + CompactLoss.lost 6789 (rawBase b+2258*h) 1 (131071+h) =
      moment 6789 (rawBase b+2258*h) 1 (131071+h) 0 := by
  simp only [moment,CompactLoss.lost,CompactLoss.term,jetSum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  unfold width
  split <;> ring

instance finite (b : Bound) (h : ℕ) : Module.Finite Geom (space b h) :=
  Module.Finite.span_of_finite _ (Set.finite_range _)

theorem dimension (b : Bound) (h : ℕ) :
    Module.finrank Geom (space b h) =
      (b.seed+1)*((rawBase b+2258*h)*7204963881 + 10557609575819 + (131071+h)*20587754465129) := by
  rw [← CompactLoss.retained, ← Nat.eq_sub_of_add_eq (volume b h)]
  rw [space,finrank_span_eq_card (column_li b h)]
  simp only [Column,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin,Nat.mul_comm _ (b.seed+1)]
  unfold jetSum
  simp only [Finset.mul_sum]
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro q _
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro k _
  rw [← Fin.sum_univ_eq_sum_range]
end
end CompactPhysical
#print axioms CompactPhysical.fit
#print axioms CompactPhysical.dimension
end Pack

section Pack
/-! The residual pair and the lower ideal conversion from the independent
69.79 construction. The concrete estimates are now in Height2415. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
namespace Koala6979.Finish14
section ContactElimRay79
noncomputable section
open Polynomial Finset
open K1 K1_13 K1_13_4_3 K1_13_4_5 Low6969Fat
open K1_13_4 hiding firstOrder secondOrder firstCut secondCut mixedWeight MixedOrder PairOrders CommonPair toGeneric
open P0_9_4 (line eval_line coeff_contact order_of_locator_lines translate_map)
open P3_6_4 (moving_lower total_prod index_prod eval_prod_factor_ne_zero resultant_taylor_formal)
open Koala6971.HeightContact (seed_motion)
open FrobeniusLocator ProximityPrize.Benchmark
open scoped BigOperators

/-- The output still records the coprime residual pair, the exact padded
degrees, and the two alternatives at every retained label. -/
def Contact (Γ : Finset K) (s : K → Polynomial K) (r : ℕ) : Prop :=
    ∃ (book : Finset K) (Q : Lower) (F G : GenericRow) (J : PaddedPair27 F G),
      book ⊆ Γ ∧ book.card ≤ 59600 ∧ Q ≠ 0 ∧ Q.totalDegree ≤ 452 ∧
      MvPolynomial.weightedTotalDegree Fin.val Q ≤ 160 ∧ IsRelPrime F G ∧
      ∀ γ ∈ Γ, γ ∉ book → MvPolynomial.eval (trajectory (extend (s γ))) Q = 0 ∨
        LowerOrder (seedResultant27 (pad F J.a) (pad G J.b))
          (trajectory (extend (s γ))) r


/-- One seed book works simultaneously for every large irreducible head factor.
The exceptional lower equation may depend on the head factor. -/
def Strong87 (Γ : Finset K) (s : K → Polynomial K) (lo k : ℕ) : Prop :=
  ∃ E ⊆ Γ, E.card ≤ 59600 ∧
  ∀ g : MvPolynomial (Fin 4) GenericX, Irreducible g →
    lo ≤ g.totalDegree → 8*g.totalDegree+20*g.degreeOf 3≤364 →
    (MvPolynomial.weightedTotalDegree Fin.val g≤11 ∨ g.totalDegree≤12) →
    MvPolynomial.weightedTotalDegree Fin.val g ≤ 12 → 0 < g.degreeOf 3 →
    ∃ Q R : Lower, Q ≠ 0 ∧ R ≠ 0 ∧
      Q.totalDegree ≤ 452 ∧ MvPolynomial.weightedTotalDegree Fin.val Q ≤ 160 ∧
      R.totalDegree ≤ 168211177 ∧ MvPolynomial.weightedTotalDegree Fin.val R ≤ 56879000 ∧
      ∀ a ∈ Γ, a ∉ E →
        MvPolynomial.eval (fun i => inclX (jet (extend (s a)) i)) g = 0 →
          MvPolynomial.eval (trajectory (extend (s a))) Q = 0 ∨
            LowerOrder R (trajectory (extend (s a))) k

section Translation
open MvPolynomial
private theorem products (M : Ideal Lower) (t : Fin 3 → Lower)
    (ht : ∀ i, t i ∈ M) (e : Fin 3 →₀ ℕ) (A : Finset (Fin 3)) :
    (∏ i ∈ A, t i ^ e i) ∈ M ^ (∑ i ∈ A, e i) := by
  induction A using Finset.induction_on with
  | empty => simp [Ideal.one_eq_top]
  | @insert i A hi ih =>
    rw [prod_insert hi,sum_insert hi,pow_add]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (ht i) (e i)) ih

theorem lower_order_mem {R : Lower} {y : Fin 3 → GenericX} {d : ℕ}
    (ho : LowerOrder R y d) : R ∈ RingHom.ker (MvPolynomial.eval y) ^ d := by
  let ψ := K1_13_4.translate (-y)
  let T := K1_13_4.translate y R
  have hψ : ψ.comp (K1_13_4.translate y) = RingHom.id Lower := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [ψ,K1_13_4.translate]
    · intro i
      simp [ψ,K1_13_4.translate,add_assoc]
  have he : ψ T = R := DFunLike.congr_fun hψ R
  have hx (i : Fin 3) : ψ (MvPolynomial.X i) ∈ RingHom.ker (MvPolynomial.eval y) := by
    rw [RingHom.mem_ker]
    simp [ψ,K1_13_4.translate]
  rw [← he, MvPolynomial.as_sum T, map_sum]
  apply Ideal.sum_mem
  intro e hm
  refine Ideal.pow_le_pow_right (ho e hm) ?_
  rw [MvPolynomial.monomial_eq, map_mul]
  apply Ideal.mul_mem_left
  simp only [Finsupp.prod,map_prod,map_pow]
  exact products _ (fun i => ψ (MvPolynomial.X i)) hx e e.support

end Translation


#print axioms lower_order_mem
end
end ContactElimRay79
end Koala6979.Finish14
end Pack

section Pack
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false

namespace CompactTransport
noncomputable section
open K1 K1_13 K1_13_4
open Koala6992.CompactRestore5000 (Source5000)
open scoped Polynomial BigOperators
def timesPole (H : Polynomial Geom) (u : ℕ) : PhysicalRow →ₗ[Geom] PhysicalRow :=
  LinearMap.mulLeft Geom (MvPolynomial.C (H^u))
theorem timesPole_apply (H : Polynomial Geom) (u : ℕ) (F : PhysicalRow) :
    timesPole H u F = MvPolynomial.C (H^u)*F := rfl
private theorem support_eq {H : Polynomial Geom} (hH : H ≠ 0) (u : ℕ) (F : PhysicalRow) :
    (timesPole H u F).support = F.support := by
  ext e
  simp only [MvPolynomial.mem_support_iff,timesPole_apply,MvPolynomial.coeff_C_mul]
  simp [pow_ne_zero _ hH]
theorem independent {ι : Type*} {H : Polynomial Geom} (hH : H ≠ 0) (u : ℕ)
    {f : ι → PhysicalRow} (hf : LinearIndependent Geom f) :
    LinearIndependent Geom (fun i => timesPole H u (f i)) := by
  apply hf.map_injOn (timesPole H u)
  apply Function.Injective.injOn
  intro x y h
  apply mul_left_cancel₀ (a := MvPolynomial.C (H^u))
    (MvPolynomial.C_ne_zero.mpr (pow_ne_zero _ hH))
  exact h
theorem seed_eq {H : Polynomial Geom} (hH : H ≠ 0) (u : ℕ) (F : PhysicalRow) :
    seedDegree (timesPole H u F) = seedDegree F := by
  simp only [seedDegree,MvPolynomial.degreeOf_eq_sup,support_eq hH]
theorem caps {a : Shape} {H : Polynomial Geom} (hH : H ≠ 0) (u : ℕ) {F : PhysicalRow}
    (hF : Caps a F) : Caps a (timesPole H u F) := by
  simpa only [Caps,jetTotal,jetIndex,seedDegree,MvPolynomial.weightedTotalDegree,
    MvPolynomial.degreeOf_eq_sup,support_eq hH] using hF
theorem trueCut {H : Polynomial Geom} (hH : H ≠ 0) (u h t : ℕ) {F : PhysicalRow}
    (hf : TrueCut h t F) : TrueCut h (t+u*H.natDegree) (timesPole H u F) := by
  intro e he
  rw [support_eq hH] at he
  have h₁ := hf e he
  rw [timesPole_apply,MvPolynomial.coeff_C_mul]
  have h₂ := Polynomial.natDegree_mul_le (p := H^u) (q := F.coeff e)
  have h₃ : (H^u).natDegree ≤ u*H.natDegree := Polynomial.natDegree_pow_le
  omega
theorem contact (H : Polynomial Geom) (u : ℕ) {w : I → K} {F : PhysicalRow}
    (hf : PhysicalContact w F) : PhysicalContact w (timesPole H u F) := by
  intro i e
  simpa only [timesPole_apply,backwardShift,MvPolynomial.eval₂_mul,MvPolynomial.eval₂_C,
    MvPolynomial.coeff_C_mul] using dvd_mul_of_dvd_right (hf i e) (H^u)
theorem restore_mul {Γ s} (P : PoleData Γ s) (L : ResidueChart P) (u : ℕ) (F : PhysicalRow) :
    restore P L (timesPole P.H u F) = (MvPolynomial.C (K1_13_4.liftX P.H))^u * restore P L F := by
  simp only [timesPole_apply,restore,MvPolynomial.eval₂_mul,MvPolynomial.eval₂_pow,MvPolynomial.eval₂_C,
    RingHom.comp_apply,map_pow,K1_13_4.liftX,Polynomial.coe_mapRingHom]
theorem source {Γ s} (P : PoleData Γ s) (L : ResidueChart P) {a : Shape} {u t : ℕ}
    (hu : u ≤ a.b+a.j) {w : I → K} {F : PhysicalRow}
    (hc : Caps a F)
    (ht : TrueCut P.H.natDegree (t+(a.b+a.j-u)*P.H.natDegree) F)
    (hn : PhysicalContact w F)
    (hd : (MvPolynomial.C (K1_13_4.liftX P.H))^(a.b+a.j-u) ∣ restore P L F) :
    Source5000 w P L a t (timesPole P.H u F) := by
  have hsum : u+(a.b+a.j-u)=a.b+a.j := by omega
  refine ⟨caps P.monic.ne_zero u hc,?_,contact P.H u hn,?_⟩
  · have h := trueCut P.monic.ne_zero u P.H.natDegree _ ht
    have he : t+(a.b+a.j-u)*P.H.natDegree+u*P.H.natDegree = t+(a.b+a.j)*P.H.natDegree := by
      rw [Nat.add_assoc, ← Nat.add_mul, show a.b+a.j-u+u=a.b+a.j by omega]
    simpa only [he] using h
  · rw [restore_mul, ← hsum, pow_add]
    exact mul_dvd_mul_left _ hd
end
end CompactTransport
namespace CompactPhysical
open K1 K1_13 K1_13_4 K1_13_4_2
open Koala6992.CompactRestore5000 (Source5000)
open CompactQuotient (smallBox)
open scoped Polynomial BigOperators
noncomputable section

def poleFee (C : ℕ) :=
  if C=10297 then 421632364775178606 else 574081136563112854
def nodeDebit (C : ℕ) := (C+1)*10380274989985

/-- State the two remaining local estimates separately. -/
structure Local (b : Bound) (h : ℕ) : Prop where
  each : ∀ x y : Geom, codimIn (space b h) (contactAt x y) ≤ nodeDebit b.seed
  poles : ∀ {Γ s} (P : PoleData Γ s) (L : ResidueChart P), P.H.natDegree = h →
    codimIn (space b h) (poleCondition P L smallBox (liftX P.H)) ≤ h*poleFee b.seed

def supplied (b : Bound) (h n : ℕ) :=
  n + 262144*nodeDebit b.seed + h*poleFee b.seed ≤
    (b.seed+1)*((rawBase b+2258*h)*7204963881 + 10557609575819 + (131071+h)*20587754465129)

theorem rows {Γ s} (w : I → K) (P : PoleData Γ s) (L : ResidueChart P)
    (b : Bound) (n : ℕ) (a : Shape) (u : ℕ) (hu : a.b+a.j-u=9047)
    (hu' : u ≤ a.b+a.j)
    (wide : ∀ F : PhysicalRow, Caps smallBox F → Caps a F)
    (localCost : Local b P.H.natDegree) (enough : supplied b P.H.natDegree n) :
    ∃ f : Fin n → PhysicalRow, LinearIndependent Geom f ∧
      ∀ i, (Source5000 w P L a b.cut (f i) ∧ seedDegree (f i) ≤ b.seed) ∧
        Caps smallBox (toGeneric (f i)) := by
  classical
  let V := space b P.H.natDegree
  let A : I → Submodule Geom PhysicalRow := fun i => contactAt (embed (node i)) (embed (w i))
  let U : Submodule Geom PhysicalRow := ⨅ i, A i
  let W := poleCondition P L smallBox (liftX P.H)
  have hU : codimIn V U ≤ 262144*nodeDebit b.seed := by
    have h := codim_finset_inf_le V (Finset.univ : Finset I) A (nodeDebit b.seed)
      (fun i _ => localCost.each _ _)
    have hc : (Finset.univ : Finset I).card = 262144 := Fintype.card_fin (2^18)
    rwa [hc, Finset.inf_univ_eq_iInf] at h
  have hW : codimIn V W ≤ P.H.natDegree*poleFee b.seed := localCost.poles P L rfl
  let S : Submodule Geom PhysicalRow := V ⊓ (U ⊓ W)
  have hdim : n + 262144*nodeDebit b.seed + P.H.natDegree*poleFee b.seed ≤ Module.finrank Geom V := by
    rw [show V = space b P.H.natDegree from rfl, dimension]
    exact enough
  have hd : n ≤ Module.finrank Geom S :=
    dimension_of_debits hdim ((codim_inf_le V U W).trans (Nat.add_le_add hU hW))
  obtain ⟨basis, hb⟩ := exists_linearIndependent_of_le_finrank (R := Geom) (M := ↥S) hd
  let g : Fin n → PhysicalRow := fun i => (basis i).val
  have hg : LinearIndependent Geom g := hb.map_injOn S.subtype Subtype.val_injective.injOn
  refine ⟨fun i => CompactTransport.timesPole P.H u (g i),
    CompactTransport.independent P.monic.ne_zero u hg, ?_⟩
  intro i
  have hm := Submodule.mem_inf.mp (basis i).property
  have hw' : g i ∈ U ⊓ W := hm.2
  obtain ⟨hc, ht⟩ := space_bounds b _ (g i) hm.1
  have hs := (fit b _ (g i) hm.1).1
  refine ⟨⟨CompactTransport.source P L hu' (wide _ hc) ?_ ?_ ?_,
    (CompactTransport.seed_eq P.monic.ne_zero u _).le.trans hs⟩,
    K1_13_4_4.toGeneric_caps (CompactTransport.caps P.monic.ne_zero u hc)⟩
  · rw [hu]
    exact ht
  · intro j
    exact (mem_contactAt _ _ _).mp ((Submodule.mem_iInf A).mp (Submodule.mem_inf.mp hw').1 j)
  · rw [hu]
    exact (mem_poleCondition P L smallBox (liftX P.H) (g i)).mp (Submodule.mem_inf.mp hw').2

theorem left {Γ s} (w : I → K) (P : PoleData Γ s) (L : ResidueChart P)
    (b : Bound) (hs : b.seed=10297)
    (localCost : Local b P.H.natDegree) (enough : supplied b P.H.natDegree 1) :
    Koala6992.CompactSource.HasRank27 w P L firstBox b.cut 1 := by
  obtain ⟨f,hf,hm⟩ := rows w P L b 1 firstBox 42 (by decide) (by decide)
    (fun F hc => ⟨hc.1,hc.2.1.trans (by decide), hc.2.2.1.trans (by decide), hc.2.2.2⟩)
    localCost enough
  refine ⟨f,hf, fun i => ⟨(hm i).1.1,?_⟩⟩
  exact (hm i).1.2.trans_eq hs

theorem right {Γ s} (w : I → K) (P : PoleData Γ s) (L : ResidueChart P)
    (b : Bound) (hs : b.seed=14433) (n : ℕ)
    (localCost : Local b P.H.natDegree) (enough : supplied b P.H.natDegree n) :
    Koala6971.HeightFactors.CompactRank w P L b.cut n := by
  obtain ⟨f,hf,hm⟩ := rows w P L b n secondBox 73 (by decide) (by decide)
    (fun F hc => ⟨hc.1.trans (by decide),hc.2.1.trans (by decide),
      hc.2.2.1.trans (by decide), hc.2.2.2⟩) localCost enough
  exact ⟨f,hf,fun i => ⟨⟨(hm i).1.1, (hm i).1.2.trans_eq hs⟩,(hm i).2⟩⟩
end
end CompactPhysical
#print axioms CompactPhysical.left
#print axioms CompactPhysical.right
end Pack
