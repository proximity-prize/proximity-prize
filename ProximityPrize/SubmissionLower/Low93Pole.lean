import ProximityPrize.SubmissionLower.Top94
import ProximityPrize.SubmissionLower.Link09Pole
import ProximityPrize.SubmissionLower.Low93Node5032

/-!
Fresh 10690/15205/5160 pole, slot, quotient, factor, and padding layer for the 69.93
low window (`1..2411`, `A = 179,506`, `H = 34,203`), leaving shared `Link09Pole.lean`
untouched so `CompactFinish`/`Join2411Cert6993`/`Closing93` remain unmodified.

Provenance & Credits:
- Adapted from `Link09Pole.lean` in `gunjoh001`'s Apache-2.0 submission
  `c11d6c77-7fbc-45c1-8195-5d4181863d49` (commit `bddd19ea54ab6e7bc3d43ce37fd911525cefce78`, GPT-6).
-/

set_option autoImplicit true
set_option Elab.async false

set_option Elab.async false
section
namespace Low6993Fat
noncomputable section
open K1 (I K)
open K1_13 (Geom)
open K1_13_4 hiding firstOrder secondOrder firstCut secondCut mixedWeight MixedOrder PairOrders CommonPair
open scoped Polynomial BigOperators
abbrev firstOrder : ℕ := 3975818
abbrev secondOrder : ℕ := 1815862
def mixedWeight (a : SeedVar →₀ ℕ) : ℕ :=
  6921 * a none + 48661 * a.some.degree
theorem mixedWeight_add (a b : SeedVar →₀ ℕ) :
    mixedWeight (a + b) = mixedWeight a + mixedWeight b := by
  simp only [mixedWeight, Finsupp.add_apply, Finsupp.some_add, map_add, Nat.mul_add]
  ac_rfl
abbrev seedCap (a : K1_13.Shape) : ℕ := if a.b = 7003 then 10690 else 15205
def Caps27 {R : Type*} [CommSemiring R] (a : K1_13.Shape) (F : SeedRow R) : Prop :=
  Caps a F ∧ seedDegree F ≤ seedCap a
def Source27 {Γ s} (w : I → K) (P : K1_13.PoleData Γ s) (L : ResidueChart P)
    (a : K1_13.Shape) (t : ℕ) (F : PhysicalRow) : Prop :=
  Low93Node5032.Source5032 w P L a t F ∧ seedDegree F ≤ seedCap a
def HasRank27 {Γ s} (w : I → K) (P : K1_13.PoleData Γ s) (L : ResidueChart P)
    (a : K1_13.Shape) (t n : ℕ) : Prop :=
  ∃ e : Fin n → PhysicalRow, LinearIndependent Geom e ∧ ∀ i, Source27 w P L a t (e i)
abbrev commonBox : K1_13.Shape := ⟨324, 101, 0⟩
abbrev resultantBox : K1_13.Shape := ⟨181577865, 59558500, 0⟩
structure FatEquations where
  common : K1_13.Row 3
  residual : K1_13.Row 3
  common_ne : common ≠ 0
  residual_ne : residual ≠ 0
  common_total : common.totalDegree ≤ commonBox.b
  common_index : K1_13.indexDegree common ≤ commonBox.j
  residual_total : residual.totalDegree ≤ resultantBox.b
  residual_index : K1_13.indexDegree residual ≤ resultantBox.j
def topPay (i : ℕ) := if i=5 then 3 else if i=4 then 4 else if i=1 then 6 else if i=2 then 8 else 9
structure CommonPair (F G : GenericRow) (allow : ℕ) where
  fixed : Finset GenericRow
  moving : Finset GenericRow
  pure : (Polynomial GenericX)
  exponent : GenericRow → ℕ
  left : GenericRow
  right : GenericRow
  pure_ne : pure ≠ 0
  pure_degree : pure.natDegree ≤ 59600
  fixed_kind : ∀ f ∈ fixed, Irreducible f ∧ 0 < jetTotal f ∧ seedDegree f = 0
  moving_kind : ∀ f ∈ moving, Irreducible f ∧ 0 < jetTotal f ∧
    0 < seedDegree f
  moving_cases : (∀ f ∈ moving, f.degreeOf (some 2) = 0) ∨
    (0 < allow ∧ jetTotal (∏ f ∈ moving, f) ≤ 4 ∧ seedDegree (∏ f ∈ moving, f) ≤ 10 ∧ Koala6992.Top94 (topPay allow) (jetTotal (∏ f ∈ moving, f)) (seedDegree (∏ f ∈ moving, f)))
  fixed_total : jetTotal (∏ f ∈ fixed, f) ≤ 64
  fixed_index : jetIndex (∏ f ∈ fixed, f) ≤ 17
  moving_total : jetTotal (∏ f ∈ moving, f) ≤ 9
  moving_index : jetIndex (∏ f ∈ moving, f) ≤ 2
  moving_seed : seedDegree (∏ f ∈ moving, f) ≤ 45
  moving_total_seed : jetTotal (∏ f ∈ moving, f) * seedDegree (∏ f ∈ moving, f) ≤ 136
  moving_index_seed : (2 * jetIndex (∏ f ∈ moving, f) + 1) * seedDegree (∏ f ∈ moving, f) ≤ 87
  left_eq : F = (pureSeed pure * (∏ f ∈ fixed, f ^ exponent f) *
    (∏ f ∈ moving, f ^ exponent f)) * left
  right_eq : G = (pureSeed pure * (∏ f ∈ fixed, f ^ exponent f) *
    (∏ f ∈ moving, f ^ exponent f)) * right
  left_ne : left ≠ 0
  right_ne : right ≠ 0
  proper : IsRelPrime left right
  left_caps : Caps27 Low93Node5032.box1 left
  right_caps : Caps27 Low93Node5032.box2 right
def MixedOrder (F : GenericRow) (z : GenericX) (y : Fin 3 → GenericX) (d : ℕ) : Prop :=
  ∀ a ∈ (translate (atPoint z y) F).support, d ≤ mixedWeight a
def PairOrders (F G : GenericRow) (z : GenericX) (y : Fin 3 → GenericX) : Prop :=
  MixedOrder F z y firstOrder ∧ MixedOrder G z y secondOrder
end
end Low6993Fat
end

section
set_option maxHeartbeats 2500000
namespace R6993FatMoments2297
open Finset K1_13_4_2 K1_13_4_2_1
open scoped BigOperators
private abbrev Triple := Σ _ : ℕ, Σ _ : ℕ, ℕ
private def byGrade (B : ℕ) : Finset Triple :=
  (range (B + 1)).sigma fun q => (range (min q 1150 + 1)).sigma fun k =>
    range (min (q - k) (2300 - 2 * k) + 1)
private def byDeficit (B : ℕ) : Finset Triple :=
  (range 1151).sigma fun k => (range (2300 - 2 * k + 1)).sigma fun l =>
    range (B - (k + l) + 1)
set_option linter.constructorNameAsVariable false in
private theorem jetSum_deficit {M : Type*} [AddCommMonoid M] {B : ℕ} (hB : 2300 ≤ B)
    (f : ℕ → ℕ → ℕ → M) :
    jetSum B (fun q k l => f k l (B - q)) =
      ∑ k ∈ range 1151, ∑ l ∈ range (2300 - 2 * k + 1),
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
def sumJets2 (f : ℕ → ℕ → ℕ → ℕ) : ℕ :=
  ∑ k ∈ range 1151, ∑ j ∈ range (2301-2*k),
    ∑ i ∈ range (7026-k-j), f k j i
private theorem deficit2 (f : ℕ → ℕ → ℕ → ℕ) :
    sumJets2 f = jetSum 7025 (fun q k j => f k j (7025-q)) := by
  refine Eq.trans ?_ (jetSum_deficit (B := 7025) (by decide) f).symm
  unfold sumJets2
  apply Finset.sum_congr rfl
  intro k hk
  have hk' := Finset.mem_range.mp hk
  rw [show 2301-2*k = 2300-2*k+1 by omega]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  rw [show 7026-k-j = 7025-(k+j)+1 by omega]
theorem from_moment2 (c a d e value : ℕ)
    (hc : antidifference (slice 7025 c a d e) 1151 = 17280 * (value : ℤ)) :
    sumJets2 (fun k j i => c + a*(j+2*k) + d*i + e*i^2) = value :=
  (deficit2 _).trans (moment_eq 7025 c a d e value (by decide) hc)
theorem const_moment2 (c value : ℕ)
    (hc : antidifference (slice 7025 c 0 0 0) 1151 = 17280 * (value : ℤ)) :
    sumJets2 (fun _ _ _ => c) = value := by
  simpa only [Nat.zero_mul, Nat.add_zero] using from_moment2 c 0 0 0 value hc
theorem total_room2 : sumJets2 (fun k j i => 7025-(i+j+k)) = 23013316891150 := by
  have reflect : sumJets2 (fun k j i => 7025-(i+j+k)) = sumJets2 (fun _ _ i => i) := by
    unfold sumJets2
    apply Finset.sum_congr rfl
    intro k hk
    apply Finset.sum_congr rfl
    intro j hj
    convert Finset.sum_range_reflect (fun i : ℕ => i) (7026-k-j) using 1
    apply Finset.sum_congr rfl
    intro i hi
    change 7025 - (i+j+k) = 7026 - k - j - 1 - i
    omega
  apply reflect.trans
  simpa only [Nat.zero_mul, Nat.one_mul, Nat.add_zero, Nat.zero_add] using
    from_moment2 0 0 1 0 23013316891150 (by decide +kernel)
private theorem add_three2 (f g h : ℕ → ℕ → ℕ → ℕ)
    (value : ∀ k < 1151, ∀ j < 2301-2*k, ∀ i < 7026-k-j, f k j i + g k j i = h k j i) :
    sumJets2 f + sumJets2 g = sumJets2 h := by
  unfold sumJets2
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i hi =>
    value k (mem_range.mp hk) j (mem_range.mp hj) i (mem_range.mp hi)
private theorem complement2 (k j : ℕ) (hk : k < 1151) (hj : j < 2301-2*k) :
    2300-(j+2*k)+(j+2*k)=2300 := by omega
private theorem index_add2 :
    sumJets2 (fun k j _ => 2300-(j+2*k)) + sumJets2 (fun k j _ => j+2*k)
      = sumJets2 (fun _ _ _ => 2300) :=
  add_three2 (fun k j _ => 2300-(j+2*k)) (fun k j _ => j+2*k) (fun _ _ _ => 2300)
    (fun k hk j hj _ _ => complement2 k j hk hj)
private theorem index_spent2 : sumJets2 (fun k j _ => j+2*k) = 11642468014500 := by
  simpa only [Nat.zero_mul, Nat.one_mul, Nat.add_zero, Nat.zero_add] using
    from_moment2 0 1 0 0 11642468014500 (by decide +kernel)
private theorem left_of_total2 {a b c u v : ℕ} (h : a+b=c) (hb : b=u) (hc : c=v+u) :
    a=v := by omega
theorem index_room2 : sumJets2 (fun k j _ => 2300-(j+2*k)) = 6261952540300 :=
  left_of_total2 (a := sumJets2 (fun k j _ => 2300-(j+2*k)))
    (b := sumJets2 (fun k j _ => j+2*k)) (c := sumJets2 (fun _ _ _ => 2300))
    (u := 11642468014500) (v := 6261952540300) index_add2 index_spent2
    (const_moment2 2300 (6261952540300+11642468014500) (by decide +kernel))
theorem seed_room : sumJets2 (fun _ _ _ => ∑ z ∈ range 15206, (15205 - z)) =
    899919887223993740 := by
  have reflect := Finset.sum_range_reflect (fun z : ℕ => z) 15206
  change (∑ z ∈ range 15206, (15205-z)) = ∑ z ∈ range 15206, z at reflect
  have subtotal : (∑ z ∈ range 15206, (15205-z)) = 115603615 :=
    reflect.trans ((Finset.sum_range_id 15206).trans (by decide))
  exact (congrArg (fun n : ℕ => sumJets2 (fun _ _ _ => n)) subtotal).trans
    (const_moment2 115603615 899919887223993740 (by decide +kernel))
theorem with_seed (f : ℕ → ℕ → ℕ → ℕ) :
    (∑ k ∈ range 1151, ∑ j ∈ range (2301-2*k), ∑ i ∈ range (7026-k-j),
       ∑ _z ∈ range 15206, f k j i) = 15206 * sumJets2 f := by
  simp only [sumJets2, Finset.sum_const, Finset.card_range, Nat.nsmul_eq_mul, Finset.mul_sum]
theorem sum_value_choices2 {k : ℕ} (hk : k ≤ 1150) :
    (∑ j ∈ Finset.range (2301 - 2*k), (7026 - k - j)) = (2301 - 2*k) * 5876 := by
  let n := 2301 - 2*k
  have hpair : (∑ j ∈ Finset.range n, (7026 - k - j)) +
      (∑ j ∈ Finset.range n, (7026 - k - (n - 1 - j))) = n * (5876 + 5876) := by
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _ ∈ Finset.range n, (5876 + 5876) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj' := Finset.mem_range.mp hj
        dsimp [n] at hj' ⊢
        omega
      _ = _ := by simp
  let s := ∑ j ∈ Finset.range n, (7026 - k - j)
  have hs : (∑ j ∈ Finset.range n, (7026 - k - (n - 1 - j))) = s :=
    Finset.sum_range_reflect (fun j => 7026 - k - j) n
  rw [hs, Nat.mul_add] at hpair
  change s + s = n * 5876 + n * 5876 at hpair
  change s = n * 5876
  omega
end R6993FatMoments2297
end


section
open K1 K1_13 K1_13_4 K1_13_4_2 K1_13_4_2_2 MvPolynomial
-- Adapted from Fast050.coeff_mem_capped for the 5160 bank shapes.
open ReedSolomon.HiddenDerivative
private theorem seedCoeff_apply (n : ℕ) (F : PhysicalRow) (e : PlaneExp) :
    (seedCoeff n F).coeff e = F.coeff (e.optionElim n) :=
  optionEquivLeft_coeff_coeff (Polynomial Geom) F n e
private theorem flatCoeff_apply (n : ℕ) (F : PhysicalRow) (e : Exp) :
    (flatCoeff n F).coeff e = (F.coeff (e.some.optionElim n)).coeff (e none) := by
  have h := optionEquivRight_coeff_coeff (flatCoeff n F) e.some (e none)
  rw [Finsupp.optionElim_some] at h
  change ((toRow (toRow.symm (seedCoeff n F))).coeff e.some).coeff (e none) = _ at h
  rw [AlgEquiv.apply_symm_apply, seedCoeff_apply] at h
  exact h.symm
private theorem coeff_mem_capped94 {b : Bank} {F : PhysicalRow} (hF : Caps (Low93Node5032.bankBox b) F) (n : ℕ) :
    flatCoeff n F ∈ Capped (Low93Node5032.bankBox b).b := by
  intro e he
  change e ∈ (flatCoeff n F).support at he
  have hc := MvPolynomial.mem_support_iff.mp he
  rw [flatCoeff_apply] at hc
  have hs : e.some.optionElim n ∈ F.support := MvPolynomial.mem_support_iff.mpr
    (fun h => hc (by rw [h, Polynomial.coeff_zero]))
  have hb := (le_weightedTotalDegree gradeWeight hs).trans hF.1
  have hj := (le_weightedTotalDegree indexWeight hs).trans hF.2.1
  have ht := (degreeOf_le_iff.mp hF.2.2.1) _ hs
  have heq : e.some.optionElim (e none) = e := Finsupp.optionElim_some e
  change e.weight gradeWeight ≤ (Low93Node5032.bankBox b).b ∧ e.weight indexWeight ≤ 2300 ∧
    e (some 2) ≤ 1150
  have hg (n : ℕ) : (e.some.optionElim n).weight gradeWeight = e.some.weight (fun _ => 1) := by
    unfold gradeWeight
    rw [Finsupp.weight_optionElim, zero_mul, zero_add]
  have hi (n : ℕ) : (e.some.optionElim n).weight indexWeight = e.some.weight Fin.val := by
    unfold indexWeight
    rw [Finsupp.weight_optionElim, zero_mul, zero_add]
  have hj' : (Low93Node5032.bankBox b).j = 2300 := by cases b <;> rfl
  have ht' : (Low93Node5032.bankBox b).t = 1150 := by cases b <;> rfl
  rw [hj'] at hj
  rw [ht'] at ht
  rw [hg] at hb
  rw [hi] at hj
  refine ⟨?_, ?_, ?_⟩
  · exact (congrArg (Finsupp.weight gradeWeight) heq).symm.le.trans ((hg (e none)).le.trans hb)
  · exact (congrArg (Finsupp.weight indexWeight) heq).symm.le.trans ((hi (e none)).le.trans hj)
  · simpa using ht
end

section Merged_R6960Low6993FatBank24000Defs
set_option Elab.async false
section
namespace Low6993FatBank24000
noncomputable section
open K1 (I K)
open K1_13 (Geom)
open K1_13_4 hiding firstOrder secondOrder firstCut secondCut mixedWeight MixedOrder PairOrders CommonPair
open scoped Polynomial BigOperators
abbrev seedCap : ℕ := 10690
def Caps27 {R : Type*} [CommSemiring R] (a : K1_13.Shape) (F : SeedRow R) : Prop :=
  Caps a F ∧ seedDegree F ≤ seedCap
end
end Low6993FatBank24000
end
end Merged_R6960Low6993FatBank24000Defs
section Merged_R6960Low6993FatBank24000Seed
set_option Elab.async false
section
namespace Low6993FatBank24000Seed
noncomputable section
open K1 K1_13 K1_13_4 K1_13_4_2 K1_13_4_2_2
open MvPolynomial
open Low6993FatBank24000 (Caps27)
open scoped Polynomial BigOperators
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open K1_13_4_2_2 (seedView seedCoeff flatCoeff coeff_mem_capped normalize normalize_mem_capped node_coeff toRow contactWeight_eq)
private theorem seedCoeff_eq_zero27 {F : PhysicalRow} (hS : seedDegree F ≤ 10690)
    {n : ℕ} (hn : 10690 < n) : seedCoeff n F = 0 := by
  have hdeg : (seedView F).natDegree ≤ 10690 := by
    simpa only [seedView, natDegree_optionEquivLeft, seedDegree] using hS
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hn)
private theorem mem_contact_of_origin_eq_zero27 {x v : Geom} {F : PhysicalRow}
    (hS : seedDegree F ≤ 10690)
    (h : ∀ n : Fin 10691, originAt 5160 (normalize x v (flatCoeff n F)) = 0) :
    F ∈ contactAt x v 5160 := by
  apply (mem_contactAt x v F 5160).mpr
  intro e
  let P := (backwardShift x v F).coeff (e.some.optionElim (e none))
  let E := Polynomial.taylorEquiv x
  have hE : E ((Polynomial.X - Polynomial.C x) ^ (5160 - 3 * e (some 0))) =
      Polynomial.X ^ (5160 - 3 * e (some 0)) := by
    have hX : E (Polynomial.X - Polynomial.C x) = Polynomial.X := by
      rw [map_sub]
      change Polynomial.taylor x Polynomial.X - Polynomial.taylor x (Polynomial.C x) = _
      simp
    rw [map_pow, hX]
  have hP : P = (backwardShift x v F).coeff e := by simp [P]
  rw [← hP, ← map_dvd_iff E, hE, Polynomial.X_pow_dvd_iff]
  intro i hi
  have hcoeff : E P =
      (toRow (shear (normalize x v (flatCoeff (e none) F)))).coeff e.some :=
    (node_coeff x v F (e none) e.some).symm
  rw [hcoeff]
  change ((optionEquivRight Geom (Fin 3) _).coeff e.some).coeff i = 0
  rw [optionEquivRight_coeff_coeff]
  by_cases hn : e none < 10691
  · have hz := congrArg (fun Q : Flat => Q.coeff (e.some.optionElim i)) (h ⟨e none, hn⟩)
    change (weightedTruncation contactWeight 5160
      (shear (normalize x v (flatCoeff (e none) F)))).coeff (e.some.optionElim i) = 0 at hz
    have hlt : (e.some.optionElim i).weight contactWeight < 5160 := by
      rw [contactWeight_eq]
      change i + 3 * e (some 0) < 5160
      omega
    rw [coeff_weightedTruncation] at hz
    simpa only [hlt, ite_true] using hz
  · have hz := seedCoeff_eq_zero27 hS (n := e none) (by omega)
    have hz' : flatCoeff (e none) F = 0 := by
      change toRow.symm (seedCoeff (e none) F) = 0
      rw [hz, map_zero]
    simp [hz']
private def nodeInput (b : Bank) (x v : Geom) (V : Submodule Geom PhysicalRow)
    (hcap : ∀ F ∈ V, Caps27 (Low93Node5032.bankBox b) F) (n : Fin 10691) : V →ₗ[Geom] Capped (Low93Node5032.bankBox b).b :=
  ((normalize x v).toLinearMap ∘ₗ flatCoeff n ∘ₗ V.subtype).codRestrict _
    (fun F => normalize_mem_capped (coeff_mem_capped94 (b := b) (hcap F F.2).1 n) x v)
private def nodeMap (b : Bank) (x v : Geom) (V : Submodule Geom PhysicalRow)
    (hcap : ∀ F ∈ V, Caps27 (Low93Node5032.bankBox b) F) : V →ₗ[Geom] (Fin 10691 → cappedRange (Low93Node5032.bankBox b).b 5160) :=
  LinearMap.pi fun n =>
    ((originAt 5160).domRestrict (Capped (Low93Node5032.bankBox b).b)).rangeRestrict ∘ₗ nodeInput b x v V hcap n
theorem codim_le_cappedRange27 (b : Bank) (x v : Geom) (V : Submodule Geom PhysicalRow)
    [Module.Finite Geom V] (hcap : ∀ F ∈ V, Caps27 (Low93Node5032.bankBox b) F) :
    codimIn V (contactAt x v 5160) ≤ 10691 * Module.finrank Geom (cappedRange (Low93Node5032.bankBox b).b 5160) := by
  let A := nodeMap b x v V hcap
  have hzero (F : A.ker) : (F.1 : PhysicalRow) ∈ contactAt x v 5160 := by
    apply mem_contact_of_origin_eq_zero27 (hcap F.1 F.1.2).2
    intro n
    have h := congrFun (LinearMap.mem_ker.mp F.2) n
    have hval := congrArg (fun z : cappedRange (Low93Node5032.bankBox b).b 5160 => z.val) h
    change originAt 5160 (normalize x v (flatCoeff n F.1.1)) = 0 at hval
    exact hval
  let f : A.ker →ₗ[Geom] ↥(V ⊓ contactAt x v 5160) :=
    (V.subtype ∘ₗ A.ker.subtype).codRestrict _ fun F => Submodule.mem_inf.mpr ⟨F.1.2, hzero F⟩
  have hf : Function.Injective f := by
    intro p q h
    apply Subtype.ext
    apply Subtype.ext
    have he := congrArg (fun s : ↥(V ⊓ contactAt x v 5160) => (s : PhysicalRow)) h
    exact he
  have hk := LinearMap.finrank_le_finrank_of_injective (f := f) hf
  have hr := Submodule.finrank_le A.range
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hr
  have hnull := LinearMap.finrank_range_add_finrank_ker (K := Geom)
    (V := ↥V) (V₂ := Fin 10691 → cappedRange (Low93Node5032.bankBox b).b 5160) A
  unfold codimIn
  omega
end
end Low6993FatBank24000Seed
end
section
namespace Low6993FatBank24000Seed
noncomputable section
open K1 K1_13 K1_13_4 K1_13_4_2 K1_13_4_2_2
open Low6993FatBank24000 (Caps27)
open scoped Polynomial BigOperators
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
theorem contact_bound27 : ∀ (b : Bank) (x v : Geom) (V : Submodule Geom PhysicalRow),
    Module.Finite Geom V → (∀ F ∈ V, Caps27 (Low93Node5032.bankBox b) F) →
    codimIn V (contactAt x v 5160) ≤ 10691 * Low93Node5032.nodeRank5032 b := by
  intro b x v V hV hcap
  let : Module.Finite Geom V := hV
  exact (codim_le_cappedRange27 b x v V hcap).trans
    (Nat.mul_le_mul_left _ (Low93Node5032.cappedRange_le_nodeRank5032 b))
end
end Low6993FatBank24000Seed
end
section
namespace Low6993FatBank24000Seed
noncomputable section
open K1 K1_13 K1_13_4 K1_13_4_2 K1_13_4_2_3
open Low6993FatBank24000 (Caps27)
open scoped Polynomial BigOperators
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open K1_13_4_2_3 (clearedTest clearedTest_apply)
open K1_13_4_2 (codim_inf_le codim_finset_inf_le codim_antitone dimension_of_debits)
def c2_27 : Prop :=
  ∀ (a : Shape) (α : Geom) (N D : (Polynomial Geom)), D ≠ 0 →
    N.natDegree ≤ 1 → D.natDegree ≤ 1 →
    let z₀ : GenericSeed := algebraMap (Polynomial Geom) GenericSeed N / algebraMap (Polynomial Geom) GenericSeed D
    ∃ p : ∀ q : Fin (a.b + 1), PhysicalRow →ₗ[Geom] (JetCoeff a q.val → (Polynomial Geom)),
      ∀ F : PhysicalRow, Caps27 a F →
        (∀ e ∈ (centered z₀ F).support, admissible a e) ∧
        ∀ (q : Fin (a.b + 1)) (c : JetCoeff a q.val),
          (p q F c).natDegree ≤ 10690 + (a.b - q.val) ∧
          algebraMap (Polynomial Geom) GenericSeed (p q F c) =
            (algebraMap (Polynomial Geom) GenericSeed D) ^ (a.b - q.val) *
              localCoeff a α q.val c (centered z₀ F)
end
end Low6993FatBank24000Seed
end
section
namespace Low6993FatBank24000Seed
noncomputable section
open K1 K1_13 K1_13_4 K1_13_4_2 K1_13_4_2_3 K1_13_4_2_3_2
open Low6993FatBank24000 (Caps27)
open scoped Polynomial BigOperators
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open K1_13_4_2_3_2 (cleared cleared_apply clearedFactor support_bounds grade_sub centered_admissible map_cleared seedMap grade)
private theorem cleared_degree27 {a : Shape} {α : Geom} {N D : (Polynomial Geom)}
    (hN : N.natDegree ≤ 1) (hD : D.natDegree ≤ 1) {F : PhysicalRow} (hF : Caps27 a F)
    (q : Fin (a.b + 1)) (c : JetCoeff a q.val) :
    (cleared a α N D q F c).natDegree ≤ 10690 + (a.b - q.val) := by
  classical
  rw [cleared_apply]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro m hm
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro k hk
  split
  next he =>
    apply (Polynomial.natDegree_smul_le _ _).trans
    obtain ⟨hB, _, _, _⟩ := support_bounds hF.1 hm
    have hU : m none ≤ 10690 :=
      (MvPolynomial.le_degreeOf_of_mem_support none hm).trans hF.2
    have hq := grade_sub hB (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) he
    have hn : (N ^ (m (some 0) - k)).natDegree ≤ m (some 0) - k :=
      Polynomial.natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left _ hN)
    have hd : (D ^ (a.b - grade m)).natDegree ≤ a.b - grade m :=
      Polynomial.natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left _ hD)
    calc
      _ ≤ (m none + (m (some 0) - k)) + (a.b - grade m) := by
        unfold clearedFactor
        apply Polynomial.natDegree_mul_le.trans
        apply Nat.add_le_add _ hd
        apply Polynomial.natDegree_mul_le.trans
        apply Nat.add_le_add _ hn
        exact (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le _)
      _ ≤ _ := by omega
  next => simp
theorem proof27 : c2_27 := by
  intro a α N D hD hNdeg hDdeg
  have hD' : seedMap D ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Geom) GenericSeed)).2 hD
  refine ⟨cleared a α N D, fun F hF => ⟨centered_admissible _ hF.1, ?_⟩⟩
  intro q c
  exact ⟨cleared_degree27 hNdeg hDdeg hF q c, map_cleared hD' hF.1 q c⟩
end
end Low6993FatBank24000Seed
end
end Merged_R6960Low6993FatBank24000Seed

section Merged_R6960Low6993FatBank32000Defs
set_option Elab.async false
section
namespace Low6993FatBank32000
noncomputable section
open K1 (I K)
open K1_13 (Geom)
open K1_13_4 hiding firstOrder secondOrder firstCut secondCut mixedWeight MixedOrder PairOrders CommonPair
open scoped Polynomial BigOperators
abbrev seedCap : ℕ := 15205
def Caps27 {R : Type*} [CommSemiring R] (a : K1_13.Shape) (F : SeedRow R) : Prop :=
  Caps a F ∧ seedDegree F ≤ seedCap
end
end Low6993FatBank32000
end
end Merged_R6960Low6993FatBank32000Defs
section Merged_R6960Low6993FatBank32000Seed
set_option Elab.async false
section
namespace Low6993FatBank32000Seed
noncomputable section
open K1 K1_13 K1_13_4 K1_13_4_2 K1_13_4_2_2
open MvPolynomial
open Low6993FatBank32000 (Caps27)
open scoped Polynomial BigOperators
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open K1_13_4_2_2 (seedView seedCoeff flatCoeff coeff_mem_capped normalize normalize_mem_capped node_coeff toRow contactWeight_eq)
private theorem seedCoeff_eq_zero27 {F : PhysicalRow} (hS : seedDegree F ≤ 15205)
    {n : ℕ} (hn : 15205 < n) : seedCoeff n F = 0 := by
  have hdeg : (seedView F).natDegree ≤ 15205 := by
    simpa only [seedView, natDegree_optionEquivLeft, seedDegree] using hS
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hn)
private theorem mem_contact_of_origin_eq_zero27 {x v : Geom} {F : PhysicalRow}
    (hS : seedDegree F ≤ 15205)
    (h : ∀ n : Fin 15206, originAt 5160 (normalize x v (flatCoeff n F)) = 0) :
    F ∈ contactAt x v 5160 := by
  apply (mem_contactAt x v F 5160).mpr
  intro e
  let P := (backwardShift x v F).coeff (e.some.optionElim (e none))
  let E := Polynomial.taylorEquiv x
  have hE : E ((Polynomial.X - Polynomial.C x) ^ (5160 - 3 * e (some 0))) =
      Polynomial.X ^ (5160 - 3 * e (some 0)) := by
    have hX : E (Polynomial.X - Polynomial.C x) = Polynomial.X := by
      rw [map_sub]
      change Polynomial.taylor x Polynomial.X - Polynomial.taylor x (Polynomial.C x) = _
      simp
    rw [map_pow, hX]
  have hP : P = (backwardShift x v F).coeff e := by simp [P]
  rw [← hP, ← map_dvd_iff E, hE, Polynomial.X_pow_dvd_iff]
  intro i hi
  have hcoeff : E P =
      (toRow (shear (normalize x v (flatCoeff (e none) F)))).coeff e.some :=
    (node_coeff x v F (e none) e.some).symm
  rw [hcoeff]
  change ((optionEquivRight Geom (Fin 3) _).coeff e.some).coeff i = 0
  rw [optionEquivRight_coeff_coeff]
  by_cases hn : e none < 15206
  · have hz := congrArg (fun Q : Flat => Q.coeff (e.some.optionElim i)) (h ⟨e none, hn⟩)
    change (weightedTruncation contactWeight 5160
      (shear (normalize x v (flatCoeff (e none) F)))).coeff (e.some.optionElim i) = 0 at hz
    have hlt : (e.some.optionElim i).weight contactWeight < 5160 := by
      rw [contactWeight_eq]
      change i + 3 * e (some 0) < 5160
      omega
    rw [coeff_weightedTruncation] at hz
    simpa only [hlt, ite_true] using hz
  · have hz := seedCoeff_eq_zero27 hS (n := e none) (by omega)
    have hz' : flatCoeff (e none) F = 0 := by
      change toRow.symm (seedCoeff (e none) F) = 0
      rw [hz, map_zero]
    simp [hz']
private def nodeInput (b : Bank) (x v : Geom) (V : Submodule Geom PhysicalRow)
    (hcap : ∀ F ∈ V, Caps27 (Low93Node5032.bankBox b) F) (n : Fin 15206) : V →ₗ[Geom] Capped (Low93Node5032.bankBox b).b :=
  ((normalize x v).toLinearMap ∘ₗ flatCoeff n ∘ₗ V.subtype).codRestrict _
    (fun F => normalize_mem_capped (coeff_mem_capped94 (b := b) (hcap F F.2).1 n) x v)
private def nodeMap (b : Bank) (x v : Geom) (V : Submodule Geom PhysicalRow)
    (hcap : ∀ F ∈ V, Caps27 (Low93Node5032.bankBox b) F) : V →ₗ[Geom] (Fin 15206 → cappedRange (Low93Node5032.bankBox b).b 5160) :=
  LinearMap.pi fun n =>
    ((originAt 5160).domRestrict (Capped (Low93Node5032.bankBox b).b)).rangeRestrict ∘ₗ nodeInput b x v V hcap n
theorem codim_le_cappedRange27 (b : Bank) (x v : Geom) (V : Submodule Geom PhysicalRow)
    [Module.Finite Geom V] (hcap : ∀ F ∈ V, Caps27 (Low93Node5032.bankBox b) F) :
    codimIn V (contactAt x v 5160) ≤ 15206 * Module.finrank Geom (cappedRange (Low93Node5032.bankBox b).b 5160) := by
  let A := nodeMap b x v V hcap
  have hzero (F : A.ker) : (F.1 : PhysicalRow) ∈ contactAt x v 5160 := by
    apply mem_contact_of_origin_eq_zero27 (hcap F.1 F.1.2).2
    intro n
    have h := congrFun (LinearMap.mem_ker.mp F.2) n
    have hval := congrArg (fun z : cappedRange (Low93Node5032.bankBox b).b 5160 => z.val) h
    change originAt 5160 (normalize x v (flatCoeff n F.1.1)) = 0 at hval
    exact hval
  let f : A.ker →ₗ[Geom] ↥(V ⊓ contactAt x v 5160) :=
    (V.subtype ∘ₗ A.ker.subtype).codRestrict _ fun F => Submodule.mem_inf.mpr ⟨F.1.2, hzero F⟩
  have hf : Function.Injective f := by
    intro p q h
    apply Subtype.ext
    apply Subtype.ext
    have he := congrArg (fun s : ↥(V ⊓ contactAt x v 5160) => (s : PhysicalRow)) h
    exact he
  have hk := LinearMap.finrank_le_finrank_of_injective (f := f) hf
  have hr := Submodule.finrank_le A.range
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hr
  have hnull := LinearMap.finrank_range_add_finrank_ker (K := Geom)
    (V := ↥V) (V₂ := Fin 15206 → cappedRange (Low93Node5032.bankBox b).b 5160) A
  unfold codimIn
  omega
end
end Low6993FatBank32000Seed
end
section
namespace Low6993FatBank32000Seed
noncomputable section
open K1 K1_13 K1_13_4 K1_13_4_2 K1_13_4_2_2
open Low6993FatBank32000 (Caps27)
open scoped Polynomial BigOperators
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
theorem contact_bound27 : ∀ (b : Bank) (x v : Geom) (V : Submodule Geom PhysicalRow),
    Module.Finite Geom V → (∀ F ∈ V, Caps27 (Low93Node5032.bankBox b) F) →
    codimIn V (contactAt x v 5160) ≤ 15206 * Low93Node5032.nodeRank5032 b := by
  intro b x v V hV hcap
  let : Module.Finite Geom V := hV
  exact (codim_le_cappedRange27 b x v V hcap).trans
    (Nat.mul_le_mul_left _ (Low93Node5032.cappedRange_le_nodeRank5032 b))
end
end Low6993FatBank32000Seed
end
section
namespace Low6993FatBank32000Seed
noncomputable section
open K1 K1_13 K1_13_4 K1_13_4_2 K1_13_4_2_3
open Low6993FatBank32000 (Caps27)
open scoped Polynomial BigOperators
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open K1_13_4_2_3 (clearedTest clearedTest_apply)
open K1_13_4_2 (codim_inf_le codim_finset_inf_le codim_antitone dimension_of_debits)
def c2_27 : Prop :=
  ∀ (a : Shape) (α : Geom) (N D : (Polynomial Geom)), D ≠ 0 →
    N.natDegree ≤ 1 → D.natDegree ≤ 1 →
    let z₀ : GenericSeed := algebraMap (Polynomial Geom) GenericSeed N / algebraMap (Polynomial Geom) GenericSeed D
    ∃ p : ∀ q : Fin (a.b + 1), PhysicalRow →ₗ[Geom] (JetCoeff a q.val → (Polynomial Geom)),
      ∀ F : PhysicalRow, Caps27 a F →
        (∀ e ∈ (centered z₀ F).support, admissible a e) ∧
        ∀ (q : Fin (a.b + 1)) (c : JetCoeff a q.val),
          (p q F c).natDegree ≤ 15205 + (a.b - q.val) ∧
          algebraMap (Polynomial Geom) GenericSeed (p q F c) =
            (algebraMap (Polynomial Geom) GenericSeed D) ^ (a.b - q.val) *
              localCoeff a α q.val c (centered z₀ F)
end
end Low6993FatBank32000Seed
end
section
namespace Low6993FatBank32000Seed
noncomputable section
open K1 K1_13 K1_13_4 K1_13_4_2 K1_13_4_2_3 K1_13_4_2_3_2
open Low6993FatBank32000 (Caps27)
open scoped Polynomial BigOperators
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open K1_13_4_2_3_2 (cleared cleared_apply clearedFactor support_bounds grade_sub centered_admissible map_cleared seedMap grade)
private theorem cleared_degree27 {a : Shape} {α : Geom} {N D : (Polynomial Geom)}
    (hN : N.natDegree ≤ 1) (hD : D.natDegree ≤ 1) {F : PhysicalRow} (hF : Caps27 a F)
    (q : Fin (a.b + 1)) (c : JetCoeff a q.val) :
    (cleared a α N D q F c).natDegree ≤ 15205 + (a.b - q.val) := by
  classical
  rw [cleared_apply]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro m hm
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro k hk
  split
  next he =>
    apply (Polynomial.natDegree_smul_le _ _).trans
    obtain ⟨hB, _, _, _⟩ := support_bounds hF.1 hm
    have hU : m none ≤ 15205 :=
      (MvPolynomial.le_degreeOf_of_mem_support none hm).trans hF.2
    have hq := grade_sub hB (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) he
    have hn : (N ^ (m (some 0) - k)).natDegree ≤ m (some 0) - k :=
      Polynomial.natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left _ hN)
    have hd : (D ^ (a.b - grade m)).natDegree ≤ a.b - grade m :=
      Polynomial.natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left _ hD)
    calc
      _ ≤ (m none + (m (some 0) - k)) + (a.b - grade m) := by
        unfold clearedFactor
        apply Polynomial.natDegree_mul_le.trans
        apply Nat.add_le_add _ hd
        apply Polynomial.natDegree_mul_le.trans
        apply Nat.add_le_add _ hn
        exact (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le _)
      _ ≤ _ := by omega
  next => simp
theorem proof27 : c2_27 := by
  intro a α N D hD hNdeg hDdeg
  have hD' : seedMap D ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Geom) GenericSeed)).2 hD
  refine ⟨cleared a α N D, fun F hF => ⟨centered_admissible _ hF.1, ?_⟩⟩
  intro q c
  exact ⟨cleared_degree27 hNdeg hDdeg hF q c, map_cleared hD' hF.1 q c⟩
end
end Low6993FatBank32000Seed
end
end Merged_R6960Low6993FatBank32000Seed

section Merged_R6960Low6993FatSlots
set_option Elab.async false
section
namespace Low6993FatSlots
noncomputable section
open K1 K1_13 K1_13_4
open K1_13_4_4 (capSpace mem_capSpace toGeneric_caps toGeneric_injective)
open Low6993Fat (Caps27 Source27)
open scoped Polynomial BigOperators
set_option maxHeartbeats 1000000
set_option maxRecDepth 1024
open K1_13_4_4 (Exponent slotExponent sum_index_choices sum_odds rank_le_coeffs sum_squares)
def topSlots (a : ℕ) : ℕ := 15206 * 5876 * (1151 - a)^2
def capSpace27 (a : Shape) : Submodule GenericX GenericRow :=
  capSpace a ⊓
  MvPolynomial.restrictWeightedDegree (Pi.single (none : SeedVar) 1) (Low6993Fat.seedCap a)
theorem mem_capSpace27 {a : Shape} {F : GenericRow} : F ∈ capSpace27 a ↔ Caps27 a F := by
  classical
  simp only [capSpace27, Submodule.mem_inf, mem_capSpace,
    MvPolynomial.mem_restrictWeightedDegree_iff_weightedTotalDegree_le,
    MvPolynomial.weightedTotalDegree_piSingle, Caps27, Low6993Fat.seedCap, seedDegree]
theorem seedDegree_toGeneric (F : PhysicalRow) : seedDegree (toGeneric F) = seedDegree F := by
  have hs : (toGeneric F).support = F.support :=
    MvPolynomial.support_map_of_injective F (IsFractionRing.injective (Polynomial Geom) GenericX)
  simp only [seedDegree, MvPolynomial.degreeOf_eq_sup, hs]
theorem toGeneric_caps27 {a : Shape} {F : PhysicalRow} (h : Caps27 a F) :
    Caps27 a (toGeneric F) :=
  ⟨toGeneric_caps h.1, by rw [seedDegree_toGeneric]; exact h.2⟩
def layerSpan {Γ s} (w : I → K) (P : PoleData Γ s) (L : ResidueChart P)
    (t : ℕ) : Submodule GenericX GenericRow :=
  Submodule.span GenericX {R | ∃ F, Source27 w P L Low93Node5032.box2 t F ∧ toGeneric F = R}
theorem layerSpan_caps {Γ s} {w : I → K} {P : PoleData Γ s} {L : ResidueChart P}
    {t : ℕ} {F : GenericRow} (hF : F ∈ layerSpan w P L t) : Caps27 Low93Node5032.box2 F := by
  apply mem_capSpace27.mp
  apply (Submodule.span_le.mpr ?_) hF
  rintro _ ⟨Q, hQ, rfl⟩
  exact mem_capSpace27.mpr (toGeneric_caps27 ⟨hQ.1.1, hQ.2⟩)
private def slotTuples (a : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (Finset.Ico a 1151).biUnion (fun k =>
    (Finset.range (2301 - 2*k)).biUnion (fun j =>
      (Finset.range (7026 - k - j)).biUnion (fun i =>
        (Finset.range 15206).image (fun z => (k, j, i, z)))))
private theorem tuples_card (a : ℕ) : (slotTuples a).card ≤ topSlots a := by
  unfold slotTuples
  calc
    _ ≤ ∑ k ∈ Finset.Ico a 1151, ∑ j ∈ Finset.range (2301 - 2*k),
        ∑ _ ∈ Finset.range (7026 - k - j), 15206 := by
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun k _ => ?_)
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j _ => ?_)
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ => ?_)
      exact Finset.card_image_le.trans_eq (Finset.card_range _)
    _ = topSlots a := by
      unfold topSlots
      simp only [Finset.sum_const, Finset.card_range, Nat.nsmul_eq_mul]
      calc
        _ = ∑ k ∈ Finset.Ico a 1151, (15206 * 5876) * (2301 - 2*k) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have hk' : k ≤ 1150 := by have h := (Finset.mem_Ico.mp hk).2; omega
          rw [← Finset.sum_mul, R6993FatMoments2297.sum_value_choices2 hk']
          ring
        _ = _ := by rw [← Finset.mul_sum, sum_index_choices]
private theorem exponent_mem {a : ℕ} {R : GenericRow} (hR : Caps27 Low93Node5032.box2 R)
    {m : Exponent} (hm : m ∈ R.support) (ha : a ≤ m (some 2)) :
    m ∈ (slotTuples a).image slotExponent := by
  classical
  have ht := (MvPolynomial.le_weightedTotalDegree
    (fun i : SeedVar => i.elim 0 (fun _ => 1)) hm).trans hR.1.1
  have hj := (MvPolynomial.le_weightedTotalDegree
    (fun i : SeedVar => i.elim 0 Fin.val) hm).trans hR.1.2.1
  have hz := (MvPolynomial.le_degreeOf_of_mem_support (none : SeedVar) hm).trans hR.2
  have hk := (MvPolynomial.le_degreeOf_of_mem_support (some 2 : SeedVar) hm).trans hR.1.2.2.1
  have htotal : m (some 0) + m (some 1) + m (some 2) ≤ 7025 := by
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fintype.sum_option,
      Fin.sum_univ_succ, Low93Node5032.box2, Nat.add_assoc] using ht
  have hindex : m (some 1) + 2 * m (some 2) ≤ 2300 := by
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fintype.sum_option,
      Fin.sum_univ_succ, Low93Node5032.box2, Nat.mul_comm] using hj
  change m (some 2) ≤ 1150 at hk
  change m none ≤ 15205 at hz
  refine Finset.mem_image.mpr ⟨(m (some 2), m (some 1), m (some 0), m none), ?_, ?_⟩
  · simp only [slotTuples, Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_range,
      Finset.mem_image]
    exact ⟨m (some 2), ⟨ha, by omega⟩, m (some 1), by omega, m (some 0), by omega,
      m none, by omega, rfl⟩
  · ext i
    cases i with
    | none => simp [slotExponent]
    | some i => fin_cases i <;> simp [slotExponent]
theorem count_symbols (a r : ℕ) (e : Fin r → GenericRow) (he : LinearIndependent GenericX e)
    (h : ∀ R ∈ Submodule.span GenericX (Set.range e),
      Caps27 Low93Node5032.box2 R ∧ (R ≠ 0 → a ≤ R.degreeOf (some 2))) :
    r ≤ topSlots a := by
  have hc := rank_le_coeffs ((slotTuples a).image slotExponent) e he (by
    intro R hR hn
    obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup R.support
      (MvPolynomial.support_nonempty.mpr hn) (fun u => u (some 2))
    have hdeg := (h R hR).2 hn
    rw [MvPolynomial.degreeOf_eq_sup, hmax] at hdeg
    exact ⟨m, exponent_mem (h R hR).1 hm hdeg, MvPolynomial.mem_support_iff.mp hm⟩)
  exact hc.trans (Finset.card_image_le.trans (tuples_card a))
theorem count_layer {Γ s} {w : I → K} {P : PoleData Γ s}
    {L : ResidueChart P} {a r t : ℕ}
    (hb : ∃ e : Fin r → GenericRow, LinearIndependent GenericX e ∧
      ∀ i, e i ∈ layerSpan w P L t)
    (hdeg : ∀ R ∈ layerSpan w P L t, R ≠ 0 → a ≤ R.degreeOf (some 2)) :
    r ≤ topSlots a := by
  obtain ⟨e, he, hs⟩ := hb
  have hspan : Submodule.span GenericX (Set.range e) ≤ layerSpan w P L t :=
    Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hs i)
  exact count_symbols a r e he (fun R hR => ⟨layerSpan_caps (hspan hR), hdeg R (hspan hR)⟩)
theorem slot_sum : (∑ k ∈ Finset.range 1150, topSlots (1 + k)) = 45356058370867400 := by
  have hs : (∑ k ∈ Finset.range 1150, topSlots (1 + k)) =
      (15206 * 5876) * ∑ k ∈ Finset.range 1150, (1150 - k)^2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    have hk : 1151 - (1 + k) = 1150 - k := by omega
    rw [topSlots, hk]
  rw [hs]
  have hsquare : (∑ k ∈ Finset.range 1150, (1150 - k)^2) = 507619775 := by
    have h := sum_squares 1150
    omega
  rw [hsquare]
end
end Low6993FatSlots
end
end Merged_R6960Low6993FatSlots
section Merged_R6960Low6993FatFactors
set_option Elab.async false
section
namespace Low6993FatFactors
noncomputable section
open Polynomial K1 K1_13
open K1_13_4 (ResidueChart PhysicalRow GenericX GenericRow Source toGeneric)
open K1_13_4_4_1 (Exponent polePower weight)
open K1_13_4 (SeedVar seedDegree)
open scoped BigOperators
open K1_13_4_4_1 (bank mem_bank boundary below_boundary independent_generic)
open K1_13_4_4_1 (endpoint)
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
def seedSpace : Submodule Geom PhysicalRow :=
  (MvPolynomial.restrictWeightedDegree (Pi.single (none : SeedVar) 1) 15205).restrictScalars Geom
theorem mem_seedSpace {F : PhysicalRow} : F ∈ seedSpace ↔ seedDegree F ≤ 15205 := by
  simp only [seedSpace, Submodule.restrictScalars_mem,
    MvPolynomial.mem_restrictWeightedDegree_iff_weightedTotalDegree_le,
    MvPolynomial.weightedTotalDegree_piSingle, seedDegree]
end
end Low6993FatFactors
end
section
namespace Low6993FatQuotient
noncomputable section
open K1 K1_13
open K1_13_4 hiding secondCut
open K1_13_4_4 (Exponent slotExponent rank_le_coeffs multiples mem_multiples weighted_pow)
open Low6993Fat (Caps27)
open Low6993FatSlots (layerSpan layerSpan_caps)
open MvPolynomial
open scoped BigOperators
@[irreducible] def tuples (b j k u : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (Finset.range (1151-k)).biUnion (fun a =>
    (Finset.range (2301-j-2*a)).biUnion (fun q =>
      (Finset.range (7026-b-a-q)).biUnion (fun i =>
        (Finset.range (15206-u)).image (fun z => (a,q,i,z)))))
private theorem exponent_mem {b j k u : ℕ} {m : Exponent}
    (hB : b + (m (some 0) + m (some 1) + m (some 2)) ≤ 7025)
    (hJ : j + (m (some 1) + 2 * m (some 2)) ≤ 2300)
    (hT : k + m (some 2) ≤ 1150)
    (hU : u + m none ≤ 15205) :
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
    {n : ℕ} (hc : Caps27 Low93Node5032.box2 (D^n*Q)) :
    n * jetTotal D + jetTotal Q ≤ 7025 ∧
    n * jetIndex D + jetIndex Q ≤ 2300 ∧
    n * D.degreeOf (some 2) + Q.degreeOf (some 2) ≤ 1150 ∧
    n * seedDegree D + seedDegree Q ≤ 15205 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [Low93Node5032.box2, jetTotal, quotient_degree _ hD hQ] using hc.1.1
  · simpa only [Low93Node5032.box2, jetIndex, quotient_degree _ hD hQ] using hc.1.2.1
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
      ∑ k ∈ Finset.range 1151, ∑ j ∈ Finset.range (2301-2*k),
        ∑ i ∈ Finset.range (7026-k-j), ∑ z ∈ Finset.range 15206, F (k,j,i,z) := by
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
    (hB : m (some 0) + m (some 1) + m (some 2) ≤ 7025)
    (hJ : m (some 1) + 2 * m (some 2) ≤ 2300)
    (hT : m (some 2) ≤ 1150) (hU : m none ≤ 15205) :
    m ∈ axisBox.image slotExponent := by
  unfold axisBox
  exact exponent_mem (b := 0) (j := 0) (k := 0) (u := 0) (m := m)
    (by simpa only [Nat.zero_add] using hB) (by simpa only [Nat.zero_add] using hJ)
    (by simpa only [Nat.zero_add] using hT) (by simpa only [Nat.zero_add] using hU)
/-
A simultaneous quotient count. Shifting the jet-index coordinate by a and
removing d total positions preserves a rectangular seed interval of length
15206-u. The identity for the remaining jet slots uses the fact d ≤ 4725.
The top-derivative specialization is adapted from Mahmoud514, PR 812.
-/
open K1_13_4_4 (sum_index_choices)
def jointSlots (a d u : ℕ) := (15206-u) * (5876 - d) * (1151-a)^2
private def jointTuples (a d u : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (Finset.Ico a 1151).biUnion (fun k =>
    (Finset.range (2301 - 2*k)).biUnion (fun j =>
      (Finset.range (7026 - k - j - d)).biUnion (fun i =>
        (Finset.range (15206-u)).image (fun z => (k, j, i, z)))))
private theorem slice_card {k d : ℕ} (hk : k ≤ 1150) (hd : d ≤ 4725) :
    (∑ j ∈ Finset.range (2301 - 2*k), (7026 - k - j - d)) =
      (2301 - 2*k) * (5876 - d) := by
  apply Nat.add_right_cancel (m := (2301 - 2*k) * d)
  rw [← Nat.mul_add, Nat.sub_add_cancel (show d ≤ 5876 by omega), ← R6993FatMoments2297.sum_value_choices2 hk]
  conv_lhs =>
    rhs
    rw [← Finset.card_range (2301 - 2*k), ← Nat.nsmul_eq_mul, ← Finset.sum_const]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j hj => by
    have := Finset.mem_range.mp hj
    omega
private theorem joint_card (a d u : ℕ) (hd : d ≤ 4725) :
    (jointTuples a d u).card ≤ jointSlots a d u := by
  unfold jointTuples
  calc
    _ ≤ ∑ k ∈ Finset.Ico a 1151, ∑ j ∈ Finset.range (2301 - 2*k),
        ∑ _ ∈ Finset.range (7026 - k - j - d), (15206-u) := by
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun k _ => ?_)
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j _ => ?_)
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ => ?_)
      exact Finset.card_image_le.trans_eq (Finset.card_range _)
    _ = jointSlots a d u := by
      unfold jointSlots
      simp only [Finset.sum_const, Finset.card_range, Nat.nsmul_eq_mul]
      calc
        _ = ∑ k ∈ Finset.Ico a 1151, ((15206-u) * (5876-d)) * (2301 - 2*k) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have hk' : k ≤ 1150 := by have h := (Finset.mem_Ico.mp hk).2; omega
          rw [← Finset.sum_mul, slice_card hk' hd]
          ring
        _ = _ := by rw [← Finset.mul_sum, sum_index_choices]

theorem joint_rank {Γ s} {w : I → K} {P : PoleData Γ s} {L : ResidueChart P}
    {t r n a d u : ℕ} {D : GenericRow} (hD : D ≠ 0)
    (hb : ∃ v : Fin r → GenericRow, LinearIndependent GenericX v ∧
      ∀ i, v i ∈ layerSpan w P L t)
    (hdvd : layerSpan w P L t ≤ multiples (D ^ n))
    (hB : a + d ≤ n * jetTotal D) (hJ : 2*a ≤ n * jetIndex D)
    (hS : u ≤ n*seedDegree D) (hd : d ≤ 4725) :
    r ≤ jointSlots a d u := by
  classical
  obtain ⟨q, hli, hmap⟩ := independent_quotients hb hdvd
  let pack (x : ℕ × ℕ × ℕ × ℕ) := slotExponent (x.1 - a, x.2)
  refine (rank_le_coeffs ((jointTuples a d u).image pack) q hli ?_).trans
    (Finset.card_image_le.trans (joint_card a d u hd))
  intro Q hQ hn
  obtain ⟨m, hm⟩ := support_nonempty.mpr hn
  have ⟨Qb, Qj, Qk, Qu⟩ := quotient_caps hD hn (layerSpan_caps (hmap Q hQ))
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
      ∀ i, u i ∈ layerSpan w P L t)
    (hdvd : layerSpan w P L t ≤ multiples (D ^ n))
    (v : SeedVar → ℕ) (V : ℕ)
    (fit : ∀ R : GenericRow, Caps27 Low93Node5032.box2 R → R.weightedTotalDegree v ≤ V) :
    r ≤ (axisBox.filter (fun x => n * D.weightedTotalDegree v + axisWeight v x ≤ V)).card := by
  classical
  obtain ⟨q, hli, hmap⟩ := independent_quotients hb hdvd
  let good := axisBox.filter (fun x => n * D.weightedTotalDegree v + axisWeight v x ≤ V)
  apply (rank_le_coeffs (good.image slotExponent) q hli ?_).trans Finset.card_image_le
  intro Q hQ hn
  obtain ⟨m, hm⟩ := support_nonempty.mpr hn
  have hcap := layerSpan_caps (hmap Q hQ)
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
end Low6993FatQuotient
end
section
namespace Low6993FatFactors
noncomputable section
open K1 K1_13
open K1_13_4 hiding secondCut mixedWeight CommonPair
open K1_13_4_4 (FactorsFor factorProduct)
open Low6993Fat (CommonPair Caps27)
open scoped Polynomial BigOperators
open K1_13_4_4 (pureEval pureEval_section pure_degree_le caps_of_dvd)
private theorem seed_of_dvd {F Q : GenericRow} {cap : ℕ} (hF : F ≠ 0) (hs : seedDegree F ≤ cap)
    (hQ : Q ∣ F) : seedDegree Q ≤ cap := by
  simpa only [seedDegree, MvPolynomial.weightedTotalDegree_piSingle] using
    (MvPolynomial.weightedTotalDegree_le_of_dvd (Pi.single (none : SeedVar) 1) hQ hF).trans
      (by simpa only [seedDegree, MvPolynomial.weightedTotalDegree_piSingle] using hs)
theorem factor_pair27 (allow:ℕ)
    (F G : GenericRow) (hF : F ≠ 0) (hG : G ≠ 0)
    (hFCap : Caps27 Low93Node5032.box1 F) (hGCap : Caps27 Low93Node5032.box2 G)
    (hfixed : ∀ A, FactorsFor false A → (∀ f ∈ A, f ∣ F ∧ f ∣ G) →
      jetTotal (factorProduct A) ≤ 64 ∧ jetIndex (factorProduct A) ≤ 17)
    (hmoving : ∀ A, FactorsFor true A → (∀ f ∈ A, f ∣ F ∧ f ∣ G) →
      jetTotal (factorProduct A) ≤ 9 ∧ jetIndex (factorProduct A) ≤ 2 ∧
      seedDegree (factorProduct A) ≤ 45 ∧
      jetTotal (factorProduct A) * seedDegree (factorProduct A) ≤ 136 ∧
      (2 * jetIndex (factorProduct A) + 1) * seedDegree (factorProduct A) ≤ 87 ∧
      ((∀ f ∈ A, f.degreeOf (some 2) = 0) ∨
        (0 < allow ∧ jetTotal (factorProduct A) ≤ 4 ∧ seedDegree (factorProduct A) ≤ 10 ∧ Koala6992.Top94 (Low6993Fat.topPay allow) (jetTotal (factorProduct A)) (seedDegree (factorProduct A))))) :
    Nonempty (CommonPair F G allow) := by
  classical
  let _ : StrongNormalizationMonoid GenericRow :=
    UniqueFactorizationMonoid.strongNormalizationMonoid
  let _ : GCDMonoid GenericRow := UniqueFactorizationMonoid.toGCDMonoid GenericRow
  let g := gcd F G
  have hg : g ≠ 0 := gcd_ne_zero_of_left hF
  let N := UniqueFactorizationMonoid.normalizedFactors g
  let A := N.toFinset
  let pureFactors := A.filter (fun f => jetTotal f = 0)
  let jetFactors := A.filter (fun f => ¬ jetTotal f = 0)
  let fixed := jetFactors.filter (fun f => seedDegree f = 0)
  let moving := jetFactors.filter (fun f => ¬ seedDegree f = 0)
  let powCount : GenericRow → ℕ := N.count
  let pure : (Polynomial GenericX) := ∏ f ∈ pureFactors, (pureEval f) ^ powCount f
  have hpure : pureSeed pure = ∏ f ∈ pureFactors, f ^ powCount f := by
    let φ : (Polynomial GenericX) →+* GenericRow :=
      Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X none)
    change φ (∏ f ∈ pureFactors, (pureEval f) ^ powCount f) = _
    rw [map_prod]
    refine Finset.prod_congr rfl fun f hf => ?_
    rw [map_pow]
    exact congrArg (fun R => R ^ powCount f)
      (pureEval_section (Finset.mem_filter.mp hf).2)
  let D := pureSeed pure * (∏ f ∈ fixed, f ^ powCount f) * (∏ f ∈ moving, f ^ powCount f)
  have hD : Associated D g := by
    suffices D = N.prod by
      rw [this]
      exact UniqueFactorizationMonoid.prod_normalizedFactors hg
    change pureSeed pure * (∏ f ∈ fixed, f ^ powCount f) *
      (∏ f ∈ moving, f ^ powCount f) = _
    rw [hpure, mul_assoc]
    unfold fixed moving
    rw [Finset.prod_filter_mul_prod_filter_not]
    unfold pureFactors jetFactors
    rw [Finset.prod_filter_mul_prod_filter_not]
    exact (Finset.prod_multiset_count N).symm
  have hDne : D ≠ 0 := ne_zero_of_dvd_ne_zero hg hD.dvd
  have hDF : D ∣ F := hD.dvd.trans (gcd_dvd_left F G)
  have hDG : D ∣ G := hD.dvd.trans (gcd_dvd_right F G)
  obtain ⟨F', hF'⟩ := hDF
  obtain ⟨G', hG'⟩ := hDG
  have hl : F' ≠ 0 := right_ne_zero_of_mul (hF' ▸ hF)
  have hr : G' ≠ 0 := right_ne_zero_of_mul (hG' ▸ hG)
  have hrel : IsRelPrime F' G' := by
    intro d hdF hdG
    have hdF' : D * d ∣ F := hF' ▸ mul_dvd_mul_left D hdF
    have hdG' : D * d ∣ G := hG' ▸ mul_dvd_mul_left D hdG
    have hd := (dvd_gcd hdF' hdG').trans hD.symm.dvd
    apply isUnit_of_dvd_one
    exact (mul_dvd_mul_iff_left hDne).mp (by simpa only [mul_one] using hd)
  have hcommon (f : GenericRow) (hf : f ∈ A) : f ∣ F ∧ f ∣ G := by
    have hfg : f ∣ g := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors
      (Multiset.mem_toFinset.mp hf)
    exact ⟨hfg.trans (gcd_dvd_left F G), hfg.trans (gcd_dvd_right F G)⟩
  have hmake (b : Bool) (B : Finset GenericRow) (hBA : B ⊆ A)
      (hj : ∀ f ∈ B, 0 < jetTotal f)
      (hs : ∀ f ∈ B, if b then 0 < seedDegree f else seedDegree f = 0) :
      FactorsFor b B := by
    refine ⟨?_, ?_, hj, hs⟩
    · intro f hf q hq hne hassoc
      exact hne (UniqueFactorizationMonoid.mem_normalizedFactors_eq_of_associated
        (Multiset.mem_toFinset.mp (hBA hf)) (Multiset.mem_toFinset.mp (hBA hq)) hassoc)
    · intro f hf
      exact UniqueFactorizationMonoid.irreducible_of_normalized_factor _
        (Multiset.mem_toFinset.mp (hBA hf))
  have hfixedA : fixed ⊆ A := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hmovingA : moving ⊆ A := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hfix := hmake false fixed hfixedA
    (fun _ hf => Nat.pos_of_ne_zero (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2)
    (fun _ hf => (Finset.mem_filter.mp hf).2)
  have hmov := hmake true moving hmovingA
    (fun _ hf => Nat.pos_of_ne_zero (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2)
    (fun _ hf => Nat.pos_of_ne_zero (Finset.mem_filter.mp hf).2)
  obtain ⟨hft, hfi⟩ := hfixed fixed hfix (fun f hf => hcommon f (hfixedA hf))
  obtain ⟨hmt, hmi, hms, hmp, hmq, hlow⟩ := hmoving moving hmov (fun f hf => hcommon f (hmovingA hf))
  have hpureF : pureSeed pure ∣ F :=
    (show pureSeed pure ∣ D by
      exact ⟨_, mul_assoc _ _ _⟩).trans ⟨F', hF'⟩
  have hpure_ne : pure ≠ 0 := by
    intro hz
    apply hDne
    simp [D, hz, pureSeed]
  refine ⟨{
    fixed := fixed
    moving := moving
    pure := pure
    exponent := powCount
    left := F'
    right := G'
    pure_ne := hpure_ne
    pure_degree := (pure_degree_le hF hpureF).trans (hFCap.2.trans (by decide))
    fixed_kind := fun f hf => ⟨hfix.irreducible f hf, hfix.jets f hf, hfix.seed f hf⟩
    moving_kind := fun f hf => ⟨hmov.irreducible f hf, hmov.jets f hf, hmov.seed f hf⟩
    moving_cases := hlow
    fixed_total := hft
    fixed_index := hfi
    moving_total := hmt
    moving_index := hmi
    moving_seed := hms
    moving_total_seed := hmp
    moving_index_seed := hmq
    left_eq := hF'
    right_eq := hG'
    left_ne := hl
    right_ne := hr
    proper := hrel
    left_caps := ⟨caps_of_dvd hF hFCap.1 ⟨D, hF'.trans (mul_comm _ _)⟩, seed_of_dvd hF hFCap.2 ⟨D, hF'.trans (mul_comm _ _)⟩⟩
    right_caps := ⟨caps_of_dvd hG hGCap.1 ⟨D, hG'.trans (mul_comm _ _)⟩, seed_of_dvd hG hGCap.2 ⟨D, hG'.trans (mul_comm _ _)⟩⟩
  }⟩
end
end Low6993FatFactors
end
end Merged_R6960Low6993FatFactors

section Merged_R6960Low6993FatEliminate
set_option Elab.async false
section
namespace Low6993Fat
noncomputable section
open K1_13 Polynomial
open K1_13_4 hiding firstOrder secondOrder firstCut secondCut mixedWeight MixedOrder PairOrders CommonPair
open scoped BigOperators
set_option maxRecDepth 4000
def seedResultant27 (F G : GenericRow) : Lower :=
  Polynomial.resultant (asSeedPoly F) (asSeedPoly G) 10690 15205
theorem mixedOrder_pad {F : GenericRow} {z : GenericX} {y : Fin 3 → GenericX}
    {d : ℕ} (a : (Polynomial Geom)) (h : MixedOrder F z y d) :
    MixedOrder (pad F a) z y d := by
  classical
  intro m hm
  rw [pad, map_mul] at hm
  obtain ⟨u, hu, v, _, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm)
  exact (h u hu).trans (by rw [mixedWeight_add]; exact Nat.le_add_right _ _)
end
end Low6993Fat
end
end Merged_R6960Low6993FatEliminate
section Merged_Low6993FatPadding
set_option Elab.async false
section
namespace Low6993Fat
noncomputable section
open K1_13 K1_13_4 Polynomial
open scoped Polynomial BigOperators Pointwise
set_option maxRecDepth 4000
set_option maxHeartbeats 1000000
open K1_13_4_6 (Fiber toFiber embedConstant toFiber_injective coprime_in_fiber exists_constant_nonroot coprime_linear asSeedPoly_ne_zero deg deg_pad_coeff deg_resultant)
structure PaddedPair27 (F G : GenericRow) where
  a : (Polynomial Geom)
  b : (Polynomial Geom)
  degree_left : (asSeedPoly (pad F a)).natDegree = 10690
  degree_right : (asSeedPoly (pad G b)).natDegree = 15205
  nonzero : seedResultant27 (pad F a) (pad G b) ≠ 0
  total : (seedResultant27 (pad F a) (pad G b)).totalDegree ≤ 181577865
  index : lowerIndex (seedResultant27 (pad F a) (pad G b)) ≤ 59558500
  keeps_order : ∀ z y, PairOrders F G z y → PairOrders (pad F a) (pad G b) z y
private theorem pad_degree27 {cap : ℕ} (F : GenericRow) (hF : F ≠ 0)
    (hcap : seedDegree F ≤ cap) (a : Geom) :
    (asSeedPoly (pad F (((Polynomial.X : (Polynomial Geom)) - C a) ^
      (cap - (asSeedPoly F).natDegree)))).natDegree = cap := by
  have hcap' : (asSeedPoly F).natDegree ≤ cap := by
    simpa only [asSeedPoly, MvPolynomial.natDegree_optionEquivLeft, seedDegree] using hcap
  rw [K1_13_4_6.asSeedPoly_pad, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
    natDegree_mul (asSeedPoly_ne_zero hF) (pow_ne_zero _ (X_sub_C_ne_zero _)),
    natDegree_pow, natDegree_X_sub_C, mul_one, Nat.add_sub_of_le hcap']
theorem padding_exists27 {F G : GenericRow} (hF : F ≠ 0) (hG : G ≠ 0)
    (hfg : IsRelPrime F G) (hf : seedDegree F ≤ 10690) (hg : seedDegree G ≤ 15205) :
    ∃ a b : (Polynomial Geom), (asSeedPoly (pad F a)).natDegree = 10690 ∧
      (asSeedPoly (pad G b)).natDegree = 15205 ∧ seedResultant27 (pad F a) (pad G b) ≠ 0 := by
  classical
  let f := (asSeedPoly F).map toFiber
  let g := (asSeedPoly G).map toFiber
  have hf0 : f ≠ 0 := (Polynomial.map_ne_zero_iff toFiber_injective).mpr (asSeedPoly_ne_zero hF)
  have hg0 : g ≠ 0 := (Polynomial.map_ne_zero_iff toFiber_injective).mpr (asSeedPoly_ne_zero hG)
  have hcop : IsCoprime f g := by
    apply coprime_in_fiber (asSeedPoly_ne_zero hF)
    intro d hdf hdg
    let e := MvPolynomial.optionEquivLeft GenericX (Fin 3)
    have hu : IsUnit (e.symm d) :=
      hfg (by simpa [e, asSeedPoly] using map_dvd e.symm.toRingHom hdf)
        (by simpa [e, asSeedPoly] using map_dvd e.symm.toRingHom hdg)
    have he := hu.map e.toRingHom
    change IsUnit (e (e.symm d)) at he
    rwa [e.apply_symm_apply] at he
  obtain ⟨a, ha, _⟩ := exists_constant_nonroot g hg0 ∅
  obtain ⟨b, hb, hba⟩ := exists_constant_nonroot f hf0 {toFiber (embedConstant a)}
  let p := ((Polynomial.X : (Polynomial Geom)) - C a) ^ (10690 - (asSeedPoly F).natDegree)
  let q := ((Polynomial.X : (Polynomial Geom)) - C b) ^ (15205 - (asSeedPoly G).natDegree)
  have hp : (asSeedPoly (pad F p)).natDegree = 10690 := pad_degree27 F hF hf a
  have hq : (asSeedPoly (pad G q)).natDegree = 15205 := pad_degree27 G hG hg b
  refine ⟨p, q, hp, hq, ?_⟩
  have hab : toFiber (embedConstant a) ≠ toFiber (embedConstant b) := by
    simpa using (Finset.notMem_singleton.mp hba).symm
  have hpad : IsCoprime ((asSeedPoly (pad F p)).map toFiber)
      ((asSeedPoly (pad G q)).map toFiber) := by
    simp only [K1_13_4_6.asSeedPoly_pad, Polynomial.map_mul, p, q, Polynomial.map_pow, Polynomial.map_sub,
      Polynomial.map_X, Polynomial.map_C]
    exact (hcop.mul_right (coprime_linear f hb).symm.pow_right).mul_left
      ((coprime_linear g ha).pow_left.mul_right
        (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hab).isUnit).pow)
  have hn := resultant_ne_zero _ _ hpad
  rw [natDegree_map_eq_of_injective toFiber_injective,
    natDegree_map_eq_of_injective toFiber_injective, hp, hq, resultant_map_map] at hn
  intro hz
  exact hn ((congrArg toFiber hz).trans (map_zero _))
theorem padded27 {F G : GenericRow} (hF : F ≠ 0) (hG : G ≠ 0) (hp : IsRelPrime F G)
    (hf : Low6993Fat.Caps27 Low93Node5032.box1 F) (hg : Low6993Fat.Caps27 Low93Node5032.box2 G) :
    Nonempty (PaddedPair27 F G) := by
  obtain ⟨a, b, ha, hb, hn⟩ := padding_exists27 hF hG hp (hf.2.trans (by decide)) (hg.2.trans (by decide))
  refine ⟨⟨a, b, ha, hb, hn, ?_, ?_, ?_⟩⟩
  · have h := deg_resultant (1 : Fin 3 → ℕ) (asSeedPoly (pad F a)) (asSeedPoly (pad G b))
      10690 15205 7003 7025 (fun i => (deg_pad_coeff _ F a i).trans hf.1.1)
      (fun i => (deg_pad_coeff _ G b i).trans hg.1.1)
    simpa only [MvPolynomial.weightedTotalDegree_one, seedResultant27] using h.trans_eq (by norm_num)
  · have h := deg_resultant Fin.val (asSeedPoly (pad F a)) (asSeedPoly (pad G b))
      10690 15205 2300 2300 (fun i => (deg_pad_coeff _ F a i).trans hf.1.2.1)
      (fun i => (deg_pad_coeff _ G b i).trans hg.1.2.1)
    simpa only [MvPolynomial.weightedTotalDegree, Finsupp.weight_apply, Nat.nsmul_eq_mul,
      Nat.mul_comm, lowerIndex, seedResultant27, ← Nat.mul_add] using h.trans_eq (by norm_num)
  · intro z y h
    exact ⟨mixedOrder_pad a h.1, mixedOrder_pad b h.2⟩
end
end Low6993Fat
end
end Merged_Low6993FatPadding
#print axioms Low6993FatBank24000Seed.contact_bound27
#print axioms Low6993FatBank32000Seed.contact_bound27
#print axioms Low6993FatFactors.factor_pair27
#print axioms Low6993Fat.padded27

section Low6994PolePower2Section
set_option autoImplicit false
set_option Elab.async false
namespace Low6994PolePower2
noncomputable section
open Polynomial K1 K1_13 K1_13_4 K1_13_4_4_1
open K1_13_4_4 (toGeneric_injective)
open scoped BigOperators
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

abbrev polePower2 : ℕ := Low93Node5032.box2.b + Low93Node5032.box2.j

private def boundaryDegree2 (h t : ℕ) (m : Exponent) : ℕ :=
  t + polePower2 * h - weight h m

def boundary2 (h t : ℕ) : PhysicalRow →ₗ[Geom] (Exponent → Geom) :=
  LinearMap.pi fun m => (Polynomial.lcoeff Geom (boundaryDegree2 h t m)).comp
    ((MvPolynomial.lcoeff (Polynomial Geom) m).restrictScalars Geom)

private theorem boundary2_apply (h t : ℕ) (F : PhysicalRow) (m : Exponent) :
    boundary2 h t F m = (F.coeff m).coeff (boundaryDegree2 h t m) := rfl

theorem below_boundary2 {h t : ℕ} {F : PhysicalRow}
    (hF : TrueCut h (t + polePower2 * h) F) (hz : boundary2 h t F = 0)
    (m : Exponent) (hm : m ∈ F.support) :
    (F.coeff m).natDegree + weight h m < t + polePower2 * h := by
  have hle : (F.coeff m).natDegree + weight h m ≤ t + polePower2 * h := hF m hm
  by_contra! hn
  have heq : (F.coeff m).natDegree = boundaryDegree2 h t m := by
    unfold boundaryDegree2
    omega
  have h := congrFun hz m
  rw [boundary2_apply, ← heq, coeff_natDegree] at h
  exact (leadingCoeff_ne_zero.mpr (MvPolynomial.mem_support_iff.mp hm)) h

theorem independent_generic2 {ι : Type*} [Fintype ι] {h t : ℕ} (e : ι → PhysicalRow)
    (hcut : ∀ i, TrueCut h (t + polePower2 * h) (e i))
    (he : LinearIndependent Geom (fun i => boundary2 h t (e i))) :
    LinearIndependent GenericX (fun i => toGeneric (e i)) := by
  apply (LinearIndependent.iff_fractionRing (Polynomial Geom) GenericX).mp
  let f : PhysicalRow →ₗ[(Polynomial Geom)] GenericRow :=
    (MvPolynomial.mapAlgHom (Algebra.ofId (Polynomial Geom) GenericX)).toLinearMap
  suffices hi : LinearIndependent (Polynomial Geom) e from
    hi.map' f (LinearMap.ker_eq_bot.mpr toGeneric_injective)
  classical
  rw [Fintype.linearIndependent_iff] at he ⊢
  intro c hc j
  by_contra hj
  let n := Finset.univ.sup (fun i => (c i).natDegree)
  have hn (i : ι) : (c i).natDegree ≤ n :=
    Finset.le_sup (f := fun i => (c i).natDegree) (Finset.mem_univ i)
  have hd (i : ι) (m : Exponent) : ((e i).coeff m).natDegree ≤ boundaryDegree2 h t m := by
    by_cases hm : m ∈ (e i).support
    · have hh : ((e i).coeff m).natDegree + weight h m ≤ _ := hcut i m hm
      unfold boundaryDegree2
      omega
    · simp [MvPolynomial.notMem_support_iff.mp hm]
  have hz : (∑ i, (c i).coeff n • boundary2 h t (e i)) = 0 := by
    funext m
    simpa only [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, smul_eq_mul,
      Polynomial.finsetSum_coeff, coeff_mul_add_eq_of_natDegree_le (hn _) (hd _ m),
      AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, Polynomial.coeff_zero,
      Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, boundary2_apply]
      using congrArg (fun F : PhysicalRow => (F.coeff m).coeff (n + boundaryDegree2 h t m)) hc
  have hlt (i : ι) (hi : c i ≠ 0) : (c i).natDegree < n :=
    lt_of_le_of_ne (hn i) (fun h => hi (leadingCoeff_eq_zero.mp (by
      rw [← coeff_natDegree, h, he _ hz i])))
  have hpos := (Nat.zero_le _).trans_lt (hlt j hj)
  have hle : n ≤ n - 1 := Finset.sup_le fun i _ => by
    by_cases hi : c i = 0
    · simp [hi]
    · have hh := hlt i hi
      omega
  omega

private def Bound2 (d : ℕ) (F : RawRow) : Prop := ∀ m, (F.coeff m).natDegree ≤ d
private theorem bound2_C {p : (Polynomial GenericSeed)} {d : ℕ} (hp : p.natDegree ≤ d) :
    Bound2 d (MvPolynomial.C p) := by
  classical
  intro m; rw [MvPolynomial.coeff_C]; split; exact hp; simp
private theorem bound2_mul {d e : ℕ} {F G : RawRow} (hF : Bound2 d F) (hG : Bound2 e G) :
    Bound2 (d + e) (F * G) := by
  classical
  intro m; rw [MvPolynomial.coeff_mul]
  apply natDegree_sum_le_of_forall_le; intro p _
  exact natDegree_mul_le.trans (Nat.add_le_add (hF p.1) (hG p.2))
private theorem bound2_sum {ι : Type*} (S : Finset ι) (F : ι → RawRow) {d : ℕ}
    (hF : ∀ i ∈ S, Bound2 d (F i)) : Bound2 d (∑ i ∈ S, F i) := by
  intro m; rw [MvPolynomial.coeff_sum]
  apply natDegree_sum_le_of_forall_le; exact fun i hi => hF i hi m
private theorem bound2_pow {d : ℕ} {F : RawRow} (hF : Bound2 d F) (n : ℕ) :
    Bound2 (n * d) (F ^ n) := by
  induction n with
  | zero => simpa only [pow_zero, Nat.zero_mul, ← MvPolynomial.C_1] using
      (bound2_C (p := (1 : (Polynomial GenericSeed))) (by simp) : Bound2 0 _)
  | succ n ih => simpa only [pow_succ, Nat.succ_mul] using bound2_mul ih hF
private theorem bound2_prod {ι : Type*} (S : Finset ι) (d : ι → ℕ) (F : ι → RawRow)
    (hF : ∀ i ∈ S, Bound2 (d i) (F i)) : Bound2 (∑ i ∈ S, d i) (∏ i ∈ S, F i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty, Finset.prod_empty, ← MvPolynomial.C_1] using
      (bound2_C (p := (1 : (Polynomial GenericSeed))) (by simp) : Bound2 0 _)
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact bound2_mul (hF i (Finset.mem_insert_self ..))
      (ih fun j hj => hF j (Finset.mem_insert_of_mem hj))
private theorem bound2_X (j : Fin 3) : Bound2 0 (MvPolynomial.X j) := by
  classical
  intro m; rw [MvPolynomial.coeff_X]; split <;> simp
private theorem lift_degree2 (p : (Polynomial Geom)) : (K1_13_4.liftX p).natDegree = p.natDegree :=
  natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective Geom GenericSeed) p
private theorem restore_degree2 {Γ s} (P : PoleData Γ s) (L : ResidueChart P)
    {T : ℕ} {F : PhysicalRow} (hF : TrueCut P.H.natDegree T F) :
    Bound2 T (restore P L F) := by
  classical
  let h := P.H.natDegree
  have hres : (genericResidue L.numerator L.denominator).natDegree ≤ h :=
    ((natDegree_C_mul_le _ _).trans (natDegree_map_le.trans (Nat.le_of_lt L.small)))
  let v : SeedVar → ℕ := fun i => i.elim 0 (fun _ => h)
  let g : SeedVar → RawRow := fun i => i.elim
    (MvPolynomial.C (Polynomial.C (algebraMap (Polynomial Geom) GenericSeed Polynomial.X)))
    (restoredJet P L)
  have hg (i : SeedVar) : Bound2 (v i) (g i) := by
    cases i with
    | none => exact bound2_C (by simp)
    | some i =>
      change Bound2 h (restoredJet P L i)
      unfold restoredJet
      have hs : Bound2 h (∑ j : Fin 3, if j.val ≤ i.val then
          MvPolynomial.C (hasseDeriv (i.val - j.val) (K1_13_4.liftX P.H)) *
            MvPolynomial.X j else 0) := by
        apply bound2_sum
        intro j _
        split
        · simpa only [Nat.add_zero] using bound2_mul
            (bound2_C ((natDegree_hasseDeriv_le _ _).trans (by rw [lift_degree2]; omega)))
            (bound2_X j)
        · intro m; simp
      intro m
      change ((MvPolynomial.C _ + _ : RawRow).coeff m).natDegree ≤ h
      simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
      exact natDegree_add_le _ _ |>.trans (max_le
        (bound2_C ((natDegree_hasseDeriv_le _ _).trans ((Nat.sub_le _ _).trans hres)) m) (hs m))
  change Bound2 T (MvPolynomial.eval₂ _ g F)
  rw [MvPolynomial.eval₂_eq]
  apply bound2_sum
  intro a ha m
  have hp := bound2_prod a.support (fun i => a i * v i) (fun i => g i ^ a i)
    (fun i _ => bound2_pow (hg i) (a i))
  have hdeg := bound2_mul (bound2_C (p := (F.coeff a).map (algebraMap Geom GenericSeed))
    (d := (F.coeff a).natDegree) natDegree_map_le) hp m
  apply hdeg.trans
  refine (Nat.add_le_add_left ?_ _).trans (hF a ha)
  change _ ≤ weight h a
  unfold weight Finsupp.sum
  apply Finset.sum_le_sum
  intro i _
  cases i with
  | none => simp [v]
  | some i =>
    change a (some i) * h ≤ (131071 + h - i.val) * a (some i)
    rw [Nat.mul_comm (a (some i))]
    exact Nat.mul_le_mul_right _ (by omega)
private abbrev RestoredField2 := FractionRing ((Polynomial GenericSeed))
private abbrev A2 := MvPolynomial (Fin 3) RestoredField2
private abbrev intoField2 : (Polynomial GenericSeed) →+* RestoredField2 := algebraMap _ _
private def beforeJets2 : PhysicalRow →+* A2 :=
  (MvPolynomial.map intoField2).comp
    ((MvPolynomial.map ((Polynomial.mapRingHom (algebraMap (Polynomial Geom) GenericSeed)).comp
      (Bivariate.swap (R := Geom)).toRingHom)).comp
      (MvPolynomial.optionEquivRight (Polynomial Geom) (Fin 3)).toRingHom)
private theorem beforeJets2_injective : Function.Injective beforeJets2 := by
  have hcoeff : Function.Injective ((Polynomial.mapRingHom (algebraMap (Polynomial Geom) GenericSeed)).comp
      (Bivariate.swap (R := Geom)).toRingHom) :=
    (Polynomial.map_injective _ (IsFractionRing.injective (Polynomial Geom) GenericSeed)).comp
      Bivariate.swap.injective
  exact (MvPolynomial.map_injective _ (IsFractionRing.injective (Polynomial GenericSeed) RestoredField2)).comp
    ((MvPolynomial.map_injective _ hcoeff).comp
      (MvPolynomial.optionEquivRight (Polynomial Geom) (Fin 3)).injective)
private theorem restored2_injective {Γ s} (P : PoleData Γ s) (L : ResidueChart P) :
    Function.Injective (restored P L) := by
  let c (p : (Polynomial GenericSeed)) : A2 := MvPolynomial.C (intoField2 p)
  let cInv : A2 := MvPolynomial.C ((intoField2 (K1_13_4.liftX P.H))⁻¹)
  let H (i : ℕ) := c (hasseDeriv i (K1_13_4.liftX P.H))
  let R (i : ℕ) := c (hasseDeriv i (genericResidue L.numerator L.denominator))
  let u₀ := cInv * (MvPolynomial.X 0 - R 0)
  let u₁ := cInv * (MvPolynomial.X 1 - R 1 - H 1 * u₀)
  let u₂ := cInv * (MvPolynomial.X 2 - R 2 - H 2 * u₀ - H 1 * u₁)
  let u : Fin 3 → A2 := ![u₀, u₁, u₂]
  let back : RawRow →+* A2 := MvPolynomial.eval₂Hom (MvPolynomial.C.comp intoField2) u
  have hH : intoField2 (K1_13_4.liftX P.H) ≠ 0 := by
    simpa only [intoField2, K1_13_4.liftX, map_zero] using
      (IsFractionRing.injective (Polynomial GenericSeed) RestoredField2).ne
        ((P.monic.map (algebraMap Geom GenericSeed)).ne_zero)
  have hc : H 0 * cInv = 1 := by simp [H, c, cInv, ← map_mul, hH]
  have hcancel (y : A2) : H 0 * (cInv * y) = y := by rw [← mul_assoc, hc, one_mul]
  have hc_back (p : (Polynomial GenericSeed)) : back (MvPolynomial.C p) = c p := by simp [back, c]
  have hu (i : Fin 3) : back (restoredJet P L i) = MvPolynomial.X i := by
    have hterm (j : Fin 3) : back (if j.val ≤ i.val then
        MvPolynomial.C (hasseDeriv (i.val - j.val) (K1_13_4.liftX P.H)) * MvPolynomial.X j
        else 0) = if j.val ≤ i.val then H (i.val - j.val) * u j else 0 := by
      split
      · rw [map_mul, hc_back]; simp [back, H]
      · simp
    simp only [restoredJet, map_add, map_sum, hterm, hc_back]
    change R i.val + (∑ j : Fin 3, if j.val ≤ i.val then H (i.val - j.val) * u j else 0) = _
    fin_cases i <;> norm_num [Fin.sum_univ_three, u, u₀, u₁, u₂, hcancel]
  have hopt (F : PhysicalRow) :
      (MvPolynomial.optionEquivRight (Polynomial Geom) (Fin 3)).toRingHom F =
        MvPolynomial.optionEquivRight (Polynomial Geom) (Fin 3) F := rfl
  have hswap (p : (Polynomial (Polynomial Geom))) :
      (Bivariate.swap (R := Geom)).toRingHom p = Bivariate.swap p := rfl
  have hcomp : back.comp (restored P L) = beforeJets2 := by
    apply MvPolynomial.ringHom_ext
    · intro p
      simp only [beforeJets2, RingHom.comp_apply, hopt, hswap, MvPolynomial.optionEquivRight_C,
        MvPolynomial.map_C, Polynomial.Bivariate.swap_C, Polynomial.coe_mapRingHom,
        Polynomial.map_map, restored, MvPolynomial.eval₂Hom_C, hc_back]
      rfl
    · rintro (_ | i)
      · simp [beforeJets2, restored, hc_back, c, Bivariate.swap_Y]
      · simp only [RingHom.comp_apply, restored, MvPolynomial.eval₂Hom_X', Option.elim_some, hu,
          beforeJets2, hopt, MvPolynomial.optionEquivRight_X_some, MvPolynomial.map_X]
  intro F G h
  apply beforeJets2_injective
  rw [← hcomp]
  exact congrArg back h

set_option maxRecDepth 4096 in
theorem endpoint2 (Γ : Finset K) (s : K → (Polynomial K)) (P : PoleData Γ s) (L : ResidueChart P)
    (F : PhysicalRow) (hcut : ∀ m ∈ F.support, (F.coeff m).natDegree + weight P.H.natDegree m <
      polePower2 * P.H.natDegree)
    (hpole : (MvPolynomial.C (K1_13_4.liftX P.H)) ^ polePower2 ∣ restore P L F) : F = 0 := by
  apply restored2_injective P L
  rw [map_zero, restored_apply]
  have hd := restore_degree2 P L (T := polePower2 * P.H.natDegree - 1)
    (F := F) (fun m hm => Nat.le_sub_one_of_lt (hcut m hm))
  rw [← map_pow] at hpole
  obtain ⟨Q, hQ⟩ := hpole
  apply MvPolynomial.ext
  intro m
  change (restore P L F).coeff m = 0
  by_contra hn
  have hcoeff : K1_13_4.liftX P.H ^ polePower2 ∣ (restore P L F).coeff m := by
    rw [hQ, MvPolynomial.coeff_C_mul]
    exact dvd_mul_right _ _
  have hle := natDegree_le_of_dvd hcoeff hn
  have hmon : (K1_13_4.liftX P.H).Monic := P.monic.map (algebraMap Geom GenericSeed)
  rw [hmon.natDegree_pow, lift_degree2] at hle
  have hpos : 0 < polePower2 * P.H.natDegree :=
    Nat.mul_pos (by decide) P.small.1
  exact (Nat.not_le_of_lt (Nat.sub_lt hpos Nat.zero_lt_one)) (hle.trans (hd m))

end
end Low6994PolePower2
end Low6994PolePower2Section
