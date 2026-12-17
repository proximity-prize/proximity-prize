import ProximityPrize.SubmissionLower.Top94
import ProximityPrize.SubmissionLower.Link09Pole
import ProximityPrize.SubmissionLower.Low93Node5032

/-!
Fresh 10690/15205/5032 pole, slot, quotient, factor, and padding layer for the 69.93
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
abbrev seedCap (a : K1_13.Shape) : ℕ := if a.b = 6789 then 10690 else 15205
def Caps27 {R : Type*} [CommSemiring R] (a : K1_13.Shape) (F : SeedRow R) : Prop :=
  Caps a F ∧ seedDegree F ≤ seedCap a
def Source27 {Γ s} (w : I → K) (P : K1_13.PoleData Γ s) (L : ResidueChart P)
    (a : K1_13.Shape) (t : ℕ) (F : PhysicalRow) : Prop :=
  Low93Node5032.Source5032 w P L a t F ∧ seedDegree F ≤ seedCap a
def HasRank27 {Γ s} (w : I → K) (P : K1_13.PoleData Γ s) (L : ResidueChart P)
    (a : K1_13.Shape) (t n : ℕ) : Prop :=
  ∃ e : Fin n → PhysicalRow, LinearIndependent Geom e ∧ ∀ i, Source27 w P L a t (e i)
abbrev commonBox : K1_13.Shape := ⟨324, 101, 0⟩
abbrev resultantBox : K1_13.Shape := ⟨176132545, 59558500, 0⟩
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
  left_caps : Caps27 firstBox left
  right_caps : Caps27 secondBox right
def MixedOrder (F : GenericRow) (z : GenericX) (y : Fin 3 → GenericX) (d : ℕ) : Prop :=
  ∀ a ∈ (translate (atPoint z y) F).support, d ≤ mixedWeight a
def PairOrders (F G : GenericRow) (z : GenericX) (y : Fin 3 → GenericX) : Prop :=
  MixedOrder F z y firstOrder ∧ MixedOrder G z y secondOrder
end
end Low6993Fat
end

section
namespace R6993FatMoments2297
open Finset R6970FatMoments
open scoped BigOperators
theorem seed_room : sumJets (fun _ _ _ => ∑ z ∈ range 15206, (15205 - z)) =
    868523771349092665 := by
  have reflect := Finset.sum_range_reflect (fun z : ℕ => z) 15206
  change (∑ z ∈ range 15206, (15205-z)) = ∑ z ∈ range 15206, z at reflect
  have subtotal : (∑ z ∈ range 15206, (15205-z)) = 115603615 :=
    reflect.trans ((Finset.sum_range_id 15206).trans (by decide))
  exact (congrArg (fun n : ℕ => sumJets (fun _ _ _ => n)) subtotal).trans
    (const_moment 115603615 868523771349092665 (by decide +kernel))
theorem with_seed (f : ℕ → ℕ → ℕ → ℕ) :
    (∑ k ∈ range 1151, ∑ j ∈ range (2301-2*k), ∑ i ∈ range (6821-k-j),
       ∑ _z ∈ range 15206, f k j i) = 15206 * sumJets f := by
  simp only [sumJets, Finset.sum_const, Finset.card_range, Nat.nsmul_eq_mul, Finset.mul_sum]
end R6993FatMoments2297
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
    (h : ∀ n : Fin 10691, originAt 5032 (normalize x v (flatCoeff n F)) = 0) :
    F ∈ contactAt x v 5032 := by
  apply (mem_contactAt x v F 5032).mpr
  intro e
  let P := (backwardShift x v F).coeff (e.some.optionElim (e none))
  let E := Polynomial.taylorEquiv x
  have hE : E ((Polynomial.X - Polynomial.C x) ^ (5032 - 3 * e (some 0))) =
      Polynomial.X ^ (5032 - 3 * e (some 0)) := by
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
    change (weightedTruncation contactWeight 5032
      (shear (normalize x v (flatCoeff (e none) F)))).coeff (e.some.optionElim i) = 0 at hz
    have hlt : (e.some.optionElim i).weight contactWeight < 5032 := by
      rw [contactWeight_eq]
      change i + 3 * e (some 0) < 5032
      omega
    rw [coeff_weightedTruncation] at hz
    simpa only [hlt, ite_true] using hz
  · have hz := seedCoeff_eq_zero27 hS (n := e none) (by omega)
    have hz' : flatCoeff (e none) F = 0 := by
      change toRow.symm (seedCoeff (e none) F) = 0
      rw [hz, map_zero]
    simp [hz']
private def nodeInput (b : Bank) (x v : Geom) (V : Submodule Geom PhysicalRow)
    (hcap : ∀ F ∈ V, Caps27 b.box F) (n : Fin 10691) : V →ₗ[Geom] Capped b.box.b :=
  ((normalize x v).toLinearMap ∘ₗ flatCoeff n ∘ₗ V.subtype).codRestrict _
    (fun F => normalize_mem_capped (coeff_mem_capped (hcap F F.2).1 n) x v)
private def nodeMap (b : Bank) (x v : Geom) (V : Submodule Geom PhysicalRow)
    (hcap : ∀ F ∈ V, Caps27 b.box F) : V →ₗ[Geom] (Fin 10691 → cappedRange b.box.b 5032) :=
  LinearMap.pi fun n =>
    ((originAt 5032).domRestrict (Capped b.box.b)).rangeRestrict ∘ₗ nodeInput b x v V hcap n
theorem codim_le_cappedRange27 (b : Bank) (x v : Geom) (V : Submodule Geom PhysicalRow)
    [Module.Finite Geom V] (hcap : ∀ F ∈ V, Caps27 b.box F) :
    codimIn V (contactAt x v 5032) ≤ 10691 * Module.finrank Geom (cappedRange b.box.b 5032) := by
  let A := nodeMap b x v V hcap
  have hzero (F : A.ker) : (F.1 : PhysicalRow) ∈ contactAt x v 5032 := by
    apply mem_contact_of_origin_eq_zero27 (hcap F.1 F.1.2).2
    intro n
    have h := congrFun (LinearMap.mem_ker.mp F.2) n
    have hval := congrArg (fun z : cappedRange b.box.b 5032 => z.val) h
    change originAt 5032 (normalize x v (flatCoeff n F.1.1)) = 0 at hval
    exact hval
  let f : A.ker →ₗ[Geom] ↥(V ⊓ contactAt x v 5032) :=
    (V.subtype ∘ₗ A.ker.subtype).codRestrict _ fun F => Submodule.mem_inf.mpr ⟨F.1.2, hzero F⟩
  have hf : Function.Injective f := by
    intro p q h
    apply Subtype.ext
    apply Subtype.ext
    have he := congrArg (fun s : ↥(V ⊓ contactAt x v 5032) => (s : PhysicalRow)) h
    exact he
  have hk := LinearMap.finrank_le_finrank_of_injective (f := f) hf
  have hr := Submodule.finrank_le A.range
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hr
  have hnull := LinearMap.finrank_range_add_finrank_ker (K := Geom)
    (V := ↥V) (V₂ := Fin 10691 → cappedRange b.box.b 5032) A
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
    Module.Finite Geom V → (∀ F ∈ V, Caps27 b.box F) →
    codimIn V (contactAt x v 5032) ≤ 10691 * Low93Node5032.nodeRank5032 b := by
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
    (h : ∀ n : Fin 15206, originAt 5032 (normalize x v (flatCoeff n F)) = 0) :
    F ∈ contactAt x v 5032 := by
  apply (mem_contactAt x v F 5032).mpr
  intro e
  let P := (backwardShift x v F).coeff (e.some.optionElim (e none))
  let E := Polynomial.taylorEquiv x
  have hE : E ((Polynomial.X - Polynomial.C x) ^ (5032 - 3 * e (some 0))) =
      Polynomial.X ^ (5032 - 3 * e (some 0)) := by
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
    change (weightedTruncation contactWeight 5032
      (shear (normalize x v (flatCoeff (e none) F)))).coeff (e.some.optionElim i) = 0 at hz
    have hlt : (e.some.optionElim i).weight contactWeight < 5032 := by
      rw [contactWeight_eq]
      change i + 3 * e (some 0) < 5032
      omega
    rw [coeff_weightedTruncation] at hz
    simpa only [hlt, ite_true] using hz
  · have hz := seedCoeff_eq_zero27 hS (n := e none) (by omega)
    have hz' : flatCoeff (e none) F = 0 := by
      change toRow.symm (seedCoeff (e none) F) = 0
      rw [hz, map_zero]
    simp [hz']
private def nodeInput (b : Bank) (x v : Geom) (V : Submodule Geom PhysicalRow)
    (hcap : ∀ F ∈ V, Caps27 b.box F) (n : Fin 15206) : V →ₗ[Geom] Capped b.box.b :=
  ((normalize x v).toLinearMap ∘ₗ flatCoeff n ∘ₗ V.subtype).codRestrict _
    (fun F => normalize_mem_capped (coeff_mem_capped (hcap F F.2).1 n) x v)
private def nodeMap (b : Bank) (x v : Geom) (V : Submodule Geom PhysicalRow)
    (hcap : ∀ F ∈ V, Caps27 b.box F) : V →ₗ[Geom] (Fin 15206 → cappedRange b.box.b 5032) :=
  LinearMap.pi fun n =>
    ((originAt 5032).domRestrict (Capped b.box.b)).rangeRestrict ∘ₗ nodeInput b x v V hcap n
theorem codim_le_cappedRange27 (b : Bank) (x v : Geom) (V : Submodule Geom PhysicalRow)
    [Module.Finite Geom V] (hcap : ∀ F ∈ V, Caps27 b.box F) :
    codimIn V (contactAt x v 5032) ≤ 15206 * Module.finrank Geom (cappedRange b.box.b 5032) := by
  let A := nodeMap b x v V hcap
  have hzero (F : A.ker) : (F.1 : PhysicalRow) ∈ contactAt x v 5032 := by
    apply mem_contact_of_origin_eq_zero27 (hcap F.1 F.1.2).2
    intro n
    have h := congrFun (LinearMap.mem_ker.mp F.2) n
    have hval := congrArg (fun z : cappedRange b.box.b 5032 => z.val) h
    change originAt 5032 (normalize x v (flatCoeff n F.1.1)) = 0 at hval
    exact hval
  let f : A.ker →ₗ[Geom] ↥(V ⊓ contactAt x v 5032) :=
    (V.subtype ∘ₗ A.ker.subtype).codRestrict _ fun F => Submodule.mem_inf.mpr ⟨F.1.2, hzero F⟩
  have hf : Function.Injective f := by
    intro p q h
    apply Subtype.ext
    apply Subtype.ext
    have he := congrArg (fun s : ↥(V ⊓ contactAt x v 5032) => (s : PhysicalRow)) h
    exact he
  have hk := LinearMap.finrank_le_finrank_of_injective (f := f) hf
  have hr := Submodule.finrank_le A.range
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hr
  have hnull := LinearMap.finrank_range_add_finrank_ker (K := Geom)
    (V := ↥V) (V₂ := Fin 15206 → cappedRange b.box.b 5032) A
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
    Module.Finite Geom V → (∀ F ∈ V, Caps27 b.box F) →
    codimIn V (contactAt x v 5032) ≤ 15206 * Low93Node5032.nodeRank5032 b := by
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
open K1_13_4_4 (Exponent slotExponent sum_value_choices sum_index_choices sum_odds rank_le_coeffs sum_squares)
def topSlots (a : ℕ) : ℕ := 15206 * 5671 * (1151 - a)^2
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
  Submodule.span GenericX {R | ∃ F, Source27 w P L secondBox t F ∧ toGeneric F = R}
theorem layerSpan_caps {Γ s} {w : I → K} {P : PoleData Γ s} {L : ResidueChart P}
    {t : ℕ} {F : GenericRow} (hF : F ∈ layerSpan w P L t) : Caps27 secondBox F := by
  apply mem_capSpace27.mp
  apply (Submodule.span_le.mpr ?_) hF
  rintro _ ⟨Q, hQ, rfl⟩
  exact mem_capSpace27.mpr (toGeneric_caps27 ⟨hQ.1.1, hQ.2⟩)
private def slotTuples (a : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (Finset.Ico a 1151).biUnion (fun k =>
    (Finset.range (2301 - 2*k)).biUnion (fun j =>
      (Finset.range (6821 - k - j)).biUnion (fun i =>
        (Finset.range 15206).image (fun z => (k, j, i, z)))))
private theorem tuples_card (a : ℕ) : (slotTuples a).card ≤ topSlots a := by
  unfold slotTuples
  calc
    _ ≤ ∑ k ∈ Finset.Ico a 1151, ∑ j ∈ Finset.range (2301 - 2*k),
        ∑ _ ∈ Finset.range (6821 - k - j), 15206 := by
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun k _ => ?_)
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j _ => ?_)
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ => ?_)
      exact Finset.card_image_le.trans_eq (Finset.card_range _)
    _ = topSlots a := by
      unfold topSlots
      simp only [Finset.sum_const, Finset.card_range, Nat.nsmul_eq_mul]
      calc
        _ = ∑ k ∈ Finset.Ico a 1151, (15206 * 5671) * (2301 - 2*k) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have hk' : k ≤ 1150 := by have h := (Finset.mem_Ico.mp hk).2; omega
          rw [← Finset.sum_mul, sum_value_choices hk']
          ring
        _ = _ := by rw [← Finset.mul_sum, sum_index_choices]
private theorem exponent_mem {a : ℕ} {R : GenericRow} (hR : Caps27 secondBox R)
    {m : Exponent} (hm : m ∈ R.support) (ha : a ≤ m (some 2)) :
    m ∈ (slotTuples a).image slotExponent := by
  classical
  have ht := (MvPolynomial.le_weightedTotalDegree
    (fun i : SeedVar => i.elim 0 (fun _ => 1)) hm).trans hR.1.1
  have hj := (MvPolynomial.le_weightedTotalDegree
    (fun i : SeedVar => i.elim 0 Fin.val) hm).trans hR.1.2.1
  have hz := (MvPolynomial.le_degreeOf_of_mem_support (none : SeedVar) hm).trans hR.2
  have hk := (MvPolynomial.le_degreeOf_of_mem_support (some 2 : SeedVar) hm).trans hR.1.2.2.1
  have htotal : m (some 0) + m (some 1) + m (some 2) ≤ 6820 := by
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fintype.sum_option,
      Fin.sum_univ_succ, secondBox, Nat.add_assoc] using ht
  have hindex : m (some 1) + 2 * m (some 2) ≤ 2300 := by
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fintype.sum_option,
      Fin.sum_univ_succ, secondBox, Nat.mul_comm] using hj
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
      Caps27 secondBox R ∧ (R ≠ 0 → a ≤ R.degreeOf (some 2))) :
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
theorem slot_sum : (∑ k ∈ Finset.range 1150, topSlots (1 + k)) = 43773690779644150 := by
  have hs : (∑ k ∈ Finset.range 1150, topSlots (1 + k)) =
      (15206 * 5671) * ∑ k ∈ Finset.range 1150, (1150 - k)^2 := by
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
open K1_13_4 (ResidueChart PhysicalRow GenericX GenericRow Source secondBox toGeneric)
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
      (Finset.range (6821-b-a-q)).biUnion (fun i =>
        (Finset.range (15206-u)).image (fun z => (a,q,i,z)))))
private theorem exponent_mem {b j k u : ℕ} {m : Exponent}
    (hB : b + (m (some 0) + m (some 1) + m (some 2)) ≤ 6820)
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
    {n : ℕ} (hc : Caps27 secondBox (D^n*Q)) :
    n * jetTotal D + jetTotal Q ≤ 6820 ∧
    n * jetIndex D + jetIndex Q ≤ 2300 ∧
    n * D.degreeOf (some 2) + Q.degreeOf (some 2) ≤ 1150 ∧
    n * seedDegree D + seedDegree Q ≤ 15205 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [secondBox, jetTotal, quotient_degree _ hD hQ] using hc.1.1
  · simpa only [secondBox, jetIndex, quotient_degree _ hD hQ] using hc.1.2.1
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
        ∑ i ∈ Finset.range (6821-k-j), ∑ z ∈ Finset.range 15206, F (k,j,i,z) := by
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
    (hB : m (some 0) + m (some 1) + m (some 2) ≤ 6820)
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
15206-u. The identity for the remaining jet slots uses the fact d ≤ 4520.
The top-derivative specialization is adapted from Mahmoud514, PR 812.
-/
open K1_13_4_4 (sum_value_choices sum_index_choices)
def jointSlots (a d u : ℕ) := (15206-u) * (5671 - d) * (1151-a)^2
private def jointTuples (a d u : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (Finset.Ico a 1151).biUnion (fun k =>
    (Finset.range (2301 - 2*k)).biUnion (fun j =>
      (Finset.range (6821 - k - j - d)).biUnion (fun i =>
        (Finset.range (15206-u)).image (fun z => (k, j, i, z)))))
private theorem slice_card {k d : ℕ} (hk : k ≤ 1150) (hd : d ≤ 4520) :
    (∑ j ∈ Finset.range (2301 - 2*k), (6821 - k - j - d)) =
      (2301 - 2*k) * (5671 - d) := by
  apply Nat.add_right_cancel (m := (2301 - 2*k) * d)
  rw [← Nat.mul_add, Nat.sub_add_cancel (show d ≤ 5671 by omega), ← sum_value_choices hk]
  conv_lhs =>
    rhs
    rw [← Finset.card_range (2301 - 2*k), ← Nat.nsmul_eq_mul, ← Finset.sum_const]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j hj => by
    have := Finset.mem_range.mp hj
    omega
private theorem joint_card (a d u : ℕ) (hd : d ≤ 4520) :
    (jointTuples a d u).card ≤ jointSlots a d u := by
  unfold jointTuples
  calc
    _ ≤ ∑ k ∈ Finset.Ico a 1151, ∑ j ∈ Finset.range (2301 - 2*k),
        ∑ _ ∈ Finset.range (6821 - k - j - d), (15206-u) := by
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun k _ => ?_)
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j _ => ?_)
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ => ?_)
      exact Finset.card_image_le.trans_eq (Finset.card_range _)
    _ = jointSlots a d u := by
      unfold jointSlots
      simp only [Finset.sum_const, Finset.card_range, Nat.nsmul_eq_mul]
      calc
        _ = ∑ k ∈ Finset.Ico a 1151, ((15206-u) * (5671-d)) * (2301 - 2*k) := by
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
    (hS : u ≤ n*seedDegree D) (hd : d ≤ 4520) :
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
    (fit : ∀ R : GenericRow, Caps27 secondBox R → R.weightedTotalDegree v ≤ V) :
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
    (hFCap : Caps27 firstBox F) (hGCap : Caps27 secondBox G)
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
  total : (seedResultant27 (pad F a) (pad G b)).totalDegree ≤ 176132545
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
    (hf : Low6993Fat.Caps27 firstBox F) (hg : Low6993Fat.Caps27 secondBox G) :
    Nonempty (PaddedPair27 F G) := by
  obtain ⟨a, b, ha, hb, hn⟩ := padding_exists27 hF hG hp (hf.2.trans (by decide)) (hg.2.trans (by decide))
  refine ⟨⟨a, b, ha, hb, hn, ?_, ?_, ?_⟩⟩
  · have h := deg_resultant (1 : Fin 3 → ℕ) (asSeedPoly (pad F a)) (asSeedPoly (pad G b))
      10690 15205 6789 6820 (fun i => (deg_pad_coeff _ F a i).trans hf.1.1)
      (fun i => (deg_pad_coeff _ G b i).trans hg.1.1)
    simpa only [MvPolynomial.weightedTotalDegree_one, seedResultant27,
      ← Nat.mul_add, Nat.add_comm 6820 6789] using h.trans_eq (by norm_num)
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
