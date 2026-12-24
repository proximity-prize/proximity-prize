import ProximityPrize.SubmissionLower.Finish14Joint

/-! For agreement 178798 the physical seed caps are 6845 and 8600.
The resultant has order at least 4502, hence its square has order at least 9004. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000


/-! Distinct seed caps for a smaller resultant. The bank and selection proofs below
specialize Link09Pole, JointExclusion and TrimBankCore at seed degrees 6845 and 8600. -/
section SmallSeed
set_option Elab.async false
set_option autoImplicit true
section
namespace CapSplit65
noncomputable section
open K1 (I K)
open K1_13 (Geom)
open K1_13_4 hiding firstOrder secondOrder firstCut secondCut mixedWeight MixedOrder PairOrders CommonPair
open scoped Polynomial BigOperators
abbrev seedCap (a : K1_13.Shape) : ℕ := if a.b = 6789 then 6845 else 8600
def Caps27 {R : Type*} [CommSemiring R] (a : K1_13.Shape) (F : SeedRow R) : Prop :=
  Caps a F ∧ seedDegree F ≤ seedCap a
def Source27 {Γ s} (w : I → K) (P : K1_13.PoleData Γ s) (L : ResidueChart P)
    (a : K1_13.Shape) (t : ℕ) (F : PhysicalRow) : Prop :=
  Source w P L a t F ∧ seedDegree F ≤ seedCap a
def HasRank27 {Γ s} (w : I → K) (P : K1_13.PoleData Γ s) (L : ResidueChart P)
    (a : K1_13.Shape) (t n : ℕ) : Prop :=
  ∃ e : Fin n → PhysicalRow, LinearIndependent Geom e ∧ ∀ i, Source27 w P L a t (e i)
end
end CapSplit65
end

section
set_option maxRecDepth 18000
namespace R6970CapSplit65
open R6970FatMoments Finset
open scoped BigOperators
theorem seed_room : sumJets (fun _ _ _ => ∑ z ∈ range 8601, (8600 - z)) =
    277861066167405300 := by
  have reflect := Finset.sum_range_reflect (fun z : ℕ => z) 8601
  change (∑ z ∈ range 8601, (8600-z)) = ∑ z ∈ range 8601, z at reflect
  have subtotal : (∑ z ∈ range 8601, (8600-z)) = 36984300 :=
    reflect.trans ((Finset.sum_range_id 8601).trans (by decide))
  exact (congrArg (fun n : ℕ => sumJets (fun _ _ _ => n)) subtotal).trans
    (const_moment 36984300 277861066167405300 (by decide +kernel))
theorem with_seed (f : ℕ → ℕ → ℕ → ℕ) :
    (∑ k ∈ range 1151, ∑ j ∈ range (2301-2*k), ∑ i ∈ range (6821-k-j),
       ∑ _z ∈ range 8601, f k j i) = 8601 * sumJets f := by
  simp only [sumJets, Finset.sum_const, Finset.card_range, Nat.nsmul_eq_mul, Finset.mul_sum]
end R6970CapSplit65
end
section Z6969Source2277
set_option autoImplicit true
set_option Elab.async false
section Merged_R6960CapSplit65Bank24000Defs
set_option Elab.async false
section
namespace CapSplit65Bank24000
noncomputable section
open K1 (I K)
open K1_13 (Geom)
open K1_13_4 hiding firstOrder secondOrder firstCut secondCut mixedWeight MixedOrder PairOrders CommonPair
open scoped Polynomial BigOperators
abbrev seedCap : ℕ := 6845
def Caps27 {R : Type*} [CommSemiring R] (a : K1_13.Shape) (F : SeedRow R) : Prop :=
  Caps a F ∧ seedDegree F ≤ seedCap
end
end CapSplit65Bank24000
end
end Merged_R6960CapSplit65Bank24000Defs
section Merged_R6960CapSplit65Bank24000Seed
set_option Elab.async false
section
namespace CapSplit65Bank24000Seed
noncomputable section
open K1 K1_13 K1_13_4 K1_13_4_2 K1_13_4_2_2
open MvPolynomial
open CapSplit65Bank24000 (Caps27)
open scoped Polynomial BigOperators
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open K1_13_4_2_2 (seedView seedCoeff flatCoeff coeff_mem_capped normalize normalize_mem_capped node_coeff toRow contactWeight_eq)
private theorem seedCoeff_eq_zero27 {F : PhysicalRow} (hS : seedDegree F ≤ 6845)
    {n : ℕ} (hn : 6845 < n) : seedCoeff n F = 0 := by
  have hdeg : (seedView F).natDegree ≤ 6845 := by
    simpa only [seedView, natDegree_optionEquivLeft, seedDegree] using hS
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hn)
private theorem mem_contact_of_origin_eq_zero27 {x v : Geom} {F : PhysicalRow}
    (hS : seedDegree F ≤ 6845)
    (h : ∀ n : Fin 6846, origin (normalize x v (flatCoeff n F)) = 0) :
    F ∈ contactAt x v := by
  apply (mem_contactAt x v F).mpr
  intro e
  let P := (backwardShift x v F).coeff (e.some.optionElim (e none))
  let E := Polynomial.taylorEquiv x
  have hE : E ((Polynomial.X - Polynomial.C x) ^ (5000 - 3 * e (some 0))) =
      Polynomial.X ^ (5000 - 3 * e (some 0)) := by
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
  by_cases hn : e none < 6846
  · have hz := congrArg (fun Q : Flat => Q.coeff (e.some.optionElim i)) (h ⟨e none, hn⟩)
    change (weightedTruncation contactWeight 5000
      (shear (normalize x v (flatCoeff (e none) F)))).coeff (e.some.optionElim i) = 0 at hz
    have hlt : (e.some.optionElim i).weight contactWeight < 5000 := by
      rw [contactWeight_eq]
      change i + 3 * e (some 0) < 5000
      omega
    rw [coeff_weightedTruncation] at hz
    simpa only [hlt, ite_true] using hz
  · have hz := seedCoeff_eq_zero27 hS (n := e none) (by omega)
    have hz' : flatCoeff (e none) F = 0 := by
      change toRow.symm (seedCoeff (e none) F) = 0
      rw [hz, map_zero]
    simp [hz']
private def nodeInput (b : Bank) (x v : Geom) (V : Submodule Geom PhysicalRow)
    (hcap : ∀ F ∈ V, Caps27 b.box F) (n : Fin 6846) : V →ₗ[Geom] Capped b.box.b :=
  ((normalize x v).toLinearMap ∘ₗ flatCoeff n ∘ₗ V.subtype).codRestrict _
    (fun F => normalize_mem_capped (coeff_mem_capped (hcap F F.2).1 n) x v)
private def nodeMap (b : Bank) (x v : Geom) (V : Submodule Geom PhysicalRow)
    (hcap : ∀ F ∈ V, Caps27 b.box F) : V →ₗ[Geom] (Fin 6846 → cappedRange b.box.b) :=
  LinearMap.pi fun n =>
    (origin.domRestrict (Capped b.box.b)).rangeRestrict ∘ₗ nodeInput b x v V hcap n
theorem codim_le_cappedRange27 (b : Bank) (x v : Geom) (V : Submodule Geom PhysicalRow)
    [Module.Finite Geom V] (hcap : ∀ F ∈ V, Caps27 b.box F) :
    codimIn V (contactAt x v) ≤ 6846 * Module.finrank Geom (cappedRange b.box.b) := by
  let A := nodeMap b x v V hcap
  have hzero (F : A.ker) : (F.1 : PhysicalRow) ∈ contactAt x v := by
    apply mem_contact_of_origin_eq_zero27 (hcap F.1 F.1.2).2
    intro n
    have h := congrFun (LinearMap.mem_ker.mp F.2) n
    have hval := congrArg (fun z : cappedRange b.box.b => z.val) h
    change origin (normalize x v (flatCoeff n F.1.1)) = 0 at hval
    exact hval
  let f : A.ker →ₗ[Geom] ↥(V ⊓ contactAt x v) :=
    (V.subtype ∘ₗ A.ker.subtype).codRestrict _ fun F => Submodule.mem_inf.mpr ⟨F.1.2, hzero F⟩
  have hf : Function.Injective f := by
    intro p q h
    apply Subtype.ext
    apply Subtype.ext
    have he := congrArg (fun s : ↥(V ⊓ contactAt x v) => (s : PhysicalRow)) h
    exact he
  have hk := LinearMap.finrank_le_finrank_of_injective (f := f) hf
  have hr := Submodule.finrank_le A.range
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hr
  have hnull := LinearMap.finrank_range_add_finrank_ker (K := Geom)
    (V := ↥V) (V₂ := Fin 6846 → cappedRange b.box.b) A
  unfold codimIn
  omega
end
end CapSplit65Bank24000Seed
end
section
namespace CapSplit65Bank24000Seed
noncomputable section
open K1 K1_13 K1_13_4 K1_13_4_2 K1_13_4_2_2
open CapSplit65Bank24000 (Caps27)
open scoped Polynomial BigOperators
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open K1_13_4_2_2 (bank_bound plane_rank_le)
theorem contact_bound27 : ∀ (b : Bank) (x v : Geom) (V : Submodule Geom PhysicalRow),
    Module.Finite Geom V → (∀ F ∈ V, Caps27 b.box F) →
    codimIn V (contactAt x v) ≤ 6846 * b.nodeRank := by
  intro b x v V hV hcap
  let : Module.Finite Geom V := hV
  obtain ⟨p, hp⟩ := bank_bound K1_13_4_2_2_3.proof K1_13_4_2_2_4.proof
    K1_13_4_2_2_5.proof K1_13_4_2_2_6.proof b
  apply (codim_le_cappedRange27 b x v V hcap).trans
  apply Nat.mul_le_mul_left
  apply (cappedRange_le_sum b.box.b (fun q k => blockBound q (offset k) (p q k)) ?_).trans hp
  intro q hq k hk
  have hB : b.box.b + 1 ≤ 6821 := by cases b <;> decide
  exact (rank_originBlock_le_plane q k).trans
    (plane_rank_le K1_13_4_2_2_1.proof K1_13_4_2_2_2.proof (hq.trans_le hB) hk (p q k))
end
end CapSplit65Bank24000Seed
end
section
namespace CapSplit65Bank24000Seed
noncomputable section
open K1 K1_13 K1_13_4 K1_13_4_2 K1_13_4_2_3
open CapSplit65Bank24000 (Caps27)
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
          (p q F c).natDegree ≤ 6845 + (a.b - q.val) ∧
          algebraMap (Polynomial Geom) GenericSeed (p q F c) =
            (algebraMap (Polynomial Geom) GenericSeed D) ^ (a.b - q.val) *
              localCoeff a α q.val c (centered z₀ F)
end
end CapSplit65Bank24000Seed
end
section
namespace CapSplit65Bank24000Seed
noncomputable section
open K1 K1_13 K1_13_4 K1_13_4_2 K1_13_4_2_3 K1_13_4_2_3_2
open CapSplit65Bank24000 (Caps27)
open scoped Polynomial BigOperators
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open K1_13_4_2_3_2 (cleared cleared_apply clearedFactor support_bounds grade_sub centered_admissible map_cleared seedMap grade)
private theorem cleared_degree27 {a : Shape} {α : Geom} {N D : (Polynomial Geom)}
    (hN : N.natDegree ≤ 1) (hD : D.natDegree ≤ 1) {F : PhysicalRow} (hF : Caps27 a F)
    (q : Fin (a.b + 1)) (c : JetCoeff a q.val) :
    (cleared a α N D q F c).natDegree ≤ 6845 + (a.b - q.val) := by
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
    have hU : m none ≤ 6845 :=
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
end CapSplit65Bank24000Seed
end
end Merged_R6960CapSplit65Bank24000Seed
end Z6969Source2277
section Z6969Source2278
set_option autoImplicit true
set_option Elab.async false
section Merged_R6960CapSplit65Bank32000Defs
set_option Elab.async false
section
namespace CapSplit65Bank32000
noncomputable section
open K1 (I K)
open K1_13 (Geom)
open K1_13_4 hiding firstOrder secondOrder firstCut secondCut mixedWeight MixedOrder PairOrders CommonPair
open scoped Polynomial BigOperators
abbrev seedCap : ℕ := 8600
def Caps27 {R : Type*} [CommSemiring R] (a : K1_13.Shape) (F : SeedRow R) : Prop :=
  Caps a F ∧ seedDegree F ≤ seedCap
end
end CapSplit65Bank32000
end
end Merged_R6960CapSplit65Bank32000Defs
section Merged_R6960CapSplit65Bank32000Seed
set_option Elab.async false
section
namespace CapSplit65Bank32000Seed
noncomputable section
open K1 K1_13 K1_13_4 K1_13_4_2 K1_13_4_2_2
open MvPolynomial
open CapSplit65Bank32000 (Caps27)
open scoped Polynomial BigOperators
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open K1_13_4_2_2 (seedView seedCoeff flatCoeff coeff_mem_capped normalize normalize_mem_capped node_coeff toRow contactWeight_eq)
private theorem seedCoeff_eq_zero27 {F : PhysicalRow} (hS : seedDegree F ≤ 8600)
    {n : ℕ} (hn : 8600 < n) : seedCoeff n F = 0 := by
  have hdeg : (seedView F).natDegree ≤ 8600 := by
    simpa only [seedView, natDegree_optionEquivLeft, seedDegree] using hS
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hn)
private theorem mem_contact_of_origin_eq_zero27 {x v : Geom} {F : PhysicalRow}
    (hS : seedDegree F ≤ 8600)
    (h : ∀ n : Fin 8601, origin (normalize x v (flatCoeff n F)) = 0) :
    F ∈ contactAt x v := by
  apply (mem_contactAt x v F).mpr
  intro e
  let P := (backwardShift x v F).coeff (e.some.optionElim (e none))
  let E := Polynomial.taylorEquiv x
  have hE : E ((Polynomial.X - Polynomial.C x) ^ (5000 - 3 * e (some 0))) =
      Polynomial.X ^ (5000 - 3 * e (some 0)) := by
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
  by_cases hn : e none < 8601
  · have hz := congrArg (fun Q : Flat => Q.coeff (e.some.optionElim i)) (h ⟨e none, hn⟩)
    change (weightedTruncation contactWeight 5000
      (shear (normalize x v (flatCoeff (e none) F)))).coeff (e.some.optionElim i) = 0 at hz
    have hlt : (e.some.optionElim i).weight contactWeight < 5000 := by
      rw [contactWeight_eq]
      change i + 3 * e (some 0) < 5000
      omega
    rw [coeff_weightedTruncation] at hz
    simpa only [hlt, ite_true] using hz
  · have hz := seedCoeff_eq_zero27 hS (n := e none) (by omega)
    have hz' : flatCoeff (e none) F = 0 := by
      change toRow.symm (seedCoeff (e none) F) = 0
      rw [hz, map_zero]
    simp [hz']
private def nodeInput (b : Bank) (x v : Geom) (V : Submodule Geom PhysicalRow)
    (hcap : ∀ F ∈ V, Caps27 b.box F) (n : Fin 8601) : V →ₗ[Geom] Capped b.box.b :=
  ((normalize x v).toLinearMap ∘ₗ flatCoeff n ∘ₗ V.subtype).codRestrict _
    (fun F => normalize_mem_capped (coeff_mem_capped (hcap F F.2).1 n) x v)
private def nodeMap (b : Bank) (x v : Geom) (V : Submodule Geom PhysicalRow)
    (hcap : ∀ F ∈ V, Caps27 b.box F) : V →ₗ[Geom] (Fin 8601 → cappedRange b.box.b) :=
  LinearMap.pi fun n =>
    (origin.domRestrict (Capped b.box.b)).rangeRestrict ∘ₗ nodeInput b x v V hcap n
theorem codim_le_cappedRange27 (b : Bank) (x v : Geom) (V : Submodule Geom PhysicalRow)
    [Module.Finite Geom V] (hcap : ∀ F ∈ V, Caps27 b.box F) :
    codimIn V (contactAt x v) ≤ 8601 * Module.finrank Geom (cappedRange b.box.b) := by
  let A := nodeMap b x v V hcap
  have hzero (F : A.ker) : (F.1 : PhysicalRow) ∈ contactAt x v := by
    apply mem_contact_of_origin_eq_zero27 (hcap F.1 F.1.2).2
    intro n
    have h := congrFun (LinearMap.mem_ker.mp F.2) n
    have hval := congrArg (fun z : cappedRange b.box.b => z.val) h
    change origin (normalize x v (flatCoeff n F.1.1)) = 0 at hval
    exact hval
  let f : A.ker →ₗ[Geom] ↥(V ⊓ contactAt x v) :=
    (V.subtype ∘ₗ A.ker.subtype).codRestrict _ fun F => Submodule.mem_inf.mpr ⟨F.1.2, hzero F⟩
  have hf : Function.Injective f := by
    intro p q h
    apply Subtype.ext
    apply Subtype.ext
    have he := congrArg (fun s : ↥(V ⊓ contactAt x v) => (s : PhysicalRow)) h
    exact he
  have hk := LinearMap.finrank_le_finrank_of_injective (f := f) hf
  have hr := Submodule.finrank_le A.range
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hr
  have hnull := LinearMap.finrank_range_add_finrank_ker (K := Geom)
    (V := ↥V) (V₂ := Fin 8601 → cappedRange b.box.b) A
  unfold codimIn
  omega
end
end CapSplit65Bank32000Seed
end
section
namespace CapSplit65Bank32000Seed
noncomputable section
open K1 K1_13 K1_13_4 K1_13_4_2 K1_13_4_2_2
open CapSplit65Bank32000 (Caps27)
open scoped Polynomial BigOperators
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open K1_13_4_2_2 (bank_bound plane_rank_le)
theorem contact_bound27 : ∀ (b : Bank) (x v : Geom) (V : Submodule Geom PhysicalRow),
    Module.Finite Geom V → (∀ F ∈ V, Caps27 b.box F) →
    codimIn V (contactAt x v) ≤ 8601 * b.nodeRank := by
  intro b x v V hV hcap
  let : Module.Finite Geom V := hV
  obtain ⟨p, hp⟩ := bank_bound K1_13_4_2_2_3.proof K1_13_4_2_2_4.proof
    K1_13_4_2_2_5.proof K1_13_4_2_2_6.proof b
  apply (codim_le_cappedRange27 b x v V hcap).trans
  apply Nat.mul_le_mul_left
  apply (cappedRange_le_sum b.box.b (fun q k => blockBound q (offset k) (p q k)) ?_).trans hp
  intro q hq k hk
  have hB : b.box.b + 1 ≤ 6821 := by cases b <;> decide
  exact (rank_originBlock_le_plane q k).trans
    (plane_rank_le K1_13_4_2_2_1.proof K1_13_4_2_2_2.proof (hq.trans_le hB) hk (p q k))
end
end CapSplit65Bank32000Seed
end
section
namespace CapSplit65Bank32000Seed
noncomputable section
open K1 K1_13 K1_13_4 K1_13_4_2 K1_13_4_2_3
open CapSplit65Bank32000 (Caps27)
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
          (p q F c).natDegree ≤ 8600 + (a.b - q.val) ∧
          algebraMap (Polynomial Geom) GenericSeed (p q F c) =
            (algebraMap (Polynomial Geom) GenericSeed D) ^ (a.b - q.val) *
              localCoeff a α q.val c (centered z₀ F)
end
end CapSplit65Bank32000Seed
end
section
namespace CapSplit65Bank32000Seed
noncomputable section
open K1 K1_13 K1_13_4 K1_13_4_2 K1_13_4_2_3 K1_13_4_2_3_2
open CapSplit65Bank32000 (Caps27)
open scoped Polynomial BigOperators
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open K1_13_4_2_3_2 (cleared cleared_apply clearedFactor support_bounds grade_sub centered_admissible map_cleared seedMap grade)
private theorem cleared_degree27 {a : Shape} {α : Geom} {N D : (Polynomial Geom)}
    (hN : N.natDegree ≤ 1) (hD : D.natDegree ≤ 1) {F : PhysicalRow} (hF : Caps27 a F)
    (q : Fin (a.b + 1)) (c : JetCoeff a q.val) :
    (cleared a α N D q F c).natDegree ≤ 8600 + (a.b - q.val) := by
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
    have hU : m none ≤ 8600 :=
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
end CapSplit65Bank32000Seed
end
end Merged_R6960CapSplit65Bank32000Seed
end Z6969Source2278
section
namespace CapSplit65Slots
noncomputable section
open K1 K1_13 K1_13_4
open K1_13_4_4 (capSpace mem_capSpace toGeneric_caps toGeneric_injective)
open CapSplit65 (Caps27 Source27)
open scoped Polynomial BigOperators
set_option maxHeartbeats 1000000
set_option maxRecDepth 1024
open K1_13_4_4 (Exponent slotExponent sum_value_choices sum_index_choices sum_odds rank_le_coeffs sum_squares)
def topSlots (a : ℕ) : ℕ := 8601 * 5671 * (1151 - a)^2
def capSpace27 (a : Shape) : Submodule GenericX GenericRow :=
  capSpace a ⊓
  MvPolynomial.restrictWeightedDegree (Pi.single (none : SeedVar) 1) (CapSplit65.seedCap a)
theorem mem_capSpace27 {a : Shape} {F : GenericRow} : F ∈ capSpace27 a ↔ Caps27 a F := by
  classical
  simp only [capSpace27, Submodule.mem_inf, mem_capSpace,
    MvPolynomial.mem_restrictWeightedDegree_iff_weightedTotalDegree_le,
    MvPolynomial.weightedTotalDegree_piSingle, Caps27, CapSplit65.seedCap, seedDegree]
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
end
end CapSplit65Slots
end
section
namespace CapSplit65Factors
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
  (MvPolynomial.restrictWeightedDegree (Pi.single (none : SeedVar) 1) 8600).restrictScalars Geom
theorem mem_seedSpace {F : PhysicalRow} : F ∈ seedSpace ↔ seedDegree F ≤ 8600 := by
  simp only [seedSpace, Submodule.restrictScalars_mem,
    MvPolynomial.mem_restrictWeightedDegree_iff_weightedTotalDegree_le,
    MvPolynomial.weightedTotalDegree_piSingle, seedDegree]
end
end CapSplit65Factors
end
section
namespace CapSplit65Quotient
noncomputable section
open K1 K1_13
open K1_13_4 hiding secondCut
open K1_13_4_4 (Exponent slotExponent rank_le_coeffs multiples mem_multiples weighted_pow)
open CapSplit65 (Caps27)
open CapSplit65Slots (layerSpan layerSpan_caps)
open MvPolynomial
open scoped BigOperators
@[irreducible] def tuples (b j k u : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (Finset.range (1151-k)).biUnion (fun a =>
    (Finset.range (2301-j-2*a)).biUnion (fun q =>
      (Finset.range (6821-b-a-q)).biUnion (fun i =>
        (Finset.range (8601-u)).image (fun z => (a,q,i,z)))))
private theorem exponent_mem {b j k u : ℕ} {m : Exponent}
    (hB : b + (m (some 0) + m (some 1) + m (some 2)) ≤ 6820)
    (hJ : j + (m (some 1) + 2 * m (some 2)) ≤ 2300)
    (hT : k + m (some 2) ≤ 1150)
    (hU : u + m none ≤ 8600) :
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
    n * seedDegree D + seedDegree Q ≤ 8600 := by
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
        ∑ i ∈ Finset.range (6821-k-j), ∑ z ∈ Finset.range 8601, F (k,j,i,z) := by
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
    (hT : m (some 2) ≤ 1150) (hU : m none ≤ 8600) :
    m ∈ axisBox.image slotExponent := by
  unfold axisBox
  exact exponent_mem (b := 0) (j := 0) (k := 0) (u := 0) (m := m)
    (by simpa only [Nat.zero_add] using hB) (by simpa only [Nat.zero_add] using hJ)
    (by simpa only [Nat.zero_add] using hT) (by simpa only [Nat.zero_add] using hU)
/-
A simultaneous quotient count. Shifting the jet-index coordinate by a and
removing d total positions preserves a rectangular seed interval of length
8601-u. The identity for the remaining jet slots uses the fact d ≤ 4520.
The top-derivative specialization is adapted from Mahmoud514, PR 812.
-/
open K1_13_4_4 (sum_value_choices sum_index_choices)
def jointSlots (a d u : ℕ) := (8601-u) * (5671 - d) * (1151-a)^2
private def jointTuples (a d u : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (Finset.Ico a 1151).biUnion (fun k =>
    (Finset.range (2301 - 2*k)).biUnion (fun j =>
      (Finset.range (6821 - k - j - d)).biUnion (fun i =>
        (Finset.range (8601-u)).image (fun z => (k, j, i, z)))))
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
        ∑ _ ∈ Finset.range (6821 - k - j - d), (8601-u) := by
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun k _ => ?_)
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j _ => ?_)
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ => ?_)
      exact Finset.card_image_le.trans_eq (Finset.card_range _)
    _ = jointSlots a d u := by
      unfold jointSlots
      simp only [Finset.sum_const, Finset.card_range, Nat.nsmul_eq_mul]
      calc
        _ = ∑ k ∈ Finset.Ico a 1151, ((8601-u) * (5671-d)) * (2301 - 2*k) := by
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
end CapSplit65Quotient
end
section
namespace CapSplit65
noncomputable section
open K1_13 K1_13_4 Polynomial
open scoped Polynomial BigOperators Pointwise
set_option maxRecDepth 4000
set_option maxHeartbeats 1000000
open K1_13_4_6 (Fiber toFiber embedConstant toFiber_injective coprime_in_fiber exists_constant_nonroot coprime_linear asSeedPoly_ne_zero deg deg_pad_coeff deg_resultant)
def seedResultant27 (F G : GenericRow) : Lower :=
  Polynomial.resultant (asSeedPoly F) (asSeedPoly G) 6845 8600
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
    (hfg : IsRelPrime F G) (hf : seedDegree F ≤ 6845) (hg : seedDegree G ≤ 8600) :
    ∃ a b : (Polynomial Geom), (asSeedPoly (pad F a)).natDegree = 6845 ∧
      (asSeedPoly (pad G b)).natDegree = 8600 ∧ seedResultant27 (pad F a) (pad G b) ≠ 0 := by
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
  let p := ((Polynomial.X : (Polynomial Geom)) - C a) ^ (6845 - (asSeedPoly F).natDegree)
  let q := ((Polynomial.X : (Polynomial Geom)) - C b) ^ (8600 - (asSeedPoly G).natDegree)
  have hp : (asSeedPoly (pad F p)).natDegree = 6845 := pad_degree27 F hF hf a
  have hq : (asSeedPoly (pad G q)).natDegree = 8600 := pad_degree27 G hG hg b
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
end
end CapSplit65
end
-- Reuse the factor-pair argument from Link09Pole with separate fixed and moving budgets.
set_option Elab.async false
section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
namespace CapSplit65
noncomputable section
open K1 (I K)
open K1_13 (Geom)
open K1_13_4 hiding firstOrder secondOrder firstCut secondCut mixedWeight MixedOrder PairOrders CommonPair
open scoped Polynomial BigOperators
structure CommonPair70 (F G : GenericRow) where
  fixed : Finset GenericRow
  moving : Finset GenericRow
  pure : (Polynomial GenericX)
  exponent : GenericRow → ℕ
  left : GenericRow
  right : GenericRow
  pure_ne : pure ≠ 0
  pure_degree : pure.natDegree ≤ 59600
  fixed_pos : ∀ f ∈ fixed, 0 < exponent f
  fixed_kind : ∀ f ∈ fixed, Irreducible f ∧ 0 < jetTotal f ∧ seedDegree f = 0
  moving_kind : ∀ f ∈ moving, Irreducible f ∧ 0 < jetTotal f ∧
    0 < seedDegree f ∧ f.degreeOf (some 2) = 0
  fixed_total : jetTotal (∏ f ∈ fixed, f) ≤ 399
  fixed_index : jetIndex (∏ f ∈ fixed, f) ≤ 119
  moving_total : jetTotal (∏ f ∈ moving, f) ≤ 7
  moving_index : jetIndex (∏ f ∈ moving, f) ≤ 2
  moving_seed : seedDegree (∏ f ∈ moving, f) ≤ 45
  moving_total_seed : jetTotal (∏ f ∈ moving, f) * seedDegree (∏ f ∈ moving, f) ≤ 125
  moving_index_seed : (2 * jetIndex (∏ f ∈ moving, f) + 1) * seedDegree (∏ f ∈ moving, f) ≤ 80
  left_eq : F = (pureSeed pure * (∏ f ∈ fixed, f ^ exponent f) *
    (∏ f ∈ moving, f ^ exponent f)) * left
  right_eq : G = (pureSeed pure * (∏ f ∈ fixed, f ^ exponent f) *
    (∏ f ∈ moving, f ^ exponent f)) * right
  left_ne : left ≠ 0
  right_ne : right ≠ 0
  proper : IsRelPrime left right
  left_caps : Caps27 firstBox left
  right_caps : Caps27 secondBox right
end
end CapSplit65
namespace CapSplit65Factors
noncomputable section
open K1 K1_13
open K1_13_4 hiding secondCut mixedWeight CommonPair
open K1_13_4_4 (FactorsFor factorProduct)
open CapSplit65 (CommonPair70 Caps27)
open scoped Polynomial BigOperators
open K1_13_4_4 (pureEval pureEval_section pure_degree_le caps_of_dvd)
private theorem seed_of_dvd70 {F Q : GenericRow} {cap : ℕ} (hF : F ≠ 0) (hs : seedDegree F ≤ cap)
    (hQ : Q ∣ F) : seedDegree Q ≤ cap := by
  simpa only [seedDegree, MvPolynomial.weightedTotalDegree_piSingle] using
    (MvPolynomial.weightedTotalDegree_le_of_dvd (Pi.single (none : SeedVar) 1) hQ hF).trans
      (by simpa only [seedDegree, MvPolynomial.weightedTotalDegree_piSingle] using hs)
theorem factor_pair70
    (F G : GenericRow) (hF : F ≠ 0) (hG : G ≠ 0)
    (hFCap : Caps27 firstBox F) (hGCap : Caps27 secondBox G)
    (hfixed : ∀ A, FactorsFor false A → (∀ f ∈ A, f ∣ F ∧ f ∣ G) →
      jetTotal (factorProduct A) ≤ 399 ∧ jetIndex (factorProduct A) ≤ 119)
    (hmoving : ∀ A, FactorsFor true A → (∀ f ∈ A, f ∣ F ∧ f ∣ G) →
      jetTotal (factorProduct A) ≤ 7 ∧ jetIndex (factorProduct A) ≤ 2 ∧
      seedDegree (factorProduct A) ≤ 45 ∧
      jetTotal (factorProduct A) * seedDegree (factorProduct A) ≤ 125 ∧
      (2 * jetIndex (factorProduct A) + 1) * seedDegree (factorProduct A) ≤ 80 ∧ ∀ f ∈ A, f.degreeOf (some 2) = 0) :
    Nonempty (CommonPair70 F G) := by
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
    fixed_pos := fun f hf => Multiset.count_pos.mpr (Multiset.mem_toFinset.mp
      (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).1)
    fixed_kind := fun f hf => ⟨hfix.irreducible f hf, hfix.jets f hf, hfix.seed f hf⟩
    moving_kind := fun f hf => ⟨hmov.irreducible f hf, hmov.jets f hf, hmov.seed f hf, hlow f hf⟩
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
    left_caps := ⟨caps_of_dvd hF hFCap.1 ⟨D, hF'.trans (mul_comm _ _)⟩, seed_of_dvd70 hF hFCap.2 ⟨D, hF'.trans (mul_comm _ _)⟩⟩
    right_caps := ⟨caps_of_dvd hG hGCap.1 ⟨D, hG'.trans (mul_comm _ _)⟩, seed_of_dvd70 hG hGCap.2 ⟨D, hG'.trans (mul_comm _ _)⟩⟩
  }⟩
end
end CapSplit65Factors
end

section
namespace Koala6971.HeightContact
noncomputable section
open K1 K1_13
open K1_13_4
def filteredRowsSplit65 {Γ s} (w : I → K) (P : PoleData Γ s) (L : ResidueChart P) (h cut : ℕ) :
    Submodule Geom PhysicalRow := Submodule.span Geom
      {Q | ∃ t F a, CapSplit65.Source27 w P L secondBox t F ∧
        t + weightAt h a ≤ cut ∧ Q = mixedHasse a F}
end
end Koala6971.HeightContact
end
-- Layer6971HeightFactors
section
set_option Elab.async false
set_option autoImplicit true
namespace Koala6971.HeightFactorsSplit65
noncomputable section
open Koala6971.HeightContact
open K1 K1_13
open K1_13_4 hiding firstCut secondCut mixedWeight CommonPair
open scoped Polynomial BigOperators
structure Profile where
  height : ℕ
  cut : ℕ
  rank : ℕ
  positive : 0 < 3*height
  top : (3*height)*23930370419960625 < rank
  fixB : 48243*(8601*21445461275685) < rank*400
  fixJ : 48243*(8601*6053692758425) < rank*120
  moveB : (3*height)*(8601*21445461275685) < rank*8
  moveJ : (3*height)*(8601*6053692758425) < rank*3
  moveS : (3*height)*277861066167405300 < rank*26
variable (cfg : Profile)
open K1_13_4_4_1 (Exponent polePower weight bank mem_bank boundary below_boundary independent_generic)
open CapSplit65Factors (seedSpace mem_seedSpace factor_pair70)
open CapSplit65Slots (layerSpan layerSpan_caps capSpace27 mem_capSpace27 toGeneric_caps27)
open K1_13_4_4 (FactorsFor factorProduct mixedHasse_zero toGeneric_caps cutoff_sum_le multiples mem_multiples weighted_pow rowMap toGeneric_ne_zero mixedHasse_caps)
open K1_13_4_4_2 (line line_zero line_toGeneric transverse pow_dvd_of_coeff positive_jet_degree)
open CapSplit65 (Caps27 HasRank27)
open CapSplit65Quotient (axisBox axisWeight axis_rank)
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
private def bank27 {Γ s} (w : I → K) (P : PoleData Γ s) (L : ResidueChart P) (t : ℕ) :
    Submodule Geom PhysicalRow := bank w P L t ⊓ seedSpace
private theorem mem_bank27 {Γ s} (w : I → K) (P : PoleData Γ s) (L : ResidueChart P)
    (t : ℕ) (F : PhysicalRow) : F ∈ bank27 w P L t ↔ CapSplit65.Source27 w P L secondBox t F := by
  rw [bank27, Submodule.mem_inf, mem_bank, mem_seedSpace]
  rfl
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
    obtain ⟨⟨hc, hcut, hphys, hpole⟩, hseed⟩ := (mem_bank27 w P L _ _).mp F.val.property
    have hz : boundary P.H.natDegree (t + 1) F.val.val = 0 := LinearMap.mem_ker.mp F.property
    apply (mem_bank27 w P L _ _).mpr
    refine ⟨⟨hc, fun m hm => ?_, hphys, hpole⟩, hseed⟩
    have h := below_boundary hcut hz m hm
    change ((F.val.val).coeff m).natDegree + weight P.H.natDegree m ≤ t + polePower * P.H.natDegree
    omega
  apply LinearMap.finrank_le_finrank_of_injective (f := f.codRestrict _ hm)
  intro F G he
  have heq := congrArg (fun Q : bank27 w P L t => Q.val) he
  exact Subtype.ext (Subtype.ext heq)
theorem telescope (w : I → K) (Γ : Finset K) (s : K → (Polynomial K)) (P : PoleData Γ s)
    (L : ResidueChart P) (hr : CapSplit65.HasRank27 w P L secondBox cfg.cut cfg.rank) :
    ∃ r : ℕ → ℕ, cfg.rank ≤ ∑ t ∈ Finset.range (cfg.cut + 1), r t ∧
      ∀ t ≤ cfg.cut, ∃ e : Fin (r t) → GenericRow,
        LinearIndependent GenericX e ∧ ∀ i, e i ∈ CapSplit65Slots.layerSpan w P L t := by
  classical
  let r (t : ℕ) := Module.finrank Geom (bankEval27 w P L t).range
  refine ⟨r, ?_, fun t _ => ?_⟩
  · have hzero : (bankEval27 w P L 0).ker = ⊥ := by
      apply LinearMap.ker_eq_bot'.mpr
      intro F hz
      have hsrc := ((mem_bank27 w P L _ _).mp F.property).1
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
    have hsrc (i : Fin (r t)) : CapSplit65.Source27 w P L secondBox t (e i).val :=
      (mem_bank27 w P L _ _).mp (e i).property
    refine ⟨fun i => toGeneric (e i).val,
      independent_generic (fun i => (e i).val) (fun i => (hsrc i).1.2.1) ?_,
      fun i => Submodule.subset_span ⟨(e i).val, hsrc i, rfl⟩⟩
    have h : LinearIndependent Geom (fun i => (b i).val) :=
      b.linearIndependent.map' (bankEval27 w P L t).range.subtype
        (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
    have heq : (fun i => boundary P.H.natDegree t (e i).val) = fun i => (b i).val := funext he
    rwa [heq]
def reserveCost (moving : Bool) : ℕ := if moving then (3*cfg.height) else 48243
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
      ∀ i, u i ∈ layerSpan w P L t)
    (hdvd : ∀ t ≤ cfg.cut, layerSpan w P L t ≤ multiples (D ^ layerPower cfg e t))
    (v : SeedVar → ℕ) (V : ℕ)
    (hcap : ∀ R : GenericRow, Caps27 secondBox R → R.weightedTotalDegree v ≤ V) :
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
    (hs : seedDegree F ≤ 8600) : seedDegree (mixedHasse a F) ≤ 8600 := by
  classical
  simpa only [seedDegree, MvPolynomial.weightedTotalDegree_piSingle] using
    (K1_13_4_4.mixedHasse_weightedDegree_le (Pi.single (none : SeedVar) 1) a F).trans
      (by simpa only [seedDegree, MvPolynomial.weightedTotalDegree_piSingle] using hs)
private theorem has_nonzero_necessary {Γ s} {w : I → K} {P : PoleData Γ s}
    {L : ResidueChart P} (hr : HasRank27 w P L secondBox cfg.cut cfg.rank) :
    ∃ G : filteredRowsSplit65 w P L cfg.height cfg.cut, G ≠ 0 := by
  obtain ⟨e, he, hs⟩ := hr
  let i : Fin cfg.rank := ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) cfg.top⟩
  have hmem : e i ∈ filteredRowsSplit65 w P L cfg.height cfg.cut := by
    apply Submodule.subset_span
    exact ⟨cfg.cut, e i, 0, hs i, by simp [weightAt], (mixedHasse_zero _).symm⟩
  refine ⟨⟨e i, hmem⟩, fun h => he.ne_zero i ?_⟩
  exact congrArg (fun Q : filteredRowsSplit65 w P L cfg.height cfg.cut => Q.val) h
private theorem necessary_caps {Γ s} {w : I → K} {P : PoleData Γ s}
    {L : ResidueChart P} {Q : PhysicalRow} (hQ : Q ∈ filteredRowsSplit65 w P L cfg.height cfg.cut) :
    Caps27 secondBox (toGeneric Q) := by
  have hle : filteredRowsSplit65 w P L cfg.height cfg.cut ≤ ((capSpace27 secondBox).restrictScalars Geom).comap rowMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨t, F, a, hF, _, rfl⟩
    exact mem_capSpace27.mpr (toGeneric_caps27 ⟨mixedHasse_caps a F hF.1.1, mixedHasse_seed27 a F hF.2⟩)
  exact mem_capSpace27.mp (hle hQ)
private theorem select_row {Γ s} {w : I → K} {P : PoleData Γ s} {L : ResidueChart P}
    {F : PhysicalRow} (hF : F ≠ 0) (hr : HasRank27 w P L secondBox cfg.cut cfg.rank) :
    ∃ G, G ∈ filteredRowsSplit65 w P L cfg.height cfg.cut ∧ G ≠ 0 ∧
      ∀ f : GenericRow, Irreducible f → f ∣ toGeneric F → f ∣ toGeneric G →
        ∀ Q ∈ filteredRowsSplit65 w P L cfg.height cfg.cut, f ∣ toGeneric Q := by
  classical
  let N := filteredRowsSplit65 w P L cfg.height cfg.cut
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
    (hcommon : ∀ f ∈ A, ∀ Q ∈ filteredRowsSplit65 w P L cfg.height cfg.cut, f ∣ toGeneric Q)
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
open CapSplit65Quotient (jointSlots joint_rank top_axes)

def mixedCost (b j u n : ℕ) :=
  jointSlots (n*j/2) (min 4520 (n*b)) (n*u)

private theorem mixed_bound {Γ s} {w : I → K} {P : PoleData Γ s}
    {L : ResidueChart P} {r : ℕ → ℕ} {D : GenericRow} (hD : D ≠ 0)
    (hr : cfg.rank ≤ ∑ t ∈ Finset.range (cfg.cut + 1), r t)
    (hb : ∀ t ≤ cfg.cut, ∃ v : Fin (r t) → GenericRow,
      LinearIndependent GenericX v ∧ ∀ i, v i ∈ layerSpan w P L t)
    (hdvd : ∀ t ≤ cfg.cut, layerSpan w P L t ≤ multiples (D ^ layerPower cfg (3*cfg.height) t))
    (b j u : ℕ) (hp : 0 < u)
    (hB : 2*b+j ≤ 2*jetTotal D) (hJ : j ≤ jetIndex D) (hU : u ≤ seedDegree D) :
    23930370419960625 < ∑ k ∈ Finset.range (8600/u), mixedCost b j u (1+k) := by
  have cmp (t : ℕ) (ht : t ≤ cfg.cut) :
      r t ≤ mixedCost b j u (1 + (cfg.cut-t)/(3*cfg.height)) := by
    let n := layerPower cfg (3*cfg.height) t
    change r t ≤ jointSlots (n*j/2) (min 4520 (n*b)) (n*u)
    refine joint_rank (n := n) hD (hb t ht) (hdvd t ht) ?_ ?_ (Nat.mul_le_mul_left n hU) (min_le_left _ _)
    · have hbn := Nat.mul_le_mul_left n hB
      have hh : 2*(n*b) + n*j ≤ 2*(n*jetTotal D) := by
        simpa only [Nat.mul_add, Nat.mul_left_comm n 2] using hbn
      dsimp only [n] at *
      omega
    · have hh := Nat.mul_le_mul_left n hJ
      dsimp only [n] at *
      omega
  have ht (k : ℕ) (hk : 8600/u ≤ k) : mixedCost b j u (1+k) = 0 := by
    have H := (Nat.div_lt_iff_lt_mul hp).mp (show 8600/u < 1+k by omega)
    simp [mixedCost, jointSlots, show 8601-(1+k)*u = 0 by omega]
  have fit := cutoff_sum_le (W := cfg.cut) (n := 8600/u) cfg.positive
    r (fun k => mixedCost b j u (1+k)) cmp ht
  exact Nat.lt_of_mul_lt_mul_left (cfg.top.trans_le (hr.trans fit))


set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
private theorem topSum :
    (∑ k ∈ Finset.range 1150, mixedCost 0 2 1 (1+k)) ≤ 23930370419960625 := by
  rw [← Contact83TaperBudget.sumRange_eq]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
private theorem test_6_0 :
    (∑ k ∈ Finset.range (8600/21), mixedCost 6 0 21 (1+k)) ≤ 23930370419960625 := by
  rw [← Contact83TaperBudget.sumRange_eq]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
private theorem test_7_0 :
    (∑ k ∈ Finset.range (8600/18), mixedCost 7 0 18 (1+k)) ≤ 23930370419960625 := by
  rw [← Contact83TaperBudget.sumRange_eq]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
private theorem test_0_2 :
    (∑ k ∈ Finset.range (8600/17), mixedCost 0 2 17 (1+k)) ≤ 23930370419960625 := by
  rw [← Contact83TaperBudget.sumRange_eq]
  decide +kernel


private theorem mixed_exclusion {Γ s} {w : I → K} {P : PoleData Γ s}
    {L : ResidueChart P} {r : ℕ → ℕ} {A : Finset GenericRow} (hA : FactorsFor true A)
    (hr : cfg.rank ≤ ∑ t ∈ Finset.range (cfg.cut + 1), r t)
    (hb : ∀ t ≤ cfg.cut, ∃ v : Fin (r t) → GenericRow,
      LinearIndependent GenericX v ∧ ∀ i, v i ∈ layerSpan w P L t)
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
      change r t ≤ jointSlots (n * 2 / 2) (min 4520 (n * 0)) (n * 1)
      refine joint_rank (n := n) (product_ne_zero hA) (hb t he) (hdvd t he) ?_ ?_
        (Nat.mul_le_mul_left n hp) (min_le_left _ _)
      · have := Nat.mul_le_mul_left n ht
        dsimp only [n] at *
        omega
      · have := Nat.mul_le_mul_left n hj
        dsimp only [n] at *
        omega
    have fit := cutoff_sum_le (W := cfg.cut) (n := 1150) cfg.positive
      r (fun k => mixedCost 0 2 1 (1+k)) cmp (fun k hk => by
        simp [mixedCost,jointSlots,show 1151 - (1+k) = 0 by omega])
    exact (not_le_of_gt cfg.top) (hr.trans (fit.trans (Nat.mul_le_mul_left _ topSum)))
  intro f hf
  have hfd : f ∣ factorProduct A := Finset.dvd_prod_of_mem id hf
  have h := (MvPolynomial.weightedTotalDegree_le_of_dvd v hfd (product_ne_zero hA)).trans_eq hzero
  simpa only [v, MvPolynomial.weightedTotalDegree_piSingle, Nat.le_zero] using h

private theorem product_bounds {Γ s} {w : I → K} {P : PoleData Γ s}
    {L : ResidueChart P} {r : ℕ → ℕ} {A : Finset GenericRow} (hA : FactorsFor true A)
    (hr : cfg.rank ≤ ∑ t ∈ Finset.range (cfg.cut + 1), r t)
    (hb : ∀ t ≤ cfg.cut, ∃ v : Fin (r t) → GenericRow,
      LinearIndependent GenericX v ∧ ∀ i, v i ∈ layerSpan w P L t)
    (hdvd : ∀ t ≤ cfg.cut,
      layerSpan w P L t ≤ multiples (factorProduct A ^ layerPower cfg (3*cfg.height) t))
    (ht : jetTotal (factorProduct A) < 8) (hj : jetIndex (factorProduct A) < 3)
    (hs : seedDegree (factorProduct A) < 26) :
    jetTotal (factorProduct A) * seedDegree (factorProduct A) ≤ 125 ∧
    (2 * jetIndex (factorProduct A) + 1) * seedDegree (factorProduct A) ≤ 80 := by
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
  change jetTotal D * seedDegree D ≤ 125 ∧ (2 * jetIndex D + 1) * seedDegree D ≤ 80
  change jetTotal D < 8 at ht
  change jetIndex D < 3 at hj
  change seedDegree D < 26 at hs
  constructor
  · interval_cases h : jetTotal D
    all_goals first | omega | by_contra! hbad
    · exact (not_lt_of_ge test_6_0) (hm 6 0 21 (by decide)
        (by decide) (by omega)
        (by change 21 ≤ seedDegree D; omega))
    · exact (not_lt_of_ge test_7_0) (hm 7 0 18 (by decide)
        (by decide) (by omega)
        (by change 18 ≤ seedDegree D; omega))
  · interval_cases h : jetIndex D
    all_goals first | omega | by_contra! hbad
    · have hpos := pos (by omega)
      exact (not_lt_of_ge test_0_2) (hm 0 2 17 (by decide)
        (by change 2*0+2 ≤ 2*jetTotal D; omega)
        (by decide)
        (by change 17 ≤ seedDegree D; omega))
private theorem total_room :
    (∑ x ∈ CapSplit65Quotient.axisBox,
      (6820 - CapSplit65Quotient.axisWeight CapSplit65Quotient.totalAxis x)) =
      8601 * 21445461275685 := by
  rw [CapSplit65Quotient.sum_axisBox]
  simp only [CapSplit65Quotient.total_axisWeight, R6970CapSplit65.with_seed,
    R6970FatMoments2297.total_room]
private theorem index_room :
    (∑ x ∈ CapSplit65Quotient.axisBox,
      (2300 - CapSplit65Quotient.axisWeight CapSplit65Quotient.indexAxis x)) =
      8601 * 6053692758425 := by
  rw [CapSplit65Quotient.sum_axisBox]
  simp only [CapSplit65Quotient.index_axisWeight, R6970CapSplit65.with_seed,
    R6970FatMoments2297.index_room]
private theorem seed_room :
    (∑ x ∈ CapSplit65Quotient.axisBox,
      (8600 - CapSplit65Quotient.axisWeight CapSplit65Quotient.seedAxis x)) =
      277861066167405300 := by
  rw [CapSplit65Quotient.sum_axisBox]
  simpa only [CapSplit65Quotient.seed_axisWeight, R6970FatMoments.sumJets]
    using R6970CapSplit65.seed_room
theorem select (w : I → K) (Γ : Finset K) (s : K → Polynomial K)
    (P : PoleData Γ s) (L : ResidueChart P) (F : PhysicalRow) (hF : F ≠ 0)
    (hFCaps : Caps27 firstBox F) (hRank : HasRank27 w P L secondBox cfg.cut cfg.rank) :
    ∃ G, G ∈ filteredRowsSplit65 w P L cfg.height cfg.cut ∧ Nonempty (CapSplit65.CommonPair70 (toGeneric F) (toGeneric G)) := by
  classical
  obtain ⟨r, hr, hb⟩ := telescope cfg w Γ s P L hRank
  obtain ⟨G, hG, hGne, hchoose⟩ := select_row cfg hF hRank
  have hdiv (moving : Bool) (A : Finset GenericRow) (hA : FactorsFor moving A)
      (hcomm : ∀ f ∈ A, f ∣ toGeneric F ∧ f ∣ toGeneric G) :
      ∀ t ≤ cfg.cut, layerSpan w P L t ≤
        multiples (factorProduct A ^ layerPower cfg (reserveCost cfg moving) t) :=
    fun _ ht => layer_divides cfg hA
      (fun f hf => hchoose f (hA.irreducible f hf) (hcomm f hf).1 (hcomm f hf).2) ht
  have hbound (moving : Bool) (A : Finset GenericRow) (hA : FactorsFor moving A)
      (hcomm : ∀ f ∈ A, f ∣ toGeneric F ∧ f ∣ toGeneric G)
      (v : SeedVar → ℕ) (V : ℕ)
      (hc : ∀ R : GenericRow, Caps27 secondBox R → R.weightedTotalDegree v ≤ V) :
      cfg.rank * (factorProduct A).weightedTotalDegree v ≤
        reserveCost cfg moving * ∑ x ∈ CapSplit65Quotient.axisBox,
          (V - CapSplit65Quotient.axisWeight v x) :=
    axis_resource cfg (by cases moving; exact (by decide : 0 < 48243); exact cfg.positive) (product_ne_zero hA) hr hb
      (hdiv moving A hA hcomm) v V hc
  have hbcap (R : GenericRow) (h : Caps27 secondBox R) :
      R.weightedTotalDegree CapSplit65Quotient.totalAxis ≤ 6820 := h.1.1
  have hjcap (R : GenericRow) (h : Caps27 secondBox R) :
      R.weightedTotalDegree CapSplit65Quotient.indexAxis ≤ 2300 := h.1.2.1
  have hscap (R : GenericRow) (h : Caps27 secondBox R) :
      R.weightedTotalDegree CapSplit65Quotient.seedAxis ≤ 8600 := by
    rw [CapSplit65Quotient.seedAxis, MvPolynomial.weightedTotalDegree_piSingle]
    exact h.2
  refine ⟨G, hG, factor_pair70 _ _ (toGeneric_ne_zero hF) (toGeneric_ne_zero hGne)
    (toGeneric_caps27 hFCaps) (necessary_caps cfg hG) ?_ ?_⟩
  · intro A hA hcomm
    have hbt := hbound false A hA hcomm _ _ hbcap
    have hji := hbound false A hA hcomm _ _ hjcap
    rw [total_room] at hbt
    rw [index_room] at hji
    change cfg.rank * jetTotal (factorProduct A) ≤ 48243 * (8601 * 21445461275685) at hbt
    change cfg.rank * jetIndex (factorProduct A) ≤ 48243 * (8601 * 6053692758425) at hji
    have ht := Nat.lt_of_mul_lt_mul_left (hbt.trans_lt cfg.fixB)
    have hj := Nat.lt_of_mul_lt_mul_left (hji.trans_lt cfg.fixJ)
    exact ⟨by omega, by omega⟩
  · intro A hA hcomm
    have hbt := hbound true A hA hcomm _ _ hbcap
    have hji := hbound true A hA hcomm _ _ hjcap
    have hse := hbound true A hA hcomm _ _ hscap
    rw [total_room] at hbt
    rw [index_room] at hji
    rw [seed_room, CapSplit65Quotient.seedAxis, MvPolynomial.weightedTotalDegree_piSingle] at hse
    change cfg.rank * jetTotal (factorProduct A) ≤ (3*cfg.height) * (8601 * 21445461275685) at hbt
    change cfg.rank * jetIndex (factorProduct A) ≤ (3*cfg.height) * (8601 * 6053692758425) at hji
    change cfg.rank * seedDegree (factorProduct A) ≤ (3*cfg.height) * 277861066167405300 at hse
    have ht := Nat.lt_of_mul_lt_mul_left (hbt.trans_lt cfg.moveB)
    have hj := Nat.lt_of_mul_lt_mul_left (hji.trans_lt cfg.moveJ)
    have hs := Nat.lt_of_mul_lt_mul_left (hse.trans_lt cfg.moveS)
    obtain ⟨hbt',hji'⟩ := product_bounds cfg hA hr hb (hdiv true A hA hcomm) ht hj hs
    exact ⟨by omega, by omega, by omega, hbt', hji',
      mixed_exclusion cfg hA hr hb (hdiv true A hA hcomm)⟩
end
end Koala6971.HeightFactorsSplit65
end

-- Layer6971LayerPhysical
section
set_option Elab.async false
namespace Koala6971.TrimBank
open K1 K1_13 K1_13_4 K1_13_4_2 K1_13_4_2_1 K1_13_4_2_3_1
open Koala6971.PolePower (Clearing)
open scoped Polynomial BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12000
theorem layer_physicalSplit65 {Γ s} (b : Bank) (w : I → K) (P : PoleData Γ s) (L : ResidueChart P)
    (W : Window b P.H.natDegree) (u t n z : ℕ) (hu : u≤b.box.b+b.box.j)
    (huFull : u+b.box.j ≤ b.box.b)
    (hC : W.seed=6845 ∨ W.seed=8600)
    (cut : P0_9_4_1.cut b+(b.box.b+b.box.j)*P.H.natDegree-W.loss ≤
      t+(b.box.b+b.box.j-u)*P.H.natDegree)
    (enough : n + 262144*((W.seed+1)*b.nodeRank) + P.H.natDegree*LayerCard.cost b.box u W.seed z ≤
       (W.seed+1)*moment b.box.b (P0_9_4_1.rawBase b+2300*P.H.natDegree-W.loss) 1 (131071+P.H.natDegree) 0) :
    ∃ f : Fin n → PhysicalRow, LinearIndependent Geom f ∧
      ∀ i, Source w P L b.box t (f i) ∧ seedDegree (f i)≤W.seed := by
  classical
  obtain ⟨V,hV,fit,dimV⟩ := ambient W
  letI : Module.Finite Geom V := hV
  have clear : Clearing b.box W.seed V := by
    intro α N D hd hn he
    rcases hC with hc|hc
    · rw [hc]
      obtain ⟨v,hv⟩ := CapSplit65Bank24000Seed.proof27 b.box α N D hd hn he
      exact ⟨v,fun F m => hv F (by simpa only [CapSplit65Bank24000.Caps27,CapSplit65Bank24000.seedCap, hc] using (fit F m).1)⟩
    · rw [hc]
      obtain ⟨v,hv⟩ := CapSplit65Bank32000Seed.proof27 b.box α N D hd hn he
      exact ⟨v,fun F m => hv F (by simpa only [CapSplit65Bank32000.Caps27,CapSplit65Bank32000.seedCap, hc] using (fit F m).1)⟩
  have nodeBound (i : I) : codimIn V (contactAt (embed (node i)) (embed (w i))) ≤ (W.seed+1)*b.nodeRank := by
    rcases hC with hc|hc
    · rw [hc]
      exact CapSplit65Bank24000Seed.contact_bound27 b _ _ _ hV (fun F m => by simpa only [CapSplit65Bank24000.Caps27, CapSplit65Bank24000.seedCap,hc] using (fit F m).1)
    · rw [hc]
      exact CapSplit65Bank32000Seed.contact_bound27 b _ _ _ hV (fun F m => by simpa only [CapSplit65Bank32000.Caps27, CapSplit65Bank32000.seedCap,hc] using (fit F m).1)
  have hg (q : ℕ) : LayerCard.gate b.box (b.box.b+b.box.j-u) q z = 0 ∨
      Koala6984.Shift.count b.box (b.box.b+b.box.j-u) q = 0 := by
    by_cases h : 0 < Koala6984.Shift.count b.box (b.box.b+b.box.j-u) q
    · left; unfold LayerCard.gate LayerCard.center; rw [ite_eq_left (Or.inr h)]; simp
    · exact Or.inr (by omega)
  have hc : b.box.b ≤ W.seed := by
    rcases hC with hc|hc <;> rw [hc] <;> cases b <;> decide
  refine PoleRanks.rank P L b.box w u W.seed z t n _ hu V (fun q => Stored b.box (b.box.b+b.box.j-u) q.val (LayerCard.gate b.box (b.box.b+b.box.j-u) q.val z) z)
    (fun _ ix => discount ix)
    (fun α => layer_tests b.box α (b.box.b+b.box.j-u) z (Nat.sub_le ..) (fun q => LayerCard.gate b.box _ q z) (fun q => (min_le_left _ _).trans (LayerCard.center_le b.box _ q)) hg) clear ?_ nodeBound ?_
  · intro F m
    have h := fit F m
    exact ⟨h.1.1,h.1.2,fun e he => (h.2 e he).trans cut⟩
  · rw [dimV,volume W]
    exact (Nat.add_le_add_left (Nat.mul_le_mul_left _
      (LayerCard.debit _ _ _ _ huFull (by cases b <;> decide) hc (by cases b <;> decide))) _).trans enough
end
end Koala6971.TrimBank
end
-- Layer6971LayerBanks
set_option autoImplicit false
section
set_option Elab.async false
namespace Koala6971.TrimBank
open K1 K1_13 K1_13_4 K1_13_4_2 K1_13_4_2_1
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
private def body6789_Split (q : ℕ) := LayerCard.debitRow (Bank.first).box 8779 6845 0 q
private theorem lay6789_Splitblock0 : sumN (fun q => body6789_Split (0+q)) 56=3653727128618 := by decide +kernel
private theorem lay6789_Splitblock1 : sumN (fun q => body6789_Split (56+q)) 56=24506533688602 := by decide +kernel
private theorem lay6789_Splitblock2 : sumN (fun q => body6789_Split (112+q)) 56=65004022340362 := by decide +kernel
private theorem lay6789_Splitblock3 : sumN (fun q => body6789_Split (168+q)) 56=124251794845178 := by decide +kernel
private theorem lay6789_Splitblock4 : sumN (fun q => body6789_Split (224+q)) 56=201370873454058 := by decide +kernel
private theorem lay6789_Splitblock5 : sumN (fun q => body6789_Split (280+q)) 56=295497700907738 := by decide +kernel
private theorem lay6789_Splitblock6 : sumN (fun q => body6789_Split (336+q)) 56=405784140436682 := by decide +kernel
private theorem lay6789_Splitblock7 : sumN (fun q => body6789_Split (392+q)) 56=531397475761082 := by decide +kernel
private theorem lay6789_Splitblock8 : sumN (fun q => body6789_Split (448+q)) 56=671520411090858 := by decide +kernel
private theorem lay6789_Splitblock9 : sumN (fun q => body6789_Split (504+q)) 56=825351071125658 := by decide +kernel
private theorem lay6789_Splitblock10 : sumN (fun q => body6789_Split (560+q)) 56=992103001054858 := by decide +kernel
private theorem lay6789_Splitblock11 : sumN (fun q => body6789_Split (616+q)) 56=1171005166557562 := by decide +kernel
private theorem lay6789_Splitblock12 : sumN (fun q => body6789_Split (672+q)) 56=1361301953802602 := by decide +kernel
private theorem lay6789_Splitblock13 : sumN (fun q => body6789_Split (728+q)) 56=1562253169448538 := by decide +kernel
private theorem lay6789_Splitblock14 : sumN (fun q => body6789_Split (784+q)) 56=1773134040643658 := by decide +kernel
private theorem lay6789_Splitblock15 : sumN (fun q => body6789_Split (840+q)) 56=1993235215025978 := by decide +kernel
private theorem lay6789_Splitblock16 : sumN (fun q => body6789_Split (896+q)) 56=2221862760723242 := by decide +kernel
private theorem lay6789_Splitblock17 : sumN (fun q => body6789_Split (952+q)) 56=2458338166352922 := by decide +kernel
private theorem lay6789_Splitblock18 : sumN (fun q => body6789_Split (1008+q)) 56=2701998341022218 := by decide +kernel
private theorem lay6789_Splitblock19 : sumN (fun q => body6789_Split (1064+q)) 56=2952195614328058 := by decide +kernel
private theorem lay6789_Splitblock20 : sumN (fun q => body6789_Split (1120+q)) 56=3207819015761758 := by decide +kernel
private theorem lay6789_Splitblock21 : sumN (fun q => body6789_Split (1176+q)) 56=3455307770368244 := by decide +kernel
private theorem lay6789_Splitblock22 : sumN (fun q => body6789_Split (1232+q)) 56=3680638838317588 := by decide +kernel
private theorem lay6789_Splitblock23 : sumN (fun q => body6789_Split (1288+q)) 56=3883820910072628 := by decide +kernel
private theorem lay6789_Splitblock24 : sumN (fun q => body6789_Split (1344+q)) 56=4065596155708500 := by decide +kernel
private theorem lay6789_Splitblock25 : sumN (fun q => body6789_Split (1400+q)) 56=4226695730664820 := by decide +kernel
private theorem lay6789_Splitblock26 : sumN (fun q => body6789_Split (1456+q)) 56=4367839775745684 := by decide +kernel
private theorem lay6789_Splitblock27 : sumN (fun q => body6789_Split (1512+q)) 56=4489737417119668 := by decide +kernel
private theorem lay6789_Splitblock28 : sumN (fun q => body6789_Split (1568+q)) 56=4593086766319828 := by decide +kernel
private theorem lay6789_Splitblock29 : sumN (fun q => body6789_Split (1624+q)) 56=4678574920243700 := by decide +kernel
private theorem lay6789_Splitblock30 : sumN (fun q => body6789_Split (1680+q)) 56=4746877961153300 := by decide +kernel
private theorem lay6789_Splitblock31 : sumN (fun q => body6789_Split (1736+q)) 56=4798660956675124 := by decide +kernel
private theorem lay6789_Splitblock32 : sumN (fun q => body6789_Split (1792+q)) 56=4834577959800148 := by decide +kernel
private theorem lay6789_Splitblock33 : sumN (fun q => body6789_Split (1848+q)) 56=4855272008883828 := by decide +kernel
private theorem lay6789_Splitblock34 : sumN (fun q => body6789_Split (1904+q)) 56=4861375127646100 := by decide +kernel
private theorem lay6789_Splitblock35 : sumN (fun q => body6789_Split (1960+q)) 56=4853508325171380 := by decide +kernel
private theorem lay6789_Splitblock36 : sumN (fun q => body6789_Split (2016+q)) 56=4832281595908564 := by decide +kernel
private theorem lay6789_Splitblock37 : sumN (fun q => body6789_Split (2072+q)) 56=4798293919671028 := by decide +kernel
private theorem lay6789_Splitblock38 : sumN (fun q => body6789_Split (2128+q)) 56=4752133261636628 := by decide +kernel
private theorem lay6789_Splitblock39 : sumN (fun q => body6789_Split (2184+q)) 56=4694376572347700 := by decide +kernel
private theorem lay6789_Splitblock40 : sumN (fun q => body6789_Split (2240+q)) 56=4625589787711060 := by decide +kernel
private theorem lay6789_Splitblock41 : sumN (fun q => body6789_Split (2296+q)) 56=4547706992260754 := by decide +kernel
private theorem lay6789_Splitblock42 : sumN (fun q => body6789_Split (2352+q)) 56=4468339930128032 := by decide +kernel
private theorem lay6789_Splitblock43 : sumN (fun q => body6789_Split (2408+q)) 56=4389902229487264 := by decide +kernel
private theorem lay6789_Splitblock44 : sumN (fun q => body6789_Split (2464+q)) 56=4312395153856160 := by decide +kernel
private theorem lay6789_Splitblock45 : sumN (fun q => body6789_Split (2520+q)) 56=4235818703234720 := by decide +kernel
private theorem lay6789_Splitblock46 : sumN (fun q => body6789_Split (2576+q)) 56=4159212461008644 := by decide +kernel
private theorem lay6789_Splitblock47 : sumN (fun q => body6789_Split (2632+q)) 56=4081392657862632 := by decide +kernel
private theorem lay6789_Splitblock48 : sumN (fun q => body6789_Split (2688+q)) 56=4004424291041384 := by decide +kernel
private theorem lay6789_Splitblock49 : sumN (fun q => body6789_Split (2744+q)) 56=3928386549229800 := by decide +kernel
private theorem lay6789_Splitblock50 : sumN (fun q => body6789_Split (2800+q)) 56=3853279432427880 := by decide +kernel
private theorem lay6789_Splitblock51 : sumN (fun q => body6789_Split (2856+q)) 56=3779102940635624 := by decide +kernel
private theorem lay6789_Splitblock52 : sumN (fun q => body6789_Split (2912+q)) 56=3705857073853032 := by decide +kernel
private theorem lay6789_Splitblock53 : sumN (fun q => body6789_Split (2968+q)) 56=3633541832080104 := by decide +kernel
private theorem lay6789_Splitblock54 : sumN (fun q => body6789_Split (3024+q)) 56=3562157215316840 := by decide +kernel
private theorem lay6789_Splitblock55 : sumN (fun q => body6789_Split (3080+q)) 56=3491703223563240 := by decide +kernel
private theorem lay6789_Splitblock56 : sumN (fun q => body6789_Split (3136+q)) 56=3422179856819304 := by decide +kernel
private theorem lay6789_Splitblock57 : sumN (fun q => body6789_Split (3192+q)) 56=3353587115085032 := by decide +kernel
private theorem lay6789_Splitblock58 : sumN (fun q => body6789_Split (3248+q)) 56=3285924998360424 := by decide +kernel
private theorem lay6789_Splitblock59 : sumN (fun q => body6789_Split (3304+q)) 56=3219193506645480 := by decide +kernel
private theorem lay6789_Splitblock60 : sumN (fun q => body6789_Split (3360+q)) 56=3153392639940200 := by decide +kernel
private theorem lay6789_Splitblock61 : sumN (fun q => body6789_Split (3416+q)) 56=3088522398244584 := by decide +kernel
private theorem lay6789_Splitblock62 : sumN (fun q => body6789_Split (3472+q)) 56=3024582781558632 := by decide +kernel
private theorem lay6789_Splitblock63 : sumN (fun q => body6789_Split (3528+q)) 56=2961573789882344 := by decide +kernel
private theorem lay6789_Splitblock64 : sumN (fun q => body6789_Split (3584+q)) 56=2899495423215720 := by decide +kernel
private theorem lay6789_Splitblock65 : sumN (fun q => body6789_Split (3640+q)) 56=2838347681558760 := by decide +kernel
private theorem lay6789_Splitblock66 : sumN (fun q => body6789_Split (3696+q)) 56=2778130564911464 := by decide +kernel
private theorem lay6789_Splitblock67 : sumN (fun q => body6789_Split (3752+q)) 56=2718844073273832 := by decide +kernel
private theorem lay6789_Splitblock68 : sumN (fun q => body6789_Split (3808+q)) 56=2660488206645864 := by decide +kernel
private theorem lay6789_Splitblock69 : sumN (fun q => body6789_Split (3864+q)) 56=2603062965027560 := by decide +kernel
private theorem lay6789_Splitblock70 : sumN (fun q => body6789_Split (3920+q)) 56=2546568348418920 := by decide +kernel
private theorem lay6789_Splitblock71 : sumN (fun q => body6789_Split (3976+q)) 56=2491004356819944 := by decide +kernel
private theorem lay6789_Splitblock72 : sumN (fun q => body6789_Split (4032+q)) 56=2436370990230632 := by decide +kernel
private theorem lay6789_Splitblock73 : sumN (fun q => body6789_Split (4088+q)) 56=2382668248650984 := by decide +kernel
private theorem lay6789_Splitblock74 : sumN (fun q => body6789_Split (4144+q)) 56=2329896132081000 := by decide +kernel
private theorem lay6789_Splitblock75 : sumN (fun q => body6789_Split (4200+q)) 56=2278054640520680 := by decide +kernel
private theorem lay6789_Splitblock76 : sumN (fun q => body6789_Split (4256+q)) 56=2227143773970024 := by decide +kernel
private theorem lay6789_Splitblock77 : sumN (fun q => body6789_Split (4312+q)) 56=2177163532429032 := by decide +kernel
private theorem lay6789_Splitblock78 : sumN (fun q => body6789_Split (4368+q)) 56=2128113915897704 := by decide +kernel
private theorem lay6789_Splitblock79 : sumN (fun q => body6789_Split (4424+q)) 56=2079994924376040 := by decide +kernel
private theorem lay6789_Splitblock80 : sumN (fun q => body6789_Split (4480+q)) 56=2032806557864040 := by decide +kernel
private theorem lay6789_Splitblock81 : sumN (fun q => body6789_Split (4536+q)) 56=1986548816361704 := by decide +kernel
private theorem lay6789_Splitblock82 : sumN (fun q => body6789_Split (4592+q)) 56=1941221699869032 := by decide +kernel
private theorem lay6789_Splitblock83 : sumN (fun q => body6789_Split (4648+q)) 56=1896825208386024 := by decide +kernel
private theorem lay6789_Splitblock84 : sumN (fun q => body6789_Split (4704+q)) 56=1853359341912680 := by decide +kernel
private theorem lay6789_Splitblock85 : sumN (fun q => body6789_Split (4760+q)) 56=1810824100449000 := by decide +kernel
private theorem lay6789_Splitblock86 : sumN (fun q => body6789_Split (4816+q)) 56=1769219483994984 := by decide +kernel
private theorem lay6789_Splitblock87 : sumN (fun q => body6789_Split (4872+q)) 56=1728545492550632 := by decide +kernel
private theorem lay6789_Splitblock88 : sumN (fun q => body6789_Split (4928+q)) 56=1688802126115944 := by decide +kernel
private theorem lay6789_Splitblock89 : sumN (fun q => body6789_Split (4984+q)) 56=1649989384690920 := by decide +kernel
private theorem lay6789_Splitblock90 : sumN (fun q => body6789_Split (5040+q)) 56=1612107268275560 := by decide +kernel
private theorem lay6789_Splitblock91 : sumN (fun q => body6789_Split (5096+q)) 56=1575155776869864 := by decide +kernel
private theorem lay6789_Splitblock92 : sumN (fun q => body6789_Split (5152+q)) 56=1539134910473832 := by decide +kernel
private theorem lay6789_Splitblock93 : sumN (fun q => body6789_Split (5208+q)) 56=1504044669087464 := by decide +kernel
private theorem lay6789_Splitblock94 : sumN (fun q => body6789_Split (5264+q)) 56=1469885052710760 := by decide +kernel
private theorem lay6789_Splitblock95 : sumN (fun q => body6789_Split (5320+q)) 56=1436656061343720 := by decide +kernel
private theorem lay6789_Splitblock96 : sumN (fun q => body6789_Split (5376+q)) 56=1404357694986344 := by decide +kernel
private theorem lay6789_Splitblock97 : sumN (fun q => body6789_Split (5432+q)) 56=1372989953638632 := by decide +kernel
private theorem lay6789_Splitblock98 : sumN (fun q => body6789_Split (5488+q)) 56=1342552837300584 := by decide +kernel
private theorem lay6789_Splitblock99 : sumN (fun q => body6789_Split (5544+q)) 56=1313046345972200 := by decide +kernel
private theorem lay6789_Splitblock100 : sumN (fun q => body6789_Split (5600+q)) 56=1284470479653480 := by decide +kernel
private theorem lay6789_Splitblock101 : sumN (fun q => body6789_Split (5656+q)) 56=1256825238344424 := by decide +kernel
private theorem lay6789_Splitblock102 : sumN (fun q => body6789_Split (5712+q)) 56=1230110622045032 := by decide +kernel
private theorem lay6789_Splitblock103 : sumN (fun q => body6789_Split (5768+q)) 56=1204326630755304 := by decide +kernel
private theorem lay6789_Splitblock104 : sumN (fun q => body6789_Split (5824+q)) 56=1179473264475240 := by decide +kernel
private theorem lay6789_Splitblock105 : sumN (fun q => body6789_Split (5880+q)) 56=1155550523204840 := by decide +kernel
private theorem lay6789_Splitblock106 : sumN (fun q => body6789_Split (5936+q)) 56=1132558406944104 := by decide +kernel
private theorem lay6789_Splitblock107 : sumN (fun q => body6789_Split (5992+q)) 56=1110496915693032 := by decide +kernel
private theorem lay6789_Splitblock108 : sumN (fun q => body6789_Split (6048+q)) 56=1089366049451624 := by decide +kernel
private theorem lay6789_Splitblock109 : sumN (fun q => body6789_Split (6104+q)) 56=1069165808219880 := by decide +kernel
private theorem lay6789_Splitblock110 : sumN (fun q => body6789_Split (6160+q)) 56=1049896191997800 := by decide +kernel
private theorem lay6789_Splitblock111 : sumN (fun q => body6789_Split (6216+q)) 56=1031557200785384 := by decide +kernel
private theorem lay6789_Splitblock112 : sumN (fun q => body6789_Split (6272+q)) 56=1014148834582632 := by decide +kernel
private theorem lay6789_Splitblock113 : sumN (fun q => body6789_Split (6328+q)) 56=997671093389544 := by decide +kernel
private theorem lay6789_Splitblock114 : sumN (fun q => body6789_Split (6384+q)) 56=982123977206120 := by decide +kernel
private theorem lay6789_Splitblock115 : sumN (fun q => body6789_Split (6440+q)) 56=967377244623932 := by decide +kernel
private theorem lay6789_Splitblock116 : sumN (fun q => body6789_Split (6496+q)) 56=951394459549030 := by decide +kernel
private theorem lay6789_Splitblock117 : sumN (fun q => body6789_Split (6552+q)) 56=935725544202806 := by decide +kernel
private theorem lay6789_Splitblock118 : sumN (fun q => body6789_Split (6608+q)) 56=921144725215638 := by decide +kernel
private theorem lay6789_Splitblock119 : sumN (fun q => body6789_Split (6664+q)) 56=907600594910982 := by decide +kernel
private theorem lay6789_Splitblock120 : sumN (fun q => body6789_Split (6720+q)) 56=895042984758790 := by decide +kernel
private theorem lay6789_Splitblock121 : sumN (fun q => body6789_Split (6776+q)) 14=221909550064715 := by decide +kernel
theorem layerFee6789_Split : LayerCard.cost (Bank.first).box 310 6845 0 = 296391364630144273 := by
  change sumN body6789_Split 6790 = _
  rw [show (6790:ℕ)=6776+14 by decide,sumN_add,lay6789_Splitblock121]
  rw [show (6776:ℕ)=6720+56 by decide,sumN_add,lay6789_Splitblock120]
  rw [show (6720:ℕ)=6664+56 by decide,sumN_add,lay6789_Splitblock119]
  rw [show (6664:ℕ)=6608+56 by decide,sumN_add,lay6789_Splitblock118]
  rw [show (6608:ℕ)=6552+56 by decide,sumN_add,lay6789_Splitblock117]
  rw [show (6552:ℕ)=6496+56 by decide,sumN_add,lay6789_Splitblock116]
  rw [show (6496:ℕ)=6440+56 by decide,sumN_add,lay6789_Splitblock115]
  rw [show (6440:ℕ)=6384+56 by decide,sumN_add,lay6789_Splitblock114]
  rw [show (6384:ℕ)=6328+56 by decide,sumN_add,lay6789_Splitblock113]
  rw [show (6328:ℕ)=6272+56 by decide,sumN_add,lay6789_Splitblock112]
  rw [show (6272:ℕ)=6216+56 by decide,sumN_add,lay6789_Splitblock111]
  rw [show (6216:ℕ)=6160+56 by decide,sumN_add,lay6789_Splitblock110]
  rw [show (6160:ℕ)=6104+56 by decide,sumN_add,lay6789_Splitblock109]
  rw [show (6104:ℕ)=6048+56 by decide,sumN_add,lay6789_Splitblock108]
  rw [show (6048:ℕ)=5992+56 by decide,sumN_add,lay6789_Splitblock107]
  rw [show (5992:ℕ)=5936+56 by decide,sumN_add,lay6789_Splitblock106]
  rw [show (5936:ℕ)=5880+56 by decide,sumN_add,lay6789_Splitblock105]
  rw [show (5880:ℕ)=5824+56 by decide,sumN_add,lay6789_Splitblock104]
  rw [show (5824:ℕ)=5768+56 by decide,sumN_add,lay6789_Splitblock103]
  rw [show (5768:ℕ)=5712+56 by decide,sumN_add,lay6789_Splitblock102]
  rw [show (5712:ℕ)=5656+56 by decide,sumN_add,lay6789_Splitblock101]
  rw [show (5656:ℕ)=5600+56 by decide,sumN_add,lay6789_Splitblock100]
  rw [show (5600:ℕ)=5544+56 by decide,sumN_add,lay6789_Splitblock99]
  rw [show (5544:ℕ)=5488+56 by decide,sumN_add,lay6789_Splitblock98]
  rw [show (5488:ℕ)=5432+56 by decide,sumN_add,lay6789_Splitblock97]
  rw [show (5432:ℕ)=5376+56 by decide,sumN_add,lay6789_Splitblock96]
  rw [show (5376:ℕ)=5320+56 by decide,sumN_add,lay6789_Splitblock95]
  rw [show (5320:ℕ)=5264+56 by decide,sumN_add,lay6789_Splitblock94]
  rw [show (5264:ℕ)=5208+56 by decide,sumN_add,lay6789_Splitblock93]
  rw [show (5208:ℕ)=5152+56 by decide,sumN_add,lay6789_Splitblock92]
  rw [show (5152:ℕ)=5096+56 by decide,sumN_add,lay6789_Splitblock91]
  rw [show (5096:ℕ)=5040+56 by decide,sumN_add,lay6789_Splitblock90]
  rw [show (5040:ℕ)=4984+56 by decide,sumN_add,lay6789_Splitblock89]
  rw [show (4984:ℕ)=4928+56 by decide,sumN_add,lay6789_Splitblock88]
  rw [show (4928:ℕ)=4872+56 by decide,sumN_add,lay6789_Splitblock87]
  rw [show (4872:ℕ)=4816+56 by decide,sumN_add,lay6789_Splitblock86]
  rw [show (4816:ℕ)=4760+56 by decide,sumN_add,lay6789_Splitblock85]
  rw [show (4760:ℕ)=4704+56 by decide,sumN_add,lay6789_Splitblock84]
  rw [show (4704:ℕ)=4648+56 by decide,sumN_add,lay6789_Splitblock83]
  rw [show (4648:ℕ)=4592+56 by decide,sumN_add,lay6789_Splitblock82]
  rw [show (4592:ℕ)=4536+56 by decide,sumN_add,lay6789_Splitblock81]
  rw [show (4536:ℕ)=4480+56 by decide,sumN_add,lay6789_Splitblock80]
  rw [show (4480:ℕ)=4424+56 by decide,sumN_add,lay6789_Splitblock79]
  rw [show (4424:ℕ)=4368+56 by decide,sumN_add,lay6789_Splitblock78]
  rw [show (4368:ℕ)=4312+56 by decide,sumN_add,lay6789_Splitblock77]
  rw [show (4312:ℕ)=4256+56 by decide,sumN_add,lay6789_Splitblock76]
  rw [show (4256:ℕ)=4200+56 by decide,sumN_add,lay6789_Splitblock75]
  rw [show (4200:ℕ)=4144+56 by decide,sumN_add,lay6789_Splitblock74]
  rw [show (4144:ℕ)=4088+56 by decide,sumN_add,lay6789_Splitblock73]
  rw [show (4088:ℕ)=4032+56 by decide,sumN_add,lay6789_Splitblock72]
  rw [show (4032:ℕ)=3976+56 by decide,sumN_add,lay6789_Splitblock71]
  rw [show (3976:ℕ)=3920+56 by decide,sumN_add,lay6789_Splitblock70]
  rw [show (3920:ℕ)=3864+56 by decide,sumN_add,lay6789_Splitblock69]
  rw [show (3864:ℕ)=3808+56 by decide,sumN_add,lay6789_Splitblock68]
  rw [show (3808:ℕ)=3752+56 by decide,sumN_add,lay6789_Splitblock67]
  rw [show (3752:ℕ)=3696+56 by decide,sumN_add,lay6789_Splitblock66]
  rw [show (3696:ℕ)=3640+56 by decide,sumN_add,lay6789_Splitblock65]
  rw [show (3640:ℕ)=3584+56 by decide,sumN_add,lay6789_Splitblock64]
  rw [show (3584:ℕ)=3528+56 by decide,sumN_add,lay6789_Splitblock63]
  rw [show (3528:ℕ)=3472+56 by decide,sumN_add,lay6789_Splitblock62]
  rw [show (3472:ℕ)=3416+56 by decide,sumN_add,lay6789_Splitblock61]
  rw [show (3416:ℕ)=3360+56 by decide,sumN_add,lay6789_Splitblock60]
  rw [show (3360:ℕ)=3304+56 by decide,sumN_add,lay6789_Splitblock59]
  rw [show (3304:ℕ)=3248+56 by decide,sumN_add,lay6789_Splitblock58]
  rw [show (3248:ℕ)=3192+56 by decide,sumN_add,lay6789_Splitblock57]
  rw [show (3192:ℕ)=3136+56 by decide,sumN_add,lay6789_Splitblock56]
  rw [show (3136:ℕ)=3080+56 by decide,sumN_add,lay6789_Splitblock55]
  rw [show (3080:ℕ)=3024+56 by decide,sumN_add,lay6789_Splitblock54]
  rw [show (3024:ℕ)=2968+56 by decide,sumN_add,lay6789_Splitblock53]
  rw [show (2968:ℕ)=2912+56 by decide,sumN_add,lay6789_Splitblock52]
  rw [show (2912:ℕ)=2856+56 by decide,sumN_add,lay6789_Splitblock51]
  rw [show (2856:ℕ)=2800+56 by decide,sumN_add,lay6789_Splitblock50]
  rw [show (2800:ℕ)=2744+56 by decide,sumN_add,lay6789_Splitblock49]
  rw [show (2744:ℕ)=2688+56 by decide,sumN_add,lay6789_Splitblock48]
  rw [show (2688:ℕ)=2632+56 by decide,sumN_add,lay6789_Splitblock47]
  rw [show (2632:ℕ)=2576+56 by decide,sumN_add,lay6789_Splitblock46]
  rw [show (2576:ℕ)=2520+56 by decide,sumN_add,lay6789_Splitblock45]
  rw [show (2520:ℕ)=2464+56 by decide,sumN_add,lay6789_Splitblock44]
  rw [show (2464:ℕ)=2408+56 by decide,sumN_add,lay6789_Splitblock43]
  rw [show (2408:ℕ)=2352+56 by decide,sumN_add,lay6789_Splitblock42]
  rw [show (2352:ℕ)=2296+56 by decide,sumN_add,lay6789_Splitblock41]
  rw [show (2296:ℕ)=2240+56 by decide,sumN_add,lay6789_Splitblock40]
  rw [show (2240:ℕ)=2184+56 by decide,sumN_add,lay6789_Splitblock39]
  rw [show (2184:ℕ)=2128+56 by decide,sumN_add,lay6789_Splitblock38]
  rw [show (2128:ℕ)=2072+56 by decide,sumN_add,lay6789_Splitblock37]
  rw [show (2072:ℕ)=2016+56 by decide,sumN_add,lay6789_Splitblock36]
  rw [show (2016:ℕ)=1960+56 by decide,sumN_add,lay6789_Splitblock35]
  rw [show (1960:ℕ)=1904+56 by decide,sumN_add,lay6789_Splitblock34]
  rw [show (1904:ℕ)=1848+56 by decide,sumN_add,lay6789_Splitblock33]
  rw [show (1848:ℕ)=1792+56 by decide,sumN_add,lay6789_Splitblock32]
  rw [show (1792:ℕ)=1736+56 by decide,sumN_add,lay6789_Splitblock31]
  rw [show (1736:ℕ)=1680+56 by decide,sumN_add,lay6789_Splitblock30]
  rw [show (1680:ℕ)=1624+56 by decide,sumN_add,lay6789_Splitblock29]
  rw [show (1624:ℕ)=1568+56 by decide,sumN_add,lay6789_Splitblock28]
  rw [show (1568:ℕ)=1512+56 by decide,sumN_add,lay6789_Splitblock27]
  rw [show (1512:ℕ)=1456+56 by decide,sumN_add,lay6789_Splitblock26]
  rw [show (1456:ℕ)=1400+56 by decide,sumN_add,lay6789_Splitblock25]
  rw [show (1400:ℕ)=1344+56 by decide,sumN_add,lay6789_Splitblock24]
  rw [show (1344:ℕ)=1288+56 by decide,sumN_add,lay6789_Splitblock23]
  rw [show (1288:ℕ)=1232+56 by decide,sumN_add,lay6789_Splitblock22]
  rw [show (1232:ℕ)=1176+56 by decide,sumN_add,lay6789_Splitblock21]
  rw [show (1176:ℕ)=1120+56 by decide,sumN_add,lay6789_Splitblock20]
  rw [show (1120:ℕ)=1064+56 by decide,sumN_add,lay6789_Splitblock19]
  rw [show (1064:ℕ)=1008+56 by decide,sumN_add,lay6789_Splitblock18]
  rw [show (1008:ℕ)=952+56 by decide,sumN_add,lay6789_Splitblock17]
  rw [show (952:ℕ)=896+56 by decide,sumN_add,lay6789_Splitblock16]
  rw [show (896:ℕ)=840+56 by decide,sumN_add,lay6789_Splitblock15]
  rw [show (840:ℕ)=784+56 by decide,sumN_add,lay6789_Splitblock14]
  rw [show (784:ℕ)=728+56 by decide,sumN_add,lay6789_Splitblock13]
  rw [show (728:ℕ)=672+56 by decide,sumN_add,lay6789_Splitblock12]
  rw [show (672:ℕ)=616+56 by decide,sumN_add,lay6789_Splitblock11]
  rw [show (616:ℕ)=560+56 by decide,sumN_add,lay6789_Splitblock10]
  rw [show (560:ℕ)=504+56 by decide,sumN_add,lay6789_Splitblock9]
  rw [show (504:ℕ)=448+56 by decide,sumN_add,lay6789_Splitblock8]
  rw [show (448:ℕ)=392+56 by decide,sumN_add,lay6789_Splitblock7]
  rw [show (392:ℕ)=336+56 by decide,sumN_add,lay6789_Splitblock6]
  rw [show (336:ℕ)=280+56 by decide,sumN_add,lay6789_Splitblock5]
  rw [show (280:ℕ)=224+56 by decide,sumN_add,lay6789_Splitblock4]
  rw [show (224:ℕ)=168+56 by decide,sumN_add,lay6789_Splitblock3]
  rw [show (168:ℕ)=112+56 by decide,sumN_add,lay6789_Splitblock2]
  rw [show (112:ℕ)=56+56 by decide,sumN_add,lay6789_Splitblock1]
  rw [show (56:ℕ)=0+56 by decide,sumN_add,lay6789_Splitblock0]
  rfl
end
end Koala6971.TrimBank
end

-- Layer6971LayerBanks
set_option autoImplicit false
section
set_option Elab.async false
namespace Koala6971.TrimBank
open K1 K1_13 K1_13_4 K1_13_4_2 K1_13_4_2_1
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
private def body6820_Split (q : ℕ) := LayerCard.debitRow (Bank.second).box 8980 8600 0 q
private theorem lay6820_Splitblock0 : sumN (fun q => body6820_Split (0+q)) 56=4230515521008 := by decide +kernel
private theorem lay6820_Splitblock1 : sumN (fun q => body6820_Split (56+q)) 56=28403659473392 := by decide +kernel
private theorem lay6820_Splitblock2 : sumN (fun q => body6820_Split (112+q)) 56=75426542056432 := by decide +kernel
private theorem lay6820_Splitblock3 : sumN (fun q => body6820_Split (168+q)) 56=144343250258928 := by decide +kernel
private theorem lay6820_Splitblock4 : sumN (fun q => body6820_Split (224+q)) 56=234213291559408 := by decide +kernel
private theorem lay6820_Splitblock5 : sumN (fun q => body6820_Split (280+q)) 56=344111593926128 := by decide +kernel
private theorem lay6820_Splitblock6 : sumN (fun q => body6820_Split (336+q)) 56=473128505817072 := by decide +kernel
private theorem lay6820_Splitblock7 : sumN (fun q => body6820_Split (392+q)) 56=620369796179952 := by decide +kernel
private theorem lay6820_Splitblock8 : sumN (fun q => body6820_Split (448+q)) 56=784956654452208 := by decide +kernel
private theorem lay6820_Splitblock9 : sumN (fun q => body6820_Split (504+q)) 56=966025690561008 := by decide +kernel
private theorem lay6820_Splitblock10 : sumN (fun q => body6820_Split (560+q)) 56=1162728934923248 := by decide +kernel
private theorem lay6820_Splitblock11 : sumN (fun q => body6820_Split (616+q)) 56=1374233838445552 := by decide +kernel
private theorem lay6820_Splitblock12 : sumN (fun q => body6820_Split (672+q)) 56=1599723272524272 := by decide +kernel
private theorem lay6820_Splitblock13 : sumN (fun q => body6820_Split (728+q)) 56=1838395529045488 := by decide +kernel
private theorem lay6820_Splitblock14 : sumN (fun q => body6820_Split (784+q)) 56=2089464320385008 := by decide +kernel
private theorem lay6820_Splitblock15 : sumN (fun q => body6820_Split (840+q)) 56=2352158779408368 := by decide +kernel
private theorem lay6820_Splitblock16 : sumN (fun q => body6820_Split (896+q)) 56=2625723459470832 := by decide +kernel
private theorem lay6820_Splitblock17 : sumN (fun q => body6820_Split (952+q)) 56=2909418334417392 := by decide +kernel
private theorem lay6820_Splitblock18 : sumN (fun q => body6820_Split (1008+q)) 56=3202518798582768 := by decide +kernel
private theorem lay6820_Splitblock19 : sumN (fun q => body6820_Split (1064+q)) 56=3504315666791408 := by decide +kernel
private theorem lay6820_Splitblock20 : sumN (fun q => body6820_Split (1120+q)) 56=3813540612115273 := by decide +kernel
private theorem lay6820_Splitblock21 : sumN (fun q => body6820_Split (1176+q)) 56=4113960116398566 := by decide +kernel
private theorem lay6820_Splitblock22 : sumN (fun q => body6820_Split (1232+q)) 56=4388694301838742 := by decide +kernel
private theorem lay6820_Splitblock23 : sumN (fun q => body6820_Split (1288+q)) 56=4637664695724102 := by decide +kernel
private theorem lay6820_Splitblock24 : sumN (fun q => body6820_Split (1344+q)) 56=4861674373163510 := by decide +kernel
private theorem lay6820_Splitblock25 : sumN (fun q => body6820_Split (1400+q)) 56=5061515394630310 := by decide +kernel
private theorem lay6820_Splitblock26 : sumN (fun q => body6820_Split (1456+q)) 56=5237968805962326 := by decide +kernel
private theorem lay6820_Splitblock27 : sumN (fun q => body6820_Split (1512+q)) 56=5391804638361862 := by decide +kernel
private theorem lay6820_Splitblock28 : sumN (fun q => body6820_Split (1568+q)) 56=5523781908395702 := by decide +kernel
private theorem lay6820_Splitblock29 : sumN (fun q => body6820_Split (1624+q)) 56=5634648617995110 := by decide +kernel
private theorem lay6820_Splitblock30 : sumN (fun q => body6820_Split (1680+q)) 56=5725141754455830 := by decide +kernel
private theorem lay6820_Splitblock31 : sumN (fun q => body6820_Split (1736+q)) 56=5795987290438086 := by decide +kernel
private theorem lay6820_Splitblock32 : sumN (fun q => body6820_Split (1792+q)) 56=5847900183966582 := by decide +kernel
private theorem lay6820_Splitblock33 : sumN (fun q => body6820_Split (1848+q)) 56=5881584378430502 := by decide +kernel
private theorem lay6820_Splitblock34 : sumN (fun q => body6820_Split (1904+q)) 56=5897732802583510 := by decide +kernel
private theorem lay6820_Splitblock35 : sumN (fun q => body6820_Split (1960+q)) 56=5897027370543750 := by decide +kernel
private theorem lay6820_Splitblock36 : sumN (fun q => body6820_Split (2016+q)) 56=5880138981793846 := by decide +kernel
private theorem lay6820_Splitblock37 : sumN (fun q => body6820_Split (2072+q)) 56=5847727521180902 := by decide +kernel
private theorem lay6820_Splitblock38 : sumN (fun q => body6820_Split (2128+q)) 56=5800441858916502 := by decide +kernel
private theorem lay6820_Splitblock39 : sumN (fun q => body6820_Split (2184+q)) 56=5738919850576710 := by decide +kernel
private theorem lay6820_Splitblock40 : sumN (fun q => body6820_Split (2240+q)) 56=5663788337102070 := by decide +kernel
private theorem lay6820_Splitblock41 : sumN (fun q => body6820_Split (2296+q)) 56=5577352982031431 := by decide +kernel
private theorem lay6820_Splitblock42 : sumN (fun q => body6820_Split (2352+q)) 56=5488895990637696 := by decide +kernel
private theorem lay6820_Splitblock43 : sumN (fun q => body6820_Split (2408+q)) 56=5401368077848960 := by decide +kernel
private theorem lay6820_Splitblock44 : sumN (fun q => body6820_Split (2464+q)) 56=5314770790069888 := by decide +kernel
private theorem lay6820_Splitblock45 : sumN (fun q => body6820_Split (2520+q)) 56=5229104127300480 := by decide +kernel
private theorem lay6820_Splitblock46 : sumN (fun q => body6820_Split (2576+q)) 56=5143407672926436 := by decide +kernel
private theorem lay6820_Splitblock47 : sumN (fun q => body6820_Split (2632+q)) 56=5056497657632456 := by decide +kernel
private theorem lay6820_Splitblock48 : sumN (fun q => body6820_Split (2688+q)) 56=4970439078663240 := by decide +kernel
private theorem lay6820_Splitblock49 : sumN (fun q => body6820_Split (2744+q)) 56=4885311124703688 := by decide +kernel
private theorem lay6820_Splitblock50 : sumN (fun q => body6820_Split (2800+q)) 56=4801113795753800 := by decide +kernel
private theorem lay6820_Splitblock51 : sumN (fun q => body6820_Split (2856+q)) 56=4717847091813576 := by decide +kernel
private theorem lay6820_Splitblock52 : sumN (fun q => body6820_Split (2912+q)) 56=4635511012883016 := by decide +kernel
private theorem lay6820_Splitblock53 : sumN (fun q => body6820_Split (2968+q)) 56=4554105558962120 := by decide +kernel
private theorem lay6820_Splitblock54 : sumN (fun q => body6820_Split (3024+q)) 56=4473630730050888 := by decide +kernel
private theorem lay6820_Splitblock55 : sumN (fun q => body6820_Split (3080+q)) 56=4394086526149320 := by decide +kernel
private theorem lay6820_Splitblock56 : sumN (fun q => body6820_Split (3136+q)) 56=4315472947257416 := by decide +kernel
private theorem lay6820_Splitblock57 : sumN (fun q => body6820_Split (3192+q)) 56=4237789993375176 := by decide +kernel
private theorem lay6820_Splitblock58 : sumN (fun q => body6820_Split (3248+q)) 56=4161037664502600 := by decide +kernel
private theorem lay6820_Splitblock59 : sumN (fun q => body6820_Split (3304+q)) 56=4085215960639688 := by decide +kernel
private theorem lay6820_Splitblock60 : sumN (fun q => body6820_Split (3360+q)) 56=4010324881786440 := by decide +kernel
private theorem lay6820_Splitblock61 : sumN (fun q => body6820_Split (3416+q)) 56=3936364427942856 := by decide +kernel
private theorem lay6820_Splitblock62 : sumN (fun q => body6820_Split (3472+q)) 56=3863334599108936 := by decide +kernel
private theorem lay6820_Splitblock63 : sumN (fun q => body6820_Split (3528+q)) 56=3791235395284680 := by decide +kernel
private theorem lay6820_Splitblock64 : sumN (fun q => body6820_Split (3584+q)) 56=3720066816470088 := by decide +kernel
private theorem lay6820_Splitblock65 : sumN (fun q => body6820_Split (3640+q)) 56=3649828862665160 := by decide +kernel
private theorem lay6820_Splitblock66 : sumN (fun q => body6820_Split (3696+q)) 56=3580521533869896 := by decide +kernel
private theorem lay6820_Splitblock67 : sumN (fun q => body6820_Split (3752+q)) 56=3512144830084296 := by decide +kernel
private theorem lay6820_Splitblock68 : sumN (fun q => body6820_Split (3808+q)) 56=3444698751308360 := by decide +kernel
private theorem lay6820_Splitblock69 : sumN (fun q => body6820_Split (3864+q)) 56=3378183297542088 := by decide +kernel
private theorem lay6820_Splitblock70 : sumN (fun q => body6820_Split (3920+q)) 56=3312598468785480 := by decide +kernel
private theorem lay6820_Splitblock71 : sumN (fun q => body6820_Split (3976+q)) 56=3247944265038536 := by decide +kernel
private theorem lay6820_Splitblock72 : sumN (fun q => body6820_Split (4032+q)) 56=3184220686301256 := by decide +kernel
private theorem lay6820_Splitblock73 : sumN (fun q => body6820_Split (4088+q)) 56=3121427732573640 := by decide +kernel
private theorem lay6820_Splitblock74 : sumN (fun q => body6820_Split (4144+q)) 56=3059565403855688 := by decide +kernel
private theorem lay6820_Splitblock75 : sumN (fun q => body6820_Split (4200+q)) 56=2998633700147400 := by decide +kernel
private theorem lay6820_Splitblock76 : sumN (fun q => body6820_Split (4256+q)) 56=2938632621448776 := by decide +kernel
private theorem lay6820_Splitblock77 : sumN (fun q => body6820_Split (4312+q)) 56=2879562167759816 := by decide +kernel
private theorem lay6820_Splitblock78 : sumN (fun q => body6820_Split (4368+q)) 56=2821422339080520 := by decide +kernel
private theorem lay6820_Splitblock79 : sumN (fun q => body6820_Split (4424+q)) 56=2764213135410888 := by decide +kernel
private theorem lay6820_Splitblock80 : sumN (fun q => body6820_Split (4480+q)) 56=2707934556750920 := by decide +kernel
private theorem lay6820_Splitblock81 : sumN (fun q => body6820_Split (4536+q)) 56=2652586603100616 := by decide +kernel
private theorem lay6820_Splitblock82 : sumN (fun q => body6820_Split (4592+q)) 56=2598169274459976 := by decide +kernel
private theorem lay6820_Splitblock83 : sumN (fun q => body6820_Split (4648+q)) 56=2544682570829000 := by decide +kernel
private theorem lay6820_Splitblock84 : sumN (fun q => body6820_Split (4704+q)) 56=2492126492207688 := by decide +kernel
private theorem lay6820_Splitblock85 : sumN (fun q => body6820_Split (4760+q)) 56=2440501038596040 := by decide +kernel
private theorem lay6820_Splitblock86 : sumN (fun q => body6820_Split (4816+q)) 56=2389806209994056 := by decide +kernel
private theorem lay6820_Splitblock87 : sumN (fun q => body6820_Split (4872+q)) 56=2340042006401736 := by decide +kernel
private theorem lay6820_Splitblock88 : sumN (fun q => body6820_Split (4928+q)) 56=2291208427819080 := by decide +kernel
private theorem lay6820_Splitblock89 : sumN (fun q => body6820_Split (4984+q)) 56=2243305474246088 := by decide +kernel
private theorem lay6820_Splitblock90 : sumN (fun q => body6820_Split (5040+q)) 56=2196333145682760 := by decide +kernel
private theorem lay6820_Splitblock91 : sumN (fun q => body6820_Split (5096+q)) 56=2150291442129096 := by decide +kernel
private theorem lay6820_Splitblock92 : sumN (fun q => body6820_Split (5152+q)) 56=2105180363585096 := by decide +kernel
private theorem lay6820_Splitblock93 : sumN (fun q => body6820_Split (5208+q)) 56=2060999910050760 := by decide +kernel
private theorem lay6820_Splitblock94 : sumN (fun q => body6820_Split (5264+q)) 56=2017750081526088 := by decide +kernel
private theorem lay6820_Splitblock95 : sumN (fun q => body6820_Split (5320+q)) 56=1975430878011080 := by decide +kernel
private theorem lay6820_Splitblock96 : sumN (fun q => body6820_Split (5376+q)) 56=1934042299505736 := by decide +kernel
private theorem lay6820_Splitblock97 : sumN (fun q => body6820_Split (5432+q)) 56=1893584346010056 := by decide +kernel
private theorem lay6820_Splitblock98 : sumN (fun q => body6820_Split (5488+q)) 56=1854057017524040 := by decide +kernel
private theorem lay6820_Splitblock99 : sumN (fun q => body6820_Split (5544+q)) 56=1815460314047688 := by decide +kernel
private theorem lay6820_Splitblock100 : sumN (fun q => body6820_Split (5600+q)) 56=1777794235581000 := by decide +kernel
private theorem lay6820_Splitblock101 : sumN (fun q => body6820_Split (5656+q)) 56=1741058782123976 := by decide +kernel
private theorem lay6820_Splitblock102 : sumN (fun q => body6820_Split (5712+q)) 56=1705253953676616 := by decide +kernel
private theorem lay6820_Splitblock103 : sumN (fun q => body6820_Split (5768+q)) 56=1670379750238920 := by decide +kernel
private theorem lay6820_Splitblock104 : sumN (fun q => body6820_Split (5824+q)) 56=1636436171810888 := by decide +kernel
private theorem lay6820_Splitblock105 : sumN (fun q => body6820_Split (5880+q)) 56=1603423218392520 := by decide +kernel
private theorem lay6820_Splitblock106 : sumN (fun q => body6820_Split (5936+q)) 56=1571340889983816 := by decide +kernel
private theorem lay6820_Splitblock107 : sumN (fun q => body6820_Split (5992+q)) 56=1540189186584776 := by decide +kernel
private theorem lay6820_Splitblock108 : sumN (fun q => body6820_Split (6048+q)) 56=1509968108195400 := by decide +kernel
private theorem lay6820_Splitblock109 : sumN (fun q => body6820_Split (6104+q)) 56=1480677654815688 := by decide +kernel
private theorem lay6820_Splitblock110 : sumN (fun q => body6820_Split (6160+q)) 56=1452317826445640 := by decide +kernel
private theorem lay6820_Splitblock111 : sumN (fun q => body6820_Split (6216+q)) 56=1424888623085256 := by decide +kernel
private theorem lay6820_Splitblock112 : sumN (fun q => body6820_Split (6272+q)) 56=1398390044734536 := by decide +kernel
private theorem lay6820_Splitblock113 : sumN (fun q => body6820_Split (6328+q)) 56=1372822091393480 := by decide +kernel
private theorem lay6820_Splitblock114 : sumN (fun q => body6820_Split (6384+q)) 56=1348184763062088 := by decide +kernel
private theorem lay6820_Splitblock115 : sumN (fun q => body6820_Split (6440+q)) 56=1324478059740360 := by decide +kernel
private theorem lay6820_Splitblock116 : sumN (fun q => body6820_Split (6496+q)) 56=1301701981428296 := by decide +kernel
private theorem lay6820_Splitblock117 : sumN (fun q => body6820_Split (6552+q)) 56=1279856528125896 := by decide +kernel
private theorem lay6820_Splitblock118 : sumN (fun q => body6820_Split (6608+q)) 56=1258941699833160 := by decide +kernel
private theorem lay6820_Splitblock119 : sumN (fun q => body6820_Split (6664+q)) 56=1238212485765056 := by decide +kernel
private theorem lay6820_Splitblock120 : sumN (fun q => body6820_Split (6720+q)) 56=1216472720283632 := by decide +kernel
private theorem lay6820_Splitblock121 : sumN (fun q => body6820_Split (6776+q)) 45=962604804187224 := by decide +kernel
theorem layerFee6820_Split : LayerCard.cost (Bank.second).box 140 8600 0 = 374152302960006164 := by
  change sumN body6820_Split 6821 = _
  rw [show (6821:ℕ)=6776+45 by decide,sumN_add,lay6820_Splitblock121]
  rw [show (6776:ℕ)=6720+56 by decide,sumN_add,lay6820_Splitblock120]
  rw [show (6720:ℕ)=6664+56 by decide,sumN_add,lay6820_Splitblock119]
  rw [show (6664:ℕ)=6608+56 by decide,sumN_add,lay6820_Splitblock118]
  rw [show (6608:ℕ)=6552+56 by decide,sumN_add,lay6820_Splitblock117]
  rw [show (6552:ℕ)=6496+56 by decide,sumN_add,lay6820_Splitblock116]
  rw [show (6496:ℕ)=6440+56 by decide,sumN_add,lay6820_Splitblock115]
  rw [show (6440:ℕ)=6384+56 by decide,sumN_add,lay6820_Splitblock114]
  rw [show (6384:ℕ)=6328+56 by decide,sumN_add,lay6820_Splitblock113]
  rw [show (6328:ℕ)=6272+56 by decide,sumN_add,lay6820_Splitblock112]
  rw [show (6272:ℕ)=6216+56 by decide,sumN_add,lay6820_Splitblock111]
  rw [show (6216:ℕ)=6160+56 by decide,sumN_add,lay6820_Splitblock110]
  rw [show (6160:ℕ)=6104+56 by decide,sumN_add,lay6820_Splitblock109]
  rw [show (6104:ℕ)=6048+56 by decide,sumN_add,lay6820_Splitblock108]
  rw [show (6048:ℕ)=5992+56 by decide,sumN_add,lay6820_Splitblock107]
  rw [show (5992:ℕ)=5936+56 by decide,sumN_add,lay6820_Splitblock106]
  rw [show (5936:ℕ)=5880+56 by decide,sumN_add,lay6820_Splitblock105]
  rw [show (5880:ℕ)=5824+56 by decide,sumN_add,lay6820_Splitblock104]
  rw [show (5824:ℕ)=5768+56 by decide,sumN_add,lay6820_Splitblock103]
  rw [show (5768:ℕ)=5712+56 by decide,sumN_add,lay6820_Splitblock102]
  rw [show (5712:ℕ)=5656+56 by decide,sumN_add,lay6820_Splitblock101]
  rw [show (5656:ℕ)=5600+56 by decide,sumN_add,lay6820_Splitblock100]
  rw [show (5600:ℕ)=5544+56 by decide,sumN_add,lay6820_Splitblock99]
  rw [show (5544:ℕ)=5488+56 by decide,sumN_add,lay6820_Splitblock98]
  rw [show (5488:ℕ)=5432+56 by decide,sumN_add,lay6820_Splitblock97]
  rw [show (5432:ℕ)=5376+56 by decide,sumN_add,lay6820_Splitblock96]
  rw [show (5376:ℕ)=5320+56 by decide,sumN_add,lay6820_Splitblock95]
  rw [show (5320:ℕ)=5264+56 by decide,sumN_add,lay6820_Splitblock94]
  rw [show (5264:ℕ)=5208+56 by decide,sumN_add,lay6820_Splitblock93]
  rw [show (5208:ℕ)=5152+56 by decide,sumN_add,lay6820_Splitblock92]
  rw [show (5152:ℕ)=5096+56 by decide,sumN_add,lay6820_Splitblock91]
  rw [show (5096:ℕ)=5040+56 by decide,sumN_add,lay6820_Splitblock90]
  rw [show (5040:ℕ)=4984+56 by decide,sumN_add,lay6820_Splitblock89]
  rw [show (4984:ℕ)=4928+56 by decide,sumN_add,lay6820_Splitblock88]
  rw [show (4928:ℕ)=4872+56 by decide,sumN_add,lay6820_Splitblock87]
  rw [show (4872:ℕ)=4816+56 by decide,sumN_add,lay6820_Splitblock86]
  rw [show (4816:ℕ)=4760+56 by decide,sumN_add,lay6820_Splitblock85]
  rw [show (4760:ℕ)=4704+56 by decide,sumN_add,lay6820_Splitblock84]
  rw [show (4704:ℕ)=4648+56 by decide,sumN_add,lay6820_Splitblock83]
  rw [show (4648:ℕ)=4592+56 by decide,sumN_add,lay6820_Splitblock82]
  rw [show (4592:ℕ)=4536+56 by decide,sumN_add,lay6820_Splitblock81]
  rw [show (4536:ℕ)=4480+56 by decide,sumN_add,lay6820_Splitblock80]
  rw [show (4480:ℕ)=4424+56 by decide,sumN_add,lay6820_Splitblock79]
  rw [show (4424:ℕ)=4368+56 by decide,sumN_add,lay6820_Splitblock78]
  rw [show (4368:ℕ)=4312+56 by decide,sumN_add,lay6820_Splitblock77]
  rw [show (4312:ℕ)=4256+56 by decide,sumN_add,lay6820_Splitblock76]
  rw [show (4256:ℕ)=4200+56 by decide,sumN_add,lay6820_Splitblock75]
  rw [show (4200:ℕ)=4144+56 by decide,sumN_add,lay6820_Splitblock74]
  rw [show (4144:ℕ)=4088+56 by decide,sumN_add,lay6820_Splitblock73]
  rw [show (4088:ℕ)=4032+56 by decide,sumN_add,lay6820_Splitblock72]
  rw [show (4032:ℕ)=3976+56 by decide,sumN_add,lay6820_Splitblock71]
  rw [show (3976:ℕ)=3920+56 by decide,sumN_add,lay6820_Splitblock70]
  rw [show (3920:ℕ)=3864+56 by decide,sumN_add,lay6820_Splitblock69]
  rw [show (3864:ℕ)=3808+56 by decide,sumN_add,lay6820_Splitblock68]
  rw [show (3808:ℕ)=3752+56 by decide,sumN_add,lay6820_Splitblock67]
  rw [show (3752:ℕ)=3696+56 by decide,sumN_add,lay6820_Splitblock66]
  rw [show (3696:ℕ)=3640+56 by decide,sumN_add,lay6820_Splitblock65]
  rw [show (3640:ℕ)=3584+56 by decide,sumN_add,lay6820_Splitblock64]
  rw [show (3584:ℕ)=3528+56 by decide,sumN_add,lay6820_Splitblock63]
  rw [show (3528:ℕ)=3472+56 by decide,sumN_add,lay6820_Splitblock62]
  rw [show (3472:ℕ)=3416+56 by decide,sumN_add,lay6820_Splitblock61]
  rw [show (3416:ℕ)=3360+56 by decide,sumN_add,lay6820_Splitblock60]
  rw [show (3360:ℕ)=3304+56 by decide,sumN_add,lay6820_Splitblock59]
  rw [show (3304:ℕ)=3248+56 by decide,sumN_add,lay6820_Splitblock58]
  rw [show (3248:ℕ)=3192+56 by decide,sumN_add,lay6820_Splitblock57]
  rw [show (3192:ℕ)=3136+56 by decide,sumN_add,lay6820_Splitblock56]
  rw [show (3136:ℕ)=3080+56 by decide,sumN_add,lay6820_Splitblock55]
  rw [show (3080:ℕ)=3024+56 by decide,sumN_add,lay6820_Splitblock54]
  rw [show (3024:ℕ)=2968+56 by decide,sumN_add,lay6820_Splitblock53]
  rw [show (2968:ℕ)=2912+56 by decide,sumN_add,lay6820_Splitblock52]
  rw [show (2912:ℕ)=2856+56 by decide,sumN_add,lay6820_Splitblock51]
  rw [show (2856:ℕ)=2800+56 by decide,sumN_add,lay6820_Splitblock50]
  rw [show (2800:ℕ)=2744+56 by decide,sumN_add,lay6820_Splitblock49]
  rw [show (2744:ℕ)=2688+56 by decide,sumN_add,lay6820_Splitblock48]
  rw [show (2688:ℕ)=2632+56 by decide,sumN_add,lay6820_Splitblock47]
  rw [show (2632:ℕ)=2576+56 by decide,sumN_add,lay6820_Splitblock46]
  rw [show (2576:ℕ)=2520+56 by decide,sumN_add,lay6820_Splitblock45]
  rw [show (2520:ℕ)=2464+56 by decide,sumN_add,lay6820_Splitblock44]
  rw [show (2464:ℕ)=2408+56 by decide,sumN_add,lay6820_Splitblock43]
  rw [show (2408:ℕ)=2352+56 by decide,sumN_add,lay6820_Splitblock42]
  rw [show (2352:ℕ)=2296+56 by decide,sumN_add,lay6820_Splitblock41]
  rw [show (2296:ℕ)=2240+56 by decide,sumN_add,lay6820_Splitblock40]
  rw [show (2240:ℕ)=2184+56 by decide,sumN_add,lay6820_Splitblock39]
  rw [show (2184:ℕ)=2128+56 by decide,sumN_add,lay6820_Splitblock38]
  rw [show (2128:ℕ)=2072+56 by decide,sumN_add,lay6820_Splitblock37]
  rw [show (2072:ℕ)=2016+56 by decide,sumN_add,lay6820_Splitblock36]
  rw [show (2016:ℕ)=1960+56 by decide,sumN_add,lay6820_Splitblock35]
  rw [show (1960:ℕ)=1904+56 by decide,sumN_add,lay6820_Splitblock34]
  rw [show (1904:ℕ)=1848+56 by decide,sumN_add,lay6820_Splitblock33]
  rw [show (1848:ℕ)=1792+56 by decide,sumN_add,lay6820_Splitblock32]
  rw [show (1792:ℕ)=1736+56 by decide,sumN_add,lay6820_Splitblock31]
  rw [show (1736:ℕ)=1680+56 by decide,sumN_add,lay6820_Splitblock30]
  rw [show (1680:ℕ)=1624+56 by decide,sumN_add,lay6820_Splitblock29]
  rw [show (1624:ℕ)=1568+56 by decide,sumN_add,lay6820_Splitblock28]
  rw [show (1568:ℕ)=1512+56 by decide,sumN_add,lay6820_Splitblock27]
  rw [show (1512:ℕ)=1456+56 by decide,sumN_add,lay6820_Splitblock26]
  rw [show (1456:ℕ)=1400+56 by decide,sumN_add,lay6820_Splitblock25]
  rw [show (1400:ℕ)=1344+56 by decide,sumN_add,lay6820_Splitblock24]
  rw [show (1344:ℕ)=1288+56 by decide,sumN_add,lay6820_Splitblock23]
  rw [show (1288:ℕ)=1232+56 by decide,sumN_add,lay6820_Splitblock22]
  rw [show (1232:ℕ)=1176+56 by decide,sumN_add,lay6820_Splitblock21]
  rw [show (1176:ℕ)=1120+56 by decide,sumN_add,lay6820_Splitblock20]
  rw [show (1120:ℕ)=1064+56 by decide,sumN_add,lay6820_Splitblock19]
  rw [show (1064:ℕ)=1008+56 by decide,sumN_add,lay6820_Splitblock18]
  rw [show (1008:ℕ)=952+56 by decide,sumN_add,lay6820_Splitblock17]
  rw [show (952:ℕ)=896+56 by decide,sumN_add,lay6820_Splitblock16]
  rw [show (896:ℕ)=840+56 by decide,sumN_add,lay6820_Splitblock15]
  rw [show (840:ℕ)=784+56 by decide,sumN_add,lay6820_Splitblock14]
  rw [show (784:ℕ)=728+56 by decide,sumN_add,lay6820_Splitblock13]
  rw [show (728:ℕ)=672+56 by decide,sumN_add,lay6820_Splitblock12]
  rw [show (672:ℕ)=616+56 by decide,sumN_add,lay6820_Splitblock11]
  rw [show (616:ℕ)=560+56 by decide,sumN_add,lay6820_Splitblock10]
  rw [show (560:ℕ)=504+56 by decide,sumN_add,lay6820_Splitblock9]
  rw [show (504:ℕ)=448+56 by decide,sumN_add,lay6820_Splitblock8]
  rw [show (448:ℕ)=392+56 by decide,sumN_add,lay6820_Splitblock7]
  rw [show (392:ℕ)=336+56 by decide,sumN_add,lay6820_Splitblock6]
  rw [show (336:ℕ)=280+56 by decide,sumN_add,lay6820_Splitblock5]
  rw [show (280:ℕ)=224+56 by decide,sumN_add,lay6820_Splitblock4]
  rw [show (224:ℕ)=168+56 by decide,sumN_add,lay6820_Splitblock3]
  rw [show (168:ℕ)=112+56 by decide,sumN_add,lay6820_Splitblock2]
  rw [show (112:ℕ)=56+56 by decide,sumN_add,lay6820_Splitblock1]
  rw [show (56:ℕ)=0+56 by decide,sumN_add,lay6820_Splitblock0]
  rfl
end
end Koala6971.TrimBank
end

end SmallSeed

namespace Koala7000.Height1640

namespace Early1
section Determinants
open Polynomial
open scoped BigOperators
open Koala6971.DiscreteResultant (slopeValue sum_trim determinant)

private def leftHeight (i:ℕ):=slopeValue 300 47729 840000 i
private def rightHeight (i:ℕ):=slopeValue 300 47729 84000 i
private def rowHeight (i:ℕ):=slopeValue 300 47729 924000 i

private theorem rowHeight_le (i j:ℕ):rowHeight (i + j) ≤ leftHeight i + rightHeight j:=by
  have hl:840000 ≤ 300*i + 47729*leftHeight i:=by unfold leftHeight slopeValue; omega
  have hr:84000 ≤ 300*j + 47729*rightHeight j:=by unfold rightHeight slopeValue; omega
  unfold rowHeight slopeValue
  omega

private theorem leftHeight_sum: (∑ i:Fin 6845,leftHeight i.val) = 26066:=
  sum_trim _ _ 2800 _ (by decide) (by intro i hi; unfold leftHeight slopeValue; omega) (by decide)

private theorem rightHeight_sum: (∑ i:Fin 8600,rightHeight i.val) = 401:=
  sum_trim _ _ 280 _ (by decide) (by intro i hi; unfold rightHeight slopeValue; omega) (by decide)

private theorem rowHeight_sum: (∑ i:Fin (6845 + 8600),rowHeight i.val) = 31381:=
  sum_trim _ _ 3080 _ (by decide) (by intro i hi; unfold rowHeight slopeValue; omega) (by decide)

private def colHeight {m n:ℕ} (j:Fin (m + n)):ℕ:=
  j.addCases (fun i:Fin m => leftHeight i) (fun i:Fin n => rightHeight i)

theorem resultant_order_1640 {R:Type*} [CommRing R]
    (F G:Polynomial (Polynomial R))
    (hF: ∀ i l:ℕ,300 * i + 47729 * l < 840000 → (F.coeff i).coeff l = 0)
    (hG: ∀ i l:ℕ,300 * i + 47729 * l < 84000 → (G.coeff i).coeff l = 0) :
    (Polynomial.X:Polynomial R) ^ 4502 ∣ Polynomial.resultant F G 6845 8600:=by
  have hf: ∀ i,(Polynomial.X:Polynomial R) ^ (leftHeight i) ∣ F.coeff i:=by
    intro i
    apply Polynomial.X_pow_dvd_iff.mpr
    intro l hl
    apply hF
    unfold leftHeight slopeValue at hl
    omega
  have hg: ∀ i,(Polynomial.X:Polynomial R) ^ (rightHeight i) ∣ G.coeff i:=by
    intro i
    apply Polynomial.X_pow_dvd_iff.mpr
    intro l hl
    apply hG
    unfold rightHeight slopeValue at hl
    omega
  unfold Polynomial.resultant
  apply determinant _ (fun i => rowHeight i.val) (colHeight (m:=6845) (n:=8600))
  · intro i j
    induction j using Fin.addCases with
    | left j =>
      simp only [Polynomial.sylvester,Matrix.of_apply,colHeight,Fin.addCases_left,Set.mem_Icc]
      split_ifs with h
      · have hr:=rowHeight_le j.val (i.val - j.val)
        rw [show j.val + (i.val - j.val) = i.val by omega] at hr
        exact (pow_dvd_pow _ (show rowHeight i.val - leftHeight j.val ≤ rightHeight (i.val - j.val) by omega)).trans (hg _)
      · exact dvd_zero _
    | right j =>
      simp only [Polynomial.sylvester,Matrix.of_apply,colHeight,Fin.addCases_right,Set.mem_Icc]
      split_ifs with h
      · have hr:=rowHeight_le (i.val - j.val) j.val
        rw [Nat.sub_add_cancel h.1] at hr
        exact (pow_dvd_pow _ (show rowHeight i.val - rightHeight j.val ≤ leftHeight (i.val - j.val) by omega)).trans (hf _)
      · exact dvd_zero _
  · rw [Fin.sum_univ_add,rowHeight_sum]
    simp only [colHeight,Fin.addCases_left,Fin.addCases_right,leftHeight_sum,rightHeight_sum]
    decide

end Determinants

section Banks1640
noncomputable section
open K1 K1_13 K1_13_4 K1_13_4_2 K1_13_4_2_1
open Koala6971.TrimBank

private theorem firstLayer1640 {Γ s} (w:I → K) (P:PoleData Γ s) (L:ResidueChart P)
    (hh:P.H.natDegree ≤ 100) :
    CapSplit65.HasRank27 w P L (Bank.first).box 893150000 1:=by
  let h:=P.H.natDegree
  let loss:=895338645 + 310 * h - 893150000
  have room:loss ≤ P0_9_4_1.rawBase .first + 2300 * h:=by
    change 895338645 + 310 * h - 893150000 ≤ 5497627 + 2300 * h
    omega
  let W:Window .first h:= ⟨loss,6845,by decide,room⟩
  have rwBase:P0_9_4_1.rawBase .first + 2300 * h - W.loss = 3308982 + 1990 * h:=by
    change 5497627 + 2300 * h - (895338645 + 310 * h - 893150000) = _
    omega
  apply layer_physicalSplit65 .first w P L W 310 893150000 1 0 (by decide) (by decide) (by dsimp [W] <;> decide)
  · change 895338645 + 9089 * h - (895338645 + 310 * h - 893150000) ≤ 893150000 + 8779 * h
    omega
  · change 1 + 262144 * ((6845 + 1) * 10697571688375) + h * Koala6971.LayerCard.cost (Bank.first).box 310 6845 0 ≤
      (6845 + 1) * moment 6789 (P0_9_4_1.rawBase .first + 2300 * h - W.loss) 1 (131071 + h) 0
    rw [rwBase,layerFee6789_Split,affine6789]
    change h ≤ 100 at hh
    omega

private theorem secondLayer1640 {Γ s} (w:I → K) (P:PoleData Γ s) (L:ResidueChart P)
    (hh:P.H.natDegree ≤ 100) :
    CapSplit65.HasRank27 w P L (Bank.second).box 893906000 25271000000000000000:=by
  let h:=P.H.natDegree
  let loss:=898315006 + 140 * h - 893906000
  have room:loss ≤ P0_9_4_1.rawBase .second + 2300 * h:=by
    change 898315006 + 140 * h - 893906000 ≤ 4410787 + 2300 * h
    omega
  let W:Window .second h:= ⟨loss,8600,by decide,room⟩
  have rwBase:P0_9_4_1.rawBase .second + 2300 * h - W.loss = 1781 + 2160 * h:=by
    change 4410787 + 2300 * h - (898315006 + 140 * h - 893906000) = _
    omega
  apply layer_physicalSplit65 .second w P L W 140 893906000 25271000000000000000 0
    (by decide) (by decide) (by dsimp [W] <;> decide)
  · change 898315006 + 9120 * h - (898315006 + 140 * h - 893906000) ≤ 893906000 + 8980 * h
    omega
  · change 25271000000000000000 + 262144 * ((8600 + 1) * 10697783317215) +
        h * Koala6971.LayerCard.cost (Bank.second).box 140 8600 0 ≤
      (8600 + 1) * moment 6820 (P0_9_4_1.rawBase .second + 2300 * h - W.loss) 1 (131071 + h) 0
    rw [rwBase,layerFee6820_Split,affine6820]
    change h ≤ 100 at hh
    omega

private def cfg1640:Koala6971.HeightFactorsSplit65.Profile:=
  ⟨100,893906000,25271000000000000000,
    by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩

end
end Banks1640

end Early1

namespace Early
section Determinants
open Polynomial
open scoped BigOperators
open Koala6971.DiscreteResultant (slopeValue sum_trim determinant)

private def leftHeight (i:ℕ):=slopeValue 780 47729 680000 i
private def rightHeight (i:ℕ):=slopeValue 780 47729 289000 i
private def rowHeight (i:ℕ):=slopeValue 780 47729 969000 i

private theorem rowHeight_le (i j:ℕ):rowHeight (i + j) ≤ leftHeight i + rightHeight j:=by
  have hl:680000 ≤ 780*i + 47729*leftHeight i:=by unfold leftHeight slopeValue; omega
  have hr:289000 ≤ 780*j + 47729*rightHeight j:=by unfold rightHeight slopeValue; omega
  unfold rowHeight slopeValue
  omega

private theorem leftHeight_sum: (∑ i:Fin 6845,leftHeight i.val) = 6660:=
  sum_trim _ _ 872 _ (by decide) (by intro i hi; unfold leftHeight slopeValue; omega) (by decide)

private theorem rightHeight_sum: (∑ i:Fin 8600,rightHeight i.val) = 1312:=
  sum_trim _ _ 371 _ (by decide) (by intro i hi; unfold rightHeight slopeValue; omega) (by decide)

private theorem rowHeight_sum: (∑ i:Fin (6845 + 8600),rowHeight i.val) = 13249:=
  sum_trim _ _ 1243 _ (by decide) (by intro i hi; unfold rowHeight slopeValue; omega) (by decide)

private def colHeight {m n:ℕ} (j:Fin (m + n)):ℕ:=
  j.addCases (fun i:Fin m => leftHeight i) (fun i:Fin n => rightHeight i)

theorem resultant_order_1640 {R:Type*} [CommRing R]
    (F G:Polynomial (Polynomial R))
    (hF: ∀ i l:ℕ,780 * i + 47729 * l < 680000 → (F.coeff i).coeff l = 0)
    (hG: ∀ i l:ℕ,780 * i + 47729 * l < 289000 → (G.coeff i).coeff l = 0) :
    (Polynomial.X:Polynomial R) ^ 4502 ∣ Polynomial.resultant F G 6845 8600:=by
  have hf: ∀ i,(Polynomial.X:Polynomial R) ^ (leftHeight i) ∣ F.coeff i:=by
    intro i
    apply Polynomial.X_pow_dvd_iff.mpr
    intro l hl
    apply hF
    unfold leftHeight slopeValue at hl
    omega
  have hg: ∀ i,(Polynomial.X:Polynomial R) ^ (rightHeight i) ∣ G.coeff i:=by
    intro i
    apply Polynomial.X_pow_dvd_iff.mpr
    intro l hl
    apply hG
    unfold rightHeight slopeValue at hl
    omega
  unfold Polynomial.resultant
  apply determinant _ (fun i => rowHeight i.val) (colHeight (m:=6845) (n:=8600))
  · intro i j
    induction j using Fin.addCases with
    | left j =>
      simp only [Polynomial.sylvester,Matrix.of_apply,colHeight,Fin.addCases_left,Set.mem_Icc]
      split_ifs with h
      · have hr:=rowHeight_le j.val (i.val - j.val)
        rw [show j.val + (i.val - j.val) = i.val by omega] at hr
        exact (pow_dvd_pow _ (show rowHeight i.val - leftHeight j.val ≤ rightHeight (i.val - j.val) by omega)).trans (hg _)
      · exact dvd_zero _
    | right j =>
      simp only [Polynomial.sylvester,Matrix.of_apply,colHeight,Fin.addCases_right,Set.mem_Icc]
      split_ifs with h
      · have hr:=rowHeight_le (i.val - j.val) j.val
        rw [Nat.sub_add_cancel h.1] at hr
        exact (pow_dvd_pow _ (show rowHeight i.val - rightHeight j.val ≤ leftHeight (i.val - j.val) by omega)).trans (hf _)
      · exact dvd_zero _
  · rw [Fin.sum_univ_add,rowHeight_sum]
    simp only [colHeight,Fin.addCases_left,Fin.addCases_right,leftHeight_sum,rightHeight_sum]
    decide

end Determinants

section Banks1640
noncomputable section
open K1 K1_13 K1_13_4 K1_13_4_2 K1_13_4_2_1
open Koala6971.TrimBank

private theorem firstLayer1640 {Γ s} (w:I → K) (P:PoleData Γ s) (L:ResidueChart P)
    (hh:P.H.natDegree ≤ 260) :
    CapSplit65.HasRank27 w P L (Bank.first).box 893310000 1:=by
  let h:=P.H.natDegree
  let loss:=895338645 + 310 * h - 893310000
  have room:loss ≤ P0_9_4_1.rawBase .first + 2300 * h:=by
    change 895338645 + 310 * h - 893310000 ≤ 5497627 + 2300 * h
    omega
  let W:Window .first h:= ⟨loss,6845,by decide,room⟩
  have rwBase:P0_9_4_1.rawBase .first + 2300 * h - W.loss = 3468982 + 1990 * h:=by
    change 5497627 + 2300 * h - (895338645 + 310 * h - 893310000) = _
    omega
  apply layer_physicalSplit65 .first w P L W 310 893310000 1 0 (by decide) (by decide) (by dsimp [W] <;> decide)
  · change 895338645 + 9089 * h - (895338645 + 310 * h - 893310000) ≤ 893310000 + 8779 * h
    omega
  · change 1 + 262144 * ((6845 + 1) * 10697571688375) + h * Koala6971.LayerCard.cost (Bank.first).box 310 6845 0 ≤
      (6845 + 1) * moment 6789 (P0_9_4_1.rawBase .first + 2300 * h - W.loss) 1 (131071 + h) 0
    rw [rwBase,layerFee6789_Split,affine6789]
    change h ≤ 260 at hh
    omega

private theorem secondLayer1640 {Γ s} (w:I → K) (P:PoleData Γ s) (L:ResidueChart P)
    (hh:P.H.natDegree ≤ 260) (lo:100 < P.H.natDegree) :
    CapSplit65.HasRank27 w P L (Bank.second).box 893701000 25271000000000000000:=by
  let h:=P.H.natDegree
  change 100 < h at lo
  let loss:=898315006 + 140 * h - 893701000
  have room:loss ≤ P0_9_4_1.rawBase .second + 2300 * h:=by
    change 898315006 + 140 * h - 893701000 ≤ 4410787 + 2300 * h
    omega
  let W:Window .second h:= ⟨loss,8600,by decide,room⟩
  have rwBase:P0_9_4_1.rawBase .second + 2300 * h - W.loss = 2160 * h - 203219:=by
    change 4410787 + 2300 * h - (898315006 + 140 * h - 893701000) = _
    omega
  apply layer_physicalSplit65 .second w P L W 140 893701000 25271000000000000000 0
    (by decide) (by decide) (by dsimp [W] <;> decide)
  · change 898315006 + 9120 * h - (898315006 + 140 * h - 893701000) ≤ 893701000 + 8980 * h
    omega
  · change 25271000000000000000 + 262144 * ((8600 + 1) * 10697783317215) +
        h * Koala6971.LayerCard.cost (Bank.second).box 140 8600 0 ≤
      (8600 + 1) * moment 6820 (P0_9_4_1.rawBase .second + 2300 * h - W.loss) 1 (131071 + h) 0
    rw [rwBase,layerFee6820_Split,affine6820]
    change h ≤ 260 at hh
    omega

private def cfg1640:Koala6971.HeightFactorsSplit65.Profile:=
  ⟨260,893701000,25271000000000000000,
    by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩

end
end Banks1640

end Early

section ContactElimRay80
noncomputable section
open Polynomial Finset
open K1 K1_13 K1_13_4_3 K1_13_4_5 Low6969Fat
open K1_13_4 hiding firstOrder secondOrder firstCut secondCut mixedWeight MixedOrder PairOrders CommonPair toGeneric
open P0_9_4 (line eval_line coeff_contact order_of_locator_lines translate_map)
open P3_6_4 (moving_lower total_prod index_prod eval_prod_factor_ne_zero resultant_taylor_formal)
open Koala6971.HeightContact (seed_motion)
open FrobeniusLocator ProximityPrize.Benchmark
open scoped BigOperators

private def weightAt80 (cap:ℕ) (a:SeedVar →₀ ℕ):ℕ:=
  (3 * cap) * a none + 47729 * a.some.degree

private theorem weightAt80_add (cap:ℕ) (a b:SeedVar →₀ ℕ) :
    weightAt80 cap (a + b) = weightAt80 cap a + weightAt80 cap b:=by
  have hd: (a + b).some.degree = a.some.degree + b.some.degree:=by
    change ((a + b).some.sum fun _ n => n) = (a.some.sum fun _ n => n) + (b.some.sum fun _ n => n)
    have hs: (a + b).some = a.some + b.some:=by ext i; rfl
    rw [hs,Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
  unfold weightAt80
  rw [Finsupp.add_apply,hd,Nat.mul_add,Nat.mul_add]
  omega

private theorem weightAt80_le_71 (cap:ℕ) (a:SeedVar →₀ ℕ) :
    weightAt80 cap a ≤ Koala6971.HeightContact.weightAt cap a:=by
  unfold weightAt80 Koala6971.HeightContact.weightAt
  omega

private def OrderAtHeight80 (cap:ℕ) (F:GenericRow) (z:GenericX) (y:Fin 3 → GenericX) (d:ℕ):Prop:=
  ∀ a ∈ (K1_13_4.translate (atPoint z y) F).support,d ≤ weightAt80 cap a

private theorem orderAtHeight80_iff_coeff {cap d:ℕ} {F:GenericRow} {z:GenericX}
    {y:Fin 3 → GenericX} :
    OrderAtHeight80 cap F z y d ↔
      ∀ a,weightAt80 cap a < d → (K1_13_4.translate (atPoint z y) F).coeff a = 0:=by
  constructor
  · intro h a ha
    by_contra hne
    exact (Nat.not_lt_of_ge (h a (MvPolynomial.mem_support_iff.mpr hne))) ha
  · intro h a ha
    by_contra! hlt
    exact (MvPolynomial.mem_support_iff.mp ha) (h a hlt)

private theorem mixedHasse_order80 {cap d:ℕ} {F:PhysicalRow} {z:GenericX}
    {y:Fin 3 → GenericX} (a:SeedVar →₀ ℕ)
    (hF:OrderAtHeight80 cap (K1_13_4.toGeneric F) z y (d + weightAt80 cap a)) :
    OrderAtHeight80 cap (K1_13_4.toGeneric (mixedHasse a F)) z y d:=by
  apply orderAtHeight80_iff_coeff.mpr
  intro b hb
  have hlt:weightAt80 cap (a + b) < d + weightAt80 cap a:=by rw [weightAt80_add]; omega
  have hz:=orderAtHeight80_iff_coeff.mp hF _ hlt
  rw [← partial_eq_mixedHasse,K1_13_4.toGeneric,map_partial,translate_partial]
  exact coeff_partial_eq_zero _ _ _ hz

private def Bounded80L (F:Polynomial (Polynomial Geom)) (b:ℕ):Prop:=
  ∀ j,(F.coeff j).natDegree ≤ b + 47729 * j

private theorem bounded80L_mul {F G:Polynomial (Polynomial Geom)} {a b:ℕ}
    (hF:Bounded80L F a) (hG:Bounded80L G b):Bounded80L (F * G) (a + b):=by
  intro j
  rw [Polynomial.coeff_mul]
  apply natDegree_sum_le_of_forall_le
  intro ij hij
  have hsum:=Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  refine natDegree_mul_le.trans ((Nat.add_le_add (hF ij.1) (hG ij.2)).trans ?_)
  rw [← hsum,Nat.mul_add]
  omega

private theorem bounded80L_C (f:Polynomial Geom) {a:ℕ} (hf:f.natDegree ≤ a) :
    Bounded80L (Polynomial.C f) a:=by
  intro j
  by_cases h:j = 0
  · simpa [h] using hf
  · simp [Polynomial.coeff_C,h]

private theorem bounded80L_prod {ι:Type*} (A:Finset ι)
    (f:ι → Polynomial (Polynomial Geom)) (b:ι → ℕ) (hf: ∀ i ∈ A,Bounded80L (f i) (b i)) :
    Bounded80L (∏ i ∈ A,f i) (∑ i ∈ A,b i):=by
  classical
  induction A using Finset.induction_on with
  | empty => simpa using bounded80L_C (1:Polynomial Geom) (a:=0) (by simp)
  | insert i A hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi]
    exact bounded80L_mul (hf i (Finset.mem_insert_self _ _))
      (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))

private theorem bounded80L_pow {f:Polynomial (Polynomial Geom)} {b:ℕ}
    (hf:Bounded80L f b) (n:ℕ):Bounded80L (f ^ n) (b * n):=by
  induction n with
  | zero => simpa using bounded80L_C (1:Polynomial Geom) (a:=0) (by simp)
  | succ n ih =>
    rw [pow_succ,Nat.mul_succ]
    exact bounded80L_mul ih hf

private theorem line_degree_80L (Q:Row 3) (T U:Polynomial Geom) (t:ℕ)
    (hQ:RawCut t Q) (hT:T.natDegree ≤ 131071) (hU:U.natDegree ≤ 178800)
    (j:ℕ): ((line Q T U).coeff j).natDegree ≤ t + 47729 * j:=by
  let b (i:Fin 3):ℕ:=131071 - i.val
  let F (i:Fin 3):Polynomial (Polynomial Geom):=
    Polynomial.C (K1_13.jet T i) + Polynomial.C (K1_13.jet U i) * Polynomial.X
  have hF (i:Fin 3):Bounded80L (F i) (b i):=by
    intro k
    have ht: (K1_13.jet T i).natDegree ≤ b i:=
      (natDegree_hasseDeriv_le T i.val).trans (Nat.sub_le_sub_right hT _)
    have hu: (K1_13.jet U i).natDegree ≤ b i + 47729:=by
      refine (natDegree_hasseDeriv_le U i.val).trans ((Nat.sub_le_sub_right hU _).trans ?_)
      have hi:=i.isLt
      change 178800 - i.val ≤ (131071 - i.val) + 47729
      omega
    change ((F i).coeff k).natDegree ≤ b i + 47729 * k
    rw [show F i = _ from rfl,Polynomial.coeff_add,Polynomial.coeff_C,Polynomial.coeff_C_mul_X]
    by_cases h0:k = 0
    · simpa [h0] using ht
    · by_cases h1:k = 1
      · simpa [h1] using hu
      · simp [h0,h1]
  unfold line
  rw [MvPolynomial.eval₂_eq,Polynomial.finsetSum_coeff]
  apply natDegree_sum_le_of_forall_le
  intro a ha
  have hterm:=bounded80L_mul (bounded80L_C (Q.coeff a) le_rfl)
    (bounded80L_prod a.support (fun i => F i ^ a i) (fun i => b i * a i)
      (fun i _ => bounded80L_pow (hF i) (a i))) j
  exact hterm.trans (Nat.add_le_add_right (hQ a ha) _)

private theorem raw_locator_order_80L (w:I → K) (H res T:Polynomial Geom) (t k:ℕ) (Q:Row 3)
    (hT:T.natDegree ≤ 131071)
    (hhits: ∃ A:Finset I,178798 ≤ A.card ∧
      ∀ i ∈ A,(H * T + res).eval (embed (node i)) = embed (w i))
    (hc:RawContact 5000 w H res Q) (hQ:RawCut t Q)
    (hcut:t + 47729 * k < 5000 * 178798) :
    LowerOrder (MvPolynomial.map inclX Q) (trajectory T) (k + 1):=by
  classical
  obtain ⟨B,hB,hhits⟩:=hhits
  obtain ⟨A,hAB,hA⟩:=Finset.exists_subset_card_eq hB
  let x (i:I):=embed (node i)
  have ho:OrderAt Q T (k + 1):=by
    apply order_of_locator_lines Q T (locator x A) (locator_monic x A).ne_zero
    intro V hV j hj
    let L:=locator x A
    let U:=L * V
    have hU:U.natDegree ≤ 178800:=
      natDegree_mul_le.trans (by rw [locator_natDegree,hA]; omega)
    have hcontact (i:I) (hi:i ∈ A) (c:Geom) :
        (Polynomial.X - C (x i)) ^ 5000 ∣ (line Q T U).eval (C c):=by
      rw [eval_line]
      apply hc i
      have hL:L.eval (x i) = 0:=locator_eval_zero x A i hi
      have hU0:U.eval (x i) = 0:=by simp [U,hL]
      have ht: (T + c • U).eval (x i) = T.eval (x i):=by simp [eval_smul,hU0]
      change (H * (T + c • U) + res).eval (x i) = _
      rw [eval_add,eval_mul,ht,← eval_mul,← eval_add]
      exact hhits i (hAB hi)
    have hx:Function.Injective x:=
      (RingHom.injective embed).comp IRSProfile.domain.injective
    apply K1_11.eq_zero_of_many_contacts A x hx 5000
    · exact fun i hi => coeff_contact _ _ _ (hcontact i hi) j
    · rw [hA]
      exact (line_degree_80L Q T U t hQ hT hU j).trans_lt (by omega)
  intro a
  rw [translate_map]
  intro ha
  exact ho a (MvPolynomial.support_map_subset _ _ ha)

private theorem source_order_80L {cap:ℕ} {w:I → K} {Γ:Finset K} {s:K → Polynomial K}
    (hw: ∀ γ ∈ Γ,∃ T:Finset I,178798 ≤ T.card ∧ ∀ i ∈ T,(s γ).eval (node i) = w i)
    (P:PoleData Γ s) (L:ResidueChart P)
    {box t F} (hF:Source w P L box t F) {γ} (hγ:γ ∈ Γ)
    (hh:P.H.natDegree ≤ cap) {d:ℕ} (hd:t + d ≤ 5000 * 178798) :
    OrderAtHeight80 cap (K1_13_4.toGeneric F) (inclConst (P.z γ)) (trajectory (extend (s γ))) d:=by
  set z:=inclConst (P.z γ)
  set y:=trajectory (extend (s γ))
  apply orderAtHeight80_iff_coeff.mpr
  intro m hm
  let a:SeedVar →₀ ℕ:=Finsupp.single none (m none)
  let b:SeedVar →₀ ℕ:=m.some.optionElim 0
  have hab:a + b = m:=by
    ext i; cases i <;> simp [a,b]
  have hdis: ∀ i,i ∉ a.support ∨ i ∉ b.support:=by
    intro i; cases i <;> simp [a,b,Finsupp.mem_support_iff]
  have hlt:t + (3 * cap) * m none + 47729 * m.some.degree < 5000 * 178798:=by
    change (3 * cap) * m none + 47729 * m.some.degree < d at hm
    omega
  have hD:=seed_motion w P L hh box t F hF (m none)
  let res:=residueAt L.numerator L.denominator (P.z γ)
  obtain ⟨Q,hQ,hrestore⟩:=K1_13_4_3_2.proof w Γ s P L _ _ _ hD γ hγ
  obtain ⟨T,hT,hST⟩:=L.quotient γ hγ
  change extend (s γ) = P.H * T + res at hST
  obtain ⟨A,hA,hhits⟩:=hw γ hγ
  have hhit: ∃ B:Finset I,178798 ≤ B.card ∧
      ∀ i ∈ B,(P.H * T + res).eval (embed (node i)) = embed (w i):=by
    refine ⟨A,hA,fun i hi => ?_⟩
    rw [← hST,extend,Polynomial.eval_map,Polynomial.eval₂_at_apply,hhits i hi]
  have hcontact:=rawContact_of_restore 5000 w P.H res (P.z γ) (box.b + box.j) _ Q
    P.nodes hD.2.2.1 hrestore
  have ho_raw:=raw_locator_order_80L w P.H res T _ m.some.degree Q hT hhit hcontact hQ hlt
  have ho:LowerOrder (atSeed z (K1_13_4.toGeneric (clearedSeed P.H (m none) F))) y (m.some.degree + 1):=by
    rw [show y = trajectory (P.H * T + res) by rw [← hST]]
    exact trueOrder_of_raw P.H res T (P.z γ) (box.b + box.j) (m.some.degree + 1) _ Q
      P.monic.ne_zero hrestore ho_raw
  have hc:=coeff_eq_zero_of_lowerOrder ho m.some (Nat.lt_succ_self _)
  change (K1_13_4.translate y (atSeed z (K1_13_4.toGeneric (clearedSeed P.H (m none) F)))).coeff m.some = 0 at hc
  have hmap :
      K1_13_4.translate y (atSeed z (K1_13_4.toGeneric (clearedSeed P.H (m none) F))) =
        MvPolynomial.C (inclX (P.H ^ (3 * m none))) *
          K1_13_4.translate y (atSeed z (K1_13_4.toGeneric (mixedHasse a F))):=by
    simp [clearedSeed,K1_13_4.toGeneric,a,atSeed,K1_13_4.translate]
  rw [hmap,MvPolynomial.coeff_C_mul] at hc
  have hn:inclX (P.H ^ (3 * m none)) ≠ 0:=
    (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Geom) GenericX)).mpr (pow_ne_zero _ P.monic.ne_zero)
  have hcoef:= (mul_eq_zero.mp hc).resolve_left hn
  rw [translate_atSeed,coeff_atSeed_zero,← partial_eq_mixedHasse,K1_13_4.toGeneric,map_partial,
    translate_partial] at hcoef
  change (hasse a (K1_13_4.translate (atPoint z y) (K1_13_4.toGeneric F))).coeff b = 0 at hcoef
  rw [coeff_partial_eq_of_disjoint _ _ _ hdis,hab] at hcoef
  exact hcoef

private theorem mixedWeight80_pos {cap:ℕ} (positive:0 < 3 * cap) {a:SeedVar →₀ ℕ} (ha:a ≠ 0) :
    0 < weightAt80 cap a:=by
  by_contra! h
  change (3 * cap) * a none + 47729 * a.some.degree ≤ 0 at h
  have hn:a none = 0:=by
    by_contra hn
    have:=Nat.mul_pos positive (Nat.pos_of_ne_zero hn)
    omega
  have hd:a.some.degree = 0:=by omega
  have hs:= (Finsupp.degree_eq_zero_iff _).mp hd
  apply ha
  ext i
  cases i with
  | none => simpa using hn
  | some i => simpa using DFunLike.congr_fun hs i

private theorem order80_cancel_coeff {cap:ℕ} (positive:0 < 3 * cap) (A B:GenericRow) (d:ℕ)
    (hA:A.coeff 0 ≠ 0) (hAB: ∀ a,weightAt80 cap a < d → (A * B).coeff a = 0) :
    ∀ a,weightAt80 cap a < d → B.coeff a = 0:=by
  classical
  suffices h: ∀ n a,weightAt80 cap a = n → n < d → B.coeff a = 0 from fun a ha => h _ a rfl ha
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a ha hd
    have hab:=hAB a (ha.symm ▸ hd)
    rw [MvPolynomial.coeff_mul,Finset.sum_eq_single_of_mem (0,a) (by simp)] at hab
    · exact (mul_eq_zero.mp hab).resolve_left hA
    · intro b hb hbne
      have hs:=Finset.HasAntidiagonal.mem_antidiagonal.mp hb
      have hb₁:b.1 ≠ 0:=by
        intro hz; apply hbne; exact Prod.ext hz (by simpa [hz] using hs)
      have hw:=weightAt80_add cap b.1 b.2
      rw [hs,ha] at hw
      have hpos:=mixedWeight80_pos positive hb₁
      rw [ih (weightAt80 cap b.2) (by omega) b.2 rfl (by omega),mul_zero]

private theorem translated_const80 (F:GenericRow) (z:GenericX) (y:Fin 3 → GenericX) :
    (K1_13_4.translate (atPoint z y) F).coeff 0 = MvPolynomial.eval (atPoint z y) F:=by
  let e:GenericRow →+* GenericX:=MvPolynomial.eval (fun _ => 0)
  have he:e.comp (K1_13_4.translate (atPoint z y)) = MvPolynomial.eval (atPoint z y):=by
    apply MvPolynomial.ringHom_ext
    · intro x; simp [e,K1_13_4.translate]
    · intro i; simp [e,K1_13_4.translate]
  rw [← MvPolynomial.constantCoeff_eq,← MvPolynomial.eval_zero']
  exact DFunLike.congr_fun he F

private theorem mixedOrder80_cancel {cap:ℕ} (positive:0 < 3 * cap) (A B:GenericRow)
    (z:GenericX) (y:Fin 3 → GenericX) (d:ℕ)
    (hA:MvPolynomial.eval (atPoint z y) A ≠ 0) (h:OrderAtHeight80 cap (A * B) z y d) :
    OrderAtHeight80 cap B z y d:=by
  intro a ha
  by_contra! hlt
  refine (MvPolynomial.mem_support_iff.mp ha) (order80_cancel_coeff positive
    (K1_13_4.translate (atPoint z y) A) (K1_13_4.translate (atPoint z y) B) d ?_ ?_ a hlt)
  · rwa [translated_const80]
  · intro b hb
    rw [← map_mul]
    by_contra hne
    exact (Nat.not_lt_of_ge (h b (MvPolynomial.mem_support_iff.mpr hne))) hb

private def ray80 (v:Fin 3 → GenericX):Lower →+* Polynomial GenericX:=
  MvPolynomial.eval₂Hom C (fun i => C (v i) * Polynomial.X)

private theorem ray80_monomial (v:Fin 3 → GenericX) (a:Fin 3 →₀ ℕ) (c:GenericX) :
    ray80 v (MvPolynomial.monomial a c) =
      monomial a.degree (MvPolynomial.eval v (MvPolynomial.monomial a c)):=by
  rw [← C_mul_X_pow_eq_monomial]
  simp only [ray80,MvPolynomial.eval₂Hom_monomial,MvPolynomial.eval_monomial,mul_pow,Finsupp.prod]
  rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,Finsupp.degree_apply,← mul_assoc]
  simp only [map_mul,map_prod,map_pow]

private theorem ray80_coeff (v:Fin 3 → GenericX) (Q:Lower) (j:ℕ) :
    (ray80 v Q).coeff j = MvPolynomial.eval v (MvPolynomial.homogeneousComponent j Q):=by
  classical
  induction Q using MvPolynomial.induction_on' with
  | monomial a c =>
    rw [ray80_monomial,coeff_monomial,
      MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.isHomogeneous_monomial c rfl)]
    by_cases h:a.degree = j
    · simp [h]
    · simp [Ne.symm h]
  | add Q R hQ hR =>
    rw [map_add,coeff_add,hQ,hR,map_add,map_add]

private theorem line_translation80 (F:GenericRow) (z:GenericX) (y v:Fin 3 → GenericX) :
    ((asSeedPoly F).map ((ray80 v).comp (K1_13_4.translate y))).comp (Polynomial.X + C (C z)) =
      (asSeedPoly (K1_13_4.translate (atPoint z y) F)).map (ray80 v):=by
  let e:= (MvPolynomial.optionEquivLeft GenericX (Fin 3)).toRingHom
  let left:= (compRingHom (Polynomial.X + C (C z))).comp
    ((mapRingHom ((ray80 v).comp (K1_13_4.translate y))).comp e)
  let right:= (mapRingHom (ray80 v)).comp (e.comp (K1_13_4.translate (atPoint z y)))
  have he:left = right:=by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [left,right,e,K1_13_4.translate,ray80]
    · intro i; cases i <;> simp [left,right,e,K1_13_4.translate,ray80,atPoint]
  exact DFunLike.congr_fun he F

private theorem line_order80 (cap:ℕ) (F:GenericRow) (z:GenericX) (y v:Fin 3 → GenericX)
    (d:ℕ) (hF:OrderAtHeight80 cap F z y d) :
    ∀ i j,(3 * cap) * i + 47729 * j < d →
      ((((asSeedPoly F).map ((ray80 v).comp (K1_13_4.translate y))).taylor (C z)).coeff i).coeff j = 0:=by
  intro i j h
  change ((((asSeedPoly F).map ((ray80 v).comp (K1_13_4.translate y))).comp
    (Polynomial.X + C (C z))).coeff i).coeff j = 0
  rw [line_translation80,coeff_map,ray80_coeff]
  suffices hc:MvPolynomial.homogeneousComponent j
      ((asSeedPoly (K1_13_4.translate (atPoint z y) F)).coeff i) = 0 by
    rw [hc,map_zero]
  apply MvPolynomial.homogeneousComponent_eq_zero'
  intro a ha hj
  have hmem:a.optionElim i ∈ (K1_13_4.translate (atPoint z y) F).support:=by
    rw [← MvPolynomial.mem_support_coeff_optionEquivLeft]; exact ha
  have hb:=hF _ hmem
  have hweight:weightAt80 cap (a.optionElim i) = (3 * cap) * i + 47729 * j:=by
    change (3 * cap) * a.optionElim i none + 47729 * (a.optionElim i).some.degree = _
    rw [Finsupp.optionElim_apply_none,Finsupp.some_optionElim,hj]
  rw [hweight] at hb
  exact (Nat.not_lt_of_ge hb) h

private theorem order_of_rays80 (Q:Lower) (y:Fin 3 → GenericX) (d:ℕ)
    (h: ∀ v,Polynomial.X ^ d ∣ ray80 v (K1_13_4.translate y Q)) :
    LowerOrder Q y d:=by
  let _:Infinite GenericX:=Infinite.of_injective inclConst inclConst.injective
  intro a ha
  change d ≤ a.degree
  by_contra! ha'
  have hm:MvPolynomial.homogeneousComponent a.degree (K1_13_4.translate y Q) = 0:=by
    apply MvPolynomial.funext
    intro v
    rw [map_zero,← ray80_coeff]
    exact (X_pow_dvd_iff (n:=d) (f:=ray80 v (K1_13_4.translate y Q))).mp (h v) a.degree ha'
  have hc:=congrArg (fun P:Lower => P.coeff a) hm
  simp [MvPolynomial.coeff_homogeneousComponent] at hc
  exact (MvPolynomial.mem_support_iff.mp ha) hc

private theorem order80_pad {cap d:ℕ} {F:GenericRow} {z:GenericX} {y:Fin 3 → GenericX}
    (a:Polynomial Geom) (h:OrderAtHeight80 cap F z y d) :
    OrderAtHeight80 cap (pad F a) z y d:=by
  classical
  intro m hm
  rw [pad,map_mul] at hm
  obtain ⟨u,hu,v,_,rfl⟩:=Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm)
  exact (h u hu).trans (by rw [weightAt80_add]; exact Nat.le_add_right _ _)

open K1_13_4_6 (deg_resultant deg_pad_coeff)

def squareResultant (F G : GenericRow) : Lower :=
  (CapSplit65.seedResultant27 F G)^2

structure SquarePair (F G : GenericRow) where
  a : Polynomial Geom
  b : Polynomial Geom
  degree_left : (asSeedPoly (pad F a)).natDegree = 6845
  degree_right : (asSeedPoly (pad G b)).natDegree = 8600
  nonzero : squareResultant (pad F a) (pad G b) ≠ 0
  total : (squareResultant (pad F a) (pad G b)).totalDegree ≤ 210145900
  index : lowerIndex (squareResultant (pad F a) (pad G b)) ≤ 71070000
  keeps_order : ∀ z y, Low6969Fat.PairOrders F G z y →
    Low6969Fat.PairOrders (pad F a) (pad G b) z y

def SquareContact (Γ : Finset K) (s : K → Polynomial K) (r : ℕ) : Prop :=
    ∃ (book : Finset K) (P Q : Lower) (F G : GenericRow) (J : SquarePair F G),
      book ⊆ Γ ∧ book.card ≤ 59600 ∧ P ≠ 0 ∧ Q ≠ 0 ∧
      (squareResultant (pad F J.a) (pad G J.b)).totalDegree + 9004 * P.totalDegree ≤ 210145900 ∧
      lowerIndex (squareResultant (pad F J.a) (pad G J.b)) + 9004 * lowerIndex P ≤ 71070000 ∧
      Q.totalDegree ≤ 324 ∧
      MvPolynomial.weightedTotalDegree Fin.val Q ≤ 101 ∧ IsRelPrime F G ∧
      ∀ γ ∈ Γ, γ ∉ book → MvPolynomial.eval (trajectory (extend (s γ))) (P * Q) = 0 ∨
        LowerOrder (squareResultant (pad F J.a) (pad G J.b))
          (trajectory (extend (s γ))) r

private theorem filtered_order_Split65 {cap cut d:ℕ} {w:I → K} {Γ:Finset K} {s:K → Polynomial K}
    (hw: ∀ γ ∈ Γ,∃ T:Finset I,178798 ≤ T.card ∧ ∀ i ∈ T,(s γ).eval (node i) = w i)
    (P:PoleData Γ s) (L:ResidueChart P) (hh:P.H.natDegree ≤ cap)
    (bound:cut + d ≤ 5000 * 178798) (G:PhysicalRow)
    (hG:G ∈ Koala6971.HeightContact.filteredRowsSplit65 w P L cap cut) {γ} (hγ:γ ∈ Γ) :
    OrderAtHeight80 cap (K1_13_4.toGeneric G) (inclConst (P.z γ)) (trajectory (extend (s γ))) d:=by
  let z:=inclConst (P.z γ)
  let y:=trajectory (extend (s γ))
  change G ∈ Submodule.span Geom _ at hG
  induction hG using Submodule.span_induction with
  | mem Q hQ =>
      obtain ⟨t,F,a,hF,ht,rfl⟩:=hQ
      apply mixedHasse_order80
      apply source_order_80L hw P L hF.1 hγ hh
      have hle:=weightAt80_le_71 cap a
      change t + Koala6971.HeightContact.weightAt cap a ≤ cut at ht
      omega
  | zero =>
    exact orderAtHeight80_iff_coeff.mpr (fun _ _ => by simp [K1_13_4.toGeneric])
  | add Q R _ _ hQ hR =>
    exact orderAtHeight80_iff_coeff.mpr (fun a ha => by
      simp only [K1_13_4.toGeneric,map_add,AddMonoidAlgebra.coeff_add,Finsupp.add_apply]
      exact (congrArg₂ (· + ·)
        (orderAtHeight80_iff_coeff.mp hQ a ha) (orderAtHeight80_iff_coeff.mp hR a ha)).trans (add_zero 0))
  | smul c Q _ hQ =>
    apply orderAtHeight80_iff_coeff.mpr
    intro a ha
    have hsmul:c • Q = MvPolynomial.C (Polynomial.C c) * Q:=by
      rw [Algebra.smul_def]; rfl
    rw [hsmul]
    simp only [K1_13_4.toGeneric,map_mul,MvPolynomial.map_C,K1_13_4.translate,MvPolynomial.eval₂Hom_C,
      MvPolynomial.coeff_C_mul]
    exact mul_eq_zero.mpr (Or.inr (orderAtHeight80_iff_coeff.mp hQ a ha))

private theorem eliminate_common_Split65 {cap first second:ℕ} (positive:0 < 3 * cap)
    (Γ:Finset K) (z:K → Geom) (S:K → Polynomial Geom) (hzinj:Function.Injective z)
    {F G:GenericRow} (D:CapSplit65.CommonPair70 F G)
    (hF : F ≠ 0) (hFC : CapSplit65.Caps27 firstBox F)
    (hOrders: ∀ γ ∈ Γ,
      OrderAtHeight80 cap F (inclConst (z γ)) (trajectory (S γ)) first ∧
      OrderAtHeight80 cap G (inclConst (z γ)) (trajectory (S γ)) second) :
    ∃ (book:Finset K) (P R:Lower),book ⊆ Γ ∧ book.card ≤ 59600 ∧ P ≠ 0 ∧ R ≠ 0 ∧
      P.totalDegree + jetTotal D.left ≤ 6789 ∧ lowerIndex P + jetIndex D.left ≤ 2300 ∧
      R.totalDegree ≤ 250 ∧ lowerIndex R ≤ 80 ∧
      ∀ γ ∈ Γ,γ ∉ book → MvPolynomial.eval (trajectory (S γ)) (P * R) = 0 ∨
        (OrderAtHeight80 cap D.left (inclConst (z γ)) (trajectory (S γ)) first ∧
         OrderAtHeight80 cap D.right (inclConst (z γ)) (trajectory (S γ)) second):=by
  classical
  have fix_ne (f:GenericRow) (hf:f ∈ D.fixed):f ≠ 0:= (D.fixed_kind f hf).1.ne_zero
  have mov_ne (f:GenericRow) (hf:f ∈ D.moving):f ≠ 0:= (D.moving_kind f hf).1.ne_zero
  have mov_total: (∑ f ∈ D.moving,jetTotal f) ≤ 7:=by
    simpa only [jetTotal,MvPolynomial.weightedTotalDegree_prod _ _ _ mov_ne] using D.moving_total
  have mov_index: (∑ f ∈ D.moving,jetIndex f) ≤ 2:=by
    simpa only [jetIndex,MvPolynomial.weightedTotalDegree_prod _ _ _ mov_ne] using D.moving_index
  have mov_seed: (∑ f ∈ D.moving,seedDegree f) ≤ 45:=by
    simpa only [seedDegree,MvPolynomial.degreeOf_prod_eq _ _ mov_ne] using D.moving_seed
  let combinedSeed := seedDegree (∏ f ∈ D.moving, f)
  have seed_eq : (∑ f ∈ D.moving, seedDegree f) = combinedSeed := by
    simp only [combinedSeed,seedDegree,MvPolynomial.degreeOf_prod_eq _ _ mov_ne]
  have seed_le (f:GenericRow) (hf:f ∈ D.moving):seedDegree f ≤ combinedSeed:=
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hf).trans_eq seed_eq
  choose! q qn qt qi qe using (fun f hf => fixed_lower f (fix_ne f hf) (D.fixed_kind f hf).2.2)
  have exists_moving (f:GenericRow) (hf:f ∈ D.moving):=
    moving_lower f (D.moving_kind f hf).1 (D.moving_kind f hf).2.1
      ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) hf).trans (mov_total.trans (by decide)))
      (D.moving_kind f hf).2.2.1 (D.moving_kind f hf).2.2.2
  choose! r rn rt ri re using exists_moving
  let P:Lower:= ∏ f ∈ D.fixed,q f
  let R:Lower:= ∏ f ∈ D.moving,r f
  have Pn:P ≠ 0:=Finset.prod_ne_zero_iff.mpr qn
  have Rn:R ≠ 0:=Finset.prod_ne_zero_iff.mpr rn
  have Pt:P.totalDegree = ∑ f ∈ D.fixed,jetTotal f:=by
    unfold P
    rw [total_prod _ _ qn]
    exact Finset.sum_congr rfl qt
  have Pi:lowerIndex P = ∑ f ∈ D.fixed,jetIndex f:=by
    unfold P
    rw [index_prod _ _ qn]
    exact Finset.sum_congr rfl qi
  have div : (∏ f ∈ D.fixed, f) * D.left ∣ F := by
    refine dvd_trans ?_ (dvd_of_eq D.left_eq.symm)
    apply mul_dvd_mul_right
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
      (Finset.prod_dvd_prod_of_dvd _ _ fun f hf => dvd_pow_self f (D.fixed_pos f hf).ne') _) _
  have Jt : jetTotal ((∏ f ∈ D.fixed, f) * D.left) ≤ 6789 :=
    (MvPolynomial.weightedTotalDegree_le_of_dvd _ div hF).trans hFC.1.1
  have Ji : jetIndex ((∏ f ∈ D.fixed, f) * D.left) ≤ 2300 :=
    (MvPolynomial.weightedTotalDegree_le_of_dvd _ div hF).trans hFC.1.2.1
  have Jn : (∏ f ∈ D.fixed, f) ≠ 0 := Finset.prod_ne_zero_iff.mpr fix_ne
  have T : P.totalDegree + jetTotal D.left ≤ 6789 := by
    rw [Pt]
    simpa only [jetTotal, MvPolynomial.weightedTotalDegree_mul _ _ _ Jn D.left_ne,
      MvPolynomial.weightedTotalDegree_prod _ _ _ fix_ne] using Jt
  have I : lowerIndex P + jetIndex D.left ≤ 2300 := by
    rw [Pi]
    simpa only [jetIndex, MvPolynomial.weightedTotalDegree_mul _ _ _ Jn D.left_ne,
      MvPolynomial.weightedTotalDegree_prod _ _ _ fix_ne] using Ji
  have Rt:R.totalDegree ≤ 250:=by
    change (∏ f ∈ D.moving,r f).totalDegree ≤ 250
    rw [total_prod _ _ rn]
    calc _ ≤ ∑ f ∈ D.moving,(2 * combinedSeed) * jetTotal f:=
          Finset.sum_le_sum fun f hf => (rt f hf).trans
            (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (seed_le f hf)))
      _ = 2 * (jetTotal (∏ f ∈ D.moving, f) * combinedSeed) := by
            rw [← Finset.mul_sum]
            simp only [jetTotal,MvPolynomial.weightedTotalDegree_prod _ _ _ mov_ne]
            ring
      _ ≤ _ := Nat.mul_le_mul_left 2 D.moving_total_seed
  have Ri:lowerIndex R ≤ 80:=by
    change lowerIndex (∏ f ∈ D.moving,r f) ≤ 80
    rw [index_prod _ _ rn]
    calc _ ≤ ∑ f ∈ D.moving,((2 * combinedSeed) * jetIndex f + seedDegree f):=by
          apply Finset.sum_le_sum; intro f hf
          refine (ri f hf).trans ?_
          rw [Nat.add_mul,one_mul,Nat.mul_right_comm 2]
          exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (seed_le f hf))) _
      _ = (2 * jetIndex (∏ f ∈ D.moving,f) + 1) * combinedSeed := by
          rw [Finset.sum_add_distrib,← Finset.mul_sum,seed_eq]
          simp only [jetIndex,MvPolynomial.weightedTotalDegree_prod _ _ _ mov_ne]
          ring
      _ ≤ _ := D.moving_index_seed
  let book:=seedBook Γ z D.pure
  have hbook:book.card ≤ 59600:=
    (count_seed_roots Γ z hzinj D.pure D.pure_ne).trans D.pure_degree
  refine ⟨book,P,R,fun _ h => (mem_seedBook.mp h).1,hbook,Pn,Rn,T,I,Rt,Ri,?_⟩
  · intro γ hγ hnot
    let a:=inclConst (z γ)
    let y:=trajectory (S γ)
    change MvPolynomial.eval y (P * R) = 0 ∨ _
    by_cases hn:MvPolynomial.eval y (P * R) = 0
    · exact Or.inl hn
    rw [map_mul] at hn
    have hfixed (f:GenericRow) (hf:f ∈ D.fixed):MvPolynomial.eval (atPoint a y) f ≠ 0:=by
      rw [qe f hf]; exact eval_prod_factor_ne_zero (left_ne_zero_of_mul hn) hf
    have hmoving (f:GenericRow) (hf:f ∈ D.moving):MvPolynomial.eval (atPoint a y) f ≠ 0:=by
      intro h0; exact (eval_prod_factor_ne_zero (right_ne_zero_of_mul hn) hf) (re f hf _ _ h0)
    have hp:D.pure.eval a ≠ 0:=fun he => hnot (mem_seedBook.mpr ⟨hγ,he⟩)
    let A:=pureSeed D.pure * (∏ f ∈ D.fixed,f ^ D.exponent f) * (∏ f ∈ D.moving,f ^ D.exponent f)
    have hA:MvPolynomial.eval (atPoint a y) A ≠ 0:=by
      simp only [A,map_mul,map_prod,map_pow,pure_eval]
      exact mul_ne_zero (mul_ne_zero hp (Finset.prod_ne_zero_iff.mpr
        fun f hf => pow_ne_zero _ (hfixed f hf))) (Finset.prod_ne_zero_iff.mpr
        fun f hf => pow_ne_zero _ (hmoving f hf))
    refine Or.inr ⟨mixedOrder80_cancel positive A D.left a y _ hA ?_,
      mixedOrder80_cancel positive A D.right a y _ hA ?_⟩
    · simpa only [A,← D.left_eq] using (hOrders γ hγ).1
    · simpa only [A,← D.right_eq] using (hOrders γ hγ).2

private def RayOrderSplit65 (h a b r:ℕ):Prop:=
  ∀ F G:Polynomial (Polynomial GenericX),
    (∀ i t:ℕ,(3*h)*i + 47729*t < a → (F.coeff i).coeff t = 0) →
    (∀ i t:ℕ,(3*h)*i + 47729*t < b → (G.coeff i).coeff t = 0) →
    (Polynomial.X:Polynomial GenericX)^r ∣ resultant F G 6845 8600

private theorem common_contactSplit65 {w:I → K} {Γ:Finset K} {s:K → Polynomial K}
    (hw: ∀ γ ∈ Γ,∃ T:Finset I,178798 ≤ T.card ∧ ∀ i ∈ T,(s γ).eval (node i) = w i)
    (P:PoleData Γ s) (L:ResidueChart P) (cfg:Koala6971.HeightFactorsSplit65.Profile)
    (hh:P.H.natDegree ≤ cfg.height) {cut a b:ℕ}
    (left:CapSplit65.HasRank27 w P L firstBox cut 1)
    (right:CapSplit65.HasRank27 w P L secondBox cfg.cut cfg.rank)
    (ca:cut + a ≤ 5000 * 178798) (cb:cfg.cut + b ≤ 5000 * 178798)
    (det:RayOrderSplit65 cfg.height a b 4502):SquareContact Γ s 9004:=by
  obtain ⟨f,ind,memb⟩:=left
  let i:Fin 1:=0
  have src:=memb i
  obtain ⟨G,hG,⟨D⟩⟩:=Koala6971.HeightFactorsSplit65.select cfg w Γ s P L
    (f i) (ind.ne_zero i) ⟨src.1.1,src.2⟩ right
  have hOrders: ∀ γ ∈ Γ,
      OrderAtHeight80 cfg.height (K1_13_4.toGeneric (f i)) (inclConst (P.z γ)) (trajectory (extend (s γ))) a ∧
      OrderAtHeight80 cfg.height (K1_13_4.toGeneric G) (inclConst (P.z γ)) (trajectory (extend (s γ))) b:=
    fun γ hγ =>
      ⟨source_order_80L hw P L src.1 hγ hh ca,
       filtered_order_Split65 hw P L hh cb G hG hγ⟩
  obtain ⟨book,A,Q,hsub,hcard,hA,hQ,htA,hiA,htQ,hiQ,hcover⟩:=
    eliminate_common_Split65 cfg.positive Γ P.z (fun γ => extend (s γ)) P.injective D
      (K1_13_4_4.toGeneric_ne_zero (ind.ne_zero i))
      (CapSplit65Slots.toGeneric_caps27 ⟨src.1.1,src.2⟩) hOrders
  obtain ⟨l,m,hl,hm,hn⟩:=CapSplit65.padding_exists27 D.left_ne D.right_ne D.proper
    D.left_caps.2 D.right_caps.2
  let R:=CapSplit65.seedResultant27 (pad D.left l) (pad D.right m)
  have tr : R.totalDegree ≤ 6845 * 6820 + 8600 * jetTotal D.left := by
    have h := deg_resultant (1 : Fin 3 → ℕ) (asSeedPoly (pad D.left l))
      (asSeedPoly (pad D.right m)) 6845 8600 (jetTotal D.left) 6820
      (fun i => deg_pad_coeff _ D.left l i)
      (fun i => (deg_pad_coeff _ D.right m i).trans D.right_caps.1.1)
    simpa only [R,CapSplit65.seedResultant27,MvPolynomial.weightedTotalDegree_one] using h
  have ir : lowerIndex R ≤ 6845 * 2300 + 8600 * jetIndex D.left := by
    rw [lowerIndex_eq_weighted]
    exact deg_resultant Fin.val (asSeedPoly (pad D.left l))
      (asSeedPoly (pad D.right m)) 6845 8600 (jetIndex D.left) 2300
      (fun i => deg_pad_coeff _ D.left l i)
      (fun i => (deg_pad_coeff _ D.right m i).trans D.right_caps.1.2.1)
  let S := R^2
  have hS : S ≠ 0 := pow_ne_zero _ hn
  have tS : S.totalDegree + 9004 * A.totalDegree ≤ 210145900 := by
    have hs : S.totalDegree ≤ 2 * R.totalDegree := MvPolynomial.totalDegree_pow R 2
    omega
  have iS : lowerIndex S + 9004 * lowerIndex A ≤ 71070000 := by
    have hs : lowerIndex S ≤ 2 * lowerIndex R := by
      rw [lowerIndex_eq_weighted,lowerIndex_eq_weighted]
      exact MvPolynomial.weightedTotalDegree_pow_le Fin.val R 2
    omega
  let J : SquarePair D.left D.right :=
    ⟨l,m,hl,hm,hS,(Nat.le_add_right _ _).trans tS,(Nat.le_add_right _ _).trans iS,
      fun _ _ h => ⟨Low6969Fat.mixedOrder_pad l h.1,Low6969Fat.mixedOrder_pad m h.2⟩⟩
  refine ⟨book,A,Q,D.left,D.right,J,hsub,hcard,hA,hQ,tS,iS,htQ.trans (by decide),?_,D.proper,?_⟩
  · rw [← lowerIndex_eq_weighted]
    exact hiQ.trans (by decide)
  intro γ hγ hb
  rcases hcover γ hγ hb with he | ho
  · exact Or.inl he
  · refine Or.inr ?_
    change LowerOrder S (trajectory (extend (s γ))) 9004
    apply order_of_rays80
    intro v
    rw [show S = R * R from pow_two R,map_mul,map_mul,
        show 9004 = 4502+4502 by decide,pow_add]
    suffices hv : (Polynomial.X:Polynomial GenericX)^4502 ∣
        ray80 v (K1_13_4.translate (trajectory (extend (s γ))) R) from mul_dvd_mul hv hv
    have hline :
        resultant ((asSeedPoly (pad D.left l)).map ((ray80 v).comp (K1_13_4.translate (trajectory (extend (s γ))))))
          ((asSeedPoly (pad D.right m)).map ((ray80 v).comp (K1_13_4.translate (trajectory (extend (s γ))))))
          6845 8600 =
        ray80 v (K1_13_4.translate (trajectory (extend (s γ))) R):=by
      unfold R CapSplit65.seedResultant27
      rw [resultant_map_map,RingHom.comp_apply]
    rw [← hline,← resultant_taylor_formal _ _ (C (inclConst (P.z γ)))
      (natDegree_map_le.trans hl.le) (natDegree_map_le.trans hm.le)]
    exact det _ _
      (line_order80 cfg.height (pad D.left l) (inclConst (P.z γ)) (trajectory (extend (s γ))) v _
        (order80_pad l ho.1))
      (line_order80 cfg.height (pad D.right m) (inclConst (P.z γ)) (trajectory (extend (s γ))) v _
        (order80_pad m ho.2))

theorem contact1640 {w:I → K} {Γ:Finset K} {s:K → Polynomial K}
    (hw: ∀ γ ∈ Γ,∃ T:Finset I,178798 ≤ T.card ∧ ∀ i ∈ T,(s γ).eval (node i) = w i)
    (P:PoleData Γ s) (hh:P.H.natDegree ≤ 260):SquareContact Γ s 9004:=by
  obtain ⟨L⟩:=K1_13_4_1.proof Γ s P
  by_cases lh : P.H.natDegree ≤ 100
  · exact common_contactSplit65 hw P L Early1.cfg1640 lh (a:=840000) (b:=84000)
      (Early1.firstLayer1640 w P L lh) (Early1.secondLayer1640 w P L lh)
      (by decide) (by decide) (Early1.resultant_order_1640 (R:=GenericX))
  exact common_contactSplit65 hw P L Early.cfg1640 hh (a:=680000) (b:=289000)
    (Early.firstLayer1640 w P L hh) (Early.secondLayer1640 w P L hh (Nat.lt_of_not_ge lh))
    (by decide) (by decide) (Early.resultant_order_1640 (R:=GenericX))

end
end ContactElimRay80

noncomputable section
open Polynomial Finset
open P1 (K I node)
open K1_13 (Geom embed extend PoleData)
open ProximityPrize.Benchmark
open scoped Polynomial BigOperators Classical

section Family
variable {u:P1.Words} {del:Finset I} {Γ:Finset K}
variable {C₀ N : ℕ} (M:P1.ModelAt C₀ u del) (F:P1.FamilyAt N M Γ)

/-- The bound is valid even if a marked scalar is zero. -/
theorem scalar_degree (γ:K) (hγ:γ ∈ Γ) :
    (F.scalar γ).natDegree ≤ 131071 + M.overhead.toNat:=by
  rcases (F.mark γ hγ).scalar_degree with hz | hd
  · simp [hz]
  · change ((F.scalar γ).natDegree:ℤ) ≤ 131071 + M.overhead at hd
    omega

/-- The same pole works for every mark. Only divisibility of the pole is
used, so repeated roots of the original denominator are allowed. -/
theorem pole_of_family (lo:1 ≤ M.overhead) (hi:M.overhead ≤ 360) :
    ∃ P:PoleData Γ F.scalar,P.H.natDegree = M.overhead.toNat ∧
      P.H ∣ extend M.E ∧ P.z = (fun γ => embed (M.label γ)) ∧
      P.c = extend M.factor ∧ P.q = extend M.Q ∧
      P.a₀ = extend M.A₀ ∧ P.a₁ = extend M.A₁:=by
  have room:M.overhead.toNat ≤ (extend M.E).natDegree:=by
    rw [extend,natDegree_map]
    unfold P1.ModelAt.overhead
    omega
  obtain ⟨H,mon,deg,div⟩:=K1_13.trim_divisor _ (M.E_monic.map embed) _ room
  have unit {B:Polynomial K} (h:IsCoprime B M.E):IsCoprime (extend B) H:=
    (h.map (Polynomial.mapRingHom embed)).of_isCoprime_of_dvd_right div
  have amp (γ:K) :
      extend (M.amplitude γ) = extend M.A₀ + C (embed (M.label γ)) * extend M.A₁:=by
    simp only [P1.ModelAt.amplitude,extend,Polynomial.map_add,Polynomial.map_mul,
      Polynomial.map_C]
  have regular (i:I):H.eval (embed (node i)) ≠ 0:=by
    intro hz
    have hn: (extend M.E).eval (embed (node i)) ≠ 0:=by
      rw [extend,Polynomial.eval_map_apply]
      exact (map_ne_zero embed).mpr (M.E_nodes i)
    obtain ⟨U,hu⟩:=div
    apply hn
    change (M.E.map embed).eval (embed (node i)) = 0
    rw [hu,eval_mul,hz,zero_mul]
  have inj:Function.Injective (fun γ => embed (M.label γ)):=by
    intro a b hab
    exact sub_left_inj.mp (embed.injective hab)
  refine ⟨⟨H,mon,⟨by omega,by omega⟩,regular,?_,fun γ => embed (M.label γ),inj,
    extend M.factor,extend M.Q,extend M.A₀,extend M.A₁,
    unit M.coprime_factor.symm,unit M.offset_reduced,unit M.first_amplitude_unit,
    ?_,?_⟩,deg,div,rfl,rfl,rfl,rfl,rfl⟩
  · intro γ hγ
    rw [deg]
    exact scalar_degree M F γ hγ
  · intro γ hγ
    rw [← amp]
    exact unit (F.mark γ hγ).pole_unit
  · intro γ hγ
    rw [← amp]
    have hd:M.E ∣ M.factor * M.amplitude γ * F.scalar γ + C (M.label γ) * M.Q:=by
      refine ⟨M.decoder (F.mark γ hγ).bad,?_⟩
      rw [← (F.mark γ hγ).identity,sub_add_cancel]
    simpa only [extend,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C]
      using div.trans (Polynomial.map_dvd embed hd)

theorem family_contact1640 (ha : 178798 ≤ N) (lo:1 ≤ M.overhead) (hi:M.overhead ≤ 260) :
    SquareContact Γ F.scalar 9004:=by
  obtain ⟨P,hdeg,_⟩:=pole_of_family M F lo (by omega)
  exact contact1640 (w:=M.word) (fun γ h =>
    ⟨(F.mark γ h).bad.support,ha.trans (F.mark γ h).bad.agreement,(F.mark γ h).scalar_hits⟩) P (by omega)

end Family
end
end Koala7000.Height1640
