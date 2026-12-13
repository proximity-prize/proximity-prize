import ProximityPrize.SubmissionLower.Layer6971LayerPhysical
import ProximityPrize.SubmissionLower.Z6969Pack0836

set_option autoImplicit true
set_option Elab.async false

section Merged_R6960Seed6981FatBank32000Defs

set_option Elab.async false
section
namespace Seed6981FatBank32000
noncomputable section
open K1 (I K)
open K1_13 (Geom)
open K1_13_4 hiding firstOrder secondOrder firstCut secondCut mixedWeight Necessary MixedOrder PairOrders CommonPair
open scoped Polynomial BigOperators
abbrev firstOrder : ℕ := 3975818
abbrev secondOrder : ℕ := 1815862
abbrev firstCut : ℕ := 5000 * 179730 - firstOrder
abbrev secondCut : ℕ := 5000 * 179730 - secondOrder
abbrev bankRank : ℕ := 701329375673955677026






/-- The low fat chain works with rows whose seed degree is at most 32,000. -/
abbrev seedCap : ℕ := 28800
def Caps27 {R : Type*} [CommSemiring R] (a : K1_13.Shape) (F : SeedRow R) : Prop :=
  Caps a F ∧ seedDegree F ≤ seedCap
def Source27 {Γ s} (w : I → K) (P : K1_13.PoleData Γ s) (L : ResidueChart P)
    (a : K1_13.Shape) (t : ℕ) (F : PhysicalRow) : Prop :=
  Source w P L a t F ∧ seedDegree F ≤ seedCap
def HasRank27 {Γ s} (w : I → K) (P : K1_13.PoleData Γ s) (L : ResidueChart P)
    (a : K1_13.Shape) (t n : ℕ) : Prop :=
  ∃ e : Fin n → PhysicalRow, LinearIndependent Geom e ∧ ∀ i, Source27 w P L a t (e i)
open K1_13 (PoleData)
def c1 : Prop :=
  ∀ w Γ s (P : PoleData Γ s) (L : ResidueChart P), P.H.natDegree ≤ 2307 →
    (∃ F, F ≠ 0 ∧ Source27 w P L firstBox firstCut F) ∧
    HasRank27 w P L secondBox secondCut bankRank
end
end Seed6981FatBank32000
end
end Merged_R6960Seed6981FatBank32000Defs

-- merged module R6960Seed6981FatBank32000Seed
section Merged_R6960Seed6981FatBank32000Seed
set_option Elab.async false
section
namespace Seed6981FatBank32000Seed
noncomputable section
open K1 K1_13 K1_13_4 K1_13_4_2 K1_13_4_2_2
open MvPolynomial
open Seed6981FatBank32000 (Caps27)
open scoped Polynomial BigOperators
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open K1_13_4_2_2 (seedView seedCoeff flatCoeff coeff_mem_capped normalize normalize_mem_capped node_coeff toRow contactWeight_eq)
private theorem seedCoeff_eq_zero27 {F : PhysicalRow} (hS : seedDegree F ≤ 28800)
    {n : ℕ} (hn : 28800 < n) : seedCoeff n F = 0 := by
  have hdeg : (seedView F).natDegree ≤ 28800 := by
    simpa only [seedView, natDegree_optionEquivLeft, seedDegree] using hS
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hn)
private theorem mem_contact_of_origin_eq_zero27 {x v : Geom} {F : PhysicalRow}
    (hS : seedDegree F ≤ 28800)
    (h : ∀ n : Fin 28801, origin (normalize x v (flatCoeff n F)) = 0) :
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
  by_cases hn : e none < 28801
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
    (hcap : ∀ F ∈ V, Caps27 b.box F) (n : Fin 28801) : V →ₗ[Geom] Capped b.box.b :=
  ((normalize x v).toLinearMap ∘ₗ flatCoeff n ∘ₗ V.subtype).codRestrict _
    (fun F => normalize_mem_capped (coeff_mem_capped (hcap F F.2).1 n) x v)
private def nodeMap (b : Bank) (x v : Geom) (V : Submodule Geom PhysicalRow)
    (hcap : ∀ F ∈ V, Caps27 b.box F) : V →ₗ[Geom] (Fin 28801 → cappedRange b.box.b) :=
  LinearMap.pi fun n =>
    (origin.domRestrict (Capped b.box.b)).rangeRestrict ∘ₗ nodeInput b x v V hcap n
theorem codim_le_cappedRange27 (b : Bank) (x v : Geom) (V : Submodule Geom PhysicalRow)
    [Module.Finite Geom V] (hcap : ∀ F ∈ V, Caps27 b.box F) :
    codimIn V (contactAt x v) ≤ 28801 * Module.finrank Geom (cappedRange b.box.b) := by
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
    (V := ↥V) (V₂ := Fin 28801 → cappedRange b.box.b) A
  unfold codimIn
  omega
end
end Seed6981FatBank32000Seed
end
section
namespace Seed6981FatBank32000Seed
noncomputable section
open K1 K1_13 K1_13_4 K1_13_4_2 K1_13_4_2_2
open Seed6981FatBank32000 (Caps27)
open scoped Polynomial BigOperators
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open K1_13_4_2_2 (bank_bound plane_rank_le)
theorem contact_bound27 : ∀ (b : Bank) (x v : Geom) (V : Submodule Geom PhysicalRow),
    Module.Finite Geom V → (∀ F ∈ V, Caps27 b.box F) →
    codimIn V (contactAt x v) ≤ 28801 * b.nodeRank := by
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
end Seed6981FatBank32000Seed
end
section
namespace Seed6981FatBank32000Seed
noncomputable section
open K1 K1_13 K1_13_4 K1_13_4_2 K1_13_4_2_3
open Seed6981FatBank32000 (Caps27)
open scoped Polynomial BigOperators
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open K1_13_4_2_3 (clearedTest clearedTest_apply codim_le_test_finrank)
open K1_13_4_2 (codim_inf_le codim_finset_inf_le codim_antitone dimension_of_debits)
def poleDebit27 (a : Shape) : ℕ :=
  ∑ q ∈ Finset.range (a.b + 1),
    (a.b + a.j - q) * gradeCount a q * (28801 + (a.b - q))
abbrev SeedCoeff27 (a : Shape) (q : ℕ) := Fin (28801 + (a.b - q))
def c2_27 : Prop :=
  ∀ (a : Shape) (α : Geom) (N D : (Polynomial Geom)), D ≠ 0 →
    N.natDegree ≤ 1 → D.natDegree ≤ 1 →
    let z₀ : GenericSeed := algebraMap (Polynomial Geom) GenericSeed N / algebraMap (Polynomial Geom) GenericSeed D
    ∃ p : ∀ q : Fin (a.b + 1), PhysicalRow →ₗ[Geom] (JetCoeff a q.val → (Polynomial Geom)),
      ∀ F : PhysicalRow, Caps27 a F →
        (∀ e ∈ (centered z₀ F).support, admissible a e) ∧
        ∀ (q : Fin (a.b + 1)) (c : JetCoeff a q.val),
          (p q F c).natDegree ≤ 28800 + (a.b - q.val) ∧
          algebraMap (Polynomial Geom) GenericSeed (p q F c) =
            (algebraMap (Polynomial Geom) GenericSeed D) ^ (a.b - q.val) *
              localCoeff a α q.val c (centered z₀ F)
end
end Seed6981FatBank32000Seed
end
section
namespace Seed6981FatBank32000Seed
noncomputable section
open K1 K1_13 K1_13_4 K1_13_4_2 K1_13_4_2_3 K1_13_4_2_3_2
open Seed6981FatBank32000 (Caps27)
open scoped Polynomial BigOperators
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open K1_13_4_2_3_2 (cleared cleared_apply clearedFactor support_bounds grade_sub centered_admissible map_cleared seedMap grade)
private theorem cleared_degree27 {a : Shape} {α : Geom} {N D : (Polynomial Geom)}
    (hN : N.natDegree ≤ 1) (hD : D.natDegree ≤ 1) {F : PhysicalRow} (hF : Caps27 a F)
    (q : Fin (a.b + 1)) (c : JetCoeff a q.val) :
    (cleared a α N D q F c).natDegree ≤ 28800 + (a.b - q.val) := by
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
    have hU : m none ≤ 28800 :=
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
end Seed6981FatBank32000Seed
end
section
namespace Seed6981FatBank32000Seed
noncomputable section
open K1 K1_13 K1_13_4 K1_13_4_2 K1_13_4_2_3 K1_13_4_2_1 Finset
open Seed6981FatBank32000 (Caps27)
open scoped Polynomial BigOperators
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open K1_13_4_2_3 (clearedTest clearedTest_apply codim_le_test_finrank)
open K1_13_4_2 (codim_inf_le codim_finset_inf_le codim_antitone)
open K1_13_4_2_1 (credit extra grade_sum moment)
def c3_27 : Prop :=
  ∀ (Γ : Finset K) (s : K → (Polynomial K)) (P : PoleData Γ s) (L : ResidueChart P)
    (a : Shape) (α : Geom) (V : Submodule Geom PhysicalRow), Module.Finite Geom V →
    (∀ F ∈ V, Caps27 a F) → P.H.IsRoot α → P.H.derivative.eval α ≠ 0 →
    codimIn V (poleCondition P L a (localPole α)) ≤ poleDebit27 a
private theorem coeff_test_zero_iff27 {a : Shape} {q : ℕ} {α : Geom}
    {F : PhysicalRow} {G : RawRow} {D : (Polynomial Geom)} (hD : D ≠ 0)
    (w : JetCoeff a q → Geom) (p : PhysicalRow →ₗ[Geom] (JetCoeff a q → (Polynomial Geom)))
    (hp : ∀ c, (p F c).natDegree ≤ 28800 + (a.b - q) ∧
      algebraMap (Polynomial Geom) GenericSeed (p F c) =
        (algebraMap (Polynomial Geom) GenericSeed D) ^ (a.b - q) * localCoeff a α q c G) :
    (∀ k : SeedCoeff27 a q, (clearedTest w p F).coeff k.val = 0) ↔ dot a α q w G = 0 := by
  have hdeg : (clearedTest w p F).natDegree ≤ 28800 + (a.b - q) := by
    rw [clearedTest_apply]
    exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun c _ =>
      (Polynomial.natDegree_smul_le _ _).trans (hp c).1
  have hz : (∀ k : SeedCoeff27 a q, (clearedTest w p F).coeff k.val = 0) ↔
      clearedTest w p F = 0 := by
    refine ⟨fun h => Polynomial.ext fun n => ?_, by intro h k; rw [h, Polynomial.coeff_zero]⟩
    rw [Polynomial.coeff_zero]
    by_cases hn : n < 28801 + (a.b - q)
    · exact h ⟨n, hn⟩
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hmap : algebraMap (Polynomial Geom) GenericSeed (clearedTest w p F) =
      (algebraMap (Polynomial Geom) GenericSeed D) ^ (a.b - q) * dot a α q w G := by
    rw [clearedTest_apply, dot, Finset.mul_sum, map_sum]
    apply Finset.sum_congr rfl
    intro c _
    rw [Algebra.smul_def, map_mul, (hp c).2, IsScalarTower.algebraMap_apply Geom (Polynomial Geom) GenericSeed]
    ring
  rw [hz, ← (map_eq_zero_iff _ (IsFractionRing.injective (Polynomial Geom) GenericSeed)), hmap]
  have hne : algebraMap (Polynomial Geom) GenericSeed D ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Geom) GenericSeed)).2 hD
  simp [pow_ne_zero _ hne]
theorem simple_pole27 (h2 : c2_27) : c3_27 := by
  classical
  intro Γ s P L a α V hV hcap hroot hsimple
  obtain ⟨N, D, hD, hNdeg, hDdeg, hnorm⟩ := normalization P L α hroot hsimple
  obtain ⟨w, hw⟩ := K1_13_4_2_3_1.proof a α
  obtain ⟨p, hp⟩ := h2 a α N D hD hNdeg hDdeg
  let E := ∀ q : Fin (a.b + 1), (Test a q.val × SeedCoeff27 a q.val) → Geom
  let f : V →ₗ[Geom] E :=
    LinearMap.pi fun q => LinearMap.pi fun ij =>
      (Polynomial.lcoeff Geom ij.2.val).comp ((clearedTest (w q ij.1) (p q)).comp V.subtype)
  have hker : LinearMap.ker f = (poleCondition P L a (localPole α)).comap V.subtype := by
    ext F
    have h := hp F.val (hcap F.val F.property)
    rw [LinearMap.mem_ker, Submodule.mem_comap]
    simp only [Submodule.subtype_apply, hnorm, hw _ h.1]
    constructor
    · intro hf q i
      apply (coeff_test_zero_iff27 hD (w q i) (p q) (h.2 q)).mp
      intro k
      exact congrFun (congrFun hf q) (i, k)
    · intro hf
      funext q ij
      exact (coeff_test_zero_iff27 hD (w q ij.1) (p q) (h.2 q)).mpr (hf q ij.1) ij.2
  have hdim : Module.finrank Geom E = poleDebit27 a := by
    unfold E poleDebit27
    rw [Module.finrank_pi_fintype]
    simp only [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin]
    exact Fin.sum_univ_eq_sum_range
      (fun q => (a.b + a.j - q) * gradeCount a q * (28801 + (a.b - q))) (a.b + 1)
  exact (codim_le_test_finrank _ _ f hker).trans hdim.le
theorem separable_rank27 (h3 : c3_27) {Γ s} (P : PoleData Γ s) (L : ResidueChart P)
    (a : Shape) (V : Submodule Geom PhysicalRow) [hV : Module.Finite Geom V]
    (hcap : ∀ F ∈ V, Caps27 a F) (hsep : P.H.Separable) :
    codimIn V (poleCondition P L a (liftX P.H)) ≤ P.H.natDegree * poleDebit27 a := by
  classical
  let T : Finset Geom := ⟨P.H.roots, Polynomial.nodup_roots hsep⟩
  have hcard : T.card = P.H.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have hroot (α : Geom) (hα : α ∈ T) : P.H.IsRoot α :=
    (Polynomial.mem_roots P.monic.ne_zero).mp hα
  have hprod : (∏ α ∈ T, localPole α) = liftX P.H := by
    have he : (∏ α ∈ T, (Polynomial.X - Polynomial.C α)) = P.H :=
      ((IsAlgClosed.splits P.H).eq_prod_roots_of_monic P.monic).symm
    change _ = Polynomial.mapRingHom (algebraMap Geom GenericSeed) P.H
    rw [← he, map_prod]
    simp [localPole]
  let W : Geom → Submodule Geom PhysicalRow := fun α => poleCondition P L a (localPole α)
  have hlocal (α : Geom) (hα : α ∈ T) : codimIn V (W α) ≤ poleDebit27 a := by
    apply h3 Γ s P L a α V hV hcap (hroot α hα)
    exact hsep.eval₂_derivative_ne_zero (RingHom.id Geom) (hroot α hα)
  have hsub : T.inf W ≤ poleCondition P L a (liftX P.H) := by
    intro F hF
    have hd (α : Geom) (hα : α ∈ T) :
        (MvPolynomial.C (localPole α) : RawRow) ^ (a.b + a.j) ∣ restore P L F := by
      have hle : T.inf W ≤ W α := Finset.inf_le hα
      exact (mem_poleCondition P L a _ _).mp (hle hF)
    have hcop (α β : Geom) (hne : α ≠ β) :
        IsCoprime ((MvPolynomial.C (localPole α) : RawRow) ^ (a.b + a.j))
          ((MvPolynomial.C (localPole β) : RawRow) ^ (a.b + a.j)) := by
      apply IsCoprime.pow
      apply IsCoprime.map (f := MvPolynomial.C)
      exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub
        (sub_ne_zero.mpr ((FaithfulSMul.algebraMap_injective Geom GenericSeed).ne hne)).isUnit
    have h := Finset.prod_dvd_of_coprime (t := T) (fun α _ β _ hne => hcop α β hne) hd
    rw [Finset.prod_pow, ← map_prod (MvPolynomial.C : Polynomial GenericSeed →+* RawRow), hprod] at h
    exact (mem_poleCondition P L a _ _).mpr h
  have hdim := codim_finset_inf_le V T W (poleDebit27 a) hlocal
  rw [hcard] at hdim
  exact (codim_antitone V hsub).trans hdim
theorem pole_eq27 (b : Bank) : poleDebit27 b.box = 28801 * credit b.box.b + extra b.box.b := by
  have hb : b.box = ⟨b.box.b, 2300, 1150⟩ := by cases b <;> rfl
  have hgrade (q : ℕ) : gradeCount b.box q = gradeCount ⟨b.box.b, 2300, 1150⟩ q :=
    congrArg (fun a => gradeCount a q) hb
  calc
    _ = jetSum b.box.b (fun q _ _ => (2300 + (b.box.b - q)) * (28801 + (b.box.b - q))) := by
      rw [grade_sum, poleDebit27]
      apply sum_congr rfl
      intro q hq
      have hq' := mem_range.mp hq
      have he : b.box.b + b.box.j - q = 2300 + (b.box.b - q) := by
        rw [box_index]
        omega
      rw [hgrade, he]
      ring
    _ = _ := by
      simp only [credit, extra, moment, jetSum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun q _ => sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
      ring
end
end Seed6981FatBank32000Seed
end

end Merged_R6960Seed6981FatBank32000Seed

set_option Elab.async false
namespace Koala6971.TrimBank
open K1 K1_13 K1_13_4 K1_13_4_2 K1_13_4_2_1 K1_13_4_2_3_1
open Koala6971.PolePower (Clearing)
open scoped Polynomial BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12000

theorem layer_physical28800 {Γ s} (b : Bank) (w : I → K) (P : PoleData Γ s) (L : ResidueChart P)
    (W : Window b P.H.natDegree) (u t n : ℕ) (hu : u≤b.box.b+b.box.j)
    (huFull : u+b.box.j ≤ b.box.b)
    (hC : W.seed=24400 ∨ W.seed=28800)
    (cut : P0_9_4_1.cut b+(b.box.b+b.box.j)*P.H.natDegree-W.loss ≤
      t+(b.box.b+b.box.j-u)*P.H.natDegree)
    (enough : n + 262144*((W.seed+1)*b.nodeRank) + P.H.natDegree*LayerCard.cost b.box u W.seed ≤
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
      obtain ⟨v,hv⟩ := Low6969FatBank24000Seed.proof27 b.box α N D hd hn he
      exact ⟨v,fun F m => hv F (by simpa only [Low6969FatBank24000.Caps27,Low6969FatBank24000.seedCap, hc] using (fit F m).1)⟩
    · rw [hc]
      obtain ⟨v,hv⟩ := Seed6981FatBank32000Seed.proof27 b.box α N D hd hn he
      exact ⟨v,fun F m => hv F (by simpa only [Seed6981FatBank32000.Caps27,Seed6981FatBank32000.seedCap, hc] using (fit F m).1)⟩
  have nodeBound (i : I) : codimIn V (contactAt (embed (node i)) (embed (w i))) ≤ (W.seed+1)*b.nodeRank := by
    rcases hC with hc|hc
    · rw [hc]
      exact Low6969FatBank24000Seed.contact_bound27 b _ _ _ hV (fun F m => by simpa only [Low6969FatBank24000.Caps27, Low6969FatBank24000.seedCap,hc] using (fit F m).1)
    · rw [hc]
      exact Seed6981FatBank32000Seed.contact_bound27 b _ _ _ hV (fun F m => by simpa only [Seed6981FatBank32000.Caps27, Seed6981FatBank32000.seedCap,hc] using (fit F m).1)
  refine PoleRanks.rank P L b.box w u W.seed t n _ hu V (fun q => LayerTests b.box (b.box.b+b.box.j-u) q.val (LayerCard.center b.box (b.box.b+b.box.j-u) q.val))
    (fun α => layer_tests b.box α (b.box.b+b.box.j-u) (Nat.sub_le ..) (LayerCard.center b.box _) (LayerCard.center_le b.box _)) clear ?_ nodeBound ?_
  · intro F m
    have h := fit F m
    exact ⟨h.1.1,h.1.2,fun e he => (h.2 e he).trans cut⟩
  · rw [dimV,volume W,LayerCard.debit _ _ _ huFull]
    exact enough
end
end Koala6971.TrimBank
#print axioms Koala6971.TrimBank.layer_physical28800
