import ProximityPrize.SubmissionLower.Layer6971PoleDebit
import ProximityPrize.SubmissionLower.Layer6971PoleIndexTests
import ProximityPrize.SubmissionLower.Layer6971PoleLayerTests

set_option Elab.async false
namespace Koala6971.PoleRanks
open Koala6971.PolePower
noncomputable section
open K1 K1_13 K1_13_4 K1_13_4_2 K1_13_4_2_3
open K1_13_4_2_3_1 (SmallerTests reduced_tests)
open scoped Polynomial BigOperators
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
def Good (a : Shape) (u : ℕ) (tests : ∀ q : Fin (a.b+1), Type) : Prop :=
  ∀ α : Geom, ∃ w : ∀ q : Fin (a.b+1), tests q → JetCoeff a q.val → Geom,
    ∀ G : RawRow, (∀ e ∈ G.support, admissible a e) →
      (∀ (q : Fin (a.b+1)) (i : tests q), dot a α q.val (w q i) G = 0) →
      (MvPolynomial.C (localPole α) : RawRow)^(a.b+a.j-u) ∣ canonical (localPole α) G
def testDebit (a : Shape) (C : ℕ) (tests : ∀ q : Fin (a.b+1), Type)
    [∀ q, Fintype (tests q)] : ℕ := ∑ q, Fintype.card (tests q) * (C+1+(a.b-q.val))

theorem index_good (a : Shape) (u : ℕ) :
    Good a u (fun q => K1_13_4_2_3_1.IndexedTests a u q.val) :=
  fun α => K1_13_4_2_3_1.indexed_tests a α u

theorem layer_good (a : Shape) (u : ℕ) (cut : ℕ → ℕ) (hc : ∀ q, cut q ≤ q) :
    Good a u (fun q => K1_13_4_2_3_1.LayerTests a (a.b+a.j-u) q.val (cut q.val)) :=
  fun α => K1_13_4_2_3_1.layer_tests a α (a.b+a.j-u) (Nat.sub_le _ _) cut hc

private theorem coeff_test_zero_iff27 {a : Shape} {q C : ℕ} {α : Geom}
    {F : PhysicalRow} {G : RawRow} {D : (Polynomial Geom)} (hD : D ≠ 0)
    (w : JetCoeff a q → Geom) (p : PhysicalRow →ₗ[Geom] (JetCoeff a q → (Polynomial Geom)))
    (hp : ∀ c, (p F c).natDegree ≤ C + (a.b - q) ∧
      algebraMap (Polynomial Geom) GenericSeed (p F c) =
        (algebraMap (Polynomial Geom) GenericSeed D) ^ (a.b - q) * localCoeff a α q c G) :
    (∀ k : Fin (C+1+(a.b-q)), (clearedTest w p F).coeff k.val = 0) ↔ dot a α q w G = 0 := by
  have hdeg : (clearedTest w p F).natDegree ≤ C + (a.b - q) := by
    rw [clearedTest_apply]
    exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun c _ =>
      (Polynomial.natDegree_smul_le _ _).trans (hp c).1
  have hz : (∀ k : Fin (C+1+(a.b-q)), (clearedTest w p F).coeff k.val = 0) ↔
      clearedTest w p F = 0 := by
    refine ⟨fun h => Polynomial.ext fun n => ?_, by intro h k; rw [h, Polynomial.coeff_zero]⟩
    rw [Polynomial.coeff_zero]
    by_cases hn : n < (C+1) + (a.b - q)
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

private theorem simple_bound {Γ s} (P : PoleData Γ s) (L : ResidueChart P) (a : Shape)
    (u C : ℕ) (V : Submodule Geom PhysicalRow) [Module.Finite Geom V]
    (tests : ∀ q : Fin (a.b+1), Type) [∀ q, Fintype (tests q)]
    (test : Good a u tests) (clear : Clearing a C V) (α : Geom) (hr : P.H.IsRoot α)
    (hs : P.H.derivative.eval α ≠ 0) :
    codimIn V (poleCondition P L (shorter a u) (localPole α)) ≤ testDebit a C tests := by
  classical
  obtain ⟨N,D,hD,hn,hd,hnorm⟩ := normalization P L α hr hs
  obtain ⟨w,hw⟩ := test α
  obtain ⟨p,hp⟩ := clear α N D hD hn hd
  let W := poleCondition P L (shorter a u) (localPole α)
  let E := ∀ q : Fin (a.b+1), (tests q × Fin (C+1+(a.b-q.val))) → Geom
  let f : V →ₗ[Geom] E := LinearMap.pi fun q => LinearMap.pi fun ix =>
    (Polynomial.lcoeff Geom ix.2.val).comp ((clearedTest (w q ix.1) (p q)).comp V.subtype)
  have hker : LinearMap.ker f ≤ W.comap V.subtype := by
    intro F hf
    obtain ⟨hc, hrow⟩ := hp F.val F.property
    change F.val ∈ poleCondition P L (shorter a u) (localPole α)
    apply (hnorm _ _).2
    change (MvPolynomial.C (localPole α) : RawRow)^(a.b+a.j-u) ∣ _
    apply hw _ hc
    intro q ix
    apply (coeff_test_zero_iff27 hD (w q ix) (p q) (hrow q)).mp
    intro k
    exact congrFun (congrFun (LinearMap.mem_ker.mp hf) q) (ix,k)
  have he := (V.equivSubtypeMap (W.comap V.subtype)).finrank_eq
  rw [Submodule.map_comap_subtype] at he
  have ht : Module.finrank Geom (LinearMap.ker f) ≤ Module.finrank Geom (W.comap V.subtype) :=
    Cardinal.toNat_le_toNat (Submodule.rank_mono hker)
      ((Submodule.rank_le (W.comap V.subtype)).trans_lt (Module.rank_lt_aleph0 Geom ↥V))
  have h := LinearMap.finrank_range_add_finrank_ker (K := Geom) (V := ↥V) (V₂ := E) f
  have hrange := Submodule.finrank_le (LinearMap.range f)
  have hdim : Module.finrank Geom E = testDebit a C tests := by
    unfold E testDebit
    rw [Module.finrank_pi_fintype]
    simp only [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin]
  change codimIn V W ≤ _
  unfold codimIn
  omega

theorem separable_bound {Γ s} (P : PoleData Γ s) (L : ResidueChart P) (a : Shape)
    (u C : ℕ) (V : Submodule Geom PhysicalRow) [hV : Module.Finite Geom V]
    (tests : ∀ q : Fin (a.b+1), Type) [∀ q, Fintype (tests q)]
    (test : Good a u tests) (clear : Clearing a C V) (hsep : P.H.Separable) :
    codimIn V (poleCondition P L (shorter a u) (liftX P.H)) ≤ P.H.natDegree * testDebit a C tests := by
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
  let W : Geom → Submodule Geom PhysicalRow := fun α => poleCondition P L (shorter a u) (localPole α)
  have hlocal (α : Geom) (hα : α ∈ T) : codimIn V (W α) ≤ testDebit a C tests := by
    apply simple_bound P L a u C V tests test clear α (hroot α hα)
    exact hsep.eval₂_derivative_ne_zero (RingHom.id Geom) (hroot α hα)
  have hsub : T.inf W ≤ poleCondition P L (shorter a u) (liftX P.H) := by
    intro F hF
    have hd (α : Geom) (hα : α ∈ T) :
        (MvPolynomial.C (localPole α) : RawRow) ^ (((shorter a u).b + (shorter a u).j)) ∣ restore P L F := by
      have hle : T.inf W ≤ W α := Finset.inf_le hα
      exact (mem_poleCondition P L (shorter a u) _ _).mp (hle hF)
    have hcop (α β : Geom) (hne : α ≠ β) :
        IsCoprime ((MvPolynomial.C (localPole α) : RawRow) ^ (((shorter a u).b + (shorter a u).j)))
          ((MvPolynomial.C (localPole β) : RawRow) ^ (((shorter a u).b + (shorter a u).j))) := by
      apply IsCoprime.pow
      apply IsCoprime.map (f := MvPolynomial.C)
      exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub
        (sub_ne_zero.mpr ((FaithfulSMul.algebraMap_injective Geom GenericSeed).ne hne)).isUnit
    have h := Finset.prod_dvd_of_coprime (t := T) (fun α _ β _ hne => hcop α β hne) hd
    rw [Finset.prod_pow, ← map_prod (MvPolynomial.C : Polynomial GenericSeed →+* RawRow), hprod] at h
    exact (mem_poleCondition P L (shorter a u) _ _).mpr h
  have hdim := codim_finset_inf_le V T W (testDebit a C tests) hlocal
  rw [hcard] at hdim
  exact (codim_antitone V hsub).trans hdim
end
end Koala6971.PoleRanks
#print axioms Koala6971.PoleRanks.separable_bound
