import ProximityPrize.SubmissionLower.Jet4_BinaryW17
import ProximityPrize.SubmissionLower.Jet4_BinaryField

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

namespace Koala6977.BinaryLayers
noncomputable section
open Finset MvPolynomial Module
open K1_13_6 (GenericField GeoJets)
open K1_13_2_2 (JetExp gradeWeight oldWeight)
open Koala6978.Jet4.Subcase2bCore Koala6978.Jet4.Subcase2b
open Koala6978.Jet4.Subcase2bSound Koala6978.Jet4.Subcase2bSound24k
open Koala6978.Jet4.Row4Bank24000 Koala6978.Jet4.Subcase2bCertBase24k
open Koala6978.Jet4.Subcase2bRow4 (Bank4Data IsKeptSurface)

theorem w17_split {Γ : Finset K1.K} {s : K1.K → Polynomial K1.K} (B : Bank4Data Γ s)
    (hc : B.cols = jetColumns24000) (hn : layerNeed24000 ≤ B.layerNeed) (hs : B.shift = 22)
    (T : Finset (Ideal GeoJets))
    (hT : ∀ ZP ∈ T, ZP.IsPrime ∧ ZP.height = 2 ∧ IsKeptSurface B ZP) :
    (∃ g : GenJets, g ≠ 0 ∧ g ∈ (⨅ ZP ∈ T, ZP.comap genToGeo) ∧
      linWeight 1 7 0 (shape4 g) ≤ 450) ∨
      ((∃ g : GenJets, g ≠ 0 ∧ g ∈ (⨅ ZP ∈ T, ZP.comap genToGeo) ∧
        linWeight 1 7 0 (shape4 g) ≤ 502) ∧ ∀ r ∈ Icc 1 B.maxOrder, 596 < r → B.d r = 0) := by
  classical
  let P (ZP : Ideal GeoJets) := ZP.comap genToGeo
  have hp : ∀ i ∈ T, (P i).IsPrime := fun i hi => by
    have := (hT i hi).1
    exact Ideal.comap_isPrime genToGeo i
  have ht : ∀ i ∈ T, (P i).height = 2 := fun i hi =>
    (height_comap_genToGeo_eq (hT i hi).1).trans (hT i hi).2.1
  let d := dim T P hp
  have : Module.Finite GenericField (jetSubmodule24000 GenericField) := jetSubmodule24000_finite
  have bd (r : ℕ) : d r ≤ S4_24000 :=
    (Submodule.finrank_mono inf_le_left).trans (le_of_eq jetSubmodule24000_finrank)
  have hsub (r : ℕ) (hr : r ∈ Icc 1 B.maxOrder) : B.U r ≤ jetSubmodule24000 GenericField := by
    intro y hy
    rw [jetSubmodule24000,mem_restrictSupport_iff]
    intro m hm
    exact jetExponents24000_finite.mem_toFinset.mp (hc ▸ B.hsupp r hr y hy hm : m ∈ jetColumns24000)
  have le (r : ℕ) (hr : r ∈ Icc 1 B.maxOrder) (h : 23 ≤ r) : B.d r ≤ d (r-22) := by
    rw [← B.hfin r hr]
    refine Submodule.finrank_mono (le_inf (hsub r hr) ?_)
    intro x hx i hi
    have hh := (hT i hi).2.2 r (by rw [hs]; exact mem_Icc.mpr ⟨h,(mem_Icc.mp hr).2⟩) x hx (hp i hi)
    rwa [hs] at hh
  apply or_iff_not_imp_left.mpr
  intro hno
  refine ⟨w17 B hc hn hs T hT, ?_⟩
  push Not at hno
  have hmin : ∀ g ∈ ⨅ i ∈ T, P i, g ≠ 0 → 451 ≤ linWeight 1 7 0 (shape4 g) :=
    fun g hg hg0 => hno g hg0 hg
  have hz (r : ℕ) (hr : 575 ≤ r) : d r = 0 := by
    have hb : jetSubmodule24000 GenericField ⊓ symPowSubmodule T P hp r = ⊥ := by
      refine eq_bot_iff.mpr fun f hf => ?_
      rw [Submodule.mem_bot]
      by_contra hf0
      have hW := r7_symbolic_power_weight_bound_K1p T P hp (fun i hi => (ht i hi).le)
        (r := r) hmin hf0 hf.2
      have hfb := small hf.1
      have hfj' : (shape4 f).j ≤ 13920 := by
        simp only [shape4, MvPolynomial.weightedTotalDegree]
        refine Finset.sup_le fun u hu => ?_
        have h1 := ((MvPolynomial.mem_restrictSupport_iff GenericField).mp hf.1 hu).2.1
        have hwo : u.weight oldWeight = Finsupp.weight (fun i : Fin 4 => i.val) u := by
          rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp),
            Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_four, Fin.sum_univ_four]; simp [oldWeight]
        exact hwo ▸ h1
      unfold linWeight at hW
      omega
    unfold d dim
    rw [hb,finrank_bot]
  intro r hr h
  exact Nat.eq_zero_of_le_zero ((le r hr (by omega)).trans (hz _ (by omega)).le)

end
end Koala6977.BinaryLayers
