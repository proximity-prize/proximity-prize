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

theorem w17 {Γ : Finset K1.K} {s : K1.K → Polynomial K1.K} (B : Bank4Data Γ s)
    (hc : B.cols = jetColumns24000) (hn : layerNeed24000 ≤ B.layerNeed) (hs : B.shift = 22)
    (T : Finset (Ideal GeoJets))
    (hT : ∀ ZP ∈ T, ZP.IsPrime ∧ ZP.height = 2 ∧ IsKeptSurface B ZP) :
    ∃ g : GenJets, g ≠ 0 ∧ g ∈ (⨅ ZP ∈ T, ZP.comap genToGeo) ∧
      linWeight 1 7 0 (shape4 g) ≤ 502 := by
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
  by_contra hno
  push Not at hno
  have hmin : ∀ g ∈ ⨅ i ∈ T, P i, g ≠ 0 → 503 ≤ linWeight 1 7 0 (shape4 g) :=
    fun g hg hg0 => hno g hg0 hg
  have hz (r : ℕ) (hr : 516 ≤ r) : d r = 0 := by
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
  have hbig : layerNeed24000 ≤ 22*S4_24000 + ∑ r ∈ Icc 1 515, d r := by
    let I := Icc 1 B.maxOrder
    refine (hn.trans B.hsum).trans ?_
    rw [← Finset.sum_filter_add_sum_filter_not I (fun r => r ≤ 22)]
    apply Nat.add_le_add
    · have sub : I.filter (fun r => r ≤ 22) ⊆ Icc 1 22 := by
        intro r hr
        exact mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hr).1).1,(mem_filter.mp hr).2⟩
      calc
        _ ≤ ∑ _r ∈ I.filter (fun r => r ≤ 22), S4_24000 := Finset.sum_le_sum fun r hr => by
          have h := (mem_filter.mp hr).1
          rw [← B.hfin r h]
          exact (Submodule.finrank_mono (hsub r h)).trans (le_of_eq jetSubmodule24000_finrank)
        _ ≤ ∑ _r ∈ Icc 1 22, S4_24000 := Finset.sum_le_sum_of_subset sub
        _ = _ := by rw [Finset.sum_const, smul_eq_mul,Nat.card_Icc]
    · let J := I.filter fun r => ¬ r ≤ 22
      rw [← Finset.sum_filter_add_sum_filter_not J (fun r => r ≤ 537)]
      have hzero : ∑ r ∈ J.filter (fun r => ¬ r ≤ 537), B.d r = 0 := by
        refine sum_eq_zero fun r hr => ?_
        simp only [J,mem_filter] at hr
        exact Nat.eq_zero_of_le_zero ((le r hr.1.1 (by omega)).trans (hz _ (by omega)).le)
      rw [hzero,add_zero]
      let f (r : ℕ) := r-22
      have inj : Set.InjOn f ↑(J.filter fun r => r ≤ 537) := by
        intro r hr u hu he
        simp only [J,mem_coe,mem_filter] at hr hu
        unfold f at he
        omega
      refine Finset.sum_le_sum_of_injOn f inj ?_ ?_ (fun _ _ _ => Nat.zero_le _)
      · intro u hu
        obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hu
        simp only [J,mem_coe,mem_filter] at hr
        simp only [mem_coe,mem_Icc,f]; omega
      · intro r hr
        simp only [J,mem_coe,mem_filter] at hr
        exact le r hr.1.1 (by omega)
  have hex : ∃ r ∈ Icc 1 515, 0 < d r := by
    by_contra! h
    rw [Finset.sum_eq_zero (fun r hr => Nat.eq_zero_of_le_zero (h r hr))] at hbig
    exact (by decide : ¬ layerNeed24000 ≤ 22*S4_24000 + 0) hbig
  obtain ⟨r,hr,hrd⟩ := hex
  obtain ⟨y,hy,hy0⟩ : ∃ y ∈ jetSubmodule24000 GenericField ⊓ symPowSubmodule T P hp r, y ≠ 0 := by
    by_contra! h
    have hbot : jetSubmodule24000 GenericField ⊓ symPowSubmodule T P hp r = ⊥ := eq_bot_iff.mpr h
    unfold d dim at hrd
    rw [hbot,finrank_bot] at hrd
    omega
  have hw : ∀ i ∈ T, Wide (P i) := fun i hi => by
    have := hp i hi
    have hm : MemSymbolicPower (P i) 1 y := Ideal.pow_le_pow_right (mem_Icc.mp hr).1 (hy.2 i hi)
    unfold MemSymbolicPower at hm
    rw [pow_one] at hm
    exact wide_of_small (hT i hi).1 (hT i hi).2.1 hy0 (small hy.1)
      ((IsLocalization.AtPrime.to_map_mem_maximal_iff _ (P i) y).mp hm)
  have q : Ratio S4_24000 maxOrder24000 d := fun _ _ h1 h2 => wide_ratio T P hp ht hw h1 h2
  have hl := prefix_le q bd (by decide : 0 < 516) (by decide) (hz 516 le_rfl).le
  change 3 * (∑ r ∈ Icc 1 515, d r) ≤ 515 * (2*S4_24000+0) at hl
  have c : 3 * (22*S4_24000) + 515 * (2*S4_24000+0) < 3 * layerNeed24000 := by decide
  omega

end
end Koala6977.BinaryLayers
