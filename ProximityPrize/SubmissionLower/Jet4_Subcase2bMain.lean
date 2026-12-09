import ProximityPrize.SubmissionLower.Jet4_Subcase2bAncillary
import ProximityPrize.SubmissionLower.Jet4_Subcase2bPool24k

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 25000

/-!
# Final `h ≤ 2350` Descent Assembly for Operation Mog-6976 (`Jet4_Subcase2bMain`)

Combines:
1. `Jet4_Subcase2bAncillary.ancillary_bound_76` (`Γ_anc.card ≤ 1,238,000,000,000,000` + `T1, T2, V` preconditions),
2. `Jet4_Subcase2bPool24k.subcase2b_global_pool_bound_24k_caseA` (`T1 = [] → ≤ 273,560,000,000,000,000`),
3. `Jet4_Subcase2bPool24k.subcase2b_global_pool_bound_24k_caseB` (`T1 ≠ [] → ≤ 273,560,000,000,000,000`),
into the final low-height bound:
- **`jet4_descent_bound_2350 : Γ.card ≤ 274,798,000,000,000,000`**!
-/

namespace Koala6978.Jet4.Subcase2bMain

noncomputable section

open Finset
open K1 (I K node)
open Koala6978.Jet4.Descent (Messages6977)
open Koala6978.Jet4.Row4Bank24000_6976 (agreement6976 bankDegree6976_2350)
open Koala6978.Jet4.Subcase2bCertBase (CAP_UNIT)
open Koala6978.Jet4.Subcase2bAncillary (ancillary_bound_76)
open Koala6978.Jet4.Subcase2bPool24k (subcase2b_global_pool_bound_24k_caseA
  subcase2b_global_pool_bound_24k_caseB)
open scoped BigOperators

theorem jet4_descent_bound_2350
    {w : I → K} {Γ : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w Γ s)
    (hhits : ∀ γ ∈ Γ, ∃ H : Finset I, agreement6976 ≤ H.card ∧ ∀ j ∈ H, (s γ).eval (node j) = w j)
    (hdeg : ∀ γ ∈ Γ, (s γ).natDegree ≤ bankDegree6976_2350)
    (E : Low6969Fat.FatEquations)
    (hE : ∀ γ ∈ Γ, K1_13.atJet E.common (K1_13.extend (s γ)) = 0 ∨
      K1_13.OrderAt E.residual (K1_13.extend (s γ)) 18873) :
    Γ.card ≤ 274798000000000000 := by
  classical
  obtain ⟨Γ_anc, T1, Γ₁, T2, Γ₂, V, hAnc_card, hcov,
    hT1_irred, hT1_pw, hT1_pers, hT1_ub,
    hgood, hcard2, hT1_not_T2, hdisj2, hbad2_pers_on,
    hV_jet, hV_T1, hV_T2, hlayers_mixed⟩ :=
    ancillary_bound_76 hm hhits hdeg E hE
  have hpool : (T1.map fun F => (Γ₁ F).card).sum + (∑ ZP ∈ T2, (Γ₂ ZP).card) ≤ 27356 * CAP_UNIT := by
    by_cases hT1_e : T1 = []
    · subst hT1_e
      simp only [List.map_nil, List.sum_nil, zero_add]
      have hlayers_T2 : Koala6978.Jet4.Subcase2bSound24k_V4.NEED_SHIFT1_6976 ≤
          ∑ r ∈ Finset.Icc 1 (Koala6978.Jet4.Row4Bank24000.maxOrder24000 - 1),
            Module.finrank K1_13_6.GenericField
              ↥(Koala6978.Jet4.Subcase2bSound24k.jetSubmodule24000 K1_13_6.GenericField ⊓
                Koala6978.Jet4.Subcase2bSound.symPowSubmodule T2
                  (fun ZP => ZP.comap Koala6978.Jet4.Subcase2b.genToGeo)
                  (fun ZP hZP => by
                    have := (hgood ZP hZP).hZ_prime
                    exact Ideal.comap_isPrime Koala6978.Jet4.Subcase2b.genToGeo ZP) r) := by
        refine hlayers_mixed.trans (Finset.sum_le_sum fun r hr => ?_)
        have : Module.Finite K1_13_6.GenericField
            (Koala6978.Jet4.Subcase2bSound24k.jetSubmodule24000 K1_13_6.GenericField) :=
          Koala6978.Jet4.Subcase2bSound24k.jetSubmodule24000_finite
        exact Submodule.finrank_mono (le_inf (hV_jet r hr) (hV_T2 r hr))
      exact subcase2b_global_pool_bound_24k_caseA hm E hE T2 Γ₂ hgood hcard2 hdisj2 hbad2_pers_on hlayers_T2
    · exact subcase2b_global_pool_bound_24k_caseB hm E hE T1 Γ₁ hT1_e hT1_irred hT1_pw hT1_pers
        hT1_ub T2 Γ₂ hgood hcard2 hT1_not_T2 hdisj2 hbad2_pers_on V hV_jet hV_T1 hV_T2 hlayers_mixed
  have hT1_union : (T1.toFinset.biUnion Γ₁).card ≤ (T1.map fun F => (Γ₁ F).card).sum := by
    have hnd : T1.Nodup := hT1_pw.imp (by intro a b h he; subst he; exact h (Associated.refl a))
    calc (T1.toFinset.biUnion Γ₁).card
        ≤ ∑ F ∈ T1.toFinset, (Γ₁ F).card := Finset.card_biUnion_le
      _ = (T1.map fun F => (Γ₁ F).card).sum := by
          clear hcov hpool hT1_irred hT1_pw hT1_pers hT1_ub hgood hcard2 hT1_not_T2 hdisj2 hbad2_pers_on
            hV_jet hV_T1 hV_T2 hlayers_mixed hAnc_card
          induction T1 with
          | nil => simp
          | cons a t ih =>
            rcases List.nodup_cons.mp hnd with ⟨ha, ht⟩
            rw [List.toFinset_cons, Finset.sum_insert (by simpa using ha), List.map_cons, List.sum_cons, ih ht]
  have hT2_union : (T2.biUnion Γ₂).card ≤ ∑ ZP ∈ T2, (Γ₂ ZP).card := Finset.card_biUnion_le
  have htot : Γ.card ≤ Γ_anc.card + (T1.toFinset.biUnion Γ₁).card + (T2.biUnion Γ₂).card := by
    calc Γ.card ≤ (Γ_anc ∪ T1.toFinset.biUnion Γ₁ ∪ T2.biUnion Γ₂).card := Finset.card_le_card hcov
      _ ≤ (Γ_anc ∪ T1.toFinset.biUnion Γ₁).card + (T2.biUnion Γ₂).card := Finset.card_union_le _ _
      _ ≤ Γ_anc.card + (T1.toFinset.biUnion Γ₁).card + (T2.biUnion Γ₂).card :=
          Nat.add_le_add_right (Finset.card_union_le _ _) _
  have hcap_eq : 27356 * CAP_UNIT = 273560000000000000 := by unfold CAP_UNIT; norm_num
  omega

end
end Koala6978.Jet4.Subcase2bMain
