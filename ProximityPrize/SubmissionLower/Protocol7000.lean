import ProximityPrize.SubmissionLower.Pack_K1_14_3_2_7Proof

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 24000
set_option linter.constructorNameAsVariable false

/-! The first agreement cell for 70.63 bits (`A = 178,827`, `radius = 745 / 2344`).
The scalar-to-vector projection uses the public finite-row projection theorems. -/

namespace Koala7000.Protocol

open Code CoreDefinitions LinearCode ToyProblem FrobeniusLocator ProximityPrize.Benchmark
open Sol1.OneCount Sol1.FiniteRowProjection
open scoped NNReal

noncomputable section

abbrev A : ℕ := 178827
abbrev I := P1.I
abbrev K := P1.K
abbrev Words := P1.Words
def queryRadius : ℝ≥0 := claimedRadius 745 2344
def radius : ℝ := queryRadius
abbrev countBudget : ℕ := 274980728111395087
abbrev listCap : ℕ := 3817850891730554
abbrev mcaCap : ℕ := 271162877219664533

theorem threshold {s : ℕ} (h : (Fintype.card I : ℝ) * (1 - radius) ≤ s) : A ≤ s := by
  rw [IRSProfile.card_index] at h
  have strict : (178826 : ℝ) < 262144 * (1 - radius) := by
    norm_num [radius, queryRadius, claimedRadius]
  exact (show 178826 < s by exact_mod_cast strict.trans_le h)

theorem first_cell : ⌊queryRadius * 262144⌋₊ = 83317 := by
  rw [Nat.floor_eq_iff zero_le]
  norm_num [queryRadius, claimedRadius]
  rw [le_div_iff₀ (by positivity)]
  norm_num

private theorem of_cross_power {x : ℝ≥0} {a d : ℕ} (hd : 0 < d)
    (h : x ^ d * 2 ^ a ≤ 1) : x ≤ (2 : ℝ≥0) ^ (-(a : ℝ) / d) := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  apply (NNReal.rpow_le_rpow_iff hd').mp
  rw [← NNReal.rpow_mul, div_mul_cancel₀ _ hd'.ne', NNReal.rpow_natCast,
    NNReal.rpow_neg, NNReal.rpow_natCast, ← one_div]
  exact (le_div_iff₀ (by positivity)).mpr h

theorem query_score : (1 - queryRadius) ^ IRSProfile.repetitions ≤ claimedError 7063 := by
  let x : ℝ≥0 := (1 - queryRadius) ^ 128
  have small : queryRadius ≤ 1 := by
    unfold queryRadius claimedRadius
    exact (div_le_one (by positivity)).mpr (by norm_num)
  have diff : 1 - queryRadius = (1599 : ℝ≥0) / 2344 := by
    apply NNReal.coe_injective
    rw [NNReal.coe_sub small]
    norm_num [queryRadius, claimedRadius]
  let coupon : ℕ := (1599 ^ 128 * 2 ^ 70 * 1000000000000 + 2344 ^ 128 - 1) / 2344 ^ 128
  have h1 : x * 2 ^ 70 ≤ (coupon : ℝ≥0) / 1000000000000 := by
    dsimp only [x]
    rw [diff, div_pow, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast (show 1599 ^ 128 * 2 ^ 70 * 1000000000000 ≤ coupon * 2344 ^ 128 by
      dsimp only [coupon]; omega)
  have h2 : ((coupon : ℝ≥0) / 1000000000000) ^ 100 * 2 ^ 63 ≤ 1 := by
    rw [div_pow, div_mul_eq_mul_div, div_le_one (by positivity)]
    exact_mod_cast (show coupon ^ 100 * 2 ^ 63 ≤ 1000000000000 ^ 100 by decide +kernel)
  have h100 : (x * 2 ^ 70) ^ 100 * 2 ^ 63 ≤ 1 :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left' h1 100) (by positivity)).trans h2
  have hfrac : x * 2 ^ 70 ≤ (2 : ℝ≥0) ^ (-(63 : ℝ) / 100) := of_cross_power (by decide) h100
  have hmul : x ≤ (2 : ℝ≥0) ^ (-(63 : ℝ) / 100) * (2 : ℝ≥0) ^ (-((70 : ℕ) : ℝ)) := by
    rw [NNReal.rpow_neg, NNReal.rpow_natCast, ← div_eq_mul_inv]
    exact (le_div_iff₀ (by positivity)).mpr hfrac
  change x ≤ (2 : ℝ≥0) ^ (-((7063 : ℝ) / 100))
  refine hmul.trans_eq ?_
  rw [← NNReal.rpow_add (by norm_num)]
  congr 1
  norm_num

private theorem close_agreement_ge (f w : I → A16) (hd : (δᵣ(w, f) : ℝ) ≤ radius) :
    A ≤ agreementCard f w := by
  classical
  have hpos : 0 < Fintype.card I := by rw [IRSProfile.card_index]; decide
  have hposR : (0 : ℝ) < Fintype.card I := by exact_mod_cast hpos
  have hradius : radius = 1 - ((Fintype.card I : ℝ) * (1 - radius)) / Fintype.card I := by
    rw [mul_comm, mul_div_cancel_right₀ _ hposR.ne']
    ring
  have hagree := (Code.relHammingDist_le_one_sub_div_iff hpos).mp
    (show (δᵣ(w, f) : ℝ) ≤ 1 - ((Fintype.card I : ℝ) * (1 - radius)) / Fintype.card I by
      rwa [← hradius])
  have hcard : Code.agree f w ≤ agreementCard f w := by
    unfold Code.agree agreementCard
    apply Finset.card_le_card
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi
  exact (threshold hagree).trans hcard

def nativeBadSlopes (U : Sol1.C64.NativePair) : Finset K := by
  classical
  exact Finset.univ.filter fun γ => IsMCA (AffineLineGenerator K) IRSProfile.code γ U radius

theorem bad_mark {u : Words} {γ : K}
    (hγ : IsMCA (AffineLineGenerator K) IRSProfile.baseCode γ u radius) :
    Nonempty (P1.BadMarkAt A u γ) := by
  let : NeZero P1.k := ⟨by decide⟩
  obtain ⟨S, hS, ⟨P, hP, he⟩, hn⟩ :=
    Principal.isMCA_implies_badSlope P1.node u P1.k A radius (fun _ h => threshold h) γ hγ
  exact ⟨⟨S, P, hS, hP, he, hn⟩⟩

/-- The cap counts every slope carrying some genuine marked decoder at agreement 178827. -/
def MarkBound (cap : ℕ) : Prop :=
  ∀ (u : Words) (Γ : Finset K), (∀ γ ∈ Γ, Nonempty (P1.BadMarkAt A u γ)) → Γ.card ≤ cap

private theorem native_cap {cap : ℕ} (room : cap + 1 ≤ Fintype.card K)
    (bound : MarkBound cap) (U : Sol1.C64.NativePair) : (nativeBadSlopes U).card ≤ cap := by
  classical
  apply Sol1.C64.restricted_interleaved_card_le IRSProfile.baseCode (⊤ : ModuleCode I K K)
    radius cap room (fun u _ Γ hΓ => bound u Γ (fun γ hγ => bad_mark (hΓ γ hγ)))
    U (by simp) (nativeBadSlopes U)
  intro γ hγ
  change γ ∈ Finset.univ.filter (fun z => IsMCA (AffineLineGenerator K) IRSProfile.code z U radius) at hγ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hγ
  rw [Sol1.C64.native_code_eq] at hγ
  exact hγ

private theorem mca_bound {cap : ℕ} (room : cap + 1 ≤ Fintype.card K)
    (bound : MarkBound cap) :
    mcaError (AffineLineGenerator K) IRSProfile.code radius ≤
      (cap : ENNReal) / (Fintype.card K : ENNReal) := by
  classical
  refine iSup_le fun U => ?_
  rw [SampleableType.prEvent_uniformSample_eq_ofReal]
  change ENNReal.ofReal (((nativeBadSlopes U).card : ℝ) / Fintype.card K) ≤ _
  calc
    _ ≤ ENNReal.ofReal ((cap : ℝ) / Fintype.card K) := by
      apply ENNReal.ofReal_le_ofReal
      exact div_le_div_of_nonneg_right (by exact_mod_cast native_cap room bound U) (by positivity)
    _ = _ := by
      rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]

/-- A scalar list bound and scalar bad-mark count, in any integer allocation of
the field-error budget, suffice for the exact 7063-centibit benchmark (`745 / 2344`). -/
theorem claim_of_list_and_marks {lCap mCap : ℕ}
    (budget : mCap + lCap ≤ countBudget)
    (hList : CJ0.ScalarList A lCap) (hMarks : MarkBound mCap) :
    ProtocolClaim 7063 745 2344 := by
  have scalarRoom : mCap + 1 ≤ Fintype.card K := by
    rw [Sol1.C64.native_field_card]
    have h : mCap ≤ countBudget := by omega
    exact (Nat.add_le_add_right h 1).trans (by decide +kernel)
  have listRoom : (lCap + 1) ^ 2 ≤ Fintype.card K := by
    rw [Sol1.C64.native_field_card]
    have h : lCap ≤ countBudget := by omega
    exact (pow_le_pow_left' (Nat.add_le_add_right h 1) 2).trans (by decide +kernel)
  have fieldBudget : (mCap + lCap) * 2 ^ 128 ≤ Fintype.card K := by
    rw [Sol1.C64.native_field_card]
    exact (Nat.mul_le_mul_right _ budget).trans (by decide +kernel)
  have hNat := ENat.toNat_le_of_le_natCast (CJ0.squared_lambda_le hList listRoom radius close_agreement_ge)
  have hL : ((Code.Lambda (squaredCode : Set (I → A16)) radius).toNat : ENNReal) /
      (Fintype.card K : ENNReal) ≤ (lCap : ENNReal) / Fintype.card K :=
    ENNReal.div_le_div_right (by exact_mod_cast hNat) _
  have hreal : ((mCap + lCap : ℕ) : ℝ) / Fintype.card K ≤ (1 : ℝ) / 2 ^ 128 := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    norm_num only [one_mul]
    exact_mod_cast fieldBudget
  have hENN : ((mCap + lCap : ℕ) : ENNReal) / Fintype.card K ≤ (1 : ENNReal) / 2 ^ 128 := by
    have h := ENNReal.ofReal_le_ofReal hreal
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast,
      ENNReal.ofReal_natCast, ENNReal.ofReal_div_of_pos (by positivity)] at h
    simpa using h
  refine ⟨?_, ?_, query_score⟩
  · constructor <;> norm_num [claimedRadius, IRSProfile.minRelativeDistance]
  · change ToyProblem.certifiedGammaError IRSProfile.code queryRadius ≤ reductionTarget
    rw [← ENNReal.coe_le_coe, ToyProblem.coe_certifiedGammaError]
    calc
      _ ≤ (mCap : ENNReal) / Fintype.card K + (lCap : ENNReal) / Fintype.card K :=
        add_le_add (mca_bound scalarRoom hMarks) hL
      _ = ((mCap + lCap : ℕ) : ENNReal) / Fintype.card K := by
        rw [← ENNReal.add_div, Nat.cast_add]
      _ ≤ (1 : ENNReal) / 2 ^ 128 := hENN
      _ = (reductionTarget : ENNReal) := by norm_num [reductionTarget, ProximityGap.prizeThreshold]

theorem claim_of_frontier_caps (listProof : CJ0.ScalarList A listCap)
    (markProof : MarkBound mcaCap) : ProtocolClaim 7063 745 2344 :=
  claim_of_list_and_marks (by decide +kernel) listProof markProof

end
end Koala7000.Protocol

#print axioms Koala7000.Protocol.claim_of_frontier_caps
