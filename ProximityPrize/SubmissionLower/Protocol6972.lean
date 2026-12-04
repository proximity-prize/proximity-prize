import ProximityPrize.SubmissionLower.Pack_K1_14_3_2_7Proof

set_option Elab.async false
set_option maxRecDepth 24000
set_option linter.constructorNameAsVariable false
/-! The first agreement cell for 69.72 bits (`A = 179,711`, `radius = 411 / 1307`).
The scalar-to-vector projection uses the public finite-row projection theorems. -/

namespace Koala6972.Protocol

open Code CoreDefinitions LinearCode ToyProblem FrobeniusLocator ProximityPrize.Benchmark
open Sol1.OneCount Sol1.FiniteRowProjection
open scoped NNReal

noncomputable section

abbrev A : ℕ := 179711
abbrev I := P1.I
abbrev K := P1.K
abbrev Words := P1.Words
def queryRadius : ℝ≥0 := claimedRadius 411 1307
def radius : ℝ := queryRadius
abbrev countBudget : ℕ := 274980728111395087
abbrev listCap : ℕ := 62935707218182
abbrev mcaCap : ℕ := 274917792404176905

theorem threshold {s : ℕ} (h : (Fintype.card I : ℝ) * (1 - radius) ≤ s) : A ≤ s := by
  rw [IRSProfile.card_index] at h
  have strict : (179710 : ℝ) < 262144 * (1 - radius) := by
    norm_num [radius, queryRadius, claimedRadius]
  exact (show 179710 < s by exact_mod_cast strict.trans_le h)

theorem first_cell : ⌊queryRadius * 262144⌋₊ = 82433 := by
  rw [Nat.floor_eq_iff zero_le]
  norm_num [queryRadius, claimedRadius]
  rw [le_div_iff₀ (by positivity)]
  norm_num

theorem cell_denominator_minimal {p q : ℕ} (hq : 0 < q)
    (lo : 82433 * q ≤ p * 262144) (hi : p * 262144 < 82434 * q) : 830 ≤ q := by
  have a : 211 * q < 671 * p := by omega
  have b : 159 * p < 50 * q := by omega
  have u := Nat.mul_le_mul_left 159 (Nat.succ_le_of_lt a)
  have v := Nat.mul_le_mul_left 671 (Nat.succ_le_of_lt b)
  omega

theorem denominator_minimal {p q : ℕ} (hq : 0 < q)
    (lo : 361 * q < 1148 * p) (hi : p * 262144 < 82434 * q) : 1307 ≤ q := by
  have b : 159 * p < 50 * q := by omega
  have u := Nat.mul_le_mul_left 159 (Nat.succ_le_of_lt lo)
  have v := Nat.mul_le_mul_left 1148 (Nat.succ_le_of_lt b)
  omega

private theorem of_cross_power {x : ℝ≥0} {a d : ℕ} (hd : 0 < d)
    (h : x ^ d * 2 ^ a ≤ 1) : x ≤ (2 : ℝ≥0) ^ (-(a : ℝ) / d) := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  apply (NNReal.rpow_le_rpow_iff hd').mp
  rw [← NNReal.rpow_mul, div_mul_cancel₀ _ hd'.ne', NNReal.rpow_natCast,
    NNReal.rpow_neg, NNReal.rpow_natCast, ← one_div]
  exact (le_div_iff₀ (by positivity)).mpr h

theorem query_score : (1 - queryRadius) ^ IRSProfile.repetitions ≤ claimedError 6972 := by
  let x : ℝ≥0 := (1 - queryRadius) ^ 128
  have small : queryRadius ≤ 1 := by
    unfold queryRadius claimedRadius
    exact (div_le_one (by positivity)).mpr (by norm_num)
  have diff : 1 - queryRadius = (896 : ℝ≥0) / 1307 := by
    apply NNReal.coe_injective
    rw [NNReal.coe_sub small]
    norm_num [queryRadius, claimedRadius]
  have upper : x * 2 ^ 69 ≤ (607080 : ℝ≥0) / 1000000 := by
    dsimp only [x]
    rw [diff, div_pow, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast (show (896 : ℕ)^128 * 2^69 * 1000000 ≤ 607080 * 1307^128 by decide +kernel)
  change x ≤ (2 : ℝ≥0) ^ (-((6972 : ℝ)/100))
  rw [← neg_div]
  apply of_cross_power (a := 6972) (d := 100) (by decide)
  calc
    x^100 * 2^6972 = (x*2^69)^100 * 2^72 := by
      rw [mul_pow, mul_assoc, ← pow_mul (2 : ℝ≥0), ← pow_add]
    _ ≤ ((607080 : ℝ≥0)/1000000)^100 * 2^72 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left' upper _) (by positivity)
    _ ≤ 1 := by
      rw [div_pow, div_mul_eq_mul_div, div_le_one (by positivity)]
      exact_mod_cast (show (607080 : ℕ)^100 * 2^72 ≤ 1000000^100 by decide +kernel)

private theorem close_agreement_ge (f w : I → A16) (hd : (δᵣ(w,f) : ℝ) ≤ radius) :
    A ≤ agreementCard f w := by
  classical
  have hpos : 0 < Fintype.card I := by rw [IRSProfile.card_index]; decide
  have hposR : (0 : ℝ) < Fintype.card I := by exact_mod_cast hpos
  have hradius : radius = 1 - ((Fintype.card I : ℝ) * (1 - radius)) / Fintype.card I := by
    rw [mul_comm, mul_div_cancel_right₀ _ hposR.ne']
    ring
  have hagree := (Code.relHammingDist_le_one_sub_div_iff hpos).mp
    (show (δᵣ(w,f) : ℝ) ≤ 1 - ((Fintype.card I : ℝ) * (1 - radius)) / Fintype.card I by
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

/-- The cap counts every slope carrying some genuine marked decoder at agreement 179711. -/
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
the field-error budget, suffice for the exact 6972-centibit benchmark. -/
theorem claim_of_list_and_marks {lCap mCap : ℕ}
    (budget : mCap + lCap ≤ countBudget)
    (hList : CJ0.ScalarList A lCap) (hMarks : MarkBound mCap) :
    ProtocolClaim 6972 411 1307 := by
  have scalarRoom : mCap + 1 ≤ Fintype.card K := by
    rw [Sol1.C64.native_field_card]
    have h : mCap ≤ countBudget := by omega
    exact (Nat.add_le_add_right h 1).trans (by decide +kernel)
  have listRoom : (lCap + 1)^2 ≤ Fintype.card K := by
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
    (markProof : MarkBound mcaCap) : ProtocolClaim 6972 411 1307 :=
  claim_of_list_and_marks (by decide +kernel) listProof markProof

#print axioms claim_of_list_and_marks
#print axioms claim_of_frontier_caps

end
end Koala6972.Protocol
