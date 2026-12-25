import ProximityPrize.SubmissionLower.Arc178
import ProximityPrize.SubmissionLower.Arc200
import ProximityPrize.SubmissionLower.Arc201
import ProximityPrize.SubmissionLower.Arc202
import ProximityPrize.SubmissionLower.Arc203
import ProximityPrize.SubmissionLower.Arc204
import ProximityPrize.SubmissionLower.Arc205
import ProximityPrize.SubmissionLower.Arc206
import ProximityPrize.SubmissionLower.Arc207
import ProximityPrize.SubmissionLower.Arc208
import ProximityPrize.SubmissionLower.Arc209
import ProximityPrize.SubmissionLower.Arc210
import ProximityPrize.SubmissionLower.Arc211
import ProximityPrize.SubmissionLower.Arc212
import ProximityPrize.SubmissionLower.Arc213
import ProximityPrize.SubmissionLower.Arc214
import ProximityPrize.SubmissionLower.Arc215
import ProximityPrize.SubmissionLower.Arc216
import ProximityPrize.SubmissionLower.Arc217
import ProximityPrize.SubmissionLower.Arc218
import ProximityPrize.SubmissionLower.Arc219
import ProximityPrize.SubmissionLower.Arc220
import ProximityPrize.SubmissionLower.Arc221
import ProximityPrize.SubmissionLower.Arc222
import ProximityPrize.SubmissionLower.Arc223
import ProximityPrize.SubmissionLower.Arc224
import ProximityPrize.SubmissionLower.Arc225
import ProximityPrize.SubmissionLower.Arc226
import ProximityPrize.SubmissionLower.Arc227
import ProximityPrize.SubmissionLower.Arc228
import ProximityPrize.SubmissionLower.Arc229
import ProximityPrize.SubmissionLower.Arc230
import ProximityPrize.SubmissionLower.Arc231
import ProximityPrize.SubmissionLower.Arc232
import ProximityPrize.SubmissionLower.Arc233
import ProximityPrize.SubmissionLower.Arc234
import ProximityPrize.SubmissionLower.Arc235
import ProximityPrize.SubmissionLower.Arc236
import ProximityPrize.SubmissionLower.Arc237
import ProximityPrize.SubmissionLower.Arc238
import ProximityPrize.SubmissionLower.Arc239
import ProximityPrize.SubmissionLower.Arc240
import ProximityPrize.SubmissionLower.Arc241
import ProximityPrize.SubmissionLower.Arc242
import ProximityPrize.SubmissionLower.Arc243
import ProximityPrize.SubmissionLower.Arc244
import ProximityPrize.SubmissionLower.Arc245
import ProximityPrize.SubmissionLower.Arc246
import ProximityPrize.SubmissionLower.Arc247
import ProximityPrize.SubmissionLower.Arc248
import ProximityPrize.SubmissionLower.Arc249
import ProximityPrize.SubmissionLower.Arc250
import ProximityPrize.SubmissionLower.Arc251
import ProximityPrize.SubmissionLower.Arc252
import ProximityPrize.SubmissionLower.Arc253
import ProximityPrize.SubmissionLower.Arc254
import ProximityPrize.SubmissionLower.Arc255
import ProximityPrize.SubmissionLower.Arc256
import ProximityPrize.SubmissionLower.Arc257
import ProximityPrize.SubmissionLower.Arc258
import ProximityPrize.SubmissionLower.Arc259
import ProximityPrize.SubmissionLower.Arc260
import ProximityPrize.SubmissionLower.Arc261
import ProximityPrize.SubmissionLower.Arc262
import ProximityPrize.SubmissionLower.Arc263
import ProximityPrize.SubmissionLower.Arc264
import ProximityPrize.SubmissionLower.Arc265
import ProximityPrize.SubmissionLower.Arc266
import ProximityPrize.SubmissionLower.Arc267
import ProximityPrize.SubmissionLower.Arc268
import ProximityPrize.SubmissionLower.Arc269
import ProximityPrize.SubmissionLower.Arc270
import ProximityPrize.SubmissionLower.Arc271
import ProximityPrize.SubmissionLower.Arc272
import ProximityPrize.SubmissionLower.Arc273
import ProximityPrize.SubmissionLower.Arc274
import ProximityPrize.SubmissionLower.Arc275
import ProximityPrize.SubmissionLower.Arc276
import ProximityPrize.SubmissionLower.Arc277
import ProximityPrize.SubmissionLower.Arc278
import ProximityPrize.SubmissionLower.Arc279
import ProximityPrize.SubmissionLower.Arc280
import ProximityPrize.SubmissionLower.Arc281
import ProximityPrize.SubmissionLower.Arc282
import ProximityPrize.SubmissionLower.Arc283
import ProximityPrize.SubmissionLower.Arc284
import ProximityPrize.SubmissionLower.Arc285
import ProximityPrize.SubmissionLower.Arc286
import ProximityPrize.SubmissionLower.Arc287
import ProximityPrize.SubmissionLower.Arc288
import ProximityPrize.SubmissionLower.Arc289
import ProximityPrize.SubmissionLower.Arc290
import ProximityPrize.SubmissionLower.Arc291
import ProximityPrize.SubmissionLower.Arc292
import ProximityPrize.SubmissionLower.Arc293
import ProximityPrize.SubmissionLower.Arc294
import ProximityPrize.SubmissionLower.Arc295
import ProximityPrize.SubmissionLower.Arc296
import ProximityPrize.SubmissionLower.Arc297
import ProximityPrize.SubmissionLower.Arc298
import ProximityPrize.SubmissionLower.Arc299
import ProximityPrize.SubmissionLower.Arc300
import ProximityPrize.SubmissionLower.Arc301
import ProximityPrize.SubmissionLower.Arc302
import ProximityPrize.SubmissionLower.Arc303
import ProximityPrize.SubmissionLower.Arc304
import ProximityPrize.SubmissionLower.Arc305
import ProximityPrize.SubmissionLower.Arc306
set_option Elab.async true
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
namespace Aster71.Swell
open Tests
theorem common_plans {b u : ℕ} (h : core b u) : Plan b u := by
  unfold core narrow at h
  have hl : 5 ≤ u := by omega
  have hu : u ≤ 10 := by omega
  interval_cases u
  · have hb : 14 ≤ b := by omega
    have hc : b ≤ 18 := by omega
    interval_cases b
    · exact Plan.single sail5_14Plan
    · exact Plan.single sail5_15Plan
    · exact Plan.single sail5_16Plan
    · exact Plan.single sail5_17Plan
    · exact Plan.single sail5_18Plan
  · have hb : 2 ≤ b := by omega
    have hc : b ≤ 20 := by omega
    interval_cases b
    · exact Plan.single sail6_2Plan
    · exact Plan.single sail6_3Plan
    · exact Plan.single sail6_4Plan
    · exact Plan.single sail6_5Plan
    · exact Plan.single sail6_6Plan
    · exact Plan.single sail6_7Plan
    · exact Plan.u6Split rfl (by decide) (by decide) sail6_8_LMPlan sail6_8_M2Plan sail6_8_NMPlan
    · exact Plan.u6Split rfl (by decide) (by decide) sail6_9_LMPlan sail6_9_M2Plan sail6_9_NMPlan
    · exact Plan.u6Split rfl (by decide) (by decide) sail6_10_LMPlan sail6_10_M2Plan sail6_10_NMPlan
    · exact Plan.u6Split rfl (by decide) (by decide) sail6_11_LMPlan sail6_11_M2Plan sail6_11_NMPlan
    · exact Plan.u6Split rfl (by decide) (by decide) sail6_12_LMPlan sail6_12_M2Plan sail6_12_NMPlan
    · exact Plan.u6Split rfl (by decide) (by decide) sail6_13_LMPlan sail6_13_M2Plan sail6_13_NMPlan
    · exact Plan.u6Split rfl (by decide) (by decide) sail6_14_LMPlan sail6_14_M2Plan sail6_14_NMPlan
    · exact Plan.single sail6_15Plan
    · exact Plan.single sail6_16Plan
    · exact Plan.single sail6_17Plan
    · exact Plan.single sail6_18Plan
    · exact Plan.single sail6_19Plan
    · exact Plan.single sail6_20Plan
  · have hb : 3 ≤ b := by omega
    have hc : b ≤ 21 := by omega
    interval_cases b
    · exact Plan.single sail7_3Plan
    · exact Plan.single sail7_4Plan
    · exact Plan.single sail7_5Plan
    · exact Plan.single sail7_6Plan
    · exact Plan.single sail7_7Plan
    · exact Plan.single sail7_8Plan
    · exact Plan.single sail7_9Plan
    · exact Plan.single sail7_10Plan
    · exact Plan.single sail7_11Plan
    · exact Plan.single sail7_12Plan
    · exact Plan.single sail7_13Plan
    · exact Plan.single sail7_14Plan
    · exact Plan.single sail7_15Plan
    · exact Plan.single sail7_16Plan
    · exact Plan.single sail7_17Plan
    · exact Plan.single sail7_18Plan
    · exact Plan.single sail7_19Plan
    · exact Plan.single sail7_20Plan
    · exact Plan.single sail7_21Plan
  · have hb : 3 ≤ b := by omega
    have hc : b ≤ 22 := by omega
    interval_cases b
    · exact Plan.single sail8_3Plan
    · exact Plan.single sail8_4Plan
    · exact Plan.single sail8_5Plan
    · exact Plan.single sail8_6Plan
    · exact Plan.single sail8_7Plan
    · exact Plan.single sail8_8Plan
    · exact Plan.single sail8_9Plan
    · exact Plan.single sail8_10Plan
    · exact Plan.single sail8_11Plan
    · exact Plan.single sail8_12Plan
    · exact Plan.single sail8_13Plan
    · exact Plan.single sail8_14Plan
    · exact Plan.single sail8_15Plan
    · exact Plan.single sail8_16Plan
    · exact Plan.single sail8_17Plan
    · exact Plan.single sail8_18Plan
    · exact Plan.single sail8_19Plan
    · exact Plan.single sail8_20Plan
    · exact Plan.single sail8_21Plan
    · exact Plan.single sail8_22Plan
  · have hb : 3 ≤ b := by omega
    have hc : b ≤ 21 := by omega
    interval_cases b
    · exact Plan.single sail9_3Plan
    · exact Plan.single sail9_4Plan
    · exact Plan.single sail9_5Plan
    · exact Plan.single sail9_6Plan
    · exact Plan.single sail9_7Plan
    · exact Plan.single sail9_8Plan
    · exact Plan.single sail9_9Plan
    · exact Plan.single sail9_10Plan
    · exact Plan.single sail9_11Plan
    · exact Plan.single sail9_12Plan
    · exact Plan.single sail9_13Plan
    · exact Plan.single sail9_14Plan
    · exact Plan.single sail9_15Plan
    · exact Plan.single sail9_16Plan
    · exact Plan.single sail9_17Plan
    · exact Plan.single sail9_18Plan
    · exact Plan.single sail9_19Plan
    · exact Plan.single sail9_20Plan
    · exact Plan.single sail9_21Plan
  · have hb : 6 ≤ b := by omega
    have hc : b ≤ 16 := by omega
    interval_cases b
    · exact Plan.single sail10_6Plan
    · exact Plan.single sail10_7Plan
    · exact Plan.single sail10_8Plan
    · exact Plan.single sail10_9Plan
    · exact Plan.single sail10_10Plan
    · exact Plan.single sail10_11Plan
    · exact Plan.single sail10_12Plan
    · exact Plan.single sail10_13Plan
    · exact Plan.single sail10_14Plan
    · exact Plan.single sail10_15Plan
    · exact Plan.single sail10_16Plan
end Aster71.Swell

/- AsterCoastChordExact71 -/
section
/-! Pass a chord to a split divisor of degree exactly equal to the gap (up to 925). -/
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

open Koala73.Slices Koala73.Slices.Orbit

variable {B V : Polynomial K} {F : Decoders} {w₀ : K}

theorem exact_trace [IsAlgClosed k] (ρ : K →+* k)
    (h : Chord fam.r fam.g fam.labels B V F a w₀)
    (lo : a + 1 ≤ B.natDegree) (hi : B.natDegree ≤ a + 925) :
    ∃ D : Polynomial k, D.natDegree = B.natDegree - a ∧ Trace ρ fam D (axis ρ F V w₀) := by
  have ht : B.natDegree - a ≤ (B.map ρ).natDegree := by
    rw [Polynomial.natDegree_map]
    exact Nat.sub_le ..
  obtain ⟨D, hD, he⟩ := split_factor ht
  refine ⟨D, he, by omega, by omega, ?_, ?_, ?_, ?_⟩
  · intro z hz
    exact (h.degree z hz).trans (by omega)
  · intro i
    apply IsCoprime.of_isCoprime_of_dvd_left _ hD
    apply IsCoprime.symm
    refine (Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr ?_
    intro hx
    have hv : (B.map ρ).eval (grid ρ i) = 0 := Polynomial.dvd_iff_isRoot.mp hx
    rw [grid, Polynomial.eval_map_apply] at hv
    exact (h.sites i) (ρ.injective (hv.trans (map_zero ρ).symm))
  · have ha := (Polynomial.isCoprime_map ρ).mpr (h.clean w₀ h.anchor)
    rw [h.affine w₀, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C] at ha
    exact IsCoprime.of_isCoprime_of_dvd_left
      (((Polynomial.isCoprime_map ρ).mpr h.slope).mul_right ha) hD
  · intro z hz
    have ht := (Polynomial.map_dvd_map' ρ).mpr (h.residue z hz)
    rw [h.affine z, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, map_sub ρ,
      Polynomial.map_mul, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C] at ht
    unfold Axis.residue Axis.factorAt axis
    dsimp only
    apply hD.trans
    convert dvd_neg.mpr ht using 1
    rw [map_sub]
    ring

end Aster71.Swell
end
end
