import ProximityPrize.SubmissionBinaryLower.BetaKernel6409Bridge
import ProximityPrize.SubmissionBinaryLower.BetaKernelJ0Scalar
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel6409Models

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params B6402HardFactor B6407Table4Common B6407Table4K
open B6407NativePlace B6407NativeLabelAssembly B6407GradedShear B6407ScaledShearPullback
open B6401FactorBound (G_val)
open B6407MixedTotal (three)
open B6407GateOrdinary (count same_counts)
open BetaKernel BetaKernel6409 BetaKernel6409Bridge BetaKernel.NativeTypes BetaKernel.Table
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 10000

local notation "Fld" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index


def longRow0 (k : ℕ) : BetaKernel6409.Row :=
  ⟨[(0, 584744425), (k, -1750), (k+2, 92), (k+3, -1750), (k+6, -1750), (k+9, -2425)], false⟩
def longRow1 (k : ℕ) : BetaKernel6409.Row :=
  ⟨[(0, 1169488851), (1, -1), (k, -3500), (k+2, 184), (k+3, -3500), (k+6, -3500), (k+9, -4849)], false⟩
def longRow2S1 (k : ℕ) : BetaKernel6409.Row :=
  ⟨[(0, -9945576595111638110265), (1, 39564851871295673), (k, 87478701660021746), (k+1, -43584275352034546),
    (k+2, 88661891253208), (k+3, 1361655692250), (k+6, 43736152190752696), (k+9, -4704241062358175)], false⟩
def longRow3S1 (k : ℕ) : BetaKernel6409.Row :=
  ⟨[(0, -9954004856225501066959), (1, 39564841880855221), (k, 87482838905381894), (k+1, -43567459027132792),
    (k+2, 87097003920016), (k+3, 5520989540500), (k+6, 43740300481336494), (k+9, -4706160884682500)], false⟩
def longRow4S1 (k : ℕ) : BetaKernel6409.Row :=
  ⟨[(0, -4979710427769340175992), (1, 19781461029265448), (k, 43743498253628447), (k+1, -21783729513566396),
    (k+2, 43439216425008), (k+3, 4839295707750), (k+6, 21872229041605747), (k+9, -2351160026073800)], false⟩
def longRow2S2 (k : ℕ) : BetaKernel6409.Row :=
  ⟨[(0, -9945576582684160243087), (1, 39564851821838047), (k, 87478701550672795), (k+1, -43584275297551369),
    (k+2, 88661891142164), (k+3, 1361655692250), (k+6, 43736152136083070), (k+9, -4704241056477550)], false⟩
def longRow3S2 (k : ℕ) : BetaKernel6409.Row :=
  ⟨[(0, -9954004843798023199781), (1, 39564841831397595), (k, 87482838796032943), (k+1, -43567458972649615),
    (k+2, 87097003808972), (k+3, 5520989540500), (k+6, 43740300426666868), (k+9, -4706160878801875)], false⟩
def longRow4S2 (k : ℕ) : BetaKernel6409.Row :=
  ⟨[(0, -9959420843111202484806), (1, 39562922009073270), (k, 87486996397907943), (k+1, -43567458972649615),
    (k+2, 86878432738972), (k+3, 9678591415500), (k+6, 43744458028541868), (k+9, -4702320046266975)], false⟩

theorem longFail_S1 (k : ℕ) {x : ℕ → ℚ} (hx : x 0 = 1)
    {t n₀ n₁ n₃ E f tau : ℤ}
    (ht : x 1 = t) (hn0 : x k = n₀) (hn3 : x (k+1) = n₃) (hf : x (k+2) = f)
    (hE : x (k+3) = E) (hn1 : x (k+6) = n₁) (htau : x (k+9) = tau)
    (hfail : ¬B6409BetaMarked.Long.AffinePass 1 t n₀ n₁ n₃ E f tau) :
    (longRow0 k).Holds x ∨ (longRow1 k).Holds x ∨ (longRow2S1 k).Holds x ∨
      (longRow3S1 k).Holds x ∨ (longRow4S1 k).Holds x := by
  rw [B6409BetaMarked.Long.affine_failure 1 (Or.inl rfl)] at hfail
  rcases hfail with h | h | h | h | h
  · left
    unfold B6409BetaMarked.Long.affineWeight at h
    have hi : (584744425 : ℤ) - 1750 * n₀ + 92 * f - 1750 * E - 1750 * n₁ - 2425 * tau ≤ 0 := by omega
    have hq : ((584744425 - 1750 * n₀ + 92 * f - 1750 * E - 1750 * n₁ - 2425 * tau : ℤ) : ℚ) ≤ 0 := by exact_mod_cast hi
    push_cast at hq
    simp only [BetaKernel6409.Row.Holds, longRow0, BetaKernel6409.eval, List.map, List.sum, hx, hn0, hf, hE, hn1, htau]
    norm_num; linarith only [hq]
  · right; left
    unfold B6409BetaMarked.Long.affineWeight at h
    have hi : (1169488851 : ℤ) - t - 3500 * n₀ + 184 * f - 3500 * E - 3500 * n₁ - 4849 * tau ≤ 0 := by omega
    have hq : ((1169488851 - t - 3500 * n₀ + 184 * f - 3500 * E - 3500 * n₁ - 4849 * tau : ℤ) : ℚ) ≤ 0 := by exact_mod_cast hi
    push_cast at hq
    simp only [BetaKernel6409.Row.Holds, longRow1, BetaKernel6409.eval, List.map, List.sum, hx, ht, hn0, hf, hE, hn1, htau]
    norm_num; linarith only [hq]
  · right; right; left
    have hq : ((B6409BetaMarked.Long.encodedCorner 1 0 t n₀ n₁ n₃ E f tau : ℤ) : ℚ) ≤ 0 := by exact_mod_cast h
    simp only [B6409BetaMarked.Long.encodedCorner, ↓reduceIte] at hq; push_cast at hq
    simp only [BetaKernel6409.Row.Holds, longRow2S1, BetaKernel6409.eval, List.map, List.sum, hx, ht, hn0, hn3, hf, hE, hn1, htau]
    norm_num at hq ⊢; linarith only [hq]
  · right; right; right; left
    have hq : ((B6409BetaMarked.Long.encodedCorner 1 1 t n₀ n₁ n₃ E f tau : ℤ) : ℚ) ≤ 0 := by exact_mod_cast h
    simp only [B6409BetaMarked.Long.encodedCorner, ↓reduceIte] at hq; push_cast at hq
    simp only [BetaKernel6409.Row.Holds, longRow3S1, BetaKernel6409.eval, List.map, List.sum, hx, ht, hn0, hn3, hf, hE, hn1, htau]
    norm_num at hq ⊢; linarith only [hq]
  · right; right; right; right
    have hq : ((B6409BetaMarked.Long.encodedCorner 1 2 t n₀ n₁ n₃ E f tau : ℤ) : ℚ) ≤ 0 := by exact_mod_cast h
    simp only [B6409BetaMarked.Long.encodedCorner, ↓reduceIte] at hq; push_cast at hq
    simp only [BetaKernel6409.Row.Holds, longRow4S1, BetaKernel6409.eval, List.map, List.sum, hx, ht, hn0, hn3, hf, hE, hn1, htau]
    norm_num at hq ⊢; linarith only [hq]

theorem longFail_S2 (k : ℕ) {x : ℕ → ℚ} (hx : x 0 = 1)
    {t n₀ n₁ n₃ E f tau : ℤ}
    (ht : x 1 = t) (hn0 : x k = n₀) (hn3 : x (k+1) = n₃) (hf : x (k+2) = f)
    (hE : x (k+3) = E) (hn1 : x (k+6) = n₁) (htau : x (k+9) = tau)
    (hfail : ¬B6409BetaMarked.Long.AffinePass 2 t n₀ n₁ n₃ E f tau) :
    (longRow0 k).Holds x ∨ (longRow1 k).Holds x ∨ (longRow2S2 k).Holds x ∨
      (longRow3S2 k).Holds x ∨ (longRow4S2 k).Holds x := by
  rw [B6409BetaMarked.Long.affine_failure 2 (Or.inr rfl)] at hfail
  rcases hfail with h | h | h | h | h
  · left
    unfold B6409BetaMarked.Long.affineWeight at h
    have hi : (584744425 : ℤ) - 1750 * n₀ + 92 * f - 1750 * E - 1750 * n₁ - 2425 * tau ≤ 0 := by omega
    have hq : ((584744425 - 1750 * n₀ + 92 * f - 1750 * E - 1750 * n₁ - 2425 * tau : ℤ) : ℚ) ≤ 0 := by exact_mod_cast hi
    push_cast at hq
    simp only [BetaKernel6409.Row.Holds, longRow0, BetaKernel6409.eval, List.map, List.sum, hx, hn0, hf, hE, hn1, htau]
    norm_num; linarith only [hq]
  · right; left
    unfold B6409BetaMarked.Long.affineWeight at h
    have hi : (1169488851 : ℤ) - t - 3500 * n₀ + 184 * f - 3500 * E - 3500 * n₁ - 4849 * tau ≤ 0 := by omega
    have hq : ((1169488851 - t - 3500 * n₀ + 184 * f - 3500 * E - 3500 * n₁ - 4849 * tau : ℤ) : ℚ) ≤ 0 := by exact_mod_cast hi
    push_cast at hq
    simp only [BetaKernel6409.Row.Holds, longRow1, BetaKernel6409.eval, List.map, List.sum, hx, ht, hn0, hf, hE, hn1, htau]
    norm_num; linarith only [hq]
  · right; right; left
    have hq : ((B6409BetaMarked.Long.encodedCorner 2 0 t n₀ n₁ n₃ E f tau : ℤ) : ℚ) ≤ 0 := by exact_mod_cast h
    simp only [B6409BetaMarked.Long.encodedCorner, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte] at hq; push_cast at hq
    simp only [BetaKernel6409.Row.Holds, longRow2S2, BetaKernel6409.eval, List.map, List.sum, hx, ht, hn0, hn3, hf, hE, hn1, htau]
    norm_num at hq ⊢; linarith only [hq]
  · right; right; right; left
    have hq : ((B6409BetaMarked.Long.encodedCorner 2 1 t n₀ n₁ n₃ E f tau : ℤ) : ℚ) ≤ 0 := by exact_mod_cast h
    simp only [B6409BetaMarked.Long.encodedCorner, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte] at hq; push_cast at hq
    simp only [BetaKernel6409.Row.Holds, longRow3S2, BetaKernel6409.eval, List.map, List.sum, hx, ht, hn0, hn3, hf, hE, hn1, htau]
    norm_num at hq ⊢; linarith only [hq]
  · right; right; right; right
    have hq : ((B6409BetaMarked.Long.encodedCorner 2 2 t n₀ n₁ n₃ E f tau : ℤ) : ℚ) ≤ 0 := by exact_mod_cast h
    simp only [B6409BetaMarked.Long.encodedCorner, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte] at hq; push_cast at hq
    simp only [BetaKernel6409.Row.Holds, longRow4S2, BetaKernel6409.eval, List.map, List.sum, hx, ht, hn0, hn3, hf, hE, hn1, htau]
    norm_num at hq ⊢; linarith only [hq]


/-! ### Common arithmetic helpers -/

theorem finiteOne_le_n1 (D : KerD45Data) : J0Ledger.finiteOneCount D ≤ D.n1 := by
  unfold J0Ledger.finiteOneCount nativeFiniteOneSites KerD45Data.n1
  exact Finset.card_le_card (fun _ hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.1⟩)

theorem deriv_int {u₀ u₁ : I → Fld} {seed : ℕ} {f : Model u₀ u₁ seed}
    {z : Fld} {P : Fld[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (low : LowRepresentative d) (deriv : B6407SmallGateOrdinary.DerivativeGate f) :
    3 * j0Weight d.D + 4 * ((d.D.n0 : ℤ) + d.D.n1) ≤ 1048575 := by
  have cap (i : I) : f.k i ≤ 3 := d.orders ▸ low.orderCap i
  obtain ⟨c0, c1, _, _⟩ := same_counts d cap
  have lo := d.D.hWF_lo
  change 5242875 ≤ d.D.W_F + 1 at lo
  have w : 5242874 ≤ d.D.W_F := by omega
  have h : 3 * (d.D.W_F - 5242874) + 4 * (d.D.n0 + d.D.n1) < 1048576 := by
    rw [d.weight, c0, c1]; exact deriv
  have hZ : (3 : ℤ) * (d.D.W_F - 5242874 : ℕ) + 4 * (d.D.n0 + d.D.n1 : ℕ) < 1048576 := by exact_mod_cast h
  push_cast [Nat.cast_sub w] at hZ
  unfold j0Weight; omega

theorem gap_projected_int {u₀ u₁ : I → Fld} {seed : ℕ} {f : Model u₀ u₁ seed}
    {z : Fld} {P : Fld[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (low : LowRepresentative d) :
    (252264 : ℤ) ≤ j0Weight d.D + 4 * d.D.n0 + 2 * d.D.n1 - 2 * d.D.n3 := by
  have cap (i : I) : f.k i ≤ 3 := d.orders ▸ low.orderCap i
  have hforced := B6407GateOrdinary.forced_a3 d cap
  have hg := low.gapLo
  rw [gap_native] at hg
  have hcard : 1482188 ≤ d.D.a0 + d.D.a1 + d.D.a2 + d.D.a3 := by
    rw [d.D.a_sum_eq_card]; exact d.D.hAz_card
  have hle := d.D.a_le_n
  unfold j0Weight
  omega

theorem longPass_to_native {u₀ u₁ : I → Fld} {seed : ℕ} {f : Model u₀ u₁ seed}
    {z : Fld} {P : Fld[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (low : LowRepresentative d) (tau : ℕ)
    (unpaid : ¬B6409BetaMarked.Long.AffinePassFor f tau true) :
    ¬B6409BetaMarked.Long.AffinePass seed (j0Weight d.D) d.D.n0 d.D.n1 d.D.n3
      (J0Ledger.exceptionalCount d.D) (J0Ledger.finiteOneCount d.D) tau := by
  have cap (i : I) : f.k i ≤ 3 := d.orders ▸ low.orderCap i
  obtain ⟨c0, c1, _, c3⟩ := same_counts d cap
  have ex := B6407H16Total.exceptional_eq_native d
  have ff := congrArg Finset.card (native_representative_marker_sites d).1
  change J0Ledger.finiteOneCount d.D = (B6407BetaMarked.finiteOnes f true).card at ff
  change B6407H16Total.exceptionalCount f = J0Ledger.exceptionalCount d.D at ex
  unfold j0Weight
  rw [d.weight, c0, c1, c3, ← ex, ff]
  exact unpaid

theorem shortPass_to_native {u₀ u₁ : I → Fld} {seed : ℕ} {f : Model u₀ u₁ seed}
    {z : Fld} {P : Fld[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (low : LowRepresentative d) (tau : ℕ)
    (unpaid : ¬B6409BetaMarked.Short.AffinePassFor f tau true) :
    ¬B6409BetaMarked.Short.AffinePass seed (j0Weight d.D) d.D.n0 d.D.n1 d.D.n3
      (J0Ledger.exceptionalCount d.D) (J0Ledger.finiteOneCount d.D) tau := by
  have cap (i : I) : f.k i ≤ 3 := d.orders ▸ low.orderCap i
  obtain ⟨c0, c1, _, c3⟩ := same_counts d cap
  have ex := B6407H16Total.exceptional_eq_native d
  have ff := congrArg Finset.card (native_representative_marker_sites d).1
  change J0Ledger.finiteOneCount d.D = (B6407BetaMarked.finiteOnes f true).card at ff
  change B6407H16Total.exceptionalCount f = J0Ledger.exceptionalCount d.D at ex
  unfold j0Weight
  rw [d.weight, c0, c1, c3, ← ex, ff]
  exact unpaid


end ProximityPrize.SubmissionBinaryLower.BetaKernel6409Models
