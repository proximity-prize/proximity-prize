import ProximityPrize.SubmissionLower.Z6969Pack0556
import ProximityPrize.SubmissionLower.Z6969Pack0558
import ProximityPrize.SubmissionLower.Z6969Pack0642
import ProximityPrize.SubmissionLower.Z6969PoleFast

set_option Elab.async false
set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

/-!
# High-Reserve Pair-Avoidance Banks (`Band2295_PairBanks`)

Proves 4 high-reserve `m = 10,000` pair-avoidance banks on `[2295, 2325]`:
- **General Non-Affine Pair (`jet = 4, slope = 2, wt = 514982, seed = 2`):**
  - `pairW4`: `(10000, 13900, 3200, 220000)` at `r = 401` (`U / 402 = 547`)
  - `pairD4`: `(10000, 13900, 3200, 600000)` at `r = 555` (`B / 556 = 25.0`, `J / 556 = 5.76`)
- **Heavy Non-Affine Pair (`jet = 5, slope = 2, wt = 643728, seed = 40`):**
  - `pairW5`: `(10000, 13850, 3100, 123000)` at `r = 420` (`U / 421 = 292`)
  - `pairD5`: `(10000, 13850, 3100, 345000)` at `r = 600` (`B / 601 = 23.0`, `J / 601 = 5.16`)

For ANY two non-associate primes `G₁, G₂` (`IsRelPrime G₁ G₂`) whose product satisfies the
pair thresholds (`a₁ + a₂ ≥ a`, `wt₁ + wt₂ ≥ L0`, `s₁ + s₂ ≥ u`), each bank guarantees:
  `(∃ Q ∈ evaluated Crt word bank.shape (top h - 1), ¬ G₁ ∣ Q) ∨
   (∃ Q ∈ evaluated Crt word bank.shape (top h - 1), ¬ G₂ ∣ Q)`
so at most ONE prime can divide all polynomials in the bank, and EVERY other prime receives
the bank as a free avoiding stage in `Prefix6969Rescue`.
-/

namespace Koala6971.Band2295.PairBanks
noncomputable section

open Polynomial Finset
open K1_14 (Jet L Shape)
open K1_14_1 (PoleData CRTLift evaluated)
open K1_14_2 (UsesSeed)
open K1_14_2_2_2_1 (jetDegree seedDegree jetDegree_mul seedDegree_mul)
open Research6969
open Research6966
open scoped Classical

private theorem bank_ok (m b j u N P : ℕ)
    (jm : 2 * j ≤ m) (mb : m + j ≤ b + 1) (jb : 2 * j ≤ b) (small : b < K1.p)
    (rows : 262144 * P1_7_1_2.sixPerNode (m - 2 * j) j = 6 * N)
    (pole : Nat.ble (Nat.add (PoleAffine6970.chargePrefix (b + 1) (j + 1) (b - j + 1))
      (ZPoleFast.tailSumF b j (Nat.mul 2 j))) P = true) :
    P3_7_1.BankOK ⟨⟨m, b, j, u⟩, N, P⟩ := by
  have actual := P1_7_1_2.six_nodeRows ⟨m, b, j, u⟩ jm mb
  change 6 * P1_7_1.nodeRows ⟨m, b, j, u⟩ = 262144 * P1_7_1_2.sixPerNode (m - 2 * j) j at actual
  rw [rows] at actual
  exact ⟨by change P1_7_1.nodeRows ⟨m, b, j, u⟩ = N; omega,
    ZPoleFast.certified_of_fast b j P jb pole, small⟩

abbrev bankP4 (u : ℕ) : P1_7.Bank :=
  ⟨⟨10000, 13900, 3200, u⟩, 31399029558476800, 1073404255105596⟩

theorem bankP4_ok (u : ℕ) : P3_7_1.BankOK (bankP4 u) :=
  bank_ok 10000 13900 3200 u 31399029558476800 1073404255105596
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

abbrev bankP5 (u : ℕ) : P1_7.Bank :=
  ⟨⟨10000, 13850, 3100, u⟩, 30653846349414400, 1035185050038724⟩

theorem bankP5_ok (u : ℕ) : P3_7_1.BankOK (bankP5 u) :=
  bank_ok 10000 13850 3100 u 30653846349414400 1035185050038724
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

def reqW4 : PhysicalWindow.Request := ⟨bankP4 220000, 401, 4, 2, 514982, 2⟩
def reqD4 : PhysicalWindow.Request := ⟨bankP4 600000, 555, 4, 2, 514982, 2⟩
def reqW5 : PhysicalWindow.Request := ⟨bankP5 123000, 420, 5, 2, 643728, 40⟩
def reqD5 : PhysicalWindow.Request := ⟨bankP5 345000, 600, 5, 2, 643728, 40⟩

theorem tri_W4 : PhysicalWindow.Triangular reqW4 2295 2325 :=
  PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel)

theorem tri_D4 : PhysicalWindow.Triangular reqD4 2295 2325 :=
  PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel)

theorem tri_W5 : PhysicalWindow.Triangular reqW5 2295 2325 :=
  PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel)

theorem tri_D5 : PhysicalWindow.Triangular reqD5 2295 2325 :=
  PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel)

/-- Core pair-avoidance lemma: if `req` (`slope = 2`) passes `PhysicalWindow.Triangular` on
`[2295, 2325]` and `G₁, G₂` are coprime irreducible jets whose product satisfies `req`'s
`(jet, weight, seed)` thresholds, then `G₁` and `G₂` cannot BOTH divide every polynomial in
`evaluated Crt word req.shape (req.top h - 1)`. -/
theorem avoiding_either (req : PhysicalWindow.Request)
    (hr : P3_7_1.BankOK req.bank)
    (hsl : req.slope = 2)
    (hJ : req.shape.J < 131071 - 2325)
    (hU : req.shape.U < K1.p)
    (hw : Lower6960.HelperSource.WidthGuard req.bank 179720 2295 req.reserve)
    (hres : 2 * req.reserve ≤ req.shape.B)
    (htri : PhysicalWindow.Triangular req 2295 2325)
    {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G₁ G₂ : Jet}
    (M₁ : HelperPhysicalModel.Model Crt G₁) (M₂ : HelperPhysicalModel.Model Crt G₂)
    (irr₁ : Irreducible G₁) (irr₂ : Irreducible G₂) (cop : IsRelPrime G₁ G₂)
    (s₁ : 0 < G₁.natDegree) (s₂ : 0 < G₂.natDegree)
    (u₁ : UsesSeed G₁) (u₂ : UsesSeed G₂)
    (hdeg : req.jet ≤ jetDegree G₁ + jetDegree G₂)
    (hwt : req.weight ≤
      RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₁.raw +
      RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₂.raw)
    (hseed : req.seed ≤ seedDegree G₁ + seedDegree G₂) :
    (∃ Q ∈ evaluated Crt word req.shape (req.top h - 1), ¬ G₁ ∣ Q) ∨
    (∃ Q ∈ evaluated Crt word req.shape (req.top h - 1), ¬ G₂ ∣ Q) := by
  by_contra hboth
  push Not at hboth
  obtain ⟨all₁, all₂⟩ := hboth
  have hp : 0 < h := by omega
  have hl : h ≤ 131070 := by omega
  have hwide : req.shape.B * (131071 - h) < req.top h := by
    have w2 := Lower6960.HelperSource.width_at_height req.bank 179720 2295 h req.reserve
      lo (hi.trans (by decide)) hres hw
    exact w2
  have hnz : 0 < req.top h := (Nat.zero_le _).trans_lt hwide
  have hpos := PhysicalWindow.triangle_positive req hp lo hi hJ (by omega) htri
  have dg : req.jet ≤ jetDegree (G₁ * G₂) := by
    rw [jetDegree_mul irr₁.ne_zero irr₂.ne_zero]; exact hdeg
  have ds : req.slope ≤ (G₁ * G₂).natDegree := by
    rw [hsl, natDegree_mul irr₁.ne_zero irr₂.ne_zero]; omega
  have du : req.seed ≤ seedDegree (G₁ * G₂) := by
    rw [seedDegree_mul irr₁.ne_zero irr₂.ne_zero]; exact hseed
  have dw : req.weight ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) (M₁.mul M₂).raw := by
    change _ ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) (M₁.raw * M₂.raw)
    rw [RawPhysicalDegree.weight_product _ _ M₁.primitive.ne_zero M₂.primitive.ne_zero]
    exact hwt
  exact HelperAvoidance.triangle_contradiction hp hl Crt word req.bank (M₁.mul M₂)
    (mul_ne_zero irr₁.ne_zero irr₂.ne_zero) dg ds dw du
    hr.moment.2 hnz hwide.le hr.nodes hr.moment.1 hpos fun W hW P hP => by
      apply Lower6960.HelperPrefix.product_power cop
      · apply RectangularHelperShift.common_power hp hW Crt word req.shape _ irr₁ s₁ u₁ hU _ P hP
        rw [RectangularHelperShift.all_axes]; exact all₁
      · apply RectangularHelperShift.common_power hp hW Crt word req.shape _ irr₂ s₂ u₂ hU _ P hP
        rw [RectangularHelperShift.all_axes]; exact all₂

theorem avoiding_W4 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G₁ G₂ : Jet} (M₁ : HelperPhysicalModel.Model Crt G₁) (M₂ : HelperPhysicalModel.Model Crt G₂)
    (irr₁ : Irreducible G₁) (irr₂ : Irreducible G₂) (cop : IsRelPrime G₁ G₂)
    (s₁ : 0 < G₁.natDegree) (s₂ : 0 < G₂.natDegree) (u₁ : UsesSeed G₁) (u₂ : UsesSeed G₂)
    (hdeg : 4 ≤ jetDegree G₁ + jetDegree G₂)
    (hwt : 514982 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₁.raw +
      RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₂.raw)
    (hseed : 2 ≤ seedDegree G₁ + seedDegree G₂) :
    (∃ Q ∈ evaluated Crt word reqW4.shape (reqW4.top h - 1), ¬ G₁ ∣ Q) ∨
    (∃ Q ∈ evaluated Crt word reqW4.shape (reqW4.top h - 1), ¬ G₂ ∣ Q) :=
  avoiding_either reqW4 (bankP4_ok 220000) rfl (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (by decide) tri_W4
    lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ hdeg hwt hseed

theorem avoiding_D4 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G₁ G₂ : Jet} (M₁ : HelperPhysicalModel.Model Crt G₁) (M₂ : HelperPhysicalModel.Model Crt G₂)
    (irr₁ : Irreducible G₁) (irr₂ : Irreducible G₂) (cop : IsRelPrime G₁ G₂)
    (s₁ : 0 < G₁.natDegree) (s₂ : 0 < G₂.natDegree) (u₁ : UsesSeed G₁) (u₂ : UsesSeed G₂)
    (hdeg : 4 ≤ jetDegree G₁ + jetDegree G₂)
    (hwt : 514982 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₁.raw +
      RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₂.raw)
    (hseed : 2 ≤ seedDegree G₁ + seedDegree G₂) :
    (∃ Q ∈ evaluated Crt word reqD4.shape (reqD4.top h - 1), ¬ G₁ ∣ Q) ∨
    (∃ Q ∈ evaluated Crt word reqD4.shape (reqD4.top h - 1), ¬ G₂ ∣ Q) :=
  avoiding_either reqD4 (bankP4_ok 600000) rfl (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (by decide) tri_D4
    lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ hdeg hwt hseed

theorem avoiding_W5 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G₁ G₂ : Jet} (M₁ : HelperPhysicalModel.Model Crt G₁) (M₂ : HelperPhysicalModel.Model Crt G₂)
    (irr₁ : Irreducible G₁) (irr₂ : Irreducible G₂) (cop : IsRelPrime G₁ G₂)
    (s₁ : 0 < G₁.natDegree) (s₂ : 0 < G₂.natDegree) (u₁ : UsesSeed G₁) (u₂ : UsesSeed G₂)
    (hdeg : 5 ≤ jetDegree G₁ + jetDegree G₂)
    (hwt : 643728 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₁.raw +
      RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₂.raw)
    (hseed : 40 ≤ seedDegree G₁ + seedDegree G₂) :
    (∃ Q ∈ evaluated Crt word reqW5.shape (reqW5.top h - 1), ¬ G₁ ∣ Q) ∨
    (∃ Q ∈ evaluated Crt word reqW5.shape (reqW5.top h - 1), ¬ G₂ ∣ Q) :=
  avoiding_either reqW5 (bankP5_ok 123000) rfl (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (by decide) tri_W5
    lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ hdeg hwt hseed

theorem avoiding_D5 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G₁ G₂ : Jet} (M₁ : HelperPhysicalModel.Model Crt G₁) (M₂ : HelperPhysicalModel.Model Crt G₂)
    (irr₁ : Irreducible G₁) (irr₂ : Irreducible G₂) (cop : IsRelPrime G₁ G₂)
    (s₁ : 0 < G₁.natDegree) (s₂ : 0 < G₂.natDegree) (u₁ : UsesSeed G₁) (u₂ : UsesSeed G₂)
    (hdeg : 5 ≤ jetDegree G₁ + jetDegree G₂)
    (hwt : 643728 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₁.raw +
      RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₂.raw)
    (hseed : 40 ≤ seedDegree G₁ + seedDegree G₂) :
    (∃ Q ∈ evaluated Crt word reqD5.shape (reqD5.top h - 1), ¬ G₁ ∣ Q) ∨
    (∃ Q ∈ evaluated Crt word reqD5.shape (reqD5.top h - 1), ¬ G₂ ∣ Q) :=
  avoiding_either reqD5 (bankP5_ok 345000) rfl (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (by decide) tri_D5
    lo hi Crt word M₁ M₂ irr₁ irr₂ cop s₁ s₂ u₁ u₂ hdeg hwt hseed

end
end Koala6971.Band2295.PairBanks
