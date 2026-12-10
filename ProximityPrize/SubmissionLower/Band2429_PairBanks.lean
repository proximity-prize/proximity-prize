import ProximityPrize.SubmissionLower.Opt6972FastCover
import ProximityPrize.SubmissionLower.Z6969Pack0556
import ProximityPrize.SubmissionLower.Z6969Pack0558
import ProximityPrize.SubmissionLower.Z6969Pack0642
import ProximityPrize.SubmissionLower.Z6969PoleFast

set_option Elab.async false
set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

namespace Koala6978.Band2429.PairBanks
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

def reqW4 : PhysicalWindow.Request := ⟨bankP4 220000, 411, 4, 2, 513962, 2⟩
def reqD4 : PhysicalWindow.Request := ⟨bankP4 600000, 564, 4, 2, 513962, 2⟩

theorem cov_W4 : PhysicalWindow.Cover (PhysicalWindow.Triangular reqW4) 2580 2429 [2442, 2482, 2580] :=
  Opt6972FastCover.triangleCover (by decide +kernel)

theorem cov_D4 : PhysicalWindow.Cover (PhysicalWindow.Triangular reqD4) 2580 2429 [2442, 2482, 2580] :=
  Opt6972FastCover.triangleCover (by decide +kernel)

theorem avoiding_either (req : PhysicalWindow.Request) (ends : List ℕ)
    (hr : P3_7_1.BankOK req.bank)
    (hsl : req.slope = 2)
    (hJ : req.shape.J < 131071 - 2580)
    (hU : req.shape.U < K1.p)
    (hw : Lower6960.HelperSource.WidthGuard req.bank 179662 2429 req.reserve)
    (hres : 2 * req.reserve ≤ req.shape.B)
    (hcov : PhysicalWindow.Cover (PhysicalWindow.Triangular req) 2580 2429 ends)
    {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G₁ G₂ : Jet} (M₁ : HelperPhysicalModel.Model Crt G₁) (M₂ : HelperPhysicalModel.Model Crt G₂)
    (irr₁ : Irreducible G₁) (irr₂ : Irreducible G₂)
    (cop : IsRelPrime G₁ G₂)
    (sl₁ : G₁.natDegree = 1) (sl₂ : G₂.natDegree = 1)
    (us₁ : UsesSeed G₁) (us₂ : UsesSeed G₂)
    (hdeg : req.jet ≤ jetDegree G₁ + jetDegree G₂)
    (hwt : req.weight ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₁.raw +
        RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M₂.raw)
    (hseed : req.seed ≤ seedDegree G₁ + seedDegree G₂) :
    (∃ Q ∈ evaluated Crt word req.shape (req.top h - 1), ¬ G₁ ∣ Q) ∨
    (∃ Q ∈ evaluated Crt word req.shape (req.top h - 1), ¬ G₂ ∣ Q) := by
  by_contra hboth
  push Not at hboth
  obtain ⟨all₁, all₂⟩ := hboth
  obtain ⟨a, b, ha, hb, hble, htri⟩ := PhysicalWindow.covered hcov lo hi
  have hp : 0 < h := by omega
  have hl : h ≤ 131070 := by omega
  have hwide := Lower6960.HelperSource.width_at_height req.bank 179662 2429 h req.reserve
    lo (hi.trans (by decide)) hres hw
  have hnz : 0 < req.top h := (Nat.zero_le _).trans_lt hwide
  have hpos := PhysicalWindow.triangle_positive req hp ha hb (hJ.trans_le (by omega)) (by omega) htri
  have dg : req.jet ≤ jetDegree (G₁ * G₂) := by
    rw [jetDegree_mul irr₁.ne_zero irr₂.ne_zero]; exact hdeg
  have ds : req.slope ≤ (G₁ * G₂).natDegree := by
    rw [hsl, natDegree_mul irr₁.ne_zero irr₂.ne_zero, sl₁, sl₂]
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
      · apply RectangularHelperShift.common_power hp hW Crt word req.shape _ irr₁ (by omega) us₁ hU _ P hP
        rw [RectangularHelperShift.all_axes]; exact all₁
      · apply RectangularHelperShift.common_power hp hW Crt word req.shape _ irr₂ (by omega) us₂ hU _ P hP
        rw [RectangularHelperShift.all_axes]; exact all₂

private theorem raw_wt_ge_of_jet {h : ℕ} {D : PoleData h} {Crt : CRTLift D}
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (hi : h ≤ 2580)
    (sl : G.natDegree = 1) (ha : 2 ≤ jetDegree G) :
    2 * (131071 - 2580) - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw := by
  have h1 := HelperWeightCap.weight_lower M irr.ne_zero (131071 - h) (by omega)
  rw [sl] at h1
  have hmono : (131071 - 2580) * jetDegree G ≤ (131071 - h) * jetDegree G :=
    Nat.mul_le_mul_right _ (by omega)
  have h2 : (131071 - 2580) * 2 ≤ (131071 - 2580) * jetDegree G := Nat.mul_le_mul_left _ ha
  omega

theorem avoiding_W4 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G₁ G₂ : Jet} (M₁ : HelperPhysicalModel.Model Crt G₁) (M₂ : HelperPhysicalModel.Model Crt G₂)
    (irr₁ : Irreducible G₁) (irr₂ : Irreducible G₂) (cop : IsRelPrime G₁ G₂)
    (sl₁ : G₁.natDegree = 1) (sl₂ : G₂.natDegree = 1)
    (us₁ : UsesSeed G₁) (us₂ : UsesSeed G₂)
    (j₁ : 2 ≤ jetDegree G₁) (j₂ : 2 ≤ jetDegree G₂)
    (s₁ : 1 ≤ seedDegree G₁) (s₂ : 1 ≤ seedDegree G₂) :
    (∃ Q ∈ evaluated Crt word reqW4.shape (reqW4.top h - 1), ¬ G₁ ∣ Q) ∨
    (∃ Q ∈ evaluated Crt word reqW4.shape (reqW4.top h - 1), ¬ G₂ ∣ Q) :=
  avoiding_either reqW4 [2442, 2482, 2580] (bankP4_ok 220000) rfl (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard reqW4; decide +kernel) (by decide) cov_W4
    lo hi Crt word M₁ M₂ irr₁ irr₂ cop sl₁ sl₂ us₁ us₂
    (by change 4 ≤ jetDegree G₁ + jetDegree G₂; omega)
    (by
      have w1 := raw_wt_ge_of_jet M₁ irr₁ hi sl₁ j₁
      have w2 := raw_wt_ge_of_jet M₂ irr₂ hi sl₂ j₂
      change 513962 ≤ _; omega)
    (by change 2 ≤ seedDegree G₁ + seedDegree G₂; omega)

theorem avoiding_D4 {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G₁ G₂ : Jet} (M₁ : HelperPhysicalModel.Model Crt G₁) (M₂ : HelperPhysicalModel.Model Crt G₂)
    (irr₁ : Irreducible G₁) (irr₂ : Irreducible G₂) (cop : IsRelPrime G₁ G₂)
    (sl₁ : G₁.natDegree = 1) (sl₂ : G₂.natDegree = 1)
    (us₁ : UsesSeed G₁) (us₂ : UsesSeed G₂)
    (j₁ : 2 ≤ jetDegree G₁) (j₂ : 2 ≤ jetDegree G₂)
    (s₁ : 1 ≤ seedDegree G₁) (s₂ : 1 ≤ seedDegree G₂) :
    (∃ Q ∈ evaluated Crt word reqD4.shape (reqD4.top h - 1), ¬ G₁ ∣ Q) ∨
    (∃ Q ∈ evaluated Crt word reqD4.shape (reqD4.top h - 1), ¬ G₂ ∣ Q) :=
  avoiding_either reqD4 [2442, 2482, 2580] (bankP4_ok 600000) rfl (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard reqD4; decide +kernel) (by decide) cov_D4
    lo hi Crt word M₁ M₂ irr₁ irr₂ cop sl₁ sl₂ us₁ us₂
    (by change 4 ≤ jetDegree G₁ + jetDegree G₂; omega)
    (by
      have w1 := raw_wt_ge_of_jet M₁ irr₁ hi sl₁ j₁
      have w2 := raw_wt_ge_of_jet M₂ irr₂ hi sl₂ j₂
      change 513962 ≤ _; omega)
    (by change 2 ≤ seedDegree G₁ + seedDegree G₂; omega)

end
end Koala6978.Band2429.PairBanks
