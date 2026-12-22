import ProximityPrize.SubmissionLower.Ledger7034
import ProximityPrize.SubmissionLower.Weight7034

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false

namespace Koala7034

noncomputable section
open MvPolynomial Finset
open Koala7000.IsolatedJet22J (BaseField Poly4 p7000 jetPoint)
open K1 (K I)
open K1_14 (L liftPoly)
open scoped Classical BigOperators

open Koala7000.FloorBeforeFrob (hasseZ4 coeff_hasseZ4 hasseZ4_zero σB σB_jetPoint_fixed)
open Koala7000.Cascade26A (prime_not_dvd_hasse pow_dvd_of_forall_hasseZ4_dvd exactClass4)
open Koala7000.StaticDiff (pderivX support_pderivX_subset dX dX_eval dX_C dX_algebraMap dX_pow dX_zero)
open scoped Pointwise

open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct nodeL seedPair MarkResidues residueAt
  otherBlock seedInField)
open Koala6971.Order2 (Source2 RawSource2 TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X hasse2_add
  hasse2_mul hasse2_map hasse2_natDegree_le grade2 jetOrder2 coeffAt2 atPhysical2 physical2
  evalSeedAt evalAt2 sourceHasse2 coeffAt2_sourceHasse2 seedCoeff_coeff_eq forward2Raw)
open Koala7000.TriNodeRank (TriSupport RectParam TriRectAmbient triLayerCount triCount
  triDegreeSum triIndexSum triDegSqSum triRank LocalJet)
open Koala7000.Plucker (jetMon3 triSupportFinset mem_triSupportFinset card_triSupportFinset
  sum_deg_triSupportFinset sum_idx_triSupportFinset sum_degSq_triSupportFinset sourceCoeff2
  forward2Gen sourceHasse2Gen coeff_sourceHasse2Gen SingleSeedSlice SimplePoleKer
  singleLift TriWeightedAmbient triWeightedEligible)
open Koala7000.Anchor25Q (localVal t_pow_dvd_forward2Gen_iff IsPrimitiveX IsOnePole toPoly4 ofPoly4
  isOnePole_ofPoly4 toPoly4_ofPoly4 ofPoly4_toPoly4 gauss_lemma_onePole)
open scoped Polynomial

open Koala7000.Anchor25Q (toPoly5 coeff_toPoly5 coeff_toPoly4 toPoly5_ne_zero)

open Koala7000.Plucker (triWeightedAmbient_le_rect triWeightedAmbient_finite_and_finrank)

open Koala7024.Contact (Factors factors_exist)
open Koala7000.Cascade26A (CancelZ cancelZ_scale hasseZ4_mul_one)

def small : Box := ⟨32,7,10000,118⟩

def side (x : Box) : ℤ := fee x small 64 14

def baseBill (x : Box) : ℤ := tariff x + 1000000000000000 * (x.d : ℤ)

def lateBill (x : Box) : ℤ := baseBill x + 2 * side x + premium x.r

def extra (j : ℕ) : ℤ :=
  if j = 1 then 350000000000000000 else if j = 2 then 175000000000000000 else if j = 3 then 23000000000000000 else 0

lemma extra_nonneg (r : ℕ) : 0 ≤ extra r := by unfold extra;split_ifs <;> decide

lemma side_nonneg {x : Box} (hx : x.r ≤ x.d) : 0 ≤ side x :=
  fee_nonneg hx (by decide : small.r ≤ small.d) (by decide)

lemma base_nonneg (x : Box) : 0 ≤ baseBill x := by unfold baseBill tariff;positivity

lemma late_upper {x : Box} (hx : x ≤ small) :
    lateBill x ≤ tariff x + 652000000000000000 := by
  have h : side x ≤ side small := fee_mono_left hx (by decide : small.r ≤ small.d) (by decide)
  have hs : side small ≤ 36000000000000000 := by decide
  have hd : x.d ≤ 32 := hx.1
  unfold lateBill baseBill premium
  split_ifs <;> omega

lemma late_step (x y : Box) (hr : 1 ≤ x.r) :
    lateBill y + baseBill x + 2*side x + extra (x+y).r ≤ lateBill (x+y) := by
  have h : premium y.r + extra (x+y).r ≤ premium (x+y).r := by
    simp only [Box.add_eq,premium,extra]
    split_ifs <;> omega
  have hb : baseBill (x+y) = baseBill x + baseBill y := by
    simp only [baseBill,tariff,Box.add_eq,Nat.cast_add]
    ring
  have hs : side (x+y) = side x + side y := fee_add _ _ _ _ _
  unfold lateBill
  rw [hb,hs]
  omega

/-- Required bounds on the price of a new partner. Only factors removed in this step
pay this price. When the product has slope degree one it is a single moving prime. -/
structure Rates (x y : Box) : Prop where
  amax : x.d * y.a ≤ 2100000000
  dmax : x.d + y.d ≤ 279
  rmax : x.r + y.r ≤ 65
  rd : y.r ≤ y.d
  ok : ∀ z : Box, z ≤ x → z.r ≤ z.d → 1 ≤ z.r → z.d-z.r ≤ x.d-x.r → (x.r = 1 → z = x) →
    fee z y (x.d+y.d+1) (x.r+y.r+1) ≤ baseBill z + extra x.r

def Offers {u del} (M : P1.ModelAt 35523 u del) {Γ : Finset K}
    (F : P1.FamilyAt 178846 M Γ) (P : Poly4) : Prop :=
  ∃ g : Poly4, ¬ P ∣ g ∧
    (box g ≤ small ∨ ∃ y : Box, box g ≤ y ∧ Rates (box P) y) ∧
    ∀ γ ∈ Γ, eval (labelJet M F γ) P = 0 → eval (labelJet M F γ) (hasseZ4 1 P) ≠ 0 →
      eval (labelJet M F γ) g = 0

def LastStep {u del} (M : P1.ModelAt 35523 u del) {Γ : Finset K}
    (F : P1.FamilyAt 178846 M Γ) : Prop :=
  ∀ P : Source2, Prim P → CancelZ (toBase P) → mov (toBase P) → box (toBase P) ≤ small →
    ht (131071 + M.overhead.toNat) P ≤ 4600000 → Offers M F (toBase P)

def LastHeight {u del} (M : P1.ModelAt 35523 u del) (R : Poly4) : Prop :=
  ∀ P : Source2, Prim P → (toBase P)^6 ∣ R → ht (131071 + M.overhead.toNat) P ≤ 4600000

lemma base_scaled {u del} (M : P1.ModelAt 35523 u del) {Γ : Finset K}
    (F : P1.FamilyAt 178846 M Γ) {P : Poly4} {c : BaseField} (hc : c ≠ 0)
    (h : Offers M F (MvPolynomial.C c * P)) : Offers M F P := by
  obtain ⟨g,hg,hy,hv⟩ := h
  have hu : IsUnit (MvPolynomial.C c : Poly4) := (isUnit_iff_ne_zero.mpr hc).map _
  rw [scal_box _ hc] at hy
  refine ⟨g,(fun hd => hg ((show MvPolynomial.C c * P ∣ P by simpa using mul_dvd_mul (show _ ∣ (1 : Poly4) from hu.dvd) (dvd_refl P)).trans hd)),hy,?_⟩
  intro γ hγ hp hn
  apply hv _ hγ
  · rw [map_mul,hp,mul_zero]
  rw [Koala7000.FloorBeforeFrob.hasseZ4_mul_of_isZFree 1 (Koala7000.StaticDiff.isZFree_C c),
    map_mul,eval_C]
  exact mul_ne_zero hc hn

lemma side_count {u del} (M : P1.ModelAt 35523 u del) {Γ : Finset K}
    (F : P1.FamilyAt 178846 M Γ) (hlo : 3695 ≤ M.overhead) (hhi : M.overhead ≤ 4431)
    {p g : Poly4} (hp : Irreducible p) (hg : ¬ p ∣ g) (hx : box p ≤ small) (hy : box g ≤ small)
    {Δ : Finset K} (hs : Δ ⊆ Γ)
    (hv : ∀ γ ∈ Δ, eval (labelJet M F γ) p = 0)
    (hw : ∀ γ ∈ Δ, eval (labelJet M F γ) g = 0) :
    10 * (Δ.card : ℤ) ≤ side (box p) := by
  have hd : (box p).d ≤ 32 := hx.1
  have hr : (box p).r ≤ 7 := hx.2.1
  have ha : (box p).a ≤ 10000 := hx.2.2.1
  refine pair_count M F hlo hhi hp hg le_rfl hy (Box.rd p)
    (by decide : 14 ≤ 64) (by decide) (by decide) (by decide)
    (by dsimp [small];omega) (by dsimp [small];omega) (ha.trans_lt (by decide)) ?_ hs hv hw
  exact (Nat.add_le_add (Nat.mul_le_mul_left _ ha) (Nat.mul_le_mul_right _ hd)).trans_lt (by decide)

lemma rate_count {u del} (M : P1.ModelAt 35523 u del) {Γ : Finset K}
    (F : P1.FamilyAt 178846 M Γ) (hlo : 3695 ≤ M.overhead) (hhi : M.overhead ≤ 4431)
    {p g : Poly4} (hp : Irreducible p) (hg : ¬ p ∣ g)
    {x y : Box} (hx : x ≤ small) (hz : box p ≤ x) (hxr : x.r ≤ x.d) (hpr : 1 ≤ (box p).r)
    (hrest : (box p).d-(box p).r ≤ x.d-x.r)
    (he : x.r = 1 → box p = x) (hy : box g ≤ y) (hr : Rates x y)
    {Δ : Finset K} (hs : Δ ⊆ Γ)
    (hv : ∀ γ ∈ Δ, eval (labelJet M F γ) p = 0)
    (hw : ∀ γ ∈ Δ, eval (labelJet M F γ) g = 0) :
    10 * (Δ.card : ℤ) ≤ baseBill (box p) + extra x.r := by
  have hd : (box p).d ≤ 32 := (hz.trans hx).1
  have ha : (box p).a ≤ 10000 := (hz.trans hx).2.2.1
  refine le_trans ?_ (hr.ok _ hz (Box.rd p) hpr hrest he)
  obtain ⟨ham,hdm,hrm,hyr,_⟩ := hr
  have h1 := hz.1
  have h2 := hz.2.1
  refine pair_count M F hlo hhi hp hg le_rfl hy (Box.rd p) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (ha.trans_lt (by decide)) ?_ hs hv hw
  exact (Nat.add_le_add (Nat.mul_le_mul (show y.d ≤ 279 by omega) ha)
    ((Nat.mul_le_mul_right y.a h1).trans ham)).trans_lt (by decide)

end
end Koala7034
