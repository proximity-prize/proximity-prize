import ProximityPrize.SubmissionLower.Charge7039
import ProximityPrize.SubmissionLower.Rectangular7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7039.Projection
open MvPolynomial Finset
open Koala7000.IsolatedJet22J (BaseField Poly4 p7000 jetPoint)
open K1 (K)
open Koala7000.Cascade26A
open Koala7000.FloorBeforeFrob
open Koala7000.StaticDiff (IsZFree zCoeff isZFree_zCoeff)
open Koala7014.Bezout4Cap
open Koala7034
open scoped Classical BigOperators

noncomputable section

open Koala7000.MiddleBanks (skewCheck all_rect)
open Koala7000.Plucker (triWeightedAmbient_le_rect)
open Koala6971.Order2 (sourceHasse2)

variable {u del} {M : P1.ModelAt 35289 u del} {Γ : Finset K}
    {F : P1.FamilyAt 178963 M Γ} {p : Poly4}

theorem collectDevice {q : Device} {lo hi : ℕ} (hlo : 391 ≤ M.overhead)
    (hhi : M.overhead ≤ 3509) (hl : lo ≤ M.overhead.toNat) (hh : M.overhead.toNat ≤ hi)
    (hp : proved lo hi q) : seen q (sample M F) := by
  obtain ⟨P,hP,hmem,hv⟩ := all_rect M F (by omega) hhi hl hh hp
  obtain ⟨hd,hc⟩ := sourceToPoly5_caps (triWeightedAmbient_le_rect _ _ _ _ _ _ _ _ hmem)
  refine ⟨sourceToPoly5 P, sourceToPoly5_ne_zero hP,hd,?_,?_⟩
  · intro j
    exact hasCap4_mono (c1 := (cap4OfRow q.r.D q.r.w q.r.t q.r.u,q.A)) ⟨⟨le_rfl,le_rfl,le_rfl,min_le_left _ _⟩,le_rfl⟩ (hc j)
  rintro J ⟨γ,hγ,rfl⟩ i hi r hr
  rw [← sourceToPoly5_hasseZ,← sourceToPoly5_hasseV]
  change MvPolynomial.aeval (jetPoint M F γ)
    (specFrob (sourceToPoly5 (sourceHasse2 1 r (sourceHasse2 0 i P)))) = 0
  rw [aeval_jetPoint_specFrob,hv γ hγ i hi r hr,map_zero]

def rangeTest (lo hi d a0 a1 k : ℕ) (c : Tariff) : Prop :=
  d ≤ 8 ∧ a1 ≤ 490 ∧ goodPrice c ∧
  bill c ⟨spanD d,2,a1,490⟩ ≤ 10 * (k : ℤ) ∧
  ∀ b, 1 ≤ b → b ≤ a1 → ∃ q l h, l ≤ b ∧ b ≤ h ∧ proved lo hi q ∧ passes q c d a0 l h

theorem range_count {a d lo hi a0 a1 k : ℕ} {c : Tariff}
    (hlo : 391 ≤ M.overhead) (hhi : M.overhead ≤ 3509)
    (hl : lo ≤ M.overhead.toNat) (hh : M.overhead.toNat ≤ hi)
    (h : rangeTest lo hi d a0 a1 k c)
    (hp : Pencil p d a) (ha : p.degreeOf 3 = a) (hp0 : 1 ≤ a)
    (hmin : a0 ≤ a) (hmax : a ≤ a1)
    {Δ : Finset K} (hs : Δ ⊆ Γ) (hz : ∀ γ ∈ Δ, eval (jetPoint M F γ) p = 0) :
    Δ.card ≤ k := by
  obtain ⟨hd,ha1,hc,hfee,hrows⟩ := h
  have hw : spanD d ≤ 15 := by unfold spanD;omega
  obtain ⟨P,hP,hcap,hvan⟩ := hp.equation (by omega) M F
  have hsub : box P ≤ ⟨spanD d,2,a1,490⟩ :=
    hcap.trans ⟨le_rfl,le_rfl,hmax,hmax.trans ha1⟩
  suffices hcost : 10 * (Δ.card : ℤ) ≤ bill c (box P) by
    have := hcost.trans ((bill_mono c hsub).trans hfee)
    omega
  refine bill_factors (fun γ => spin (jetPoint M F γ)) (fun γ => eval (jetPoint M F γ) p = 0)
    c hP ?_ hs (fun γ hγ => hvan _ (hs hγ) (hz γ hγ)) hz
  intro f hf hdv S hS hv hv'
  have he := (box_dvd hP hdv).trans hsub
  have hsize : box f ≤ ⟨spanD d,2,490,490⟩ := he.trans ⟨le_rfl,le_rfl,ha1,le_rfl⟩
  by_cases hb : (box f).r = 0 ∨ (box f).a = 0
  · exact boundary M F hlo (by omega) hc hf (hsize.trans ⟨hw,le_rfl,le_rfl,le_rfl⟩) hb hS hv
  push Not at hb
  by_cases hz0 : (box f).b = 0
  · exact reverse_boundary M F hlo (by omega) hc hf
      (hsize.trans ⟨hw.trans (by decide : 15 ≤ 21),(by decide : 2 ≤ 4),le_rfl,le_rfl⟩)
      (by omega) (by omega) hz0 hS hv
  obtain ⟨q,l,e,hb1,hb2,hpq,hcheck⟩ := hrows _ (Nat.one_le_iff_ne_zero.mpr hb.2) he.2.2.1
  exact device_count M F hlo (by omega) hp ha hp0 hmin (hmax.trans ha1) hcheck
    (collectDevice hlo hhi hl hh hpq) hf hsize (Nat.one_le_iff_ne_zero.mpr hb.1)
    (Nat.one_le_iff_ne_zero.mpr hb.2) (by omega) hb1 hb2 hS hv hv'

end
end Koala7039.Projection
