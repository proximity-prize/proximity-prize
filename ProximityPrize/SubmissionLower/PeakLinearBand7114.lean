import ProximityPrize.SubmissionLower.PeakFive7115
import ProximityPrize.SubmissionLower.PeakRemainder7114
import ProximityPrize.SubmissionLower.PeakBands7115
set_option linter.all false

set_option autoImplicit false

namespace Aster71.Banner

open MvPolynomial

theorem width_five {E : Type} [Field E] {F : MvPolynomial (Fin 4) E}
    (hw : width F = 5) : Clipped.endWeight F ≤ 1 ∧ pderiv 2 (pderiv 3 F) ≠ 0 := by
  classical
  constructor
  · refine Finset.sup_le fun x hx => ?_
    have ht : tail x ≤ width F := Koala73.Loom.highest scale F _ hx
    rw [Clipped.tag_eq]
    rw [tail_eq, hw] at ht
    omega
  · have hn : F ≠ 0 := by
      rintro rfl
      simp [width, weightedTotalDegree] at hw
    obtain ⟨x, hx, hs⟩ := F.support.exists_mem_eq_sup (support_nonempty.mpr hn)
      (fun y => Finsupp.weight scale y)
    have ht : tail x = 5 := by
      simpa only [width, weightedTotalDegree, hs, tail] using hw
    rw [tail_eq] at ht
    have hx₂ : x 2 = 1 := by omega
    have hx₃ : x 3 = 1 := by omega
    let y := x - (Finsupp.single 2 1 + Finsupp.single 3 1)
    have hle : Finsupp.single (2 : Fin 4) (1 : ℕ) + Finsupp.single 3 1 ≤ x := by
      intro i
      fin_cases i <;> simp [Finsupp.add_apply, hx₂, hx₃]
    have hy : y + Finsupp.single 2 1 + Finsupp.single 3 1 = x := by
      rw [add_assoc]
      exact tsub_add_cancel_of_le hle
    have hy₂ : y 2 = 0 := by
      simp [y, Finsupp.tsub_apply, hx₂]
    have hy₃ : (y + Finsupp.single 2 1 : Fin 4 →₀ ℕ) 3 = 0 := by
      simp [y, Finsupp.add_apply, Finsupp.tsub_apply, hx₃]
    have hc : (pderiv 2 (pderiv 3 F)).coeff y = F.coeff x := by
      rw [coeff_pderiv, coeff_pderiv, hy, hy₂, hy₃]
      simp
    intro hz
    rw [hz] at hc
    exact (MvPolynomial.mem_support_iff.mp hx) hc.symm

end Aster71.Banner

set_option maxHeartbeats 36000000
set_option maxRecDepth 36000
noncomputable section
namespace Peak7114Low
open ProximityPrize.Benchmark Aster71 Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Aster71.Raw Aster71.Tests Aster71.Contact Aster71.Layers
open scoped Classical
local notation "baseK" => AlgebraicClosure K
local notation "extK" => FractionRing (Polynomial baseK)
local notation "embedK" => algebraMap K baseK
local notation "sitesK" => fieldJet extK embedK


open Aster71.Swell Aster71.Bevel

abbrev commonSlope (b u g : ℕ) : Prop :=
  (b = 15 ∧ u = 5 ∧ g = 0) ∨
  (b = 15 ∧ u = 5 ∧ g = 1) ∨
  (b = 15 ∧ u = 5 ∧ g = 2) ∨
  (b = 15 ∧ u = 5 ∧ g = 5) ∨
  (b = 17 ∧ u = 6 ∧ g = 0) ∨
  (b = 17 ∧ u = 6 ∧ g = 6) ∨
  (b = 16 ∧ u = 7 ∧ g = 7) ∨
  (b = 17 ∧ u = 7 ∧ g = 0) ∨
  (b = 17 ∧ u = 7 ∧ g = 1) ∨
  (b = 17 ∧ u = 7 ∧ g = 6) ∨
  (b = 17 ∧ u = 7 ∧ g = 7)

def excludedSlope (b u g : ℕ) : Prop :=
  (b=15 ∧ u=5 ∧ g=4) ∨ commonSlope b u g

theorem slope_plan {b u v : ℕ} (h : commonSlope b u v) :
    FlexiblePlan b u u (131071*b) (altEnd b u) v := by
  rcases h with
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩
  · exact slope_5_15_0
  · exact slope_5_15_1
  · exact slope_5_15_2
  · exact slope_5_15_5
  · exact slope_6_17_0
  · exact slope_6_17_6
  · exact slope_7_16_7
  · exact slope_7_17_0
  · exact slope_7_17_1
  · exact slope_7_17_6
  · exact slope_7_17_7

theorem slope_bound {f : Family} {D : Polynomial baseK} {S : Banner.Axis baseK}
    {R H : Form baseK} (τ : Swell.Trace embedK f D S) (g : Inlet embedK f R extK)
    (hh : PrimeCase f (sitesK f) R H) (hi : Inside H D.natDegree) :
    ¬ excludedSlope H.totalDegree (Raw.index H) (topSlope H-H.totalDegree) := by
  let _ : CharP baseK 2130706433 := charP_of_injective_ringHom (algebraMap K baseK).injective 2130706433
  let _ : CharP extK 2130706433 :=
    charP_of_injective_ringHom (lifted extK (F:=baseK)).injective 2130706433
  let _ : Infinite extK := Infinite.of_injective (algebraMap (Polynomial baseK) extK)
    (IsFractionRing.injective ..)
  have hu := (Swell.bounds hh.band).2.2.2.1
  rintro (⟨hb,he,hs⟩|he)
  · exact τ.haltFive g hh hb he hs
      (by simpa [hb,he,altStart] using hi.2.1)
      (by simpa [hb,he,altEnd] using hi.2.2.1)
  have hq : measuredWidth H ≤ Raw.index H :=
    (Banner.width_bound _).trans hh.full.index.le
  have hm := altitude_degree (131071+D.natDegree) hh.prime.ne_zero
  exact τ.haltFlexible g hh hu (slope_plan he) hq
    ((Nat.mul_le_mul_right _ (Nat.le_add_right ..)).trans hm) hi.2.2.1 rfl

def newFloor (b u : ℕ) : ℕ :=
  if u = 6 ∧ b = 16 then 3 else
  if u = 6 ∧ b = 17 then 4 else
  if u = 7 ∧ b = 10 then 5 else
  if u = 7 ∧ b = 12 then 4 else
  if u = 7 ∧ b = 13 then 4 else
  if u = 7 ∧ b = 14 then 4 else
  if u = 7 ∧ b = 15 then 5 else
  if u = 7 ∧ b = 16 then 5 else
  if u = 7 ∧ b = 17 then 5 else
  if u = 7 ∧ b = 9 then 6 else
  widthFloor b u

theorem width_union {b u : ℕ} (hp : Pending b u) :
    newFloor b u = widthFloor b u ∨ WidePlan b u (newFloor b u) (131071*b) (altEnd b u) ∨
      (u=7 ∧ (b=15 ∨ b=16) ∧ newFloor b u=5 ∧ widthFloor b u=4) := by
  rcases hp with ⟨rfl,rfl⟩ | ⟨rfl,hl,hr⟩ | ⟨rfl,hl,hr⟩
  · exact .inl rfl
  · interval_cases b
    · exact .inl rfl
    · exact .inl rfl
    · exact .inl rfl
    · exact .inl rfl
    · exact .inl rfl
    · exact .inl rfl
    · exact .inl rfl
    · exact .inl rfl
    · exact .inl rfl
    · exact .inl rfl
    · exact .inl rfl
    · exact .inl rfl
    · exact .inl rfl
    · exact .inl rfl
    · exact .inr (.inl thin_6_16)
    · exact .inr (.inl (WidePlan.of_region thin_6_17))
  · interval_cases b
    · exact .inr (.inl thin_7_9)
    · exact .inr (.inl (WidePlan.of_region thin_7_10))
    · exact .inl rfl
    · exact .inr (.inl (WidePlan.of_region thin_7_12))
    · exact .inr (.inl thin_7_13)
    · exact .inr (.inl (WidePlan.of_region thin_7_14))
    · exact .inr (.inr (by decide))
    · exact .inr (.inr (by decide))
    · exact .inr (.inl (WidePlan.of_region thin_7_17))

def linearCase (b u : ℕ) : Prop :=
  (u = 6 ∧ b = 17) ∨ (u = 7 ∧ 9 ≤ b ∧ b ≤ 17)

theorem linear_plan {b u : ℕ} (h : linearCase b u) :
    LinearBand b u (altEnd b u) := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,hl,hr⟩
  · exact linear_band_6_17
  interval_cases b
  · exact linear_band_7_9
  · exact linear_band_7_10
  · exact linear_band_7_11
  · exact linear_band_7_12
  · exact linear_band_7_13
  · exact linear_band_7_14
  · exact linear_band_7_15
  · exact linear_band_7_16
  · exact linear_band_7_17

open MvPolynomial in
def linearMixed (H : Form baseK) : Prop :=
  let P := MvPolynomial.map (algebraMap (Polynomial baseK) extK) H
  Clipped.endWeight P ≤ 1 ∧ pderiv 2 (pderiv 3 P) ≠ 0

/-- Restrict the unresolved case by the certified slopes and widths.
When the multiplicity estimate applies, rule out linear mixed forms too. -/
def Restricted (H : Form baseK) (h : ℕ) : Prop :=
  Inside H h ∧
  ¬ excludedSlope H.totalDegree (Raw.index H) (topSlope H-H.totalDegree) ∧
  newFloor H.totalDegree (Raw.index H) < measuredWidth H ∧
  (linearCase H.totalDegree (Raw.index H) → ¬ linearMixed H)

def Residual : Prop :=
  ∀ {f : Family} {D : Polynomial baseK} {S : Banner.Axis baseK} {R H : Form baseK},
    Swell.Trace embedK f D S → Inlet embedK f R extK → PrimeCase f (sitesK f) R H →
      Restricted H D.natDegree → False

theorem restricted_of_trace {f : Family} {D : Polynomial baseK} {S : Banner.Axis baseK}
    {R H : Form baseK} (τ : Swell.Trace embedK f D S) (g : Inlet embedK f R extK)
    (hh : PrimeCase f (sitesK f) R H) : Restricted H D.natDegree := by
  let _ : CharP baseK 2130706433 := charP_of_injective_ringHom (algebraMap K baseK).injective 2130706433
  let _ : CharP extK 2130706433 :=
    charP_of_injective_ringHom (lifted extK (F:=baseK)).injective 2130706433
  let _ : Infinite extK := Infinite.of_injective (algebraMap (Polynomial baseK) extK)
    (IsFractionRing.injective ..)
  have hu := (Swell.bounds hh.band).2.2.2.1
  have hi := inside_of_trace τ g hh
  have ex : linearCase H.totalDegree (Raw.index H) → ¬ linearMixed H := by
    intro hc hm
    have h₇ : Raw.index H = 6 ∨ Raw.index H = 7 := hc.imp And.left And.left
    exact τ.haltFlexibleNarrowFour g hh hu h₇ hm.1 hm.2 τ.short (linear_plan hc) hi.2.2.1
  refine ⟨hi,slope_bound τ g hh hi,?_,ex⟩
  rcases width_union hi.1 with he | hp | ⟨hu',hb,hn,ho⟩
  · rw [he]
    exact hi.2.2.2
  · by_contra! hw
    have hm := altitude_degree (131071+D.natDegree) hh.prime.ne_zero
    exact τ.haltWide g hh hu hp hw ((Nat.mul_le_mul_right _ (Nat.le_add_right ..)).trans hm)
      hi.2.2.1
  · have hw := hi.2.2.2
    by_contra! he
    have hw' : measuredWidth H=5 := by omega
    exact ex (.inr ⟨hu',by omega,by omega⟩) (Banner.width_five hw')

theorem interior_of_residual (done : Residual) : Interior := by
  intro f D S R H τ g hh _
  exact done τ g hh (restricted_of_trace τ g hh)

end Peak7114Low
end
