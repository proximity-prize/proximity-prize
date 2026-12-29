import ProximityPrize.SubmissionLower.RegionEight7115
import ProximityPrize.SubmissionLower.QuadEight7115
import ProximityPrize.SubmissionLower.Structural107
import ProximityPrize.SubmissionLower.PeakRegions7115
import ProximityPrize.SubmissionLower.Quad18Low
import ProximityPrize.SubmissionLower.PeakLow7114
import ProximityPrize.SubmissionLower.PeakExtended7114
import ProximityPrize.SubmissionLower.PeakVariableHalt7114
import ProximityPrize.SubmissionLower.PeakVariableSeven18
import ProximityPrize.SubmissionLower.QuickOrdinary
import ProximityPrize.SubmissionLower.RowNodes
set_option Elab.async false
set_option linter.all false
section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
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

/-- The degree and index pairs passed to the regional exclusions. -/
def Pending (b u : ℕ) : Prop :=
  (u = 5 ∧ b = 15) ∨ (u = 6 ∧ 2 ≤ b ∧ b ≤ 17) ∨ (u = 7 ∧ 9 ≤ b ∧ b ≤ 17)

def Remaining : Prop :=
  ∀ {f : Family} {D : Polynomial baseK} {S : Banner.Axis baseK} {R H : Form baseK},
    Swell.Trace embedK f D S → Inlet embedK f R extK → PrimeCase f (sitesK f) R H →
      Pending H.totalDegree (Raw.index H) → False


end Peak7114Low
end
end
section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
namespace Aster71.Bevel
open Swell

def LowRegionSlope18 (v last : ℕ) := RegionSlopePlan 18 7 6 2359278 last v v

private def linear18_low_nodes : List Node := unpackNodes 1692 0 1 21 100 1692 36804411 0x33fe37cfd8a33fdd3cfd7033fd6bcfd5533fcf9cfd3833fc81cfd1933fc01cfcf7b3fb75cfcd433fae3cfcadb3fa41cfc8433f997cfc57b3f8dbcfc27b3f813cfbf333f739cfbba33f64dcfb7cb3f54bcfb3933f431cfaefb3f2fbcfa9f33f1a9c9692b16abfc53c8b1418bc4905b11481c3d40b0e32dc3057b0ad05c2225b07167c1280302f93c01342fdf7cbefd66f8ea2bda80ef3498bc2b56ed002ba814ee5f42b8a2f6de078b6881ed5162b426f6caf5cb173f6bf73cae6166b254eaadf16a3526a6d9de9219aa23b567e49a9ce9766773096c6564d1708fb0b62ea9c87842e0b9707e1b3de349c7351edb53b26709f58105459303d467c049c34505c6438d944bf72426a40c2ce7c00000400000 []
private theorem linear18_low_card : NarrowFour 18 7 329922 145071 1763051 4897 277811500530841662732943 := by
  have hp : pageMix 18 7 329922 145071 1763051 4897 0 35965585 linear18_low_nodes=true := by decide +kernel
  refine narrowFourCard hp (by decide) (by decide) (by decide) ?_
  intro q hq ht
  interval_cases q <;> decide +kernel

private theorem linear18_low_funds : Coverage 18 7 329922 145071 145071 145071 7 7 1763051 4897 277811500530841662732943 2359278 2487484 0 7 :=
  agree (xs:=[⟨314673,4921,2487483,396081540711534004949,0⟩]) (by decide +kernel)
theorem linear18_low : LinearBand 18 7 2487484 :=
  SizedCoverage.of_card linear18_low_card linear18_low_funds

private def region18_low4_nodes : List Node := unpackNodes 1692 0 1 21 100 1692 36804411 0x33fe37cfd8a33fdd3cfd7033fd6bcfd5533fcf9cfd3833fc81cfd1933fc01cfcf7b3fb75cfcd433fae3cfcadb3fa41cfc8433f997cfc57b3f8dbcfc27b3f813cfbf333f739cfbba33f64dcfb7cb3f54bcfb3933f431cfaefb3f2fbcfa9f33f1a9c9692b16abfc53c8b1418bc4905b11481c3d40b0e32dc3057b0ad05c2225b07167c1280302f93c01342fdf7cbefd66f8ea2bda80ef3498bc2b56ed002ba814ee5f42b8a2f6de078b6881ed5162b426f6caf5cb173f6bf73cae6166b254eaadf16a3526a6d9de9219aa23b567e49a9ce9766773096c6564d1708fb0b62ea9c87842e0b9707e1b3de349c7351edb53b26709f58105459303d467c049c34505c6438d944bf72426a40c2ce7c00000400000 []
private theorem region18_low4_card : RegionCard 18 7 6 329922 145071 1763051 4897 332131563667352988974349 := by
  have hp : pageMix 18 7 329922 145071 1763051 4897 0 35965585 region18_low4_nodes=true := by decide +kernel
  refine plainRegion hp (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem region18_low4_funds : Coverage 18 7 329922 145071 145071 145071 7 7 1763051 4897 332131563667352988974349 2359278 2458271 4 4 :=
  agree (xs:=[⟨312124,4923,2458270,387664901074281133984,54881⟩]) (by decide +kernel)
theorem region18_low4 : LowRegionSlope18 4 2458271 :=
  SizedCoverage.of_card region18_low4_card region18_low4_funds

private def region18_low5_nodes : List Node := unpackNodes 1692 0 1 21 100 1692 36804411 0x33fe37cfd8a33fdd3cfd7033fd6bcfd5533fcf9cfd3833fc81cfd1933fc01cfcf7b3fb75cfcd433fae3cfcadb3fa41cfc8433f997cfc57b3f8dbcfc27b3f813cfbf333f739cfbba33f64dcfb7cb3f54bcfb3933f431cfaefb3f2fbcfa9f33f1a9c9692b16abfc53c8b1418bc4905b11481c3d40b0e32dc3057b0ad05c2225b07167c1280302f93c01342fdf7cbefd66f8ea2bda80ef3498bc2b56ed002ba814ee5f42b8a2f6de078b6881ed5162b426f6caf5cb173f6bf73cae6166b254eaadf16a3526a6d9de9219aa23b567e49a9ce9766773096c6564d1708fb0b62ea9c87842e0b9707e1b3de349c7351edb53b26709f58105459303d467c049c34505c6438d944bf72426a40c2ce7c00000400000 []
private theorem region18_low5_card : RegionCard 18 7 6 329922 145071 1763051 4897 332131563667352988974349 := by
  have hp : pageMix 18 7 329922 145071 1763051 4897 0 35965585 region18_low5_nodes=true := by decide +kernel
  refine plainRegion hp (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem region18_low5_funds : Coverage 18 7 329922 145071 145071 145071 7 7 1763051 4897 332131563667352988974349 2359278 2487484 5 5 :=
  agree (xs:=[⟨311999,4913,2475357,387677508272559093425,61673⟩,⟨312742,4897,2487483,390804224348633595795,53958⟩]) (by decide +kernel)
theorem region18_low5 : LowRegionSlope18 5 2487484 :=
  SizedCoverage.of_card region18_low5_card region18_low5_funds


end Aster71.Bevel
end

set_option Elab.async false
set_option linter.all false
section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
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

open Aster71.Step14

private theorem endWeight_seven (H : Form baseK) (hu : Raw.index H = 7) :
    Aster71.Clipped.endWeight H ≤ 2 := by
  refine Finset.sup_le fun x hx => ?_
  have ho : Contact.ord x ≤ Raw.index H := Finset.le_sup (f:=Finsupp.weight Fin.val) hx
  rw [Contact.ord_eq,hu] at ho
  rw [Aster71.Clipped.tag_eq]
  omega

private theorem pair_of_width_seven (H : Form baseK) (hu : Raw.index H = 7)
    (hw : Banner.width (MvPolynomial.map (algebraMap (Polynomial baseK) extK) H) = 7) :
    Bevel.topPair H = 3 := by
  refine le_antisymm (Swell.pairHigh14 hu.le) ?_
  by_contra! hi
  have hx : Banner.width (MvPolynomial.map (algebraMap (Polynomial baseK) extK) H) ≤ 6 := by
    refine Finset.sup_le fun x hx => ?_
    rw [base_support] at hx
    have ho : Contact.ord x ≤ Raw.index H := Finset.le_sup (f:=Finsupp.weight Fin.val) hx
    have hq : Finsupp.weight Aster71.DoubleCut.tag x ≤ Bevel.topPair H :=
      Finset.le_sup (f:=Finsupp.weight Aster71.DoubleCut.tag) hx
    rw [Contact.ord_eq,hu] at ho
    rw [Aster71.DoubleCut.tag_eq] at hq
    change Banner.tail x ≤ 6
    rw [Banner.tail_eq]
    omega
  omega

private theorem reject_seven18_low {f : Family} {D : Polynomial baseK} {S : Banner.Axis baseK}
    {R H : Form baseK} (τ : Swell.Trace embedK f D S) (g : Inlet embedK f R extK)
    (hh : PrimeCase f (sitesK f) R H) (hb : H.totalDegree=18) (hu : Raw.index H=7)
    {v last : ℕ} (hv : topSlope H-H.totalDegree=v)
    (hr : altitude (131071+D.natDegree) H < last) (hlast : last≤2487484)
    (hp : LowRegionSlope18 v last) (hquad : Ready14 18 7 3 2 v 2359278 last) : False := by
  let _ : CharP baseK 2130706433 := charP_of_injective_ringHom (algebraMap K baseK).injective 2130706433
  let _ : CharP extK 2130706433 :=
    charP_of_injective_ringHom (lifted extK (F:=baseK)).injective 2130706433
  let _ : Infinite extK := Infinite.of_injective (algebraMap (Polynomial baseK) extK)
    (IsFractionRing.injective ..)
  let F := MvPolynomial.map (algebraMap (Polynomial baseK) extK) H
  have hmin := altitude_degree (131071+D.natDegree) hh.prime.ne_zero
  rw [hb] at hmin
  have hlo : 2359278 ≤ altitude (131071+D.natDegree) H := by omega
  have hu₁₂ : Raw.index H ≤ 12 := by omega
  have ⟨hs₀,_⟩ := slope_range H
  have hs : topSlope H=H.totalDegree+v := by omega
  by_cases hw : Banner.width F ≤ 6
  · exact τ.haltRegionSlope (g₀:=v) (g₁:=v) (Q:=6) (i:=2359278) (j:=last)
      g hh hu₁₂ (by simpa only [LowRegionSlope18,hb,hu] using hp) hw hlo hr hv.ge hv.le
  have hidx : Census.idx F = 7 := hh.full.index.trans hu
  have hw₇ : Banner.width F = 7 := by
    have := Banner.width_bound F
    omega
  have ht₀ := endWeight_seven H hu
  by_cases ht₁ : Aster71.Clipped.endWeight H ≤ 1
  · have ht : Aster71.Clipped.endWeight F ≤ 1 := (Aster71.Clipped.base_top H).le.trans ht₁
    have hmix : MvPolynomial.pderiv 2 (MvPolynomial.pderiv 3 F) ≠ 0 := fun he =>
      hw (Swell.noMixed14 hidx ht he)
    exact τ.haltFlexibleNarrowFour g hh hu₁₂ (.inr hu) ht hmix τ.short
      (by simpa only [hb,hu] using linear18_low) (hr.trans_le hlast)
  have ht₂ : Aster71.Clipped.endWeight H = 2 := by omega
  have hpair := pair_of_width_seven H hu hw₇
  refine τ.routeQuad14 g hh ?_ hu.le ht₂ hs hlo hr ?_
  · rw [hb,hu]
    decide
  simpa only [hb,hu,hpair] using hquad

private theorem reject_eight {f : Family} {D : Polynomial baseK} {S : Banner.Axis baseK}
    {R H : Form baseK} (τ : Swell.Trace embedK f D S) (g : Inlet embedK f R extK)
    (hh : PrimeCase f (sitesK f) R H) (hb : H.totalDegree=8) (hu : Raw.index H=7)
    (high : FlexibleCoverage 8 7 1600000 2675011 0 7)
    (reg : RegionPlan 8 7 6 1048568 1600000)
    (linear : LinearBand 8 7 1600000)
    (quad : ∀ {v : ℕ}, v ≤ 7 → Ready14 8 7 3 2 v 1048568 1600000) : False := by
  let _ : CharP baseK 2130706433 := charP_of_injective_ringHom (algebraMap K baseK).injective 2130706433
  let _ : CharP extK 2130706433 :=
    charP_of_injective_ringHom (lifted extK (F:=baseK)).injective 2130706433
  let _ : Infinite extK := Infinite.of_injective (algebraMap (Polynomial baseK) extK)
    (IsFractionRing.injective ..)
  let F := MvPolynomial.map (algebraMap (Polynomial baseK) extK) H
  have hmin := altitude_degree (131071+D.natDegree) hh.prime.ne_zero
  rw [hb] at hmin
  have hlo : 1048568 ≤ altitude (131071+D.natDegree) H := by omega
  have hu₁₂ : Raw.index H ≤ 12 := by omega
  let L := altitude (131071+D.natDegree) H
  let v := topSlope H-H.totalDegree
  have ⟨hs₀,hs₁⟩ := slope_range H
  have hs : topSlope H=H.totalDegree+v := by omega
  have hv : v≤7 := by omega
  by_cases hr : L < 1600000
  case neg =>
    have hT : L ≤ (H.totalDegree+Raw.index H)*178334 := by
      by_contra! he
      exact hh.high.not_ge (Inlet.tall_cost hh.toRich g
        ((Nat.mul_le_mul_left _ (by decide : 178324 ≤ 178334)).trans he.le)
        ((Nat.add_le_add_left τ.short 131071).trans (by decide)) τ.fits).le
    rw [hb,hu] at hT
    exact τ.haltAtPoint g hh hu₁₂
      (by simpa only [L,v,hb,hu] using high D.natDegree L v τ.short hmin (by omega) (by omega) (Nat.zero_le _) hv)
  by_cases hw : Banner.width F ≤ 6
  · exact τ.haltRegion (Q:=6) (i:=1048568) (j:=1600000)
      g hh hu₁₂ (by simpa only [hb,hu] using reg) hw hlo hr
  have hidx : Census.idx F = 7 := hh.full.index.trans hu
  have hw₇ : Banner.width F = 7 := by
    have := Banner.width_bound F
    omega
  have ht₀ := endWeight_seven H hu
  by_cases ht₁ : Aster71.Clipped.endWeight H ≤ 1
  · have ht : Aster71.Clipped.endWeight F ≤ 1 := (Aster71.Clipped.base_top H).le.trans ht₁
    have hmix : MvPolynomial.pderiv 2 (MvPolynomial.pderiv 3 F) ≠ 0 := fun he =>
      hw (Swell.noMixed14 hidx ht he)
    exact τ.haltFlexibleNarrowFour g hh hu₁₂ (.inr hu) ht hmix τ.short
      (by simpa only [hb,hu] using linear) hr
  have ht₂ : Aster71.Clipped.endWeight H = 2 := by omega
  have hpair := pair_of_width_seven H hu hw₇
  refine τ.routeQuad14 g hh ?_ hu.le ht₂ hs hlo hr ?_
  · rw [hb,hu]
    decide
  simpa only [hb,hu,hpair] using quad hv

theorem pending_of_trace {f : Family} {D : Polynomial baseK} {S : Banner.Axis baseK}
    {R H : Form baseK} (τ : Swell.Trace embedK f D S) (g : Inlet embedK f R extK)
    (hh : PrimeCase f (sitesK f) R H) :
    Pending H.totalDegree (Raw.index H) := by
  let _ : CharP baseK 2130706433 := charP_of_injective_ringHom (algebraMap K baseK).injective 2130706433
  let _ : CharP extK 2130706433 :=
    charP_of_injective_ringHom (lifted extK (F:=baseK)).injective 2130706433
  let _ : Infinite extK := Infinite.of_injective (algebraMap (Polynomial baseK) extK)
    (IsFractionRing.injective ..)
  have hu := (Swell.bounds hh.band).2.2.2.1
  rcases ordinary_split hh.band with hp | hp
  · exact (τ.haltAtHeight g hh hu
      (fun L v hmin hmax hv => hp _ L v τ.short hmin hmax hv)).elim
  rcases hp with h₅ | h₆ | ⟨he,hl,hr⟩
  · exact .inl h₅
  · exact .inr (.inl h₆)
  by_cases h₈ : H.totalDegree = 8
  · exact (reject_eight τ g hh h₈ he eight_ordinary eight_region eight_linear eight_quad).elim
  have hl : 9 ≤ H.totalDegree := by omega
  by_cases hb : H.totalDegree ≤ 17
  · exact .inr (.inr ⟨he,hl,hb⟩)
  have hb₁ : H.totalDegree = 18 := by omega
  let L := altitude (131071+D.natDegree) H
  let v := topSlope H-H.totalDegree
  by_cases h4 : v=4 → 2458271≤L
  · by_cases h5 : v=5 → 2487484≤L
    · have hd : (131071+D.natDegree)*18 ≤ L := by
        simpa only [L,hb₁] using altitude_degree (131071+D.natDegree) hh.prime.ne_zero
      have hT : L ≤ (H.totalDegree+Raw.index H)*178334 := by
        by_contra! he
        exact hh.high.not_ge (Inlet.tall_cost hh.toRich g
          (by
            exact (Nat.mul_le_mul_left _ (by decide : 178324 ≤ 178334)).trans he.le)
          ((Nat.add_le_add_left τ.short 131071).trans (by decide)) τ.fits).le
      have hv : v ≤ 7 := by
        have := (slope_range H).2
        omega
      rw [hb₁,he] at hT
      exact (τ.haltAtPoint g hh hu
        (by simpa only [v,L,hb₁,he] using plan_flex_7_18_point D.natDegree L v τ.short hd hT hv h4 h5)).elim
    · push Not at h5
      exact (reject_seven18_low τ g hh hb₁ he h5.1 h5.2 le_rfl region18_low5 ready18_low5).elim
  · push Not at h4
    exact (reject_seven18_low τ g hh hb₁ he h4.1 h4.2 (by decide) region18_low4 ready18_low4).elim

theorem finish (close : Remaining) : PrimeExclusion := by
  intro f D S R H τ g hh
  exact close τ g hh (pending_of_trace τ g hh)

end Peak7114Low
end
end
section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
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

def altStart (b u : ℕ) : ℕ :=
  if u = 6 ∧ b = 2 then 461530 else
  if u = 6 ∧ b = 3 then 434406 else
  131071*b

def altEnd (b u : ℕ) : ℕ :=
  if u = 5 ∧ b = 15 then 2044000 else
  if u = 6 ∧ b = 2 then 1387000 else
  if u = 6 ∧ b = 3 then 1482000 else
  if u = 6 ∧ b = 4 then 1597000 else
  if u = 6 ∧ b = 5 then 1624000 else
  if u = 6 ∧ b = 6 then 1717000 else
  if u = 6 ∧ b = 7 then 1765000 else
  if u = 6 ∧ b = 8 then 1810000 else
  if u = 6 ∧ b = 9 then 1900000 else
  if u = 6 ∧ b = 10 then 1951000 else
  if u = 6 ∧ b = 11 then 1994000 else
  if u = 6 ∧ b = 12 then 2076000 else
  if u = 6 ∧ b = 13 then 2128000 else
  if u = 6 ∧ b = 14 then 2174000 else
  if u = 6 ∧ b = 15 then 2276000 else
  if u = 6 ∧ b = 16 then 2310000 else
  if u = 6 ∧ b = 17 then 2348000 else
  if u = 7 ∧ b = 9 then 1633000 else
  if u = 7 ∧ b = 10 then 1771000 else
  if u = 7 ∧ b = 11 then 1928000 else
  if u = 7 ∧ b = 12 then 1980000 else
  if u = 7 ∧ b = 13 then 2104000 else
  if u = 7 ∧ b = 14 then 2154000 else
  if u = 7 ∧ b = 15 then 2235000 else
  if u = 7 ∧ b = 16 then 2316000 else
  if u = 7 ∧ b = 17 then 2390000 else
  (b+u)*178334+1

def widthFloor (b u : ℕ) : ℕ :=
  if u = 6 ∧ b = 17 then 3 else
  if u = 7 ∧ b = 9 then 5 else
  if u = 7 ∧ b = 10 then 4 else
  if u = 7 ∧ b = 11 then 4 else
  if u = 7 ∧ b = 12 then 3 else
  if u = 7 ∧ b = 13 then 3 else
  if u = 7 ∧ b = 14 then 3 else
  if u = 7 ∧ b = 15 then 4 else
  if u = 7 ∧ b = 16 then 4 else
  if u = 7 ∧ b = 17 then 4 else
  2

theorem regions {b u : ℕ} (hp : Pending b u) :
    WidePlan b u u (altEnd b u) ((b+u)*178334+1) ∧
    (altStart b u = 131071*b ∨ RegionPlan b u u (131071*b) (altStart b u)) ∧
    (widthFloor b u < start u ∨ RegionPlan b u (widthFloor b u) (131071*b) (altEnd b u)) := by
  rcases hp with ⟨rfl,rfl⟩ | ⟨rfl,hl,hr⟩ | ⟨rfl,hl,hr⟩
  · exact ⟨WidePlan.of_region region_upper_5_15, .inl rfl, .inl (by decide +kernel)⟩
  · interval_cases b
    · exact ⟨WidePlan.of_region region_upper_6_2, .inr region_lower_6_2, .inl (by decide +kernel)⟩
    · exact ⟨WidePlan.of_region region_upper_6_3, .inr region_lower_6_3, .inl (by decide +kernel)⟩
    · exact ⟨WidePlan.of_region region_upper_6_4, .inl rfl, .inl (by decide +kernel)⟩
    · exact ⟨WidePlan.of_region region_upper_6_5, .inl rfl, .inl (by decide +kernel)⟩
    · exact ⟨WidePlan.of_region region_upper_6_6, .inl rfl, .inl (by decide +kernel)⟩
    · exact ⟨WidePlan.of_region region_upper_6_7, .inl rfl, .inl (by decide +kernel)⟩
    · exact ⟨WidePlan.of_region region_upper_6_8, .inl rfl, .inl (by decide +kernel)⟩
    · exact ⟨WidePlan.of_region region_upper_6_9, .inl rfl, .inl (by decide +kernel)⟩
    · exact ⟨WidePlan.of_region region_upper_6_10, .inl rfl, .inl (by decide +kernel)⟩
    · exact ⟨WidePlan.of_region region_upper_6_11, .inl rfl, .inl (by decide +kernel)⟩
    · exact ⟨WidePlan.of_region region_upper_6_12, .inl rfl, .inl (by decide +kernel)⟩
    · exact ⟨WidePlan.of_region region_upper_6_13, .inl rfl, .inl (by decide +kernel)⟩
    · exact ⟨WidePlan.of_region region_upper_6_14, .inl rfl, .inl (by decide +kernel)⟩
    · exact ⟨WidePlan.of_region region_upper_6_15, .inl rfl, .inl (by decide +kernel)⟩
    · exact ⟨WidePlan.of_region region_upper_6_16, .inl rfl, .inl (by decide +kernel)⟩
    · exact ⟨WidePlan.of_region region_upper_6_17, .inl rfl, .inr region_width_6_17⟩
  · interval_cases b
    · exact ⟨region_upper_7_9, .inl rfl, .inr region_width_7_9⟩
    · exact ⟨WidePlan.of_region region_upper_7_10, .inl rfl, .inr region_width_7_10⟩
    · exact ⟨WidePlan.of_region region_upper_7_11, .inl rfl, .inr region_width_7_11⟩
    · exact ⟨WidePlan.of_region region_upper_7_12, .inl rfl, .inr region_width_7_12⟩
    · exact ⟨WidePlan.of_region region_upper_7_13, .inl rfl, .inr region_width_7_13⟩
    · exact ⟨WidePlan.of_region region_upper_7_14, .inl rfl, .inr region_width_7_14⟩
    · exact ⟨WidePlan.of_region region_upper_7_15, .inl rfl, .inr region_width_7_15⟩
    · exact ⟨WidePlan.of_region region_upper_7_16, .inl rfl, .inr region_width_7_16⟩
    · exact ⟨WidePlan.of_region region_upper_7_17, .inl rfl, .inr region_width_7_17⟩

def measuredWidth (H : Form baseK) : ℕ :=
  Banner.width (MvPolynomial.map (algebraMap (Polynomial baseK) extK) H)

/-- An unresolved prime must lie in a specific half-open altitude interval
and exceed the certified width threshold for its total degree and index. -/
def Inside (H : Form baseK) (h : ℕ) : Prop :=
  Pending H.totalDegree (Raw.index H) ∧
  altStart H.totalDegree (Raw.index H) ≤ altitude (131071+h) H ∧
  altitude (131071+h) H < altEnd H.totalDegree (Raw.index H) ∧
  widthFloor H.totalDegree (Raw.index H) < measuredWidth H

def Interior : Prop :=
  ∀ {f : Family} {D : Polynomial baseK} {S : Banner.Axis baseK} {R H : Form baseK},
    Swell.Trace embedK f D S → Inlet embedK f R extK → PrimeCase f (sitesK f) R H →
      Inside H D.natDegree → False

theorem inside_of_trace {f : Family} {D : Polynomial baseK} {S : Banner.Axis baseK}
    {R H : Form baseK} (τ : Swell.Trace embedK f D S) (g : Inlet embedK f R extK)
    (hh : PrimeCase f (sitesK f) R H) : Inside H D.natDegree := by
  let _ : CharP baseK 2130706433 := charP_of_injective_ringHom (algebraMap K baseK).injective 2130706433
  let _ : CharP extK 2130706433 :=
    charP_of_injective_ringHom (lifted extK (F:=baseK)).injective 2130706433
  let _ : Infinite extK := Infinite.of_injective (algebraMap (Polynomial baseK) extK)
    (IsFractionRing.injective ..)
  have hu := (Swell.bounds hh.band).2.2.2.1
  have hp := pending_of_trace τ g hh
  obtain ⟨upper,lower,width⟩ := regions hp
  let d := 131071+D.natDegree
  have hd : d ≤ 132078 := (Nat.add_le_add_left τ.short 131071).trans (by decide)
  have hm := altitude_degree d hh.prime.ne_zero
  have hlo : 131071*H.totalDegree ≤ altitude d H :=
    (Nat.mul_le_mul_right _ (Nat.le_add_right ..)).trans hm
  have htop : altitude d H < (H.totalDegree+Raw.index H)*178334+1 := by
    by_contra! he
    exact hh.high.not_ge (Inlet.tall_cost hh.toRich g
      (by
        exact (Nat.mul_le_mul_left _ (by decide : 178324 ≤ 178334)).trans (Nat.le_of_succ_le he))
      hd τ.fits).le
  have hq : measuredWidth H ≤ Raw.index H :=
    (Banner.width_bound _).trans hh.full.index.le
  have hx : altitude d H < altEnd H.totalDegree (Raw.index H) := by
    by_contra! his
    exact τ.haltWide g hh hu upper hq his htop
  refine ⟨hp,?_,hx,?_⟩
  · rcases lower with eq | plan
    · rw [eq]
      exact hlo
    by_contra! hy
    exact τ.haltRegion g hh hu plan hq hlo hy
  · rcases width with hs | plan
    · exact hs.trans_le (full_width hh hu)
    by_contra! hw
    exact τ.haltRegion g hh hu plan hw hlo hx

theorem remaining_of_interior (done : Interior) : Remaining := by
  intro f D S R H τ g hh _
  exact done τ g hh (inside_of_trace τ g hh)

end Peak7114Low
end
end
