import ProximityPrize.SubmissionLower.Plan107
import ProximityPrize.SubmissionLower.Structural107
import ProximityPrize.SubmissionLower.Switch107
import ProximityPrize.SubmissionLower.Quad107
import ProximityPrize.SubmissionLower.FourthPay107
import ProximityPrize.SubmissionLower.Linear107
import ProximityPrize.SubmissionLower.Plain107
import ProximityPrize.SubmissionLower.Reserve107
import ProximityPrize.SubmissionLower.SimpleGuard107
import ProximityPrize.SubmissionLower.Simple107
import ProximityPrize.SubmissionLower.SmoothSeven107
import ProximityPrize.SubmissionLower.SmoothFive107
import ProximityPrize.SubmissionLower.Steady107
import ProximityPrize.SubmissionLower.Odd107
import ProximityPrize.SubmissionLower.Slateord7_10
import ProximityPrize.SubmissionLower.LowRows107
import ProximityPrize.SubmissionLower.Cover14N15
import ProximityPrize.SubmissionLower.Cover14N14
import ProximityPrize.SubmissionLower.Cover14N13
import ProximityPrize.SubmissionLower.Cover14N12
import ProximityPrize.SubmissionLower.Cover14N11
import ProximityPrize.SubmissionLower.Cover14N10
import ProximityPrize.SubmissionLower.Cover14N9
import ProximityPrize.SubmissionLower.Cover14N8
import ProximityPrize.SubmissionLower.Cover14N7
import ProximityPrize.SubmissionLower.Cover14N6
import ProximityPrize.SubmissionLower.Cover14N5
import ProximityPrize.SubmissionLower.Cover14N4
import ProximityPrize.SubmissionLower.Cover14N3
import ProximityPrize.SubmissionLower.Cover14N2
import ProximityPrize.SubmissionLower.Cover14N1
import ProximityPrize.SubmissionLower.Cover14N0
import ProximityPrize.SubmissionLower.Band107
import ProximityPrize.SubmissionLower.Price107
import ProximityPrize.SubmissionLower.Guard107
import ProximityPrize.SubmissionLower.LinearMotion107
import ProximityPrize.SubmissionLower.PairOrder107
import ProximityPrize.SubmissionLower.Windows107
import ProximityPrize.SubmissionLower.VaultFees107
import ProximityPrize.SubmissionLower.TiltCost7113
import ProximityPrize.SubmissionLower.FourthVault107
import ProximityPrize.SubmissionLower.Vault107
import ProximityPrize.SubmissionLower.FourthMotion107
import ProximityPrize.SubmissionLower.FastTilt107
import ProximityPrize.SubmissionLower.Newton107
import ProximityPrize.SubmissionLower.HaltTwelveCore
import ProximityPrize.SubmissionLower.WideRows
import ProximityPrize.SubmissionLower.FlexibleHalt
import ProximityPrize.SubmissionLower.TiltRank7113
import ProximityPrize.SubmissionLower.PeakLinearBand7114
import ProximityPrize.SubmissionLower.PeakRemainder7114
import ProximityPrize.SubmissionLower.PeakLightBase7114
import ProximityPrize.SubmissionLower.PeakLow7114
import ProximityPrize.SubmissionLower.PeakLegacy7114
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
noncomputable section
namespace Aster71.Tests
open Layers Raw Census
theorem priceSeventeen :
    565800000000000*firstCost 16 4 + discard 17 6 ≤ (income 17 6 : ℚ) := by
  have h : 565800000000000*180*(6*16*4^2)+fee 17 6 17 6 ≤
      720*income 17 6+565800000000000*180*(3*4^3) := by decide +kernel
  have hh := graph_cleared h
  push_cast at hh
  unfold firstCost
  norm_num at hh ⊢
  exact hh
end Aster71.Tests

namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Tests Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k E : Type} [Field k] [Field E] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [CharP E 2130706433] [Infinite E]
  {fam : Family} {y : K → Coord → E} {R H : Form k}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)

theorem PrimeCase.close_seventeen (hh : PrimeCase fam y R H)
    (table : Concrete k fam y) (seed : Seed fam y R)
    (hi : Raw.index H = 6) (hb : H.totalDegree = 17)
    (ht : Clipped.endWeight (toE H) ≤ 1)
    (hd : pderiv 2 (pderiv 3 (toE H)) = 0) : False := by

  obtain hf := hh.full.graph_countC table (hh.toAtom.short seed)
    (show Raw.index H = 4+2 from hi) (show 16≤17 by decide)
    (by decide) (by decide) ht hd (by omega) (by decide)
    (show firstCost 16 4 ≤ firstCost 16 4 from le_rfl)
  rw [hi,hb] at hf
  apply hh.large.not_ge
  rw [hb,hi]
  exact (Nat.cast_le (α:=ℚ)).mp (hf.trans (by simpa only [Nat.cast_ofNat] using priceSeventeen))

end Aster71.Contact

namespace Peak7114Low
open ProximityPrize.Benchmark Aster71 Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Aster71.Raw Aster71.Tests Aster71.Contact Aster71.Layers
open scoped Classical
local notation "baseK" => AlgebraicClosure K
local notation "extK" => FractionRing (Polynomial baseK)
local notation "embedK" => algebraMap K baseK
local notation "sitesK" => fieldJet extK embedK


open Aster71.Swell Aster71.Bevel

/-- The quadratic case has only two pair weights. In the linear case,
the index and total degree determine whether the mixed derivative vanishes. -/
def FormCases (H : Form baseK) : Prop :=
  (Clipped.endWeight H = 2 ∧ 6 ≤ Raw.index H ∧
    (DoubleCut.topPair H = 2 ∨ DoubleCut.topPair H = 3)) ∨
  (Clipped.endWeight H ≤ 1 ∧ (Raw.index H = 6 → H.totalDegree ≤ 16) ∧
    (Raw.mixedLead extK H ↔ Raw.index H = 5 ∨ (Raw.index H = 6 ∧ H.totalDegree ≤ 16)))

theorem form_cases {f : Family} {D : Polynomial baseK}
    {R H : Form baseK} (g : Inlet embedK f R extK) (hh : PrimeCase f (sitesK f) R H)
    (hi : Restricted H D.natDegree) : FormCases H := by
  let _ : CharP baseK 2130706433 := charP_of_injective_ringHom (algebraMap K baseK).injective 2130706433
  let _ : CharP extK 2130706433 :=
    charP_of_injective_ringHom (lifted extK (F:=baseK)).injective 2130706433
  let _ : Infinite extK := Infinite.of_injective (algebraMap (Polynomial baseK) extK)
    (IsFractionRing.injective ..)
  have hp := hi.1.1
  unfold Pending at hp
  have hu : Raw.index H ≤ 7 := by omega
  have ht : 3 * Clipped.endWeight H ≤ Raw.index H := by
    have he : Clipped.endWeight H ≤ Raw.index H / 3 := by
      refine Finset.sup_le fun x hx => ?_
      have hx' : Contact.ord x ≤ Raw.index H := Finset.le_sup (f:=Finsupp.weight Fin.val) hx
      rw [Clipped.tag_eq]
      rw [Contact.ord_eq] at hx'
      omega
    omega
  by_cases h : Clipped.endWeight H = 2
  · have hl : 2 ≤ DoubleCut.topPair H := by
      refine h.ge.trans ?_
      refine Finset.sup_le fun x hx => ?_
      have hx' : Finsupp.weight DoubleCut.tag x ≤ DoubleCut.topPair H :=
        Finset.le_sup (f:=Finsupp.weight DoubleCut.tag) hx
      rw [Clipped.tag_eq]
      rw [DoubleCut.tag_eq] at hx'
      omega
    have hr : DoubleCut.topPair H ≤ 3 := by
      refine Finset.sup_le fun x hx => ?_
      have hx' : Contact.ord x ≤ Raw.index H := Finset.le_sup (f:=Finsupp.weight Fin.val) hx
      rw [DoubleCut.tag_eq]
      rw [Contact.ord_eq] at hx'
      omega
    exact .inl ⟨h,by omega,by omega⟩
  have h₀ : Clipped.endWeight H ≤ 1 := by omega
  have ht' : Clipped.endWeight (MvPolynomial.map (algebraMap (Polynomial baseK) extK) H) ≤ 1 := by
    rw [Clipped.base_top]
    exact h₀
  refine .inr ⟨h₀,?_,?_,?_⟩
  · intro h₆
    by_contra! hb
    have he : H.totalDegree = 17 := by omega
    obtain ⟨table⟩ := g.table
    refine hh.close_seventeen table g.seed h₆ he ht' ?_
    by_contra hm
    exact hi.2.2.2 (.inl ⟨h₆,he⟩) ⟨ht',hm⟩
  · intro hm
    have hlin : ¬linearCase H.totalDegree (Raw.index H) :=
      fun he => hi.2.2.2 he ⟨ht',hm⟩
    unfold linearCase at hlin
    omega
  · rintro (h₅ | ⟨h₆,hb⟩)
    · exact hh.mixed h₅
    intro he
    obtain ⟨table⟩ := g.table
    exact hh.close_sixteen table g.seed h₆ (by omega) hb ht' he

def SplitResidual : Prop :=
  ∀ {f : Family} {D : Polynomial baseK} {S : Banner.Axis baseK} {R H : Form baseK},
    Swell.Trace embedK f D S → Inlet embedK f R extK → PrimeCase f (sitesK f) R H →
      Restricted H D.natDegree → FormCases H → False

theorem residual_of_split (done : SplitResidual) : Residual := by
  intro f D S R H τ g hh hi
  exact done τ g hh hi (form_cases g hh hi)

end Peak7114Low
end


noncomputable section
namespace Peak7114Low
open ProximityPrize.Benchmark Aster71 Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Aster71.Raw Aster71.Tests Aster71.Contact Aster71.Layers
open Aster71.Swell Aster71.Bevel MvPolynomial
open scoped Classical
local notation "baseK" => AlgebraicClosure K
local notation "extK" => FractionRing (Polynomial baseK)
local notation "embedK" => algebraMap K baseK
local notation "sitesK" => fieldJet extK embedK

theorem sevenFloor14 {b : ℕ} (hl : 14≤b) (hr : b≤17) :
    (b=14 ∧ newFloor b 7=4) ∨ (15≤b ∧ newFloor b 7=5) := by
  interval_cases b <;> decide +kernel

theorem close14 : SplitResidual := by
  intro f D S R H τ g hh hi hc
  let _ : CharP baseK 2130706433 := charP_of_injective_ringHom (algebraMap K baseK).injective 2130706433
  let _ : CharP extK 2130706433 :=
    charP_of_injective_ringHom (lifted extK (F:=baseK)).injective 2130706433
  let _ : Infinite extK := Infinite.of_injective (algebraMap (Polynomial baseK) extK)
    (IsFractionRing.injective ..)
  let P := MvPolynomial.map (algebraMap (Polynomial baseK) extK) H
  obtain ⟨⟨hp,hl,hr,_⟩,hs,hwidth,_⟩ := hi
  have hcases := hp
  unfold Pending at hcases
  have hu : Raw.index H≤7 := by clear * - hcases;omega
  have hgate := priceGate14 hcases
  let v := topSlope H-H.totalDegree
  have hdg : topSlope H=H.totalDegree+v := (Nat.add_sub_of_le (slope_range H).1).symm
  have hv : v≤Raw.index H := by have := (slope_range H).2; omega
  have hdegree := pairDegree14 H
  have hmax := pairHigh14 hu
  rcases hc with ⟨ht,hu',hp'⟩|⟨ht,hb,hm⟩
  · have hmin : 2≤Bevel.topPair H := by
      change 2≤DoubleCut.topPair H
      omega
    have card : Flight14 H.totalDegree (Raw.index H) (Bevel.topPair H) 2 := by
      rcases hcases with ⟨he,_⟩|⟨he,h₁,h₂⟩|⟨he,h₁,h₂⟩
      · omega
      · rw [he]
        exact plan_quad6 h₁ h₂ hmin hmax hdegree
      rw [he]
      exact plan_quad7 h₁ h₂ hmin hmax hdegree
    exact τ.routeQuad14 g hh hgate hu ht hdg hl hr (card v hv hs)
  change newFloor H.totalDegree (Raw.index H) < Banner.width P at hwidth
  have hw : Banner.width P ≤ Raw.index H := (Banner.width_bound P).trans hh.full.index.le
  rcases hcases with ⟨he,hb'⟩|⟨he,h₁,h₂⟩|⟨he,h₁,h₂⟩
  · have low : 5≤Banner.width P := Plane.mixed_width (hh.mixed he)
    have card : Plain14 H.totalDegree (Raw.index H) := by rw [he,hb'];exact route_five5_15_3
    exact τ.routePlain14 g hh hgate (Or.inl ⟨he,hb'⟩) ht
      (Or.inl ⟨le_antisymm (hw.trans he.le) low,Or.inl he⟩) hdg hl hr (card v hv hs)
  · have hi₆ := hb he
    have hmix : pderiv 2 (pderiv 3 P)≠0 := hm.mpr (Or.inr ⟨he,hi₆⟩)
    have hmin := (mixedIndex14 hmix).2
    change 2≤Bevel.topPair (MvPolynomial.map (algebraMap (Polynomial baseK) extK) H) at hmin
    rw [SlopeTrim.base_pair] at hmin
    have card : Flight14 H.totalDegree (Raw.index H) (Bevel.topPair H) 1 := by
      rw [he]
      exact plan_lin6 h₁ hi₆ hmin hmax hdegree
    exact τ.routeLin14 g hh hgate he ht hmix hdg hl hr (card v hv hs)
  have hnomix : pderiv 2 (pderiv 3 P)=0 := by
    by_contra hn
    have := hm.mp hn
    omega
  by_cases hh₁ : H.totalDegree≤13
  · exact smallSeven14 g hh he h₁ hh₁ ht hnomix
  have h₃ : 14≤H.totalDegree := by omega
  have top : Clipped.endWeight P≤1 := (Clipped.base_top _).le.trans ht
  have w₆ : Banner.width P≤6 := noMixed14 (hh.full.index.trans he) top hnomix
  have card : Plain14 H.totalDegree (Raw.index H) := by rw [he];exact plan_seven h₃ h₂
  rw [he] at hwidth
  have w := sevenFloor14 h₃ h₂
  have hh' : (Banner.width P=5 ∧ (Raw.index H=5 ∨ H.totalDegree≤14)) ∨
      (Banner.width P=6 ∧ Raw.index H=7) := by
    clear * - he w hwidth w₆
    omega
  exact τ.routePlain14 g hh hgate (Or.inr ⟨he,h₃,h₂⟩) ht hh' hdg hl hr (card v hv hs)
end Peak7114Low
end

namespace ProximityPrize.Benchmark
open Atlas71.Physical.Mixed.Numeric

open Koala73.Protocol Aster71 Aster71.Raw Aster71.Tests Aster71.Contact Aster71.Layers in
theorem transfer7114 : Peak7114Low.Transfer := by
  let k := AlgebraicClosure Koala73.Protocol.K
  let E := FractionRing (Polynomial k)
  let _ : CharP k 2130706433 := charP_of_injective_ringHom (algebraMap Koala73.Protocol.K k).injective 2130706433
  let _ : CharP E 2130706433 :=
    charP_of_injective_ringHom (lifted E (F:=k)).injective 2130706433
  let _ : Infinite E := Infinite.of_injective (algebraMap (Polynomial k) E)
    (IsFractionRing.injective ..)
  intro f R H D S τ src fit rich band bound
  exact Aster71.Contact.relayTransfer (ρ:=algebraMap Koala73.Protocol.K k) (E:=E) Aster71.Contact.relayCards τ src fit rich band bound

theorem lower7115 : GoalPacket7101.ExcludeAt 250220000000000000 1 1007 :=
  Peak7114Low.lower transfer7114
    (Peak7114Low.finish (Peak7114Low.remaining_of_interior (Peak7114Low.interior_of_residual
      (Peak7114Low.residual_of_split Peak7114Low.close14))))

theorem upper7115 : GoalPacket7101.ExcludeAt 264940000000000000 1008 5485 := by
  have col : Reported72 := reported (group_allocated (classified_groups (shaped finalShape)))
  have closed : ¬ Peak7114 := no_peak (peak_report (peak_of_groups (groups_of_axes peakAxes)))
  intro r g t B V F a w c n u lo hi
  exact closed (reduce_peak col c n u (by omega) (by omega) hi)

theorem candidate : ProtocolClaim 7115 102 319 :=
  Koala7101.join_at 1007 Koala7101.Protocol.scalar_list lower7115 upper7115

end ProximityPrize.Benchmark
