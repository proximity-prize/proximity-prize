import ProximityPrize.SubmissionLower.Closed7101
import ProximityPrize.SubmissionLower.CellsK7101

/- Adapted from eylonyogev’s 71.00 proof for the 178460 agreement threshold. -/
set_option linter.unusedSectionVars false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol Filtration
open LakeCount7101
open Filtration.Third7101
open Power7101 (missed Maximal)
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t u : Finset K} {a k w q N : ℕ}
variable {f h : Forms}

namespace Glen7101
open Rest7101.Glen
theorem limitK (hr : Fits r (pts g t)) (hc : Rest7101.Cut (pts g t) (pts g u) 85 3 1 h)
    {v : Forms} (hv : Slab7101.Block 124 (pts g u) v) :
    v.totalDegree + 5*weightedTotalDegree Fin.val v ≤ 87 := by
  have ht := weight v
  have hz0 : weightedTotalDegree Fin.val v < 0 ∨ v.totalDegree < 63 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hv (by decide) (by decide) priceK0 (by decide) (Nat.le_of_not_lt h₁))
  have hz6 : weightedTotalDegree Fin.val v < 6 ∨ v.totalDegree < 51 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hv (by decide) (by decide) priceK6 (by decide) (Nat.le_of_not_lt h₁))
  have hz8 : weightedTotalDegree Fin.val v < 8 ∨ v.totalDegree < 45 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hv (by decide) (by decide) priceK8 (by decide) (Nat.le_of_not_lt h₁))
  have hz9 : weightedTotalDegree Fin.val v < 9 ∨ v.totalDegree < 42 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hv (by decide) (by decide) priceK9 (by decide) (Nat.le_of_not_lt h₁))
  have hz10 : weightedTotalDegree Fin.val v < 10 ∨ v.totalDegree < 38 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hv (by decide) (by decide) priceK10 (by decide) (Nat.le_of_not_lt h₁))
  have hz11 : weightedTotalDegree Fin.val v < 11 ∨ v.totalDegree < 33 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hv (by decide) (by decide) priceK11 (by decide) (Nat.le_of_not_lt h₁))
  have hz12 : weightedTotalDegree Fin.val v < 12 ∨ v.totalDegree < 27 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hv (by decide) (by decide) priceK12 (by decide) (Nat.le_of_not_lt h₁))
  have hz13 : weightedTotalDegree Fin.val v < 13 ∨ v.totalDegree < 20 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hv (by decide) (by decide) priceK13 (by decide) (Nat.le_of_not_lt h₁))
  have hz14 : weightedTotalDegree Fin.val v < 14 ∨ v.totalDegree < 12 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hv (by decide) (by decide) priceK14 (by decide) (Nat.le_of_not_lt h₁))
  have hz15 : weightedTotalDegree Fin.val v < 15 ∨ v.totalDegree < 3 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hv (by decide) (by decide) priceK15 (by decide) (Nat.le_of_not_lt h₁))
  omega

theorem branchK (hg : Glen7101 r g t a) (hd : a ≤ 131072) (ho : Maximal g t 85 h)
    (hh : Slab7101.Block 85 (pts g t) h) (hw : 3 ≤ weightedTotalDegree Fin.val h)
    {y : Forms} (hf : Canvas7101.Bounded g t y) (hdiv : h ∣ y)
    (hq : 1 ≤ h.totalDegree) : (missed g t h).card ≤ 77342487680478333 := by
  have hr := fits hg hd hg.full
  have hs : missed g t h ⊆ t := filter_subset _ _
  have hc := cut hh hw hq
  obtain ⟨v,hv,hu⟩ := block hg hd hs 124 (by decide)
  have hn := limitK hr hc hv
  obtain ⟨p,hp,hpc,hpv⟩ := deepCut hc hr (by decide) deepK (by decide)
  have h1 := MereCount7101.glen_step (l:=85) (b:=286) (n:=87) hg hd (by decide) (by decide)
    (by decide) (by decide) (by decide) ho hv.1 hn
  obtain ⟨u,hu₀,hcu,huv⟩ := hf.slice hdiv hw hq
  have ht : missed g (missed g t h) v ⊆ missed g t h := filter_subset _ _
  have h2 := MereCount7101.glen_count (l:=124) (b:=197) (k:=172) (e:=132) (n:=248)
    hg hd (ht.trans hs) ht hp hpc (fun z hz => hpv _ ⟨z,ht hz,rfl⟩) hu₀ hcu
    (fun z hz => huv z (ht hz))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) hu (fun z hz => (mem_filter.mp hz).2)
  omega
end Glen7101
end Koala73.Slices.Orbit
end
