import ProximityPrize.SubmissionLower.Closed7101
import ProximityPrize.SubmissionLower.CellsD7101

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
theorem limitD (hr : Fits r (pts g t)) (hc : Rest7101.Cut (pts g t) (pts g u) 21 3 1 h)
    {v : Forms} (hv : Slab7101.Block 135 (pts g u) v) :
    v.totalDegree + 5*weightedTotalDegree Fin.val v ≤ 57 := by
  have ht := weight v
  have hz0 : weightedTotalDegree Fin.val v < 0 ∨ v.totalDegree < 45 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hv (by decide) (by decide) priceD0 (by decide) (Nat.le_of_not_lt h₁))
  have hz3 : weightedTotalDegree Fin.val v < 3 ∨ v.totalDegree < 38 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hv (by decide) (by decide) priceD3 (by decide) (Nat.le_of_not_lt h₁))
  have hz5 : weightedTotalDegree Fin.val v < 5 ∨ v.totalDegree < 32 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hv (by decide) (by decide) priceD5 (by decide) (Nat.le_of_not_lt h₁))
  have hz6 : weightedTotalDegree Fin.val v < 6 ∨ v.totalDegree < 28 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hv (by decide) (by decide) priceD6 (by decide) (Nat.le_of_not_lt h₁))
  have hz7 : weightedTotalDegree Fin.val v < 7 ∨ v.totalDegree < 23 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hv (by decide) (by decide) priceD7 (by decide) (Nat.le_of_not_lt h₁))
  have hz8 : weightedTotalDegree Fin.val v < 8 ∨ v.totalDegree < 16 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hv (by decide) (by decide) priceD8 (by decide) (Nat.le_of_not_lt h₁))
  have hz9 : weightedTotalDegree Fin.val v < 9 ∨ v.totalDegree < 7 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hv (by decide) (by decide) priceD9 (by decide) (Nat.le_of_not_lt h₁))
  have hz10 : weightedTotalDegree Fin.val v < 10 ∨ v.totalDegree < 0 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hv (by decide) (by decide) priceD10 (by decide) (Nat.le_of_not_lt h₁))
  omega

theorem branchD (hg : Glen7101 r g t a) (hd : a ≤ 131072) (ho : Maximal g t 21 h)
    (hh : Slab7101.Block 21 (pts g t) h) (hw : 3 ≤ weightedTotalDegree Fin.val h)
    {y : Forms} (hf : Canvas7101.Bounded g t y) (hdiv : h ∣ y)
    (hq : 1 ≤ h.totalDegree) : (missed g t h).card ≤ 58236190982186135 := by
  have hr := fits hg hd hg.full
  have hs : missed g t h ⊆ t := filter_subset _ _
  have hc := cut hh hw hq
  obtain ⟨v,hv,hu⟩ := block hg hd hs 135 (by decide)
  have hn := limitD hr hc hv
  obtain ⟨p,hp,hpc,hpv⟩ := deepCut hc hr (by decide) deepD (by decide)
  have h1 := MereCount7101.glen_step (l:=21) (b:=1118) (n:=57) hg hd (by decide) (by decide)
    (by decide) (by decide) (by decide) ho hv.1 hn
  obtain ⟨u,hu₀,hcu,huv⟩ := hf.slice hdiv hw hq
  have ht : missed g (missed g t h) v ⊆ missed g t h := filter_subset _ _
  have h2 := MereCount7101.glen_count (l:=135) (b:=181) (k:=201) (e:=106) (n:=248)
    hg hd (ht.trans hs) ht hp hpc (fun z hz => hpv _ ⟨z,ht hz,rfl⟩) hu₀ hcu
    (fun z hz => huv z (ht hz))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) hu (fun z hz => (mem_filter.mp hz).2)
  omega
end Glen7101
end Koala73.Slices.Orbit
end
