import ProximityPrize.SubmissionLower.Closed7101
import ProximityPrize.SubmissionLower.CellsL7101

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
theorem limitL (hr : Fits r (pts g t)) (hc : Rest7101.Cut (pts g t) (pts g u) 0 3 5 h)
    {v : Forms} (hv : Slab7101.Block 133 (pts g u) v) :
    v.totalDegree + 5*weightedTotalDegree Fin.val v ≤ 27 := by
  have ht := weight v
  have hz0 : weightedTotalDegree Fin.val v < 0 ∨ v.totalDegree < 22 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hv (by decide) (by decide) priceL0 (by decide) (Nat.le_of_not_lt h₁))
  have hz2 : weightedTotalDegree Fin.val v < 2 ∨ v.totalDegree < 17 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hv (by decide) (by decide) priceL2 (by decide) (Nat.le_of_not_lt h₁))
  have hz3 : weightedTotalDegree Fin.val v < 3 ∨ v.totalDegree < 13 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hv (by decide) (by decide) priceL3 (by decide) (Nat.le_of_not_lt h₁))
  have hz4 : weightedTotalDegree Fin.val v < 4 ∨ v.totalDegree < 8 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hv (by decide) (by decide) priceL4 (by decide) (Nat.le_of_not_lt h₁))
  have hz5 : weightedTotalDegree Fin.val v < 5 ∨ v.totalDegree < 0 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hv (by decide) (by decide) priceL5 (by decide) (Nat.le_of_not_lt h₁))
  omega

theorem branchL (hg : Glen7101 r g t a) (hd : a ≤ 131072) (ho : Maximal g t 0 h)
    (hh : Slab7101.Block 0 (pts g t) h) (hw : 3 ≤ weightedTotalDegree Fin.val h)
    {y : Forms} (hf : Canvas7101.Bounded g t y) (hdiv : h ∣ y)
    (hq : 5 ≤ h.totalDegree) : (missed g t h).card ≤ 45228611312466060 := by
  have hr := fits hg hd hg.full
  have hs : missed g t h ⊆ t := filter_subset _ _
  have hc := cut hh hw hq
  obtain ⟨v,hv,hu⟩ := block hg hd hs 133 (by decide)
  have hn := limitL hr hc hv
  obtain ⟨p,hp,hpc,hpv⟩ := deepCut hc hr (by decide) deepL (by decide)
  have h1 := MereCount7101.glen_step (l:=0) (b:=24583) (n:=27) hg hd (by decide) (by decide)
    (by decide) (by decide) (by decide) ho hv.1 hn
  obtain ⟨u,hu₀,hcu,huv⟩ := hf.slice hdiv hw hq
  have ht : missed g (missed g t h) v ⊆ missed g t h := filter_subset _ _
  have h2 := MereCount7101.glen_count (l:=133) (b:=184) (k:=242) (e:=80) (n:=244)
    hg hd (ht.trans hs) ht hp hpc (fun z hz => hpv _ ⟨z,ht hz,rfl⟩) hu₀ hcu
    (fun z hz => huv z (ht hz))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) hu (fun z hz => (mem_filter.mp hz).2)
  omega
end Glen7101
end Koala73.Slices.Orbit
end
