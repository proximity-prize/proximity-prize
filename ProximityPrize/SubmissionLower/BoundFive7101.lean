import ProximityPrize.SubmissionLower.RowsFive7101
import ProximityPrize.SubmissionLower.Closed7101

/- Adapted from eylonyogev’s 71.00 proof for the 178460 agreement threshold. -/
set_option linter.unusedSectionVars false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2400000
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
theorem branchFive (hg : Glen7101 r g t a) (hd : a ≤ 131072)
    (hh : Slab7101.Block 0 (pts g t) h) (hw : 5 ≤ weightedTotalDegree Fin.val h)
    (hq : 2 ≤ h.totalDegree) : (missed g t h).card ≤ 6667281993396363 := by
  have hr := fits hg hd hg.full
  have hs : missed g t h ⊆ t := filter_subset _ _
  have hc := cut hh hw hq
  obtain ⟨p,hp,hpc,hpv⟩ := deepCut hc hr (by decide) deepFive (by decide)
  obtain ⟨v,hv,hu⟩ := Slab7101.maximal (by decide : 344 ≤ 1800) hp
    ⟨hpc.1.mono (by decide),hpc.2.mono (by decide)⟩
    (fun x hx => thick_anti _ (by decide : 344+1 ≤ 413+1) (hpv x hx))
  have hdeg : v.totalDegree ≤ 44 := by
    by_contra! hbad
    exact banCut hr hc hv (by decide) (by decide) priceFive0 (by decide) (Nat.zero_le _) hbad
  have hwt : weightedTotalDegree Fin.val v ≤ 2 := by
    by_contra! hbad
    have := weight v
    exact banCut hr hc hv (by decide) (by decide) priceFive3 (by decide) hbad (by omega)
  have h1 := LakeCount7101.first (N:=200000000000000) g (missed g t h) hv.1 hdeg hwt
    (fun {u} hsub hl {p} => narrow hg hd (hsub.trans hs) hl)
  obtain ⟨f,hf⟩ := Canvas7101.delta_jet hg hd
  have hdiv : h ∣ f := hh.first (by decide) f ⟨hf.box.1.mono (by decide),hf.box.2.mono (by decide)⟩
    (fun _ hz => thick_one.mpr (hf.on _ hz))
  obtain ⟨u,hu₀,hcu,huv⟩ := hf.slice hdiv hw hq
  have ht : missed g (missed g t h) v ⊆ missed g t h := filter_subset _ _
  have h2 := MereCount7101.tight (l:=344) (b:=72) (k:=413) (e:=32) (n:=237)
    hg hd (ht.trans hs) ht hp hpc (fun z hz => hpv _ ⟨z,ht hz,rfl⟩) hu₀ hcu
    (fun z hz => huv z (ht hz))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) 
    hu (fun z hz => (mem_filter.mp hz).2)
  omega

theorem five (hg : Glen7101 r g t a) (hd : a ≤ 131072)
    (hh : Slab7101.Block 0 (pts g t) h) (hw : weightedTotalDegree Fin.val h = 5)
    (hq : h.totalDegree = 2) : t.card ≤ 12000000000000000 := by
  have h1 := LakeCount7101.first (N:=4000000000000000) g t hh.1 hq.le hw.le
    (fun {u} hs hl {p} => quad hg hd hs hl)
  have h2 := branchFive hg hd hh hw.ge hq.ge
  omega
end Glen7101
end Koala73.Slices.Orbit
end
