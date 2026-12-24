import ProximityPrize.SubmissionLower.Scalar7101
import ProximityPrize.SubmissionLower.Price7101
import ProximityPrize.SubmissionLower.BoundFive7101
import ProximityPrize.SubmissionLower.BoundBB7101
import ProximityPrize.SubmissionLower.BoundCC7101
import ProximityPrize.SubmissionLower.BoundMM7101
import ProximityPrize.SubmissionLower.BoundZZ7101
import ProximityPrize.SubmissionLower.StepG7101
import ProximityPrize.SubmissionLower.StepF7101
import ProximityPrize.SubmissionLower.StepI7101
import ProximityPrize.SubmissionLower.StepA7101
import ProximityPrize.SubmissionLower.StepL7101
import ProximityPrize.SubmissionLower.StepD7101
import ProximityPrize.SubmissionLower.StepK7101
import ProximityPrize.SubmissionLower.StepE7101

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
theorem floor (hg : Glen7101 r g t a) (hd : a ≤ 131072) (hl : 88802302445381819 ≤ t.card) :
    False := by
  have hr := fits hg hd hg.full
  obtain ⟨y,hy₀⟩ := Canvas7101.delta_jet hg hd
  obtain ⟨h₀,hh₀,ho₀⟩ := block hg hd (Subset.refl _) 0 (by decide)
  obtain ⟨h,hh,ho,hdiv⟩ := hy₀.block (by decide) (by decide) hh₀ ho₀
  obtain ⟨ht,h5,hw5,h3,h4⟩ := limitG hr hh
  have hu := weight h
  by_cases hfive : 5 ≤ weightedTotalDegree Fin.val h
  · have := five hg hd hh (by omega) (by have := h5 hfive; omega)
    omega
  have hw4 : weightedTotalDegree Fin.val h ≤ 4 := by omega
  by_cases hx : 4 ≤ weightedTotalDegree Fin.val h
  · by_cases hy : h.totalDegree ≤ 5
    · have h1 := LakeCount7101.first (N:=49300328546250000) g t hh.1 hy hw4
        (fun {u} hs hl {p} => LakeCove7101.delta5_limit hg hd hs hl)
      have h2 := branchBB hg hd hh hx (by omega)
      omega
    by_cases hz : h.totalDegree ≤ 7
    · have h1 := LakeCount7101.first (N:=68991659964750000) g t hh.1 hz hw4
        (fun {u} hs hl {p} => LakeCove7101.glen_restB_limit hg hd hs hl)
      have h2 := branchCC hg hd hh hx (by omega)
      omega
    by_cases h8 : h.totalDegree ≤ 8
    · have h1 := LakeCount7101.first (N:=78837325674000000) g t hh.1 h8 hw4
        (fun {u} hs hl {p} => LakeCove7101.delta8_limit hg hd hs hl)
      have h2 := branchMM hg hd hh hx (by omega)
      omega
    have h1 := LakeCount7101.first (N:=82632000000000000) g t hh.1 (h4 hx) hw4
      (fun {u} hs hl {p} => LakeCove7101.mere_crownB_limit hg hd hs hl)
    have h2 := branchZZ hg hd hh hx (by omega)
    omega
  by_cases hy : 3 ≤ weightedTotalDegree Fin.val h
  · have hw3 : weightedTotalDegree Fin.val h ≤ 3 := by omega
    by_cases hq : h.totalDegree ≤ 4
    · have h1 := LakeCount7101.first (N:=9972000000000000) g t hh.1 hq hw3
        (fun {u} hs hl {p} => LakeCove7101.glen_firthA_limit hg hd hs hl)
      have h2 := branchA hg hd ho hh hy hy₀ hdiv (by omega)
      omega
    have h1 := LakeCount7101.first (N:=34531829982375000) g t hh.1
      (by have := h3 hy;omega : h.totalDegree ≤ 14) hw3
      (fun {u} hs hl {p} => LakeCove7101.glen_restA_limit hg hd hs hl)
    have h2 := branchL hg hd ho hh hy hy₀ hdiv (by omega)
    omega

  obtain ⟨v₀,hv₀,hvo₀⟩ := block hg hd (Subset.refl _) 21 (by decide)
  obtain ⟨v,hv,hvo,hvd⟩ := hy₀.block (by decide) (by decide) hv₀ hvo₀
  obtain ⟨hn,hnd⟩ := limitF hr hv
  by_cases hz : 3 ≤ weightedTotalDegree Fin.val v
  · have h1 := LakeCount7101.first (N:=200000000000000) g t hh.1 (by omega : h.totalDegree ≤ 44)
      (by omega : weightedTotalDegree Fin.val h ≤ 2) (fun {u} hs hl {p} => narrow hg hd hs hl)
    have h2 := MereCount7101.glen_flat (l:=0) (b:=24583) (n:=33) hg hd (by decide) (by decide)
      (by decide) (by decide) (by decide) ho hv.1 hn
    have := weight v
    have h3' := branchD hg hd hvo hv hz hy₀ hvd (by omega)
    omega
  obtain ⟨x₀,hx₀,hxo₀⟩ := block hg hd (Subset.refl _) 85 (by decide)
  obtain ⟨x,hx,hxo,hxd⟩ := hy₀.block (by decide) (by decide) hx₀ hxo₀
  obtain ⟨hi,hdeg⟩ := limitI hr hx
  by_cases h3' : 3 ≤ weightedTotalDegree Fin.val x
  · have h1 := LakeCount7101.first (N:=200000000000000) g t hv.1 hnd
      (by omega : weightedTotalDegree Fin.val v ≤ 2) (fun {u} hs hl {p} => narrow hg hd hs hl)
    have h2 := MereCount7101.glen_flat (l:=21) (b:=1118) (n:=61) hg hd (by decide) (by decide)
      (by decide) (by decide) (by decide) hvo hx.1 hi
    have := weight x
    have h3'' := branchK hg hd hxo hx h3' hy₀ hxd (by omega)
    omega
  have h1 := LakeCount7101.first (N:=200000000000000) g t hx.1 hdeg
    (by omega : weightedTotalDegree Fin.val x ≤ 2) (fun {u} hs hl {p} => narrow hg hd hs hl)
  have h2 := branchE hg hd hxo
  omega
end Glen7101
end Koala73.Slices.Orbit
end

namespace Koala7101.Protocol
open Koala73.Slices.Orbit
theorem scalar_exclusion : ScalarExclusion := by
  intro r g t x ht hg _ _ hm
  exact (Glen7101.floor ⟨hg,hm⟩ (by decide) ht.ge).elim

theorem scalar_list : CJ0.ScalarList 178460 88802302445381818 :=
  scalar_of_exclusion scalar_exclusion
end Koala7101.Protocol
