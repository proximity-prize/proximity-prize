import ProximityPrize.SubmissionLower.Closed7101
import ProximityPrize.SubmissionLower.CellsE7101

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
def Ranges (w q : ℕ) : Prop :=
  q+5*w ≤ 49 ∨
  (2 ≤ w ∧ 24 ≤ q ∧ q+5*w ≤ 91) ∨
  (10 ≤ w ∧ 9 ≤ q ∧ q+5*w ≤ 108) ∨
  (0 ≤ w ∧ 51 ≤ q ∧ q+5*w ≤ 103) ∨
  (15 ≤ w ∧ 21 ≤ q ∧ q+5*w ≤ 130) ∨
  (8 ≤ w ∧ 45 ≤ q ∧ q+5*w ≤ 123) ∨
  (6 ≤ w ∧ 3 ≤ q ∧ q+5*w ≤ 89) ∨
  (17 ≤ w ∧ 6 ≤ q ∧ q+5*w ≤ 127) ∨
  (13 ≤ w ∧ 39 ≤ q ∧ q+5*w ≤ 135) ∨
  (5 ≤ w ∧ 63 ≤ q ∧ q+5*w ≤ 126) ∨
  (0 ≤ w ∧ 1 ≤ q ∧ q+5*w ≤ 56) ∨
  (15 ≤ w ∧ 27 ≤ q ∧ q+5*w ≤ 134)
theorem limitE (hr : Fits r (pts g t)) 
    {v : Forms} (hv : Slab7101.Block 129 (pts g t) v) :
    Ranges (weightedTotalDegree Fin.val v) v.totalDegree := by
  have ht := weight v
  have hz0 : weightedTotalDegree Fin.val v < 0 ∨ v.totalDegree < 91 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hv (by decide) (by decide) priceE0 (by decide) (Nat.le_of_not_lt h₁))
  have hz1 : weightedTotalDegree Fin.val v < 1 ∨ v.totalDegree < 89 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hv (by decide) (by decide) priceE1 (by decide) (Nat.le_of_not_lt h₁))
  have hz2 : weightedTotalDegree Fin.val v < 2 ∨ v.totalDegree < 88 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hv (by decide) (by decide) priceE2 (by decide) (Nat.le_of_not_lt h₁))
  have hz3 : weightedTotalDegree Fin.val v < 3 ∨ v.totalDegree < 86 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hv (by decide) (by decide) priceE3 (by decide) (Nat.le_of_not_lt h₁))
  have hz4 : weightedTotalDegree Fin.val v < 4 ∨ v.totalDegree < 84 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hv (by decide) (by decide) priceE4 (by decide) (Nat.le_of_not_lt h₁))
  have hz5 : weightedTotalDegree Fin.val v < 5 ∨ v.totalDegree < 83 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hv (by decide) (by decide) priceE5 (by decide) (Nat.le_of_not_lt h₁))
  have hz6 : weightedTotalDegree Fin.val v < 6 ∨ v.totalDegree < 81 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hv (by decide) (by decide) priceE6 (by decide) (Nat.le_of_not_lt h₁))
  have hz7 : weightedTotalDegree Fin.val v < 7 ∨ v.totalDegree < 79 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hv (by decide) (by decide) priceE7 (by decide) (Nat.le_of_not_lt h₁))
  have hz8 : weightedTotalDegree Fin.val v < 8 ∨ v.totalDegree < 77 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hv (by decide) (by decide) priceE8 (by decide) (Nat.le_of_not_lt h₁))
  have hz9 : weightedTotalDegree Fin.val v < 9 ∨ v.totalDegree < 74 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hv (by decide) (by decide) priceE9 (by decide) (Nat.le_of_not_lt h₁))
  have hz10 : weightedTotalDegree Fin.val v < 10 ∨ v.totalDegree < 72 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hv (by decide) (by decide) priceE10 (by decide) (Nat.le_of_not_lt h₁))
  have hz11 : weightedTotalDegree Fin.val v < 11 ∨ v.totalDegree < 70 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hv (by decide) (by decide) priceE11 (by decide) (Nat.le_of_not_lt h₁))
  have hz12 : weightedTotalDegree Fin.val v < 12 ∨ v.totalDegree < 67 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hv (by decide) (by decide) priceE12 (by decide) (Nat.le_of_not_lt h₁))
  have hz13 : weightedTotalDegree Fin.val v < 13 ∨ v.totalDegree < 65 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hv (by decide) (by decide) priceE13 (by decide) (Nat.le_of_not_lt h₁))
  have hz14 : weightedTotalDegree Fin.val v < 14 ∨ v.totalDegree < 62 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hv (by decide) (by decide) priceE14 (by decide) (Nat.le_of_not_lt h₁))
  have hz15 : weightedTotalDegree Fin.val v < 15 ∨ v.totalDegree < 58 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hv (by decide) (by decide) priceE15 (by decide) (Nat.le_of_not_lt h₁))
  have hz16 : weightedTotalDegree Fin.val v < 16 ∨ v.totalDegree < 55 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hv (by decide) (by decide) priceE16 (by decide) (Nat.le_of_not_lt h₁))
  have hz17 : weightedTotalDegree Fin.val v < 17 ∨ v.totalDegree < 50 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hv (by decide) (by decide) priceE17 (by decide) (Nat.le_of_not_lt h₁))
  have hz18 : weightedTotalDegree Fin.val v < 18 ∨ v.totalDegree < 45 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hv (by decide) (by decide) priceE18 (by decide) (Nat.le_of_not_lt h₁))
  have hz19 : weightedTotalDegree Fin.val v < 19 ∨ v.totalDegree < 39 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hv (by decide) (by decide) priceE19 (by decide) (Nat.le_of_not_lt h₁))
  have hz20 : weightedTotalDegree Fin.val v < 20 ∨ v.totalDegree < 33 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hv (by decide) (by decide) priceE20 (by decide) (Nat.le_of_not_lt h₁))
  have hz21 : weightedTotalDegree Fin.val v < 21 ∨ v.totalDegree < 25 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hv (by decide) (by decide) priceE21 (by decide) (Nat.le_of_not_lt h₁))
  have hz22 : weightedTotalDegree Fin.val v < 22 ∨ v.totalDegree < 17 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hv (by decide) (by decide) priceE22 (by decide) (Nat.le_of_not_lt h₁))
  have hz23 : weightedTotalDegree Fin.val v < 23 ∨ v.totalDegree < 7 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hv (by decide) (by decide) priceE23 (by decide) (Nat.le_of_not_lt h₁))
  unfold Ranges
  by_cases hh0 : weightedTotalDegree Fin.val v = 0
  · have hy : v.totalDegree < 91 := hz0.resolve_left (by omega)
    rw [hh0] at ht ⊢
    clear * - hy ht
    omega
  by_cases hh1 : weightedTotalDegree Fin.val v = 1
  · have hy : v.totalDegree < 89 := hz1.resolve_left (by omega)
    rw [hh1] at ht ⊢
    clear * - hy ht
    omega
  by_cases hh2 : weightedTotalDegree Fin.val v = 2
  · have hy : v.totalDegree < 88 := hz2.resolve_left (by omega)
    rw [hh2] at ht ⊢
    clear * - hy ht
    omega
  by_cases hh3 : weightedTotalDegree Fin.val v = 3
  · have hy : v.totalDegree < 86 := hz3.resolve_left (by omega)
    rw [hh3] at ht ⊢
    clear * - hy ht
    omega
  by_cases hh4 : weightedTotalDegree Fin.val v = 4
  · have hy : v.totalDegree < 84 := hz4.resolve_left (by omega)
    rw [hh4] at ht ⊢
    clear * - hy ht
    omega
  by_cases hh5 : weightedTotalDegree Fin.val v = 5
  · have hy : v.totalDegree < 83 := hz5.resolve_left (by omega)
    rw [hh5] at ht ⊢
    clear * - hy ht
    omega
  by_cases hh6 : weightedTotalDegree Fin.val v = 6
  · have hy : v.totalDegree < 81 := hz6.resolve_left (by omega)
    rw [hh6] at ht ⊢
    clear * - hy ht
    omega
  by_cases hh7 : weightedTotalDegree Fin.val v = 7
  · have hy : v.totalDegree < 79 := hz7.resolve_left (by omega)
    rw [hh7] at ht ⊢
    clear * - hy ht
    omega
  by_cases hh8 : weightedTotalDegree Fin.val v = 8
  · have hy : v.totalDegree < 77 := hz8.resolve_left (by omega)
    rw [hh8] at ht ⊢
    clear * - hy ht
    omega
  by_cases hh9 : weightedTotalDegree Fin.val v = 9
  · have hy : v.totalDegree < 74 := hz9.resolve_left (by omega)
    rw [hh9] at ht ⊢
    clear * - hy ht
    omega
  by_cases hh10 : weightedTotalDegree Fin.val v = 10
  · have hy : v.totalDegree < 72 := hz10.resolve_left (by omega)
    rw [hh10] at ht ⊢
    clear * - hy ht
    omega
  by_cases hh11 : weightedTotalDegree Fin.val v = 11
  · have hy : v.totalDegree < 70 := hz11.resolve_left (by omega)
    rw [hh11] at ht ⊢
    clear * - hy ht
    omega
  by_cases hh12 : weightedTotalDegree Fin.val v = 12
  · have hy : v.totalDegree < 67 := hz12.resolve_left (by omega)
    rw [hh12] at ht ⊢
    clear * - hy ht
    omega
  by_cases hh13 : weightedTotalDegree Fin.val v = 13
  · have hy : v.totalDegree < 65 := hz13.resolve_left (by omega)
    rw [hh13] at ht ⊢
    clear * - hy ht
    omega
  by_cases hh14 : weightedTotalDegree Fin.val v = 14
  · have hy : v.totalDegree < 62 := hz14.resolve_left (by omega)
    rw [hh14] at ht ⊢
    clear * - hy ht
    omega
  by_cases hh15 : weightedTotalDegree Fin.val v = 15
  · have hy : v.totalDegree < 58 := hz15.resolve_left (by omega)
    rw [hh15] at ht ⊢
    clear * - hy ht
    omega
  by_cases hh16 : weightedTotalDegree Fin.val v = 16
  · have hy : v.totalDegree < 55 := hz16.resolve_left (by omega)
    rw [hh16] at ht ⊢
    clear * - hy ht
    omega
  by_cases hh17 : weightedTotalDegree Fin.val v = 17
  · have hy : v.totalDegree < 50 := hz17.resolve_left (by omega)
    rw [hh17] at ht ⊢
    clear * - hy ht
    omega
  by_cases hh18 : weightedTotalDegree Fin.val v = 18
  · have hy : v.totalDegree < 45 := hz18.resolve_left (by omega)
    rw [hh18] at ht ⊢
    clear * - hy ht
    omega
  by_cases hh19 : weightedTotalDegree Fin.val v = 19
  · have hy : v.totalDegree < 39 := hz19.resolve_left (by omega)
    rw [hh19] at ht ⊢
    clear * - hy ht
    omega
  by_cases hh20 : weightedTotalDegree Fin.val v = 20
  · have hy : v.totalDegree < 33 := hz20.resolve_left (by omega)
    rw [hh20] at ht ⊢
    clear * - hy ht
    omega
  by_cases hh21 : weightedTotalDegree Fin.val v = 21
  · have hy : v.totalDegree < 25 := hz21.resolve_left (by omega)
    rw [hh21] at ht ⊢
    clear * - hy ht
    omega
  by_cases hh22 : weightedTotalDegree Fin.val v = 22
  · have hy : v.totalDegree < 17 := hz22.resolve_left (by omega)
    rw [hh22] at ht ⊢
    clear * - hy ht
    omega
  by_cases hh23 : weightedTotalDegree Fin.val v = 23
  · have hy : v.totalDegree < 7 := hz23.resolve_left (by omega)
    rw [hh23] at ht ⊢
    clear * - hy ht
    omega
  omega

theorem branchE (hg : Glen7101 r g t a) (hd : a ≤ 131072) (ho : Maximal g t 85 h) :
    (missed g t h).card ≤ 88602302445381818 := by
  have hr := fits hg hd hg.full
  have hs : t ⊆ t := Subset.refl _
  obtain ⟨v,hv,hu⟩ := block hg hd hs 129 (by decide)
  have hn := limitE hr hv
  obtain ⟨f,hf,hfc,hfv⟩ := hg.toSprig7101.short_jet71 hd hg.full
  have ht : missed g t v ⊆ t := filter_subset _ _
  unfold Ranges at hn
  rcases hn with hsize | ⟨hw,hq,hsize⟩ | ⟨hw,hq,hsize⟩ | ⟨hw,hq,hsize⟩ | ⟨hw,hq,hsize⟩ | ⟨hw,hq,hsize⟩ | ⟨hw,hq,hsize⟩ | ⟨hw,hq,hsize⟩ | ⟨hw,hq,hsize⟩ | ⟨hw,hq,hsize⟩ | ⟨hw,hq,hsize⟩ | ⟨hw,hq,hsize⟩
  · obtain ⟨p,hp,hpc,hpv⟩ := hg.toSprig7101.deep_jet hd hg.full
    have h1 := MereCount7101.glen_flat (l:=85) (b:=286) (n:=49) hg hd (by decide) (by decide)
      (by decide) (by decide) (by decide) ho hv.1 hsize
    have h2 := MereCount7101.glen_count (l:=129) (b:=190) (k:=165) (e:=149) (n:=264)
      hg hd ht ht hp hpc (fun z hz => hpv _ ⟨z,ht hz,rfl⟩) hf hfc
      (fun z hz => by rw [← aeval_eq_eval];exact hfv _ ⟨z,ht hz,rfl⟩)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) hu (fun z hz => (mem_filter.mp hz).2)
    omega
  · have hc := cut hv hw hq
    obtain ⟨p,hp,hpc,hpv⟩ := deepCut hc hr (by decide) deepE0 (by decide)
    have h1 := MereCount7101.glen_flat (l:=85) (b:=286) (n:=91) hg hd (by decide) (by decide)
      (by decide) (by decide) (by decide) ho hv.1 hsize
    have h2 := MereCount7101.glen_count (l:=129) (b:=190) (k:=166) (e:=137) (n:=264)
      hg hd ht ht hp hpc (fun z hz => hpv _ ⟨z,hz,rfl⟩) hf hfc
      (fun z hz => by rw [← aeval_eq_eval];exact hfv _ ⟨z,ht hz,rfl⟩)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) hu (fun z hz => (mem_filter.mp hz).2)
    omega
  · have hc := cut hv hw hq
    obtain ⟨p,hp,hpc,hpv⟩ := deepCut hc hr (by decide) deepE1 (by decide)
    have h1 := MereCount7101.glen_flat (l:=85) (b:=286) (n:=108) hg hd (by decide) (by decide)
      (by decide) (by decide) (by decide) ho hv.1 hsize
    have h2 := MereCount7101.glen_count (l:=129) (b:=190) (k:=170) (e:=127) (n:=264)
      hg hd ht ht hp hpc (fun z hz => hpv _ ⟨z,hz,rfl⟩) hf hfc
      (fun z hz => by rw [← aeval_eq_eval];exact hfv _ ⟨z,ht hz,rfl⟩)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) hu (fun z hz => (mem_filter.mp hz).2)
    omega
  · have hc := cut hv hw hq
    obtain ⟨p,hp,hpc,hpv⟩ := deepCut hc hr (by decide) deepE2 (by decide)
    have h1 := MereCount7101.glen_flat (l:=85) (b:=286) (n:=103) hg hd (by decide) (by decide)
      (by decide) (by decide) (by decide) ho hv.1 hsize
    have h2 := MereCount7101.glen_count (l:=129) (b:=190) (k:=169) (e:=130) (n:=264)
      hg hd ht ht hp hpc (fun z hz => hpv _ ⟨z,hz,rfl⟩) hf hfc
      (fun z hz => by rw [← aeval_eq_eval];exact hfv _ ⟨z,ht hz,rfl⟩)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) hu (fun z hz => (mem_filter.mp hz).2)
    omega
  · have hc := cut hv hw hq
    obtain ⟨p,hp,hpc,hpv⟩ := deepCut hc hr (by decide) deepE3 (by decide)
    have h1 := MereCount7101.glen_flat (l:=85) (b:=286) (n:=130) hg hd (by decide) (by decide)
      (by decide) (by decide) (by decide) ho hv.1 hsize
    have h2 := MereCount7101.glen_count (l:=129) (b:=190) (k:=179) (e:=107) (n:=264)
      hg hd ht ht hp hpc (fun z hz => hpv _ ⟨z,hz,rfl⟩) hf hfc
      (fun z hz => by rw [← aeval_eq_eval];exact hfv _ ⟨z,ht hz,rfl⟩)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) hu (fun z hz => (mem_filter.mp hz).2)
    omega
  · have hc := cut hv hw hq
    obtain ⟨p,hp,hpc,hpv⟩ := deepCut hc hr (by decide) deepE4 (by decide)
    have h1 := MereCount7101.glen_flat (l:=85) (b:=286) (n:=123) hg hd (by decide) (by decide)
      (by decide) (by decide) (by decide) ho hv.1 hsize
    have h2 := MereCount7101.glen_count (l:=129) (b:=190) (k:=176) (e:=114) (n:=264)
      hg hd ht ht hp hpc (fun z hz => hpv _ ⟨z,hz,rfl⟩) hf hfc
      (fun z hz => by rw [← aeval_eq_eval];exact hfv _ ⟨z,ht hz,rfl⟩)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) hu (fun z hz => (mem_filter.mp hz).2)
    omega
  · have hc := cut hv hw hq
    obtain ⟨p,hp,hpc,hpv⟩ := deepCut hc hr (by decide) deepE5 (by decide)
    have h1 := MereCount7101.glen_flat (l:=85) (b:=286) (n:=89) hg hd (by decide) (by decide)
      (by decide) (by decide) (by decide) ho hv.1 hsize
    have h2 := MereCount7101.glen_count (l:=129) (b:=190) (k:=166) (e:=138) (n:=264)
      hg hd ht ht hp hpc (fun z hz => hpv _ ⟨z,hz,rfl⟩) hf hfc
      (fun z hz => by rw [← aeval_eq_eval];exact hfv _ ⟨z,ht hz,rfl⟩)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) hu (fun z hz => (mem_filter.mp hz).2)
    omega
  · have hc := cut hv hw hq
    obtain ⟨p,hp,hpc,hpv⟩ := deepCut hc hr (by decide) deepE6 (by decide)
    have h1 := MereCount7101.glen_flat (l:=85) (b:=286) (n:=127) hg hd (by decide) (by decide)
      (by decide) (by decide) (by decide) ho hv.1 hsize
    have h2 := MereCount7101.glen_count (l:=129) (b:=190) (k:=178) (e:=110) (n:=264)
      hg hd ht ht hp hpc (fun z hz => hpv _ ⟨z,hz,rfl⟩) hf hfc
      (fun z hz => by rw [← aeval_eq_eval];exact hfv _ ⟨z,ht hz,rfl⟩)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) hu (fun z hz => (mem_filter.mp hz).2)
    omega
  · have hc := cut hv hw hq
    obtain ⟨p,hp,hpc,hpv⟩ := deepCut hc hr (by decide) deepE7 (by decide)
    have h1 := MereCount7101.glen_flat (l:=85) (b:=286) (n:=135) hg hd (by decide) (by decide)
      (by decide) (by decide) (by decide) ho hv.1 hsize
    have h2 := MereCount7101.glen_count (l:=129) (b:=190) (k:=182) (e:=102) (n:=264)
      hg hd ht ht hp hpc (fun z hz => hpv _ ⟨z,hz,rfl⟩) hf hfc
      (fun z hz => by rw [← aeval_eq_eval];exact hfv _ ⟨z,ht hz,rfl⟩)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) hu (fun z hz => (mem_filter.mp hz).2)
    omega
  · have hc := cut hv hw hq
    obtain ⟨p,hp,hpc,hpv⟩ := deepCut hc hr (by decide) deepE8 (by decide)
    have h1 := MereCount7101.glen_flat (l:=85) (b:=286) (n:=126) hg hd (by decide) (by decide)
      (by decide) (by decide) (by decide) ho hv.1 hsize
    have h2 := MereCount7101.glen_count (l:=129) (b:=190) (k:=178) (e:=111) (n:=264)
      hg hd ht ht hp hpc (fun z hz => hpv _ ⟨z,hz,rfl⟩) hf hfc
      (fun z hz => by rw [← aeval_eq_eval];exact hfv _ ⟨z,ht hz,rfl⟩)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) hu (fun z hz => (mem_filter.mp hz).2)
    omega
  · have hc := cut hv hw hq
    obtain ⟨p,hp,hpc,hpv⟩ := deepCut hc hr (by decide) deepE9 (by decide)
    have h1 := MereCount7101.glen_flat (l:=85) (b:=286) (n:=56) hg hd (by decide) (by decide)
      (by decide) (by decide) (by decide) ho hv.1 hsize
    have h2 := MereCount7101.glen_count (l:=129) (b:=190) (k:=162) (e:=148) (n:=264)
      hg hd ht ht hp hpc (fun z hz => hpv _ ⟨z,hz,rfl⟩) hf hfc
      (fun z hz => by rw [← aeval_eq_eval];exact hfv _ ⟨z,ht hz,rfl⟩)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) hu (fun z hz => (mem_filter.mp hz).2)
    omega
  · have hc := cut hv hw hq
    obtain ⟨p,hp,hpc,hpv⟩ := deepCut hc hr (by decide) deepE10 (by decide)
    have h1 := MereCount7101.glen_flat (l:=85) (b:=286) (n:=134) hg hd (by decide) (by decide)
      (by decide) (by decide) (by decide) ho hv.1 hsize
    have h2 := MereCount7101.glen_count (l:=129) (b:=190) (k:=181) (e:=103) (n:=264)
      hg hd ht ht hp hpc (fun z hz => hpv _ ⟨z,hz,rfl⟩) hf hfc
      (fun z hz => by rw [← aeval_eq_eval];exact hfv _ ⟨z,ht hz,rfl⟩)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) hu (fun z hz => (mem_filter.mp hz).2)
    omega
end Glen7101
end Koala73.Slices.Orbit
end
