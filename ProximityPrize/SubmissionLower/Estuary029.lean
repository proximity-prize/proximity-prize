-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.Estuary028

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
/- DeltaJet71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 39000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Canvas71
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol Filtration
open Filtration.Third71 LakeCount71 Pivot71.Tail.Canvas
open Power71 (missed Maximal)
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t u : Finset K} {a k w d n : ℕ} {f h : Forms}
theorem cost35 (hc : cap 35 87 f) : WeightCap (combined 5) 262 f := by
  intro e he
  have hh : e.weight (combined 5) = e.weight (fun _ => 1) + 5 * e.weight Fin.val := by
    simp only [Finsupp.weight_eq_sum,Finset.mul_sum,←sum_add_distrib,smul_eq_mul]
    exact sum_congr rfl fun i _ => by unfold combined;ring
  rw [hh]
  exact Nat.add_le_add (hc.1 _ he) (Nat.mul_le_mul_left 5 (hc.2 _ he))
theorem delta_jet (hg : Glen71 r g t a) (hd : a ≤ 131072) :
    ∃ f, Bounded g t 35 87 262 f := by
  obtain ⟨f,hf,hfc,hfv⟩ := hg.toSprig71.short_jet71 hd hg.full
  exact ⟨f,hf,hfc,cost35 hfc,hfv⟩
theorem Bounded.slice (hf : Bounded g t 35 87 262 f) (hp : h ∣ f)
    (hw : w ≤ weightedTotalDegree Fin.val h) (hd : d ≤ h.totalDegree) :
    ∃ p : Forms, p ≠ 0 ∧ cap (35-w) (87-d) p ∧
      ∀ z ∈ missed g t h, eval (strand 3 g z) p = 0 := by
  obtain ⟨p,hp⟩ := hp
  have hn : h*p ≠ 0 := hp ▸ hf.ne
  have hl := left_ne_zero_of_mul hn
  have hr := right_ne_zero_of_mul hn
  refine ⟨p,hr,?_,?_⟩
  · obtain ⟨h₁,h₂⟩ := hf.box
    rw [hp,←Loom.cap_equiv,Loom.weight_mul _ hl hr] at h₁ h₂
    have := hd.trans (degree_le (Loom.highest _ _))
    exact ⟨Loom.cap_equiv.mp (by omega),Loom.cap_equiv.mp (by omega)⟩
  intro z hz
  have he := hf.on _ ⟨z,(mem_filter.mp hz).1,rfl⟩
  rw [hp,map_mul,aeval_eq_eval] at he
  exact (mul_eq_zero.mp he).resolve_left (mem_filter.mp hz).2
theorem Bounded.delta (hf : Bounded g t 35 87 262 f) (hp : h ∣ f)
    (hw : w ≤ weightedTotalDegree Fin.val h) (hd : d ≤ h.totalDegree)
    (hn : (87-d)+5*(35-w) ≤ n) :
    Jet g (missed g t h) n := by
  obtain ⟨p,hp,hc,hv⟩ := hf.slice hp hw hd
  refine ⟨p,hp,?_,?_⟩
  · intro e he
    have hh : e.weight (combined 5) = e.weight (fun _ => 1) + 5 * e.weight Fin.val := by
      simp only [Finsupp.weight_eq_sum,Finset.mul_sum,←sum_add_distrib,smul_eq_mul]
      exact sum_congr rfl fun i _ => by unfold combined;ring
    rw [hh]
    exact (Nat.add_le_add (hc.1 _ he) (Nat.mul_le_mul_left 5 (hc.2 _ he))).trans hn
  rintro _ ⟨z,hz,rfl⟩
  rw [aeval_eq_eval]
  exact hv z hz
end Koala73.Slices.Orbit.Canvas71
end
end

/- MereEnd71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 39000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Mere71
open Glen71 Rest71.Glen
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol Filtration
open LakeCount71
open Filtration.Third71
open Power71 (missed Maximal)
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t u : Finset K} {a k w q N : ℕ}
variable {f h : Forms}
theorem branchA (hg : Glen71 r g t a) (hd : a ≤ 131072)
    (hm : ∀ z ∈ t, 178469 ≤ (marks r (g z)).card) (ho : Maximal g t 0 h)
    (hh : Slab71.Block 0 (pts g t) h) (hw : 3 ≤ weightedTotalDegree Fin.val h)
    (hq : 1 ≤ h.totalDegree) : (missed g t h).card ≤ 77852415299956363 := by
  have hr := fits hg hd hm
  have hs : missed g t h ⊆ t := filter_subset _ _
  have hc := cut hh hw hq
  obtain ⟨v,hv,hu⟩ := Glen71.block hr hs 110 (by decide)
  have hn := Rest71.Glen.limitA hr hc hv
  obtain ⟨p,hp,hpc,hpv⟩ := Rest71.Glen.deepCut hc hr (by decide) Rest71.Glen.deepA (by decide)
  have h1 := MereCount71.glen_step (l:=0) (b:=24583) (n:=31) hg (by omega) (by decide) (by decide)
    (by decide) (by decide) (by decide) ho hv.1 hn
  have h2 := MereCount71.glen_short_end (l:=110) (b:=222) (k:=220) (e:=94) hg hd hm hs hu hp hpc hpv
    (by decide) (by decide) (by decide) (by decide) (by decide)
  omega
def Ranges (w q : ℕ) : Prop :=
  q+5*w ≤ 27 ∨
  (1 ≤ w ∧ 25 ≤ q ∧ q+5*w ≤ 89) ∨
  (9 ≤ w ∧ 5 ≤ q ∧ q+5*w ≤ 103) ∨
  (13 ≤ w ∧ 24 ≤ q ∧ q+5*w ≤ 127) ∨
  (4 ≤ w ∧ 49 ≤ q ∧ q+5*w ≤ 115) ∨
  (0 ≤ w ∧ 7 ≤ q ∧ q+5*w ≤ 66) ∨
  (17 ≤ w ∧ 7 ≤ q ∧ q+5*w ≤ 130) ∨
  (0 ≤ w ∧ 42 ≤ q ∧ q+5*w ≤ 97) ∨
  (10 ≤ w ∧ 44 ≤ q ∧ q+5*w ≤ 130) ∨
  (1 ≤ w ∧ 2 ≤ q ∧ q+5*w ≤ 64) ∨
  (0 ≤ w ∧ 69 ≤ q ∧ q+5*w ≤ 116)
theorem ranges (hr : Rest71.Glen.Fits r (pts g t)) (hv : Slab71.Block 129 (pts g t) h) :
    Ranges (weightedTotalDegree Fin.val h) h.totalDegree := by
  have ht : weightedTotalDegree Fin.val h ≤ 3*h.totalDegree :=
    Loom.cap_equiv.mpr (((WeightCap.of_total (p:=h) le_rfl).scale 3).decrease _
      (fun i => by rw [mul_one]; exact Nat.le_of_lt_succ i.isLt))
  have h0 : weightedTotalDegree Fin.val h < 0 ∨ h.totalDegree < 117 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hv (by decide) (by decide) priceEE0 (by decide) (Nat.le_of_not_lt h₁))
  have h1 : weightedTotalDegree Fin.val h < 1 ∨ h.totalDegree < 112 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hv (by decide) (by decide) priceEE1 (by decide) (Nat.le_of_not_lt h₁))
  have h2 : weightedTotalDegree Fin.val h < 2 ∨ h.totalDegree < 107 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hv (by decide) (by decide) priceEE2 (by decide) (Nat.le_of_not_lt h₁))
  have h3 : weightedTotalDegree Fin.val h < 3 ∨ h.totalDegree < 102 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hv (by decide) (by decide) priceEE3 (by decide) (Nat.le_of_not_lt h₁))
  have h4 : weightedTotalDegree Fin.val h < 4 ∨ h.totalDegree < 97 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hv (by decide) (by decide) priceEE4 (by decide) (Nat.le_of_not_lt h₁))
  have h5 : weightedTotalDegree Fin.val h < 5 ∨ h.totalDegree < 92 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hv (by decide) (by decide) priceEE5 (by decide) (Nat.le_of_not_lt h₁))
  have h6 : weightedTotalDegree Fin.val h < 6 ∨ h.totalDegree < 87 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hv (by decide) (by decide) priceEE6 (by decide) (Nat.le_of_not_lt h₁))
  have h7 : weightedTotalDegree Fin.val h < 7 ∨ h.totalDegree < 82 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hv (by decide) (by decide) priceEE7 (by decide) (Nat.le_of_not_lt h₁))
  have h8 : weightedTotalDegree Fin.val h < 8 ∨ h.totalDegree < 77 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hv (by decide) (by decide) priceEE8 (by decide) (Nat.le_of_not_lt h₁))
  have h9 : weightedTotalDegree Fin.val h < 9 ∨ h.totalDegree < 72 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hv (by decide) (by decide) priceEE9 (by decide) (Nat.le_of_not_lt h₁))
  have h12 : weightedTotalDegree Fin.val h < 12 ∨ h.totalDegree < 71 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hv (by decide) (by decide) priceEE12 (by decide) (Nat.le_of_not_lt h₁))
  have h13 : weightedTotalDegree Fin.val h < 13 ∨ h.totalDegree < 66 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hv (by decide) (by decide) priceEE13 (by decide) (Nat.le_of_not_lt h₁))
  have h14 : weightedTotalDegree Fin.val h < 14 ∨ h.totalDegree < 61 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hv (by decide) (by decide) priceEE14 (by decide) (Nat.le_of_not_lt h₁))
  have h15 : weightedTotalDegree Fin.val h < 15 ∨ h.totalDegree < 56 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hv (by decide) (by decide) priceEE15 (by decide) (Nat.le_of_not_lt h₁))
  have h16 : weightedTotalDegree Fin.val h < 16 ∨ h.totalDegree < 51 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hv (by decide) (by decide) priceEE16 (by decide) (Nat.le_of_not_lt h₁))
  have h17 : weightedTotalDegree Fin.val h < 17 ∨ h.totalDegree < 46 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hv (by decide) (by decide) priceEE17 (by decide) (Nat.le_of_not_lt h₁))
  have h18 : weightedTotalDegree Fin.val h < 18 ∨ h.totalDegree < 41 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hv (by decide) (by decide) priceEE18 (by decide) (Nat.le_of_not_lt h₁))
  have h19 : weightedTotalDegree Fin.val h < 19 ∨ h.totalDegree < 36 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hv (by decide) (by decide) priceEE19 (by decide) (Nat.le_of_not_lt h₁))
  have h20 : weightedTotalDegree Fin.val h < 20 ∨ h.totalDegree < 31 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hv (by decide) (by decide) priceEE20 (by decide) (Nat.le_of_not_lt h₁))
  have h21 : weightedTotalDegree Fin.val h < 21 ∨ h.totalDegree < 26 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hv (by decide) (by decide) priceEE21 (by decide) (Nat.le_of_not_lt h₁))
  have h22 : weightedTotalDegree Fin.val h < 22 ∨ h.totalDegree < 21 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hv (by decide) (by decide) priceEE22 (by decide) (Nat.le_of_not_lt h₁))
  have h23 : weightedTotalDegree Fin.val h < 23 ∨ h.totalDegree < 16 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hv (by decide) (by decide) priceEE23 (by decide) (Nat.le_of_not_lt h₁))
  have h24 : weightedTotalDegree Fin.val h < 24 ∨ h.totalDegree < 11 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hv (by decide) (by decide) priceEE24 (by decide) (Nat.le_of_not_lt h₁))
  have h25 : weightedTotalDegree Fin.val h < 25 ∨ h.totalDegree < 9 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hv (by decide) (by decide) priceEE25 (by decide) (Nat.le_of_not_lt h₁))
  unfold Ranges
  omega
theorem branchE (hg : Glen71 r g t a) (hd : a ≤ 131072)
    (hm : ∀ z ∈ t, 178469 ≤ (marks r (g z)).card) (ho : Maximal g t 85 h) :
    (missed g t h).card ≤ 88602302445381818 := by
  have hr := fits hg hd hm
  have hs : t ⊆ t := Subset.refl _
  obtain ⟨v,hv,hu⟩ := Glen71.block hr hs 129 (by decide)
  have hn := ranges hr hv
  obtain ⟨f,hf,hfc,hfv⟩ := hg.toSprig71.short_jet71 hd hm
  have ht : missed g t v ⊆ t := filter_subset _ _
  unfold Ranges at hn
  rcases hn with hlow | ⟨hw,hq,hsize⟩ | ⟨hw,hq,hsize⟩ | ⟨hw,hq,hsize⟩ | ⟨hw,hq,hsize⟩ | ⟨hw,hq,hsize⟩ | ⟨hw,hq,hsize⟩ | ⟨hw,hq,hsize⟩ | ⟨hw,hq,hsize⟩ | ⟨hw,hq,hsize⟩ | ⟨hw,hq,hsize⟩
  · obtain ⟨p,hp,hpc,hpv⟩ := Pivot71.Tail.Tuned.tight_deep pins_away hr IRSProfile.card_index
    have h1 := MereCount71.glen_flat (l:=85) (b:=286) (n:=27) hg (by omega) (by decide) (by decide)
      (by decide) (by decide) (by decide) ho hv.1 hlow
    have h2 := MereCount71.glen_short_end (l:=129) (b:=190) (k:=163) (e:=148)
      hg hd hm hs hu hp hpc hpv (by decide) (by decide) (by decide) (by decide) (by decide)
    omega
  · have hc := cut hv hw hq
    obtain ⟨p,hp,hpc,hpv⟩ := Rest71.Glen.deepCut hc hr (by decide) Rest71.Glen.deepEE0 (by decide)
    have h1 := MereCount71.glen_flat (l:=85) (b:=286) (n:=89) hg (by omega) (by decide) (by decide)
      (by decide) (by decide) (by decide) ho hv.1 hsize
    have h2 := MereCount71.glen_count (l:=129) (b:=190) (k:=167) (e:=137) (n:=262)
      hg (by omega) ht ht hp hpc (fun z hz => hpv _ ⟨z,hz,rfl⟩) hf hfc
      (fun z hz => by rw [← aeval_eq_eval];exact hfv _ ⟨z,ht hz,rfl⟩)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) hu (fun z hz => (mem_filter.mp hz).2)
    omega
  · have hc := cut hv hw hq
    obtain ⟨p,hp,hpc,hpv⟩ := Rest71.Glen.deepCut hc hr (by decide) Rest71.Glen.deepEE1 (by decide)
    have h1 := MereCount71.glen_flat (l:=85) (b:=286) (n:=103) hg (by omega) (by decide) (by decide)
      (by decide) (by decide) (by decide) ho hv.1 hsize
    have h2 := MereCount71.glen_count (l:=129) (b:=190) (k:=170) (e:=129) (n:=262)
      hg (by omega) ht ht hp hpc (fun z hz => hpv _ ⟨z,hz,rfl⟩) hf hfc
      (fun z hz => by rw [← aeval_eq_eval];exact hfv _ ⟨z,ht hz,rfl⟩)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) hu (fun z hz => (mem_filter.mp hz).2)
    omega
  · have hc := cut hv hw hq
    obtain ⟨p,hp,hpc,hpv⟩ := Rest71.Glen.deepCut hc hr (by decide) Rest71.Glen.deepEE2 (by decide)
    have h1 := MereCount71.glen_flat (l:=85) (b:=286) (n:=127) hg (by omega) (by decide) (by decide)
      (by decide) (by decide) (by decide) ho hv.1 hsize
    have h2 := MereCount71.glen_count (l:=129) (b:=190) (k:=179) (e:=109) (n:=262)
      hg (by omega) ht ht hp hpc (fun z hz => hpv _ ⟨z,hz,rfl⟩) hf hfc
      (fun z hz => by rw [← aeval_eq_eval];exact hfv _ ⟨z,ht hz,rfl⟩)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) hu (fun z hz => (mem_filter.mp hz).2)
    omega
  · have hc := cut hv hw hq
    obtain ⟨p,hp,hpc,hpv⟩ := Rest71.Glen.deepCut hc hr (by decide) Rest71.Glen.deepEE3 (by decide)
    have h1 := MereCount71.glen_flat (l:=85) (b:=286) (n:=115) hg (by omega) (by decide) (by decide)
      (by decide) (by decide) (by decide) ho hv.1 hsize
    have h2 := MereCount71.glen_count (l:=129) (b:=190) (k:=174) (e:=120) (n:=262)
      hg (by omega) ht ht hp hpc (fun z hz => hpv _ ⟨z,hz,rfl⟩) hf hfc
      (fun z hz => by rw [← aeval_eq_eval];exact hfv _ ⟨z,ht hz,rfl⟩)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) hu (fun z hz => (mem_filter.mp hz).2)
    omega
  · have hc := cut hv hw hq
    obtain ⟨p,hp,hpc,hpv⟩ := Rest71.Glen.deepCut hc hr (by decide) Rest71.Glen.deepEE4 (by decide)
    have h1 := MereCount71.glen_flat (l:=85) (b:=286) (n:=66) hg (by omega) (by decide) (by decide)
      (by decide) (by decide) (by decide) ho hv.1 hsize
    have h2 := MereCount71.glen_count (l:=129) (b:=190) (k:=164) (e:=145) (n:=262)
      hg (by omega) ht ht hp hpc (fun z hz => hpv _ ⟨z,hz,rfl⟩) hf hfc
      (fun z hz => by rw [← aeval_eq_eval];exact hfv _ ⟨z,ht hz,rfl⟩)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) hu (fun z hz => (mem_filter.mp hz).2)
    omega
  · have hc := cut hv hw hq
    obtain ⟨p,hp,hpc,hpv⟩ := Rest71.Glen.deepCut hc hr (by decide) Rest71.Glen.deepEE5 (by decide)
    have h1 := MereCount71.glen_flat (l:=85) (b:=286) (n:=130) hg (by omega) (by decide) (by decide)
      (by decide) (by decide) (by decide) ho hv.1 hsize
    have h2 := MereCount71.glen_count (l:=129) (b:=190) (k:=181) (e:=106) (n:=262)
      hg (by omega) ht ht hp hpc (fun z hz => hpv _ ⟨z,hz,rfl⟩) hf hfc
      (fun z hz => by rw [← aeval_eq_eval];exact hfv _ ⟨z,ht hz,rfl⟩)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) hu (fun z hz => (mem_filter.mp hz).2)
    omega
  · have hc := cut hv hw hq
    obtain ⟨p,hp,hpc,hpv⟩ := Rest71.Glen.deepCut hc hr (by decide) Rest71.Glen.deepEE6 (by decide)
    have h1 := MereCount71.glen_flat (l:=85) (b:=286) (n:=97) hg (by omega) (by decide) (by decide)
      (by decide) (by decide) (by decide) ho hv.1 hsize
    have h2 := MereCount71.glen_count (l:=129) (b:=190) (k:=169) (e:=132) (n:=262)
      hg (by omega) ht ht hp hpc (fun z hz => hpv _ ⟨z,hz,rfl⟩) hf hfc
      (fun z hz => by rw [← aeval_eq_eval];exact hfv _ ⟨z,ht hz,rfl⟩)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) hu (fun z hz => (mem_filter.mp hz).2)
    omega
  · have hc := cut hv hw hq
    obtain ⟨p,hp,hpc,hpv⟩ := Rest71.Glen.deepCut hc hr (by decide) Rest71.Glen.deepEE7 (by decide)
    have h1 := MereCount71.glen_flat (l:=85) (b:=286) (n:=130) hg (by omega) (by decide) (by decide)
      (by decide) (by decide) (by decide) ho hv.1 hsize
    have h2 := MereCount71.glen_count (l:=129) (b:=190) (k:=181) (e:=106) (n:=262)
      hg (by omega) ht ht hp hpc (fun z hz => hpv _ ⟨z,hz,rfl⟩) hf hfc
      (fun z hz => by rw [← aeval_eq_eval];exact hfv _ ⟨z,ht hz,rfl⟩)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) hu (fun z hz => (mem_filter.mp hz).2)
    omega
  · have hc := cut hv hw hq
    obtain ⟨p,hp,hpc,hpv⟩ := Rest71.Glen.deepCut hc hr (by decide) Rest71.Glen.deepEE8 (by decide)
    have h1 := MereCount71.glen_flat (l:=85) (b:=286) (n:=64) hg (by omega) (by decide) (by decide)
      (by decide) (by decide) (by decide) ho hv.1 hsize
    have h2 := MereCount71.glen_count (l:=129) (b:=190) (k:=164) (e:=145) (n:=262)
      hg (by omega) ht ht hp hpc (fun z hz => hpv _ ⟨z,hz,rfl⟩) hf hfc
      (fun z hz => by rw [← aeval_eq_eval];exact hfv _ ⟨z,ht hz,rfl⟩)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) hu (fun z hz => (mem_filter.mp hz).2)
    omega
  · have hc := cut hv hw hq
    obtain ⟨p,hp,hpc,hpv⟩ := Rest71.Glen.deepCut hc hr (by decide) Rest71.Glen.deepEE9 (by decide)
    have h1 := MereCount71.glen_flat (l:=85) (b:=286) (n:=116) hg (by omega) (by decide) (by decide)
      (by decide) (by decide) (by decide) ho hv.1 hsize
    have h2 := MereCount71.glen_count (l:=129) (b:=190) (k:=176) (e:=118) (n:=262)
      hg (by omega) ht ht hp hpc (fun z hz => hpv _ ⟨z,hz,rfl⟩) hf hfc
      (fun z hz => by rw [← aeval_eq_eval];exact hfv _ ⟨z,ht hz,rfl⟩)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) hu (fun z hz => (mem_filter.mp hz).2)
    omega
end Koala73.Slices.Orbit.Mere71
end
end

/- MereCove71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.LakeCove71
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t : Finset K} {a d m n : ℕ} {z : K}
open Sail (J Space Series Forms At Seg ProductRing group gen atJet jet jet0 to_curve)
variable {u : Finset K}
def Frame.mere (W : Frame) := 230400 * W.s
def mereRoom (W : Frame) (N : ℕ) : Prop := W.mere^3 * 3 < N * ∏ i, W.wt i
structure MereGrid (W : Frame) (g : Decoders) (t : Finset K) where
  c : At
  T : Finset At
  P : Ideal ProductRing
  dense : Concentrated W.mere (T.image (segPoint group)) P
  projected : ∀ x ∈ T, ∃ z ∈ t, project W.wt c x = atJet g z
variable {W : Frame}
namespace MereGrid
variable (V : MereGrid W g t)
abbrev population := V.T.image (segPoint group)
abbrev sample := sites V.population V.P
def labels : Finset K := t.filter fun z =>
  ∃ x, segPoint group x ∈ V.sample ∧ project W.wt V.c x = atJet g z
theorem sub : V.labels ⊆ t := filter_subset _ _
theorem labelled (y : Seg → Generic) (hy : y ∈ V.sample) :
    ∃ z ∈ V.labels, ∃ x, y = segPoint group x ∧ project W.wt V.c x = atJet g z := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp (mem_filter.mp hy).1
  obtain ⟨z,hz,hp⟩ := V.projected x hx
  exact ⟨z,mem_filter.mpr ⟨hz,x,hy,hp⟩,x,rfl,hp⟩
set_option linter.unusedSectionVars false in
include V in
theorem large : (Fintype.card (Fin 2) : ℚ) < W.mere := by
  rw [Fintype.card_fin]
  exact_mod_cast (show 2 < W.mere by have := W.spos; unfold Frame.mere; omega)
set_option linter.unusedSectionVars false in
include V in
theorem one_lt : 1 < (W.mere : ℚ) := by
  exact_mod_cast (show 1 < W.mere by have := W.spos; unfold Frame.mere; omega)
set_option linter.unusedSectionVars false in
include V in
theorem pay_pos : 0 < (W.mere : ℚ) := by linarith [V.one_lt]
def floor : Ideal (Forms) := V.P.comap (lineLift group)
def locus : Ideal (Forms) := downstairs W.wt V.c V.floor
variable {p : Forms}
theorem identity (h : W.Bound n p) (he : n < W.mere) (hv : ∀ z ∈ V.labels, eval (atJet g z) p = 0) : p ∈ V.locus := by
  obtain ⟨Q,hQ,hq⟩ := W.lift_cost h V.c
  have hm : Q ∈ V.P := by
    refine V.dense.impose V.pay_pos (by decide : 0 < 1) ?_ ?_
    · intro y hy
      obtain ⟨z,hz,x,rfl,hx⟩ := V.labelled y hy
      rw [thick_one,aeval_eq_eval,seg_eval,hq,eval_pull,hx,hv z hz]
    · rw [Nat.cast_one,mul_one]; exact_mod_cast hQ.trans_lt he
  have hm' := V.dense.graph_mod V.one_lt V.large Q
  rw [hq] at hm'
  change lineLift group (pull W.wt V.c p) ∈ V.P
  simpa only [sub_sub_cancel] using V.P.sub_mem hm hm'
theorem dim_locus : dim V.locus = dim V.P := by
  rw [locus,down_dim _ W.pos]
  let g : Forms ⧸ V.floor →ₐ[Generic] ProductRing ⧸ V.P :=
    Ideal.quotientMapₐ V.P (lineLift group) le_rfl
  have hg (p : Forms) : g (Ideal.Quotient.mk V.floor p) =
      Ideal.Quotient.mk V.P (lineLift group p) := rfl
  apply (natDegree_affineHilbertPolynomial_eq_of_finite_of_injective g _ _).symm
  · apply RingHom.Finite.of_surjective
    intro a
    obtain ⟨P,rfl⟩ := Ideal.Quotient.mk_surjective a
    refine ⟨Ideal.Quotient.mk V.floor (seg group P),?_⟩
    exact (Ideal.Quotient.eq.mpr (V.dense.graph_mod V.one_lt V.large P)).symm
  · intro a b hab
    obtain ⟨u,rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨v,rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [hg,hg,Ideal.Quotient.eq] at hab
    rw [Ideal.Quotient.eq]
    change lineLift group (u-v) ∈ V.P
    rwa [map_sub]
theorem different (y : K) : ∃ z ∈ V.labels, g z ≠ g y := by
  by_contra! hn
  have hv : 0 < dim V.locus := V.dense.positive.trans_eq V.dim_locus.symm
  obtain ⟨i,hi⟩ := Screen.varying hv (atJet g)
  apply hi y
  apply V.identity (n:=10*W.s)
  · intro k
    exact ((WeightCap.var _).mono (W.color_cap k i)).sub ((WeightCap.const _).mono (by omega))
  · unfold Frame.mere; have := W.spos; omega
  intro z hz
  have he : atJet g z = atJet g y := by funext l; simp [atJet,jet,hn z hz]
  rw [map_sub,eval_X,eval_C,he,sub_self]
end MereGrid
variable {p q : Series}
variable {N : ℕ}
theorem mere_sampleRest (W : Frame) (hw : mereRoom W N) (hg : Glen71 r g t a) (hs : u ⊆ t)
    (hl : N ≤ u.card) : Nonempty (MereGrid W g u) := by
  obtain ⟨c,T,hT,hproj⟩ := full_fibres W.pos W.wchar (u.image (atJet g))
  have hji : Set.InjOn (atJet g) (t : Set K) := hg.toSprig71.strand_inj 2
  rw [card_image_of_injOn (hji.mono
    (show (u:Set K) ⊆ (t:Set K) from fun _ hx => hs hx))] at hT
  let p : ℕ → ℚ := fun i => (W.mere : ℚ)^i
  have hbudget : 0 < W.mere := Nat.mul_pos (by decide) W.spos
  have hp (i : ℕ) : 0 < p i := by unfold p;positivity
  have hc : W.mere^3 * 3 < T.card := by
    rw [hT]
    exact Nat.lt_of_lt_of_le hw (Nat.mul_le_mul_right _ hl)
  obtain ⟨P,hcl,_⟩ := Sail.bill.choose (T:=T) (p:=p) (by simp [p]) hp
    (by rw [Sail.axis_size];unfold p;exact_mod_cast hc)
  refine ⟨⟨c,T,P,⟨p,hp,?_,hcl⟩,?_⟩⟩
  · unfold p
    rw [←pow_succ,Nat.sub_add_cancel hcl.positive]
  · intro x hx
    obtain ⟨z,hz,he⟩ := mem_image.mp (hproj x hx)
    exact ⟨z,hz,he.symm⟩
namespace Travel
variable (M : Travel W)
open Screen
theorem mere_capRest (hw : mereRoom W N) (hg : Glen71 r g t a) (hd : a ≤ 131500) (hs : u ⊆ t)
    (hv : ∀ z ∈ u, (M.field 0).Path (jet g z))
    (hn : ∀ z ∈ u, eval (jet g z) M.base ≠ 0) : u.card < N := by
  by_contra! hl
  obtain ⟨V⟩ := mere_sampleRest W hw hg hs hl
  have hc : OnCurve (atJet g) g V.labels (Sail.gen M.base) M.reader 131500 :=
    fun z hz _ hj => M.read_path (hv z (V.sub hz)) _ hj
  choose F hf he using fun l => W.lift_cost (M.costed l) V.c
  have hx (y : At) (z : K) (hy : project W.wt V.c y = atJet g z) (l : MereScreen71.Slots71) :
      eval (segPoint group y) (F l) = MereScreen71.coords71 (atJet g) (Sail.gen M.base) M.reader z l := by
    rw [seg_eval,he,eval_pull,hy]
    rfl
  apply MereScreen71.by_lift71 hg.toSprig71 hd hg.full (V.sub.trans hs) hc (s:=W.s) W.spos le_rfl le_rfl
    _ V.dense (by simp [Frame.mere]) hf
  · intro v hh
    obtain ⟨z,hz,y,rfl,hy⟩ := V.labelled v hh
    exact ⟨z,hz,hx y z hy⟩
  · intro z hz
    obtain ⟨y,hy,hy'⟩ := (mem_filter.mp hz).2
    exact ⟨_,hy,hx y z hy'⟩
  · intro y
    obtain ⟨z,hz,hne⟩ := V.different y
    refine ⟨z,mem_filter.mpr ⟨hz,?_⟩,hne⟩
    rw [Sail.to_curve]; exact (map_ne_zero_iff _ injGeneric).mpr (hn z (V.sub hz))
end Travel
namespace Drive
variable (h : Drive W p q)
include h
theorem mere_rejectRest (hr : mereRoom W N) (hg : Glen71 r g t a) (hd : a ≤ 131500) (hsu : u ⊆ t) (hl : N + 72000000000000 ≤ u.card)
    (hne : p ≠ 0) (ht : p.totalDegree ≤ 48) (hw : WeightCap Fin.val 1 p)
    (hv : ∀ z ∈ u, eval (jet g z) q =
      eval (jet g z) p * Polynomial.derivative (jet g z 2)) : False := by
  let U := u.filter fun z => eval (jet g z) p = 0
  have hu := LakeRidge71.glen_margin (u:=U) hg ((filter_subset _ _).trans hsu) hd hne ht hw
    (fun z hz => (mem_filter.mp hz).2)
  have he : (u \ U).card < N := by
    apply Travel.mere_capRest (drive h) hr hg hd (show u \ U ⊆ t from sdiff_subset.trans hsu)
    · exact fun z hz => h.path (hv _ (mem_sdiff.mp hz).1)
    · exact fun z hz he => (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨(mem_sdiff.mp hz).1,he⟩)
  rw [card_sdiff_of_subset (show U ⊆ u from filter_subset _ _)] at he
  omega
end Drive
variable {f : Quad} {b w : ℕ}
theorem Fraction.mere_avoidRest (hr : mereRoom W N) (h : Fraction b w p q) (hs : Price W b w)
    (hg : Glen71 r g t a) (hd : a ≤ 131500) (hsu : u ⊆ t) (hl : N + 72000000000000 ≤ u.card)
    (hv : ∀ z ∈ u, eval (jet g z) q =
      eval (jet g z) p * Polynomial.derivative (jet g z 2)) : False := by
  have hw : WeightCap Fin.val 1 p := h.dlo.mono (by have := hs.cap;omega)
  have ht : p.totalDegree ≤ 48 := h.den.trans ((Nat.sub_le ..).trans hs.hi)
  have hh : Drive W p q := by
    refine ⟨hs.gain,hs.pace,?_,?_,low_index (ht.trans_lt (by decide)) hw (by decide)⟩
    · intro i
      fin_cases i
      · exact (((WeightCap.of_total h.den).scale _).decrease _ hs.x).mono hs.dx
      · exact ((h.dlo.scale _).decrease _ hs.y).mono hs.dy
    intro i
    fin_cases i
    · exact (((WeightCap.of_total h.num).scale _).decrease _ hs.x).mono hs.nx
    · exact ((h.nlo.scale _).decrease _ hs.y).mono hs.ny
  exact hh.mere_rejectRest hr hg hd hsu hl h.ne ht hw hv
theorem mere_blockedRest (hN : 1000000000000000 ≤ N) (hb : b≤16) (hi : w≤4) (hr : mereRoom W N) (hs : Price W b w) (hg : Glen71 r g t a) (hd : a ≤ 131500)
    (hsu : u ⊆ t) (hl : N + 72000000000000 ≤ u.card)
    (ht : f.totalDegree ≤ b) (hw : WeightCap Fin.val w f)
    (hv : ∀ z ∈ u, eval (LakeRidge71.jet g z) f = 0) : f = 0 := by
  by_cases hj : (3 : Fin 4) ∈ f.vars
  · obtain ⟨h,he⟩ := separate ht hs.hi hw hs.lo hs.cap hj
    exact (h.mere_avoidRest hr hs hg hd hsu hl fun z hz => he _ _ (hv z hz)).elim
  have he : shrink f = 0 := by
    apply LakeRidge71.glen_sparseOn hg hsu hd (roomRest (by omega : 1000000000000000 ≤ u.card)) (by decide)
      (LakeRidge71.weight_limit_at (shrink_degree (ht.trans hb)) (shrink_weight (hw.mono hi)) (by decide))
    intro z hz
    exact (shrink_eval hj g z).trans (hv z hz)
  rw [← unshrink hj,he,map_zero]
theorem mere_crownB_limit (hg : Glen71 r g t a) (hd : a ≤ 131500)
    (hsu : u ⊆ t) (hl : 82632000000000001 ≤ u.card)
    (ht : f.totalDegree ≤ 9) (hw : WeightCap Fin.val 4 f)
    (hv : ∀ z ∈ u, eval (LakeRidge71.jet g z) f = 0) : f = 0 :=
  mere_blockedRest (N:=82560000000000001) (by decide) (by decide) (by decide)
    (by rw [mereRoom,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_zero]; decide +kernel)
    crownB_price hg hd hsu hl ht hw hv
end Koala73.Slices.Orbit.LakeCove71
end
end

/- DeltaPair71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 39000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Delta71
open Glen71
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol Filtration
open LakeCount71
open Filtration.Third71
open Power71 (missed Maximal)
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t u : Finset K} {a k w q N : ℕ}
variable {f h : Forms}
theorem branchK (hg : Glen71 r g t a) (hd : a ≤ 131072)
    (hm : ∀ z ∈ t, 178469 ≤ (marks r (g z)).card) (ho : Maximal g t 85 h)
    (hh : Slab71.Block 85 (pts g t) h) (hw : 3 ≤ weightedTotalDegree Fin.val h)
    {y : Forms} (hf : Canvas71.Bounded g t 35 87 262 y) (hdiv : h ∣ y)
    (hq : 1 ≤ h.totalDegree) : (missed g t h).card ≤ 80670425163561439 := by
  have hr := fits hg hd hm
  have hs : missed g t h ⊆ t := filter_subset _ _
  have hc := cut hh hw hq
  obtain ⟨v,hv,hu⟩ := Glen71.block hr hs 122 (by decide)
  have hn := Rest71.Glen.limitK hr hc hv
  obtain ⟨p,hp,hpc,hpv⟩ := Rest71.Glen.deepCut hc hr (by decide) Rest71.Glen.deepK (by decide)
  have h1 := LakeCount71.glen_step (l:=85) (b:=286) (n:=81) hg (by omega) (by decide) (by decide)
    (by decide) (by decide) (by decide) ho hv.1 hn
  obtain ⟨u,hu₀,hcu,huv⟩ := hf.slice hdiv hw hq
  have ht : missed g (missed g t h) v ⊆ missed g t h := filter_subset _ _
  have h2 := LakeCount71.glen_count (l:=122) (b:=200) (k:=173) (e:=131) (n:=246)
    hg (by omega) (ht.trans hs) ht hp hpc (fun z hz => hpv _ ⟨z,ht hz,rfl⟩) hu₀ hcu
    (fun z hz => huv z (ht hz))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) hu (fun z hz => (mem_filter.mp hz).2)
  omega
theorem branchL (hg : Glen71 r g t a) (hd : a ≤ 131072)
    (hm : ∀ z ∈ t, 178469 ≤ (marks r (g z)).card) (ho : Maximal g t 0 h)
    (hh : Slab71.Block 0 (pts g t) h) (hw : 3 ≤ weightedTotalDegree Fin.val h)
    {y : Forms} (hf : Canvas71.Bounded g t 35 87 262 y) (hdiv : h ∣ y)
    (hq : 4 ≤ h.totalDegree) : (missed g t h).card ≤ 52754489043031628 := by
  have hr := fits hg hd hm
  have hs : missed g t h ⊆ t := filter_subset _ _
  have hc := cut hh hw hq
  obtain ⟨v,hv,hu⟩ := Glen71.block hr hs 132 (by decide)
  have hn := Rest71.Glen.limitL hr hc hv
  obtain ⟨p,hp,hpc,hpv⟩ := Rest71.Glen.deepCut hc hr (by decide) Rest71.Glen.deepL (by decide)
  have h1 := LakeCount71.glen_step (l:=0) (b:=24583) (n:=29) hg (by omega) (by decide) (by decide)
    (by decide) (by decide) (by decide) ho hv.1 hn
  obtain ⟨u,hu₀,hcu,huv⟩ := hf.slice hdiv hw hq
  have ht : missed g (missed g t h) v ⊆ missed g t h := filter_subset _ _
  have h2 := LakeCount71.glen_count (l:=132) (b:=185) (k:=238) (e:=83) (n:=243)
    hg (by omega) (ht.trans hs) ht hp hpc (fun z hz => hpv _ ⟨z,ht hz,rfl⟩) hu₀ hcu
    (fun z hz => huv z (ht hz))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) hu (fun z hz => (mem_filter.mp hz).2)
  omega
end Koala73.Slices.Orbit.Delta71
end
end

/- DeltaPrice71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Koala73.Slices.Orbit.Canvas71
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol Filtration
open Filtration.Third71 LakeCount71 Pivot71.Tail.Canvas
open Power71 (missed)
open scoped Polynomial Classical
variable {g : Decoders} {t : Finset K} {n w : ℕ} {h : Forms}
open Power71 (Maximal)
variable {U₀ : Finset K} {k l H e : ℕ}
variable {q : Forms} {a b B : ℕ} {r : I → K}
theorem Jet.delta_tight (hj : Jet g U₀ n) (hg : Glen71 r g t a) (hd : a ≤ 131500)
    (hn : 27 ≤ n) (hu : n ≤ 300) (hs : U₀ ⊆ t) (ho : Maximal g U₀ l h)
    (hq : q ≠ 0) (hc : cap H B q) (hv : ∀ x ∈ pts g U₀, q ∈ thick x (k+1))
    (hh : B + 5*H < e*(k+1)) (he : 0 < e) (hb : e ≤ b)
    (hl : 24582 < b*(l+1)) :
    (missed g U₀ h).card * 1056 ≤ 235900*(n+2)*(235900*(n+2))*b*e := by
  obtain ⟨f,hf,hfc,hfv⟩ := hj
  have ht : missed g U₀ h ⊆ U₀ := filter_subset _ _
  exact Canvas71.glen_tight_count (k:=k) hg hd (ht.trans hs) ht hq hc
    (fun z hz => hv _ ⟨z,ht hz,rfl⟩) hf hfc
    (fun z hz => by rw [← aeval_eq_eval]; exact hfv _ ⟨z,ht hz,rfl⟩)
    hn hu hh he hb hl ho (fun z hz => (mem_filter.mp hz).2)
end Koala73.Slices.Orbit.Canvas71
end
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.LakeCove71
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t : Finset K} {a d m n : ℕ} {z : K}
open Sail (J Space Series Forms At Seg ProductRing group gen atJet jet jet0 to_curve)
variable {u : Finset K}
variable {f : Quad}
def delta5 : Frame :=
  ⟨![2,5,10],5,by decide,by intro i;fin_cases i <;> decide,
    by intro i;fin_cases i <;> decide,by decide,
    by rw [Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_zero]; decide +kernel⟩
theorem delta5_price : Price delta5 5 4 := by
  constructor
  all_goals try (intro i;fin_cases i)
  all_goals norm_num [Frame.cost,colour,group,delta5,Fin.ext_iff,J]
theorem delta5_limit (hg : Glen71 r g t a) (hd : a ≤ 131500)
    (hsu : u ⊆ t) (hl : 49300328546250001 ≤ u.card)
    (ht : f.totalDegree ≤ 5) (hw : WeightCap Fin.val 4 f)
    (hv : ∀ z ∈ u, eval (LakeRidge71.jet g z) f = 0) : f = 0 :=
  glen_blockedRest (N:=49228328546250001) (by decide) (by decide) (by decide)
    (by rw [allowsRest,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_zero]; decide +kernel)
    delta5_price hg hd hsu hl ht hw hv
def delta8 : Frame :=
  ⟨![2,8,16],8,by decide,by intro i;fin_cases i <;> decide,
    by intro i;fin_cases i <;> decide,by decide,
    by rw [Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_zero]; decide +kernel⟩
theorem delta8_price : Price delta8 8 4 := by
  constructor
  all_goals try (intro i;fin_cases i)
  all_goals norm_num [Frame.cost,colour,group,delta8,Fin.ext_iff,J]
theorem delta8_limit (hg : Glen71 r g t a) (hd : a ≤ 131500)
    (hsu : u ⊆ t) (hl : 78837325674000001 ≤ u.card)
    (ht : f.totalDegree ≤ 8) (hw : WeightCap Fin.val 4 f)
    (hv : ∀ z ∈ u, eval (LakeRidge71.jet g z) f = 0) : f = 0 :=
  glen_blockedRest (N:=78765325674000001) (by decide) (by decide) (by decide)
    (by rw [allowsRest,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_zero]; decide +kernel)
    delta8_price hg hd hsu hl ht hw hv
end Koala73.Slices.Orbit.LakeCove71
end
end

/- DeltaCellsBB71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 86000000
set_option maxRecDepth 48000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Rest71.Glen
open Finset Filtration Geometry Slab71 MvPolynomial
theorem deepBB : rows 0 4 2 0 0 0 270 = 1003412033122494 := by decide +kernel
theorem priceBB0 : rows 0 4 2 139 0 45 295 = 853917698075533 := by decide +kernel
theorem priceBB3 : rows 0 4 2 139 3 1 531 = 1004183971694893 := by decide +kernel
end Koala73.Rest71.Glen
end
end

/- DeltaCellsCC71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 86000000
set_option maxRecDepth 48000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Rest71.Glen
open Finset Filtration Geometry Slab71 MvPolynomial
theorem deepCC : rows 0 4 6 0 0 0 327 = 1004144233647347 := by decide +kernel
theorem priceCC0 : rows 0 4 6 212 0 45 337 = 921593558409984 := by decide +kernel
theorem priceCC3 : rows 0 4 6 212 3 1 562 = 1004193688517026 := by decide +kernel
end Koala73.Rest71.Glen
end
end

/- DeltaCellsZZ71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 86000000
set_option maxRecDepth 48000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Rest71.Glen
open Finset Filtration Geometry Slab71 MvPolynomial
theorem deepZZ : rows 0 4 9 0 0 0 468 = 1004724316624444 := by decide +kernel
theorem priceZZ0 : rows 0 4 9 387 0 45 464 = 990198019470276 := by decide +kernel
theorem priceZZ3 : rows 0 4 9 387 3 1 637 = 1004555009682898 := by decide +kernel
end Koala73.Rest71.Glen
end
end

/- DeltaFourth71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 86000000
set_option maxRecDepth 48000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Rest71.Glen
open Finset Filtration Geometry Slab71 MvPolynomial
open ProximityPrize.Benchmark Koala73.Protocol Slices Slices.Orbit Filtration.Third71
variable {S T : Points} {k z y M R : ℕ} {h v : Forms} {r : I → K}
attribute [local irreducible] layers rows
theorem limitBB (hr : Fits r S) (hc : Cut S T 0 4 2 h) (hh : Block 139 T v) :
    v.totalDegree ≤ 44 ∧ weightedTotalDegree Fin.val v ≤ 2 := by
  have ht : weightedTotalDegree Fin.val v ≤ 3*v.totalDegree :=
    Loom.cap_equiv.mpr (((WeightCap.of_total (p:=v) le_rfl).scale 3).decrease _
      (fun i => by rw [mul_one]; exact Nat.le_of_lt_succ i.isLt))
  have h0 : weightedTotalDegree Fin.val v < 0 ∨ v.totalDegree < 45 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hh (by decide) (by decide) priceBB0 (by decide) (Nat.le_of_not_lt h₁))
  have h3 : weightedTotalDegree Fin.val v < 3 ∨ v.totalDegree < 1 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hh (by decide) (by decide) priceBB3 (by decide) (Nat.le_of_not_lt h₁))
  omega
theorem limitCC (hr : Fits r S) (hc : Cut S T 0 4 6 h) (hh : Block 212 T v) :
    v.totalDegree ≤ 44 ∧ weightedTotalDegree Fin.val v ≤ 2 := by
  have ht : weightedTotalDegree Fin.val v ≤ 3*v.totalDegree :=
    Loom.cap_equiv.mpr (((WeightCap.of_total (p:=v) le_rfl).scale 3).decrease _
      (fun i => by rw [mul_one]; exact Nat.le_of_lt_succ i.isLt))
  have h0 : weightedTotalDegree Fin.val v < 0 ∨ v.totalDegree < 45 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hh (by decide) (by decide) priceCC0 (by decide) (Nat.le_of_not_lt h₁))
  have h3 : weightedTotalDegree Fin.val v < 3 ∨ v.totalDegree < 1 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hh (by decide) (by decide) priceCC3 (by decide) (Nat.le_of_not_lt h₁))
  omega
theorem limitZZ (hr : Fits r S) (hc : Cut S T 0 4 9 h) (hh : Block 387 T v) :
    v.totalDegree ≤ 44 ∧ weightedTotalDegree Fin.val v ≤ 2 := by
  have ht : weightedTotalDegree Fin.val v ≤ 3*v.totalDegree :=
    Loom.cap_equiv.mpr (((WeightCap.of_total (p:=v) le_rfl).scale 3).decrease _
      (fun i => by rw [mul_one]; exact Nat.le_of_lt_succ i.isLt))
  have h0 : weightedTotalDegree Fin.val v < 0 ∨ v.totalDegree < 45 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hh (by decide) (by decide) priceZZ0 (by decide) (Nat.le_of_not_lt h₁))
  have h3 : weightedTotalDegree Fin.val v < 3 ∨ v.totalDegree < 1 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hh (by decide) (by decide) priceZZ3 (by decide) (Nat.le_of_not_lt h₁))
  omega
end Koala73.Rest71.Glen
end
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 39000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Delta71
open Glen71
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol Filtration
open LakeCount71
open Filtration.Third71
open Power71 (missed Maximal)
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t u : Finset K} {a k w q N : ℕ}
variable {f h : Forms}
theorem branchBB (hg : Glen71 r g t a) (hd : a ≤ 131072)
    (hm : ∀ z ∈ t, 178469 ≤ (marks r (g z)).card)
    (hh : Slab71.Block 0 (pts g t) h) (hw : 4 ≤ weightedTotalDegree Fin.val h)
    (hq : 2 ≤ h.totalDegree) : (missed g t h).card ≤ 37135524966853333 := by
  have hr := fits hg hd hm
  have hs : missed g t h ⊆ t := filter_subset _ _
  have hc := cut hh hw hq
  obtain ⟨p,hp,hpc,hpv⟩ := Rest71.Glen.deepCut hc hr (by decide) Rest71.Glen.deepBB (by decide)
  obtain ⟨v,hv,hu⟩ := Slab71.high_maximal (by decide : 139 ≤ 1800) hp
    ⟨hpc.1.mono (by decide),hpc.2.mono (by decide)⟩
    (fun x hx => thick_anti _ (by decide : 139+1 ≤ 270+1) (hpv x hx))
  have hn := Rest71.Glen.limitBB hr hc hv
  have h1 := LakeCount71.first (N:=200000000000000) g (missed g t h) hv.1
    (hn.1.trans (by decide : 44 ≤ 44)) hn.2
    (fun {u} hsub hl {p} => Glen71.narrow hg (by omega) (hsub.trans hs) hl)
  obtain ⟨f,hf⟩ := Canvas71.delta_jet hg hd
  have hdiv : h ∣ f := hh.first (by decide) f ⟨hf.box.1.mono (by decide),hf.box.2.mono (by decide)⟩
    (fun _ hz => thick_one.mpr (hf.on _ hz))
  have h2 := (hf.delta (n:=240) hdiv hw hq (by decide)).delta_tight (l:=139) (b:=176) (k:=270) (e:=68)
    hg (by omega) (by decide) (by decide) hs hu hp hpc hpv (by decide) (by decide) (by decide) (by decide)
  omega
theorem branchCC (hg : Glen71 r g t a) (hd : a ≤ 131072)
    (hm : ∀ z ∈ t, 178469 ≤ (marks r (g z)).card)
    (hh : Slab71.Block 0 (pts g t) h) (hw : 4 ≤ weightedTotalDegree Fin.val h)
    (hq : 6 ≤ h.totalDegree) : (missed g t h).card ≤ 16820539021010909 := by
  have hr := fits hg hd hm
  have hs : missed g t h ⊆ t := filter_subset _ _
  have hc := cut hh hw hq
  obtain ⟨p,hp,hpc,hpv⟩ := Rest71.Glen.deepCut hc hr (by decide) Rest71.Glen.deepCC (by decide)
  obtain ⟨v,hv,hu⟩ := Slab71.high_maximal (by decide : 212 ≤ 1800) hp
    ⟨hpc.1.mono (by decide),hpc.2.mono (by decide)⟩
    (fun x hx => thick_anti _ (by decide : 212+1 ≤ 327+1) (hpv x hx))
  have hn := Rest71.Glen.limitCC hr hc hv
  have h1 := LakeCount71.first (N:=200000000000000) g (missed g t h) hv.1
    (hn.1.trans (by decide : 44 ≤ 44)) hn.2
    (fun {u} hsub hl {p} => Glen71.narrow hg (by omega) (hsub.trans hs) hl)
  obtain ⟨f,hf⟩ := Canvas71.delta_jet hg hd
  have hdiv : h ∣ f := hh.first (by decide) f ⟨hf.box.1.mono (by decide),hf.box.2.mono (by decide)⟩
    (fun _ hz => thick_one.mpr (hf.on _ hz))
  have h2 := (hf.delta (n:=236) hdiv hw hq (by decide)).delta_tight (l:=212) (b:=116) (k:=327) (e:=48)
    hg (by omega) (by decide) (by decide) hs hu hp hpc hpv (by decide) (by decide) (by decide) (by decide)
  omega
theorem branchZZ (hg : Glen71 r g t a) (hd : a ≤ 131072)
    (hm : ∀ z ∈ t, 178469 ≤ (marks r (g z)).card)
    (hh : Slab71.Block 0 (pts g t) h) (hw : 4 ≤ weightedTotalDegree Fin.val h)
    (hq : 9 ≤ h.totalDegree) : (missed g t h).card ≤ 4483862257075757 := by
  have hr := fits hg hd hm
  have hs : missed g t h ⊆ t := filter_subset _ _
  have hc := cut hh hw hq
  obtain ⟨p,hp,hpc,hpv⟩ := Rest71.Glen.deepCut hc hr (by decide) Rest71.Glen.deepZZ (by decide)
  obtain ⟨v,hv,hu⟩ := Slab71.high_maximal (by decide : 387 ≤ 1800) hp
    ⟨hpc.1.mono (by decide),hpc.2.mono (by decide)⟩
    (fun x hx => thick_anti _ (by decide : 387+1 ≤ 468+1) (hpv x hx))
  have hn := Rest71.Glen.limitZZ hr hc hv
  have h1 := LakeCount71.first (N:=200000000000000) g (missed g t h) hv.1
    (hn.1.trans (by decide : 44 ≤ 44)) hn.2
    (fun {u} hsub hl {p} => Glen71.narrow hg (by omega) (hsub.trans hs) hl)
  obtain ⟨f,hf⟩ := Canvas71.delta_jet hg hd
  have hdiv : h ∣ f := hh.first (by decide) f ⟨hf.box.1.mono (by decide),hf.box.2.mono (by decide)⟩
    (fun _ hz => thick_one.mpr (hf.on _ hz))
  have h2 := (hf.delta (n:=233) hdiv hw hq (by decide)).delta_tight (l:=387) (b:=64) (k:=468) (e:=23)
    hg (by omega) (by decide) (by decide) hs hu hp hpc hpv (by decide) (by decide) (by decide) (by decide)
  omega
theorem branchM (hg : Glen71 r g t a) (hd : a ≤ 131072)
    (hm : ∀ z ∈ t, 178469 ≤ (marks r (g z)).card)
    (hh : Slab71.Block 0 (pts g t) h) (hw : 4 ≤ weightedTotalDegree Fin.val h)
    (hq : 8 ≤ h.totalDegree) : (missed g t h).card ≤ 8582511783850909 := by
  have hr := fits hg hd hm
  have hs : missed g t h ⊆ t := filter_subset _ _
  have hc := cut hh hw hq
  obtain ⟨p,hp,hpc,hpv⟩ := Rest71.Glen.deepCut hc hr (by decide) Rest71.Glen.deepM (by decide)
  obtain ⟨v,hv,hu⟩ := Slab71.high_maximal (by decide : 292 ≤ 1800) hp
    ⟨hpc.1.mono (by decide),hpc.2.mono (by decide)⟩
    (fun x hx => thick_anti _ (by decide : 292+1 ≤ 390+1) (hpv x hx))
  have hn := Rest71.Glen.limitM hr hc hv
  have h1 := LakeCount71.first (N:=200000000000000) g (missed g t h) hv.1
    (hn.1.trans (by decide : 43 ≤ 44)) hn.2
    (fun {u} hsub hl {p} => Glen71.narrow hg (by omega) (hsub.trans hs) hl)
  obtain ⟨f,hf⟩ := Canvas71.delta_jet hg hd
  have hdiv : h ∣ f := hh.first (by decide) f ⟨hf.box.1.mono (by decide),hf.box.2.mono (by decide)⟩
    (fun _ hz => thick_one.mpr (hf.on _ hz))
  have h2 := (hf.delta (n:=234) hdiv hw hq (by decide)).delta_tight (l:=292) (b:=84) (k:=390) (e:=34)
    hg (by omega) (by decide) (by decide) hs hu hp hpc hpv (by decide) (by decide) (by decide) (by decide)
  omega
end Koala73.Slices.Orbit.Delta71
end
end

/- MereFloor71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 39000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Glen71
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol Filtration
open LakeCount71
open Filtration.Third71
open Power71 (missed Maximal)
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t u : Finset K} {a k w q N : ℕ}
variable {f h : Forms}
theorem mere_floor (hg₀ : Sprig71 r g t a) (hl : 88802302445381819 ≤ t.card)
    (hm : ∀ z ∈ t, 178469 ≤ (marks r (g z)).card) : 131073 ≤ a := by
  have hg : Glen71 r g t a := ⟨hg₀,hm⟩
  by_contra! he
  have hd : a ≤ 131072 := by omega
  have hr : Rest71.Glen.Fits r (pts g t) := fits hg hd hm
  obtain ⟨h,hh,ho⟩ := Glen71.block hr (Subset.refl _) 0 (by decide)
  obtain ⟨ht,h5,hw5,h3,h4⟩ := Rest71.Glen.limitG hr hh
  have hu := weight h
  have hd' : a ≤ 131500 := by omega
  by_cases hx : 4 ≤ weightedTotalDegree Fin.val h
  · by_cases hy : h.totalDegree ≤ 5
    · have h1 := LakeCount71.first (N:=49300328546250000) g t hh.1 hy hw5
        (fun {u} hs hl {p} => LakeCove71.delta5_limit hg hd' hs hl)
      have h2 := Delta71.branchBB hg hd hm hh hx (by omega)
      omega
    by_cases hz : h.totalDegree ≤ 7
    · have h1 := LakeCount71.first (N:=68991659964750000) g t hh.1 hz hw5
        (fun {u} hs hl {p} => LakeCove71.glen_restB_limit hg hd' hs hl)
      have h2 := Delta71.branchCC hg hd hm hh hx (by omega)
      omega
    by_cases h8 : h.totalDegree ≤ 8
    · have h1 := LakeCount71.first (N:=78837325674000000) g t hh.1 h8 hw5
        (fun {u} hs hl {p} => LakeCove71.delta8_limit hg hd' hs hl)
      have h2 := Delta71.branchM hg hd hm hh hx (by omega)
      omega
    have h1 := LakeCount71.first (N:=82632000000000000) g t hh.1 (h4 hx) hw5
      (fun {u} hs hl {p} => LakeCove71.mere_crownB_limit hg hd' hs hl)
    have h2 := Delta71.branchZZ hg hd hm hh hx (by omega)
    omega
  obtain ⟨y,hy₀⟩ := Canvas71.delta_jet hg hd
  by_cases hy : 3 ≤ weightedTotalDegree Fin.val h
  · have hw3 : weightedTotalDegree Fin.val h ≤ 3 := by omega
    by_cases hq : h.totalDegree ≤ 4
    · have h1 := LakeCount71.first (N:=9972000000000000) g t hh.1 hq hw3
        (fun {u} hs hl {p} => LakeCove71.glen_firthA_limit hg hd' hs hl)
      have h2 := Mere71.branchA hg hd hm ho hh hy (by omega)
      omega
    have h1 := LakeCount71.first (N:=34531829982375000) g t hh.1
      (by have := h3 hy;omega : h.totalDegree ≤ 14) hw3
      (fun {u} hs hl {p} => LakeCove71.glen_restA_limit hg hd' hs hl)
    have hdiv := hh.first (by decide) y
      ⟨hy₀.box.1.mono (by decide),hy₀.box.2.mono (by decide)⟩
      (fun _ hz => thick_one.mpr (hy₀.on _ hz))
    have h2 := Delta71.branchL hg hd hm ho hh hy hy₀ hdiv (by omega)
    omega
  obtain ⟨v,hv,hvo⟩ := Glen71.block hr (Subset.refl _) 21 (by decide)
  have hn := Rest71.Glen.limitF hr hv
  by_cases hz : 3 ≤ weightedTotalDegree Fin.val v
  · have h1 := LakeCount71.first (N:=200000000000000) g t hh.1 (by omega : h.totalDegree ≤ 44)
      (by omega : weightedTotalDegree Fin.val h ≤ 2) (fun {u} hs hl {p} => narrow hg hd' hs hl)
    have h2 := MereCount71.glen_flat (l:=0) (b:=24583) (n:=33) hg hd' (by decide) (by decide)
      (by decide) (by decide) (by decide) ho hv.1 hn
    have := weight v
    have h3' := branchD hg hd hm hvo hv hz (by omega)
    omega
  obtain ⟨x₀,hx₀,hxo₀⟩ := Glen71.block hr (Subset.refl _) 85 (by decide)
  obtain ⟨x,hx,hxo,hdiv⟩ := hy₀.block (by decide) (by decide) hx₀ hxo₀
  have hi := Rest71.Glen.limitI hr hx
  by_cases h3' : 3 ≤ weightedTotalDegree Fin.val x
  · have h1 := LakeCount71.first (N:=200000000000000) g t hv.1 (by omega : v.totalDegree ≤ 44)
      (by omega : weightedTotalDegree Fin.val v ≤ 2) (fun {u} hs hl {p} => narrow hg hd' hs hl)
    have h2 := MereCount71.glen_flat (l:=21) (b:=1118) (n:=60) hg hd' (by decide) (by decide)
      (by decide) (by decide) (by decide) hvo hx.1 hi
    have := weight x
    have h3'' := Delta71.branchK hg hd hm hxo hx h3' hy₀ hdiv (by omega)
    omega
  have hdeg : x.totalDegree ≤ 44 := by
    have h₀ : x.totalDegree < 41 := Nat.lt_of_not_ge
      (Rest71.Glen.ban hr (by decide : 85 ≤ 155) hx (by decide) (by decide) Rest71.Glen.priceI0
        (by decide) (Nat.zero_le (weightedTotalDegree Fin.val x)))
    omega
  have h1 := LakeCount71.first (N:=200000000000000) g t hx.1 hdeg
    (by omega : weightedTotalDegree Fin.val x ≤ 2) (fun {u} hs hl {p} => narrow hg hd' hs hl)
  have h2 := Mere71.branchE hg hd hm hxo
  omega
end Koala73.Slices.Orbit.Glen71
end
end

/- MereList71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala71.Protocol
open Polynomial ProximityPrize.Benchmark FrobeniusLocator Koala73.Slices.Orbit
open scoped Classical
abbrev mereScalarCap : ℕ := 88802302445381818
abbrev mereSlopeCap : ℕ := 186178425666013269
theorem mere_scalar_list : CJ0.ScalarList A mereScalarCap := by
  intro w
  have hfin : (CJ0.close A w).Finite :=
    (ReedSolomon.closePolynomialSet_finite_and_ncard_mul_choose_le CJ0.node w
      (show CJ0.k ≤ A by decide)).1
  refine ⟨hfin, ?_⟩
  by_contra! h
  obtain ⟨s,ss,hs⟩ := Finset.exists_subset_card_eq
    (show mereScalarCap + 1 ≤ hfin.toFinset.card by
      rw [← Set.ncard_eq_toFinset_card _ hfin]; exact h)
  have hs' : ∀ f ∈ s, f ∈ CJ0.close A w := fun f hf => hfin.mem_toFinset.mp (ss hf)
  obtain ⟨z, _, hi⟩ := separating_point s (by rw [hs];decide) (fun f hf => (hs' _ hf).1)
  let t := s.image (eval z)
  have ht : t.card = mereScalarCap+1 := (Finset.card_image_of_injOn hi).trans hs
  have hu : ∀ x ∈ t, ∃ f ∈ s, eval z f = x := fun _ hx => Finset.mem_image.mp hx
  choose! g hg he using hu
  have hn : Set.InjOn g (t : Set K) := by
    intro x hx y hy heq
    rw [← he x hx,← he y hy,heq]
  have hd : ∀ x ∈ t, (g x).natDegree ≤ 131071 := by
    intro x hx
    by_cases hz : g x = 0
    · simp [hz]
    exact Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt hz).mpr (hs' _ (hg _ hx)).1 :
      (g x).natDegree < 131072)
  have hm : ∀ x ∈ t, 178469 ≤ (marks w (g x)).card :=
    fun x hx => (hs' _ (hg x hx)).2
  have hl : 88802302445381819 ≤ t.card := ht.ge
  have hpacket : Sprig71 w g t 131071 :=
    ⟨hn,hd⟩
  exact (show ¬131073 ≤ 131071 by decide) (Glen71.mere_floor hpacket hl hm)
theorem claim_of_mere_cap (h : MarkBound mereSlopeCap) : ProtocolClaim 7100 143 448 :=
  claim_of_list_and_marks (by decide +kernel) mere_scalar_list h
end Koala71.Protocol
end
end

/- MereSlope71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
open Twin
variable {u : Words} {f g : Decoders} {s t : Finset K}
variable {w : K} {J : Finset I}
namespace Hemlock71
local instance (priority := high) mereDecidableI : DecidableEq I := Classical.typeDecidableEq _
theorem mere_pass (hf : Koala71.Slices.Family u f s)
    (hsize : 186178425666013270 ≤ s.card) :
    ∃ S ⊆ s, ∃ P Q R, Marked u f S P Q R ∧
      ∃ U ⊆ S, 186150617816332670 ≤ U.card ∧ ∀ z ∈ U, Clear P Q z := by
  obtain ⟨s',hs',P,Q,R,hm,h₁⟩ := glen_twice71 hf (by omega)
  obtain ⟨t,ht,ht',hc⟩ := glen_clear_many71 h₁ hm
  obtain ⟨w,hw⟩ := card_pos.mp (lt_of_lt_of_le (by decide) ht')
  let T : Tower u f s' t P Q R w :=
    ⟨h₁,ht,le_trans (by decide) ht',hc,hw,fun z hz =>
      (common_denom h₁ (ht hz) (hc z hz) (fun c => divide h₁ (ht hz) (hc z hz) c w)).some⟩
  obtain ⟨T'⟩ := descend T
  obtain ⟨C₁⟩ := conductor T'
  obtain ⟨G,H⟩ := Kernel.minimum C₁
  obtain ⟨D,hD⟩ := G.basis
  obtain ⟨r,g,hp,he,hh⟩ := G.fixed_list_full hD
  have hch := G.chord H hD hp he
  let J := univ.filter fun i : I => defect u P Q R i ≠ 0
  have hJ (i : I) (h : defect u P Q R i ≠ 0) : i ∈ J := mem_filter.mpr ⟨mem_univ _,h⟩
  have ho (z : K) (hz : z ∈ t) : zeros u f z ⊆ univ \ J := by
    intro i hi
    exact mem_sdiff.mpr ⟨mem_univ _,fun h => (mem_filter.mp h).2 (h₁.marked z (ht hz) i hi)⟩
  obtain ⟨hj,hb,hstep⟩ := joint hch ht' (fun z hz => hf.mass z (hs' (ht hz))) hh ho
  have hwidth := G.toll_floor D
  have hj' : J.card + widthPair P Q ≤ 33699 := by
    rw [width_eq h₁]
    omega
  have h : Family u f s :=
    ⟨hf.deg,fun z hz => (show 176547 ≤ 178469 by decide).trans (hf.mass z hz),hf.bad⟩
  obtain ⟨S,hS,hcard,hmark⟩ := Challis71.restore_marked h₁ h (by omega) hJ hj'
  obtain ⟨U,hU,hcost,hgood⟩ := Challis71.clear_cost G S
  refine ⟨S,hS,P,Q,R,hmark,U,hU,?_,hgood⟩
  have h₀ : J.card + (degreeOf 0 P-G.B.natDegree) ≤ 13051 := by omega
  rw [show 1+p*1 = 2130706434 by decide +kernel] at hcard hcost
  omega
end Hemlock71
theorem mere_chord_large71 (h : Koala71.Slices.Family u f s)
    (hsize : 186178425666013270 ≤ s.card) :
    ∃ r g t B V F a w, Chord r g t B V F a w ∧ 186150617816332670 ≤ t.card ∧
      ∀ z ∈ t, 178469 ≤ (marks r (g z)).card := by
  obtain ⟨s',hs',P,Q,R,h₁,t,ht,ht',hc⟩ := Hemlock71.mere_pass h hsize
  obtain ⟨w,hw⟩ := card_pos.mp (lt_of_lt_of_le (by decide) ht')
  let T : Tower u f s' t P Q R w :=
    ⟨h₁,ht,le_trans (by decide) ht',hc,hw,fun z hz =>
      (common_denom h₁ (ht hz) (hc z hz) (fun c => divide h₁ (ht hz) (hc z hz) c w)).some⟩
  obtain ⟨T'⟩ := descend T
  obtain ⟨C₁⟩ := conductor T'
  obtain ⟨G,H⟩ := Kernel.minimum C₁
  obtain ⟨D,hD⟩ := G.basis
  obtain ⟨r,g,hp,he,hh⟩ := G.fixed_list_full hD
  refine ⟨_,_,_,_,_,_,_,_,G.chord H hD hp he,ht',fun z hz => ?_⟩
  exact (h.mass z (hs' (ht hz))).trans (card_le_card (hh z hz))
end Koala73.Slices.Orbit
end
end
