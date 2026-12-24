import ProximityPrize.SubmissionLower.Charge7101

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
namespace LakeCove7101
variable {n : ℕ}
theorem total {σ E : Type} [CommRing E] {P : MvPolynomial σ E}
    (h : WeightCap (fun _ => 1) n P) : P.totalDegree ≤ n := by
  apply Finset.sup_le
  intro e he
  have ht := h e he
  rwa [←Finsupp.degree_eq_weight_one] at ht
theorem absent {σ : Type} {P : MvPolynomial σ (Polynomial K)} {j : σ}
    (ht : P.totalDegree < 2130706433) (hd : pderiv j P = 0) : j ∉ P.vars := by
  intro hj
  have hne := active_partial (l:=2130706433) (p:=MvPolynomial.map toGeneric P)
    ((total ((WeightCap.of_total le_rfl).mapped toGeneric)).trans_lt ht)
    (by rwa [vars_map_of_injective _ injGeneric])
  apply hne
  rw [pderiv_map,hd,map_zero]
theorem low_index {l : ℕ} {j : Fin (l+1)} {P : MvPolynomial (Fin (l+1)) (Polynomial K)}
    (ht : P.totalDegree < 2130706433) (hw : WeightCap Fin.val w P)
    (hj : w < j.val) : j ∉ P.vars := by
  apply absent ht
  by_contra hn
  obtain ⟨e,he⟩ := support_nonempty.mpr hn
  have hx : e + Finsupp.single j 1 ∈ P.support := by
    rw [mem_support_iff]
    exact left_ne_zero_of_mul (by rw [←coeff_pderiv]; exact mem_support_iff.mp he)
  have hb := hw _ hx
  rw [map_add,Finsupp.weight_single,one_smul] at hb
  omega
end LakeCove7101
namespace LakeCount7101
theorem first (g : Decoders) (t : Finset K) (hne : h ≠ 0)
    (ht : h.totalDegree ≤ q) (hw : weightedTotalDegree Fin.val h ≤ w)
    (ban : ∀ {u : Finset K}, u ⊆ t → N+1 ≤ u.card → ∀ {p : LakeCove7101.Quad},
      p.totalDegree ≤ q → WeightCap Fin.val w p →
        (∀ z ∈ u, eval (MereRidge7101.jet g z) p = 0) → p = 0) :
    t.card ≤ N + (missed g t h).card := by
  let u := t \ missed g t h
  have hs : u ⊆ t := sdiff_subset
  have hl : u.card < N+1 := by
    by_contra! hl
    obtain ⟨Q,hQ,hsub,he⟩ := descend_jet (Polynomial K) (RatFunc K) h hne
    have hz : ∀ z ∈ u, eval (MereRidge7101.jet g z) Q = 0 := by
      intro z hz
      apply he
      by_contra hx
      exact (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨hs hz,hx⟩)
    have hidx : WeightCap Fin.val (weightedTotalDegree Fin.val h) Q :=
      fun e hq => (Loom.highest Fin.val h) e (hsub hq)
    exact hQ (ban hs hl ((support_degree hsub).trans ht) (hidx.mono hw) hz)
  unfold u at hl
  rw [card_sdiff_of_subset (show missed g t h ⊆ t from filter_subset _ _)] at hl
  omega
theorem cut (hh : Slab7101.Block k (pts g t) h) (hw : w ≤ weightedTotalDegree Fin.val h)
    (hq : q ≤ h.totalDegree) :
    Rest7101.Cut (pts g t) (pts g (missed g t h)) k w q h := by
  refine ⟨hh,hw,hq,?_,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact ⟨z,(mem_filter.mp hz).1,rfl⟩
  rintro _ ⟨z,hz,rfl⟩
  exact (mem_filter.mp hz).2

end LakeCount7101
namespace Glen7101
theorem narrow (hg : Glen7101 r g t a) (hd : a ≤ 131072)
    (hs : u ⊆ t) (hl : 200000000000001 ≤ u.card) {p : LakeCove7101.Quad}
    (ht : p.totalDegree ≤ 44) (hw : WeightCap Fin.val 2 p)
    (hv : ∀ z ∈ u, eval (MereRidge7101.jet g z) p = 0) : p = 0 := by
  have hj : (3:Fin 4) ∉ p.vars :=
    LakeCove7101.low_index (ht.trans_lt (by decide)) hw (by decide)
  let W := MereCount7101.lower 54 (by decide) (by decide)
  have hroom : W.room u.card := by
    apply lt_of_lt_of_le _ (Nat.mul_le_mul_right (∏ i, W.wt i) hl)
    rw [Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_zero]
    decide +kernel
  have he : LakeCove7101.shrink p = 0 := by
    apply MereRidge7101.glen_sparseOn hg hs hd hroom (by decide)
      (MereCount7101.weight_cap (LakeCove7101.shrink_degree ht) (LakeCove7101.shrink_weight hw) (by decide))
    intro z hz
    exact (LakeCove7101.shrink_eval hj g z).trans (hv z hz)
  rw [← LakeCove7101.unshrink hj,he,map_zero]

theorem quad (hg : Glen7101 r g t a) (hd : a ≤ 131072)
    (hs : u ⊆ t) (hl : 4000000000000001 ≤ u.card) {p : LakeCove7101.Quad}
    (ht : p.totalDegree ≤ 2) (hw : WeightCap Fin.val 5 p)
    (hv : ∀ z ∈ u, eval (MereRidge7101.jet g z) p = 0) : p = 0 := by
  let W : MereRidge7101.Scale 3 :=
    ⟨63,1,65,33,by decide,by decide,by decide,.inl (by decide),by decide,by decide,by decide⟩
  have hroom : W.room u.card := by
    apply lt_of_lt_of_le _ (Nat.mul_le_mul_right (∏ i, W.wt i) hl)
    rw [Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_zero]
    decide +kernel
  have hj : (3:Fin 4) ∉ p.vars := MereRidge7101.glen_highestOn hg hs hd hroom
    (MereCount7101.weight_cap ht hw (by decide)) (fun j _ => Nat.le_of_lt_succ j.isLt)
    (Or.inl rfl) hv
  let R := MereCount7101.lower 27 (by decide) (by decide)
  have hr : R.room u.card := by
    apply lt_of_lt_of_le _ (Nat.mul_le_mul_right (∏ i, R.wt i) hl)
    rw [Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_zero]
    decide +kernel
  have he : LakeCove7101.shrink p = 0 := by
    apply MereRidge7101.glen_sparseOn hg hs hd hr (by decide)
      (MereCount7101.weight_cap (LakeCove7101.shrink_degree ht) (LakeCove7101.shrink_weight hw) (by decide))
    intro z hz
    exact (LakeCove7101.shrink_eval hj g z).trans (hv z hz)
  rw [← LakeCove7101.unshrink hj,he,map_zero]
theorem weight (h : Forms) : weightedTotalDegree Fin.val h ≤ 3*h.totalDegree :=
  Loom.cap_equiv.mpr (((WeightCap.of_total (p:=h) le_rfl).scale 3).decrease _
    (fun i => by rw [mul_one]; exact Nat.le_of_lt_succ i.isLt))

end Glen7101
end Koala73.Slices.Orbit
end
