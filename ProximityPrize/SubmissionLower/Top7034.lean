import ProximityPrize.SubmissionLower.Last7034

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false

namespace Koala7034

noncomputable section
open MvPolynomial Finset
open Koala7000.IsolatedJet22J (BaseField Poly4 p7000 jetPoint)
open K1 (K I)
open K1_14 (L liftPoly)
open scoped Classical BigOperators

open Koala7000.FloorBeforeFrob (hasseZ4 coeff_hasseZ4 hasseZ4_zero σB σB_jetPoint_fixed)
open Koala7000.Cascade26A (prime_not_dvd_hasse pow_dvd_of_forall_hasseZ4_dvd exactClass4)
open Koala7000.StaticDiff (pderivX support_pderivX_subset dX dX_eval dX_C dX_algebraMap dX_pow dX_zero)
open scoped Pointwise

open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct nodeL seedPair MarkResidues residueAt
  otherBlock seedInField)
open Koala6971.Order2 (Source2 RawSource2 TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X hasse2_add
  hasse2_mul hasse2_map hasse2_natDegree_le grade2 jetOrder2 coeffAt2 atPhysical2 physical2
  evalSeedAt evalAt2 sourceHasse2 coeffAt2_sourceHasse2 seedCoeff_coeff_eq forward2Raw)
open Koala7000.TriNodeRank (TriSupport RectParam TriRectAmbient triLayerCount triCount
  triDegreeSum triIndexSum triDegSqSum triRank LocalJet)
open Koala7000.Plucker (jetMon3 triSupportFinset mem_triSupportFinset card_triSupportFinset
  sum_deg_triSupportFinset sum_idx_triSupportFinset sum_degSq_triSupportFinset sourceCoeff2
  forward2Gen sourceHasse2Gen coeff_sourceHasse2Gen SingleSeedSlice SimplePoleKer
  singleLift TriWeightedAmbient triWeightedEligible)
open Koala7000.Anchor25Q (localVal t_pow_dvd_forward2Gen_iff IsPrimitiveX IsOnePole toPoly4 ofPoly4
  isOnePole_ofPoly4 toPoly4_ofPoly4 ofPoly4_toPoly4 gauss_lemma_onePole)
open scoped Polynomial

open Koala7000.Anchor25Q (toPoly5 coeff_toPoly5 coeff_toPoly4 toPoly5_ne_zero)

open Koala7000.Plucker (triWeightedAmbient_le_rect triWeightedAmbient_finite_and_finrank)

open Koala7024.Contact (Factors factors_exist)
open Koala7000.Cascade26A (CancelZ cancelZ_scale hasseZ4_mul_one)

structure Primary {u del} (M : P1.ModelAt 35115 u del) {Γ : Finset K}
    (F : P1.FamilyAt 179050 M Γ) where
  p : Poly4
  q : Poly4
  r : Poly4
  np : p ≠ 0
  nq : q ≠ 0
  nr : r ≠ 0
  bp : box p ≤ bound1
  bq : box q ≤ bound2
  br : box r ≤ bound7
  vp : ∀ γ ∈ Γ, eval (labelJet M F γ) p = 0
  vq : ∀ γ ∈ Γ, ZeroAt (labelJet M F γ) 1 q
  vr : ∀ γ ∈ Γ, ZeroAt (labelJet M F γ) 6 r
  height : LastHeight M r

lemma make_ledger {u del} {M : P1.ModelAt 35115 u del} {Γ : Finset K}
    {F : P1.FamilyAt 179050 M Γ} (C : Primary M F) (A : Factors C.p) :
    let U := reserve A.s C.q 1
    let V := reserve U C.r 6
    Ledger (box (pack U)) (box (pack V)) := by
  let U := reserve A.s C.q 1
  let V := reserve U C.r 6
  have hU : U ⊆ A.s := reserve_sub _ _ _
  have hV : V ⊆ U := reserve_sub _ _ _
  have h1 : (2:ℕ) • box (pack U) ≤ bound2 := (cut_power (A := A) (Subset.refl _) _ 1 C.nq).trans C.bq
  have h2 : (7:ℕ) • box (pack V) ≤ bound7 := (cut_power hU _ 6 C.nr).trans C.br
  have hx : box (pack U) ≤ (⟨66,14,700000,282⟩ : Box) := by
    simp only [Box.le_iff,Box.smul_eq,bound2] at h1 ⊢
    omega
  have hz : box (pack V) ≤ small := by
    simp only [Box.le_iff,Box.smul_eq,bound7,small] at h2 ⊢
    omega
  have hdiv : pack V ∣ pack U := ⟨_,(pack_sub hV).trans (mul_comm _ _)⟩
  refine ⟨hx,hz,box_dvd (pack_ne hU) hdiv,Box.rd _,Box.rd _,?_⟩
  change (box (pack U)).d ≤ 65 + (box (pack U)).r
  by_cases hu : U.Nonempty
  · have hm := (pack_move hU hu (fun p hp => (mem_filter.mp hp).2.1)).2
    have hd : (box (pack U)).d ≤ 66 := hx.1
    omega
  · rw [not_nonempty_iff_eq_empty.mp hu];simp [pack,box_one]

def pad (z x : Box) (n : ℕ) : Box := ⟨z.d,z.r,z.a+n*x.a,z.b⟩

lemma pad_le (z x : Box) (n : ℕ) : z ≤ pad z x n := by simp [pad,Box.le_iff]

lemma pad_eq (z x : Box) (n : ℕ) : pad z x n - n • x = z - n • unsave x := by
  simp [pad,unsave]

lemma first_price {u del} {M : P1.ModelAt 35115 u del} {Γ : Finset K}
    {F : P1.FamilyAt 179050 M Γ} (C : Primary M F) (A : Factors C.p)
    (hlo : 3323 ≤ M.overhead) (hhi : M.overhead ≤ 3951)
    {Δ : Finset K} (hs : Δ ⊆ Γ)
    (h : ∀ γ ∈ Δ, eval (labelJet M F γ) (pack (reserve A.s C.q 1)) ≠ 0) :
    10 * (Δ.card : ℤ) ≤ cost1 (box (pack (reserve A.s C.q 1))) := by
  let U := reserve A.s C.q 1
  let x := box (pack U)
  have hU : U ⊆ A.s := reserve_sub _ _ _
  have hx := make_ledger C A
  have hd : x.d ≤ 66 := hx.xsmall.1
  have hr : x.r ≤ 14 := hx.xsmall.2.1
  have ha : x.a ≤ 700000 := hx.xsmall.2.2.1
  have hb : x.b ≤ 282 := hx.xsmall.2.2.2
  have hg : x.d ≤ 65 + x.r := hx.gap
  have hsum : box (pack (A.s \ U)) + x ≤ bound1 := by
    unfold x
    rw [← pack_mul_box (A := A) (Subset.refl _) hU]
    exact (box_dvd C.np (pack_dvd (A := A) (Subset.refl _))).trans C.bp
  have hp : box (pack (A.s \ U)) ≤ bound1 - unsave x := by
    simp only [bound1,unsave,Box.le_iff,Box.sub_eq,Box.add_eq] at hsum ⊢
    omega
  have hrd : (bound1 - unsave x).r ≤ (bound1 - unsave x).d := by
    simp only [bound1,unsave,Box.sub_eq]
    omega
  have hh : Profile (bound1 - unsave x) (bound2 - (2:ℕ) • unsave x) (250-3*x.d) (55-3*x.r) := by
    constructor <;> (try simp only [bound1,bound2,unsave,Box.le_iff,Box.sub_eq,Box.smul_eq]) <;> omega
  unfold cost1
  change _ ≤ fee _ (bound2 - (2:ℕ) • unsave x) _ _
  rw [← pad_eq bound2 x 2] at hh ⊢
  exact early_count M F hlo hhi (A := A) (Subset.refl _) C.nq (C.bq.trans (pad_le _ x 2)) hp hrd hh hs
    (fun γ hγ => pack_zero A (C.vp _ (hs hγ))) (fun γ hγ => C.vq _ (hs hγ)) h

lemma next_price {u del} {M : P1.ModelAt 35115 u del} {Γ : Finset K}
    {F : P1.FamilyAt 179050 M Γ} (C : Primary M F) (A : Factors C.p)
    (hlo : 3323 ≤ M.overhead) (hhi : M.overhead ≤ 3951)
    {Δ : Finset K} (hs : Δ ⊆ Γ)
    (hv : ∀ γ ∈ Δ, eval (labelJet M F γ) (pack (reserve A.s C.q 1)) = 0)
    (h : ∀ γ ∈ Δ, eval (labelJet M F γ) (pack (reserve (reserve A.s C.q 1) C.r 6)) ≠ 0) :
    10 * (Δ.card : ℤ) ≤ cost2 (box (pack (reserve A.s C.q 1)))
      (box (pack (reserve (reserve A.s C.q 1) C.r 6))) := by
  let U := reserve A.s C.q 1
  let V := reserve U C.r 6
  let x := box (pack U)
  let z := box (pack V)
  have hU : U ⊆ A.s := reserve_sub _ _ _
  have hV : V ⊆ U := reserve_sub _ _ _
  have hx := make_ledger C A
  have he : x = box (pack (U \ V)) + z := pack_mul_box hU hV
  have hd : x.d ≤ 66 := hx.xsmall.1
  have hr : x.r ≤ 14 := hx.xsmall.2.1
  have ha : x.a ≤ 700000 := hx.xsmall.2.2.1
  have hb : x.b ≤ 282 := hx.xsmall.2.2.2
  have hz1 : z.d ≤ 30 := hx.zsmall.1
  have hz2 : z.r ≤ 6 := hx.zsmall.2.1
  have hz3 : z.a ≤ 10000 := hx.zsmall.2.2.1
  have hz4 : z.b ≤ 120 := hx.zsmall.2.2.2
  have hxrd : x.r ≤ x.d := hx.valid
  have hzrd : z.r ≤ z.d := hx.zvalid
  obtain ⟨hs1,hs2,hs3,hs4⟩ := hx.sub
  change z.d ≤ x.d at hs1
  change z.r ≤ x.r at hs2
  change z.a ≤ x.a at hs3
  change z.b ≤ x.b at hs4
  let w : Box := ⟨x.d-z.d,x.r-z.r,700000,x.b-z.b⟩
  have hp : box (pack (U \ V)) ≤ w := by
    simp only [w,Box.le_iff,he,Box.add_eq] at ha ⊢
    omega
  have hrd : w.r ≤ w.d := by simp [w,he,Box.rd (pack (U \ V))]
  have hh : Profile w (bound7 - (7:ℕ) • unsave z) (216+x.d-6*z.d) (48+x.r-7*z.r) := by
    constructor <;> (try simp only [bound7,w,unsave,Box.le_iff,Box.sub_eq,Box.smul_eq]) <;> omega
  change _ ≤ fee w (bound7 - (7:ℕ) • unsave z) (216+x.d-6*z.d) (48+x.r-7*z.r)
  rw [← pad_eq bound7 z 7] at hh ⊢
  exact early_count M F hlo hhi hU C.nr (C.br.trans (pad_le _ z 7)) hp hrd hh hs hv (fun γ hγ => C.vr _ (hs hγ)) h

theorem high_count {u del} (M : P1.ModelAt 35115 u del) {Γ : Finset K}
    (F : P1.FamilyAt 179050 M Γ) (hlo : 3323 ≤ M.overhead) (hhi : M.overhead ≤ 3951)
    (C : Primary M F) (H : LastStep M F) : Γ.card ≤ 273000000000000000 := by
  obtain ⟨A⟩ := factors_exist C.np
  let U := reserve A.s C.q 1
  let V := reserve U C.r 6
  have hU : U ⊆ A.s := reserve_sub _ _ _
  have hV : V ⊆ U := reserve_sub _ _ _
  have hh : Ledger (box (pack U)) (box (pack V)) := make_ledger C A
  let w (γ : K) := eval (labelJet M F γ) (pack U) = 0
  let v (γ : K) := eval (labelJet M F γ) (pack V) = 0
  let T := Γ.filter w
  let T₀ := Γ.filter fun γ => ¬w γ
  let T₁ := T.filter fun γ => ¬v γ
  let T₂ := T.filter v
  have ht : T ⊆ Γ := filter_subset _ _
  have h1 : T₁ ⊆ T := filter_subset _ _
  have h2 : T₂ ⊆ T := filter_subset _ _
  have hc : T.card + T₀.card = Γ.card := card_filter_add_card_filter_not _
  have hc' : T₂.card + T₁.card = T.card := card_filter_add_card_filter_not _
  have h₀ := first_price C A hlo hhi (Δ := T₀) (filter_subset _ _) (fun _ hγ => (mem_filter.mp hγ).2)
  have h₁ := next_price C A hlo hhi (Subset.trans h1 ht)
    (fun _ hγ => (mem_filter.mp (h1 hγ)).2) (fun _ hγ => (mem_filter.mp hγ).2)
  have h₂ := last_count M F hlo hhi H C.height (Subset.trans hV hU)
    (fun _ hp => (mem_filter.mp hp).2.1) hh.zsmall (reserve_dvd hU C.r 6)
    (Subset.trans h2 ht) (fun _ hγ => (mem_filter.mp hγ).2)
  have h₃ := ledger_ok hh
  change 10 * (T₀.card : ℤ) ≤ cost1 (box (pack U)) at h₀
  change 10 * (T₁.card : ℤ) ≤ cost2 (box (pack U)) (box (pack V)) at h₁
  omega

end
end Koala7034
