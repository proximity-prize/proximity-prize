import ProximityPrize.SubmissionLower.Height7034
import ProximityPrize.SubmissionLower.BaseJet7034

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

def Rect (x : Box) := TriRectAmbient x.d x.r x.r 0 x.a x.b
def Weighted (x : Box) (k W : ℕ) := TriWeightedAmbient x.d x.r x.r 0 x.a x.b k W

lemma rect_iff {x : Box} {P : Source2} :
    P ∈ Rect x ↔ Flat P ∧ box (toBase P) ≤ x := by
  constructor
  · intro h
    have hf : Flat P := Flat.rect h
    refine ⟨hf,box_le fun m hm => ?_⟩
    have hx := (pre_mem_iff P m).mpr hm
    obtain ⟨a,ha⟩ := Polynomial.support_nonempty.mpr (mem_support_iff.mp hx)
    rw [Polynomial.mem_support_iff,coeff_pre hf] at ha
    have hv := of_not_not (fun hn => ha (h _ _ _ hn))
    exact ⟨hv.1.1,hv.1.2.1,hv.2⟩
  · rintro ⟨hf,hb⟩ e a s hn
    by_contra h0
    obtain ⟨he,hp⟩ := coeff_key hf h0
    have hm : combine e s ∈ (toBase P).support := (pre_mem_iff P _).mp (mem_support_iff.mpr (by
      intro h;apply hp;rw [h];simp))
    obtain ⟨h1,h2,h3,h4⟩ := box_mem hm
    have hd : e 0 + e 1 ≤ x.d := h1.trans hb.1
    have hr : e 1 ≤ x.r := h2.trans hb.2.1
    apply hn
    exact ⟨⟨by omega,by omega,he.le,by omega⟩,h3.trans hb.2.2.1,h4.trans hb.2.2.2⟩

lemma weighted_rect {x : Box} {k W : ℕ} {P : Source2} (h : P ∈ Weighted x k W) : P ∈ Rect x :=
  triWeightedAmbient_le_rect _ _ _ _ _ _ _ _ h

lemma wt_eq {k : ℕ} (hk : 1 ≤ k) (i j a : ℕ) :
    a + i*k + j*(k-1) + j = a + (i+j)*k := by
  rw [Nat.add_mul]
  have h : j*(k-1) + j = j*k := by
    conv_rhs => rw [← Nat.sub_add_cancel hk,Nat.mul_add,Nat.mul_one]
  omega

lemma ht_lt {P : Source2} {x : Box} {k W : ℕ} (hk : 1 ≤ k) (hp : P ≠ 0)
    (h : P ∈ Weighted x k W) : ht k P < W := by
  have hf := (rect_iff.mp (weighted_rect h)).1
  obtain ⟨m,hm,he⟩ := exists_mem_eq_sup _ (support_nonempty.mpr (spatial_ne hf hp)) (Finsupp.weight (wt k))
  rw [mem_support_iff,spatial_coeff,coeff_pre hf] at hm
  have hel : triWeightedEligible x.d x.r x.r 0 x.a x.b k W
      (vars (first4 m)) (m 4) (seeds (first4 m)) :=
    of_not_not (fun hn => hm (h _ _ _ hn))
  have hw : m 4 + (m 1 + m 2)*k < W + m 2 := hel.2.2
  change (spatialize P).support.sup (Finsupp.weight (wt k)) < W
  rw [he,wt_formula]
  have := wt_eq hk (m 1) (m 2) (m 4)
  omega

lemma mem_weighted {P : Source2} {x : Box} {k W : ℕ} (hk : 1 ≤ k)
    (hp : P ∈ Rect x) (hw : ht k P < W) : P ∈ Weighted x k W := by
  intro e a u hn
  by_contra he
  have hel : TriSupport x.d x.r x.r 0 e ∧ RectParam x.a x.b u :=
    of_not_not (fun h0 => he (hp _ _ _ h0))
  obtain ⟨h2,hc⟩ := coeff_key (rect_iff.mp hp).1 he
  have hwt : a + e 0*k + e 1*(k-1) ≤ ht k P := wt_bound k hc
  apply hn
  refine ⟨hel.1,hel.2,?_⟩
  simp only [grade2,jetOrder2,h2,add_zero,mul_zero]
  have := wt_eq hk (e 0) (e 1) a
  omega

lemma ht_lower {P : Source2} {k : ℕ} (hk : 1 ≤ k) (hf : Flat P) (hn : P ≠ 0) :
    (box (toBase P)).d * k ≤ ht k P + (box (toBase P)).r := by
  obtain ⟨m,hm,he⟩ := exists_mem_eq_sup _ (support_nonempty.mpr (toBase_ne hf hn))
    (fun m : Idx4 => m 1 + m 2)
  have hr := (box_mem hm).2.1
  have hd : (box (toBase P)).d = m 1 + m 2 := he
  obtain ⟨a,ha⟩ := Polynomial.support_nonempty.mpr (mem_support_iff.mp ((pre_mem_iff P _).mpr hm))
  have hw := wt_bound k (Polynomial.mem_support_iff.mp ha)
  rw [hd]
  have := wt_eq hk (m 1) (m 2) a
  omega

lemma cofactor {P Q : Source2} {k W : ℕ} {x : Box}
    (hk : 1 ≤ k) (hp : Flat P) (hq : Flat Q) (hp0 : P ≠ 0) (hq0 : Q ≠ 0)
    (h : P*Q ∈ Weighted x k W) :
    Q ∈ Weighted (x - box (toBase P)) k (W-ht k P) := by
  have hht := ht_lt hk (mul_ne_zero hp0 hq0) h
  rw [ht_mul k hp hq hp0 hq0] at hht
  have hb := (rect_iff.mp (weighted_rect h)).2
  rw [map_mul,box_mul (toBase_ne hp hp0) (toBase_ne hq hq0)] at hb
  apply mem_weighted hk _ (by omega)
  rw [rect_iff]
  refine ⟨hq,?_⟩
  simp only [Box.le_iff,Box.add_eq,Box.sub_eq] at hb ⊢
  omega

lemma ht_pow_le {P R : Source2} {k W n : ℕ} {x : Box}
    (hk : 1 ≤ k) (hp : Prim P) (hr : R ∈ Weighted x k W) (hn : R ≠ 0)
    (hd : (toBase P)^n ∣ toBase R) : n * ht k P < W := by
  induction n generalizing R x W with
  | zero =>
    have h := ht_lt hk hn hr
    omega
  | succ n ih =>
    rw [pow_succ'] at hd
    obtain ⟨B,hB,rfl⟩ := gauss hp (rect_iff.mp (weighted_rect hr)).1 ((dvd_mul_right _ _).trans hd)
    have hd' : (toBase P)^n ∣ toBase B := by
      rw [map_mul] at hd
      exact (mul_dvd_mul_iff_left (toBase_ne hp.1 (prim_ne hp))).mp hd
    have hg := cofactor hk hp.1 hB (prim_ne hp) (right_ne_zero_of_mul hn) hr
    have hh := ih hg (right_ne_zero_of_mul hn) hd'
    rw [Nat.succ_mul]
    omega

end
end Koala7034
