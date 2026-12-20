import ProximityPrize.SubmissionLower.Measure7034
import ProximityPrize.SubmissionLower.Node7034

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 440000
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

open Koala6979.Solve09.Order2Peel (seedSlice2 jetCoeff_seedSlice2)
open Koala7000.TriNodeRank (LocalTri localTrunc coeff_localTrunc localCenter localShear localOrdContact
  triOrdContact_finrank_eq)
open Koala7000.Anchor25Q (localJetToSource localCenter_comp localCenter_zero localCenter_preserves_triSupport
  fwdLocal fwdToShear shearToFwd shearToFwd_fwdToShear fwdToShear_comp_fwdLocal localTrunc_eq_zero_iff
  fwdLocal_range_finrank_eq)

open Koala7000.Anchor25Q (finite_localTri)

open Koala7000.Plucker (evalAt2_natDegree_lt_of_triWeighted)


abbrev Hole := Sigma (fun _ : Fin 2 => L)
def holes {h : ℕ} (D : PoleData h) : Finset Hole :=
  univ.sigma fun i => (D.block i).roots.toFinset
def mult {h : ℕ} (D : PoleData h) (u : Hole) : ℕ :=
  (D.block u.1).roots.count u.2
def separated {h : ℕ} (D : PoleData h) : Prop :=
  ∀ i j, (D.block i).eval (nodeL j) ≠ 0

lemma mult_pos {h : ℕ} {D : PoleData h} {u : Hole} (hu : u ∈ holes D) : 0 < mult D u :=
  Multiset.count_pos.mpr (Multiset.mem_toFinset.mp (Finset.mem_sigma.mp hu).2)

lemma hole_dvd {h : ℕ} {D : PoleData h} {u : Hole} (_hu : u ∈ holes D) :
    line u.2 ^ mult D u ∣ D.block u.1 := by
  rw [mult,Polynomial.count_roots]
  exact (Polynomial.le_rootMultiplicity_iff (D.monic u.1).ne_zero).mp le_rfl

lemma hole_div {h : ℕ} {D : PoleData h} {u : Hole} (hu : u ∈ holes D) :
    line u.2 ∣ D.block u.1 :=
  (dvd_pow_self _ (mult_pos hu).ne').trans (hole_dvd hu)

lemma mult_sum {h : ℕ} (D : PoleData h) (i : Fin 2) :
    ∑ α ∈ (D.block i).roots.toFinset, mult D ⟨i,α⟩ = h := by
  have hcard := (IsAlgClosed.splits (D.block i)).natDegree_eq_card_roots
  rw [D.degree i] at hcard
  exact (Multiset.toFinset_sum_count_eq (D.block i).roots).trans hcard.symm

lemma mult_total {h : ℕ} (D : PoleData h) : ∑ u ∈ holes D, mult D u = 2*h := by
  rw [holes,sum_sigma,Fin.sum_univ_two,mult_sum,mult_sum,two_mul]

lemma mult_fn {h : ℕ} (D : PoleData h) (f : Fin 2 → ℤ) :
    ∑ u ∈ holes D, (mult D u : ℤ)*f u.1 = (h : ℤ)*(f 0+f 1) := by
  rw [holes,sum_sigma,Fin.sum_univ_two]
  simp only [←Finset.sum_mul,←Nat.cast_sum,mult_sum,mul_add]

lemma hole_inj {h : ℕ} (D : PoleData h) :
    Set.InjOn (fun u : Hole => u.2) (holes D : Set Hole) := by
  rintro ⟨i,α⟩ hi ⟨j,β⟩ hj he
  change α = β at he
  subst β
  have hx : line α ∣ D.block i := hole_div hi
  have hy : line α ∣ D.block j := hole_div hj
  fin_cases i <;> fin_cases j
  · rfl
  · exact ((line_prime α).not_unit (D.coprime.isUnit_of_dvd' hx hy)).elim
  · exact ((line_prime α).not_unit (D.coprime.isUnit_of_dvd' hy hx)).elim
  · rfl

lemma roots_bound {f : Polynomial L} (_hf : f ≠ 0) (U : Finset L) :
    ∑ α ∈ U, f.rootMultiplicity α ≤ f.natDegree := by
  let all := U ∪ f.roots.toFinset
  have hs : ∑ α ∈ U, f.rootMultiplicity α ≤ ∑ α ∈ all, f.rootMultiplicity α :=
    sum_le_sum_of_subset_of_nonneg subset_union_left (by simp)
  refine hs.trans ?_
  have he : ∑ α ∈ f.roots.toFinset, f.rootMultiplicity α = ∑ α ∈ all, f.rootMultiplicity α := by
    apply sum_subset subset_union_right
    intro α _ hh
    rw [←Polynomial.count_roots,Multiset.count_eq_zero.mpr (by simpa using hh)]
  rw [←he]
  simp_rw [←Polynomial.count_roots]
  rw [Multiset.toFinset_sum_count_eq]
  exact Polynomial.card_roots' f

lemma total_order {h : ℕ} {D : PoleData h} (hs : separated D)
    {f : Polynomial L} (hf : f ≠ 0) (S : Finset I) {v : I → ℕ} {r : Hole → ℕ}
    (hv : ∀ j ∈ S, line (nodeL j) ^ v j ∣ f)
    (hr : ∀ u ∈ holes D, line u.2 ^ r u ∣ f) :
    (∑ j ∈ S, v j) + ∑ u ∈ holes D, r u ≤ f.natDegree := by
  have hi : Function.Injective nodeL := (algebraMap K L).injective.comp K1.node.injective
  let π : Hole → L := fun u => u.2
  have hd : Disjoint (S.image nodeL) ((holes D).image π) := by
    apply disjoint_left.mpr
    intro α ha hb
    obtain ⟨j,_,rfl⟩ := mem_image.mp ha
    obtain ⟨u,hu,he⟩ := mem_image.mp hb
    apply hs u.1 j
    rw [←he]
    exact Polynomial.dvd_iff_isRoot.mp (hole_div hu)
  have hh := roots_bound hf ((S.image nodeL) ∪ ((holes D).image π))
  rw [sum_union hd,sum_image hi.injOn,sum_image (hole_inj D)] at hh
  exact (Nat.add_le_add (sum_le_sum fun j hj => (Polynomial.le_rootMultiplicity_iff hf).mpr (hv j hj))
    (sum_le_sum fun u hu => (Polynomial.le_rootMultiplicity_iff hf).mpr (hr u hu))).trans hh

lemma eval_bound {k : ℕ} (hk : 2 ≤ k) {P : Source2} (hp : Flat P) (z : K)
    (S : Polynomial K) (hdeg : (liftPoly S).natDegree ≤ k) :
    (evalAt2 P z S).natDegree ≤ ht k P := by
  have hr : P ∈ Rect (box (toBase P)) := rect_iff.mpr ⟨hp,le_rfl⟩
  exact Nat.le_of_lt_succ (evalAt2_natDegree_lt_of_triWeighted hk (Nat.succ_pos _)
    (mem_weighted (by omega) hr (Nat.lt_succ_self _)) z S hdeg)


end
end Koala7034
