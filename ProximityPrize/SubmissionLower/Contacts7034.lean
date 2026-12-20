import ProximityPrize.SubmissionLower.Charts7034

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


def dep (x : Box) := x.d+x.r
def ordCode (x : Box) (P : Source2) (w : I → L) (j : I) := encode x 1 (shift (w j)) P
def valO (x : Box) (P : Source2) (w : I → L) (j : I) :=
  order x (nodeL j) 1 (ordCode x P w j)
def polCode {h : ℕ} (x : Box) (P : Source2) (D : PoleData h) (i : Fin 2) :=
  encode x (den D i) (off D i) P
def valP {h : ℕ} (x : Box) (P : Source2) (D : PoleData h) (u : Hole) :=
  order (widen x (seedI u.1)) u.2 (mult D u) (polCode x P D u.1)
def ov (x : Box) (n : ℕ) : ℤ := (area x : ℤ) * triRank n x.d x.r x.r 0
def taxO (x y : Box) (s c v : ℕ) : ℤ := ov y (s-c*v) - ov (y-x) (s-(c+1)*v)
def taxP {h : ℕ} (x y : Box) (D : PoleData h) (g : ℕ) (ν : Hole → ℕ) (u : Hole) : ℤ :=
  pay (widen x (seedI u.1)) (widen y (seedI u.1)) (mult D u) (mult D u*g) (ν u)
def totalTax {h : ℕ} (x y : Box) (D : PoleData h) (s c g : ℕ)
    (v : I → ℕ) (ν : Hole → ℕ) :=
  (∑ j, taxO x y s c (v j)) + (∑ u ∈ holes D, taxP x y D g ν u)

lemma valO_le (x : Box) (P : Source2) (w : I → L) (j : I) :
    valO x P w j ≤ dep x := by
  simpa [dep,valO] using order_le x (nodeL j) 1 (ordCode x P w j)

@[simp] lemma widen_d (x : Box) (s : Idx2) : (widen x s).d = x.d := by simp [widen,sw,axis]
@[simp] lemma widen_r (x : Box) (s : Idx2) : (widen x s).r = x.r := by simp [widen,sw,axis]
@[simp] lemma widen_zero (x : Box) : widen x 0 = x := by cases x;simp [widen,sw,axis]

lemma valP_le {h : ℕ} (x : Box) (P : Source2) (D : PoleData h) (u : Hole) :
    valP x P D u ≤ mult D u*x.d+x.r := by
  simpa [valP] using order_le (widen x (seedI u.1)) u.2 (mult D u) (polCode x P D u.1)

lemma valP_cap {h : ℕ} (x : Box) (P : Source2) {D : PoleData h} {u : Hole} (hu : u ∈ holes D) :
    valP x P D u ≤ mult D u*dep x := by
  apply (valP_le _ _ _ _).trans
  rw [dep,mul_add]
  exact Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (mult_pos hu)) _

lemma charged_finset {ι : Type} (S : Finset ι) (y : Box) (price : ι → ℤ)
    (ok : ι → Source2 → Prop)
    (hc : ∀ i ∈ S, ∃ T : Submodule L Source2, Charged y T (price i) ∧ ∀ P ∈ T, ok i P) :
    ∃ T : Submodule L Source2, Charged y T (∑ i ∈ S, price i) ∧ ∀ P ∈ T, ∀ i ∈ S, ok i P := by
  choose! V hV hP using hc
  refine ⟨⨅ i ∈ S, V i,Charged.sum hV,fun P hp i hi => ?_⟩
  exact hP i hi P ((show (⨅ j ∈ S, V j) ≤ V i from iInf₂_le i hi) hp)

lemma ord_charges {x y : Box} {P : Source2} (hxy : x ≤ y) (hp : Prim P) (hpx : P ∈ Rect x)
    (w : I → L) (s c : ℕ) :
    ∃ U : Submodule L Source2, Charged y U (∑ j, taxO x y s c (valO x P w j)) ∧
    ∀ Q ∈ U, ∀ j, ∀ z S, (liftPoly S).eval (nodeL j) = w j → evalAt2 P z S = 0 →
      line (nodeL j) ^ (s-c*valO x P w j) ∣ evalAt2 Q z S := by
  let ok (j : I) (Q : Source2) := ∀ z S, (liftPoly S).eval (nodeL j) = w j → evalAt2 P z S = 0 →
      line (nodeL j) ^ (s-c*valO x P w j) ∣ evalAt2 Q z S
  suffices h : ∀ j ∈ (univ : Finset I), ∃ U : Submodule L Source2,
      Charged y U (taxO x y s c (valO x P w j)) ∧ ∀ Q ∈ U, ok j Q by
    obtain ⟨U,hU,hv⟩ := charged_finset univ y (fun j => taxO x y s c (valO x P w j)) ok h
    exact ⟨U,hU,fun Q hq j => hv Q hq j (mem_univ _)⟩
  intro j _
  obtain ⟨U,hU,hv⟩ := node_charge hxy hp hpx one_bound (shift_bound (w j)) (one_unit (nodeL j))
    1 (s-c*valO x P w j) (Or.inl rfl)
  refine ⟨U,?_,fun Q hq z S he => hv Q hq z S (shift_node he)⟩
  simp only [widen_zero,pay,bill,eq_self,ite_true,←Nat.cast_mul] at hU
  simp only [taxO,ov,add_mul,one_mul,←Nat.sub_sub,valO,ordCode,←Nat.cast_mul]
  exact hU

lemma pole_charges {h : ℕ} {x y : Box} {P : Source2} (hxy : x ≤ y) (hp : Prim P) (hpx : P ∈ Rect x)
    (D : PoleData h) {g : ℕ} (hg : dep y ≤ g) :
    ∃ U : Submodule L Source2, Charged y U (∑ u ∈ holes D, taxP x y D g (valP x P D) u) ∧
    ∀ Q ∈ U, ∀ u ∈ holes D, ∀ z S, MarkResidues D z S → evalAt2 P z S = 0 →
      line u.2 ^ (mult D u*g) ∣ evalAt2 Q z S := by
  apply charged_finset
  intro u hu
  have hn : mult D u*y.d+y.r ≤ mult D u*g := by
    apply le_trans _ (Nat.mul_le_mul_left _ hg)
    rw [dep,mul_add]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (mult_pos hu)) _
  obtain ⟨U,hU,hv⟩ := node_charge hxy hp hpx (den_bound D u.1) (off_bound D u.1) (den_unit hu)
    _ _ (Or.inr hn)
  exact ⟨U,hU,fun Q hq z S hr => hv Q hq z S (hole_node hu hr)⟩


end
end Koala7034
