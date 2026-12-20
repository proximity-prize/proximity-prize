import ProximityPrize.SubmissionLower.QuotCost7034

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 310000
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

open Koala7000.Anchor25Q (finrank_le_finrank_comap_add_sub)

lemma widen_le {x y : Box} (h : x ≤ y) (w : Idx2) : widen x w ≤ widen y w := by
  simp only [widen,sw,axis,Box.le_iff,Box.add_eq,Box.smul_eq] at h ⊢
  exact ⟨by simp [h.1],by simp [h.2.1],
    Nat.add_le_add h.2.2.1 (Nat.mul_le_mul_right _ (Nat.add_le_add h.1 h.2.1)),
    Nat.add_le_add h.2.2.2 (Nat.mul_le_mul_right _ (Nat.add_le_add h.1 h.2.1))⟩

def codec {w : Idx2} {l b : PA} (hl : SeedBound w l) (hb : SeedBound w b) (y : Box) :
    Rect y →ₗ[L] Rect (widen y w) :=
  ((encode y l b).domRestrict (Rect y)).codRestrict _ (fun P => encode_mem hl hb P.2)

def multi {x y : Box} (hxy : x ≤ y) {Q : Source2} (hq : Q ∈ Rect x) :
    Rect (y-x) →ₗ[L] Rect y where
  toFun R := ⟨Q*R.1,rect_mono (rect_mul hq R.2) (by
    simp only [Box.le_iff,Box.add_eq,Box.sub_eq] at hxy ⊢;omega)⟩
  map_add' R S := Subtype.ext (mul_add Q R.1 S.1)
  map_smul' c R := Subtype.ext (mul_smul_comm c Q R.1)



lemma node_charge {x y : Box} {P : Source2} (hxy : x ≤ y) (hp : Prim P) (hpx : P ∈ Rect x)
    {α : L} {w : Idx2} {l b : PA} (hl : SeedBound w l) (hb : SeedBound w b)
    (hu : ¬lin α ∣ l) (e n : ℕ) (hn : e = 1 ∨ e*y.d+y.r ≤ n) :
    let v := order (widen x w) α e (encode x l b P)
    ∃ T : Submodule L Source2, Charged y T (pay (widen x w) (widen y w) e n v) ∧
      ∀ Q ∈ T, ∀ z S, AtNode α e l b z S → evalAt2 P z S = 0 →
        line α ^ n ∣ evalAt2 Q z S := by
  dsimp only
  let x' := widen x w
  let y' := widen y w
  let p := encode x l b P
  let v := order x' α e p
  have hp' : p ∈ Rect x' := encode_mem hl hb hpx
  have hu' : ¬rt α ∣ p := encode_primitive hp hpx hu
  have hn' : e = 1 ∨ e*y'.d+y'.r ≤ n := by simpa [y',widen,sw,axis] using hn
  have hm : e = 1 ∨ e*(y'-x').d+(y'-x').r ≤ n-v := by
    rcases hn' with h | h
    · exact Or.inl h
    right
    have hv : v ≤ e*x'.d+x'.r := order_le _ _ _ _
    have hx : x' ≤ y' := widen_le hxy w
    rw [Box.le_iff] at hx
    simp only [Box.sub_eq,Nat.mul_sub_left_distrib]
    have he := Nat.mul_le_mul_left e hx.1
    omega
  let a := takeJ y' α e n
  let f := a.comp (codec hl hb y)
  let g := a.comp (multi (widen_le hxy w) hp')
  let A := LinearMap.range g
  let T := (A.comap f).map (Rect y).subtype
  letI : AddCommGroup ↥(Rect (y'-x')) := Submodule.addCommGroup (R := L) (M := Source2) (Rect (y'-x'))
  letI : AddCommGroup ↥(Rect y') := Submodule.addCommGroup (R := L) (M := Source2) (Rect y')
  letI : IsNoetherian L (ResultJ y' e n) := isNoetherian_of_isNoetherianRing_of_finite L (ResultJ y' e n)
  letI : Module.Finite L ↥g.range := Module.Finite.of_injective g.range.subtype g.range.subtype_injective
  refine ⟨T,?_,?_⟩
  · have hlower : bill (y'-x') e (n-v) ≤ Module.finrank L A := by
      letI : Module.Free L (ResultJ (y'-x') e (n-v)) := Module.Free.of_divisionRing L (ResultJ (y'-x') e (n-v))
      rw [←result_dim (y'-x') e (n-v) hm]
      refine compare_range (V := ↥(Rect (y'-x'))) (W := ResultJ y' e n)
        (H := ResultJ (y'-x') e (n-v)) (takeJ (y'-x') α e (n-v)) g
        (takeJ_onto (y'-x') α e (n-v)) fun R S h => ?_
      rw [←sub_eq_zero]
      erw [←map_sub (takeJ (y'-x') α e (n-v)),takeJ_ker]
      rw [←sub_eq_zero] at h
      erw [←map_sub g] at h
      exact reduce_dvd hp' hu' ((takeJ_ker y' α e n (multi (widen_le hxy w) hp' (R-S))).mp h)
    have H := charged_comap (y := y) (W := ResultJ y' e n) f A
    have hh := result_dim y' e n hn'
    rw [hh] at H
    intro U hU hU'
    have hs := H U hU'
    change _ ≤ (bill y' e n : ℤ) - bill (y'-x') e (n-v)
    exact hs.trans (sub_le_sub_left (Int.ofNat_le.mpr hlower) _)
  · rintro Q ⟨q,hq,rfl⟩ z S h hzero
    obtain ⟨R,hR⟩ := (show f q ∈ LinearMap.range g from hq)
    have he : a ((codec hl hb y q : ↥(Rect y')) - multi (widen_le hxy w) hp' R) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr hR.symm
    exact h.extract_mod hpx q.2 hzero (R := R.1) ((takeJ_ker y' α e n
      ((codec hl hb y q : ↥(Rect y')) - multi (widen_le hxy w) hp' R)).mp he)


end
end Koala7034
