import ProximityPrize.SubmissionLower.Coordinate7034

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


lemma bill_polar (x : Box) (e n : ℕ) (h : e*x.d+x.r ≤ n) :
    bill x e n = area x * polarRank x e n := by
  by_cases he : e = 1
  · subst e
    let f : SpanJ x n →ₗ[L] JetL :=
      ((localTrunc L n).comp ((fwdLocal L 1 0).restrictScalars L).toLinearMap).domRestrict (SpanJ x n)
    let g := localOrdContact L n x.d x.r x.r 0
    have hk : LinearMap.ker g = LinearMap.ker f := by
      ext Q
      rw [LinearMap.mem_ker,LinearMap.mem_ker]
      change localTrunc L n (localShear L Q.1) = 0 ↔ localTrunc L n (fwdLocal L 1 0 Q.1) = 0
      rw [localTrunc_eq_zero_iff,localTrunc_eq_zero_iff]
      have hh := fwd_div 1 n Q.1
      rwa [show opJ 1 = localShear L from by simp [opJ]] at hh
    letI : Module.Finite L ↥(LocalTri L n x.d x.r x.r 0) := finite_localTri _ _ _ _
    have hf := LinearMap.finrank_range_add_finrank_ker (K := L) (V := ↥(SpanJ x n)) (V₂ := JetL) f
    have hg := LinearMap.finrank_range_add_finrank_ker (K := L) (V := ↥(SpanJ x n)) (V₂ := JetL) g
    rw [hk] at hg
    have hsame : Module.finrank L (LinearMap.range g) = Module.finrank L (LinearMap.range f) :=
      Nat.add_right_cancel (hg.trans hf.symm)
    rw [bill,ite_eq_left rfl,←triOrdContact_finrank_eq L]
    exact congrArg (area x * ·) (hsame.trans (fwdLocal_range_finrank_eq 1 x.d x.r 0 n h).2)
  rw [bill,ite_eq_right he]

lemma compare_range {V W H : Type} [AddCommMonoid V] [Module L V]
    [AddCommMonoid W] [Module L W] [Module.Finite L W] [AddCommMonoid H] [Module L H] [Module.Free L H]
    (u : V →ₗ[L] H) (f : V →ₗ[L] W) [Module.Finite L ↥f.range] (hu : Function.Surjective u)
    (hk : ∀ v w, f v = f w → u v = u w) :
    Module.finrank L H ≤ Module.finrank L (LinearMap.range f) := by
  obtain ⟨g,hg⟩ := u.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hu)
  have hij : Function.Injective (f.rangeRestrict.comp g) := by
    intro x y hxy
    have hv := hk (g x) (g y) (congrArg Subtype.val hxy)
    rw [←LinearMap.comp_apply,←LinearMap.comp_apply,hg] at hv
    exact hv
  exact LinearMap.finrank_le_finrank_of_injective hij

lemma reduce_dvd {α : L} {e n : ℕ} {x : Box} {P R : Source2}
    (hp : P ∈ Rect x) (hu : ¬rt α ∣ P) (h : rt α^n ∣ shear α e (P*R)) :
    rt α ^ (n-order x α e P) ∣ shear α e R := by
  let v := order x α e P
  by_cases hv : v ≤ n
  · obtain ⟨f,hf⟩ := order_dvd x α e P
    have hnd : ¬rt α ∣ f := by
      intro hdiv
      apply order_strict (e := e) hp hu
      rw [hf,pow_succ]
      exact mul_dvd_mul_left _ hdiv
    apply (rt_prime α).pow_dvd_of_dvd_mul_left _ hnd
    rw [map_mul,hf,mul_assoc] at h
    apply (mul_dvd_mul_iff_left (pow_ne_zero v (rt_prime α).ne_zero)).mp
    rw [←pow_add,Nat.add_sub_of_le hv]
    exact h
  · rw [Nat.sub_eq_zero_of_le (by show n ≤ v;omega),pow_zero]
    exact one_dvd _

def pay (x y : Box) (e n v : ℕ) : ℤ :=
  (bill y e n : ℤ) - bill (y-x) e (n-v)

def Charged (y : Box) (T : Submodule L Source2) (cost : ℤ) : Prop :=
  ∀ (U : Submodule L Source2) [Module.Finite L U], U ≤ Rect y →
    (Module.finrank L U : ℤ) - Module.finrank L (U ⊓ T : Submodule L Source2) ≤ cost

lemma charged_comap {y : Box} {W : Type} [AddCommMonoid W] [Module L W] [Module.Finite L W]
    (f : Rect y →ₗ[L] W) (A : Submodule L W) :
    Charged y ((A.comap f).map (Rect y).subtype) ((Module.finrank L W : ℤ) - Module.finrank L A) := by
  intro U _ hU
  let V := (A.comap f).map (Rect y).subtype
  let g := f.comp (Submodule.inclusion hU)
  have hk : A.comap g = V.comap U.subtype := by
    ext x
    change f ⟨x.1,hU x.2⟩ ∈ A ↔ x.1 ∈ (A.comap f).map (Rect y).subtype
    constructor
    · exact fun h => ⟨⟨x.1,hU x.2⟩,h,rfl⟩
    rintro ⟨p,hp,he⟩
    exact (show p = ⟨x.1,hU x.2⟩ from Subtype.ext he) ▸ (show f p ∈ A from hp)
  let eqv : V.comap U.subtype ≃ₗ[L] (U ⊓ V : Submodule L Source2) :=
    { toFun := fun x => ⟨x.1.1,x.1.2,x.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun x => ⟨⟨x.1,x.2.1⟩,x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h := Koala7000.Anchor25Q.finrank_le_finrank_comap_add_sub g A
  rw [hk,eqv.finrank_eq] at h
  change (Module.finrank L U : ℤ) - Module.finrank L (U ⊓ V : Submodule L Source2) ≤ _
  omega


end
end Koala7034
