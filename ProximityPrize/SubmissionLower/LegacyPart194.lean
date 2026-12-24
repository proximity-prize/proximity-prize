-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart193

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 230000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
variable {F : Type*} [Field F]
local notation "η" => algebraMap (Polynomial F) (FractionRing (Polynomial F))
local notation "Bi" => Polynomial (Polynomial F)
local notation "Aj" => Polynomial (Polynomial (Polynomial F))
local notation "π₁" => (mapRingHom η)
open Koala73.Square
variable {r H e g : ℕ} {P : Polynomial (Polynomial (Polynomial F))} {R S : Polynomial (Polynomial F)}
variable {m p d n E : ℕ} {q b : Polynomial (Polynomial (Polynomial F))} {s S : Finset F}
local notation "L₀" => FractionRing (Polynomial F)
local notation "τ" => algebraMap (Polynomial L₀) (FractionRing (Polynomial L₀))
variable {M A : ℕ} {U : F[X]} {f : F → F[X]} {c z : F}
theorem constant_label (hn : q ≠ 0) (hm : q.natDegree = 0)
    (hr : Rooted q s f) : s.card ≤ highZ q := by
  let g := q.coeff 0
  have hg : g ≠ 0 := by
    intro h
    exact hn ((eq_C_of_natDegree_eq_zero hm).trans ((congrArg C h).trans (map_zero C)))
  by_contra! h
  apply hg
  apply (highZ_le.mp (le_refl (highZ q)) 0).zero h
  intro z hz
  have ht := hr z hz
  rw [eq_C_of_natDegree_eq_zero hm,specialize,Polynomial.map_C,eval_C] at ht
  exact ht
theorem fixed_coeff (h : highZ q = 0) (i j : ℕ) :
    (q.coeff i).coeff j = C (((q.coeff i).coeff j).coeff 0) :=
  eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero (highZ_le.mp h.le i j))
theorem eq_at (h : highZ q = 0) (z : F) : specialize q z = specialize q 0 := by
  ext i j : 4
  simp only [specialize,coeff_map,coe_mapRingHom,coe_evalRingHom]
  rw [fixed_coeff h,eval_C,eval_C]
theorem fixed_label (hn : q ≠ 0) (hm : highZ q = 0)
    (ht : Instance S U f s A d) (hr : Rooted q s f) : s.card ≤ q.natDegree := by
  have hk : specialize q 0 ≠ 0 := by
    intro h
    apply hn
    ext i j : 4
    have hv := congrArg (fun v : Bi => (v.coeff i).coeff j) h
    simp only [specialize,coeff_map,coe_mapRingHom,coe_evalRingHom,coeff_zero] at hv
    rw [coeff_zero,coeff_zero,fixed_coeff hm]
    rw [fixed_coeff hm,eval_C] at hv
    rw [hv,map_zero]
  have hd : s.card ≤ (specialize q 0).roots.toFinset.card := by
    apply card_le_card_of_injOn f _ ht.diff
    intro z hz
    apply Multiset.mem_toFinset.mpr
    apply (mem_roots hk).mpr
    rw [← eq_at hm z]
    exact hr z hz
  exact hd.trans ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans natDegree_map_le))
theorem Instance.subset {t : Finset F} (ht : Instance S U f s A d) (hs : t ⊆ s) :
    Instance S U f t A d where
  diff := ht.diff.mono hs
  deg := fun z hz => ht.deg z (hs hz)
  rich := fun z hz => ht.rich z (hs hz)
theorem Instance.relabel (ht : Instance S U f s A d) (u : F → F) (hi : Function.Injective u) :
    Instance S U (f ∘ Function.invFun u) (s.image u) A d where
  diff := by
    intro x hx y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
    simp only [Function.comp_apply,Function.leftInverse_invFun hi _]
    exact fun he => congrArg u (ht.diff hz hw he)
  deg := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    rw [Function.comp_apply,Function.leftInverse_invFun hi]
    exact ht.deg z hz
  rich := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    simp only [Function.comp_apply,Function.leftInverse_invFun hi _]
    exact ht.rich z hz
end Koala73.Polar
end
end
