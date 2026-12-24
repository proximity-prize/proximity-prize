-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart191

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 260000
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
theorem Instance.move (h : Instance S U f s A d) (hc : c ∉ S) :
    ∃ S' : Finset F, ∃ U' : F[X], S'.card = S.card ∧ U'.natDegree ≤ S.card ∧
      Instance S' U' (fun z => warp d c (f z)) s A d := by
  let x := fun t : F => (t-c)⁻¹
  have hi : Function.Injective x := by
    intro u v huv
    exact sub_left_inj.mp (inv_injective huv)
  let w := fun t => (U.eval t) / ((t-c)^d)
  let u := Lagrange.interpolate S x w
  refine ⟨S.image x,u,card_image_of_injective _ hi,?_,?_,fun z hz =>
    warp_deg (h.deg z hz),?_⟩
  · by_cases he : u = 0
    · simp [he]
    exact ((natDegree_lt_iff_degree_lt he).mpr (Lagrange.degree_interpolate_lt w hi.injOn)).le
  · intro z hz y hy he
    exact h.diff hz hy (warp_inj _ _ he)
  intro z hz
  obtain ⟨T,hT,ht,ha⟩ := h.rich z hz
  refine ⟨T.image x,image_mono x hT,by rwa [card_image_of_injective _ hi],?_⟩
  intro a ha'
  obtain ⟨t,h₁,rfl⟩ := mem_image.mp ha'
  have htc : t ≠ c := by intro he; exact hc (he ▸ hT h₁)
  rw [show u = Lagrange.interpolate S x w from rfl,Lagrange.eval_interpolate_at_node w hi.injOn (hT h₁)]
  apply (eq_div_iff (pow_ne_zero d (sub_ne_zero.mpr htc))).mpr
  exact (warp_at (h.deg z hz) htc).trans (ha t h₁)
theorem Fit.fleck_ok (h : Fit q E d) : Fit (fleck q) E d := by
  intro i hi
  rw [fleck,byCoeff_at] at hi ⊢
  exact (Nat.add_le_add_right (byCoeff_le _ _) _).trans
    (h i (fun hz => hi (by rw [hz,map_zero])))
theorem spec_shift :
    specialize (shift E d (C c) q) z = shift E d c (specialize q z) := by
  rw [specialize,shift_map,coe_evalRingHom,eval_C]
  rfl
theorem Rooted.move (h : Rooted q s f) (hw : Fit q E d)
    (hd : ∀ z ∈ s, (f z).natDegree ≤ d) (c : F) :
    Rooted (shift E d (C c) q) s (fun z => warp d c (f z)) := by
  intro z hz
  have hk : Fit (specialize q z) E d := hw.mapping (evalRingHom z)
  rw [spec_shift,hk.eval_shift (hd z hz),h z hz,warp_zero]
theorem dy_not_zero {v : Bi} {a : F[X]} (hs : (v.map η).Separable)
    (ha : v.eval a = 0) : (derivative v).eval a ≠ 0 := by
  have hv : (v.map η).eval (η a) = 0 := by rw [eval_map,eval₂_at_apply,ha,map_zero]
  have h := eval_ne_in (show IsCoprime (v.map η) (derivative (v.map η)) from hs) hv
  rwa [derivative_map,eval_map,eval₂_at_apply,ne_eq,map_eq_zero_iff _ (IsFractionRing.injective _ _)] at h
end Koala73.Polar
end
end
