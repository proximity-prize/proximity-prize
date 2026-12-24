-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart088

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
variable {A B L : Type*} [CommRing A] [CommRing B] [Field L]
variable {a b c d q : A[X]} {h : A →+* L} {m n : ℕ}
variable [IsDomain A] {f : A} {v : A[X]}
theorem extract (he : q.natDegree = m) (hv : q = (X - C f) * v)
    (hn : q ≠ 0) (ha : a.natDegree ≤ n) (hb : b.natDegree ≤ n)
    (hc : c.natDegree ≤ n) (hd : d.natDegree ≤ n) :
    output m n q a b c d =
    arrow (a.eval f) (b.eval f) (c.eval f) (d.eval f) *
      output v.natDegree n v a b c d := by
  have hne : v ≠ 0 := by intro h; rw [h,mul_zero] at hv;exact hn hv
  rw [hv,natDegree_mul (X_sub_C_ne_zero _) hne,natDegree_X_sub_C] at he
  rw [output,output,hv,Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_X,
    map_C,← he]
  have hh := resultant_mul_left (X - C (C f)) (v.map C) (cubic a b c d) n
    (cubic_le ha hb hc hd)
  rw [natDegree_X_sub_C,natDegree_map_eq_of_injective C_injective,
    resultant_X_sub_C_left _ _ _ (cubic_le ha hb hc hd),cubic_eval] at hh
  exact hh
section Base
variable {F : Type*} [Field F] [Algebra.EssFiniteType ℤ F[X]]
local notation "η" => algebraMap F[X] (FractionRing F[X])
variable {a b c d q : Polynomial (F[X])} {f G : F[X]}
theorem detect
    (he : q.natDegree = m) (hn : q ≠ 0) (hs : (q.map η).Separable)
    (hf : q.eval f = 0)
    (ha : a.natDegree ≤ n) (hb : b.natDegree ≤ n)
    (hc : c.natDegree ≤ n) (hd : d.natDegree ≤ n)
    (hg : G ≠ 0)
    (hp : ∀ i, G ∣ (output m n q a b c d).coeff i) :
    ∃ T : Polynomial (F[X]), output m n q a b c 0 =
      form (a.eval f) (b.eval f) (c.eval f) * T ∧ G ∣ d.eval f * T.content := by
  obtain ⟨v,hv⟩ := dvd_iff_isRoot.mpr (show q.IsRoot f from hf)
  refine ⟨output v.natDegree n v a b c 0,?_,?_⟩
  · rw [extract he hv hn ha hb hc (show (0 : Polynomial F[X]).natDegree ≤ n by simp),
      eval_zero,arrow_zero]
  have hsv : (v.map η).Separable := by
    rw [hv,Polynomial.map_mul] at hs
    exact hs.of_dvd (dvd_mul_left ..)
  rw [extract he hv hn ha hb hc hd] at hp
  have hx := swap_tail hsv ha hb hc hd hg hp
  have h0 := dvd_content_iff_C_dvd.mpr ((C_dvd_iff_dvd_coeff ..).mpr hx)
  rw [content_C_mul] at h0
  exact h0.trans (mul_dvd_mul (by simp) (dvd_refl _))
end Base
end Koala73.Polar
end
end
