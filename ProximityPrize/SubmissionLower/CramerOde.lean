import ProximityPrize.SubmissionLower.CramerConnect
import ProximityPrize.SubmissionLower.CramerRowsOde
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1800000
noncomputable section
namespace Koala29.Cramer
open Finset Polynomial
open scoped Classical
variable {F E α ι : Type*} [Field F] [Field E] [Algebra F E]
  [CharP F 2130706433] {I : Finset ι} {U : Finset α} {e : ℕ}
theorem ode_card (φ : F[X] →ₐ[F] E) (hφ : Function.Injective φ)
    (A B C D : E[X]) (f : α → F[X]) (pt : α → F) (pin msg : ι → F)
    (hn : I.card = 262144) (hpt : Set.InjOn pt ↑U) (hpin : Set.InjOn pin ↑I)
    (hdist : Set.InjOn f ↑U) (hd : ∀ z ∈ U, (f z).natDegree ≤ 132300)
    (he : 0 < e) (ha : A.natDegree ≤ e) (hb : B.natDegree ≤ e)
    (hc : C.natDegree ≤ e) (hd' : D.natDegree ≤ e)
    (hA : ∀ z ∈ U, A.eval (algebraMap F E (pt z)) ≠ 0)
    (hode : ∀ z ∈ U,
      A.eval (algebraMap F E (pt z)) * φ (hasseDeriv 2 (f z)) +
      B.eval (algebraMap F E (pt z)) * φ ((f z).derivative) +
      C.eval (algebraMap F E (pt z)) * φ (f z) + D.eval (algebraMap F E (pt z)) = 0)
    (hm : ∀ z ∈ U, 178305 ≤ (I.filter fun i => (f z).eval (pin i) = msg i).card) :
    U.card ≤ 432302*e := by
  let p : α → Poly F := fun z =>
    if hz : z ∈ U then
      ⟨f z, mem_degreeLE.mpr (natDegree_le_iff_degree_le.mp (hd z hz))⟩ else 0
  have hp (z : α) (hz : z ∈ U) : (p z).val = f z := by simp only [p, dif_pos hz]
  have hinj : Set.InjOn (fun z => (p z).val) ↑U := by
    intro x hx y hy h
    exact hdist hx hy ((hp x hx).symm.trans (h.trans (hp y hy)))
  have hpol (ℓ : Rows F →ₗ[F] F) (w : Module.Dual F E) :
      ∃ P : F[X], P.natDegree ≤ e ∧ ∀ z ∈ U,
        ℓ (odeRows φ A B C D pt z w) = P.eval (pt z) := by
    obtain ⟨P, hP, hp'⟩ := odeRows_poly φ A B C D pt ha hb hc hd' ℓ w
    exact ⟨P, hP, fun z _ => hp' z⟩
  have horig (z : α) (hz : z ∈ U) (w : Module.Dual F E) :
      odeRows φ A B C D pt z w (p z,1) = 0 := by
    change w (A.eval (algebraMap F E (pt z))*φ (hasseDeriv 2 (p z).val) +
      B.eval (algebraMap F E (pt z))*φ (p z).val.derivative +
      C.eval (algebraMap F E (pt z))*φ (p z).val +
      D.eval (algebraMap F E (pt z))*algebraMap F E 1) = 0
    rw [map_one, mul_one, hp z hz, hode z hz, map_zero]
  have h := polynomial_rule (odeRows φ A B C D pt) p pt pin msg hpt hpin hinj hpol horig
  apply h.card hn he
  · intro z hz
    simpa only [hp z hz] using hm z hz
  intro z hz
  rw [rowRank_empty]
  exact odeAt_rank φ hφ (b := B.eval (algebraMap F E (pt z)))
    (c := C.eval (algebraMap F E (pt z))) (d := D.eval (algebraMap F E (pt z))) (hA z hz)
end Koala29.Cramer
end
