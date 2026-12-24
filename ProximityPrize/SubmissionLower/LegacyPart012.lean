-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart011

set_option Elab.async false

section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry
open MvPolynomial Finset Filter
open scoped Classical
variable {σ k : Type*} [Field k]
local notation "R" => MvPolynomial σ k
variable {f g h : MvPolynomial σ k} {i : σ} {l r : ℕ}
theorem prime_degree (hh : Prime h) : 0 < h.totalDegree := by
  by_contra! hn
  have he := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hn)
  have hu : h.coeff 0 ≠ 0 := fun hz => hh.ne_zero (by rw [he,hz,map_zero])
  exact hh.not_isUnit (he.symm ▸ (isUnit_iff_ne_zero.mpr hu).map C)
theorem prime_var (hh : Prime h) : ∃ i, i ∈ h.vars := by
  by_contra! hn
  have he := vars_eq_empty_iff_eq_C.mp (Finset.eq_empty_iff_forall_notMem.mpr hn)
  have hu := totalDegree_C (σ := σ) (h.coeff 0)
  exact (prime_degree hh).ne' ((congrArg totalDegree he).trans hu)
theorem raise_power [CharP k l] (hh : Prime h) (hi : pderiv i h ≠ 0)
    (hr : r+1 < l) (hf : h^(r+1) ∣ f) (hd : h^(r+1) ∣ pderiv i f) :
    h^(r+2) ∣ f := by
  obtain ⟨a,rfl⟩ := hf
  rw [pderiv_mul,dvd_add_left (dvd_mul_right _ _),pderiv_pow,Nat.add_sub_cancel] at hd
  have hp : h ∣ C ((r+1 : ℕ) : k) * pderiv i h * a := by
    apply (mul_dvd_mul_iff_left (pow_ne_zero r hh.ne_zero)).mp
    rw [←pow_succ]
    simp only [map_natCast]
    convert hd using 1
    ring
  have hn : ¬ h ∣ pderiv i h := by
    intro he
    have ha := totalDegree_le_of_dvd_of_isDomain he hi
    have hb := partial_degree i hi
    omega
  have hc : ¬ h ∣ C ((r+1 : ℕ) : k) := by
    have hz : ((r+1 : ℕ) : k) ≠ 0 := fun he => Nat.not_dvd_of_pos_of_lt
      (Nat.succ_pos _) hr ((CharP.cast_eq_zero_iff k l _).mp he)
    exact fun he => hh.not_isUnit (isUnit_of_dvd_unit he ((isUnit_iff_ne_zero.mpr hz).map C))
  have ha := (hh.dvd_or_dvd hp).resolve_left fun he => hn ((hh.dvd_or_dvd he).resolve_left hc)
  rw [pow_succ h (r+1)]
  exact mul_dvd_mul_left _ ha
end Koala73.Geometry
end
end
