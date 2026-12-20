import ProximityPrize.SubmissionLower.Multiplicity7024

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

/-! Translation of seed contact into an ordered double sum. -/

namespace Koala7024.Contact
open Koala7000.IsolatedJet22J (BaseField Poly4)
open Finset
open scoped Classical

noncomputable section

/-- For one active prime the diagonal receives m² times the contact
weight. With two or more primes, one off-diagonal entry per row pays
for the order-zero contribution of that row. -/
lemma weighted_entries {depth : ℕ} {ι : Type*} [DecidableEq ι] (V : Finset ι) (m w : ι → ℕ)
    (hm : ∀ p ∈ V, 1 ≤ m p) (hlo : ∀ p ∈ V, m p ≤ depth)
    (h : depth + 1 ≤ ∑ p ∈ V, m p * (w p + 1)) :
    depth ≤ ∑ p ∈ V, m p * ∑ q ∈ V, m q * (if p = q then w p else 1) := by
  by_cases hs : ∃ p, V = {p}
  · obtain ⟨p,rfl⟩ := hs
    have hx := hm p (Finset.mem_singleton_self p)
    have hy := hlo p (Finset.mem_singleton_self p)
    simp only [Finset.sum_singleton, ↓reduceIte] at h ⊢
    have hw : 1 ≤ m p * w p := by rw [mul_add, mul_one] at h; omega
    have hprod : m p + m p * w p ≤ m p * (m p * w p) + 1 := by
      nlinarith [Nat.mul_le_mul (Nat.sub_le (m p) 1) (Nat.sub_le (m p * w p) 1),
        Nat.mul_le_mul_left (m p - 1) hw, Nat.sub_add_cancel hx,
        congrArg (fun n : ℕ => n * (m p * w p)) (Nat.sub_add_cancel hx)]
    rw [mul_add, mul_one] at h
    omega
  refine (show depth ≤ depth + 1 by omega).trans (h.trans (Finset.sum_le_sum fun p hp =>
    Nat.mul_le_mul_left _ ?_))
  obtain ⟨q,hq,hneq⟩ : ∃ q ∈ V, q ≠ p := by
    by_contra! hall
    exact hs ⟨p, Finset.eq_singleton_iff_unique_mem.mpr ⟨hp,hall⟩⟩
  have hsub : ({p,q} : Finset ι) ⊆ V := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hq'
    · exact hp
    · rwa [Finset.mem_singleton.mp hq']
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _))
  rw [Finset.sum_pair hneq.symm, ite_eq_left rfl, ite_eq_right hneq.symm, mul_one]
  exact Nat.add_le_add (Nat.le_mul_of_pos_left _ (hm p hp)) (hm q hq)

variable (D : ℕ → Poly4 →ₗ[BaseField] Poly4)
  (h0 : ∀ f, D 0 f = f)
  (hmul : ∀ (k : ℕ) (f g : Poly4), D k (f * g) =
    ∑ ij ∈ Finset.antidiagonal k, D ij.1 f * D ij.2 g)

/-- A diagonal entry counts contact and an off-diagonal entry counts
a common zero once. -/
def entry (depth : ℕ) (S : Ideal Poly4) (p q : Poly4) : ℕ :=
  if p = q then seedWeight D depth S p else 1

include h0 hmul in
lemma weight_at_mark {depth : ℕ} {P : Poly4} (A : Factors P) (E : Finset Poly4) (he : E ⊆ A.s)
    (hl : ∀ p ∈ E, A.m p ≤ depth) {S : Ideal Poly4} (hS : S.IsPrime)
    (hvan : ∀ i ≤ depth, D i P ∈ S) (hact : ∀ p ∈ A.s, p ∈ S → p ∈ E) :
    depth ≤ ∑ p ∈ E, A.m p * ∑ q ∈ E,
      A.m q * (if p ∈ S ∧ q ∈ S then entry D depth S p q else 0) := by
  let V := E.filter fun p => p ∈ S
  have heq : A.s.filter (fun p => p ∈ S) = V := by
    ext p
    simp only [V,Finset.mem_filter]
    exact ⟨fun h => ⟨hact p h.1 h.2,h.2⟩, fun h => ⟨he h.1,h.2⟩⟩
  have horder := order_bound D h0 hmul A hS hvan
  rw [heq] at horder
  have hsub : V ⊆ E := Finset.filter_subset _ _
  have hf := weighted_entries V A.m (seedWeight D depth S)
    (fun p hp => A.pos p (he (hsub hp))) (fun p hp => hl p (hsub hp)) horder
  refine hf.trans ?_
  refine le_trans (Finset.sum_le_sum fun p hp => ?_) (Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun _ _ _ => Nat.zero_le _))
  refine Nat.mul_le_mul_left _ ?_
  refine le_trans (Finset.sum_le_sum fun q hq => ?_) (Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun _ _ _ => Nat.zero_le _))
  rw [ite_eq_left (show p ∈ S ∧ q ∈ S from ⟨(Finset.mem_filter.mp hp).2,(Finset.mem_filter.mp hq).2⟩)]
  exact le_rfl

def both {α : Type*} (Γ : Finset α) (J : α → Ideal Poly4) (p q : Poly4) :=
  Γ.filter fun γ => p ∈ J γ ∧ q ∈ J γ

include h0 hmul in
lemma weight_at_all {depth : ℕ} {P : Poly4} (A : Factors P) (E : Finset Poly4) (he : E ⊆ A.s)
    (hl : ∀ p ∈ E, A.m p ≤ depth) {α : Type*} (Γ : Finset α) (J : α → Ideal Poly4)
    (hJ : ∀ γ ∈ Γ, (J γ).IsPrime)
    (hvan : ∀ γ ∈ Γ, ∀ i ≤ depth, D i P ∈ J γ)
    (hact : ∀ γ ∈ Γ, ∀ p ∈ A.s, p ∈ J γ → p ∈ E) (σ : α → ℚ) (hs : ∀ γ, 0 ≤ σ γ) :
    (depth:ℚ) * (∑ γ ∈ Γ, σ γ) ≤
      ∑ p ∈ E, (A.m p : ℚ) * ∑ q ∈ E, (A.m q : ℚ) *
        ∑ γ ∈ both Γ J p q, σ γ * (entry D depth (J γ) p q : ℚ) := by
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ γ ∈ Γ, ∑ p ∈ E, (A.m p : ℚ) * ∑ q ∈ E,
        (A.m q : ℚ) * (if p ∈ J γ ∧ q ∈ J γ then σ γ * (entry D depth (J γ) p q : ℚ) else 0) := by
      refine Finset.sum_le_sum fun γ hγ => ?_
      have h := weight_at_mark D h0 hmul A E he hl (hJ γ hγ) (hvan γ hγ) (hact γ hγ)
      have hu := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℚ) |>.mpr h) (hs γ)
      push_cast at hu
      simp only [Finset.sum_mul,mul_assoc,ite_mul,zero_mul] at hu
      simpa only [mul_comm (σ γ)] using hu
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [← Finset.mul_sum, both, Finset.sum_filter]

end
end Koala7024.Contact
