import ProximityPrize.SubmissionLower.Twist91Space
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option maxRecDepth 9000
namespace Koala6979.Proof04.Twisted
noncomputable section
open Part23 MvPolynomial Finset Module
variable {k:Type*} [Field k]
theorem mul91 {A:Jets k 5} {D:Caps 2} {m n:ℕ} {u t:Caps 3}
    (ha:A∈five.box k (box91 D)) (hn:n≤t 2) (hm:m≤u 2)
    {g z:Jets k 5} (hg:g∈space A D n t) (hz:z∈space A D m u) :
    g*z ∈ space A D (n+m) (t+u) := by
  suffices hh:space A D n t ≤ (space A D (n+m) (t+u)).comap (LinearMap.mulRight k z) from hh hg
  apply space_le hn
  intro e b j v
  suffices hh:space A D m u ≤ (space A D (n+m) (t+u)).comap
      (LinearMap.mulLeft k (monomial e 1 * A^debt n t (e 4))) from hh hz
  apply space_le hm
  intro f b' j' v'
  rw [Submodule.mem_comap,LinearMap.mulLeft_apply,mul_mul_mul_comm,
    MvPolynomial.monomial_mul_monomial,one_mul,← pow_add]
  apply promote ha (by simp; omega)
  · simp only [debt,Finsupp.add_apply,Pi.add_apply];omega
  · simp only [total,Finsupp.add_apply,Nat.add_mul,Pi.add_apply] at b b' ⊢
    omega
  · simp only [index,Finsupp.add_apply,Nat.add_mul,Pi.add_apply] at j j' ⊢
    omega
  · simp only [Finsupp.add_apply,Pi.add_apply];omega

theorem chart91_mul {b j n m:ℕ} {A:Jets k 4} (hb:2≤b) (hj:3≤j)
    {g z:Jets k 5} (hg:g∈(chart91 A hb hj).space n) (hz:z∈(chart91 A hb hj).space m) :
    g*z ∈ (chart91 A hb hj).space (n+m) := by
  unfold chart91 at *
  split <;> rename_i ha
  · simp only [dif_pos ha,along] at hg hz ⊢
    rw [add_smul]
    exact mul91 ha (by simp [graphDirection]) (by simp [graphDirection]) hg hz
  · simp only [dif_neg ha,Weights.along] at hg hz ⊢
    rw [add_smul]
    exact five.mul_box hg hz
end
end Koala6979.Proof04.Twisted

