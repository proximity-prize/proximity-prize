import ProximityPrize.SubmissionBinaryLower.Binary6407Table4Common
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407ExactP0Weight
open Polynomial B6401Params B6407Table4Common
set_option autoImplicit false
set_option maxHeartbeats 600000

private theorem combine (n u p r b m c W w : ℕ) (un : u≤n)
    (Q : 4*n+2*p+6*w≤2*u+2*W)
    (pm : p+m+4*w≤W) (pc : p+c+2*w≤W)
    (rm : r+2*m+7*w≤2*W+1) (rb : r+2*b+5*w≤2*W+1)
    (qcases : 4*n≤2*u+2*b ∨ (4*n≤2*u+m+c ∧ r+2*c+3*w≤2*W+1))
    (pcases : n+u≤2*r+m ∨ (n+u≤4*p+c ∧ r+2*c+3*w≤2*W+1)) :
    2*(n-u)+5*n+11*w≤4*W+2 ∧ (r≤2*p+w → 2*(n-u)+5*n+11*w≤4*W) := by
  have small (h : r≤2*p+w) : 2*(n-u)+5*n+11*w≤4*W := by
    have B : n+u≤3*p+W-2*w := by
      rcases pcases with h | ⟨h,_⟩ <;> omega
    omega
  refine ⟨?_,small⟩
  by_cases h : r≤2*p+w
  · exact (small h).trans (Nat.le_add_right _ _)
  · have qbound : 4*n+r+5*w≤2*u+2*W+1 := by
      rcases qcases with hq | ⟨hq,rc⟩ <;> omega
    have pbound : 2*(n+u)+7*w≤3*r+2*W+1 := by
      rcases pcases with hp | ⟨hp,rc⟩ <;> omega
    omega

private theorem detailed {D : KerD45Data} (S : KerD45Syzygy D) (hP0 : S.P0≠0) :
    (5*D.n2+11*wY≤4*D.W_F+2 ∧
      (S.R.natDegree≤2*S.p.natDegree+wY → 5*D.n2+11*wY≤4*D.W_F)) ∧
    (S.M21≠0 → 2*(D.n2-S.n2U)+5*D.n2+11*wY≤4*D.W_F+2) := by
  have wlo := D.hWF_lo
  by_cases hm : S.M21=0
  · have hc : S.M10≠0 := by
      intro h
      apply hP0
      simp [KerD45Syzygy.P0,hm,h]
    have b := S.pM10_bound_of_M21_zero hm hc
    have w : wY=1048575 := rfl
    exact ⟨⟨by omega,fun _ => by omega⟩,fun h => (h hm).elim⟩
  have hu := S.U_counts_ineqs.2.1
  have hq := S.Q2_U_bound
  have hp := S.P0_U_bound hP0
  have hqp := S.two_mul_natDegree_p_add_Q2_le
  have pm := S.natDegree_p_add_M21_le hm
  have pc : S.p.natDegree+S.M10.natDegree≤D.W_F-2*wY := by
    by_cases hc : S.M10=0
    · rw [hc,natDegree_zero,add_zero]; omega
    · exact S.natDegree_p_add_M10_le hc
  have rb : S.R.natDegree+2*S.M21.natDegree≤2*D.W_F-7*wY+1 := by
    by_cases hr : S.R=0
    · rw [hr,natDegree_zero,zero_add]
      omega
    · have e := S.natDegree_R_mul_M21_le
      rwa [natDegree_mul hr (mt (comp_X_sq_eq_zero_iff _).mp hm),natDegree_comp_X_sq] at e
  have rc (hc : S.M10≠0) : S.R.natDegree+2*S.M10.natDegree≤2*D.W_F-3*wY+1 := by
    by_cases hr : S.R=0
    · rw [hr,natDegree_zero,zero_add]
      omega
    · have e := S.natDegree_R_mul_M10_le
      rwa [natDegree_mul hr (mt (comp_X_sq_eq_zero_iff _).mp hc),natDegree_comp_X_sq] at e
  have rm : S.R.natDegree+2*S.M20.natDegree≤2*D.W_F-5*wY+1 := by
    by_cases h20 : S.M20=0
    · rw [h20,natDegree_zero,mul_zero,add_zero]
      omega
    · by_cases hr : S.R=0
      · rw [hr,natDegree_zero,zero_add]
        have e := S.natDegree_p_add_M20_le h20
        omega
      · have e := S.natDegree_R_mul_M20_le
        rwa [natDegree_mul hr (mt (comp_X_sq_eq_zero_iff _).mp h20),natDegree_comp_X_sq] at e
  have v : 2*(D.n2-S.n2U)+5*D.n2+11*wY≤4*D.W_F+2 ∧
      (S.R.natDegree≤2*S.p.natDegree+wY → 2*(D.n2-S.n2U)+5*D.n2+11*wY≤4*D.W_F) := by
    apply combine D.n2 S.n2U S.p.natDegree S.R.natDegree S.M20.natDegree S.M21.natDegree
      S.M10.natDegree D.W_F wY hu
    · omega
    · omega
    · omega
    · omega
    · omega
    · by_cases hc : S.M10=0
      · left
        simp [KerD45Syzygy.Q2,hc,natDegree_pow] at hq
        omega
      · have deg : S.Q2.natDegree≤max (2*S.M20.natDegree) (S.M21.natDegree+S.M10.natDegree) := by
          unfold KerD45Syzygy.Q2
          exact (natDegree_add_le _ _).trans (max_le_max natDegree_pow_le natDegree_mul_le)
        rcases le_total (S.M21.natDegree+S.M10.natDegree) (2*S.M20.natDegree) with h | h
        · rw [max_eq_left h] at deg
          exact Or.inl (by omega)
        · rw [max_eq_right h] at deg
          exact Or.inr ⟨by omega,by have := rc hc; omega⟩
    · have qd := S.natDegree_q_eq_R
      have qBound : (S.q^2*S.M21).natDegree≤2*S.R.natDegree+S.M21.natDegree :=
        natDegree_mul_le.trans (Nat.add_le_add (natDegree_pow_le.trans (by rw [qd])) le_rfl)
      by_cases hc : S.M10=0
      · left
        simp only [KerD45Syzygy.P0,hc,mul_zero,zero_add] at hp
        have bound := hp.trans qBound
        omega
      · have deg : S.P0.natDegree≤max (2*S.R.natDegree+S.M21.natDegree) (4*S.p.natDegree+S.M10.natDegree) := by
          unfold KerD45Syzygy.P0
          exact (natDegree_add_le _ _).trans (max_le_max
            (natDegree_mul_le.trans (Nat.add_le_add natDegree_pow_le le_rfl)) qBound |>.trans (by rw [max_comm]))
        rcases le_total (4*S.p.natDegree+S.M10.natDegree) (2*S.R.natDegree+S.M21.natDegree) with h | h
        · rw [max_eq_left h] at deg
          exact Or.inl (by omega)
        · rw [max_eq_right h] at deg
          exact Or.inr ⟨by omega,by have := rc hc; omega⟩
  exact ⟨⟨by have h := v.1; omega,fun low => by have h := v.2 low; omega⟩,fun _ => v.1⟩

/-- Native integer degree bounds in the nonzero P₀ branch, before row normalization. -/
theorem weight {D : KerD45Data} (S : KerD45Syzygy D) (hP0 : S.P0≠0) :
    5*D.n2+11*wY≤4*D.W_F+2 ∧
      (S.R.natDegree≤2*S.p.natDegree+wY → 5*D.n2+11*wY≤4*D.W_F) := (detailed S hP0).1



theorem uniform_weight {D : KerD45Data} (S : KerD45Syzygy D)
    (hP0 : S.P0≠0) (uniform : D.n2=N) : 5505021≤D.W_F := by
  have b := (weight S hP0).1
  rw [uniform] at b
  change 5*2097152+11*1048575≤4*D.W_F+2 at b
  omega


end ProximityPrize.SubmissionBinaryLower.B6407ExactP0Weight
