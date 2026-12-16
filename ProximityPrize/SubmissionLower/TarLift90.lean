import ProximityPrize.SubmissionLower.TarKer90

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 450000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency true
noncomputable section
namespace Band78A1.Chart90
open Finset Polynomial Module
open scoped Classical
open K1_14 (FX L seedEmbedding atX liftPoly)
open K1_14_2_4
variable {n : ℕ} {u : Type*} [Fintype u] {v:u→Fin n→L} {e m g : ℕ}

def build (k:ℕ) (f:ℕ→ L) : L[X] := ∑ i∈range k,C (f i)*Polynomial.X^i
theorem build_coeff (k:ℕ) (f:ℕ→ L) (j:ℕ) :
    (build k f).coeff j=if j<k then f j else 0 := by
  simp only [build,Polynomial.finsetSum_coeff,coeff_C_mul,coeff_X_pow,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq,mem_range]
theorem build_lt {k:ℕ} (hk:0<k) (f:ℕ→ L) : (build k f).natDegree ≤ k-1 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [build_coeff,if_neg (by omega)]
theorem aux_cut {d r:ℕ} (v:u→Fin n→ L)
    (F:Fin (g+1)→u→ L[X]) (hf:∀k j,(fun a=>(F k a).coeff j)∈tspace v 1)
    (f0:∀a,∃k,(F k a).coeff 0 ≠ 0)
    (S:u→ L[X]) (sdeg:∀a,(S a).natDegree≤d)
    (sr:∀a,(∑ k:Fin (g+1), F k a * (S a)^k.val)=0)
    [Nonempty u] (hu:Fintype.card u<2^192) (r0:0<r) (b:2*(g*d)*(g+1)<r+g*d) :
    ∃ c : Fin (g+1)→ℕ→u→ L, (∀k i,c k i∈tspace v 192) ∧
      (∃k i a,i<r ∧ c k i a≠0) ∧
      (∀a,(∑ k:Fin (g+1),build r (fun i=>c k i a)*(S a)^k.val)=0) := by
  obtain ⟨e,w,he,wn,gap⟩:=pivot hu r (g*d) b F hf
  let c (k:Fin (g+1)) (i:ℕ) (a:u) := (tape w a * F k a).coeff i
  refine ⟨c,?_,?_,?_⟩
  · intro k i
    obtain ⟨p,hp,ap⟩:=tspace_mem.mp (tape_mul w (F k) (hf k) i)
    exact tspace_mem.mpr ⟨p,hp.trans he,ap⟩
  · by_contra! h
    apply wn
    funext j
    apply Subtype.ext
    funext a
    obtain ⟨k,ak⟩:=f0 a
    have d1 : Polynomial.X^(r+g*d) ∣ tape w a * F k a := by
      apply X_pow_dvd_iff.mpr
      intro i hi
      by_cases ir : i<r
      · exact h k i a ir
      exact gap k a i (by omega) hi
    have d2:=prime_X.pow_dvd_of_dvd_mul_right _ (mt X_dvd_iff.mp ak) d1
    exact (tape_coeff w a j).symm.trans (X_pow_dvd_iff.mp d2 j j.isLt)
  intro a
  let P (k:Fin (g+1)):= build r (fun i=>c k i a)
  have dp : Polynomial.X^(r+g*d)∣ ∑ k, P k * (S a)^k.val := by
    have h0 := congrArg (fun z:L[X] => tape w a * z) (sr a)
    simp only [Finset.mul_sum,mul_zero,← mul_assoc] at h0
    rw [←sub_zero (∑k:Fin (g+1), P k * (S a)^k.val),←h0,←Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro k _
    rw [←sub_mul]
    refine dvd_mul_of_dvd_left (X_pow_dvd_iff.mpr ?_) _
    intro i hi
    rw [coeff_sub,sub_eq_zero,show P k=build r (fun i=>c k i a) from rfl,build_coeff]
    split
    · rfl
    · exact (gap k a i (by omega) hi).symm
  have sm : (∑ k, P k * (S a)^k.val).natDegree ≤ (r-1)+g*d :=
    natDegree_sum_le_of_forall_le _ _ fun k _ =>
      natDegree_mul_le.trans (Nat.add_le_add (build_lt r0 _) (by
        rw [natDegree_pow]
        exact Nat.mul_le_mul (by omega) (sdeg a)))
  by_contra nz
  have t:=natDegree_le_of_dvd dp nz
  rw [natDegree_X_pow] at t
  omega

end Band78A1.Chart90
end

