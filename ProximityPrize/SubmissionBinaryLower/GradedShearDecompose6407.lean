import ProximityPrize.SubmissionBinaryLower.GradedShearPieces6407
import ProximityPrize.SubmissionBinaryLower.GradedShearNativeFactor6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407GradedShear

open Polynomial B6401ContactKerD B6401QuotInterp B6407HomogeneousShear B6402MixedDegree
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2000000
local notation "CP" K => ContactPoly (Polynomial K)
local notation "R" K => Polynomial (Polynomial K)
variable {K : Type*} [Field K] [CharP K 2]

theorem weighted_support (w W : ℕ) (hw : 1<w) {P : CP K} (wt : wdeg w P≤W) :
    ∀ k j,k+j>W → (P.coeff k).coeff j=0 := by
  intro k j gt
  apply Polynomial.ext
  intro i
  rw [coeff_zero]
  by_contra nz
  have deg := (wdeg_le_iff _ _ _).mp wt k j i nz
  have h1 := Nat.mul_le_mul_left k (show 1≤w-1 by omega)
  have h2 := Nat.mul_le_mul_left j (show 1≤w by omega)
  omega

theorem graded_decomposition {a : R K} (an : a≠0) (ab : (line a a.derivative).IsPrimitive)
    (w W s q T J : ℕ) (hw : 1<w) {P : CP K} (inv : contactDeriv P=0)
    (wt : wdeg w P≤W) (sl : P.natDegree≤s) (md : mixed q P≤T)
    (cap : (changedOrdinate (shearRatio a) P).natDegree≤J) :
    ∃ Q : ℕ→CP K,
      (∀ d≤W,Homogeneous (d-cut J d) (Q d) ∧ contactDeriv (Q d)=0 ∧
        (Q d).natDegree≤s-cut J d ∧ wdeg w (Q d)≤W-tax w a.natDegree J d ∧
        mixed q (Q d)≤T-cut J d*(q+seedDegree a) ∧
        (Q d≠0 → tax w a.natDegree J d≤W ∧ cut J d≤s ∧ cut J d*(q+seedDegree a)≤T) ∧
        piece d P=nativeLinear a a.derivative^(cut J d)*Q d) ∧
      (∑ d∈Finset.range (W+1),nativeLinear a a.derivative^(cut J d)*Q d)=P := by
  have support := weighted_support w W hw wt
  have each (d : ℕ) : ∃ Q : CP K, d≤W →
      Homogeneous (d-cut J d) Q ∧ contactDeriv Q=0 ∧
        Q.natDegree≤s-cut J d ∧ wdeg w Q≤W-tax w a.natDegree J d ∧
        mixed q Q≤T-cut J d*(q+seedDegree a) ∧
        (Q≠0 → tax w a.natDegree J d≤W ∧ cut J d≤s ∧ cut J d*(q+seedDegree a)≤T) ∧
        piece d P=nativeLinear a a.derivative^(cut J d)*Q := by
    by_cases dh : d≤W
    · by_cases hz : piece d P=0
      · refine ⟨0,fun _ => ⟨?_,?_,?_,?_,?_,?_,?_⟩⟩
        · intro k j _
          simp
        · simp [contactDeriv]
        · simp
        · simp [wdeg]
        · apply (mixed_le_iff _ _ _).mpr
          intro k j i n
          simp at n
        · simp
        · simp [hz]
      have pi : contactDeriv (piece d P)=0 := by
        rw [piece_contact,inv]
        ext k j
        simp [piece_coeff]
      have jet := (changedOrdinate_cap _ _ _).mp cap
      obtain ⟨Q,hQ,qi,qs,qw,sw,ss,qt,st,e⟩ :=
        graded_piece_quotient an ab d J w W s q T hw.le
          (piece_homogeneous d P) hz pi ((piece_weight w P d).trans wt)
          ((piece_slope P d).trans sl) ((piece_mixed q P d).trans md)
          (sheared_piece_cap (shearRatio a) J d W dh support jet)
      exact ⟨Q,fun _ => ⟨hQ,qi,qs,qw,qt,fun _ => ⟨sw,ss,st⟩,e⟩⟩
    · exact ⟨0,fun h => (dh h).elim⟩
  choose Q props using each
  refine ⟨Q,props,?_⟩
  rw [←piece_sum P W support]
  apply Finset.sum_congr rfl
  intro d hd
  exact (props d (Nat.lt_succ_iff.mp (Finset.mem_range.mp hd))).2.2.2.2.2.2.symm

end ProximityPrize.SubmissionBinaryLower.B6407GradedShear
