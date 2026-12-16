import ProximityPrize.SubmissionBinaryLower.GradedShearLine6407
import ProximityPrize.SubmissionBinaryLower.HomogeneousShearCoordinates6407
import ProximityPrize.SubmissionBinaryLower.GradedShearResultant6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407GradedShear

open Polynomial B6401ContactKerD B6401QuotInterp B6407HomogeneousShear B6402MixedDegree
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2200000
local notation (priority := high) "X" => Polynomial.X
local notation "PP" R => Polynomial (Polynomial R)

section General
variable {R F : Type*} [CommRing R] [IsDomain R] [IsGCDMonoid R] [Field F] [CharP F 2] [Algebra R F] [IsFractionRing R F]

theorem shift_piece {P : PP R} (r : F) (e T : ℕ) (le : e≤T)
    (support : ∀ k j,k+j>T → (P.coeff k).coeff j=0) :
    shift r (baseChange (F:=F) (piece e P))=piece e (shift r (baseChange (F:=F) P)) := by
  conv_rhs => rw [←piece_sum P T support]
  rw [map_sum,map_sum,piece_map_sum]
  rw [Finset.sum_eq_single e]
  · exact (piece_of_homogeneous (homogeneous_shift
      (homogeneous_baseChange (piece_homogeneous e P)) r)).symm
  · intro d _ ne
    rw [piece_homogeneous_eq (homogeneous_shift (homogeneous_baseChange (piece_homogeneous d P)) r),
      if_neg (Ne.symm ne)]
  · exact fun hn => False.elim (hn (Finset.mem_range.mpr (by omega)))

theorem sheared_piece_cap {P : PP R} (r : F) (J e T : ℕ) (le : e≤T)
    (support : ∀ k j,k+j>T → (P.coeff k).coeff j=0)
    (cap : ∀ k,((shift r (baseChange (F:=F) P)).coeff k).natDegree≤J) :
    ∀ k,((shift r (baseChange (F:=F) (piece e P))).coeff k).natDegree≤J := by
  rw [shift_piece r e T le support]
  intro k
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [piece_coeff,coeff_eq_zero_of_natDegree_lt ((cap k).trans_lt hj)]
  simp


end General

section Native
variable {K : Type*} [Field K] [CharP K 2]
local notation "CP" => ContactPoly (Polynomial K)
local notation "R" => Polynomial (Polynomial K)

theorem piece_mixed (q : ℕ) (P : CP) (d : ℕ) : mixed q (piece d P)≤mixed q P := by
  apply (mixed_le_iff _ _ _).mpr
  intro k j i ne
  rw [piece_coeff]
  rw [piece_coeff] at ne
  split_ifs at ne ⊢ with h
  · exact (mixed_le_iff _ _ _).mp le_rfl k j i ne
  · simp at ne

/-- A nonzero homogeneous part of a sheared invariant factors into the
specified power of the line and an invariant of the smaller native bounds. -/
theorem graded_piece_quotient {a : R} (an : a≠0) (ab : (line a a.derivative).IsPrimitive)
    {P : CP} (d J w W s q T : ℕ) (hw : 1≤w) (H : Homogeneous d P)
    (ne : P≠0) (inv : contactDeriv P=0) (wt : wdeg w P≤W) (sl : P.natDegree≤s) (md : mixed q P≤T)
    (cap : ∀ k,((shift (algebraMap R (FractionRing R) a.derivative /
      algebraMap R (FractionRing R) a) (baseChange (F:=FractionRing R) P)).coeff k).natDegree≤J) :
    ∃ Q : CP, Homogeneous (d-(d-J)) Q ∧ contactDeriv Q=0 ∧
      Q.natDegree≤s-(d-J) ∧ wdeg w Q≤W-(d-J)*(w-1+a.natDegree) ∧
      (d-J)*(w-1+a.natDegree)≤W ∧ d-J≤s ∧
      mixed q Q≤T-(d-J)*(q+seedDegree a) ∧ (d-J)*(q+seedDegree a)≤T ∧
      P=nativeLinear a a.derivative^(d-J)*Q := by
  obtain ⟨Q,hQ,e⟩ := primitive_homogeneous_factor an ab d J H cap
  have Ln : nativeLinear a a.derivative≠0 := by
    intro z
    have h := linear_slope (b:=a.derivative) an
    rw [z,natDegree_zero] at h
    contradiction
  have qn : Q≠0 := fun z => ne (by rw [e,z,mul_zero])
  have Ln' := pow_ne_zero (d-J) Ln
  have wi : wdeg w (nativeLinear a a.derivative^(d-J))=(d-J)*(w-1+a.natDegree) := by
    have eq (n : ℕ) : wdeg w (nativeLinear a a.derivative^n)=n*(w-1+a.natDegree) := by
      induction n with
      | zero =>
        simp only [pow_zero,zero_mul]
        apply Nat.eq_zero_of_le_zero
        apply (wdeg_le_iff _ _ _).mpr
        intro k j i h
        have kz : k=0 := by by_contra nk; simp [coeff_one,nk] at h
        subst k
        have jz : j=0 := by by_contra nj; simp [coeff_one,nj] at h
        subst j
        have iz : i=0 := by by_contra ni; simp [coeff_one,ni] at h
        simp [iz]
      | succ n ih =>
        rw [pow_succ,wdeg_mul w (pow_ne_zero _ Ln) Ln,ih,linear_weight w hw an,Nat.succ_mul]
    exact eq _
  have seedPow (n : ℕ) : mixed q (nativeLinear a a.derivative^n)=n*(q+seedDegree a) := by
    induction n with
    | zero =>
      simp only [pow_zero,zero_mul]
      apply Nat.eq_zero_of_le_zero
      apply (mixed_le_iff _ _ _).mpr
      intro k j i hz
      have kz : k=0 := by by_contra nk; simp [coeff_one,nk] at hz
      subst k
      have jz : j=0 := by by_contra nj; simp [coeff_one,nj] at hz
      subst j
      have iz : i=0 := by by_contra ni; simp [coeff_one,ni] at hz
      subst i
      simp
    | succ n ih => rw [pow_succ,mixed_mul q (pow_ne_zero _ Ln) Ln,ih,linear_mixed q an,Nat.succ_mul]
  rw [e,mixed_mul q Ln' qn,seedPow] at md
  rw [e,wdeg_mul w Ln' qn,wi] at wt
  rw [e,natDegree_mul Ln' qn,natDegree_pow,linear_slope an,mul_one] at sl
  have LI : contactDeriv (nativeLinear a a.derivative^(d-J))=0 := by
    exact contactDeriv_pow _ _ (linear_contact a)
  have qi : contactDeriv Q=0 := by
    rw [e,contactDeriv_mul,LI,zero_mul,zero_add] at inv
    exact (mul_eq_zero.mp inv).resolve_left Ln'
  exact ⟨Q,hQ,qi,by omega,by omega,by omega,by omega,by omega,by omega,e⟩


end Native
end ProximityPrize.SubmissionBinaryLower.B6407GradedShear
