import ProximityPrize.SubmissionBinaryLower.HomogeneousShearCoordinates6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407HomogeneousShear

open Polynomial B6401ContactKerD B6401QuotInterp B6407ScaledShearPullback
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1800000
local notation (priority := high) "X" => Polynomial.X
variable {K : Type*} [Field K] [CharP K 2]

private noncomputable abbrev loc : K[X]→+*RatFunc K := algebraMap K[X] (RatFunc K)

theorem nativeCombination_bounds {w W s : ℕ} (hw : 1≤ w) (c : KerDIdx w W s→ K) :
    contactDeriv (nativeCombination w W s c)=0 ∧
      (nativeCombination w W s c).natDegree≤ s ∧ wdeg w (nativeCombination w W s c)≤ W := by
  apply (mem_kerD_iff_exists_unique_coords hw _).mpr
  refine ⟨c,rfl,?_⟩
  intro e he
  funext j
  have eq := congrArg (fun P : ContactPoly K =>
    ((P.coeff j.val.1).coeff (2*j.val.2.2.1+j.val.2.1)).coeff (2*j.val.2.2.2)) he
  exact (pivot_coord (by omega) c j).symm.trans (eq.trans (pivot_coord (by omega) e j)) |>.symm

theorem native_sheared_piece_caps {a : K[X]} (an : a≠0) (ab : IsCoprime a a.derivative)
    (w W s J d : ℕ) (hw : 1< w)
    (c : Diagonal w W s J a.natDegree d→ K)
    (h : ∀ e,grade e.val≠d-cut J d ∨ W< tax w a.natDegree J d ∨ s< cut J d → c e=0) :
    let P := nativeLine a a.derivative^cut J d*
      nativeCombination w (W-tax w a.natDegree J d) (s-cut J d) c
    contactDeriv P=0 ∧ P.natDegree≤ s ∧ wdeg w P≤ W ∧
      ∀ k,((shift (loc a.derivative / loc a) (localize P)).coeff k).natDegree≤ J := by
  let Q := nativeCombination w (W-tax w a.natDegree J d) (s-cut J d) c
  let L := nativeLine a a.derivative
  let P := L^cut J d*Q
  by_cases valid : tax w a.natDegree J d≤ W ∧ cut J d≤ s
  · obtain ⟨qi,qs,qw⟩ := nativeCombination_bounds hw.le c
    have qh : Homogeneous (d-cut J d) Q :=
      nativeCombination_homogeneous (by omega) c (fun e b => h e (Or.inl b))
    have ph : Homogeneous d P := by
      have l := homogeneous_pow (nativeLine_homogeneous a a.derivative) (cut J d)
      have e : cut J d+(d-cut J d)=d := Nat.add_sub_of_le (Nat.sub_le _ _)
      simpa only [Nat.mul_one,e] using homogeneous_mul l qh
    have pp : shearLine a a.derivative^(d-J)∣dehom P := by
      use dehom Q
      change dehom (L^cut J d*Q)=_
      rw [map_mul,map_pow,dehom_nativeLine]
      rfl
    have pr := (shearLine_pow_dvd_iff an ab (dehom P) (d-J)).mp pp
    have pc : ∀ k,((shift (loc a.derivative / loc a) (localize P)).coeff k).natDegree≤ J := by
      apply (homogeneous_univariate_cap (homogeneous_shift (homogeneous_localize ph) _)).mpr
      rw [dehom_shift,dehom_localize]
      exact pr
    have inv : contactDeriv P=0 := by
      dsimp only [P]
      rw [contactDeriv_mul,contactDeriv_pow _ _ (nativeLine_invariant a),qi,zero_mul,mul_zero,add_zero]
    change Q.natDegree≤ s-cut J d at qs
    change wdeg w Q≤ W-tax w a.natDegree J d at qw
    have sl : P.natDegree≤ s := by
      change (L^cut J d*Q).natDegree≤ s
      have b := natDegree_mul_le (p:=L^cut J d) (q:=Q)
      rw [natDegree_pow,nativeLine_slope an,mul_one] at b
      omega
    have wt : wdeg w P≤ W := by
      have b := mul_weight w (L^cut J d) Q
      have l := pow_weight w L (cut J d)
      have e : wdeg w L=w-1+a.natDegree := nativeLine_weight w hw.le an
      rw [e] at l
      change wdeg w (L^cut J d*Q)≤ W
      have ll : wdeg w (L^cut J d)≤ tax w a.natDegree J d := l
      omega
    exact ⟨inv,sl,wt,pc⟩
  · have ez : ∀ e,c e=0 := by
      intro e
      apply h e
      push_neg at valid
      exact Or.inr (by omega)
    have qz : Q=0 := by
      simp [Q,nativeCombination,ez,cC]
    have pz : P=0 := by simp [P,qz]
    change contactDeriv P=0 ∧ P.natDegree≤ s ∧ wdeg w P≤ W ∧
      ∀ k,((shift (loc a.derivative / loc a) (localize P)).coeff k).natDegree≤ J
    rw [pz]
    simp [contactDeriv,wdeg]

end ProximityPrize.SubmissionBinaryLower.B6407HomogeneousShear
