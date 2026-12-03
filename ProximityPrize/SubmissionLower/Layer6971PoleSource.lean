import ProximityPrize.SubmissionLower.Fast050

set_option Elab.async false

namespace Koala6971.PoleSource
noncomputable section
open K1 K1_13 K1_13_4
open scoped Polynomial BigOperators

def timesPole (H : Polynomial Geom) (u : ℕ) : PhysicalRow →ₗ[Geom] PhysicalRow :=
  LinearMap.mulLeft Geom (MvPolynomial.C (H^u))

theorem timesPole_apply (H : Polynomial Geom) (u : ℕ) (F : PhysicalRow) :
    timesPole H u F = MvPolynomial.C (H^u)*F := rfl

private theorem support_eq {H : Polynomial Geom} (hH : H ≠ 0) (u : ℕ) (F : PhysicalRow) :
    (timesPole H u F).support = F.support := by
  ext e
  simp only [MvPolynomial.mem_support_iff,timesPole_apply,MvPolynomial.coeff_C_mul]
  simp [pow_ne_zero _ hH]

theorem independent {ι : Type*} {H : Polynomial Geom} (hH : H ≠ 0) (u : ℕ)
    {f : ι → PhysicalRow} (hf : LinearIndependent Geom f) :
    LinearIndependent Geom (fun i => timesPole H u (f i)) := by
  apply hf.map_injOn (timesPole H u)
  apply Function.Injective.injOn
  intro x y h
  apply mul_left_cancel₀ (a := MvPolynomial.C (H^u))
    (MvPolynomial.C_ne_zero.mpr (pow_ne_zero _ hH))
  exact h

theorem seed_eq {H : Polynomial Geom} (hH : H ≠ 0) (u : ℕ) (F : PhysicalRow) :
    seedDegree (timesPole H u F) = seedDegree F := by
  simp only [seedDegree,MvPolynomial.degreeOf_eq_sup,support_eq hH]

theorem caps {a : Shape} {H : Polynomial Geom} (hH : H ≠ 0) (u : ℕ) {F : PhysicalRow}
    (hF : Caps a F) : Caps a (timesPole H u F) := by
  simpa only [Caps,jetTotal,jetIndex,seedDegree,MvPolynomial.weightedTotalDegree,
    MvPolynomial.degreeOf_eq_sup,support_eq hH] using hF

theorem trueCut {H : Polynomial Geom} (hH : H ≠ 0) (u h t : ℕ) {F : PhysicalRow}
    (hf : TrueCut h t F) : TrueCut h (t+u*H.natDegree) (timesPole H u F) := by
  intro e he
  rw [support_eq hH] at he
  have h₁ := hf e he
  rw [timesPole_apply,MvPolynomial.coeff_C_mul]
  have h₂ := Polynomial.natDegree_mul_le (p := H^u) (q := F.coeff e)
  have h₃ : (H^u).natDegree ≤ u*H.natDegree := Polynomial.natDegree_pow_le
  omega

theorem contact (H : Polynomial Geom) (u : ℕ) {w : I → K} {F : PhysicalRow}
    (hf : PhysicalContact w F) : PhysicalContact w (timesPole H u F) := by
  intro i e
  simpa only [timesPole_apply,backwardShift,MvPolynomial.eval₂_mul,MvPolynomial.eval₂_C,
    MvPolynomial.coeff_C_mul] using dvd_mul_of_dvd_right (hf i e) (H^u)

theorem restore_mul {Γ s} (P : PoleData Γ s) (L : ResidueChart P) (u : ℕ) (F : PhysicalRow) :
    restore P L (timesPole P.H u F) = (MvPolynomial.C (K1_13_4.liftX P.H))^u * restore P L F := by
  simp only [timesPole_apply,restore,MvPolynomial.eval₂_mul,MvPolynomial.eval₂_pow,MvPolynomial.eval₂_C,
    RingHom.comp_apply,map_pow,K1_13_4.liftX,Polynomial.coe_mapRingHom]

theorem source {Γ s} (P : PoleData Γ s) (L : ResidueChart P) {a : Shape} {u t : ℕ}
    (hu : u ≤ a.b+a.j) {w : I → K} {F : PhysicalRow}
    (hc : Caps a F)
    (ht : TrueCut P.H.natDegree (t+(a.b+a.j-u)*P.H.natDegree) F)
    (hn : PhysicalContact w F)
    (hd : (MvPolynomial.C (K1_13_4.liftX P.H))^(a.b+a.j-u) ∣ restore P L F) :
    Source w P L a t (timesPole P.H u F) := by
  have hsum : u+(a.b+a.j-u)=a.b+a.j := by omega
  refine ⟨caps P.monic.ne_zero u hc,?_,contact P.H u hn,?_⟩
  · have h := trueCut P.monic.ne_zero u P.H.natDegree _ ht
    have he : t+(a.b+a.j-u)*P.H.natDegree+u*P.H.natDegree = t+(a.b+a.j)*P.H.natDegree := by
      rw [Nat.add_assoc, ← Nat.add_mul, show a.b+a.j-u+u=a.b+a.j by omega]
    simpa only [he] using h
  · rw [restore_mul, ← hsum, pow_add]
    exact mul_dvd_mul_left _ hd
end
end Koala6971.PoleSource
#print axioms Koala6971.PoleSource.source
#print axioms Koala6971.PoleSource.independent
