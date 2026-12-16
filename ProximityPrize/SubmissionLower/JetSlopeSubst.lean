import ProximityPrize.SubmissionLower.JetSlopePrice
import ProximityPrize.SubmissionLower.Order2_6978UpperSubst

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 20000
set_option maxSynthPendingDepth 16
set_option backward.isDefEq.respectTransparency false

namespace Research6969.Jet88
open Koala6971.Order2
open Koala6978.Order2Upper (clearedSubstGen)
open _root_.Research6966.NonlinearMarkDegrees (cap)
noncomputable section

open K1 (I K p node)
open K1_14 (L FX Seeds Equation Jet atX liftPoly seedEmbedding jetAt)
open K1_14_1 (PoleData CRTLift MarkResidues SeedPoly nodeL)
open K1_14_2_2_2_1 (jetDegree seedDegree jetDegree_le seedDegree_le)
open Research6966.NonlinearMarkRows (evaluate)
open Research6969
open scoped Polynomial BigOperators Differential
attribute [local instance] Research6966.GenericPhysicalCentre.physical Research6966.GenericPhysicalCentre.seeds

private theorem eqDX_natDegree_le (E : Equation) : (eqDX E).natDegree ≤ E.natDegree := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr; intro k hk
  rw [eqDX_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt hk, map_zero]

private theorem eqDX_seedDegree_le (E : Equation) (s : ℕ)
    (hE : ∀ k, (E.coeff k).totalDegree ≤ s) (k : ℕ) :
    ((eqDX E).coeff k).totalDegree ≤ s := by
  rw [eqDX_coeff]; apply Finset.sup_le; intro m hm
  have hmem : m ∈ (E.coeff k).support := by
    by_contra hnot
    exact MvPolynomial.mem_support_iff.mp hm (by
      rw [Research6966.GenericPhysicalCentre.deriv_coeff, MvPolynomial.notMem_support_iff.mp hnot, map_zero])
  exact (MvPolynomial.le_totalDegree hmem).trans (hE k)

private theorem deriv_seedDegree_le (E : Equation) (s : ℕ)
    (hE : ∀ k, (E.coeff k).totalDegree ≤ s) (k : ℕ) :
    (E.derivative.coeff k).totalDegree ≤ s := by
  rw [Polynomial.coeff_derivative]; apply Finset.sup_le; intro m hm
  have hmem : m ∈ (E.coeff (k + 1)).support := by
    by_contra hnot
    exact MvPolynomial.mem_support_iff.mp hm (by
      rw [show ((k : Seeds) + 1) = MvPolynomial.C ((k : FX) + 1) from by simp,
        mul_comm, MvPolynomial.coeff_C_mul, MvPolynomial.notMem_support_iff.mp hnot, mul_zero])
  exact (MvPolynomial.le_totalDegree hmem).trans (hE (k + 1))

private theorem room_total_cap {u:ℕ} {Q:Equation} (caps:∀ i,(Q.coeff i).totalDegree≤u) :
    cap (fun _=>1) u Q := by
  intro i
  apply MvPolynomial.mem_restrictWeightAtMost.mpr
  intro m hm
  have d: m.degree≤u := (MvPolynomial.le_totalDegree hm).trans (caps i)
  simpa [Finsupp.weight_apply,Finsupp.degree_apply,Finsupp.sum] using d

/- The projection to the slope graph satisfies
   (2A)^J H' = H modulo the slope equation.  This identity works over
   the polynomial ring and does not require cancelling A in a quotient. -/

private def planeHom : Equation →+* Word FX :=
  ((MvPolynomial.optionEquivLeft FX Base).symm.toRingEquiv.toRingHom.comp
    Polynomial.C).comp (MvPolynomial.optionEquivLeft FX (Fin 2)).symm.toRingEquiv.toRingHom

private def slopeK (G : Jet) : Word FX :=
  -(planeHom (eqDX (G.coeff 0)) +
    zz FX * (planeHom (G.coeff 0).derivative + planeHom (eqDX (G.coeff 1))) +
    (zz FX)^2 * planeHom (G.coeff 1).derivative)

private def slopeClear (G : Jet) (J : ℕ) (P : Jet2) : Word FX :=
  ∑ e ∈ P.support,
    planeHom (Polynomial.C (P.coeff e) * Polynomial.X ^ e 0) *
      (2 * planeHom (G.coeff 1)) ^ (J/2 - e 2) * zz FX ^ e 1 * slopeK G ^ e 2

private theorem slopeClear_factor (G : Jet) (J : ℕ) (P : Jet2)
    (ho : ∀ e ∈ P.support, jetOrder2 e ≤ J) :
    cylinder (G.coeff 1) (-G.coeff 0) ∣
      plane (clearedSubstGen G (J+J/2) P) -
        (2 * plane (G.coeff 1))^J * slopeClear G J P := by
  let M := cylinder (G.coeff 1) (-G.coeff 0)
  let π := Ideal.Quotient.mk (Ideal.span {M})
  let f := π.comp planeHom
  have hM : π M = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  change π (planeHom (G.coeff 1) * zz FX - planeHom (-G.coeff 0)) = 0 at hM
  rw [map_sub, map_mul, map_neg, map_neg] at hM
  have law : f (G.coeff 0) = -(f (G.coeff 1) * π (zz FX)) := by
    have e := sub_eq_zero.mp hM
    exact (neg_eq_iff_eq_neg.mp e.symm)
  have hZ : f (-2 * G.coeff 0) = 2 * f (G.coeff 1) * π (zz FX) := by
    rw [map_mul, map_neg, map_ofNat, law]
    ring
  have hK : f (4 * P2 G) = (2 * f (G.coeff 1))^2 * π (slopeK G) := by
    simp only [P2, slopeK, map_add, map_mul, map_sub, map_neg, map_pow, map_ofNat, law]
    simp only [f, RingHom.comp_apply]
    ring
  apply Ideal.mem_span_singleton.mp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change π (planeHom (clearedSubstGen G (J+J/2) P) -
    (2 * planeHom (G.coeff 1))^J * slopeClear G J P) = 0
  rw [map_sub, sub_eq_zero, map_mul, map_pow, map_mul, map_ofNat]
  change f (clearedSubstGen G (J+J/2) P) =
    (2 * f (G.coeff 1))^J * π (slopeClear G J P)
  rw [clearedSubstGen, slopeClear, map_sum, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  have hj := ho e he
  unfold jetOrder2 at hj
  have hA : f (2 * G.coeff 1) = 2 * f (G.coeff 1) := by rw [map_mul, map_ofNat]
  rw [map_mul f, map_mul f, map_mul f, map_pow f, map_pow f, map_pow f,
    hA, hZ, hK, map_mul π, map_mul π, map_mul π, map_pow π, map_pow π, map_pow π,
    map_mul π, map_ofNat π 2]
  let a := 2 * f (G.coeff 1)
  let q := Polynomial.C (P.coeff e) * Polynomial.X ^ e 0
  change f q * a ^ (J+J/2-e 1-3*e 2) * (a * π (zz FX))^e 1 *
        (a^2 * π (slopeK G))^e 2 =
    a^J * (f q * a^(J/2-e 2) * π (zz FX)^e 1 * π (slopeK G)^e 2)
  rw [mul_pow a _ (e 1), mul_pow (a^2) _ (e 2), ←pow_mul]
  have hpow : a ^ (J+J/2-e 1-3*e 2) * a ^ e 1 * a ^ (2*e 2) =
      a ^ J * a ^ (J/2-e 2) := by
    rw [←pow_add, ←pow_add, ←pow_add]
    congr 1
    omega
  calc
    _ = f q * (a ^ (J+J/2-e 1-3*e 2) * a ^ e 1 * a ^ (2*e 2)) *
      π (zz FX)^e 1 * π (slopeK G)^e 2 := by ring
    _ = _ := by rw [hpow]; ring

private theorem slope_grow {z y u z' y' u' : ℕ} {P : Word FX} (h : P ∈ box FX z y u)
    (hz : z ≤ z') (hy : y ≤ y') (hu : u ≤ u') : P ∈ box FX z' y' u' := by
  obtain ⟨e,f,g⟩ := mem_box.mp h
  exact mem_box.mpr ⟨e.trans hz,f.trans hy,g.trans hu⟩

private theorem slope_pow {z y u : ℕ} {P : Word FX} (h : P ∈ box FX z y u) (n : ℕ) :
    P^n ∈ box FX (n*z) (n*y) (n*u) := by
  induction n with
  | zero =>
    rw [pow_zero, mem_box]
    have d (w : Coord → ℕ) : MvPolynomial.weightedTotalDegree w (1 : Word FX) = 0 := by
      simpa only [map_one] using MvPolynomial.weightedTotalDegree_C w (1 : FX)
    simp only [d, Nat.zero_mul, le_refl, and_self]
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul, Nat.succ_mul, Nat.succ_mul]
    exact box_mul ih h

private theorem slope_z : zz FX ∈ box FX 1 1 0 := by
  rw [mem_box]
  exact ⟨mem_bag.mp (MvPolynomial.X_mem_restrictWeightAtMost _ _ (le_refl _)),
    mem_bag.mp (MvPolynomial.X_mem_restrictWeightAtMost _ _ (le_refl _)),
    mem_bag.mp (MvPolynomial.X_mem_restrictWeightAtMost _ _ (le_refl _))⟩

private theorem slope_plane {H : Equation} {k u : ℕ} (h : H.natDegree ≤ k)
    (s : ∀ i, (H.coeff i).totalDegree ≤ u) : planeHom H ∈ box FX 0 k u :=
  plane_cap h (room_total_cap s)

theorem slopeClear_shape {G : Jet} {a B J U s : ℕ} {P : Jet2}
    (ha : 2 ≤ a) (hjet : jetDegree G ≤ a) (hseed : seedDegree G ≤ s)
    (hB : ∀ e ∈ P.support, grade2 e ≤ B)
    (hJ : ∀ e ∈ P.support, jetOrder2 e ≤ J)
    (hU : ∀ e ∈ P.support, (P.coeff e).totalDegree ≤ U) :
    slopeShape (G.coeff 1) (-G.coeff 0) (clearedSubstGen G (J+J/2) P)
      J (B+J/2*(a-1)) (U+J/2*s) := by
  refine ⟨slopeClear G J P,?_,slopeClear_factor G J P hJ⟩
  have hs := (seedDegree_le G s).mp hseed
  have hj := (jetDegree_le G a).mp hjet
  have hG0 : (G.coeff 0).natDegree ≤ a :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => by
      by_contra hne; have := hj 0 k hne; omega
  have hG1 : (G.coeff 1).natDegree ≤ a - 1 :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => by
      by_contra hne; have := hj 1 k hne; omega
  have hG0' : (G.coeff 0).derivative.natDegree ≤ a - 1 :=
    (Polynomial.natDegree_derivative_le _).trans (by omega)
  have hG1' : (G.coeff 1).derivative.natDegree ≤ a - 2 :=
    (Polynomial.natDegree_derivative_le _).trans (by omega)
  have hdG0 : (eqDX (G.coeff 0)).natDegree ≤ a := (eqDX_natDegree_le _).trans hG0
  have hdG1 : (eqDX (G.coeff 1)).natDegree ≤ a - 1 := (eqDX_natDegree_le _).trans hG1
  have hK : slopeK G ∈ box FX 2 a s := by
    apply Submodule.neg_mem
    apply Submodule.add_mem
    · apply Submodule.add_mem
      · exact slope_grow (slope_plane hdG0 (eqDX_seedDegree_le _ _ (hs 0))) (by decide) le_rfl le_rfl
      · have d : planeHom (G.coeff 0).derivative + planeHom (eqDX (G.coeff 1)) ∈
            box FX 0 (a-1) s :=
          Submodule.add_mem _ (slope_plane hG0' (deriv_seedDegree_le _ _ (hs 0)))
            (slope_plane hdG1 (eqDX_seedDegree_le _ _ (hs 1)))
        exact slope_grow (box_mul slope_z d) (by decide) (by omega) (by omega)
    · exact slope_grow (box_mul (slope_pow slope_z 2)
        (slope_plane hG1' (deriv_seedDegree_le _ _ (hs 1)))) (by decide) (by omega) (by omega)
  have hA : 2 * planeHom (G.coeff 1) ∈ box FX 0 (a-1) s := by
    rw [two_mul]
    exact Submodule.add_mem _ (slope_plane hG1 (hs 1)) (slope_plane hG1 (hs 1))
  unfold slopeClear
  apply Submodule.sum_mem
  intro e he
  have hq : planeHom (Polynomial.C (P.coeff e) * Polynomial.X ^ e 0) ∈ box FX 0 (e 0) U := by
    apply slope_plane
    · simpa using (Polynomial.natDegree_C_mul_X_pow_le (P.coeff e) (e 0))
    · intro k
      rw [Polynomial.coeff_C_mul_X_pow]
      split_ifs <;> simp [hU e he]
  have hqB := hB e he
  have hqJ := hJ e he
  unfold grade2 at hqB
  unfold jetOrder2 at hqJ
  have hcut (x : ℕ) : (J/2-e 2)*x + e 2*x = J/2*x := by
    rw [←Nat.add_mul, Nat.sub_add_cancel (by omega : e 2 ≤ J/2)]
  have hjoint : e 2*a = e 2*(a-1) + e 2 := by
    nth_rw 1 [←Nat.sub_add_cancel (by omega : 1 ≤ a)]
    rw [Nat.mul_add, Nat.mul_one]
  have hv := hcut s
  have hg := hcut (a-1)
  refine slope_grow (box_mul (box_mul (box_mul hq (slope_pow hA (J/2-e 2)))
    (slope_pow slope_z (e 1))) (slope_pow hK (e 2))) ?_ ?_ ?_ <;>
    simp only [Nat.mul_zero, Nat.mul_one] <;> omega

end
end Research6969.Jet88
