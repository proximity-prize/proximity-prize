import ProximityPrize.SubmissionLower.Shadow87
import ProximityPrize.SubmissionLower.Link09Pole

/-! Elimination of the common moving divisors, allowing a single order-two
factor of degree one at the stronger contact threshold. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala6987
open K1_13 K1_13_4
open scoped Polynomial BigOperators

open Low6969Fat (CommonPair)
open K1_13_4_5 (lowerIndex_eq_weighted)
open P3_6_4 (moving_lower total_prod index_prod eval_prod_factor_ne_zero)
def StrongHead (g:Four) : Prop := Irreducible g ∧ 7 ≤ g.totalDegree ∧
  g.totalDegree ≤ 52 ∧ g.weightedTotalDegree Fin.val ≤ 12 ∧ 0 < g.degreeOf 3

theorem cover87 {F G:GenericRow} {allow:Bool} (D:Low6969Fat.CommonPair F G allow)
    (g:Four) (ok:allow=true → StrongHead g) :
    ∃ R:Lower, R ≠ 0 ∧ R.totalDegree ≤ 272 ∧ lowerIndex R ≤ 87 ∧
      ∀ (z:Geom) (S:Polynomial Geom), Read g S → MvPolynomial.eval (trajectory S) R ≠ 0 →
        ∀ f ∈ D.moving, MvPolynomial.eval (atPoint (inclConst z) (trajectory S)) f ≠ 0 := by
  classical
  have mov_ne (f:GenericRow) (hf:f ∈ D.moving):f ≠ 0:= (D.moving_kind f hf).1.ne_zero
  have mov_total: (∑ f ∈ D.moving,jetTotal f) ≤ 7:=by
    simpa only [jetTotal,MvPolynomial.weightedTotalDegree_prod _ _ _ mov_ne] using D.moving_total
  have mov_index: (∑ f ∈ D.moving,jetIndex f) ≤ 2:=by
    simpa only [jetIndex,MvPolynomial.weightedTotalDegree_prod _ _ _ mov_ne] using D.moving_index
  have mov_seed: (∑ f ∈ D.moving,seedDegree f) ≤ 45:=by
    simpa only [seedDegree,MvPolynomial.degreeOf_prod_eq _ _ mov_ne] using D.moving_seed
  let combinedSeed := seedDegree (∏ f ∈ D.moving, f)
  have seed_eq : (∑ f ∈ D.moving, seedDegree f) = combinedSeed := by
    simp only [combinedSeed,seedDegree,MvPolynomial.degreeOf_prod_eq _ _ mov_ne]
  have seed_le (f:GenericRow) (hf:f ∈ D.moving):seedDegree f ≤ combinedSeed:=
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hf).trans_eq seed_eq

  by_cases hlow : ∀ f ∈ D.moving, f.degreeOf (some 2) = 0
  swap
  · obtain ⟨perm,ht,hs⟩ := D.moving_cases.resolve_left hlow
    push Not at hlow
    obtain ⟨f,hf,hn⟩ := hlow
    have hc : D.moving.card ≤ 1 := by
      calc D.moving.card = ∑ _ ∈ D.moving, (1:ℕ) := by simp
           _ ≤ ∑ i ∈ D.moving, jetTotal i := Finset.sum_le_sum (fun i hi => (D.moving_kind i hi).2.1)
           _ = 1 := by simpa only [jetTotal,MvPolynomial.weightedTotalDegree_prod _ _ _ mov_ne] using ht
    have hsingle : D.moving = {f} := by
      exact Finset.eq_singleton_iff_unique_mem.mpr ⟨hf,fun i hi => Finset.card_le_one.mp hc i hi f hf⟩
    rw [hsingle,Finset.prod_singleton] at ht hs
    rw [hsingle,Finset.sum_singleton] at mov_index
    obtain ⟨gi,gl,gb,gj,gt⟩ := ok perm
    obtain ⟨q,hq,qb,qj,hit⟩ := shadow g gi gl gb gj gt f (D.moving_kind f hf).1
      (Nat.pos_of_ne_zero hn) ht mov_index (D.moving_kind f hf).2.2 hs
    refine ⟨q,hq,qb.trans (by decide),?_,?_⟩
    · rw [lowerIndex_eq_weighted];exact qj.trans (by decide)
    intro z S hS hq f' hf' hff
    have eq := Finset.card_le_one.mp hc f' hf' f hf
    subst f'
    exact hq (hit z S hS hff)
  have exists_moving (f:GenericRow) (hf:f ∈ D.moving):=
    moving_lower f (D.moving_kind f hf).1 (D.moving_kind f hf).2.1
      ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) hf).trans (mov_total.trans (by decide)))
      (D.moving_kind f hf).2.2 (hlow f hf)
  choose! r rn rt ri re using exists_moving

  let R:Lower:= ∏ f ∈ D.moving,r f
  have Rn:R ≠ 0:=Finset.prod_ne_zero_iff.mpr rn
  have Rt:R.totalDegree ≤ 272:=by
    change (∏ f ∈ D.moving,r f).totalDegree ≤ 272
    rw [total_prod _ _ rn]
    calc _ ≤ ∑ f ∈ D.moving,(2 * combinedSeed) * jetTotal f:=
          Finset.sum_le_sum fun f hf => (rt f hf).trans
            (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (seed_le f hf)))
      _ = 2 * (jetTotal (∏ f ∈ D.moving, f) * combinedSeed) := by
            rw [← Finset.mul_sum]
            simp only [jetTotal,MvPolynomial.weightedTotalDegree_prod _ _ _ mov_ne]
            ring
      _ ≤ _ := Nat.mul_le_mul_left 2 D.moving_total_seed
  have Ri:lowerIndex R ≤ 87:=by
    change lowerIndex (∏ f ∈ D.moving,r f) ≤ 87
    rw [index_prod _ _ rn]
    calc _ ≤ ∑ f ∈ D.moving,((2 * combinedSeed) * jetIndex f + seedDegree f):=by
          apply Finset.sum_le_sum; intro f hf
          refine (ri f hf).trans ?_
          rw [Nat.add_mul,one_mul,Nat.mul_right_comm 2]
          exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (seed_le f hf))) _
      _ = (2 * jetIndex (∏ f ∈ D.moving,f) + 1) * combinedSeed := by
          rw [Finset.sum_add_distrib,← Finset.mul_sum,seed_eq]
          simp only [jetIndex,MvPolynomial.weightedTotalDegree_prod _ _ _ mov_ne]
          ring
      _ ≤ _ := D.moving_index_seed

  refine ⟨R,Rn,Rt,Ri,?_⟩
  intro z S _ hr f hf he
  exact (eval_prod_factor_ne_zero hr hf) (re f hf z S he)

end Koala6987
end
