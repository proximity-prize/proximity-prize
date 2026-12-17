import ProximityPrize.SubmissionLower.Extras99

/-!
Adapted from `gunjoh001`'s Apache-2.0 submission `c11d6c77-7fbc-45c1-8195-5d4181863d49`
(commit `bddd19ea54ab6e7bc3d43ce37fd911525cefce78`, GPT-6) for 69.93 (`A = 179,506`,
`H = 34,203`, `h ≤ 2411`, `g = 48437`).
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 20000
noncomputable section
namespace Koala6980.Height2415
open Polynomial Finset
open K1 K1_13 K1_13_4_3 K1_13_4_5 Low6993Fat
open K1_13_4 hiding firstOrder secondOrder firstCut secondCut mixedWeight MixedOrder PairOrders CommonPair
open P0_9_4 (line eval_line coeff_contact order_of_locator_lines translate_map)
open P3_6_4 (moving_lower total_prod index_prod eval_prod_factor_ne_zero resultant_taylor_formal)
open Koala6993.HeightContact (seed_motion filteredRows)
open Koala6993.HeightFactors
open Koala6979.Finish14
open FrobeniusLocator ProximityPrize.Benchmark
open scoped BigOperators

open K1_13_4_4 (factorProduct)
abbrev bSum99 (A:Finset GenericRow) := ∑ f∈A,jetTotal f
abbrev jSum99 (A:Finset GenericRow) := ∑ f∈A,jetIndex f
abbrev uSum99 (A:Finset GenericRow) := ∑ f∈A,seedDegree f

theorem sums99 (A:Finset GenericRow) (h:∀f∈A,f≠0) :
    jetTotal (factorProduct A)=bSum99 A ∧ jetIndex (factorProduct A)=jSum99 A ∧
    seedDegree (factorProduct A)=uSum99 A := by
  simp only [factorProduct,jetTotal,jetIndex,bSum99,jSum99,uSum99,seedDegree,
    MvPolynomial.weightedTotalDegree_prod _ _ _ h, MvPolynomial.degreeOf_prod_eq _ _ h,
    and_self]

theorem simple99 {F G:GenericRow} (D:Packet F G) (A:Finset GenericRow)
    (sub:A⊆D.moving) (lim:bSum99 A≤17) (hlow:∀f∈A,f.degreeOf (some 2)=0) :
    ∃ R:Lower,R≠0 ∧ R.totalDegree ≤ 2*bSum99 A*uSum99 A ∧
      lowerIndex R ≤ (2*jSum99 A+1)*uSum99 A ∧
      ∀ (z:Geom) (S:Polynomial Geom),MvPolynomial.eval (trajectory S) R ≠ 0 →
      ∀ f∈A,MvPolynomial.eval (atPoint (inclConst z) (trajectory S)) f ≠ 0 := by
  classical
  have seed_le (f:GenericRow) (hf:f ∈ A):seedDegree f ≤ uSum99 A:=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) hf
  have exists_moving (f:GenericRow) (hf:f ∈ A):=
    moving_lower f (D.moving_kind f (sub hf)).1 (D.moving_kind f (sub hf)).2.1
      ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) hf).trans lim)
      (D.moving_kind f (sub hf)).2.2 (hlow f hf)
  choose! r rn rt ri re using exists_moving
  let R:Lower:= ∏ f ∈ A,r f
  refine ⟨R,Finset.prod_ne_zero_iff.mpr rn,?_,?_,?_⟩
  · unfold R
    rw [total_prod _ _ rn]
    calc _ ≤ ∑ f ∈ A,(2*uSum99 A) * jetTotal f:=
          Finset.sum_le_sum fun f hf => (rt f hf).trans
            (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (seed_le f hf)))
      _ = _ := by rw [← Finset.mul_sum];unfold bSum99;ring
  · unfold R
    rw [index_prod _ _ rn]
    calc _ ≤ ∑ f ∈ A,((2*uSum99 A) * jetIndex f + seedDegree f):=by
          apply Finset.sum_le_sum; intro f hf
          refine (ri f hf).trans ?_
          rw [Nat.add_mul,one_mul,Nat.mul_right_comm 2]
          exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (seed_le f hf))) _
      _ = _ := by rw [Finset.sum_add_distrib,← Finset.mul_sum];unfold jSum99 uSum99;ring
  · intro z S hr f hf he
    exact (eval_prod_factor_ne_zero hr hf) (re f hf z S he)

theorem cover99 {F G:GenericRow} (D:Packet F G) (A:Finset GenericRow)
    (sub:A⊆D.moving) (lim:bSum99 A≤17) (hlow:∀f∈A,f.degreeOf (some 2)=0)
    {i:ℕ} (hi:i≤5) (hf:Sized99 (main99 i) false (factorProduct D.fixed))
    (tb:fixedB99 i+2*bSum99 A*uSum99 A≤smallMax97 i)
    (tj:fixedJ99 i+(2*jSum99 A+1)*uSum99 A≤smallIdx97 i) :
    ∃ Q:Lower,Q≠0 ∧ Q.totalDegree≤smallMax97 i ∧ lowerIndex Q≤smallIdx97 i ∧
      ∀ (z:Geom) (S:Polynomial Geom),MvPolynomial.eval (trajectory S) Q ≠ 0 →
      (∀ f∈D.fixed,MvPolynomial.eval (atPoint (inclConst z) (trajectory S)) f ≠ 0) ∧
      (∀ f∈A,MvPolynomial.eval (atPoint (inclConst z) (trajectory S)) f ≠ 0) := by
  classical
  have fix_ne (f:GenericRow) (hf:f ∈ D.fixed):f ≠ 0:= (D.fixed_kind f hf).1.ne_zero
  choose! q qn qt qi qe using (fun f hf => fixed_lower f (fix_ne f hf) (D.fixed_kind f hf).2.2)
  obtain ⟨R,Rn,Rt,Ri,avoid⟩ := simple99 D A sub lim hlow
  obtain ⟨fb,fj⟩:=sizes99 hi hf
  obtain ⟨bt,jt,_⟩:=sums99 _ fix_ne
  let P:Lower:= ∏ f ∈ D.fixed,q f
  have Pn:P ≠ 0:=Finset.prod_ne_zero_iff.mpr qn
  have Pt:P.totalDegree ≤ fixedB99 i:=by
    unfold P
    rw [total_prod _ _ qn]
    exact (Finset.sum_congr rfl qt).trans_le (bt.ge.trans fb)
  have Pi:lowerIndex P ≤ fixedJ99 i:=by
    unfold P
    rw [index_prod _ _ qn]
    exact (Finset.sum_congr rfl qi).trans_le (jt.ge.trans fj)
  refine ⟨P*R,mul_ne_zero Pn Rn,?_,?_,?_⟩
  · simp only [← MvPolynomial.weightedTotalDegree_one] at Pt Rt ⊢
    rw [MvPolynomial.weightedTotalDegree_mul _ _ _ Pn Rn]
    exact (Nat.add_le_add Pt Rt).trans tb
  · simp only [lowerIndex_eq_weighted] at Pi Ri ⊢
    rw [MvPolynomial.weightedTotalDegree_mul _ _ _ Pn Rn]
    exact (Nat.add_le_add Pi Ri).trans tj
  · intro z S hn
    rw [map_mul] at hn
    refine ⟨?_,avoid z S (right_ne_zero_of_mul hn)⟩
    intro f hh
    rw [qe f hh]
    exact eval_prod_factor_ne_zero (left_ne_zero_of_mul hn) hh

end Koala6980.Height2415
end

