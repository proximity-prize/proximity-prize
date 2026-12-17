import ProximityPrize.SubmissionLower.Extras99

section MergedCover99
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 20000
noncomputable section
namespace Koala6980.Height2415
open Polynomial Finset
open K1 K1_13 K1_13_4_3 K1_13_4_5 Low6969Fat
open K1_13_4 hiding firstOrder secondOrder firstCut secondCut mixedWeight MixedOrder PairOrders CommonPair
open P0_9_4 (line eval_line coeff_contact order_of_locator_lines translate_map)
open P3_6_4 (moving_lower total_prod index_prod eval_prod_factor_ne_zero resultant_taylor_formal)
open Koala6971.HeightContact (seed_motion filteredRows)
open Koala6971.HeightFactors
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


end MergedCover99

section MergedCase99
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 20000
noncomputable section
namespace Koala6980.Height2415
open Polynomial Finset
open K1 K1_13 K1_13_4_3 K1_13_4_5 Low6969Fat
open K1_13_4 hiding firstOrder secondOrder firstCut secondCut mixedWeight MixedOrder PairOrders CommonPair
open P0_9_4 (line eval_line coeff_contact order_of_locator_lines translate_map)
open P3_6_4 (moving_lower total_prod index_prod eval_prod_factor_ne_zero resultant_taylor_formal)
open Koala6971.HeightContact (seed_motion filteredRows)
open Koala6971.HeightFactors
open Koala6979.Finish14
open FrobeniusLocator ProximityPrize.Benchmark
open scoped BigOperators

open K1_13_4_4 (factorProduct)
variable {Γ: Finset K} {s:K → Polynomial K}
theorem conclude99 (P:PoleData Γ s) {i:ℕ} (hi:i≤5) {F G:GenericRow}
    (D:Packet F G) (A:Finset GenericRow)
    (sub:A⊆D.moving) (lim:bSum99 A≤17) (hlow:∀f∈A,f.degreeOf (some 2)=0)
    (hf:Sized99 (main99 i) false (factorProduct D.fixed))
    (tb:fixedB99 i+2*bSum99 A*uSum99 A≤smallMax97 i)
    (tj:fixedJ99 i+(2*jSum99 A+1)*uSum99 A≤smallIdx97 i)
    (V:Lower) (vn:V≠0) (vt:176132545+V.totalDegree≤largeMax99 i)
    (vi:59558500+lowerIndex V≤largeIdx99 i)
    (useV:∀ γ∈Γ,∀ f∈D.moving, f∉A →
      MvPolynomial.eval (atPoint (inclConst (P.z γ)) (trajectory (extend (s γ)))) f = 0 →
      V ∈ RingHom.ker (MvPolynomial.eval (trajectory (extend (s γ)))) ^ K99 i)
    (hOrders:∀γ∈Γ,OrderAtHeight80 2400 F (inclConst (P.z γ)) (trajectory (extend (s γ))) 3135292 ∧
        OrderAtHeight80 2400 G (inclConst (P.z γ)) (trajectory (extend (s γ))) (rhs99 i)) :
    Joined99 Γ s := by
  classical
  obtain ⟨Q,hQ,qt,qi,avoid⟩:=cover99 D A sub lim hlow hi hf tb tj
  obtain ⟨J⟩:=padded27 D.left_ne D.right_ne D.proper D.left_caps D.right_caps
  let R:=seedResultant27 (pad D.left J.a) (pad D.right J.b)
  have hn:R≠0:=J.nonzero
  refine ⟨i,seedBook Γ P.z D.pure,Q,R*V,fun _ h => (mem_seedBook.mp h).1,
    (count_seed_roots Γ P.z P.injective D.pure D.pure_ne).trans D.pure_degree,
    hQ,mul_ne_zero hn vn,qt,?_,?_,?_,?_⟩
  · rwa [← lowerIndex_eq_weighted]
  · exact (MvPolynomial.totalDegree_mul _ _).trans ((Nat.add_le_add_right J.total _).trans vt)
  · rw [MvPolynomial.weightedTotalDegree_mul _ _ _ hn vn,← lowerIndex_eq_weighted,← lowerIndex_eq_weighted]
    exact (Nat.add_le_add_right J.index _).trans vi
  intro γ hγ hnot
  let S:=extend (s γ)
  let a:=inclConst (P.z γ)
  let y:=trajectory S
  by_cases hnq:MvPolynomial.eval y Q=0
  · exact Or.inl hnq
  right
  let I:=RingHom.ker (MvPolynomial.eval y)^K99 i
  change R*V∈I
  by_cases hv:V∈I
  · exact I.mul_mem_left R hv
  obtain ⟨hfixed,hsmall⟩:=avoid (P.z γ) S hnq
  have hmoving (f:GenericRow) (h:f ∈ D.moving):MvPolynomial.eval (atPoint a y) f ≠ 0:=by
    by_cases hA:f∈A
    · exact hsmall f hA
    exact fun he => hv (useV γ hγ f h hA he)
  have hp:D.pure.eval a ≠ 0:=fun he => hnot (mem_seedBook.mpr ⟨hγ,he⟩)
  let C₀:=pureSeed D.pure * (∏ f ∈ D.fixed,f ^ D.exponent f) * (∏ f ∈ D.moving,f ^ D.exponent f)
  have hC:MvPolynomial.eval (atPoint a y) C₀ ≠ 0:=by
    simp only [C₀,map_mul,map_prod,map_pow,pure_eval]
    exact mul_ne_zero (mul_ne_zero hp (Finset.prod_ne_zero_iff.mpr
      fun f hf => pow_ne_zero _ (hfixed f hf))) (Finset.prod_ne_zero_iff.mpr
      fun f hf => pow_ne_zero _ (hmoving f hf))
  have ho:OrderAtHeight80 2400 D.left a y 3135292 ∧ OrderAtHeight80 2400 D.right a y (rhs99 i):=by
    refine ⟨mixedOrder80_cancel (by decide) C₀ D.left a y _ hC ?_,
      mixedOrder80_cancel (by decide) C₀ D.right a y _ hC ?_⟩
    · simpa only [C₀,← D.left_eq] using (hOrders γ hγ).1
    · simpa only [C₀,← D.right_eq] using (hOrders γ hγ).2
  apply I.mul_mem_right V
  change R∈RingHom.ker (MvPolynomial.eval y)^K99 i
  apply lower_order_mem
  apply order_of_rays80
  intro v
  have hline :
      resultant ((asSeedPoly (pad D.left J.a)).map ((ray80 v).comp (K1_13_4.translate y)))
        ((asSeedPoly (pad D.right J.b)).map ((ray80 v).comp (K1_13_4.translate y)))
        10690 15205 =
      ray80 v (K1_13_4.translate y R):=by
    unfold R seedResultant27
    rw [resultant_map_map,RingHom.comp_apply]
  rw [← hline,← resultant_taylor_formal _ _ (C a)
    (natDegree_map_le.trans J.degree_left.le) (natDegree_map_le.trans J.degree_right.le)]
  exact ray99 i hi _ _
    (line_order80 2400 (pad D.left J.a) a y v _ (order80_pad J.a ho.1))
    (line_order80 2400 (pad D.right J.b) a y v _ (order80_pad J.b ho.2))

end Koala6980.Height2415
end


end MergedCase99
