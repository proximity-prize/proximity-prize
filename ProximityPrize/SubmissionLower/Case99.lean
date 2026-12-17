import ProximityPrize.SubmissionLower.Cover99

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
variable {Γ: Finset K} {s:K → Polynomial K}
theorem conclude99 (P:PoleData Γ s) {i:ℕ} (hi:i≤5) {F G:GenericRow}
    (D:Packet F G) (A:Finset GenericRow)
    (sub:A⊆D.moving) (lim:bSum99 A≤17) (hlow:∀f∈A,f.degreeOf (some 2)=0)
    (hf:Sized99 (main99 i) false (factorProduct D.fixed))
    (tb:fixedB99 i+2*bSum99 A*uSum99 A≤smallMax97 i)
    (tj:fixedJ99 i+(2*jSum99 A+1)*uSum99 A≤smallIdx97 i)
    (V:Lower) (vn:V≠0) (vt:181577865+V.totalDegree≤largeMax99 i)
    (vi:59558500+lowerIndex V≤largeIdx99 i)
    (useV:∀ γ∈Γ,∀ f∈D.moving, f∉A →
      MvPolynomial.eval (atPoint (inclConst (P.z γ)) (trajectory (extend (s γ)))) f = 0 →
      V ∈ RingHom.ker (MvPolynomial.eval (trajectory (extend (s γ)))) ^ K99 i)
    (hOrders:∀γ∈Γ,OrderAtHeight80 2403 F (inclConst (P.z γ)) (trajectory (extend (s γ))) 3187141 ∧
        OrderAtHeight80 2403 G (inclConst (P.z γ)) (trajectory (extend (s γ))) (rhs99 i)) :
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
  have ho:OrderAtHeight80 2403 D.left a y 3187141 ∧ OrderAtHeight80 2403 D.right a y (rhs99 i):=by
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
    (line_order80 2403 (pad D.left J.a) a y v _ (order80_pad J.a ho.1))
    (line_order80 2403 (pad D.right J.b) a y v _ (order80_pad J.b ho.2))

end Koala6980.Height2415
end

