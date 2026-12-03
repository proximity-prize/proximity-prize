import ProximityPrize.SubmissionLower.Layer6971LayerPairs
import ProximityPrize.SubmissionLower.Layer6971HeightRay
import ProximityPrize.SubmissionLower.Layer6971LayerHull2308
import ProximityPrize.SubmissionLower.Layer6971LayerHull2329
import ProximityPrize.SubmissionLower.Layer6971LayerHull2579
import ProximityPrize.SubmissionLower.Z6969Pack0836

set_option Elab.async false
namespace Koala6971.LayerFamilies
noncomputable section
open K1 K1_13
open K1_13_4 hiding firstOrder secondOrder firstCut secondCut mixedWeight Necessary MixedOrder PairOrders CommonPair
open Low6969Fat (FatEquations seedResultant27 padded27 Messages71)
open HeightContact
open P0_9_4 (clear_denominators)
open P3_6_4 (eval_cleared order_cleared)
open scoped Polynomial BigOperators

private theorem order_pad {cap d : ℕ} {F : GenericRow} {z : GenericX} {y : Fin 3 → GenericX}
    (a : Polynomial Geom) (h : OrderAtHeight cap F z y d) : OrderAtHeight cap (pad F a) z y d := by
  classical
  intro m hm
  rw [pad, map_mul] at hm
  obtain ⟨u, hu, v, _, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm)
  exact (h u hu).trans (by rw [weightAt_add]; exact Nat.le_add_right _ _)

def Equations {Γ s} (P : PoleData Γ s) (order : ℕ) : Prop :=
  ∃ (book : Finset K) (E : Low6969Fat.FatEquations), book.card ≤ 59600 ∧ ∀ γ ∈ Γ, γ ∉ book →
    atJet E.common (extend (s γ)) = 0 ∨ OrderAt E.residual (extend (s γ)) order

theorem from_pair {Γ s} (P : PoleData Γ s) {cap f g order : ℕ} (positive : 0 < 3 * cap)
    (pair : LayerPairs.HasPair P cap f g) (bound : HeightRay.DeterminantBound cap f g order) :
    Equations P order := by
  obtain ⟨F, G, ⟨D⟩, hOrders⟩ := pair
  obtain ⟨book, Q, hcard, hQ, htQ, hiQ, hcover⟩ :=
    HeightElim.eliminate_commonAt71 positive Γ P.z (fun γ => extend (s γ)) P.injective D hOrders
  obtain ⟨J⟩ := padded27 D.left_ne D.right_ne D.proper D.left_caps D.right_caps
  let R := seedResultant27 (pad D.left J.a) (pad D.right J.b)
  obtain ⟨_, Q', _, suppQ, mapQ⟩ := clear_denominators Q
  obtain ⟨_, R', _, suppR, mapR⟩ := clear_denominators R
  have neQ : Q' ≠ 0 := by
    intro h
    rw [h, MvPolynomial.support_zero, eq_comm, MvPolynomial.support_eq_empty] at suppQ
    exact hQ suppQ
  have neR : R' ≠ 0 := by
    intro h
    rw [h, MvPolynomial.support_zero, eq_comm, MvPolynomial.support_eq_empty] at suppR
    exact J.nonzero suppR
  have totalQ : Q'.totalDegree ≤ 682 := by
    simpa only [MvPolynomial.totalDegree, suppQ] using htQ
  have indexQ : indexDegree Q' ≤ 239 := by
    simpa only [K1_13.indexDegree, lowerIndex, suppQ] using hiQ
  have totalR : R'.totalDegree ≤ 405380800 := by
    have htR : R.totalDegree ≤ 405380800 := J.total
    simpa only [MvPolynomial.totalDegree, suppR] using htR
  have indexR : indexDegree R' ≤ 137080000 := by
    have hiR : lowerIndex R ≤ 137080000 := J.index
    simpa only [K1_13.indexDegree, lowerIndex, suppR] using hiR
  refine ⟨book, ⟨Q', R', neQ, neR, totalQ, indexQ, totalR, indexR⟩, hcard, ?_⟩
  intro γ hγ hb
  rcases hcover γ hγ hb with he | ho
  · exact Or.inl (eval_cleared mapQ _ he)
  · refine Or.inr (order_cleared mapR _ ?_)
    have hres : LowerOrder R (trajectory (extend (s γ))) order :=
      HeightRay.resultant_orderAt20598 bound (pad D.left J.a) (pad D.right J.b) (inclConst (P.z γ)) _
        J.degree_left.le J.degree_right.le ⟨order_pad J.a ho.1, order_pad J.b ho.2⟩
    exact hres

theorem eq2308 {Γ s w} (P : PoleData Γ s) (msgs : Messages71 w Γ s) (hh : P.H.natDegree ≤ 2308) :
    Equations P 27371 := from_pair P (by decide : 0 < 3 * 2308) (LayerPairs.at2308 P msgs hh)
      (fun F G hf hg => LayerHull2308.resultant_order F G hf hg)

theorem eq2329 {Γ s w} (P : PoleData Γ s) (msgs : Messages71 w Γ s) (hh : P.H.natDegree ≤ 2329) :
    Equations P 26650 := from_pair P (by decide : 0 < 3 * 2329) (LayerPairs.at2329 P msgs hh)
      (fun F G hf hg => LayerHull2329.resultant_order F G hf hg)

theorem eq2579 {Γ s w} (P : PoleData Γ s) (msgs : Messages71 w Γ s) (hh : P.H.natDegree ≤ 2579) :
    Equations P 19081 := from_pair P (by decide : 0 < 3 * 2579) (LayerPairs.at2579 P msgs hh)
      (fun F G hf hg => LayerHull2579.resultant_order F G hf hg)

end
end Koala6971.LayerFamilies
