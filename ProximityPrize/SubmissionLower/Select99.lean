import ProximityPrize.SubmissionLower.Case99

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
variable {Γ: Finset K} {s:K → Polynomial K} {w:I→K}
structure Chosen99 (w:I→K) (P:PoleData Γ s) (L:ResidueChart P) (F:GenericRow) (i:ℕ) where
  G : GenericRow
  D : Packet F G
  forced:∀ f∈D.moving, Forced99 (main99 i) (w:=w) (L:=L) f
  retains:∀ f,Forced99 (main99 i) (w:=w) (L:=L) f → f∣G
  hf:Sized99 (main99 i) false (factorProduct D.fixed)
  hm:Sized99 (main99 i) true (factorProduct D.moving)
  hOrders:∀γ∈Γ,OrderAtHeight80 2403 F (inclConst (P.z γ)) (trajectory (extend (s γ))) 3187141 ∧
        OrderAtHeight80 2403 G (inclConst (P.z γ)) (trajectory (extend (s γ))) (rhs99 i)

theorem choices99 (hw:Agree99 w Γ s) (P:PoleData Γ s) (L:ResidueChart P)
    (hh:P.H.natDegree ≤ 2403) :
    ∃ F:GenericRow,∀ i:ℕ,Nonempty (Chosen99 w P L F i) := by
  obtain ⟨f,ind,memb⟩:=firstLayer2415 w P L hh
  let j:Fin 1:=0
  have src:=memb j
  refine ⟨toGeneric (f j),fun i => ?_⟩
  have right:=mainRank99 w P L hh i
  obtain ⟨G,hG,choose,⟨D⟩⟩:=select99 (main99 i) w Γ s P L (f j) (ind.ne_zero j)
    ⟨src.1.1,src.2⟩ right
  have hm (x:GenericRow) (hx:x∈D.moving):=choose x (D.moving_kind x hx).1
    (D.movBoth x hx).1 (D.movBoth x hx).2
  have hf (x:GenericRow) (hx:x∈D.fixed):=choose x (D.fixed_kind x hx).1
    (D.fixBoth x hx).1 (D.fixBoth x hx).2
  refine ⟨⟨toGeneric G,D,hm,fun _ h => h _ hG,
    measure99 (main99 i) right false D.fixed D.fix hf,
    measure99 (main99 i) right true D.moving D.mov hm,?_⟩⟩
  intro γ hγ
  refine ⟨source_order_80L hw P L src.1 hγ hh (by decide),?_⟩
  have hcut:cut99 i + rhs99 i ≤ 5160*179497 := by
    unfold cut99 rhs99 Koala6994.BankTaxChecks2403.cut99_2403 Koala6994.BankTaxChecks2403.rhs99_2403
    split_ifs <;> decide
  exact filtered_order_80L hw P L hh hcut G hG hγ

theorem plain_case99 {P:PoleData Γ s} {L:ResidueChart P} {F:GenericRow}
    (pack:Chosen99 w P L F 0) (low:∀ f∈pack.D.moving,f.degreeOf (some 2)=0) :
    Joined99 Γ s := by
  obtain ⟨hb,hj,hu⟩:=plain99 pack.hm
  obtain ⟨eb,ej,eu⟩:=sums99 pack.D.moving (fun f h => (pack.D.moving_kind f h).1.ne_zero)
  rw [eb] at hb
  rw [ej] at hj
  rw [eu] at hu
  refine conclude99 P (i:=0) (by decide) pack.D pack.D.moving (Finset.Subset.refl _) (by omega) low pack.hf
    ?_ ?_ 1 one_ne_zero ?_ ?_ (fun _ _ _ a b => False.elim (b a)) pack.hOrders
  · exact Nat.add_le_add_left (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hb) hu) (fixedB99 0) |>.trans (by decide)
  · exact Nat.add_le_add_left (Nat.mul_le_mul (Nat.add_le_add_right
      (Nat.mul_le_mul_left 2 hj) 1) hu) (fixedJ99 0) |>.trans (by decide)
  · simp [largeMax99]
  · simp [lowerIndex_eq_weighted,largeIdx99]
    rw [← MvPolynomial.C_1,MvPolynomial.weightedTotalDegree_C]

end Koala6980.Height2415
end

