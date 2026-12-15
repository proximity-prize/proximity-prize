import ProximityPrize.SubmissionLower.LowPrices6979

/-! Supplemental single-weight escape stage for the intermediate cases. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Koala6979.Part41
noncomputable section
open MvPolynomial Finset
open K1_13 (Shape InBox)
open Koala6978.Jet4.Subcase2bCore
variable {F ι:Type*} [Field F] (D:Surfaces F ι) {J:Columns}

theorem large_price86 [CharP F K1.p] [Infinite F] [DecidableEq ι] {κ:Type*}
    (hpair:MixedPairs D) (hd:Down J) (hb:BankColumns J) (hcard:J.card = supportSize)
    (hht: ∀ i ∈ D.T,(D.P i).height = 2)
    (hpc: ∀ i (hi:i ∈ D.T),@Koala6977.HigherDetect.PrimeCases F _ (D.P i) (D.prime i hi))
    {m u k:ℕ} (mode:Certified m u k ∧ k < 766)
    (hs: ∃ t,sourceMass - 3*supportSize ≤ prefixMass (ranks D J) t)
    (A:Finset κ) (part:κ → Finset ι) (c:κ → Shape)
    (hcover:D.T = A.biUnion part) (hdis: (A:Set κ).PairwiseDisjoint part)
    (hc: ∀ z ∈ A,CommonChart D (part z) (c z))
    {H:Jets F} (hH:H ≠ 0) (hp:H.totalDegree < K1.p)
    (hlarge: ∀ f:Jets F,Irreducible f → f ∣ H → m ≤ weight f) :
    1920*u * mass D D.T H ≤ ∑ z ∈ A,B_A (c z) (ch (shape4 H)) bank:=by
  by_cases hunit:IsUnit H
  · rw [mass_unit D hunit,mul_zero]
    exact Nat.zero_le _
  have hnum:=mode
  have hl:=losses_of_prime_cases D hd hb hht hpc hnum.2
  obtain ⟨Q,hQ,hcop,hbox,horder⟩:=
    large_companion D (box_volume F) hd hb hcard hnum.1 hl hs hH hunit hp hlarge
  exact price_on_charts D hpair A part c hcover hdis hc hH hQ hcop hbox horder

/-- End-to-end order accounting for a factored simultaneous equation.
Small factors are indexed by occurrence. H includes all large multiplicities.
No disjointness between small and large incidences is required. -/
theorem retained_price86 [CharP F K1.p] [Infinite F] [DecidableEq ι] {κ τ:Type*}
    (hpair:MixedPairs D) (ha:AdditiveOrders D)
    (hd:Down J) (hb:BankColumns J) (hcard:J.card = supportSize)
    (hht: ∀ i ∈ D.T,(D.P i).height = 2)
    (hpc: ∀ i (hi:i ∈ D.T),@Koala6977.HigherDetect.PrimeCases F _ (D.P i) (D.prime i hi))
    {m u k r:ℕ} (mode:Certified m u k ∧ k < 766)
    (hs: ∃ t,sourceMass - 3*supportSize ≤ prefixMass (ranks D J) t)
    (A:Finset κ) (part:κ → Finset ι) (c:κ → Shape)
    (hcover:D.T = A.biUnion part) (hdis: (A:Set κ).PairwiseDisjoint part)
    (hc: ∀ z ∈ A,CommonChart D (part z) (c z))
    (H:Jets F) (B:Finset τ) (f:τ → Jets F) (cost:τ → ℕ)
    (hne:H * (∏ z ∈ B,f z) ≠ 0)
    (hbox:InBox (shape4 (H * (∏ z ∈ B,f z))) bank)
    (hord:OnAll D r (H * (∏ z ∈ B,f z)))
    (hlarge: ∀ g:Jets F,Irreducible g → g ∣ H → m ≤ weight g)
    (hsmall: ∀ z ∈ B,DirectInput D u (f z) (cost z)) :
    1920 * u * r * (∑ i ∈ D.T,D.w i) ≤
      (∑ z ∈ A,B_A (c z) (ch (shape4 H)) bank) + ∑ z ∈ B,cost z:=by
  have hH:=left_ne_zero_of_mul hne
  have hB:=right_ne_zero_of_mul hne
  have hp:H.totalDegree < K1.p:=by
    have hdeg: (H * (∏ z ∈ B,f z)).totalDegree ≤ 32160:=hbox.1
    exact ((totalDegree_le_of_dvd_of_isDomain (dvd_mul_right _ _) hne).trans hdeg).trans_lt
      (by decide)
  have hbig:=large_price86 D hpair hd hb hcard hht hpc mode hs
    A part c hcover hdis hc hH hp hlarge
  have hsum:r * (∑ i ∈ D.T,D.w i) ≤ mass D D.T (H * (∏ z ∈ B,f z)):=by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => Nat.mul_le_mul_right _ (D.order i hi r _ hne (hord i hi))
  rw [mul_assoc (1920*u) r]
  refine (Nat.mul_le_mul_left _ hsum).trans ?_
  rw [mass_mul D ha hH hB,mass_prod D ha B f hB,mul_add,Finset.mul_sum]
  exact Nat.add_le_add hbig (Finset.sum_le_sum fun z hz =>
    direct_price D hpair (Finset.prod_ne_zero_iff.mp hB z hz) (hsmall z hz))

end
end Koala6979.Part41

namespace Koala6979.Join03
noncomputable section

open Finset
open P1 (I K node)
open K1_13 (Geom Row PoleData embed extend OrderAt InBox Shape)
open K1_13_2_2 (JetExp gradeWeight oldWeight)
open K1_13_6 (GenericField)
open Koala6978.Jet4.Row4Bank24000
open Koala6978.Jet4.Subcase2bCore
open Koala6978.Jet4.Subcase2b (genToGeo orderAtPrimeGen0 orderAtPrimeGen0_of_isPrime
  orderAtPrimeGen_zero_of_not_mem orderAtPrimeGen_ge_of_mem_symPow
  orderAtPrimeGen_pos_of_mem orderAtPrimeGen_mul height_comap_genToGeo_eq)
open Koala6978.Jet4.Subcase2bRoute (mem_symPow_comap_of_vanishesTo
  exists_sep_pair_of_height_two formallySmooth_residueField_of_height_two
  mem_maxPow_span_irred_iff)
open Koala6977.HigherDetect (Sym sym_iff PrimeCases)
open scoped BigOperators Classical
variable {w:Word} {Γ:Finset K} {s:Messages}
open MvPolynomial (pderiv)
variable {T:Finset Surface} {E:Jets}
variable {wt:Surface → ℕ}


theorem Prices.bound86 {H:Head w} {hb: ∀ P ∈ T,Branch w P} {r cap:ℕ}
    {W:Jets} (hp:Prices H hb wt 326 293 r cap W) (ha: ∀ P ∈ T,H.product ∉ P)
    (mixed:Part41.MixedPairs (data wt hb))
    (hn:W ≠ 0) (hbox:InBox (shape4 W) Part41.bank)
    (ho:Part41.OnAll (data wt hb) r W): (∑ P ∈ T,wt P) ≤ cap:=by
  obtain ⟨A,part,c,big,B,f,cost,hc,hdis,hchart,eq,hbig,hsmall,hprice⟩:=hp
  rw [eq] at hn hbox ho
  have:Infinite GenericField:=Infinite.of_injective _ (IsFractionRing.injective (Polynomial Geom) GenericField)
  have mode:Part41.Certified 326 293 396 ∧ 396 < 766:=by unfold Part41.Certified; decide
  have large (g:Jets) (hg:Irreducible g) (hd:g∣big):326 ≤ Part41.weight g:=
    (hbig g hg hd).resolve_right (fun h => (by decide:(326:ℕ)≠350) h.1)
  have h:=Part41.retained_price86 (data wt hb) mixed (additive wt hb)
    columns_down columns_box columns_card (fun P hP => (hb P hP).height) (cases_on hb)
    mode (retained_supply wt hb) A part c hc hdis hchart big B f cost hn hbox ho large
    (fun z hz => (hsmall z hz).input hb ha)
  exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left (h.trans_lt hprice))

end
end Koala6979.Join03
