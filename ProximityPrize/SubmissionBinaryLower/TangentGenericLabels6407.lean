import ProximityPrize.SubmissionBinaryLower.TangentGenericSupply6407
import ProximityPrize.SubmissionBinaryLower.ShearEdgeLabels6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407TangentInterpolation

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params hiding A
open B6401ContactKerD B6401QuotInterp B6402HardFactor B6402MixedDegree B6401ResLineOrd
open B6407HybridP64 (A BadOn6407)
open B6401ListAndMCA (evalZBiPoly)
open B6401PointSurplus (resY_f0_f1_ne_zero_of_irred_deg1)
open B6401FactorBound (PjZ CjZ BjZ resultant_54_ne_zero card_evalZBiPoly_natDegree_lt_le
  card_evalZ_poly_eq_zero_le degZ_resultant_biPoly_le)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 5500
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

/-- The fixed sites are generically off the shifted plane. The polynomial
degree of each section controls the simultaneous specialization losses. -/
def Covered {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) : Prop :=
  ∃ (p c b : K[X][X]) (B : Finset I),mark≤B.card ∧
    (∀ j : Fin 3,p*PjZ f.fc j+c*CjZ f.fc j+b*BjZ f.fc j=0) ∧
    ∀ i∈B,f.k i=2 ∧
      seedSection (u₀:=u₀) (u₁:=u₁) (q:=q) p c b i≠0 ∧
      (seedSection (u₀:=u₀) (u₁:=u₁) (q:=q) p c b i).natDegree≤10000*q

theorem labels_of_generic_sites {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (lo : 5242874≤f.WF) (hi : f.WF≤5872020)
    (seedBound : wYZ q f.F≤1755) (ht : mixed q f.F≤106*q) (covered : Covered f)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (pd : ∀ z∈S,(P z).natDegree≤wY)
    (van : ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
    (pa : ∀ z∈S,A≤(Az z).card)
    (agree : ∀ z∈S,∀ i,i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (bad : ∀ z∈S,BadOn6407 u₀ u₁ (Az z)) : S.card≤q*3000000000000000000 := by
  classical
  obtain ⟨p,c,b,sites,ns,plane,check⟩ := covered
  obtain ⟨B,sub,eqB⟩ := Finset.exists_subset_card_eq ns
  obtain ⟨a₀,a₁,a₂,piv⟩ := pivot_exists f
  let α (i : I) := pivot f i (a₀ i) (a₁ i) (a₂ i)
  let β (i : I) := seedSection (u₀:=u₀) (u₁:=u₁) (q:=q) p c b i
  let BZ := B.biUnion (fun i => (α i).roots.toFinset∪(β i).roots.toFinset)
  have cost : BZ.card≤mark*(106*q+10000*q) := by
    calc
      BZ.card ≤ ∑ i∈B,((α i).roots.toFinset∪(β i).roots.toFinset).card := Finset.card_biUnion_le
      _ ≤ ∑ _i∈B,(106*q+10000*q) := by
        apply Finset.sum_le_sum
        intro i h
        apply (Finset.card_union_le _ _).trans
        apply Nat.add_le_add
        · exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (pivot_degree f ht i _ _ _))
        · exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (check i (sub h)).2.2)
      _ = _ := by simp [eqB,nsmul_eq_mul]
  let f0 := f.F.coeff 0
  let f1 := f.F.coeff 1
  have deg : f1.natDegree=4 := f.quartic
  have n1 : f1≠0 := by
    change f.F.coeff 1≠0
    rw [←f.slope,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr f.irreducible.ne_zero
  obtain ⟨_,_,rel⟩ := resY_f0_f1_ne_zero_of_irred_deg1 f.F f.lifted f.slope (by rw [f.quartic]; decide)
  rw [f.quartic] at rel
  let res := resultant f0 f1 5 4
  have rn : res≠0 := resultant_54_ne_zero (f.degree 0) deg n1 rel
  have h0 : ∀ j a,((f0.coeff j).coeff a).natDegree≤1755 := fun j a => natDegree_Z_le_of_wYZ seedBound 0 j a
  have h1 : ∀ j a,((f1.coeff j).coeff a).natDegree≤1755 := fun j a => natDegree_Z_le_of_wYZ seedBound 1 j a
  let E := S.filter fun z => (evalZBiPoly f1 z).natDegree≠4
  let D := S.filter fun z => res.map (evalRingHom z)=0
  have es : E.card≤1755 := by
    simpa only [E,deg] using card_evalZBiPoly_natDegree_lt_le f1 n1 h1 S
  have ds : D.card≤9*1755 :=
    card_evalZ_poly_eq_zero_le res rn (degZ_resultant_biPoly_le f0 f1 5 4 1755 h0 h1) S
  let excluded := E∪D∪BZ
  have loss : excluded.card≤reserve q := by
    have e := (Finset.card_union_le (E∪D) BZ).trans
      (Nat.add_le_add (Finset.card_union_le E D) cost)
    change excluded.card≤_ at e
    rcases hq with rfl|rfl <;> unfold reserve mark at * <;> omega
  apply labels_of_off_plane hq f ht excluded S loss B (by rw [eqB])
    ?_ P Az pd van pa (fun z hz i hi => (agree z hz i).mp hi) bad
  intro z hz out i hin
  have quart : (evalZBiPoly f1 z).natDegree=4 := by
    by_contra e
    exact out (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz,e⟩)))
  have nz : res.map (evalRingHom z)≠0 := fun e => out
    (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz,e⟩)))
  have resEq := resultant_map_map f0 f1 5 4 (Polynomial.mapRingHom (evalRingHom z))
  change (resultant f0 f1 5 4).map (evalRingHom z)≠0 at nz
  rw [←Polynomial.coe_mapRingHom,←resEq] at nz
  have actRes : resultant (evalZBiPoly f0 z) (evalZBiPoly f1 z) 5 4≠0 := by
    simpa only [evalZBiPoly] using nz
  have avoid : z∉(α i).roots.toFinset∪(β i).roots.toFinset := fun h =>
    out (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,hin,h⟩))
  have off : (β i).eval z≠0 := fun h =>
    avoid (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr
      ((mem_roots (check i (sub hin)).2.1).mpr h)))
  have pivLive : (α i).eval z≠0 := fun h =>
    avoid (Finset.mem_union_left _ (Multiset.mem_toFinset.mpr ((mem_roots (piv i).2).mpr h)))
  exact supply_at_retained_seed f lo hi p c b plane z (P z) (Az z) (pd z hz) (pa z hz)
    (fun j hj => (agree z hz j).mp hj) (van z hz) quart actRes i (check i (sub hin)).1
    off (a₀ i) (a₁ i) (a₂ i) (piv i).1 pivLive

def RemainingLabels : Prop :=
  ∀ {u₀ u₁ : I→K} {q : ℕ}, q=1 ∨ q=2 → ∀ f : Model u₀ u₁ q,
    5242874≤f.WF → f.WF<5872020 → wYZ q f.F≤1755 → mixed q f.F<106*q →
    B6407UniformProtocol.Outside f → B6407StationaryQuartic.Stationary f → ¬ B6407SpatialStationary.SpatialStationary f → B6407LabelAlphabet.charge f<30000 → ¬B6407RectangularLabel.CappedRegular f → ¬B6407TotalDegreeMixedLabel.Covered f → ¬B6407GradedShear.WideCovered f → ¬B6407ZeroMiddle.FullCovered f → ¬B6407QuarticPencil.Covered f → ¬B6407ShearEdge.Covered f → ¬Covered f →
    ∀ (S : Finset K) (P : K → K[X]) (Az : K → Finset I),
      (∀ z∈S,(P z).natDegree≤wY) →
      (∀ z∈S,evalContact (evalZContact f.F z) (P z)=0) →
      (∀ z∈S,A≤(Az z).card) →
      (∀ z∈S,∀ i,i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i) →
      (∀ z∈S,BadOn6407 u₀ u₁ (Az z)) →
      (∀ z∈S,B6401FactorBound.G_val f.WF f.k (Az z)<20972) →
      (∀ z∈S,2*(f.WF:ℤ)-6*wY+2<B6407Density.density f.k (Az z)) →
      S.card≤q*6000000000000000000

theorem labels_reduction (rest : RemainingLabels) : B6407ShearEdge.RemainingLabels := by
  intro u₀ u₁ q hq f lo hi seed ht outside stationary spatial charge notSquare notHigh notWide notZero
    notPencil notEdge S P Az deg van many agree bad gap dense
  by_cases cut : Covered f
  · exact (labels_of_generic_sites hq f lo (by omega) seed ht.le cut S P Az deg van many agree bad).trans
      (Nat.mul_le_mul_left _ (by decide))
  · exact rest hq f lo hi seed ht outside stationary spatial charge notSquare notHigh notWide notZero
      notPencil notEdge cut S P Az deg van many agree bad gap dense

theorem protocol (labels : RemainingLabels) : ProtocolClaim 6408 78705151 268435456 :=
  B6407ShearEdge.protocol (labels_reduction labels)

end ProximityPrize.SubmissionBinaryLower.B6407TangentInterpolation
