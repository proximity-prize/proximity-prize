import ProximityPrize.SubmissionBinaryLower.QuarticPencilNative6407
import ProximityPrize.SubmissionBinaryLower.QuarticPencilPlane6407
import ProximityPrize.SubmissionBinaryLower.ZeroMiddleLabels6407
import ProximityPrize.SubmissionBinaryLower.PrefixRawProfile6407
import ProximityPrize.SubmissionBinaryLower.PrefixExactOrder6407
import ProximityPrize.SubmissionBinaryLower.GradedTailInterpolation6407
set_option Elab.async false

-- merged module QuarticPencilLabels6407
section Merged_QuarticPencilLabels6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407QuarticPencil

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params hiding A
open B6401ContactKerD B6401ResLineOrd B6401QuotInterp B6402HardFactor B6402MixedDegree
open B6407Table4Common B6407Table4Common.KerD45Data P64LineOrder
open B6407HybridP64 (A linePow BadOn6407)
open B6401ListAndMCA (evalZBiPoly)
open B6401PointSurplus (resY_f0_f1_ne_zero_of_irred_deg1)
open B6401FactorBound (resultant_54_ne_zero card_evalZBiPoly_natDegree_lt_le
  card_evalZ_poly_eq_zero_le degZ_resultant_biPoly_le)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 1800
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "R" => Polynomial K
local notation (priority := high) "X" => Polynomial.X

noncomputable def affineNumerator (q : ℕ) (p₀ p₁ : K[X]) : R[X] :=
  p₀.map C+C (X^q)*p₁.map C

private theorem affine_degree (q : ℕ) (p₀ p₁ : K[X]) (bound : ℕ)
    (d₀ : p₀.natDegree≤bound) (d₁ : p₁.natDegree≤bound) :
    (affineNumerator q p₀ p₁).natDegree≤bound := by
  unfold affineNumerator
  apply (natDegree_add_le _ _).trans
  refine max_le (natDegree_map_le.trans d₀) (natDegree_mul_le.trans ?_)
  simp only [natDegree_C,zero_add]
  exact natDegree_map_le.trans d₁

private theorem affine_match (q : ℕ) (p₀ p₁ d : K[X]) (u₀ u₁ : I→K) (i : I)
    (h₀ : p₀.eval (BinaryIRSProfile.domain i)=d.eval (BinaryIRSProfile.domain i)*u₀ i)
    (h₁ : p₁.eval (BinaryIRSProfile.domain i)=d.eval (BinaryIRSProfile.domain i)*u₁ i) :
    (affineNumerator q p₀ p₁).eval (C (BinaryIRSProfile.domain i))=
      (d.map C).eval (C (BinaryIRSProfile.domain i))*linePow u₀ u₁ q i := by
  simp only [affineNumerator,eval_add,eval_mul,eval_C,eval_map_apply,h₀,h₁,map_mul]
  unfold linePow
  ring

private theorem f1_coeff (D : KerD45Data) (i : Fin 3) :
    D.f1.coeff (2*i.val)=D.gj i := by
  rw [D.f1_eq_sum,Fin.sum_univ_three]
  fin_cases i <;> norm_num [coeff_add,coeff_C_mul_X_pow]

attribute [local irreducible] B6407ZeroMiddle.retained_data

theorem no_retained_seed {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q)
    (lo : 5242874≤f.WF) (hi : f.WF≤5872020)
    (d : K[X]) (dn : d≠0) (p : R[X])
    (identity : numerator ((f.F.coeff 1).coeff 4) ((f.F.coeff 1).coeff 2) ((f.F.coeff 1).coeff 0)
      (d.map C) p=0)
    (detTest : 3*f.WF-8*wY+1<2*(∑ i : I,detOrd (f.k i)))
    (z : K) (P : K[X]) (Az : Finset I)
    (deg : P.natDegree≤wY) (many : A≤Az.card)
    (fit : ∀ i∈Az,P.eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (fitTest : 2*f.WF-6*wY+2 < ∑ i∈Az,2*f.k i)
    (van : evalContact (evalZContact f.F z) P=0)
    (quart : (evalZBiPoly (f.F.coeff 1) z).natDegree=4)
    (res : resultant (evalZBiPoly (f.F.coeff 0) z) (evalZBiPoly (f.F.coeff 1) z) 5 4≠0) :
    False := by
  let D := B6407ZeroMiddle.retained_data f lo hi z P Az deg many fit van quart res
  have dt : 3*D.val.W_F-8*wY+1<2*(∑ i : I,detOrd (D.val.k i)) := by
    rw [D.property.1,D.property.2.1]
    exact detTest
  have ft : 2*D.val.W_F-6*wY+2 < ∑ i∈D.val.Az,2*D.val.k i := by
    rw [D.property.1,D.property.2.1,D.property.2.2.2.2]
    exact fitTest
  obtain ⟨s,c,b,sn,syz⟩ := native_plane D.val dt ft
  let ev := evalRingHom z
  have same : ((d.map C).map ev)=d := by
    apply Polynomial.ext
    intro i
    simp only [coeff_map,ev,Polynomial.coe_evalRingHom,eval_C]
  have spec (i : Fin 3) : (((f.F.coeff 1).coeff (2*i.val)).map ev)=D.val.gj i := by
    rw [←f1_coeff D.val i,D.property.2.2.1]
    simp [evalZBiPoly,coeff_map,ev]
  have vv := congrArg (Polynomial.map ev) identity
  simp only [numerator,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_zero,same] at vv
  have eq : numerator (D.val.gj 2) (D.val.gj 1) (D.val.gj 0) d (p.map ev)=0 := by
    unfold numerator
    rw [←spec 2,←spec 1,←spec 0]
    exact vv
  let j : K[X]→+*RatFunc K := algebraMap K[X] (RatFunc K)
  have ji : Function.Injective j := IsFractionRing.injective K[X] (RatFunc K)
  have jn : j d≠0 := fun h => dn (ji (h.trans (map_zero j).symm))
  have roots := rational_root j (D.val.gj 2) (D.val.gj 1) (D.val.gj 0) d (p.map ev) jn eq
  let t := j (p.map ev)/j d
  apply no_pencil_root j ji D.val s c b sn syz t
  · rw [Fin.sum_univ_three]
    change j (D.val.gj 0)*t^0+j (D.val.gj 1)*t^2+j (D.val.gj 2)*t^4=0
    have rr := roots.1
    change j (D.val.gj 2)*t^4+j (D.val.gj 1)*t^2+j (D.val.gj 0)=0 at rr
    linear_combination rr
  · rw [Fin.sum_univ_three]
    change j (D.val.gj 0).derivative*t^0+j (D.val.gj 1).derivative*t^2+j (D.val.gj 2).derivative*t^4=0
    have rr := roots.2
    change j (D.val.gj 2).derivative*t^4+j (D.val.gj 1).derivative*t^2+j (D.val.gj 0).derivative=0 at rr
    linear_combination rr


private theorem high_det {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ι→ℕ) :
    4*((Finset.univ : Finset ι).filter fun i => 2≤k i).card≤2*(∑ i : ι,detOrd (k i)) := by
  classical
  let S := (Finset.univ : Finset ι).filter fun i => 2≤k i
  have certain : (∑ _i∈S,(2:ℕ))≤∑ i∈S,detOrd (k i) := by
    apply Finset.sum_le_sum
    intro i hi
    have h := (Finset.mem_filter.mp hi).2
    unfold detOrd
    split_ifs <;> omega
  have upper : (∑ i∈S,detOrd (k i))≤∑ i : ι,detOrd (k i) :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at certain
  change 4*S.card≤_
  omega

private theorem high_fit {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ℕ) (k : ι→ℕ) (Az : Finset ι) (many : n≤Az.card) :
    4*(n-((Finset.univ : Finset ι).filter fun i => k i<2).card)≤∑ i∈Az,2*k i := by
  classical
  let low := (Finset.univ : Finset ι).filter fun i => k i<2
  let good := Az\low
  have cover : Az⊆good∪low := by
    intro i hi
    by_cases h : i∈low
    · exact Finset.mem_union_right _ h
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hi,h⟩)
  have count := (Finset.card_le_card cover).trans (Finset.card_union_le good low)
  have weight : (∑ _i∈good,(4:ℕ))≤∑ i∈good,2*k i := by
    apply Finset.sum_le_sum
    intro i hi
    have out := (Finset.mem_sdiff.mp hi).2
    have hk : 2≤k i := by
      by_contra e
      exact out (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩)
    omega
  have le : (∑ i∈good,2*k i)≤∑ i∈Az,2*k i :=
    Finset.sum_le_sum_of_subset Finset.sdiff_subset
  simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at weight
  change 4*(n-low.card)≤_
  omega

/-- A polynomial-form receiver pencil and the three sufficient spatial load
tests. The blind sites are charged once each, at most three orders each. -/
def Covered {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) : Prop :=
  ∃ (d p₀ p₁ : K[X]) (e : ℕ) (blind : Finset I),
    d≠0 ∧ d.natDegree≤e ∧ p₀.natDegree≤wY+e ∧ p₁.natDegree≤wY+e ∧
    (∀ i∉blind,p₀.eval (BinaryIRSProfile.domain i)=d.eval (BinaryIRSProfile.domain i)*u₀ i ∧
      p₁.eval (BinaryIRSProfile.domain i)=d.eval (BinaryIRSProfile.domain i)*u₁ i) ∧
    f.WF-(wY-1)+4*e+3*blind.card<
      3*((Finset.univ : Finset I).filter fun i => 2≤f.k i).card+
      ((Finset.univ : Finset I).filter fun i => f.k i=1).card ∧
    3*f.WF-8*wY+1<4*((Finset.univ : Finset I).filter fun i => 2≤f.k i).card ∧
    2*f.WF-6*wY+2<4*(A-((Finset.univ : Finset I).filter fun i => f.k i<2).card)

theorem labels_of_covered {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q)
    (lo : 5242874≤f.WF) (hi : f.WF≤5872020) (seed : wYZ q f.F≤1755) (covered : Covered f)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (pd : ∀ z∈S,(P z).natDegree≤wY)
    (many : ∀ z∈S,A≤(Az z).card)
    (fit : ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (van : ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0) : S.card≤17550 := by
  classical
  obtain ⟨d,p₀,p₁,e,blind,ne,dd,pd₀,pd₁,row,load,det,weighted⟩ := covered
  let p := affineNumerator q p₀ p₁
  have identity := native_blind_zero f (d.map C) p e (natDegree_map_le.trans dd)
    (affine_degree q p₀ p₁ _ pd₀ pd₁) blind
    (fun i h => let r := row i h; affine_match q p₀ p₁ d u₀ u₁ i r.1 r.2) load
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
  have h0 : ∀ j a,((f0.coeff j).coeff a).natDegree≤1755 := fun j a => natDegree_Z_le_of_wYZ seed 0 j a
  have h1 : ∀ j a,((f1.coeff j).coeff a).natDegree≤1755 := fun j a => natDegree_Z_le_of_wYZ seed 1 j a
  let E := S.filter fun z => (evalZBiPoly f1 z).natDegree≠4
  let D := S.filter fun z => res.map (evalRingHom z)=0
  have es : E.card≤1755 := by
    simpa only [E,deg] using card_evalZBiPoly_natDegree_lt_le f1 n1 h1 S
  have ds : D.card≤9*1755 :=
    card_evalZ_poly_eq_zero_le res rn (degZ_resultant_biPoly_le f0 f1 5 4 1755 h0 h1) S
  have sub : S⊆E∪D := by
    intro z hz
    by_cases g : (evalZBiPoly f1 z).natDegree=4
    · by_cases r : res.map (evalRingHom z)=0
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz,r⟩)
      · have eq := resultant_map_map f0 f1 5 4 (Polynomial.mapRingHom (evalRingHom z))
        change (resultant f0 f1 5 4).map (evalRingHom z)≠0 at r
        rw [←Polynomial.coe_mapRingHom,←eq] at r
        have actual : resultant (evalZBiPoly f0 z) (evalZBiPoly f1 z) 5 4≠0 := by
          simpa only [evalZBiPoly] using r
        exact (no_retained_seed f lo hi d ne p identity (det.trans_le (high_det f.k)) z (P z) (Az z)
          (pd z hz) (many z hz) (fit z hz) (weighted.trans_le (high_fit A f.k _ (many z hz)))
          (van z hz) g actual).elim
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz,g⟩)
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add es ds))

def RemainingLabels : Prop :=
  ∀ {u₀ u₁ : I→K} {q : ℕ}, q=1 ∨ q=2 → ∀ f : Model u₀ u₁ q,
    5242874≤f.WF → f.WF<5872020 → wYZ q f.F≤1755 → mixed q f.F<106*q →
    B6407UniformProtocol.Outside f → B6407StationaryQuartic.Stationary f → ¬ B6407SpatialStationary.SpatialStationary f → B6407LabelAlphabet.charge f<30000 → ¬B6407RectangularLabel.CappedRegular f → ¬B6407TotalDegreeMixedLabel.Covered f → ¬B6407GradedShear.WideCovered f → ¬B6407ZeroMiddle.FullCovered f → ¬Covered f →
    ∀ (S : Finset K) (P : K → K[X]) (Az : K → Finset I),
      (∀ z∈S,(P z).natDegree≤wY) →
      (∀ z∈S,evalContact (evalZContact f.F z) (P z)=0) →
      (∀ z∈S,A≤(Az z).card) →
      (∀ z∈S,∀ i,i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i) →
      (∀ z∈S,BadOn6407 u₀ u₁ (Az z)) →
      (∀ z∈S,B6401FactorBound.G_val f.WF f.k (Az z)<20972) →
      (∀ z∈S,2*(f.WF:ℤ)-6*wY+2<B6407Density.density f.k (Az z)) →
      S.card≤q*6000000000000000000

theorem labels_reduction (rest : RemainingLabels) : B6407ZeroMiddle.RemainingLabels := by
  intro u₀ u₁ q hq f lo hi seed ht outside stationary spatial charge notSquare notHigh notWide notZero
    S P Az deg van many agree bad gap dense
  by_cases cut : Covered f
  · exact (labels_of_covered f lo (by omega) seed cut S P Az deg many
      (fun z hz i hi => (agree z hz i).mp hi) van).trans (by rcases hq with rfl|rfl <;> decide)
  · exact rest hq f lo hi seed ht outside stationary spatial charge notSquare notHigh notWide notZero cut
      S P Az deg van many agree bad gap dense

theorem protocol (labels : RemainingLabels) : ProtocolClaim 6407 78694863 268435456 :=
  B6407ZeroMiddle.protocol (labels_reduction labels)

end ProximityPrize.SubmissionBinaryLower.B6407QuarticPencil

end Merged_QuarticPencilLabels6407

-- merged module OffPlaneTangent6407
section Merged_OffPlaneTangent6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407OffPlaneTangent

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401ContactKerD B6401QuotInterp B6401KerDOrders B6407Table4Common B6407Table4Common.KerD45Data
open B6407Prefix
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 5500
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X

noncomputable def shifted (p c b : K[X]) (x y : K) : K[X] := b+C x*c+C y*p

/-- The shifted syzygy identity does not require a nonzero witness evaluation. -/
private theorem shifted_syzygy (D : KerD45Data) (p c b : K[X])
    (syz : ∀ j : Fin 3,p*D.Pj j+c*D.Cj j+b*D.Bj j=0) (x y : K) (j : Fin 3) :
    p*D.A0sh y j+c*D.A1sh x y j+shifted p c b x y*D.Bsh y j=0 := by
  have h0 := syz 0; have h1 := syz 1; have h2 := syz 2
  fin_cases j
  · simp only [KerD45Data.A0sh,KerD45Data.A1sh,KerD45Data.Bsh,shifted,Fin.val_zero]
    have hz1 := CharTwo.add_self_eq_zero (C y*p*(D.Bj 0+C (y^2)*D.Bj 1+C (y^4)*D.Bj 2))
    have hz2 := CharTwo.add_self_eq_zero (C x*c*(D.Bj 0+C (y^2)*D.Bj 1+C (y^4)*D.Bj 2))
    linear_combination h0+C (y^2)*h1+C (y^4)*h2+hz1+hz2
  · simp only [KerD45Data.A0sh,KerD45Data.A1sh,KerD45Data.Bsh,shifted,Fin.val_one]
    have hz1 := CharTwo.add_self_eq_zero (C y*p*D.Bj 1)
    have hz2 := CharTwo.add_self_eq_zero (C x*c*D.Bj 1)
    linear_combination h1+hz1+hz2
  · simp only [KerD45Data.A0sh,KerD45Data.A1sh,KerD45Data.Bsh,shifted,Fin.val_two]
    have hz1 := CharTwo.add_self_eq_zero (C y*p*D.Bj 2)
    have hz2 := CharTwo.add_self_eq_zero (C x*c*D.Bj 2)
    linear_combination h2+hz1+hz2


/-- The odd spatial coefficient inherits the stronger local divisibility
when the shifted syzygy's ordinate section is a unit. -/
theorem off_plane_odd_dvd (D : KerD45Data) (p c b : K[X])
    (syz : ∀ j : Fin 3,p*D.Pj j+c*D.Cj j+b*D.Bj j=0) (i : I)
    (off : (shifted p c b (BinaryIRSProfile.domain i) (D.y i)).eval (BinaryIRSProfile.domain i^2)≠0)
    (j : Fin 3) :
    (X-C (BinaryIRSProfile.domain i^2))^(D.k i-j.val)∣D.Bsh (D.y i) j := by
  let x := BinaryIRSProfile.domain i
  let y := D.y i
  let u := shifted p c b x y
  have cp : IsCoprime (X-C (x^2)) u :=
    (irreducible_X_sub_C _).coprime_iff_not_dvd.mpr (mt dvd_iff_isRoot.mp off)
  have eq : u*D.Bsh y j=p*D.A0sh y j+c*D.A1sh x y j := by
    have h := shifted_syzygy D p c b syz x y j
    have e := CharTwo.add_self_eq_zero (u*D.Bsh y j)
    change p*D.A0sh y j+c*D.A1sh x y j+u*D.Bsh y j=0 at h
    linear_combination e-h
  apply cp.pow_left.dvd_of_dvd_mul_left
  rw [eq]
  exact dvd_add (dvd_mul_of_dvd_right (D.local_shifted_ords i j).1 p)
    (dvd_mul_of_dvd_right (D.local_shifted_ords i j).2.1 c)

private theorem comp_sq_small (Q : K[X]) (x : K) (m a : ℕ) (ha : a/2<m)
    (h : (X-C x)^m∣Q) :
    ((Q.comp (C x+X)).comp (X^2)).coeff a=0 := by
  by_cases parity : a%2=0
  · rw [show a=2*(a/2) by omega,comp_X_sq_coeff_even]
    exact shift_coeff_zero_of_pow_dvd _ _ _ h (a/2) ha
  · rw [show a=2*(a/2)+1 by omega,comp_X_sq_coeff_odd]

/-- Both native coefficients gain the extra ordinary order at every
off-plane point. The result uses the raw coefficient plane, including
when the chosen witness happens to be an escape. -/
theorem off_plane_orders (D : KerD45Data) (p c b : K[X])
    (syz : ∀ j : Fin 3,p*D.Pj j+c*D.Cj j+b*D.Bj j=0) (i : I)
    (off : (shifted p c b (BinaryIRSProfile.domain i) (D.y i)).eval (BinaryIRSProfile.domain i^2)≠0) :
    OrdinaryOrder (shiftBi (BinaryIRSProfile.domain i) (D.y i) D.f0) (2*D.k i) ∧
      OrdinaryOrder (shiftBi (BinaryIRSProfile.domain i) (D.y i) D.f1) (2*D.k i) := by
  let x := BinaryIRSProfile.domain i
  let y := D.y i
  have od (j : Fin 3) := off_plane_odd_dvd D p c b syz i off j
  constructor
  · intro a v av
    rw [D.shiftBi_f0_eq,finsetSum_coeff,finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro j _
    rw [coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow]
    by_cases even : v=2*j.val
    · rw [if_pos even,if_neg (by omega : v≠2*j.val+1),add_zero]
      exact comp_sq_small _ _ _ _ (by omega) (D.local_shifted_ords i j).1
    · rw [if_neg even,zero_add]
      by_cases odd : v=2*j.val+1
      · rw [if_pos odd]
        exact comp_sq_small _ _ _ _ (by omega) (od j)
      · rw [if_neg odd,coeff_zero]
  · intro a v av
    rw [D.shiftBi_f1_eq,finsetSum_coeff,finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro j _
    rw [coeff_C_mul_X_pow]
    by_cases even : v=2*j.val
    · rw [if_pos even,coeff_even_odd_pair]
      split_ifs
      · exact shift_coeff_zero_of_pow_dvd _ _ _ (D.local_shifted_ords i j).2.1 (a/2) (by omega)
      · exact shift_coeff_zero_of_pow_dvd _ _ _ (od j) (a/2) (by omega)
    · rw [if_neg even,coeff_zero]

theorem off_plane_exact_four (D : KerD45Data) (p c b : K[X])
    (syz : ∀ j : Fin 3,p*D.Pj j+c*D.Cj j+b*D.Bj j=0) (i : I)
    (off : (shifted p c b (BinaryIRSProfile.domain i) (D.y i)).eval (BinaryIRSProfile.domain i^2)≠0)
    (two : D.k i=2) (shape : D.F=(C D.f0+C D.f1*X : ContactPoly K))
    (exactContact : ¬twOrdGE
      (∑ e,locC (D.f_coord e)*kerDLocalPoly (BinaryIRSProfile.domain i) (D.y i) e.val) (D.k i+1)) :
    OrdinaryOrder (shiftBi (BinaryIRSProfile.domain i) (D.y i) D.f0) 4 ∧
    OrdinaryOrder (shiftBi (BinaryIRSProfile.domain i) (D.y i) D.f1) 4 ∧
    (¬OrdinaryOrder (shiftBi (BinaryIRSProfile.domain i) (D.y i) D.f0) 5 ∨
     ¬OrdinaryOrder (shiftBi (BinaryIRSProfile.domain i) (D.y i) D.f1) 5) := by
  obtain ⟨oa,ob⟩ := off_plane_orders D p c b syz i off
  rw [two] at oa ob
  refine ⟨oa,ob,?_⟩
  obtain ⟨m,hm,_,_,n⟩ := raw_common_order D i shape exactContact (by omega)
  rcases hm with small|large
  · have mm : m=3 := by omega
    rw [mm] at n
    exact (n.elim (fun f=>f oa) (fun h=>h ob)).elim
  · have mm : m=4 := by omega
    rwa [mm] at n

end ProximityPrize.SubmissionBinaryLower.B6407OffPlaneTangent

end Merged_OffPlaneTangent6407

-- merged module OffPlaneSeedTangent6407
section Merged_OffPlaneSeedTangent6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407OffPlaneTangent

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401ContactKerD B6401QuotInterp B6401KerDOrders B6407Table4Common B6407Table4Common.KerD45Data
open B6407Prefix
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 5500
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X

/-- The ordinary degree-m initial form evaluated in the chart with spatial
coordinate one. Its coefficients can live in the seed polynomial ring. -/
noncomputable def initial {R : Type*} [CommRing R] (P : BiPoly R) (m : ℕ) : R[X] :=
  ∑ j∈Finset.range (m+1),monomial j ((P.coeff j).coeff (m-j))

theorem initial_coeff {R : Type*} [CommRing R] (P : BiPoly R) (m j : ℕ) :
    (initial P m).coeff j=if j≤m then (P.coeff j).coeff (m-j) else 0 := by
  classical
  rw [initial,finsetSum_coeff]
  by_cases hj : j≤m
  · rw [if_pos hj,Finset.sum_eq_single j]
    · simp
    · intro t ht ne
      simp [coeff_monomial,ne]
    · intro out
      exact (out (Finset.mem_range.mpr (by omega))).elim
  · rw [if_neg hj]
    apply Finset.sum_eq_zero
    intro t ht
    have h := Finset.mem_range.mp ht
    simp [coeff_monomial,show t≠j by omega]

theorem initial_degree {R : Type*} [CommRing R] (P : BiPoly R) (m : ℕ) :
    (initial P m).natDegree≤m := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [initial_coeff,if_neg (by omega)]

noncomputable def tangentPolynomial {R : Type*} [CommRing R] (f h : BiPoly R) : R[X] :=
  initial f 4+X*initial h 4

theorem tangentPolynomial_degree {R : Type*} [CommRing R] [Nontrivial R] (f h : BiPoly R) :
    (tangentPolynomial f h).natDegree≤5 := by
  unfold tangentPolynomial
  apply (natDegree_add_le _ _).trans
  exact max_le ((initial_degree _ _).trans (by decide))
    (natDegree_mul_le.trans (by rw [natDegree_X]; have := initial_degree h 4; omega))

theorem initial_residue {L : Type*} [Field L] [CharP L 2] (p q : BiPoly L) (m : ℕ)
    (e : blow p=C (X:L[X])^m*q) : initial p m=residue q := by
  apply Polynomial.ext
  intro j
  rw [initial_coeff]
  by_cases small : j≤m
  · rw [if_pos small,residual_coefficient _ _ _ _ small e]
  · rw [if_neg small,coeff_eq_zero_of_natDegree_lt ((reduced_degree_le _ _ _ e).trans_lt (by omega))]

theorem even_sum_nonzero {L : Type*} [Field L] (a b : L[X])
    (ae : ∀ i,i%2=1 → a.coeff i=0)
    (be : ∀ i,i%2=1 → b.coeff i=0) (nz : a≠0 ∨ b≠0) :
    a+X*b≠0 := by
  intro z
  have eb (i : ℕ) : b.coeff i=0 := by
    by_cases odd : i%2=1
    · exact be i odd
    · have e := congrArg (fun p : L[X] => p.coeff (i+1)) z
      rw [coeff_add,coeff_X_mul,coeff_zero,ae _ (by omega),zero_add] at e
      exact e
  have hb : b=0 := Polynomial.ext fun i => (eb i).trans (coeff_zero _).symm
  rw [hb,mul_zero,add_zero] at z
  exact nz.elim (fun n => n z) (fun n => n hb)

theorem residue_of_fitting_graph {L : Type*} [Field L] [CharP L 2]
    (m : ℕ) (f h v w : BiPoly L) (x y : L)
    (dv : blow (shiftBi x y f)=C (X:L[X])^m*v)
    (dw : blow (shiftBi x y h)=C (X:L[X])^m*w)
    (P : L[X]) (fit : P.eval x=y) (eq : f.eval P=h.eval P*P.derivative) :
    (residue v).eval ((taylor x P).coeff 1)=
      (residue w).eval ((taylor x P).coeff 1)*(taylor x P).coeff 1 := by
  have candidate : (taylor x P-C y).eval 0=0 := by simp [taylor_eval,fit]
  obtain ⟨U,u⟩ := X_dvd_iff.mpr (by simpa only [coeff_zero_eq_eval_zero] using candidate)
  have ev (a b : BiPoly L) (d : blow (shiftBi x y a)=C (X:L[X])^m*b) :
      (X:L[X])^m*b.eval U=taylor x (a.eval P) := by
    have e : (C (X:L[X])*X : BiPoly L).eval U=taylor x P-C y := by
      rw [eval_mul,eval_C,eval_X]
      exact u.symm
    have t := congrArg (fun a : BiPoly L => a.eval U) d
    simp only [blow,coe_compRingHom,eval_comp,e,eval_mul,eval_pow,eval_C,shifted_eval] at t
    exact t.symm
  have order : v.eval U=w.eval U*(taylor x P).derivative := by
    apply mul_left_cancel₀ (pow_ne_zero m X_ne_zero)
    rw [←mul_assoc,ev _ _ dv,ev _ _ dw,eq,taylor_mul,taylor_derivative]
  have J := congrArg (eval (0:L)) order
  have der : (taylor x P).derivative.eval 0=(taylor x P).coeff 1 := by
    rw [←coeff_zero_eq_eval_zero,coeff_derivative]
    simp
  rw [eval_residue v U,eval_mul,eval_residue w U,der] at J
  have first : U.eval 0=(taylor x P).coeff 1 := by
    have E := congrArg (fun p : L[X] => p.coeff 1) u
    rw [coeff_sub,coeff_C] at E
    have ed : (X*U).coeff 1=U.coeff 0 := by simpa only [Nat.zero_add] using coeff_X_mul U 0
    rw [if_neg (by decide : (1:ℕ)≠0),sub_zero,ed,coeff_zero_eq_eval_zero] at E
    exact E.symm
  rwa [first] at J


/-- A single explicit quartic-initial-form equation for the tangent of
every fitting graph at the given off-plane native centre. -/
theorem native_explicit_tangent (D : KerD45Data) (p c b : K[X])
    (syz : ∀ j : Fin 3,p*D.Pj j+c*D.Cj j+b*D.Bj j=0) (i : I)
    (off : (shifted p c b (BinaryIRSProfile.domain i) (D.y i)).eval (BinaryIRSProfile.domain i^2)≠0)
    (two : D.k i=2) (shape : D.F=(C D.f0+C D.f1*X : ContactPoly K))
    (exactContact : ¬twOrdGE
      (∑ e,locC (D.f_coord e)*kerDLocalPoly (BinaryIRSProfile.domain i) (D.y i) e.val) (D.k i+1)) :
    let x := BinaryIRSProfile.domain i
    let y := D.y i
    let G := tangentPolynomial (shiftBi x y D.f0) (shiftBi x y D.f1)
    G≠0 ∧ G.natDegree≤5 ∧ ∀ P : K[X],P.eval x=y →
      D.f0.eval P=D.f1.eval P*P.derivative →
      G.eval ((taylor x P).coeff 1)=0 := by
  intro x y G
  obtain ⟨oa,ob,ex⟩ := off_plane_exact_four D p c b syz i off two shape exactContact
  obtain ⟨v,dv⟩ := blow_divisible _ 4 oa
  obtain ⟨w,dw⟩ := blow_divisible _ 4 ob
  have gv := initial_residue _ _ _ dv
  have gw := initial_residue _ _ _ dw
  have eq : G=residue v+X*residue w := by unfold G tangentPolynomial; rw [gv,gw]
  have ev := residual_even _ v 4
    (fun j odd bound => native_shift_constant_parity D i (4-j) j (by omega) odd) dv
  have ew := residual_even _ w 4
    (fun j odd _ => by rw [native_shift_slope_parity D i j odd,coeff_zero]) dw
  have n := ex.elim (fun t => Or.inl (reduced_nonzero_of_exact _ _ _ oa t dv))
    (fun t => Or.inr (reduced_nonzero_of_exact _ _ _ ob t dw))
  refine ⟨eq.symm ▸ even_sum_nonzero _ _ ev ew n,tangentPolynomial_degree _ _,?_⟩
  intro P fit graph
  have root := residue_of_fitting_graph 4 D.f0 D.f1 v w x y dv dw P fit graph
  rw [eq,eval_add,eval_mul,eval_X,root,mul_comm ((taylor x P).coeff 1),CharTwo.add_self_eq_zero]

theorem initial_map {R S : Type*} [CommRing R] [CommRing S]
    (e : R→+*S) (P : BiPoly R) (m : ℕ) :
    (initial P m).map e=initial (P.map (Polynomial.mapRingHom e)) m := by
  unfold initial
  rw [Polynomial.map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Polynomial.map_monomial]
  simp only [coeff_map,Polynomial.coe_mapRingHom]

open P64LineOrder B6402MixedDegree
open B6401ListAndMCA (evalZBiPoly)

theorem seed_line_shift {L : Type*} [Field L]
    (P : BiPoly (Polynomial L)) (x : L) (y : L[X]) (z : L) :
    evalZBiPoly (lineShift P x y) z=shiftBi x (y.eval z) (evalZBiPoly P z) := by
  let e := evalRingHom z
  let f := Polynomial.mapRingHom e
  have hx : f.comp (compRingHom ((X:Polynomial (Polynomial L))+C (C x)))=
      (compRingHom (C x+X)).comp f := by
    apply RingHom.ext
    intro Q
    change (Q.comp ((X:Polynomial (Polynomial L))+C (C x))).map e=
      (Q.map e).comp (C x+X)
    simp [Polynomial.map_comp,Polynomial.map_add,Polynomial.map_X,Polynomial.map_C,e,add_comm]
  change ((P.comp (X+C (C y))).map (compRingHom (X+C (C x)))).map f=
    ((P.map f).map (compRingHom (C x+X))).comp (C (C (y.eval z))+X)
  rw [Polynomial.map_map,hx,←Polynomial.map_map]
  simp only [Polynomial.map_comp,Polynomial.map_add,Polynomial.map_X,Polynomial.map_C,
    Polynomial.coe_mapRingHom,e,Polynomial.coe_evalRingHom,eval_C]
  rw [add_comm (X:BiPoly L)]
  simp [f,e,coe_compRingHom,C_comp]

/-- One polynomial before seed specialization, shared by all fitting
witnesses at the fixed site. -/
noncomputable def seedEquation {L : Type*} [Field L] (F : ContactPoly (Polynomial L))
    (x : L) (y : L[X]) : Polynomial (Polynomial L) :=
  tangentPolynomial (lineShift (F.coeff 0) x y) (lineShift (F.coeff 1) x y)

theorem seedEquation_specialize {L : Type*} [Field L] (F : ContactPoly (Polynomial L))
    (x : L) (y : L[X]) (z : L) :
    (seedEquation F x y).map (evalRingHom z)=
      tangentPolynomial (shiftBi x (y.eval z) (evalZBiPoly (F.coeff 0) z))
        (shiftBi x (y.eval z) (evalZBiPoly (F.coeff 1) z)) := by
  unfold seedEquation tangentPolynomial
  rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_X,initial_map,initial_map]
  change initial (evalZBiPoly (lineShift _ x y) z) 4+
    X*initial (evalZBiPoly (lineShift _ x y) z) 4=_
  rw [seed_line_shift,seed_line_shift]

theorem seedEquation_tangent_degree {L : Type*} [Field L] (F : ContactPoly (Polynomial L))
    (x : L) (y : L[X]) : (seedEquation F x y).natDegree≤5 :=
  tangentPolynomial_degree _ _

theorem seedEquation_seed_degree {L : Type*} [Field L] [CharP L 2]
    (F : ContactPoly (Polynomial L)) (x : L) (y : L[X]) (q H : ℕ)
    (hf : mixed q F≤H) (hy : y.natDegree≤q) (j : ℕ) :
    ((seedEquation F x y).coeff j).natDegree≤H := by
  have slice (k : ℕ) : P64Found.WtLE 0 q 1 H (F.coeff k) := by
    intro a b l hc
    let p := ((F.coeff k).coeff b).coeff a
    have ne : p.coeff l≠0 := hc
    have low := le_natDegree_of_ne_zero ne
    have hi := (mixed_le_iff q H F).mp hf k b a (fun e : p=0 => ne (by rw [e,coeff_zero]))
    change p.natDegree+q*(b+k)≤H at hi
    simp only [zero_mul,zero_add,one_mul]
    rw [Nat.mul_add] at hi
    omega
  have initialCap (k i : ℕ) :
      ((initial (lineShift (F.coeff k) x y) 4).coeff i).natDegree≤H := by
    rw [initial_coeff]
    split_ifs
    · apply natDegree_le_iff_coeff_eq_zero.mpr
      intro n nn
      by_contra nz
      have h := P64C6Weights.lineShift_weight (F.coeff k) x y q H (slice k) hy (4-i) i n nz
      simp only [zero_mul,zero_add,one_mul] at h
      omega
    · simp
  unfold seedEquation tangentPolynomial
  rw [coeff_add]
  apply (natDegree_add_le _ _).trans
  apply max_le (initialCap 0 j)
  cases j with
  | zero => simp
  | succ i =>
    rw [coeff_X_mul]
    exact initialCap 1 i

/-- The seed-dependent equation specializes to a nonzero degree-at-most-five
constraint at every retained off-plane order-two centre. -/
theorem seedEquation_native_roots (D : KerD45Data) (F : ContactPoly (Polynomial K))
    (z : K) (y : K[X]) (i : I) (hy : y.eval z=D.y i)
    (f0 : evalZBiPoly (F.coeff 0) z=D.f0) (f1 : evalZBiPoly (F.coeff 1) z=D.f1)
    (p c b : K[X]) (syz : ∀ j : Fin 3,p*D.Pj j+c*D.Cj j+b*D.Bj j=0)
    (off : (shifted p c b (BinaryIRSProfile.domain i) (D.y i)).eval (BinaryIRSProfile.domain i^2)≠0)
    (two : D.k i=2) (shape : D.F=(C D.f0+C D.f1*X : ContactPoly K))
    (exactContact : ¬twOrdGE
      (∑ e,locC (D.f_coord e)*kerDLocalPoly (BinaryIRSProfile.domain i) (D.y i) e.val) (D.k i+1)) :
    let G := (seedEquation F (BinaryIRSProfile.domain i) y).map (evalRingHom z)
    G≠0 ∧ G.roots.toFinset.card≤5 ∧ ∀ P : K[X],P.eval (BinaryIRSProfile.domain i)=D.y i →
      D.f0.eval P=D.f1.eval P*P.derivative →
      (taylor (BinaryIRSProfile.domain i) P).coeff 1∈G.roots.toFinset := by
  intro G
  have ge : G=tangentPolynomial (shiftBi (BinaryIRSProfile.domain i) (D.y i) D.f0)
      (shiftBi (BinaryIRSProfile.domain i) (D.y i) D.f1) := by
    unfold G
    rw [seedEquation_specialize,hy,f0,f1]
  obtain ⟨ne,cap,roots⟩ := native_explicit_tangent D p c b syz i off two shape exactContact
  rw [ge]
  exact ⟨ne,(Multiset.toFinset_card_le _).trans ((card_roots' _).trans cap),
    fun P fit graph => Multiset.mem_toFinset.mpr ((mem_roots ne).mpr (roots P fit graph))⟩

open B6402HardFactor
open B6407HybridP64 (linePow eval_linePow)

/-- The polynomial constrains the tangents of actual original witnesses
at every seed admitting the stated retained native data. -/
theorem seedEquation_original_roots {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q)
    (D : KerD45Data) (z : K) (i : I)
    (df : D.F=evalZContact f.F z)
    (centre : D.y i=u₀ i+z^q*u₁ i)
    (p c b : K[X]) (syz : ∀ j : Fin 3,p*D.Pj j+c*D.Cj j+b*D.Bj j=0)
    (off : (shifted p c b (BinaryIRSProfile.domain i) (D.y i)).eval (BinaryIRSProfile.domain i^2)≠0)
    (two : D.k i=2) (shape : D.F=(C D.f0+C D.f1*X : ContactPoly K))
    (exactContact : ¬twOrdGE
      (∑ e,locC (D.f_coord e)*kerDLocalPoly (BinaryIRSProfile.domain i) (D.y i) e.val) (D.k i+1)) :
    let G := (seedEquation f.F (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)).map (evalRingHom z)
    G≠0 ∧ G.roots.toFinset.card≤5 ∧ ∀ P : K[X],
      P.eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i →
      evalContact (evalZContact f.F z) P=0 →
      (taylor (BinaryIRSProfile.domain i) P).coeff 1∈G.roots.toFinset := by
  have f0 : evalZBiPoly (f.F.coeff 0) z=D.f0 := by
    rw [KerD45Data.f0,df]
    simp only [evalZContact,evalZBiPoly,coeff_map,Polynomial.coe_mapRingHom]
  have f1 : evalZBiPoly (f.F.coeff 1) z=D.f1 := by
    rw [KerD45Data.f1,df]
    simp only [evalZContact,evalZBiPoly,coeff_map,Polynomial.coe_mapRingHom]
  obtain ⟨ne,card,roots⟩ := seedEquation_native_roots D f.F z (linePow u₀ u₁ q i) i
    (by rw [eval_linePow,centre]) f0 f1 p c b syz off two shape exactContact
  refine ⟨ne,card,?_⟩
  intro P fit van
  apply roots P (fit.trans centre.symm)
  rw [←df,shape] at van
  simp only [evalContact,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X,
    eval_add,eval_mul,eval_C,eval_X,Polynomial.coe_evalRingHom] at van
  have c0 := CharTwo.add_self_eq_zero (D.f1.eval P*P.derivative)
  linear_combination van-c0


end ProximityPrize.SubmissionBinaryLower.B6407OffPlaneTangent

end Merged_OffPlaneSeedTangent6407

-- merged module TangentInterpolation6407
section Merged_TangentInterpolation6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407TangentInterpolation

open Polynomial B6401ContactKerD B6407GradedTailSource B6407GradedTailInterpolation
open B6407GradedTailBox B6407OffPlaneTangent BCHKSSubstitutionVanish
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 5500
set_option Elab.async false
local notation (priority := high) "X" => Polynomial.X

def ordinaryCost (m q T : ℕ) : ℕ :=
  ∑ j : Fin m,(m-j.val)*(T-q*j.val+1)

def markedCost (m T : ℕ) : ℕ :=
  ∑ k : Fin m,(k.val+1)*(T+1)

def multiplierGain (m r T H : ℕ) : ℕ :=
  ∑ k : Fin m,if r*(m-k.val)≤k.val then
    (k.val-r*(m-k.val)+1)*(T-H*(m-k.val)+1) else 0

private theorem filtered_sum {ι : Type*} [Fintype ι] (p : ι→Prop) [DecidablePred p]
    (f : ι→ℕ) : (∑ i : {i // p i},f i.val)=∑ i : ι,if p i then f i else 0 := by
  let e := Equiv.sumCompl p
  have h := Fintype.sum_equiv e (fun s => Sum.elim (fun i : {i // p i} => f i.val)
    (fun _ : {i // ¬p i} => 0) s) (fun i => if p i then f i else 0) (by
      intro s
      cases s with
      | inl i => simp [e,Equiv.sumCompl_apply_inl,i.property]
      | inr i => simp [e,Equiv.sumCompl_apply_inr,i.property])
  simpa only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Finset.sum_const_zero,add_zero] using h

private theorem count_split {ι : Type*} [Fintype ι] (p : ι→Prop) [DecidablePred p]
    (f : ι→ℕ) :
    (∑ i : {i // ¬p i},f i.val)+(∑ i : {i // p i},f i.val)=∑ i,f i := by
  rw [filtered_sum,filtered_sum,←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by by_cases h : p i <;> simp [h]

variable {K : Type*} [Field K] [CharP K 2]

private noncomputable def initialLM (m : ℕ) : BiPoly (Polynomial K)→ₗ[K]Polynomial K[X] where
  toFun := fun p => initial p m
  map_add' a b := by
    simp only [initial,coeff_add,map_add,Finset.sum_add_distrib]
  map_smul' a b := by
    simp only [initial,Polynomial.coeff_smul,smul_monomial,Finset.smul_sum,RingHom.id_apply]

private theorem jet_box {w q W T d : ℕ} (v : Columns w q W T d→K)
    (x : K) (y : K[X]) (hy : y.natDegree≤q) (seed : q*d≤T) (k : ℕ) :
    InBox (initial (P64LineOrder.lineShift (poly v) x y) k) k T := by
  refine ⟨initial_degree _ _,?_⟩
  intro j
  rw [initial_coeff]
  split_ifs
  · exact (shifted_seed_cap v x y hy seed j (k-j)).trans (Nat.sub_le _ _)
  · simp

private theorem boxed_ext {D H : ℕ} {P Q : Polynomial K[X]}
    (p : InBox P D H) (q : InBox Q D H)
    (same : ∀ j : Fin (D+1),∀ a : Fin (H+1),(P.coeff j.val).coeff a.val=(Q.coeff j.val).coeff a.val) :
    P=Q := by
  apply Polynomial.ext
  intro j
  by_cases high : D<j
  · rw [coeff_eq_zero_of_natDegree_lt (p.1.trans_lt high),coeff_eq_zero_of_natDegree_lt (q.1.trans_lt high)]
  apply Polynomial.ext
  intro a
  by_cases h : H<a
  · rw [coeff_eq_zero_of_natDegree_lt ((p.2 j).trans_lt h),coeff_eq_zero_of_natDegree_lt ((q.2 j).trans_lt h)]
  exact same ⟨j,by omega⟩ ⟨a,by omega⟩

/-- Every jet below the marked site's ordinary order is inactive. -/
theorem inactive_below_marked_order (m r k : ℕ) (lt : k<m-m/(r+1)) :
    ¬r*(m-k)≤k := by
  intro le
  have km : k≤m := (lt.trans_le (Nat.sub_le _ _)).le
  have step : (m-k)*(r+1)≤m := by
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm (m-k) r]
    exact (Nat.add_le_add_right le _).trans_eq (Nat.add_sub_of_le km)
  have div : m-k≤m/(r+1) := (Nat.le_div_iff_mul_le (Nat.succ_pos r)).mpr step
  omega

/-- The ordinary equations are imposed on unmarked points. At each marked
point every tangent jet below order m is a multiple of the required power. -/
theorem interpolate_with_marked_order {I : Type*} [Fintype I] [DecidableEq I] {w q W T d m r H : ℕ}
    (x : I→K) (y : I→K[X]) (hy : ∀ i,(y i).natDegree≤q)
    (E : Finset I) (tangent : I→Polynomial K[X])
    (nonzero : ∀ i∈E,tangent i≠0) (bounded : ∀ i∈E,InBox (tangent i) r H)
    (span : w*d≤W) (seed : q*d≤T) (height : H*m≤T)
    (fee : Fintype.card {i : I // i∉E}*ordinaryCost m q T+E.card*markedCost m T <
      Fintype.card (Columns w q W T d)+E.card*multiplierGain m r T H) :
    ∃ G : BiPoly (Polynomial K),G≠0 ∧ G.natDegree≤d ∧
      (∀ j i,((G.coeff j).coeff i).natDegree≤T) ∧
      (∀ z (P : K[X]),P.natDegree≤w → (triEval G z P).natDegree≤W) ∧
      (∀ i∉E,P64LineOrder.OrdGE G (x i) (y i) m) ∧
      (∀ i∈E,P64LineOrder.OrdGE G (x i) (y i) (m-m/(r+1))) ∧
      ∀ i∈E,∀ k<m,(tangent i)^(m-k)∣initial (P64LineOrder.lineShift G (x i) (y i)) k := by
  classical
  let C₀ := Columns w q W T d
  let good := {i : I // i∉E}
  let active (k : Fin m) := r*(m-k.val)≤k.val
  let low := {k : Fin m // ¬active k}
  let high := {k : Fin m // active k}
  let L := E × high
  let R₀ := OrdRows (fun _ : good => m) q T
  let R₁ := Σ ik : E × low, Box ik.2.val.val T
  let shifted (i : I) : (C₀→K)→ₗ[K]BiPoly (Polynomial K) :=
    (P64C6Flat.lineShiftLM (x i) (y i)).comp (polyLinear w q W T d)
  let O : (C₀→K)→ₗ[K]((R₀ ⊕ R₁)→K) :=
    { toFun := fun v row => match row with
        | .inl ⟨i,j,k,a⟩ => (((shifted i.val v).coeff j.val).coeff k.val).coeff a.val
        | .inr ⟨ik,j,a⟩ => ((initial (shifted ik.1.val v) ik.2.val.val).coeff j.val).coeff a.val
      map_add' := fun u v => by
        funext row
        rcases row with ⟨i,j,k,a⟩|⟨ik,j,a⟩
        · simp only [map_add,coeff_add,Pi.add_apply]
        · simp only [map_add,initial,coeff_add,Finset.sum_add_distrib,Pi.add_apply]
      map_smul' := fun b v => by
        funext row
        rcases row with ⟨i,j,k,a⟩|⟨ik,j,a⟩
        · simp only [map_smul,Polynomial.coeff_smul,Pi.smul_apply,RingHom.id_apply]
        · change (((initialLM ik.2.val.val) (shifted ik.1.val (b • v))).coeff j.val).coeff a.val =
            b • (((initialLM ik.2.val.val) (shifted ik.1.val v)).coeff j.val).coeff a.val
          simp only [map_smul,Polynomial.coeff_smul,RingHom.id_apply] }
  let k (j : L) := j.2.val.val
  let d₁ (j : L) := r*(m-k j)
  let h₁ (j : L) := H*(m-k j)
  let D (j : L) := k j-d₁ j
  let ZH (j : L) := T-h₁ j
  let jet (j : L) := (initialLM (k j)).comp (shifted j.1.val)
  let tail (j : L) := (tangent j.1.val)^(m-k j)
  have dx (j : L) : D j+d₁ j=k j := Nat.sub_add_cancel j.2.property
  have hx (j : L) : ZH j+h₁ j=T :=
    Nat.sub_add_cancel ((Nat.mul_le_mul_left H (Nat.sub_le _ _)).trans height)
  have hcap (j : L) : InBox (tail j) (d₁ j) (h₁ j) := by
    simpa only [tail,d₁,h₁,mul_comm] using box_pow (bounded j.1.val j.1.property) (m-k j)
  have jcap (j : L) (v : C₀→K) : InBox (jet j v) (D j+d₁ j) (ZH j+h₁ j) := by
    rw [dx,hx]
    exact jet_box v (x j.1.val) (y j.1.val) (hy j.1.val) seed (k j)
  have card₀ : Fintype.card R₀=Fintype.card good*ordinaryCost m q T := by
    rw [ord_row_count]
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,ordinaryCost]
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => (m-j)*(T-q*j+1)) m]
  have card₁ : Fintype.card R₁=E.card*(∑ j : low,(j.val.val+1)*(T+1)) := by
    simp only [R₁,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin,Fintype.sum_prod_type,
      Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,Fintype.card_coe]
  have cost : (∑ j : L,(D j+d₁ j+1)*(ZH j+h₁ j+1))=
      E.card*(∑ j : high,(j.val.val+1)*(T+1)) := by
    simp only [dx,hx,k,L,Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,
      nsmul_eq_mul,Nat.cast_id,Fintype.card_coe]
  have gain : (∑ j : L,(D j+1)*(ZH j+1))=E.card*multiplierGain m r T H := by
    simp only [D,ZH,d₁,h₁,k,L,Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,
      nsmul_eq_mul,Nat.cast_id,Fintype.card_coe,multiplierGain]
    exact congrArg (E.card*·) (filtered_sum active
      (fun j : Fin m => (j.val-r*(m-j.val)+1)*(T-H*(m-j.val)+1)))
  have sc : Fintype.card (R₀⊕R₁)+(∑ j : L,(D j+d₁ j+1)*(ZH j+h₁ j+1)) <
      Fintype.card C₀+(∑ j : L,(D j+1)*(ZH j+1)) := by
    rw [Fintype.card_sum,card₀,card₁,cost,gain,add_assoc,←Nat.mul_add,count_split active (fun j : Fin m => (j.val+1)*(T+1))]
    exact fee
  obtain ⟨u,un,oo,jj⟩ := exists_interpolant_with_tail_boxes O jet tail D ZH d₁ h₁
    (fun j => pow_ne_zero _ (nonzero _ j.1.property)) hcap jcap sc
  have low_zero (i : I) (hi : i∈E) (l : ℕ) (lm : l<m) (ac : ¬r*(m-l)≤l) :
      initial (P64LineOrder.lineShift (poly u) (x i) (y i)) l=0 := by
    let t : Fin m := ⟨l,lm⟩
    apply boxed_ext (jet_box u (x i) (y i) (hy i) seed l) (by constructor <;> simp)
    intro j b
    have row := congrFun oo (.inr ⟨(⟨i,hi⟩,⟨t,ac⟩),j,b⟩)
    change ((initial (P64LineOrder.lineShift (poly u) (x i) (y i)) l).coeff j.val).coeff b.val=0 at row
    simpa only [coeff_zero] using row
  have zero : poly (0 : C₀→K)=0 := (polyLinear w q W T d).map_zero
  refine ⟨poly u,fun h => un (poly_injective w q W T d (h.trans zero.symm)),poly_degree u,
    (poly_solve_degrees u span).1,?_,?_,?_,?_⟩
  · intro z P pd
    exact BCHKSSubstitutionVanish.triEval_natDegree_le_of_weighted_X_cap _ z P w W pd
      (poly_solve_degrees u span).2
  · intro i ni a j aj
    apply Polynomial.ext
    intro b
    rw [coeff_zero]
    by_cases big : T-q*j<b
    · exact coeff_eq_zero_of_natDegree_lt ((shifted_seed_cap u (x i) (y i) (hy i) seed j a).trans_lt big)
    · have jl : j<m := by omega
      have al : a<m-j := by omega
      have bl : b<T-q*j+1 := by omega
      let jdx : R₀ := ⟨⟨i,ni⟩,⟨j,jl⟩,⟨a,al⟩,⟨b,bl⟩⟩
      exact congrFun oo (.inl jdx)
  · intro i hi a j small
    have z := low_zero i hi (a+j) (small.trans_le (Nat.sub_le _ _)) (inactive_below_marked_order m r (a+j) small)
    have e := congrArg (fun p : Polynomial K[X] => p.coeff j) z
    rw [initial_coeff,if_pos (by omega : j≤a+j),show a+j-j=a by omega,coeff_zero] at e
    exact e
  · intro i hi l lm
    let t : Fin m := ⟨l,lm⟩
    by_cases ac : active t
    · exact jj (⟨⟨i,hi⟩,⟨t,ac⟩⟩ : L)
    · rw [low_zero i hi l lm ac]
      exact dvd_zero _

/-- The ordinary equations are imposed on unmarked points. At each marked
point every tangent jet below order m is a multiple of the required power. -/
theorem interpolate_with_variable_orders {I : Type*} [Fintype I] [DecidableEq I] {w q W T d m H : ℕ}
    (x : I→K) (y : I→K[X]) (hy : ∀ i,(y i).natDegree≤q)
    (E : Finset I) (r : I→ℕ) (tangent : I→Polynomial K[X])
    (nonzero : ∀ i∈E,tangent i≠0) (bounded : ∀ i∈E,InBox (tangent i) (r i) H)
    (span : w*d≤W) (seed : q*d≤T) (height : H*m≤T)
    (fee : Fintype.card {i : I // i∉E}*ordinaryCost m q T+E.card*markedCost m T <
      Fintype.card (Columns w q W T d)+(∑ i : E,multiplierGain m (r i.val) T H)) :
    ∃ G : BiPoly (Polynomial K),G≠0 ∧ G.natDegree≤d ∧
      (∀ j i,((G.coeff j).coeff i).natDegree≤T) ∧
      (∀ z (P : K[X]),P.natDegree≤w → (triEval G z P).natDegree≤W) ∧
      (∀ i∉E,P64LineOrder.OrdGE G (x i) (y i) m) ∧
      (∀ i∈E,P64LineOrder.OrdGE G (x i) (y i) (m-m/(r i+1))) ∧
      ∀ i∈E,∀ k<m,(tangent i)^(m-k)∣initial (P64LineOrder.lineShift G (x i) (y i)) k := by
  classical
  let C₀ := Columns w q W T d
  let good := {i : I // i∉E}
  let active (i : E) (k : Fin m) := r i.val*(m-k.val)≤k.val
  let low (i : E) := {k : Fin m // ¬active i k}
  let high (i : E) := {k : Fin m // active i k}
  let L := Σ i : E,high i
  let R₀ := OrdRows (fun _ : good => m) q T
  let R₁ := Σ ik : (Σ i : E,low i), Box ik.2.val.val T
  let shifted (i : I) : (C₀→K)→ₗ[K]BiPoly (Polynomial K) :=
    (P64C6Flat.lineShiftLM (x i) (y i)).comp (polyLinear w q W T d)
  let O : (C₀→K)→ₗ[K]((R₀ ⊕ R₁)→K) :=
    { toFun := fun v row => match row with
        | .inl ⟨i,j,k,a⟩ => (((shifted i.val v).coeff j.val).coeff k.val).coeff a.val
        | .inr ⟨ik,j,a⟩ => ((initial (shifted ik.1.val v) ik.2.val.val).coeff j.val).coeff a.val
      map_add' := fun u v => by
        funext row
        rcases row with ⟨i,j,k,a⟩|⟨ik,j,a⟩
        · simp only [map_add,coeff_add,Pi.add_apply]
        · simp only [map_add,initial,coeff_add,Finset.sum_add_distrib,Pi.add_apply]
      map_smul' := fun b v => by
        funext row
        rcases row with ⟨i,j,k,a⟩|⟨ik,j,a⟩
        · simp only [map_smul,Polynomial.coeff_smul,Pi.smul_apply,RingHom.id_apply]
        · change (((initialLM ik.2.val.val) (shifted ik.1.val (b • v))).coeff j.val).coeff a.val =
            b • (((initialLM ik.2.val.val) (shifted ik.1.val v)).coeff j.val).coeff a.val
          simp only [map_smul,Polynomial.coeff_smul,RingHom.id_apply] }
  let k (j : L) := j.2.val.val
  let d₁ (j : L) := r j.1.val*(m-k j)
  let h₁ (j : L) := H*(m-k j)
  let D (j : L) := k j-d₁ j
  let ZH (j : L) := T-h₁ j
  let jet (j : L) := (initialLM (k j)).comp (shifted j.1.val)
  let tail (j : L) := (tangent j.1.val)^(m-k j)
  have dx (j : L) : D j+d₁ j=k j := Nat.sub_add_cancel j.2.property
  have hx (j : L) : ZH j+h₁ j=T :=
    Nat.sub_add_cancel ((Nat.mul_le_mul_left H (Nat.sub_le _ _)).trans height)
  have hcap (j : L) : InBox (tail j) (d₁ j) (h₁ j) := by
    simpa only [tail,d₁,h₁,mul_comm] using box_pow (bounded j.1.val j.1.property) (m-k j)
  have jcap (j : L) (v : C₀→K) : InBox (jet j v) (D j+d₁ j) (ZH j+h₁ j) := by
    rw [dx,hx]
    exact jet_box v (x j.1.val) (y j.1.val) (hy j.1.val) seed (k j)
  have card₀ : Fintype.card R₀=Fintype.card good*ordinaryCost m q T := by
    rw [ord_row_count]
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,ordinaryCost]
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => (m-j)*(T-q*j+1)) m]
  have card₁ : Fintype.card R₁=∑ i : E,∑ j : low i,(j.val.val+1)*(T+1) := by
    simp only [R₁,Fintype.card_sigma,Fintype.sum_sigma,Fintype.card_prod,Fintype.card_fin]
  have cost : (∑ j : L,(D j+d₁ j+1)*(ZH j+h₁ j+1))=
      ∑ i : E,∑ j : high i,(j.val.val+1)*(T+1) := by
    simp only [dx,hx,k,L,Fintype.sum_sigma]
  have gain : (∑ j : L,(D j+1)*(ZH j+1))=∑ i : E,multiplierGain m (r i.val) T H := by
    simp only [D,ZH,d₁,h₁,k,L,Fintype.sum_sigma,multiplierGain]
    apply Finset.sum_congr rfl
    intro i _
    exact filtered_sum (active i)
      (fun j : Fin m => (j.val-r i.val*(m-j.val)+1)*(T-H*(m-j.val)+1))
  have total : (∑ i : E,∑ j : low i,(j.val.val+1)*(T+1))+
      (∑ i : E,∑ j : high i,(j.val.val+1)*(T+1))=E.card*markedCost m T := by
    rw [←Finset.sum_add_distrib]
    have eq : (∑ i : E,((∑ j : low i,(j.val.val+1)*(T+1))+(∑ j : high i,(j.val.val+1)*(T+1)))) =
        ∑ _i : E,∑ j : Fin m,(j.val+1)*(T+1) := by
      exact Finset.sum_congr rfl (fun i _ => count_split (active i) (fun j => (j.val+1)*(T+1)))
    rw [eq]
    simp only [markedCost,Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul,Nat.cast_id]
  have sc : Fintype.card (R₀⊕R₁)+(∑ j : L,(D j+d₁ j+1)*(ZH j+h₁ j+1)) <
      Fintype.card C₀+(∑ j : L,(D j+1)*(ZH j+1)) := by
    rw [Fintype.card_sum,card₀,card₁,cost,gain,add_assoc,total]
    exact fee
  obtain ⟨u,un,oo,jj⟩ := exists_interpolant_with_tail_boxes O jet tail D ZH d₁ h₁
    (fun j => pow_ne_zero _ (nonzero _ j.1.property)) hcap jcap sc
  have low_zero (i : I) (hi : i∈E) (l : ℕ) (lm : l<m) (ac : ¬r i*(m-l)≤l) :
      initial (P64LineOrder.lineShift (poly u) (x i) (y i)) l=0 := by
    let t : Fin m := ⟨l,lm⟩
    apply boxed_ext (jet_box u (x i) (y i) (hy i) seed l) (by constructor <;> simp)
    intro j b
    have row := congrFun oo (.inr ⟨⟨⟨i,hi⟩,⟨t,ac⟩⟩,j,b⟩)
    change ((initial (P64LineOrder.lineShift (poly u) (x i) (y i)) l).coeff j.val).coeff b.val=0 at row
    simpa only [coeff_zero] using row
  have zero : poly (0 : C₀→K)=0 := (polyLinear w q W T d).map_zero
  refine ⟨poly u,fun h => un (poly_injective w q W T d (h.trans zero.symm)),poly_degree u,
    (poly_solve_degrees u span).1,?_,?_,?_,?_⟩
  · intro z P pd
    exact BCHKSSubstitutionVanish.triEval_natDegree_le_of_weighted_X_cap _ z P w W pd
      (poly_solve_degrees u span).2
  · intro i ni a j aj
    apply Polynomial.ext
    intro b
    rw [coeff_zero]
    by_cases big : T-q*j<b
    · exact coeff_eq_zero_of_natDegree_lt ((shifted_seed_cap u (x i) (y i) (hy i) seed j a).trans_lt big)
    · have jl : j<m := by omega
      have al : a<m-j := by omega
      have bl : b<T-q*j+1 := by omega
      let jdx : R₀ := ⟨⟨i,ni⟩,⟨j,jl⟩,⟨a,al⟩,⟨b,bl⟩⟩
      exact congrFun oo (.inl jdx)
  · intro i hi a j small
    have z := low_zero i hi (a+j) (small.trans_le (Nat.sub_le _ _)) (inactive_below_marked_order m (r i) (a+j) small)
    have e := congrArg (fun p : Polynomial K[X] => p.coeff j) z
    rw [initial_coeff,if_pos (by omega : j≤a+j),show a+j-j=a by omega,coeff_zero] at e
    exact e
  · intro i hi l lm
    let t : Fin m := ⟨l,lm⟩
    by_cases ac : active ⟨i,hi⟩ t
    · exact jj (⟨⟨i,hi⟩,⟨t,ac⟩⟩ : L)
    · rw [low_zero i hi l lm ac]
      exact dvd_zero _

/-- The ordinary equations are imposed on unmarked points. At each marked
point every tangent jet below order m is a multiple of the required power. -/
theorem interpolate {I : Type*} [Fintype I] [DecidableEq I] {w q W T d m r H : ℕ}
    (x : I→K) (y : I→K[X]) (hy : ∀ i,(y i).natDegree≤q)
    (E : Finset I) (tangent : I→Polynomial K[X])
    (nonzero : ∀ i∈E,tangent i≠0) (bounded : ∀ i∈E,InBox (tangent i) r H)
    (span : w*d≤W) (seed : q*d≤T) (height : H*m≤T)
    (fee : Fintype.card {i : I // i∉E}*ordinaryCost m q T+E.card*markedCost m T <
      Fintype.card (Columns w q W T d)+E.card*multiplierGain m r T H) :
    ∃ G : BiPoly (Polynomial K),G≠0 ∧ G.natDegree≤d ∧
      (∀ j i,((G.coeff j).coeff i).natDegree≤T) ∧
      (∀ z (P : K[X]),P.natDegree≤w → (triEval G z P).natDegree≤W) ∧
      (∀ i∉E,P64LineOrder.OrdGE G (x i) (y i) m) ∧
      ∀ i∈E,∀ k<m,(tangent i)^(m-k)∣initial (P64LineOrder.lineShift G (x i) (y i)) k := by
  obtain ⟨G,ne,degree,seedCap,spatial,ordinary,_,jets⟩ :=
    interpolate_with_marked_order x y hy E tangent nonzero bounded span seed height fee
  exact ⟨G,ne,degree,seedCap,spatial,ordinary,jets⟩

end ProximityPrize.SubmissionBinaryLower.B6407TangentInterpolation

end Merged_TangentInterpolation6407

-- merged module TangentCapture6407
section Merged_TangentCapture6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407TangentInterpolation

open Polynomial B6401ContactKerD BCHKSSubstitutionVanish B6407OffPlaneTangent
open B6407GradedTailRoot (local_tail_root)
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5500
set_option Elab.async false
local notation (priority := high) "X" => Polynomial.X

private theorem swapped_eval {K : Type*} [Field K] (G : BiPoly (Polynomial K))
    (z : K) (P : K[X]) :
    (Polynomial.Bivariate.swap G).eval₂
        (eval₂RingHom (Polynomial.C.comp (evalRingHom z)) P) X = triEval G z P := by
  induction G using Polynomial.induction_on' with
  | add p q pih qih =>
    rw [map_add,eval₂_add,pih,qih]
    simp [triEval]
  | monomial j p =>
    induction p using Polynomial.induction_on' with
    | add a b ah bh =>
      rw [map_add, map_add, eval₂_add,ah,bh]
      simp [triEval]
    | monomial i a =>
      rw [Polynomial.Bivariate.swap_monomial_monomial]
      simp only [triEval,specializeZ,Polynomial.map_monomial,Polynomial.coe_mapRingHom,
        Polynomial.eval_monomial,Polynomial.eval₂_monomial,Polynomial.coe_eval₂RingHom,RingHom.comp_apply]
      rw [←C_mul_X_pow_eq_monomial]
      ac_rfl

private theorem coeff_swap {R : Type*} [CommRing R] (P : Polynomial R[X]) (a b : ℕ) :
    ((Polynomial.Bivariate.swap P).coeff a).coeff b=(P.coeff b).coeff a := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add,coeff_add,hp,hq]
  | monomial j p =>
    induction p using Polynomial.induction_on' with
    | add u v hu hv => simp only [map_add,coeff_add,hu,hv]
    | monomial i c =>
      rw [Polynomial.Bivariate.swap_monomial_monomial]
      simp only [coeff_monomial,Finsupp.single_apply]
      by_cases a=i <;> by_cases b=j <;> simp [*,eq_comm]


private noncomputable def spatialBlow {K : Type*} [Field K]
    (G : BiPoly (Polynomial K)) : BiPoly (Polynomial K) :=
  G.comp (C (X : Polynomial K[X])*X)

private theorem coeff_spatialBlow {K : Type*} [Field K] (G : BiPoly (Polynomial K)) (j : ℕ) :
    (spatialBlow G).coeff j=X^j*G.coeff j := by
  unfold spatialBlow
  rw [comp_C_mul_X_coeff,mul_comm]

private theorem initial_jet {K : Type*} [Field K] (G : BiPoly (Polynomial K)) (n : ℕ) :
    (Polynomial.Bivariate.swap (spatialBlow G)).coeff n=initial G n := by
  apply Polynomial.ext
  intro j
  rw [coeff_swap,coeff_spatialBlow,coeff_X_pow_mul',initial_coeff]

private theorem evaluate_blow {K : Type*} [Field K] (G : BiPoly (Polynomial K)) (z : K) (V : K[X]) :
    triEval (spatialBlow G) z V=triEval G z (X*V) := by
  simp only [triEval,specializeZ,spatialBlow,Polynomial.map_comp,Polynomial.map_mul,Polynomial.map_C,
    Polynomial.map_X,Polynomial.coe_mapRingHom,eval_comp,eval_mul,eval_C,eval_X]

theorem tangent_fit_root {K : Type*} [Field K] (G : BiPoly (Polynomial K)) (x z : K)
    (y P : K[X]) (g : Polynomial K[X]) (m : ℕ)
    (fit : P.eval x=y.eval z)
    (root : (g.map (evalRingHom z)).eval ((taylor x P).coeff 1)=0)
    (jets : ∀ k<m,g^(m-k)∣initial (P64LineOrder.lineShift G x y) k) :
    (X-C x)^m∣triEval G z P := by
  have candidate : (taylor x P-C (y.eval z)).eval 0=0 := by simp [taylor_eval,fit]
  obtain ⟨V,eV⟩ := X_dvd_iff.mpr (by simpa only [coeff_zero_eq_eval_zero] using candidate)
  have v : V.eval 0=(taylor x P).coeff 1 := by
    have t := congrArg (fun p : K[X] => p.coeff 1) eV
    rw [coeff_sub,coeff_C,if_neg (by decide : (1:ℕ)≠0),sub_zero] at t
    have eq : (X*V).coeff 1=V.coeff 0 := by simpa only [Nat.zero_add] using coeff_X_mul V 0
    rwa [eq,coeff_zero_eq_eval_zero,eq_comm] at t
  let phi : Polynomial K[X]→+*K[X] := eval₂RingHom (Polynomial.C.comp (evalRingHom z)) V
  have rt : (X : K[X])∣phi g := by
    apply Polynomial.X_dvd_iff.mpr
    have ep : phi g=((g.map (evalRingHom z)).map Polynomial.C).eval V := by
      dsimp only [phi]
      rw [Polynomial.coe_eval₂RingHom,eval₂_eq_eval_map,map_map]
    rw [ep,coeff_zero_eq_eval_zero]
    have ev := Polynomial.eval_map_apply (p:=(g.map (evalRingHom z)).map
      (Polynomial.C : K→+*K[X])) (evalRingHom (0:K)) V
    have mm : (((g.map (evalRingHom z)).map (Polynomial.C : K→+*K[X])).map (evalRingHom 0)) =
        (g.map (evalRingHom z)) := by
      have e : (evalRingHom (0:K)).comp (Polynomial.C : K→+*K[X])=RingHom.id K := by ext a; simp
      rw [map_map,e,Polynomial.map_id]
    rw [mm,Polynomial.coe_evalRingHom] at ev
    rw [←ev,v]
    exact root
  let Q := P64LineOrder.lineShift G x y
  have jet (k : ℕ) (km : k<m) : g^(m-k)∣(Polynomial.Bivariate.swap (spatialBlow Q)).coeff k := by
    rw [initial_jet]
    exact jets k km
  have h := local_tail_root (Polynomial.Bivariate.swap (spatialBlow Q)) phi X g m rt jet
  change (X:K[X])^m∣(Polynomial.Bivariate.swap (spatialBlow Q)).eval₂
    (eval₂RingHom (Polynomial.C.comp (evalRingHom z)) V) X at h
  rw [swapped_eval,evaluate_blow] at h
  have eq := specializeZ_shift G (C x) y z
  rw [eval_C] at eq
  have comp_eq := comp_eval_eq_shift_eval_tail (specializeZ G z) P x (y.eval z)
  rw [←eq] at comp_eq
  have comp : (triEval G z P).comp (X+C x)=triEval Q z (X*V) := by
    rw [←eV,taylor_apply]
    exact comp_eq
  rw [←comp] at h
  let psi : K[X]→+*K[X] := compRingHom (X-C x)
  have hd := _root_.map_dvd psi h
  change (X^m).comp (X-C x)∣((triEval G z P).comp (X+C x)).comp (X-C x) at hd
  simpa only [pow_comp,X_comp,comp_assoc,add_comp,C_comp,sub_add_cancel,comp_X] using hd

/-- Fit sites contribute order m in either chart. The strict fit load then
forces the ordinary interpolation equation on the original graph. -/
theorem capture {K I : Type*} [Field K] (x : I↪K) (y : I→K[X])
    (G : BiPoly (Polynomial K)) (z : K) (P : K[X]) (m W : ℕ) (fit E : Finset I)
    (g : I→Polynomial K[X])
    (agree : ∀ i∈fit,P.eval (x i)=(y i).eval z)
    (ord : ∀ i∉E,P64LineOrder.OrdGE G (x i) (y i) m)
    (jets : ∀ i∈E,∀ k<m,(g i)^(m-k)∣initial (P64LineOrder.lineShift G (x i) (y i)) k)
    (tan : ∀ i∈E,i∈fit → ((g i).map (evalRingHom z)).eval ((taylor (x i) P).coeff 1)=0)
    (degree : (triEval G z P).natDegree≤W) (load : W<m*fit.card) :
    triEval G z P=0 := by
  classical
  by_contra ne
  have div (i : I) (hi : i∈fit) : (X-C (x i))^m∣triEval G z P := by
    by_cases mark : i∈E
    · exact tangent_fit_root G (x i) z (y i) P (g i) m (agree i hi) (tan i mark hi) (jets i mark)
    · exact (le_rootMultiplicity_iff ne).mp
        (P64LineOrder.le_rootMultiplicity_triEval G (x i) z (y i) P m
          (ord i mark) (agree i hi) ne)
  have cap := (B6407Table4Common.sum_ord_le_natDegree_of_dvd fit x x.injective
    (triEval G z P) ne (fun _ => m) div).trans degree
  simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at cap
  exact (Nat.not_le_of_lt load) (by simpa only [Nat.mul_comm m] using cap)

end ProximityPrize.SubmissionBinaryLower.B6407TangentInterpolation

end Merged_TangentCapture6407
