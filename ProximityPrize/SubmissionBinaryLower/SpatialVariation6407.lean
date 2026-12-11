import ProximityPrize.SubmissionBinaryLower.SpatialStationary6407
set_option Elab.async false

-- merged module SpatialProtocol6407
section Merged_SpatialProtocol6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407SpatialStationary
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params hiding A
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor B6402MixedDegree
open B6407HybridP64 (A BadOn6407)
open B6401FactorBound (G_val cLiftZ evalZContact_cLiftZ)
open B6407Density BCHKSSubstitutionVanish
open B6407StationaryQuartic (Stationary)

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

private theorem caps {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (bound : wYZ q f.F≤1902) :
    testPoly (f.F.coeff 1)≠0 ∧ (testPoly (f.F.coeff 1)).natDegree≤4 ∧
      ∀ j i,(((testPoly (f.F.coeff 1)).coeff j).coeff i).natDegree≤3804 := by
  let h := f.F.coeff 1
  have hn : h≠0 := by
    intro e
    have hdeg : h.natDegree=4 := f.quartic
    rw [e,natDegree_zero] at hdeg
    omega
  have he : h.coeff 4≠0 := by
    have dh : h.natDegree=4 := f.quartic
    rw [←dh,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hn
  have ord : (C (h.coeff 4)*h).natDegree≤4 :=
    natDegree_mul_le.trans (by rw [natDegree_C,zero_add]; exact f.quartic.le)
  refine ⟨mul_ne_zero (C_ne_zero.mpr he) hn,ord,?_⟩
  intro j i
  change (((C (h.coeff 4)*h).coeff j).coeff i).natDegree≤3804
  rw [coeff_C_mul,coeff_mul]
  apply natDegree_sum_le_of_forall_le
  intro pair _
  exact natDegree_mul_le.trans (Nat.add_le_add
    (natDegree_Z_le_of_wYZ bound 1 4 pair.1) (natDegree_Z_le_of_wYZ bound 1 j pair.2))

private theorem ark_price {q : ℕ} (hq : q=1 ∨ q=2) :
    max (3804:ℚ) (B6407HybridP64.arklibBoundPowQ q 4 3804)≤(q*6000000000000000000:ℕ) := by
  rcases hq with rfl | rfl <;> decide +kernel

theorem spatial_labels {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2) (f : Model u₀ u₁ q)
    (lo : 5242874≤f.WF) (hi : f.WF<5872020) (seed : wYZ q f.F≤1902)
    (hs : SpatialStationary f) (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (deg : ∀ z∈S,(P z).natDegree≤wY) (many : ∀ z∈S,A≤(Az z).card)
    (agree : ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (bad : ∀ z∈S,BadOn6407 u₀ u₁ (Az z)) (gap : ∀ z∈S,G_val f.WF f.k (Az z)<22000) :
    S.card≤q*6000000000000000000 := by
  obtain ⟨ne,ord,H⟩ := caps f seed
  have qpos : 1≤q := by clear * - hq; omega
  have root z (hz : z∈S) :=
    vanish f lo hi hs z (P z) (Az z) (deg z hz) (many z hz) (agree z hz) (gap z hz)
  have found := B6407HybridP64.card_le_of_biPoly_pow u₀ u₁ q qpos (testPoly (f.F.coeff 1))
    4 3804 ne ord H S P Az deg root many agree bad
  exact (Nat.cast_le (α:=ℚ)).mp (found.trans (ark_price hq))

private theorem nonzero_slope_eval (F₀ : ContactPoly K)
    (lin : F₀.natDegree≤1) (deg0 : (F₀.coeff 0).natDegree≤5) (deg1 : (F₀.coeff 1).natDegree≤4)
    (res : resultant (F₀.coeff 0) (F₀.coeff 1) 5 4≠0)
    (P : K[X]) (van : evalContact F₀ P=0) : (F₀.coeff 1).eval P≠0 := by
  intro h1
  have e : F₀=C (F₀.coeff 0)+C (F₀.coeff 1)*(Polynomial.X : ContactPoly K) := by
    apply Polynomial.ext
    intro i
    rcases i with _|(_|i)
    · simp [coeff_mul_X]
    · simp [coeff_mul_X]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : F₀.natDegree < i+2)]
      simp [coeff_mul_X]
  have h0 : (F₀.coeff 0).eval P=0 := by
    conv at van => lhs; rw [e]
    simpa [evalContact, h1] using van
  let M : K[X] →+* RatFunc K := algebraMap K[X] (RatFunc K)
  apply res
  apply IsFractionRing.injective K[X] (RatFunc K)
  change M (resultant (F₀.coeff 0) (F₀.coeff 1) 5 4)=M 0
  rw [M.map_zero,←resultant_map_map (F₀.coeff 0) (F₀.coeff 1) 5 4 M]
  exact P64Resultant.fixed_resultant_eq_zero_of_common_root
    (P:=(F₀.coeff 0).map M) (H:=(F₀.coeff 1).map M) (m:=5) (n:=4) (y:=M P)
    (natDegree_map_le.trans deg0) (natDegree_map_le.trans deg1) (by decide)
    (by rw [Polynomial.eval_map_apply,h0,M.map_zero])
    (by rw [Polynomial.eval_map_apply,h1,M.map_zero])

theorem spatial_scalar_empty (u : I→K) (F₀ : ContactPoly K) (f : Model u (fun _=>0) 1)
    (lift : f.F=cLiftZ F₀) (lo : 5242874≤f.WF) (hi : (f.WF:ℚ)/wY<28/5)
    (res : resultant (F₀.coeff 0) (F₀.coeff 1) 5 4≠0) (hs : SpatialStationary f)
    (S : Finset (K[X])) (deg : ∀ P∈S,P.natDegree≤wY)
    (many : ∀ P∈S,A≤(B6407HardScalarResidual.fits u P).card)
    (van : ∀ P∈S,evalContact F₀ P=0)
    (gap : ∀ P∈S,G_val f.WF f.k (B6407HardScalarResidual.fits u P)<22000) : S=∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro P hP
  let T := B6407HardScalarResidual.fits u P
  have hhi : f.WF<5872020 := by
    norm_num [wY,div_lt_iff₀] at hi
    exact_mod_cast hi
  have fit : ∀ i∈T,P.eval (BinaryIRSProfile.domain i)=u i+(0:K)^1*0 := by
    intro i hi
    simpa only [mul_zero,add_zero] using (Finset.mem_filter.mp hi).2
  have zero := vanish f lo hhi hs 0 P T (deg P hP) (many P hP) fit (gap P hP)
  have eq : evalZContact f.F 0=F₀ := by rw [lift,evalZContact_cLiftZ]
  have cf (i : ℕ) : specializeZ (f.F.coeff i) 0=F₀.coeff i := by
    have e := congrArg (fun g : ContactPoly K => g.coeff i) eq
    simpa only [evalZContact,specializeZ,Polynomial.coeff_map,Polynomial.coe_mapRingHom] using e
  have sd (i : ℕ) : (F₀.coeff i).natDegree=(f.F.coeff i).natDegree := by
    rw [lift,cLiftZ,coeff_map]
    exact (natDegree_map_eq_of_injective (Polynomial.map_injective _ Polynomial.C_injective) _).symm
  have lin : F₀.natDegree≤1 := by
    have e : (cLiftZ F₀).natDegree=1 := lift ▸ f.slope
    rw [B6401FactorBound.cLiftZ_natDegree] at e
    exact e.le
  have a : (F₀.coeff 1).coeff 4≠0 := by
    have dh := (sd 1).trans f.quartic
    have nonzero : F₀.coeff 1≠0 := by intro e; simp [e] at dh
    rw [←dh,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr nonzero
  have b := nonzero_slope_eval F₀ lin ((sd 0).le.trans (f.degree 0)) ((sd 1).le.trans f.quartic.le)
    res P (van P hP)
  have ca : ((f.F.coeff 1).coeff 4).map (evalRingHom (0:K))=(F₀.coeff 1).coeff 4 := by
    have e := congrArg (fun p : BiPoly K => p.coeff 4) (cf 1)
    simpa only [specializeZ,Polynomial.coeff_map,Polynomial.coe_mapRingHom] using e
  have cb : triEval (f.F.coeff 1) 0 P=(F₀.coeff 1).eval P := by
    change (specializeZ (f.F.coeff 1) 0).eval P=(F₀.coeff 1).eval P
    rw [cf]
  rw [eval_test,ca,cb] at zero
  exact mul_ne_zero a b zero

end ProximityPrize.SubmissionBinaryLower.B6407SpatialStationary

end Merged_SpatialProtocol6407

-- merged module SpatialVariation6407
section Merged_SpatialVariation6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407SpatialStationary
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params hiding A
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor B6402MixedDegree
open B6407HybridP64 (A BadOn6407)
open B6401FactorBound (G_val cLiftZ)
open B6407Density
open B6407StationaryQuartic (Stationary)

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

def RemainingLabels : Prop :=
  ∀ {u₀ u₁ : I→K} {q : ℕ}, q=1 ∨ q=2 → ∀ f : Model u₀ u₁ q,
    5242874≤f.WF → f.WF<5872020 → wYZ q f.F≤1902 → mixed q f.F<106*q →
    B6407UniformProtocol.Outside f → Stationary f → ¬ SpatialStationary f →
    ∀ (S : Finset K) (P : K → K[X]) (Az : K → Finset I),
      (∀ z∈S,(P z).natDegree≤wY) →
      (∀ z∈S,evalContact (evalZContact f.F z) (P z)=0) →
      (∀ z∈S,A≤(Az z).card) →
      (∀ z∈S,∀ i,i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i) →
      (∀ z∈S,BadOn6407 u₀ u₁ (Az z)) →
      (∀ z∈S,G_val f.WF f.k (Az z)<22000) →
      (∀ z∈S,2*(f.WF:ℤ)-6*wY+2<density f.k (Az z)) →
      S.card≤q*6000000000000000000

def RemainingScalar : Prop :=
  ∀ (u : I → K) (F₀ : ContactPoly K) (f : Model u (fun _=>0) 1),
    f.F=cLiftZ F₀ → 5242874≤f.WF → (f.WF:ℚ)/wY<28/5 →
    resultant (F₀.coeff 0) (F₀.coeff 1) 5 4≠0 → B6407UniformProtocol.Outside f → ¬ SpatialStationary f →
    ∀ (S : Finset (K[X])), (∀ P∈S,P.natDegree≤wY) →
      (∀ P∈S,A≤(B6407HardScalarResidual.fits u P).card) →
      (∀ P∈S,evalContact F₀ P=0) →
      (∀ P∈S,G_val f.WF f.k (B6407HardScalarResidual.fits u P)<22000) →
      (∀ P∈S,2*(f.WF:ℤ)-6*wY+2<density f.k (B6407HardScalarResidual.fits u P)) →
      S.card≤91680

theorem labels_reduction (rest : RemainingLabels) : B6407StationaryQuartic.RemainingLabels := by
  intro u₀ u₁ q hq f lo hi seed ht outside stationary S P Az deg van many agree bad gap dense
  classical
  by_cases hs : SpatialStationary f
  · exact spatial_labels hq f lo hi seed hs S P Az deg many
      (fun z hz i hi => (agree z hz i).mp hi) bad gap
  · exact rest hq f lo hi seed ht outside stationary hs S P Az deg van many agree bad gap dense

private theorem scalar_reduction (rest : RemainingScalar) : B6407UniformProtocol.OutsideStrictScalar := by
  intro u F₀ f lift lo hi res outside S deg many van gap dense
  classical
  by_cases hs : SpatialStationary f
  · have e := spatial_scalar_empty u F₀ f lift lo hi res hs S deg many van gap
    rw [e,Finset.card_empty]
    decide
  · exact rest u F₀ f lift lo hi res outside hs S deg many van gap dense


end ProximityPrize.SubmissionBinaryLower.B6407SpatialStationary

end Merged_SpatialVariation6407
