import ProximityPrize.SubmissionBinaryLower.UniformNative6407
import ProximityPrize.SubmissionBinaryLower.HardScalarResidual6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407UniformFamily
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params hiding A
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6401PointSurplus (twOrdGE_evalZLocal_sum evalZContact_sum_kerD resY_f0_f1_ne_zero_of_irred_deg1)
open B6407HybridP64 (A linePow)
open B6401ListAndMCA (evalZBiPoly)
open B6401FactorBound (resultant_54_ne_zero card_evalZBiPoly_natDegree_lt_le card_evalZ_poly_eq_zero_le
  degZ_resultant_biPoly_le cLiftZ evalZContact_cLiftZ)
open B6407Table4Common B6402PrimarySystem
open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

private theorem no_retained_seed {u₀ u₁ : I → K} {q : ℕ} (f : B6402HardFactor.Model u₀ u₁ q)
    (wf : f.WF=5504986) (blocked : ∀ D : KerD45Data,D.k=f.k → D.W_F=5504986 → False)
    (z : K) (P : K[X]) (Az : Finset I)
    (deg : P.natDegree≤wY) (many : A≤Az.card)
    (fit : ∀ i∈Az,P.eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (van : evalContact (evalZContact f.F z) P=0)
    (quart : (evalZBiPoly (f.F.coeff 1) z).natDegree=4)
    (res : resultant (evalZBiPoly (f.F.coeff 0) z) (evalZBiPoly (f.F.coeff 1) z) 5 4≠0) : False := by
  let fc (e : KerDIdx wY f.WF 1) := (f.fc e).eval z
  have eq : evalZContact f.F z=∑ e,cC (fc e)*kerDBasisPoly e.1 := by
    rw [f.eq,evalZContact_sum_kerD]
  have coeff (j : ℕ) : (∑ e,cC (fc e)*kerDBasisPoly e.1).coeff j=evalZBiPoly (f.F.coeff j) z := by
    rw [←eq]
    simp only [evalZContact,evalZBiPoly,coeff_map,Polynomial.coe_mapRingHom]
  let D : KerD45Data := {
    W_F:=f.WF
    hWF_lo:=by rw [wf]; decide
    hWF_hi:=by rw [wf]; decide
    f_coord:=fc
    y:=fun i => u₀ i+z^q*u₁ i
    k:=f.k
    hvan:=fun i => by
      have h := twOrdGE_evalZLocal_sum (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc z (f.ord i)
      simpa only [B6407HybridP64.eval_linePow] using h
    P:=P
    hPdeg:=deg
    Az:=Az
    hAz_card:=many
    hagree:=fit
    hFvan:=by rw [←eq]; exact van
    hf1_deg:=by rw [coeff]; exact quart
    hRes_ne:=by rw [coeff 0,coeff 1]; exact res }
  exact blocked D rfl wf

/-- Only the degree-drop or resultant-drop seeds can host this uniform profile. -/
theorem labels_from_native_cut {u₀ u₁ : I → K} {q : ℕ} (f : B6402HardFactor.Model u₀ u₁ q)
    (wf : f.WF=5504986) (blocked : ∀ D : KerD45Data,D.k=f.k → D.W_F=5504986 → False)
    (seed : wYZ q f.F≤1755) (S : Finset K) (P : K → K[X]) (Az : K → Finset I)
    (deg : ∀ z∈S,(P z).natDegree≤wY) (many : ∀ z∈S,A≤(Az z).card)
    (fit : ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (van : ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0) : S.card≤17550 := by
  classical
  let f0 := f.F.coeff 0
  let f1 := f.F.coeff 1
  have one : f1.natDegree=4 := f.quartic
  have nonzero : f1≠0 := by
    change f.F.coeff 1≠0
    rw [←f.slope,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr f.irreducible.ne_zero
  obtain ⟨_,_,related⟩ := resY_f0_f1_ne_zero_of_irred_deg1 f.F f.lifted f.slope (by rw [f.quartic]; decide)
  rw [f.quartic] at related
  let R := resultant f0 f1 5 4
  have own : R≠0 := resultant_54_ne_zero (f.degree 0) one nonzero related
  have h0 : ∀ j a,((f0.coeff j).coeff a).natDegree≤1755 :=
    fun _ _ => natDegree_Z_le_of_wYZ seed 0 _ _
  have h1 : ∀ j a,((f1.coeff j).coeff a).natDegree≤1755 :=
    fun _ _ => natDegree_Z_le_of_wYZ seed 1 _ _
  let badDegree := S.filter fun z => (evalZBiPoly f1 z).natDegree≠4
  let badResult := S.filter fun z => R.map (evalRingHom z)=0
  have a : badDegree.card≤1755 := by
    simpa only [badDegree,one] using card_evalZBiPoly_natDegree_lt_le f1 nonzero h1 S
  have b : badResult.card≤9*1755 :=
    card_evalZ_poly_eq_zero_le R own (degZ_resultant_biPoly_le f0 f1 5 4 1755 h0 h1) S
  have sub : S⊆badDegree∪badResult := by
    intro z hz
    by_cases hg : (evalZBiPoly f1 z).natDegree=4
    · by_cases hr : R.map (evalRingHom z)=0
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz,hr⟩)
      · have e := resultant_map_map f0 f1 5 4 (Polynomial.mapRingHom (evalRingHom z))
        have res : resultant (evalZBiPoly f0 z) (evalZBiPoly f1 z) 5 4≠0 := by
          dsimp only [R] at hr
          rw [←Polynomial.coe_mapRingHom,←e] at hr
          simpa only [evalZBiPoly] using hr
        exact (no_retained_seed f wf blocked z (P z) (Az z) (deg z hz) (many z hz) (fit z hz) (van z hz) hg res).elim
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz,hg⟩)
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add a b))

theorem scalar_from_native_cut {u : I → K} (F₀ : ContactPoly K)
    (f : B6402HardFactor.Model u (fun _=>0) 1) (lift : f.F=cLiftZ F₀)
    (wf : f.WF=5504986) (blocked : ∀ D : KerD45Data,D.k=f.k → D.W_F=5504986 → False) (res : resultant (F₀.coeff 0) (F₀.coeff 1) 5 4≠0)
    (S : Finset (K[X])) (deg : ∀ P∈S,P.natDegree≤wY)
    (many : ∀ P∈S,A≤(B6407HardScalarResidual.fits u P).card)
    (van : ∀ P∈S,evalContact F₀ P=0) : S=∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro P hP
  have eq : evalZContact f.F 0=F₀ := by rw [lift,evalZContact_cLiftZ]
  have c (j : ℕ) : evalZBiPoly (f.F.coeff j) 0=F₀.coeff j := by
    have e := congrArg (fun g : ContactPoly K => g.coeff j) eq
    simpa only [evalZContact,evalZBiPoly,Polynomial.coeff_map,Polynomial.coe_mapRingHom] using e
  have degree : (evalZBiPoly (f.F.coeff 1) 0).natDegree=4 := by
    rw [c]
    have hdeg : (cLiftZ F₀).coeff 1=(f.F.coeff 1) := congrArg (fun g : ContactPoly (Polynomial K) => g.coeff 1) lift.symm
    have hh : ((cLiftZ F₀).coeff 1).natDegree=(F₀.coeff 1).natDegree := by
      unfold cLiftZ
      rw [coeff_map]
      exact natDegree_map_eq_of_injective (Polynomial.map_injective _ Polynomial.C_injective) _
    rw [hdeg,f.quartic] at hh
    exact hh.symm
  exact no_retained_seed f wf blocked 0 P (B6407HardScalarResidual.fits u P) (deg P hP) (many P hP)
    (fun i hi => by simpa only [mul_zero,add_zero] using (Finset.mem_filter.mp hi).2)
    (by rw [eq]; exact van P hP) degree (by rw [c 0,c 1]; exact res)

theorem labels_at_weight {u₀ u₁ : I → K} {q : ℕ} (f : B6402HardFactor.Model u₀ u₁ q)
    (uniform : ∀ i,f.k i=2) (wf : f.WF=5504986)
    (seed : wYZ q f.F≤1755) (S : Finset K) (P : K → K[X]) (Az : K → Finset I)
    (deg : ∀ z∈S,(P z).natDegree≤wY) (many : ∀ z∈S,A≤(Az z).card)
    (fit : ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (van : ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0) : S.card≤17550 :=
  labels_from_native_cut f wf (fun D eq w =>
    B6407UniformNative.exact_profile_impossible D (fun i => by rw [eq,uniform i]) w)
    seed S P Az deg many fit van

theorem scalar_empty_at_weight {u : I → K} (F₀ : ContactPoly K)
    (f : B6402HardFactor.Model u (fun _=>0) 1) (lift : f.F=cLiftZ F₀)
    (uniform : ∀ i,f.k i=2) (wf : f.WF=5504986) (res : resultant (F₀.coeff 0) (F₀.coeff 1) 5 4≠0)
    (S : Finset (K[X])) (deg : ∀ P∈S,P.natDegree≤wY)
    (many : ∀ P∈S,A≤(B6407HardScalarResidual.fits u P).card)
    (van : ∀ P∈S,evalContact F₀ P=0) : S=∅ :=
  scalar_from_native_cut F₀ f lift wf (fun D eq w =>
    B6407UniformNative.exact_profile_impossible D (fun i => by rw [eq,uniform i]) w)
    res S deg many van

end ProximityPrize.SubmissionBinaryLower.B6407UniformFamily
