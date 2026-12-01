import ProximityPrize.SubmissionBinaryLower.ExteriorNativePoints6407
import ProximityPrize.SubmissionBinaryLower.ExteriorIntegralFactor6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407ExteriorNative

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6401ContactKerD B6401QuotInterp B6402HardFactor B6402PrimarySystem B6402FibreSlice
open B6401FactorBound (cLiftZ)
open B6407HybridP64 (A linePow)
open B6407Table4Common B6407MixedRegular
open B6407PricedScalarProtocol (StressProfile StressList OutsideStressScalar)
open B6407ExteriorIncidence (LowFactorCap highCells high_arithmetic_cover)
open B6407HardScalarResidual (fits)
open B6407ScaledShearPullback (denominator)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X

private theorem native_irreducible {F : Type} [Field F] [CharP F 2] (P : ContactPoly F)
    (ir : Irreducible (constLift P)) : Irreducible P := by
  constructor
  · intro hu
    exact ir.not_isUnit (hu.map constLift)
  · intro b c e
    have q := congrArg constLift e
    rw [map_mul] at q
    rcases ir.isUnit_or_isUnit q with hb | hc
    · left
      have h := hb.map (mapCPoly (evalRingHom (0:F)))
      change IsUnit (evalZContact (constLift b) 0) at h
      rwa [constLift_spec] at h
    · right
      have h := hc.map (mapCPoly (evalRingHom (0:F)))
      change IsUnit (evalZContact (constLift c) 0) at h
      rwa [constLift_spec] at h

/-- Native stress geometry for any list with at least two witnesses. -/
theorem geometry_for_list {u : I→K} (F₀ : ContactPoly K) (f : Model u (fun _=>0) 1)
    (lift : f.F=cLiftZ F₀) (kind : StressProfile F₀ f)
    (res : resultant (F₀.coeff 0) (F₀.coeff 1) 5 4≠0)
    (S : Finset (K[X])) (size : 2≤S.card) (pd : ∀ P∈S,P.natDegree≤wY)
    (pa : ∀ P∈S,A≤(fits u P).card) (roots : ∀ P∈S,evalContact F₀ P=0) :
    ∃ l h n r : ℕ, (l,h,n,r)∈highCells ∧
      l≤(denominator ((F₀.coeff 1).coeff 4)).natDegree ∧
      (denominator ((F₀.coeff 1).coeff 4)).natDegree≤h ∧
      ∃ (ξ : Fin n↪L) (v : Fin n→L), Nonempty (ExteriorSites ι u F₀ ξ v) := by
  have interval := B6407PricedScalarProtocol.stress_denominator_interval lift kind
  obtain ⟨wf,two,_,regular⟩ := kind
  obtain ⟨P,hP,⟨syz⟩⟩ := native_syzygy F₀ f lift wf two res S size pd pa roots
  let D := makeData F₀ f lift wf res P (pd P hP) (pa P hP) (roots P hP)
  have DF : D.F=F₀ := makeData_factor F₀ f lift wf res P (pd P hP) (pa P hP) (roots P hP)
  have aEq : D.gj 2=(F₀.coeff 1).coeff 4 := by
    have e : D.f1.coeff 4=D.gj 2 := by simpa only [Fin.val_two] using D.f1_coeff_even 2
    rw [←e,KerD45Data.f1,DF]
  have regD : ∀ i,(D.gj 2).eval (BinaryIRSProfile.domain i)≠0 := by
    intro i
    rw [aEq]
    exact regular i
  obtain ⟨sites,card,props⟩ := common_exterior_points syz wf two regD
  obtain ⟨lo,hi,n,r,row,tl,th,ns,_⟩ := high_arithmetic_cover _ interval.1 interval.2
  rw [aEq] at card
  obtain ⟨siteSet,sub,exactN⟩ := Finset.exists_subset_card_eq (ns.trans card)
  let enum : Fin n ≃ siteSet :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_coe,exactN])
  let ξ : Fin n↪L := enum.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
  let v (j : Fin n) := exteriorOrdinate syz (ξ j)
  have chosen (j : Fin n) : ξ j∈sites := sub (enum j).property
  have apart (i : I) (j : Fin n) : ι (BinaryIRSProfile.domain i)≠ξ j :=
    (props (ξ j) (chosen j)).1 i
  let F := mapCPoly ι F₀
  let H := constLift F
  let fc : KerDIdx wY f.WF 1 → Polynomial L := fun e => (f.fc e).map ι
  have lift' : f.F=constLift F₀ := lift
  have eq : H=∑ e,cC (fc e)*kerDBasisPoly e.val := by
    change constLift (mapCPoly ι F₀)=_
    rw [double_lift,←lift',f.eq]
    exact transported_coords ι f.fc
  have flat₀ : contactDeriv F₀=0 := by
    have t := congrArg (fun G => evalZContact G 0) f.invariant
    rw [lift',←mapCPoly_contact,constLift_spec] at t
    simpa [evalZContact] using t
  have fl : F₀.natDegree=1 := by
    rw [←mapCPoly_slope _ C_injective F₀,←lift']
    exact f.slope
  have fd (j : ℕ) : ((constLift F₀).coeff j).natDegree=(F₀.coeff j).natDegree :=
    mapCPoly_coeff_degree _ C_injective _ _
  have quart : (F₀.coeff 1).natDegree=4 := by rw [←fd,←lift',f.quartic]
  have f0 : (F₀.coeff 0).natDegree≤5 := by rw [←fd,←lift']; exact f.degree 0
  have irreducible : Irreducible F := closure_irreducible F₀
    (native_irreducible _ (lift' ▸ f.irreducible)) fl f0 quart.le res
  have hLin : H.natDegree=1 := (mapCPoly_slope _ C_injective F).trans
    ((mapCPoly_slope _ ι.injective F₀).trans fl)
  have hInv : contactDeriv H=0 := by
    change contactDeriv (constLift (mapCPoly ι F₀))=0
    rw [←mapCPoly_contact,←mapCPoly_contact,flat₀,map_zero,map_zero]
  have hQuart : (H.coeff 1).natDegree≤4 := by
    change ((constLift (mapCPoly ι F₀)).coeff 1).natDegree≤4
    rw [mapCPoly_coeff_degree _ C_injective,mapCPoly_coeff_degree _ ι.injective,quart]
  let x (i : I) := ι (BinaryIRSProfile.domain i)
  let y (i : I) := ι (u i)
  have base (i : I) : twOrdGE (localized (x i) (C (y i)) fc) 2 ∧
      (∃ a b,a+b=2 ∧ twCoeff (localized (x i) (C (y i)) fc) a b≠0) := by
    have source : B6402HybridP64.linePow u (fun _=>0) 1 i=C (u i) := by simp [B6402HybridP64.linePow]
    have o := f.ord i
    have ex := f.exactOrd i
    rw [source,two i] at o ex
    have tt := transported_order ι (BinaryIRSProfile.domain i) (u i) f.fc 2
    obtain ⟨p,q,pq,localNonzero⟩ := ex
    exact ⟨tt.1.mp o,⟨p,q,pq,(tt.2 p q).mp localNonzero⟩⟩
  let cI (i : I) := ι (((F₀.coeff 1).coeff 4).eval (BinaryIRSProfile.domain i))
  have qshape (i : I) : ordinateHom (x i) (C (y i)) (H.coeff 1)=monomial 4 (C (cI i)) := by
    have e := B6402OrderTwoFibres.form (by decide : 0<wY) (x i) (C (y i)) fc H eq
      (base i).1 hLin hInv hQuart
    change ordinateHom (x i) (C (y i)) (H.coeff 1)=
      monomial 4 ((ordinateHom (x i) (C (y i)) (H.coeff 1)).coeff 4) at e
    rw [B6402RegularWitness.top H _ _ hQuart] at e
    convert e using 2
    simp [B6402RegularWitness.quartic,H,F,x,cI,mapCPoly,coeff_map,eval_map_apply]
    rw [Polynomial.aeval_def,Polynomial.eval₂_eq_eval_map]
    exact (Polynomial.eval_map_apply (f:=ι) (p:=(F₀.coeff 1).coeff 4)
      (BinaryIRSProfile.domain i)).symm
  let cE (j : Fin n) := ((D.gj 1).map ι).eval (ξ j)
  have eshape (j : Fin n) : ordinateHom (ξ j) (C (v j)) (H.coeff 1)=monomial 2 (C (cE j)) := by
    have e := (props (ξ j) (chosen j)).2.2.1
    rw [DF] at e
    change ordinateHom (ξ j) (C (v j)) ((constLift F).coeff 1)=_
    rw [ordinate_constLift]
    change (taylor (v j) (pointFibre (F.coeff 1) (ξ j))).map C=_
    rw [e,Polynomial.map_monomial]
  have f0zero (j : Fin n) : (ordinateHom (ξ j) (C (v j)) (H.coeff 0)).coeff 0=0 := by
    have e := (props (ξ j) (chosen j)).2.1
    rw [DF] at e
    change (ordinateHom (ξ j) (C (v j)) ((constLift F).coeff 0)).coeff 0=0
    rw [ordinate_constLift,coeff_map,taylor_coeff_zero]
    change C ((pointFibre (F.coeff 0) (ξ j)).eval (v j))=0
    rw [e,map_zero]
  have exOrd (j : Fin n) : twOrdGE (localized (ξ j) (C (v j)) fc) 1 ∧
      (∃ a b,a+b=1 ∧ twCoeff (localized (ξ j) (C (v j)) fc) a b≠0) :=
    order_one_of_fibres (by decide) (ξ j) (v j) fc H eq hLin hInv hQuart (cE j)
      (props (ξ j) (chosen j)).2.2.2 (f0zero j) (eshape j)
  let combined : ExteriorSitesAt ι u F₀ ξ v f.WF := {
    apart := apart
    irreducible := irreducible
    fc := fc
    eq := eq
    ord := fun i => by cases i with
      | inl i => exact (base i).1
      | inr j => exact (exOrd j).1
    exactOrd := fun i => by cases i with
      | inl i => exact (base i).2
      | inr j => exact (exOrd j).2
    c := Sum.elim cI cE
    shape := fun i => by cases i with
      | inl i => exact qshape i
      | inr j => exact eshape j
    cne := fun i => by cases i with
      | inl i => exact fun e => regular i (ι.injective (e.trans (map_zero ι).symm))
      | inr j => exact (props (ξ j) (chosen j)).2.2.2 }
  have hf : ExteriorSites ι u F₀ ξ v := by
    unfold ExteriorSites
    rw [←wf]
    exact combined
  exact ⟨lo,hi,n,r,row,tl,th,ξ,v,⟨hf⟩⟩

theorem geometry_supplied : GeometrySupply ι := by
  intro u F₀ f lift kind res S size pd pa _ roots _ _
  exact geometry_for_list F₀ f lift kind res S size pd pa roots



theorem protocol_of_remaining (labels : B6407RectangularLabel.RemainingLabels)
    (otherScalar : OutsideStressScalar) :
    ProtocolClaim 6408 78705151 268435456 :=
  protocol_of_exterior_geometry ι geometry_supplied labels otherScalar

end ProximityPrize.SubmissionBinaryLower.B6407ExteriorNative
