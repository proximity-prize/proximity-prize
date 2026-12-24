-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.High008

set_option autoImplicit false
set_option Elab.async false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasScalar71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset Module Koala73.Geometry
open scoped Classical Pointwise
variable {K E L ι σ τ R S : Type} [Field K] [Field E] [Field L] [Algebra K E] [Algebra K L]
  [Algebra E L] [IsScalarTower K E L] [Fintype ι] [CommRing R] [CommRing S] [Algebra K R]
  [Algebra E S] [Algebra K S] [IsScalarTower K E S]
variable {A B : Submodule K R} {V : ι → Submodule K R}
variable (E) (π : R →ₐ[K] S)
theorem col_ker (ψ : R →ₐ[K] L) (A : Submodule K R) [Module.Finite K A] :
    col (RingHom.ker ψ) A = finrank K (A.map ψ.toLinearMap) := by
  have he : LinearMap.ker ψ.toLinearMap = (RingHom.ker ψ).restrictScalars K := by
    ext x; rfl
  have hi := image_rank A ψ.toLinearMap
  rw [he] at hi
  rw [col_eq];omega
theorem push_span (δ : S →ₐ[E] L) (A : Submodule K R) :
    (liftSystem E π A).map δ.toLinearMap =
      «over» E (A.map (((δ.restrictScalars K).comp π).toLinearMap)) := by
  rw [liftSystem,Submodule.map_span,«over»]
  congr 1
  ext x
  constructor
  · rintro ⟨_,⟨a,ha,rfl⟩,rfl⟩;exact ⟨a,ha,rfl⟩
  · rintro ⟨a,ha,rfl⟩;exact ⟨π a,⟨a,ha,rfl⟩,rfl⟩
def varied (K : Type) [Field K] {R : Type} [CommRing R] [Algebra K R] (x : R) :=
  Submodule.span K ({1,x} : Set R)
theorem varied_good (x : R) : Good (varied K x) := by
  exact ⟨Submodule.subset_span (by simp),Module.Finite.iff_fg.mpr (Submodule.fg_span (by simp))⟩
variable {θ : MvPolynomial ι K →ₐ[K] E} {z : ι → R}
theorem varied_map (ψ : R →ₐ[K] L)
    (h : ∀ i, ψ (z i) = algebraMap E L (θ (MvPolynomial.X i))) (i : ι) :
    (varied K (z i)).map ψ.toLinearMap = seed θ L i := by
  rw [varied,seed,cube_unit,Submodule.map_span,Submodule.map_span]
  simp only [Set.image_insert_eq,Set.image_singleton,AlgHom.toLinearMap_apply,map_one,h]
  rfl
theorem seed_col [Infinite K] (hm : RationalModel θ) (ψ : R →ₐ[K] L)
    (h : ∀ i, ψ (z i) = algebraMap E L (θ (MvPolynomial.X i)))
    (A : Submodule K R) [Module.Finite K A] :
    High (fun d => moves ((enumeration ι).map (fun i => varied K (z i))) (col (RingHom.ker ψ))
        (sheet (fun i => varied K (z i)) A d) =
      finrank E («over» E (A.map ψ.toLinearMap))) := by
  let V := fun i => varied K (z i)
  have : ∀ i, Module.Finite K (V i) := fun i => (varied_good (K:=K) (z i)).2
  have he : (fun d => col (RingHom.ker ψ) (sheet V A d)) =
      size (seed θ L) (A.map ψ.toLinearMap) := by
    funext d
    rw [col_ker ψ,size,sheet,sheet,Submodule.map_mul,map_piece]
    have hv : (fun i => (V i).map ψ.toLinearMap) = seed θ L := funext (varied_map E ψ h)
    rw [hv]
  have hh := scalar_size hm (A.map ψ.toLinearMap)
  rw [← he,moves_steps] at hh
  exact hh
end Atlas71.Multi
end
end

/- AtlasEval71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset Module Koala73.Geometry
open scoped Classical Pointwise
variable {K E L ι σ τ R S : Type} [Field K] [Field E] [Field L] [Algebra K E] [Algebra K L]
  [Algebra E L] [IsScalarTower K E L] [Fintype ι] [CommRing R] [CommRing S] [Algebra K R]
  [Algebra E S] [Algebra K S] [IsScalarTower K E S]
variable {A B : Submodule K R} {V : ι → Submodule K R}
variable {θ : MvPolynomial ι K →ₐ[K] E} {z : ι → R}
def directions (K : Type) [Field K] {ι R : Type} [Fintype ι] [CommRing R] [Algebra K R]
    (z : ι → R) := (enumeration ι).map (fun i => varied K (z i))
theorem directions_proper (z : ι → R) : ProperList (directions K z) := by
  intro D hD
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hD
  exact varied_good _
theorem directions_length (z : ι → R) :
    (directions K z).length = Fintype.card ι := by
  simp [directions,enumeration]
variable [Infinite K] (E) (π : R →ₐ[K] S) (δ : S →ₐ[E] L)
theorem projection_eval (hm : RationalModel θ)
    (hz : ∀ i, π (z i) = algebraMap E S (θ (MvPolynomial.X i)))
    (l : List (Submodule K R)) (hl : ProperList l)
    (A : Submodule K R) [Module.Finite K A] :
    High (fun d => moves (directions K z ++ l) (col (RingHom.ker ((δ.restrictScalars K).comp π)))
      (sheet (fun i => varied K (z i)) A d) =
      moves (l.map (liftSystem E π)) (col (RingHom.ker δ)) (liftSystem E π A)) := by
  induction l generalizing A with
  | nil =>
    have hh : ∀ i, ((δ.restrictScalars K).comp π) (z i) =
        algebraMap E L (θ (MvPolynomial.X i)) := by
      intro i;change δ (π (z i)) = _;rw [hz,AlgHom.commutes]
    simp only [List.append_nil,List.map_nil,moves]
    rw [col_ker δ,push_span]
    exact seed_col E hm _ hh A
  | cons B l ih =>
    have hB := hl B (List.mem_cons_self ..)
    have := hB.2
    have : Module.Finite K (A*B) :=
      Module.Finite.iff_fg.mpr ((Submodule.FG.of_finite (N:=A)).mul Submodule.FG.of_finite)
    have hl' : ProperList l := fun _ h => hl _ (List.mem_cons_of_mem B h)
    apply ((ih hl' (A*B)).both (ih hl' A)).mp
    intro d h
    rw [moves_append,moves_cons,List.map_cons,moves_cons,
      show sheet (fun i => varied K (z i)) A d * B =
      sheet (fun i => varied K (z i)) (A*B) d from mul_assoc _ _ _,← change_mul,
      ← moves_append,h.1,h.2]
variable {κ : Type} [Fintype κ]
theorem piece_direct (U : κ → Submodule K R) (V : ι → Submodule K R) (a : G κ) (b : G ι) :
    piece (Sum.elim U V) (Sum.elim a b) = sheet V (piece U a) b := by
  rw [piece,Fintype.prod_sum_type,sheet,piece,piece,mul_comm]
  rfl
theorem Valid.join {U : κ → Submodule K R} (hu : Valid U)
    (hv : ∀ i, Good (V i)) : Valid (Sum.elim U V) := by
  refine ⟨by rintro (i|i);exact hu.1 _;exact hv _,hu.2.inc ?_⟩
  have he : (fun _ : κ ⊕ ι => (1:ℕ)) = Sum.elim (fun _ => 1) (fun _ => 1) := by
    funext x;cases x <;> rfl
  rw [product,product,he,piece_direct,sheet,mul_comm]
  exact le_prod (product_unit (fun i => (hv i).1))
end Atlas71.Multi
end
end

/- AtlasProjection71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset Module MvPolynomial Koala73.Geometry
open scoped Classical
variable {K E L ι σ τ : Type} [Field K] [Field E] [Field L] [Algebra K E] [Algebra K L]
  [Algebra E L] [IsScalarTower K E L] [Fintype ι] [Finite σ] [Finite τ]
local notation "R" => MvPolynomial σ K
local notation "S" => MvPolynomial τ E
variable {A B : Submodule K (MvPolynomial σ K)}
variable {l : List (Submodule K (MvPolynomial σ K))}
variable {θ : MvPolynomial ι K →ₐ[K] E} {z : ι → MvPolynomial σ K}
variable {π : MvPolynomial σ K →ₐ[K] MvPolynomial τ E}
variable {I : Ideal (MvPolynomial σ K)} {J : Ideal (MvPolynomial τ E)}
theorem canon_change (hl : ProperList l) (h : ∀ i, ∃ j, π («X» j) = «X» i) :
    Valid (fun i => liftSystem E π (canon l i)) := by
  have h₀ := fun i => ((canon_valid hl).1 i).change_system E π
  have h₁ := fun i => (h₀ i).1
  refine ⟨h₀,ample_coords (product_unit h₁) (fun i => product_le h₁ none ?_)⟩
  obtain ⟨j,hj⟩ := h i
  rw [← hj]
  exact change_mem E π (show «X» j ∈ restrictTotalDegree σ K 1 by simp [mem_restrictTotalDegree])
variable [Infinite K]
theorem projection_kernel (hm : RationalModel θ) (δ : S →ₐ[E] L)
    (hz : ∀ i, π (z i) = algebraMap E S (θ («X» i))) (h : ∀ i, ∃ j, π («X» j) = «X» i)
    (hl : ProperList l) (hd : dim (RingHom.ker ((δ.restrictScalars K).comp π)) ≤
        (directions K z ++ l).length)
    (he : dim (RingHom.ker δ) ≤ l.length) :
    symbol (RingHom.ker ((δ.restrictScalars K).comp π)) (directions K z ++ l) =
      symbol (RingHom.ker δ) (l.map (liftSystem E π)) := by
  have : Infinite E := Infinite.of_injective _ (algebraMap K E).injective
  let U := canon l
  let W := fun i => varied K (z i)
  have hu := canon_valid hl
  have hv := hu.join (V:=W) (fun i => varied_good _)
  have h₁ : ∀ A ∈ directions K z ++ l, ∃ i, Sum.elim U W i = A := by
    intro A hA
    rcases List.mem_append.mp hA with hA|hA
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hA
      exact ⟨.inr i,rfl⟩
    · obtain ⟨i,hi⟩ := canon_mem hA
      exact ⟨.inl i,hi⟩
  have h₂ : ∀ B ∈ l.map (liftSystem E π), ∃ i, liftSystem E π (U i) = B := by
    intro B hB
    obtain ⟨A,hA,rfl⟩ := List.mem_map.mp hB
    obtain ⟨i,hi⟩ := canon_mem hA
    exact ⟨i,congrArg (liftSystem E π) hi⟩
  obtain ⟨k,hk⟩ := High.uniform (symbol_fixed hv h₁ hd)
  obtain ⟨r,hr⟩ := High.uniform (symbol_fixed (canon_change hl h) h₂
    (I:=RingHom.ker δ) (by simpa using he))
  let d : G (Option (Fin l.length)) := fun _ => k+r
  have hD : Good (piece U d) := by
    have : ∀ i, Module.Finite K (U i) := fun i => (hu.1 i).2
    exact ⟨piece_contains (fun i => (hu.1 i).1) _,finite_piece _ _⟩
  have := hD.2
  obtain ⟨s,hs⟩ := (projection_eval E π δ hm hz l hl (piece U d)).uniform
  let e : G ι := fun _ => k+s
  have h₃ := hk (Sum.elim d e) (by
    rintro (i|i)
    · exact Nat.le_add_right _ _
    · exact Nat.le_add_right _ _)
  have h₄ := hr d (fun _ => Nat.le_add_left _ _)
  have h₅ := hs e (fun _ => Nat.le_add_left _ _)
  rw [piece_direct] at h₃
  rw [change_piece] at h₅
  exact h₃.symm.trans (h₅.trans h₄)
end Atlas71.Multi
end
end

/- AtlasTranscendence71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset Module MvPolynomial Koala73.Geometry
open scoped Classical
variable {K E L ι σ τ : Type} [Field K] [Field E] [Field L] [Algebra K E] [Algebra K L]
  [Algebra E L] [IsScalarTower K E L] [Fintype ι] [Finite σ] [Finite τ]
local notation "RkPoly" => MvPolynomial σ K
local notation "S" => MvPolynomial τ E
variable {A B : Submodule K (MvPolynomial σ K)}
variable {l : List (Submodule K (MvPolynomial σ K))}
variable {θ : MvPolynomial ι K →ₐ[K] E} {z : ι → MvPolynomial σ K}
variable {π : MvPolynomial σ K →ₐ[K] MvPolynomial τ E}
variable {I : Ideal (MvPolynomial σ K)} {J : Ideal (MvPolynomial τ E)}
open Algebra
open scoped nonZeroDivisors
theorem quotient_dimension (h : I.IsPrime) :
    trdeg K (RkPoly ⧸ I) = (dim I : Cardinal) := by
  let Q := RkPoly ⧸ I
  have : IsDomain Q := Ideal.Quotient.isDomain I
  obtain ⟨d,g,hg,hfin⟩ := exists_finite_inj_algHom_of_fg K Q
  have hd : dim I = d := by
    simpa [dim,Nat.card_fin] using
      natDegree_affineHilbertPolynomial_eq_card_of_finite_of_injective g hfin hg
  let N := MvPolynomial (Fin d) K
  let : Algebra N Q := g.toRingHom.toAlgebra
  let : IsScalarTower K N Q := IsScalarTower.of_algebraMap_eq fun a => (g.commutes a).symm
  let : FaithfulSMul N Q := (faithfulSMul_iff_algebraMap_injective N Q).mpr hg
  let : Module.Finite N Q := hfin
  let : Algebra.IsAlgebraic N Q := Algebra.IsAlgebraic.of_finite N Q
  rw [hd]
  simpa [N,trdeg_eq_zero (R:=N) (A:=Q),Cardinal.mk_fin] using (trdeg_add_eq (A:=Q) K N).symm
theorem rational_trdeg (K D : Type) [Field K] [CommRing D] [IsDomain D] [Algebra K D] :
    trdeg K (FractionRing D) = trdeg K D := by
  let : Algebra.IsAlgebraic D (FractionRing D) := IsLocalization.isAlgebraic _ D⁰
  rw [← trdeg_add_eq K D (A:=FractionRing D),
    trdeg_eq_zero (R:=D) (A:=FractionRing D),add_zero]
theorem parameter_trdeg (K ι : Type) [Field K] [Fintype ι] :
    trdeg K (FractionRing (MvPolynomial ι K)) = (Fintype.card ι : Cardinal) := by
  rw [rational_trdeg]
  simp
theorem project_upper (hj : J.IsPrime) (π : RkPoly →ₐ[K] S) (he : trdeg K E = (Fintype.card ι : Cardinal)) :
    dim (J.comap π) ≤ Fintype.card ι + dim J := by
  let ψ := ((Ideal.Quotient.mkₐ E J).restrictScalars K).comp π
  let f := Ideal.Quotient.liftₐ (J.comap π) ψ
    (fun x hx => Ideal.Quotient.eq_zero_iff_mem.mpr hx)
  have hf : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro x hx
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk J (π a) = 0 at hx
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact (Ideal.Quotient.eq_zero_iff_mem.mp hx : π a ∈ J)
  have ht := trdeg_le_of_injective f hf
  rw [quotient_dimension (hj.comap π),← trdeg_add_eq K E (A:=S ⧸ J),
    quotient_dimension hj,he] at ht
  exact_mod_cast ht
variable [Infinite K]
theorem project_mixed (hm : RationalModel θ)
    (hz : ∀ i, π (z i) = algebraMap E S (θ («X» i))) (h : ∀ i, ∃ j, π («X» j) = «X» i)
    (hj : J.IsPrime) (hl : ProperList l)
    (hd : dim (J.comap π) ≤ (directions K z ++ l).length)
    (he : dim J ≤ l.length) :
    mixed (J.comap π) (directions K z ++ l) = mixed J (l.map (liftSystem E π)) := by
  let D := S ⧸ J
  let F := FractionRing D
  let δ : S →ₐ[E] F := (IsScalarTower.toAlgHom E D F).comp (Ideal.Quotient.mkₐ E J)
  have hk : RingHom.ker δ = J := by
    ext a
    change algebraMap D F (Ideal.Quotient.mk J a) = 0 ↔ a ∈ J
    rw [map_eq_zero_iff _ (IsFractionRing.injective D F),Ideal.Quotient.eq_zero_iff_mem]
  have hp : RingHom.ker ((δ.restrictScalars K).comp π) = J.comap π := by
    exact congrArg (fun W : Ideal S => W.comap π) hk
  have hh := projection_kernel hm δ hz h hl (by rwa [hp]) (by rwa [hk])
  rw [hp,hk] at hh
  rw [mixed,mixed,hh]
theorem lift_standard (h : ∀ i, ∃ j, π («X» j) = «X» i) :
    Ample (liftSystem E π (standard σ K)) := by
  have hA := (standard_good σ K).change_system E π
  apply ample_coords hA.1
  intro i
  obtain ⟨j,hj⟩ := h i
  rw [← hj]
  exact change_mem E π (show «X» j ∈ restrictTotalDegree σ K 1 by simp [mem_restrictTotalDegree])
theorem project_dimension (hm : RationalModel θ)
    (hz : ∀ i, π (z i) = algebraMap E S (θ («X» i))) (h : ∀ i, ∃ j, π («X» j) = «X» i)
    (hj : J.IsPrime) (he : Algebra.trdeg K E = (Fintype.card ι : Cardinal)) :
    dim (J.comap π) = Fintype.card ι + dim J := by
  have hu := project_upper hj π he
  refine eq_of_le_of_not_lt hu ?_
  intro hh
  let A := standard σ K
  let l := List.replicate (dim J) A
  have hl : ProperList l := ProperList.replicate (standard_good σ K) _
  have hd : dim (J.comap π) < (directions K z ++ l).length := by
    rw [List.length_append,directions_length,List.length_replicate];exact hh
  have hc := project_mixed hm hz h hj hl hd.le (by simp [l])
  have : Infinite E := Infinite.of_injective _ (algebraMap K E).injective
  have hp := deg_positive hj.ne_top ((standard_good σ K).change_system E π) (lift_standard h)
  have hf : ProperList (directions K z ++ l) := fun D hd =>
    (List.mem_append.mp hd).elim (directions_proper z D) (hl D)
  rw [mixed_drop hf hd,List.map_replicate] at hc
  exact (ne_of_gt hp) hc.symm
end Atlas71.Multi
end
end

/- AtlasParameter71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset Module Koala73.Geometry MvPolynomial
open scoped Classical nonZeroDivisors
variable {K ι σ τ : Type} [Field K]
variable (e : (τ ⊕ ι) ≃ σ)
variable {I : Ideal (MvPolynomial σ K)}
variable {l : List (Submodule K (MvPolynomial σ K))}
abbrev Param (K ι : Type) [Field K] := FractionRing (MvPolynomial ι K)
abbrev coeffMap (K ι : Type) [Field K] :=
  IsScalarTower.toAlgHom K (MvPolynomial ι K) (Param K ι)
def splitEquiv (K : Type) [Field K] :=
  (renameEquiv K e.symm).trans (sumAlgEquiv K τ ι)
def generic (K : Type) [Field K] : MvPolynomial σ K →ₐ[K] MvPolynomial τ (Param K ι) :=
  (mapAlgHom (coeffMap K ι)).comp (splitEquiv e K).toAlgHom
def seedPoly (K : Type) [Field K] (i : ι) : MvPolynomial σ K := «X» (e (.inr i))
def independent (I : Ideal (MvPolynomial σ K)) : Prop :=
  I.comap (aeval (R:=K) (seedPoly e K)) = ⊥
theorem split_left (K : Type) [Field K] (i : τ) :
    splitEquiv e K («X» (e (.inl i))) = «X» i := by
  simp only [splitEquiv,AlgEquiv.trans_apply,renameEquiv_apply,rename_X,
    Equiv.symm_apply_apply,sumAlgEquiv_X_inl]
theorem split_right (K : Type) [Field K] (i : ι) :
    splitEquiv e K (seedPoly e K i) = C («X» i) := by
  simp only [seedPoly,splitEquiv,AlgEquiv.trans_apply,renameEquiv_apply,rename_X,
    Equiv.symm_apply_apply,sumAlgEquiv_X_inr]
theorem split_coeff (f : MvPolynomial ι K) :
    splitEquiv e K (aeval (R:=K) (seedPoly e K) f) = C f := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    rw [aeval_C,AlgEquiv.commutes,MvPolynomial.algebraMap_apply,algebraMap_eq]
  | add p q hp hq => rw [map_add,map_add,hp,hq,map_add]
  | mul_X p i hp => rw [map_mul,map_mul,hp,aeval_X,split_right,map_mul]
theorem generic_left (K : Type) [Field K] (i : τ) :
    generic e K («X» (e (.inl i))) = «X» i := by
  simp [generic,split_left]
theorem generic_right (K : Type) [Field K] (i : ι) :
    generic e K (seedPoly e K i) = algebraMap (Param K ι) _ (coeffMap K ι («X» i)) := by
  simp [generic,split_right,algebraMap_eq]
theorem generic_injective (K : Type) [Field K] : Function.Injective (generic e K) :=
  (MvPolynomial.map_injective (coeffMap K ι).toRingHom
    (IsFractionRing.injective _ _)).comp (splitEquiv e K).injective
attribute [local instance] MvPolynomial.algebraMvPolynomial
theorem generic_prime (hp : I.IsPrime) (hi : independent e I) :
    (I.map (generic e K)).IsPrime ∧ (I.map (generic e K)).comap (generic e K) = I := by
  let M := (MvPolynomial ι K)⁰.map (C (σ:=τ))
  let f := splitEquiv e K
  let g := algebraMap (MvPolynomial τ (MvPolynomial ι K)) (MvPolynomial τ (Param K ι))
  have hf := I.comap_map_of_bijective f f.bijective
  have hP : (I.map f).IsPrime := Ideal.map_isPrime_of_equiv f
  have hm : Disjoint (M : Set (MvPolynomial τ (MvPolynomial ι K))) ↑(I.map f) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨a,ha,rfl⟩ ha'
    have hx : aeval (R:=K) (seedPoly e K) a ∈ I := by
      rw [← hf,Ideal.mem_comap]
      rw [show f _ = _ from split_coeff e a]
      exact ha'
    have h₀ : a ∈ I.comap (aeval (R:=K) (seedPoly e K)) := hx
    rw [show _ = _ from hi,Ideal.mem_bot] at h₀
    exact (mem_nonZeroDivisors_iff_ne_zero.mp ha) h₀
  have hs := IsLocalization.isPrime_of_isPrime_disjoint M (MvPolynomial τ (Param K ι)) _ hP hm
  have ht := IsLocalization.under_map_of_isPrime_disjoint M (MvPolynomial τ (Param K ι)) hP hm
  change (I.map (g.comp f.toRingEquiv.toRingHom)).IsPrime ∧
    (I.map (g.comp f.toRingEquiv.toRingHom)).comap (g.comp f.toRingEquiv.toRingHom) = I
  rw [← Ideal.map_map,← Ideal.comap_comap]
  refine ⟨hs,?_⟩
  exact (congrArg (fun P => Ideal.comap f P) ht).trans hf
theorem generic_cover (x : MvPolynomial τ (Param K ι)) :
    ∃ a b, generic e K a = x * generic e K b ∧ IsUnit (generic e K b) := by
  let M := (MvPolynomial ι K)⁰.map (C (σ:=τ))
  obtain ⟨⟨a,b⟩,h⟩ := IsLocalization.surj M x
  let f := splitEquiv e K
  let g := algebraMap (MvPolynomial τ (MvPolynomial ι K)) (MvPolynomial τ (Param K ι))
  refine ⟨f.symm a,f.symm b,?_⟩
  change g (f (f.symm a)) = x * g (f (f.symm b)) ∧ IsUnit (g (f (f.symm b)))
  rw [f.apply_symm_apply,f.apply_symm_apply]
  exact ⟨h.symm,IsLocalization.map_units _ b⟩
variable [Infinite K] [Finite σ] [Finite τ] [Fintype ι]
theorem generic_dimension (hp : I.IsPrime) (hi : independent e I) :
    dim I = Fintype.card ι + dim (I.map (generic e K)) := by
  obtain ⟨hj,hc⟩ := generic_prime e hp hi
  have h := project_dimension (fraction_model K ι) (generic_right e K)
    (fun i => ⟨e (.inl i),generic_left e K i⟩) hj (parameter_trdeg K ι)
  rwa [hc] at h
theorem generic_mixed (hp : I.IsPrime) (hi : independent e I) (hl : ProperList l)
    (hd : dim I ≤ Fintype.card ι + l.length) :
    mixed I (directions K (seedPoly e K) ++ l) =
    mixed (I.map (generic e K)) (l.map (liftSystem (Param K ι) (generic e K))) := by
  obtain ⟨hj,hc⟩ := generic_prime e hp hi
  have hx := generic_dimension e hp hi
  have h := project_mixed (fraction_model K ι) (generic_right e K)
    (fun i => ⟨e (.inl i),generic_left e K i⟩) hj hl
    (by rw [hc,List.length_append,directions_length]; exact hd) (by omega)
  rwa [hc] at h
end Atlas71.Multi
end
end

/- AtlasSeed71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset Module Koala73.Geometry MvPolynomial
open scoped Classical
variable {K ι σ τ : Type} [Field K]
variable {I : Ideal (MvPolynomial σ K)}
variable {l : List (Submodule K (MvPolynomial σ K))}
theorem seed_eq (e : (τ ⊕ ι) ≃ σ) (K : Type) [Field K] :
    aeval (R:=K) (seedPoly e K) = rename (fun i => e (.inr i)) := by
  ext i
  rw [aeval_X,rename_X]; rfl
theorem closed_const {F : Type} [CommRing F] [IsDomain F] [Algebra K F] [IsAlgClosed K]
    {x : F} (ha : IsAlgebraic K x) : ∃ a : K, x = algebraMap K F a := by
  have hi := ha.isIntegral
  have hq : (minpoly K x).leadingCoeff = 1 := minpoly.monic hi
  have h := IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible hi)
  have ht := minpoly.aeval K x
  rw [Polynomial.eq_X_add_C_of_degree_eq_one h,hq,Polynomial.C_1,one_mul,Polynomial.aeval_add,
    Polynomial.aeval_X,Polynomial.aeval_C,add_eq_zero_iff_eq_neg] at ht
  exact ⟨_,ht.trans (map_neg _ _).symm⟩
theorem single_independent [IsAlgClosed K] (e : (τ ⊕ Fin 1) ≃ σ) (hp : I.IsPrime)
    (hn : ∀ a : K, seedPoly e K 0 - C a ∉ I) : independent e I := by
  let φ := Ideal.Quotient.mkₐ K I
  have ht : AlgebraicIndependent K (fun i => φ (seedPoly e K i)) := by
    rw [algebraicIndependent_singleton_iff 0]
    intro ha
    obtain ⟨a,he⟩ := closed_const ha
    apply hn a
    rw [← Ideal.Quotient.eq_zero_iff_mem,map_sub,sub_eq_zero]
    exact he
  have he : φ.comp (aeval (R:=K) (seedPoly e K)) =
      aeval (R:=K) (fun i => φ (seedPoly e K i)) := by
    ext i
    rw [AlgHom.comp_apply,aeval_X,aeval_X]
  refine bot_unique (fun f hf => Ideal.mem_bot.mpr (ht ?_))
  rw [map_zero,← he,AlgHom.comp_apply]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hf
theorem seed_unit [Fintype ι] (E : (Fin 3 ⊕ ι) ≃ σ) (K : Type) [Field K] (i : ι) :
    boxSpace E K 0 0 (unitAt i) = varied K («X» (seedSlot E i) : MvPolynomial σ K) := by
  let _ := Fintype.ofEquiv (Fin 3 ⊕ ι) E
  have he : box E 0 0 (unitAt i) = cubeSet (unitAt (seedSlot E i)) := by
    ext a
    constructor
    · rintro ⟨hd,_,ha⟩ j
      obtain ⟨k,rfl⟩ := E.surjective j
      cases k with
      | inl k =>
        change a (xSlot E k) ≤ _
        have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
        rcases this with rfl|rfl|rfl <;> omega
      | inr k => simpa [unitAt,seedSlot] using ha k
    · intro h
      have h₁ : ∀ k, a (xSlot E k) = 0 := fun k => Nat.eq_zero_of_le_zero
        (by simpa [xSlot,seedSlot,unitAt] using h (xSlot E k))
      refine ⟨by simp [h₁],by simp [h₁],fun k => ?_⟩
      simpa [unitAt,seedSlot] using h (seedSlot E k)
  rw [boxSpace,he]
  exact cube_unit K _
theorem directions_single {R : Type} [CommRing R] [Algebra K R] (f : Fin 1 → R) :
    directions K f = [varied K (f 0)] := by
  have h : enumeration (Fin 1) = [0] := by
    unfold enumeration
    rw [show (univ : Finset (Fin 1)) = {0} by decide]
    simp
  rw [directions,h]; rfl
theorem directions_pair {R : Type} [CommRing R] [Algebra K R] (f : Fin 2 → R) :
    (directions K f).Perm [varied K (f 0), varied K (f 1)] := by
  have h : (enumeration (Fin 2)).Perm [0,1] := by
    unfold enumeration
    rw [show (univ : Finset (Fin 2)) = [0,1].toFinset by decide]
    exact List.toFinset_toList (by decide)
  exact h.map (fun i => varied K (f i))
end Atlas71.Multi
end
end

/- AtlasGeo71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry MvPolynomial
open scoped Classical
variable {P : Ideal R} {l : List System}
theorem S_varied : S = varied Ω (MvPolynomial.X 3 : R) := by
  have he : (![1,0] : Fin 2 → ℕ) = unitAt 0 := by funext i; fin_cases i <;> simp [unitAt]
  rw [S,he,seed_unit]; rfl
theorem T_varied : T = varied Ω (MvPolynomial.X 4 : R) := by
  have he : (![0,1] : Fin 2 → ℕ) = unitAt 1 := by funext i; fin_cases i <;> simp [unitAt]
  rw [T,he,seed_unit]; rfl
theorem directions_slots_perm : (directions Ω (seedPoly slots Ω)).Perm [S,T] := by
  rw [S_varied,T_varied]
  exact directions_pair (K:=Ω) (seedPoly slots Ω)
theorem directions_slotsS : directions Ω (seedPoly slotsS Ω) = [S] := by
  rw [directions_single,S_varied]
  rfl
theorem directions_slotsT : directions Ω (seedPoly slotsT Ω) = [T] := by
  rw [directions_single,T_varied]
  rfl
theorem independent_slots (hi : seedIdeal P = ⊥) : independent slots P := by
  rw [independent,seed_eq]
  exact hi
theorem independent_slotsS (hp : P.IsPrime) (hi : Nonconstant P 3) : independent slotsS P :=
  single_independent slotsS hp hi
theorem independent_slotsT (hp : P.IsPrime) (hi : Nonconstant P 4) : independent slotsT P :=
  single_independent slotsT hp hi
theorem mixed_slots (hp : P.IsPrime) (hi : seedIdeal P = ⊥) (hl : ProperList l)
    (hd : dim P ≤ 2 + l.length) :
    mixed P (S :: T :: l) = mixed (P.map (generic slots Ω))
      (l.map (liftSystem (Generic 2) (generic slots Ω))) := by
  have hx : dim P ≤ Fintype.card (Fin 2) + l.length := by simpa using hd
  rw [← generic_mixed slots hp (independent_slots hi) hl hx]
  apply mixed_perm ((hl.cons (box_good slots _ _ _ _)).cons (box_good slots _ _ _ _))
    (by simp; omega)
  exact directions_slots_perm.symm.append_right _
theorem mixed_slotsS (hp : P.IsPrime) (hi : Nonconstant P 3) (hl : ProperList l)
    (hd : dim P ≤ 1 + l.length) :
    mixed P (S :: l) = mixed (P.map (generic slotsS Ω))
      (l.map (liftSystem (Generic 1) (generic slotsS Ω))) := by
  have hx : dim P ≤ Fintype.card (Fin 1) + l.length := by simpa using hd
  have he := generic_mixed slotsS hp (independent_slotsS hp hi) hl hx
  rw [directions_slotsS] at he
  exact he
theorem mixed_slotsT (hp : P.IsPrime) (hi : Nonconstant P 4) (hl : ProperList l)
    (hd : dim P ≤ 1 + l.length) :
    mixed P (T :: l) = mixed (P.map (generic slotsT Ω))
      (l.map (liftSystem (Generic 1) (generic slotsT Ω))) := by
  have hx : dim P ≤ Fintype.card (Fin 1) + l.length := by simpa using hd
  have he := generic_mixed slotsT hp (independent_slotsT hp hi) hl hx
  rw [directions_slotsT] at he
  exact he
end Iris71.Geo
end
end

/- QuartzBase -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical Polynomial
abbrev XField := RatFunc L
abbrev Law := MvPolynomial (Fin 4) XField
def jetDegree : Law → ℕ := weightedTotalDegree ![1,1,0,0]
def physical (H : Polynomial K) : XField := algebraMap (Polynomial L) XField (liftPoly H)
def seed (z : K) : XField := RatFunc.C (algebraMap K L z)
def point (g : Decoders) (z : K) : Fin 4 → XField :=
  ![physical (g z), physical (Polynomial.derivative (g z)), seed z, seed (σ z)]
theorem physical_injective : Function.Injective physical := by
  intro f g h
  apply Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective
  exact RatFunc.algebraMap_injective L h
theorem seed_injective : Function.Injective seed := by
  intro x y h
  exact (algebraMap K L).injective (RatFunc.C.injective h)
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
structure Input (r : I → K) (g : Decoders) (t : Finset K) (B V : Polynomial K)
    (F : Decoders) (a : ℕ) (w : K) : Prop extends Chord r g t B V F a w where
  hits : ∀ z ∈ t, 178469 ≤ (marks r (g z)).card
  lower : a + 880 ≤ B.natDegree
  upper : B.natDegree ≤ a + 5209
theorem Input.degree71 (h : Input r g t B V F a w) {z : K} (hz : z ∈ t) :
    (g z).natDegree ≤ 136280 := by
  have h₀ := h.degree z hz
  have h₁ := h.upper
  omega
theorem Input.fixedL (h : Input r g t B V F a w) {z : K} (hz : z ∈ t) :
    (liftPoly (g z)).map (frobenius L K1.p) = liftPoly (g z) := by
  rw [← K1_14.twist_lift]
  exact congrArg liftPoly (h.fixed z hz)
theorem Input.value_inj (h : Input r g t B V F a w) :
    Set.InjOn (fun z => point g z 0) t := by
  intro x hx y hy he
  exact h.inj hx hy (physical_injective he)
def properCost (x b : ℕ) := (6*(9*b+1)*(2*x-1)+b-1)/b + 4
def unbalanced (x A b : ℕ) : ℕ :=
  properCost x b ^ 3 * b * A * (A+b) + 2130706433*(A+b)*(2*b+1) +
    10^12 + 8 * 200200^2 * x * b
inductive Fee : ℕ → ℕ → ℕ → ℕ → Prop
| cubic {x a b : ℕ} (hx : x ≤ 3) (ha : a ≤ 500) (hb : b ≤ 18) :
    Fee x a b (397*10^12)
| cubic20 {x a b : ℕ} (hx : x ≤ 3) (ha : a ≤ 500) (hb : b ≤ 20) :
    Fee x a b (401*10^12)
| cubic30 {x a b : ℕ} (hx : x ≤ 3) (ha : a ≤ 750) (hb : b ≤ 30) :
    Fee x a b (1055*10^12)
| quartic {a b : ℕ} (ha : a ≤ 500) (hb : b ≤ 5) :
    Fee 4 a b (1476*10^12)
| quartic20 {a b : ℕ} (ha : a ≤ 500) (hb : b ≤ 20) :
    Fee 4 a b (9737*10^12)
| quartic30 {a b : ℕ} (ha : a ≤ 750) (hb : b ≤ 30) :
    Fee 4 a b (23663*10^12)
| uneven {x a b A B : ℕ} (hx : 3 ≤ x) (hX : x ≤ 6) (ha : a ≤ A)
    (hA : A ≤ 30000) (hb : b ≤ B) (hB : B ≤ 30) (hne : B < a) :
    Fee x a b (unbalanced x A B)
def Counts (g : Decoders) (Γ : Finset K) (H : Law) : Prop :=
  ∀ z ∈ Γ, eval (point g z) H = 0
def Direct : Prop :=
  ∀ {r : I → K} {g : Decoders} {t : Finset K} {B V : Polynomial K} {F : Decoders}
    {a : ℕ} {w : K} {Γ : Finset K} {H : Law} {N : ℕ},
    Input r g t B V F a w → Γ ⊆ t → Irreducible H → degreeOf 1 H = 1 →
    0 < degreeOf 2 H → 0 < degreeOf 3 H →
    Fee (jetDegree H) (degreeOf 2 H) (degreeOf 3 H) N → Counts g Γ H → Γ.card ≤ N
end Quartz71
end
end

/- QuartzNodes -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical Polynomial
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
def SplitAt (r : I → K) (g : Decoders) (Γ : Finset K) (e : ℕ) : Prop :=
  ∀ i : I, (Γ.filter fun z => Polynomial.eval (P1.node i) (g z) = r i).card ≤ e ∨
    (Γ.filter fun z => Polynomial.eval (P1.node i) (g z) ≠ r i).card ≤ e
theorem Input.mark_difference (h : Input r g t B V F a w)
    {z y : K} (hz : z ∈ t) (hy : y ∈ t) (hne : z ≠ y) :
    42189 ≤ (marks r (g z) \ marks r (g y)).card := by
  have hp : (marks r (g z) ∩ marks r (g y)).card ≤ (g z - g y).natDegree := by
    apply Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero
      (sub_ne_zero.mpr (fun he => hne (h.inj hz hy he))) P1.node.injective.injOn
    intro i hi
    rw [Polynomial.eval_sub,(mem_filter.mp (mem_inter.mp hi).1).2,
      (mem_filter.mp (mem_inter.mp hi).2).2,sub_self]
  have hdeg := hp.trans ((Polynomial.natDegree_sub_le ..).trans
    (max_le (h.degree71 hz) (h.degree71 hy)))
  have ha := h.hits z hz
  have hs := card_sdiff_add_card_inter (marks r (g z)) (marks r (g y))
  omega
theorem disagreement_sum (r : I → K) (g : Decoders) (Γ : Finset K) :
    ∑ z ∈ Γ, ∑ y ∈ Γ, (marks r (g z) \ marks r (g y)).card =
      ∑ i : I, (Γ.filter fun z => Polynomial.eval (P1.node i) (g z) = r i).card *
        (Γ.filter fun z => Polynomial.eval (P1.node i) (g z) ≠ r i).card := by
  let s (i : I) (z : K) : Prop := Polynomial.eval (P1.node i) (g z) = r i
  have hs (z y : K) : (marks r (g z) \ marks r (g y)).card =
      ∑ i : I, if s i z ∧ ¬ s i y then 1 else 0 := by
    rw [← card_filter]
    exact congrArg Finset.card (by ext i; simp only [marks,mem_sdiff,mem_filter,mem_univ,true_and,s])
  simp_rw [hs]
  conv_lhs =>
    enter [2,z]
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  have hm (z : K) : (∑ y ∈ Γ, if s i z ∧ ¬ s i y then 1 else 0) =
      if s i z then (Γ.filter fun y => ¬ s i y).card else 0 := by
    by_cases h : s i z
    · simp only [h,true_and,↓reduceIte,← card_filter]
    · simp [h]
  simp_rw [hm]
  rw [sum_ite,sum_const_zero,add_zero,sum_const,smul_eq_mul]
theorem Input.dichotomy_compare (h : Input r g t B V F a w) (hΓ : Γ ⊆ t) {e : ℕ}
    (he : 2 * e ≤ Γ.card) (hd : SplitAt r g Γ e) :
    42189 * (Γ.card * (Γ.card - 1)) ≤ 262144 * (e * (Γ.card - e)) := by
  have hlo : 42189 * (Γ.card * (Γ.card - 1)) ≤
      ∑ z ∈ Γ, ∑ y ∈ Γ, (marks r (g z) \ marks r (g y)).card := by
    calc
      _ = ∑ z ∈ Γ, ∑ _y ∈ Γ.erase z, 42189 := by
        have h1 : ∀ z ∈ Γ, ∑ _y ∈ Γ.erase z, 42189 = (Γ.card - 1) * 42189 := by
          intro z hz
          rw [sum_const,card_erase_of_mem hz,smul_eq_mul]
        rw [sum_congr rfl h1,sum_const,smul_eq_mul]
        ring
      _ ≤ _ := by
        refine sum_le_sum fun z hz => ?_
        refine le_trans ?_ (sum_le_sum_of_subset (erase_subset z Γ))
        refine sum_le_sum fun y hy => ?_
        exact h.mark_difference (hΓ hz) (hΓ (mem_erase.mp hy).2) (mem_erase.mp hy).1.symm
  rw [disagreement_sum] at hlo
  have hhi : ∑ i : I, (Γ.filter fun z => Polynomial.eval (P1.node i) (g z) = r i).card *
      (Γ.filter fun z => Polynomial.eval (P1.node i) (g z) ≠ r i).card ≤
      262144 * (e * (Γ.card - e)) := by
    calc
      _ ≤ ∑ _ : I, e * (Γ.card - e) := by
        refine sum_le_sum fun i _ => ?_
        let c := (Γ.filter fun z => Polynomial.eval (P1.node i) (g z) = r i).card
        let d := (Γ.filter fun z => Polynomial.eval (P1.node i) (g z) ≠ r i).card
        have hsum : c + d = Γ.card := card_filter_add_card_filter_not _
        have hquad : ∀ x y : ℕ, x + y = Γ.card → x ≤ e → x * y ≤ e * (Γ.card - e) := by
          intro x y hxy hxe
          have hy : y = Γ.card - x := by omega
          rw [hy]
          zify [show x ≤ Γ.card by omega,show e ≤ Γ.card by omega]
          nlinarith
        rcases hd i with h1|h2
        · exact hquad c d hsum h1
        · rw [mul_comm]
          exact hquad d c (by omega) h2
      _ = _ := by rw [sum_const,card_univ,IRSProfile.card_index,smul_eq_mul]
  exact hlo.trans hhi
theorem Input.lt_seven (h : Input r g t B V F a w) (hΓ : Γ ⊆ t) {e : ℕ} (he : 1 ≤ e)
    (hd : SplitAt r g Γ e) : Γ.card < 7 * e := by
  by_contra! hlarge
  have hcmp : 7 * e * (Γ.card - e) ≤ Γ.card * (Γ.card - 1) := Nat.mul_le_mul hlarge (by omega)
  have hpos : 0 < e * (Γ.card - e) := Nat.mul_pos he (by omega)
  have hval := (Nat.mul_le_mul_left 42189 hcmp).trans (h.dichotomy_compare hΓ (by omega) hd)
  rw [mul_assoc 7] at hval
  omega
end Quartz71
end
end

/- QuartzPacket -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Polynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical Polynomial
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
namespace Curve
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4)
open Koala6971.Order2 (hasse2)
open Koala7014.Bezout4Cap (Cap4)
open Koala7014.ShiftedBasis (shiftedGen)
structure Model where
  word : I → K
  overhead : ℤ
  shift : K
def Model.label (M : Model) (z : K) := z - M.shift
structure Agrees where
  support : Finset I
  agreement : 178469 ≤ support.card
structure Mark (M : Model) (S : Polynomial K) where
  bad : Agrees
  scalar_degree : S = 0 ∨ (S.natDegree : ℤ) ≤ (131072 : ℤ) - 1 + M.overhead
  scalar_hits : ∀ i ∈ bad.support, S.eval (P1.node i) = M.word i
structure Family (M : Model) (Γ : Finset K) where
  scalar : Decoders
  mark : ∀ z ∈ Γ, Mark M (scalar z)
  distinct : Set.InjOn scalar Γ
def model (r : I → K) (h : ℕ) : Model := ⟨r,h,0⟩
def fromInput (h : Input r g t B V F a w) : Family (model r (B.natDegree-a)) t where
  scalar := g
  mark z hz :=
    { bad := ⟨marks r (g z),h.hits z hz⟩
      scalar_degree := by
        right
        have h₀ := h.degree z hz
        have h₁ := h.lower
        simp only [model]
        omega
      scalar_hits := fun i hi => (Finset.mem_filter.mp hi).2 }
  distinct := h.inj
structure Keep where
  first : Bool
  second : Bool
def full : Keep := ⟨true,true⟩
def first : Keep := ⟨true,false⟩
def value : Keep := ⟨false,false⟩
def Admissible (keep : Keep) (L0 : Cap4) : Prop :=
  (keep.first = true ∨ L0.2.1 = 0) ∧ (keep.second = true ∨ L0.2.2.1 = 0)
def selectedJet (keep : Keep) (M : Model) {Γ : Finset K}
    (F : Family M Γ) (γ : K) : Fin 4 → BaseField :=
  let ι := algebraMap (Polynomial L) BaseField
  let sL := liftPoly (F.scalar γ)
  ![ι sL, if keep.first then ι sL.derivative else 0, if keep.second then ι (hasse2 sL) else 0,
    ι (Polynomial.C (algebraMap K L (M.label γ)))]
def jetPoint (M : Model) {Γ : Finset K} (F : Family M Γ) (γ : K) :=
  let ι := algebraMap (Polynomial L) BaseField
  let sL := liftPoly (F.scalar γ)
  ![ι sL, ι sL.derivative, ι (hasse2 sL), ι (Polynomial.C (algebraMap K L (M.label γ)))]
theorem eval_shift_selected (keep : Keep) (M : Model)
    {Γ : Finset K} (F : Family M Γ) (γ : K) (a b : L[X] × L[X]) (d t : ℕ)
    (idx : ℕ × ℕ × ℕ × ℕ) (hc : (keep.first = true ∨ idx.2.2.1 = 0) ∧
      (keep.second = true ∨ idx.2.2.2 = 0)) :
    MvPolynomial.aeval (selectedJet keep M F γ) (shiftedGen a b d t idx) =
      MvPolynomial.aeval (jetPoint M F γ) (shiftedGen a b d t idx) := by
  rcases hc with ⟨h₁|h₁,h₂|h₂⟩ <;>
    simp [selectedJet,jetPoint,shiftedGen,Koala7014.ShiftedBasis.linFormY,h₁,h₂]
end Curve
end Quartz71
end
end

/- QuartzZero -/
section
/- Adapted from ZeroVertDiff7014. The 71-bit scalar family and the derivative switches
are specified in QuartzPacket. -/
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
namespace Quartz71.Curve
noncomputable section
open scoped BigOperators Classical Polynomial
open K1 (K)
open K1_14 (L liftPoly)
open CurveRR7000 CurveRRConst7000 CurveFiberDeg7000 TameJung7000
open ZeroVertDiff7000 (zero_vert_diff_node_dichotomy)
open Bezoutian4Cap7014
open Koala7000.IsolatedJet22J (Poly4 BaseField)
open Koala7014.Bezout4Cap (Cap4 Support4Cap Support4Cap_finite)
open Koala7014.IsolatedJet22J (IsolatedCurve22J_7014)
lemma double_count_lt_seven_mul_7014 {ι : Type*} (Γ_C : Finset ι) (s_of : ι → L[X])
    (hs_inj : Set.InjOn s_of Γ_C)
    (hs_deg : ∀ γ ∈ Γ_C, (s_of γ).natDegree ≤ 136280)
    (nodeL : P1.I → L) (hnode_inj : Function.Injective nodeL)
    (wordL : P1.I → L)
    (hagree : ∀ γ ∈ Γ_C,
      178469 ≤ (Finset.univ.filter fun i : P1.I => (s_of γ).eval (nodeL i) = wordL i).card)
    (a : ℕ) (ha_pos : 1 ≤ a)
    (hdich : ∀ i : P1.I,
      (Γ_C.filter fun γ => (s_of γ).eval (nodeL i) = wordL i).card ≤ a ∨
      (Γ_C.filter fun γ => (s_of γ).eval (nodeL i) ≠ wordL i).card ≤ a) :
    Γ_C.card < 7 * a := by
  by_contra hge; push Not at hge
  let N : ℕ := Γ_C.card
  let A : ι → Finset P1.I := fun γ =>
    Finset.univ.filter fun i : P1.I => (s_of γ).eval (nodeL i) = wordL i
  let S : P1.I → Finset ι := fun i =>
    Γ_C.filter fun γ => (s_of γ).eval (nodeL i) = wordL i
  have hdiff_ge : ∀ γ₁ ∈ Γ_C, ∀ γ₂ ∈ Γ_C, γ₁ ≠ γ₂ → 42189 ≤ (A γ₁ \ A γ₂).card := by
    intro γ₁ hγ₁ γ₂ hγ₂ hne
    let dPoly : L[X] := s_of γ₁ - s_of γ₂
    have hd_ne : dPoly ≠ 0 := sub_ne_zero.mpr fun h => hne (hs_inj hγ₁ hγ₂ h)
    have hd_deg : dPoly.natDegree ≤ 136280 :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le (hs_deg γ₁ hγ₁) (hs_deg γ₂ hγ₂))
    have hinter_le : (A γ₁ ∩ A γ₂).card ≤ 136280 := by
      have hroots_sub : (A γ₁ ∩ A γ₂).image nodeL ⊆ dPoly.roots.toFinset := by
        intro x hx
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨hi₁, hi₂⟩ := Finset.mem_inter.mp hi
        have h1 : (s_of γ₁).eval (nodeL i) = wordL i := (Finset.mem_filter.mp hi₁).2
        have h2 : (s_of γ₂).eval (nodeL i) = wordL i := (Finset.mem_filter.mp hi₂).2
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hd_ne, Polynomial.IsRoot.def,
          Polynomial.eval_sub, h1, h2, sub_self]
      calc (A γ₁ ∩ A γ₂).card
          = ((A γ₁ ∩ A γ₂).image nodeL).card := (Finset.card_image_of_injective _ hnode_inj).symm
        _ ≤ dPoly.roots.toFinset.card := Finset.card_le_card hroots_sub
        _ ≤ dPoly.roots.card := Multiset.toFinset_card_le _
        _ ≤ dPoly.natDegree := Polynomial.card_roots' dPoly
        _ ≤ 136280 := hd_deg
    have hsplit : (A γ₁ \ A γ₂).card + (A γ₁ ∩ A γ₂).card = (A γ₁).card :=
      Finset.card_sdiff_add_card_inter (A γ₁) (A γ₂)
    have hA1 : 178469 ≤ (A γ₁).card := hagree γ₁ hγ₁
    omega
  have hdouble : ∑ γ₁ ∈ Γ_C, ∑ γ₂ ∈ Γ_C.erase γ₁, (A γ₁ \ A γ₂).card =
      ∑ i : P1.I, (S i).card * (Γ_C.filter fun γ => (s_of γ).eval (nodeL i) ≠ wordL i).card := by
    have hLHS : ∀ γ₁ ∈ Γ_C, ∀ γ₂ ∈ Γ_C.erase γ₁,
        (A γ₁ \ A γ₂).card = ∑ i : P1.I,
          if (s_of γ₁).eval (nodeL i) = wordL i ∧ (s_of γ₂).eval (nodeL i) ≠ wordL i then 1 else 0 := by
      intro γ₁ _ γ₂ _
      rw [← Finset.card_filter]
      exact congr_arg Finset.card (by
        ext i; simp only [A, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and])
    calc ∑ γ₁ ∈ Γ_C, ∑ γ₂ ∈ Γ_C.erase γ₁, (A γ₁ \ A γ₂).card
        = ∑ γ₁ ∈ Γ_C, ∑ γ₂ ∈ Γ_C.erase γ₁, ∑ i : P1.I,
            if (s_of γ₁).eval (nodeL i) = wordL i ∧ (s_of γ₂).eval (nodeL i) ≠ wordL i then 1 else 0 :=
          Finset.sum_congr rfl fun γ₁ hγ₁ => Finset.sum_congr rfl fun γ₂ hγ₂ => hLHS γ₁ hγ₁ γ₂ hγ₂
      _ = ∑ γ₁ ∈ Γ_C, ∑ i : P1.I, ∑ γ₂ ∈ Γ_C.erase γ₁,
            if (s_of γ₁).eval (nodeL i) = wordL i ∧ (s_of γ₂).eval (nodeL i) ≠ wordL i then 1 else 0 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i : P1.I, ∑ γ₁ ∈ Γ_C, ∑ γ₂ ∈ Γ_C.erase γ₁,
            if (s_of γ₁).eval (nodeL i) = wordL i ∧ (s_of γ₂).eval (nodeL i) ≠ wordL i then 1 else 0 :=
          Finset.sum_comm
      _ = ∑ i : P1.I, (S i).card *
            (Γ_C.filter fun γ => (s_of γ).eval (nodeL i) ≠ wordL i).card := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have hinner : ∀ γ₁ ∈ Γ_C,
              (∑ γ₂ ∈ Γ_C.erase γ₁,
                if (s_of γ₁).eval (nodeL i) = wordL i ∧ (s_of γ₂).eval (nodeL i) ≠ wordL i
                then 1 else 0) =
              if (s_of γ₁).eval (nodeL i) = wordL i then
                (Γ_C.filter fun γ => (s_of γ).eval (nodeL i) ≠ wordL i).card else 0 := by
            intro γ₁ _
            split_ifs with h1
            · simp only [h1, true_and, ← Finset.card_filter]
              congr 1; ext γ₂
              simp only [Finset.mem_filter, Finset.mem_erase]
              constructor
              · rintro ⟨⟨_, hmem⟩, hne⟩; exact ⟨hmem, hne⟩
              · rintro ⟨hmem, hne⟩
                refine ⟨⟨fun hEq => hne (hEq ▸ h1), hmem⟩, hne⟩
            · simp only [h1, false_and, ↓reduceIte, Finset.sum_const_zero]
          rw [Finset.sum_congr rfl hinner, Finset.sum_ite, Finset.sum_const_zero, add_zero,
            Finset.sum_const, smul_eq_mul]
  have hlo : 42189 * (N * (N - 1)) ≤
      ∑ γ₁ ∈ Γ_C, ∑ γ₂ ∈ Γ_C.erase γ₁, (A γ₁ \ A γ₂).card := by
    calc 42189 * (N * (N - 1))
        = ∑ γ₁ ∈ Γ_C, ∑ _γ₂ ∈ Γ_C.erase γ₁, 42189 := by
          have h1 : ∀ γ₁ ∈ Γ_C, ∑ _γ₂ ∈ Γ_C.erase γ₁, 42189 = (N - 1) * 42189 := fun γ₁ hγ₁ => by
            rw [Finset.sum_const, Finset.card_erase_of_mem hγ₁, smul_eq_mul]
          rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul]; ring
      _ ≤ ∑ γ₁ ∈ Γ_C, ∑ γ₂ ∈ Γ_C.erase γ₁, (A γ₁ \ A γ₂).card :=
          Finset.sum_le_sum fun γ₁ hγ₁ => Finset.sum_le_sum fun γ₂ hγ₂ =>
            hdiff_ge γ₁ hγ₁ γ₂ (Finset.mem_erase.mp hγ₂).2 (Finset.mem_erase.mp hγ₂).1.symm
  have hhi : ∑ i : P1.I, (S i).card *
        (Γ_C.filter fun γ => (s_of γ).eval (nodeL i) ≠ wordL i).card ≤
      262144 * (a * (N - a)) := by
    have hcard_I : Fintype.card P1.I = 262144 := by
      rw [show Fintype.card P1.I = Fintype.card (Fin (2 ^ 18)) from rfl, Fintype.card_fin]
      norm_num
    have hterm : ∀ i : P1.I,
        (S i).card * (Γ_C.filter fun γ => (s_of γ).eval (nodeL i) ≠ wordL i).card ≤ a * (N - a) := by
      intro i
      let c := (S i).card
      let c' := (Γ_C.filter fun γ => (s_of γ).eval (nodeL i) ≠ wordL i).card
      have hsum : c + c' = N := Finset.card_filter_add_card_filter_not _
      have hquad : ∀ x y : ℕ, x + y = N → x ≤ a → x * y ≤ a * (N - a) := fun x y hxy hxa => by
        have hy : y = N - x := by omega
        rw [hy]
        zify [show x ≤ N by omega, show a ≤ N by omega]
        nlinarith
      rcases hdich i with h1 | h2
      · exact hquad c c' hsum h1
      · rw [mul_comm]; exact hquad c' c (by omega) h2
    calc ∑ i : P1.I, (S i).card * (Γ_C.filter fun γ => (s_of γ).eval (nodeL i) ≠ wordL i).card
        ≤ ∑ _i : P1.I, a * (N - a) := Finset.sum_le_sum fun i _ => hterm i
      _ = Fintype.card P1.I * (a * (N - a)) := by simp
      _ = 262144 * (a * (N - a)) := by rw [hcard_I]
  have hcmp : 7 * a * (N - a) ≤ N * (N - 1) :=
    Nat.mul_le_mul hge (by omega)
  have hpos_prod : 1 ≤ a * (N - a) := by
    have : 1 ≤ N - a := by omega
    nlinarith
  have hfinal : 42189 * (7 * a * (N - a)) ≤ 262144 * (a * (N - a)) :=
    (Nat.mul_le_mul_left 42189 hcmp).trans (hlo.trans (hdouble.le.trans hhi))
  have hrew : 42189 * (7 * a * (N - a)) = 295323 * (a * (N - a)) := by ring
  rw [hrew] at hfinal
  nlinarith
theorem card_le_mode1_mul_deg_poleDiv4Cap_of_G_eq_zero
    (M : Model) {Γ : Finset K}
    (F : Family M Γ)
    (hoh_lo : 0 ≤ M.overhead) (hoh_hi : M.overhead ≤ 5209)
    {L0 : Cap4} {C : Ideal Poly4}
    (hC : IsolatedCurve22J_7014 178469 (131071 + M.overhead.toNat) L0 C)
    (hG0 : Divisor.deg (RatFunc L) (FiberZ L (CurveK4 C hC))
      (diffDiv (RatFunc L) (FiberZ L (CurveK4 C hC))) = 0)
    (Γ_C : Finset K) (hΓ_sub : Γ_C ⊆ Γ)
    (v_of : K → Place (RatFunc L) (FiberX L (CurveK4 C hC)))
    (hv_z : ∀ γ ∈ Γ_C,
      Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) (v_of γ)
        (evalFX hC (MvPolynomial.X (3 : Fin 4)) -
          algebraMap (RatFunc L) (FiberX L (CurveK4 C hC))
            (RatFunc.C (algebraMap K L (M.label γ)))) < 1)
    (hv_Y : ∀ γ ∈ Γ_C,
      Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) (v_of γ)
        (evalFX hC (MvPolynomial.X (0 : Fin 4)) -
          algebraMap (RatFunc L) (FiberX L (CurveK4 C hC))
            (algebraMap (Polynomial L) (RatFunc L) (liftPoly (F.scalar γ)))) < 1) :
    (Γ_C.card : ℚ) ≤
      (89 / 10 : ℚ) * (Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (poleDiv4Cap hC) : ℚ) := by
  let Yk : FiberX L (CurveK4 C hC) := evalFX hC (MvPolynomial.X (0 : Fin 4))
  have hYk_ne : Yk ≠ 0 := fun h0 =>
    hC.dom_Y Polynomial.X Polynomial.X_ne_zero (by
      rw [← ker_evalFX hC, RingHom.mem_ker, Polynomial.aeval_X]; exact h0)
  have hY_in_S : Finsupp.single (0 : Fin 4) 1 ∈ Support4Cap L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0 := by
    have := hC.cap_pos; simp [Support4Cap]; omega
  have hpoleY_le : poleDivElem (RatFunc L) (FiberX L (CurveK4 C hC)) Yk ≤ poleDiv4Cap hC := fun v => by
    rw [poleDivElem_apply hYk_ne v, poleDiv4Cap, poleDivOfSet_apply]
    have hm := (Support4Cap_finite L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0).mem_toFinset.mpr hY_in_S
    have hsup := Finset.le_sup (f := fun m' =>
      (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
        (evalFX hC (MvPolynomial.monomial m' 1)))).toNat) hm
    have hX0 : MvPolynomial.monomial (Finsupp.single (0 : Fin 4) 1) (1 : BaseField) =
        MvPolynomial.X 0 := rfl
    rw [hX0] at hsup
    have hsupZ : (((max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v Yk)).toNat : ℕ) : ℤ) ≤
        _ := Int.ofNat_le.mpr hsup
    omega
  have ha_pos_z : 1 ≤ Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (poleDiv4Cap hC) :=
    one_le_deg_poleDiv4Cap hC
  let a : ℕ := (Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (poleDiv4Cap hC)).toNat
  have ha_cast : (a : ℤ) = Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (poleDiv4Cap hC) :=
    Int.toNat_of_nonneg (by omega)
  have ha_pos : 1 ≤ a := by omega
  have hdegY_le_a : Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC))
      (poleDivElem (RatFunc L) (FiberX L (CurveK4 C hC)) Yk) ≤ (a : ℤ) := by
    rw [ha_cast]; exact Divisor.deg_mono _ _ hpoleY_le
  let z_of : K → L := fun γ => algebraMap K L (M.label γ)
  have hz_inj : Set.InjOn z_of Γ_C := fun γ₁ _ γ₂ _ h => by
    have hlbl : M.label γ₁ = M.label γ₂ := (algebraMap K L).injective h
    unfold Model.label at hlbl
    exact sub_left_inj.mp hlbl
  let s_of : K → L[X] := fun γ => liftPoly (F.scalar γ)
  have hs_inj : Set.InjOn s_of Γ_C := fun γ₁ hγ₁ γ₂ hγ₂ h =>
    F.distinct (hΓ_sub hγ₁) (hΓ_sub hγ₂)
      (Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective h)
  have hs_deg : ∀ γ ∈ Γ_C, (s_of γ).natDegree ≤ 136280 := fun γ hγ => by
    dsimp only [s_of, liftPoly]
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap K L).injective]
    rcases (F.mark γ (hΓ_sub hγ)).scalar_degree with h0 | hle
    · rw [h0, Polynomial.natDegree_zero]; omega
    · change ((F.scalar γ).natDegree : ℤ) ≤ (131072 : ℤ) - 1 + M.overhead at hle
      omega
  let nodeL : P1.I → L := fun i => algebraMap K L (P1.node i)
  have hnode_inj : Function.Injective nodeL :=
    (algebraMap K L).injective.comp P1.node.injective
  let wordL : P1.I → L := fun i => algebraMap K L (M.word i)
  have hagree : ∀ γ ∈ Γ_C,
      178469 ≤ (Finset.univ.filter fun i : P1.I => (s_of γ).eval (nodeL i) = wordL i).card := by
    intro γ hγ
    let B := (F.mark γ (hΓ_sub hγ)).bad
    have hsub : B.support ⊆
        Finset.univ.filter fun i : P1.I => (s_of γ).eval (nodeL i) = wordL i := by
      intro i hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
      dsimp only [s_of, liftPoly, nodeL, wordL]
      rw [Polynomial.eval_map_apply, (F.mark γ (hΓ_sub hγ)).scalar_hits i hi]
    exact le_trans B.agreement (Finset.card_le_card hsub)
  have hdich : ∀ i : P1.I,
      (Γ_C.filter fun γ => (s_of γ).eval (nodeL i) = wordL i).card ≤ a ∨
      (Γ_C.filter fun γ => (s_of γ).eval (nodeL i) ≠ wordL i).card ≤ a := by
    intro i
    have hv_z' : ∀ γ ∈ Γ_C,
        Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) (v_of γ)
          (algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)) RatFunc.X -
            algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) (RatFunc.C (z_of γ))) < 1 :=
      fun γ hγ => by rw [← evalFX_X3 hC]; exact hv_z γ hγ
    rcases zero_vert_diff_node_dichotomy (CurveK4.tame_K0 C hC) hG0 Yk hYk_ne
        Γ_C z_of hz_inj s_of v_of hv_z' hv_Y (nodeL i) (wordL i) with h1 | h2
    · left
      have : ((Γ_C.filter fun γ => (s_of γ).eval (nodeL i) = wordL i).card : ℤ) ≤ (a : ℤ) :=
        le_trans h1 hdegY_le_a
      omega
    · right
      have : ((Γ_C.filter fun γ => (s_of γ).eval (nodeL i) ≠ wordL i).card : ℤ) ≤ (a : ℤ) :=
        le_trans h2 hdegY_le_a
      omega
  have hlt : Γ_C.card < 7 * a :=
    double_count_lt_seven_mul_7014 Γ_C s_of hs_inj hs_deg nodeL hnode_inj wordL hagree a ha_pos
      hdich
  rw [← ha_cast]
  have hq : (Γ_C.card : ℚ) ≤ 7 * (a : ℚ) := by
    have hnat : Γ_C.card ≤ 7 * a := le_of_lt hlt
    exact_mod_cast hnat
  have ha_nn : (0 : ℚ) ≤ (a : ℚ) := Nat.cast_nonneg a
  push_cast
  linarith
end
end Quartz71.Curve
end
