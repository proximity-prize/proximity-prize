-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.TwiceSky008
set_option linter.all false
set_option Elab.async false

namespace Twice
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
open _root_.Twice.Atlas71 Atlas71.Multi Koala73.Geometry MvPolynomial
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
end Twice
