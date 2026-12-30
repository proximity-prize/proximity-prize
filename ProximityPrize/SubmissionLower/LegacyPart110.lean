import ProximityPrize.SubmissionLower.LegacyPart104
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.LinearAlgebra.Projection
import Mathlib.RingTheory.DedekindDomain.PID
import Mathlib.RingTheory.Trace.Quotient
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Localization.NumDen
import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Localization.Module
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.RingTheory.IntegralClosure.IntegralRestrict
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.PrincipalIdealDomain

set_option linter.all false
set_option Elab.async false

section UnitLegacyPart110
section GroupLegacyPart105
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
section ZMerged_R6960CollisionTameSmith
set_option maxRecDepth 18000
set_option maxHeartbeats 5100000
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.CollisionTame
noncomputable section
open Matrix Module
open scoped Matrix BigOperators
variable {A K ι : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [Field K] [Fintype ι] [DecidableEq ι]
private theorem injective_of_one_layer (π : A) (pir : Irreducible π) (M : Matrix ι ι A)
    (one_layer : ∀ w : ι→A, (∀ i,π^2∣(M *ᵥ w) i) → ∀ i,π∣w i) :
    Function.Injective (Matrix.toLin' M) := by
  classical
  let f := Matrix.toLin' M
  apply (injective_iff_map_eq_zero f).mpr
  intro w zero
  have all (n : ℕ) : ∃ t : ι→A,w=π^n • t ∧ f t=0 := by
    induction n with
    | zero => exact ⟨w,by simp,zero⟩
    | succ n ih =>
      obtain ⟨t,eq,ft⟩ := ih
      have allDvd : ∀ i,π∣t i := one_layer t (fun i=>by
        have e := congrFun ft i
        change (M *ᵥ t) i=0 at e
        rw [e]
        exact dvd_zero _)
      choose u hu using allDvd
      have tu : t=π • u := funext hu
      have fu : f u=0 := by
        rw [tu,f.map_smul] at ft
        funext i
        exact (mul_eq_zero.mp (congrFun ft i)).resolve_left pir.ne_zero
      refine ⟨u,?_ ,fu⟩
      rw [eq,tu,smul_smul,pow_succ]
  funext i
  by_contra nz
  obtain ⟨m,a,ha⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible nz pir
  obtain ⟨u,eq,_⟩ := all (m+1)
  have dvd : π^(m+1)∣w i := ⟨u i,congrFun eq i⟩
  rw [ha] at dvd
  have c := (IsDiscreteValuationRing.addVal_le_iff_dvd (R:=A)).mpr dvd
  simp only [AddValuation.map_mul,AddValuation.map_pow,IsDiscreteValuationRing.addVal_eq_zero_of_unit,
    IsDiscreteValuationRing.addVal_uniformizer pir,nsmul_eq_mul,mul_one,zero_add,ENat.natCast_le_natCast] at c
  omega
private theorem basis_change_unit {A : Type*} [CommRing A]
    (a b : Basis ι A (ι→A)) : IsUnit (LinearMap.toMatrix a b (LinearMap.id (R:=A))) := by
  apply isUnit_iff_exists_inv.mpr
  refine ⟨LinearMap.toMatrix b a LinearMap.id,?_⟩
  rw [←LinearMap.toMatrix_comp b a b,LinearMap.id_comp,LinearMap.toMatrix_id]
omit [DecidableEq ι] in
private theorem count_zeros [DecidableEq K] (a : ι → K) :
    (∑ i,if a i=0 then (1:ℕ) else 0)=Fintype.card ι-Fintype.card {i // a i≠0} := by
  classical
  rw [Finset.sum_boole,←Fintype.card_subtype]
  simpa only [Nat.cast_id,ne_eq,not_not] using (Fintype.card_subtype_compl (fun i=>a i≠0))
theorem matrix_order_corank (π : A) (pir : Irreducible π) (M : Matrix ι ι A)
    (red : A→+*K) (ker : ∀ x,red x=0 ↔ π∣x)
    (nonunits : ∀ x:A,¬IsUnit x ↔ π∣x)
    (one_layer : ∀ w : ι→A, (∀ i,π^2∣(M *ᵥ w) i) → ∀ i,π∣w i) :
    Associated M.det (π^(Fintype.card ι-(M.map red).rank)) := by
  classical
  let f := Matrix.toLin' M
  let N := LinearMap.range f
  let e : (ι→A) ≃ₗ[A] N := LinearEquiv.ofInjective f (injective_of_one_layer π pir M one_layer)
  have rank : finrank A N=finrank A (ι→A) := e.finrank_eq.symm
  let b := Pi.basisFun A ι
  let dst := Submodule.smithNormalFormTopBasis b rank
  let bot := Submodule.smithNormalFormBotBasis b rank
  let src := bot.map e.symm
  let a := Submodule.smithNormalFormCoeffs b rank
  have diag_change (i : ι) : f (src i)=a i • dst i := by
    have h : f (src i)=(bot i:N) := congrArg Subtype.val (e.apply_symm_apply (bot i))
    exact h.trans (Submodule.smithNormalFormBotBasis_def b rank i)
  have shallow (i : ι) : ¬π^2∣a i := by
    rintro ⟨c,hc⟩
    have deep (j : ι) : π^2∣(M *ᵥ src i) j := by
      change π^2∣f (src i) j
      rw [diag_change]
      change π^2∣a i * dst i j
      rw [hc,mul_assoc]
      exact dvd_mul_right _ _
    choose u hu using one_layer (src i) deep
    have eq : src i=π • u := funext hu
    have bad := congrArg (fun v=>src.repr v i) eq
    rw [Basis.repr_self,Finsupp.single_eq_same,src.repr.map_smul,Finsupp.smul_apply,smul_eq_mul] at bad
    exact pir.not_isUnit (isUnit_iff_dvd_one.mpr ⟨_,bad⟩)
  have dia : LinearMap.toMatrix src dst f=diagonal a := by
    apply Matrix.ext
    intro i j
    rw [LinearMap.toMatrix_apply,diag_change,dst.repr.map_smul,Finsupp.smul_apply,
      Basis.repr_self,Matrix.diagonal_apply]
    by_cases eq : j=i
    · subst i
      simp only [Finsupp.single_eq_same,smul_eq_mul,mul_one,ite_true]
    · rw [Finsupp.single_eq_of_ne (Ne.symm eq),smul_zero]
      simp only [Ne.symm eq,ite_false]
  let U := LinearMap.toMatrix b dst (LinearMap.id (R:=A))
  let V := LinearMap.toMatrix src b (LinearMap.id (R:=A))
  have uU : IsUnit U := basis_change_unit b dst
  have uV : IsUnit V := basis_change_unit src b
  have std : LinearMap.toMatrix b b f=M := by
    change LinearMap.toMatrix (Pi.basisFun A ι) (Pi.basisFun A ι) (Matrix.toLin' M)=M
    rw [←Matrix.toLin_eq_toLin',LinearMap.toMatrix_toLin]
  have scaled : U*M*V=diagonal a := by
    rw [←dia,←std]
    unfold U V
    rw [←LinearMap.toMatrix_comp b b dst,LinearMap.id_comp,
      ←LinearMap.toMatrix_comp src b dst,LinearMap.comp_id]
  have determinant : Associated M.det (∏ i,a i) := by
    obtain ⟨u,hu⟩ := (Matrix.isUnit_iff_isUnit_det U).mp uU
    obtain ⟨v,hv⟩ := (Matrix.isUnit_iff_isUnit_det V).mp uV
    refine ⟨u*v,?_⟩
    rw [Units.val_mul,hu,hv,←det_diagonal,←scaled,det_mul,det_mul]
    ac_rfl
  have urU : IsUnit ((U.map red).det) :=
    (Matrix.isUnit_iff_isUnit_det _).mp (uU.map red.mapMatrix)
  have urV : IsUnit ((V.map red).det) :=
    (Matrix.isUnit_iff_isUnit_det _).mp (uV.map red.mapMatrix)
  have rdiag : (U.map red)*(M.map red)*(V.map red)=diagonal (fun i=>red (a i)) := by
    have h := congrArg red.mapMatrix scaled
    rw [map_mul,map_mul] at h
    refine h.trans ?_
    apply Matrix.ext
    intro i j
    by_cases eq : i=j <;> simp [eq]
  have rr : (M.map red).rank=Fintype.card {i // red (a i)≠0} := by
    rw [←Matrix.rank_mul_eq_right_of_isUnit_det _ _ urU,
      ←Matrix.rank_mul_eq_left_of_isUnit_det _ _ urV,rdiag,rank_diagonal]
  have entries (i : ι) : Associated (a i) (π^(if red (a i)=0 then (1:ℕ) else 0)) := by
    by_cases hz : red (a i)=0
    · obtain ⟨c,hc⟩ := (ker _).mp hz
      have unit : IsUnit c := by
        by_contra hu
        obtain ⟨r,hr⟩ := (nonunits _).mp hu
        exact shallow i ⟨r,by rw [hc,hr,pow_two,mul_assoc]⟩
      obtain ⟨u,hu⟩ := unit
      simp only [hz,ite_true,pow_one]
      exact Associated.symm ⟨u,by rw [hu,hc]⟩
    · have unit : IsUnit (a i) := by
        by_contra nu
        exact hz ((ker _).mpr ((nonunits _).mp nu))
      simpa only [hz,ite_false,pow_zero] using (associated_one_iff_isUnit.mpr unit)
  refine determinant.trans ?_
  have product := Associated.prod Finset.univ _ _ (fun i _=>entries i)
  rw [Finset.prod_pow_eq_pow_sum,count_zeros,←rr] at product
  exact product
end
end Lower6960.CollisionTame
end ZMerged_R6960CollisionTameSmith
section ZMerged_R6960CollisionTameBranch
section Merged_R6960TraceSpecialization
noncomputable section
namespace Lower6960.TraceSpecialization
open LinearMap
variable {K A : Type*} [Field K] [CommRing A] [Algebra K A] [FiniteDimensional K A]
theorem idempotent_multiple [IsArtinianRing A] (x : A) (nx : ¬IsNilpotent x) :
    ∃ h : A,(x*h)^2=x*h ∧ x*h≠0 := by
  obtain ⟨n,y,hy⟩ := IsArtinian.exists_pow_succ_smul_dvd x (1:A)
  let r:=x*y
  have stable {s t : A} (fix : s*t=s) (j : ℕ) : s*t^j=s := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ,←mul_assoc,ih,fix]
  have fixed : x^n*r=x^n := by simpa [r,pow_succ,mul_assoc] using hy
  have last : r^n*r=r^n := by
    have eq := congrArg (·*y^n) fixed
    simpa only [r,mul_pow,mul_assoc,mul_left_comm,mul_comm] using eq
  let h:=y*r^n
  have he : x*h=r^n := by dsimp [h]; rw [←mul_assoc,mul_comm (x*y)]; exact last
  refine ⟨h,?_,?_⟩
  · rw [he,pow_two]; exact stable last n
  · intro z
    have vanish:=stable fixed n
    rw [←he,z,mul_zero] at vanish
    exact nx ⟨n,vanish.symm⟩
theorem trace_radical (p : ℕ) [CharP K p] (small : Module.finrank K A<p) (x : A) :
    x∈LinearMap.ker (Algebra.traceForm K A) ↔ IsNilpotent x := by
  constructor
  · intro hx
    by_contra nx
    have : IsArtinianRing A := isArtinian_of_tower K (inferInstance : IsArtinian K A)
    obtain ⟨y,idemp,ne⟩ := idempotent_multiple x nx
    let e:=Algebra.lmul K A (x*y)
    have proj : IsIdempotentElem e := by
      change e*e=e
      change Algebra.lmul K A (x*y)*Algebra.lmul K A (x*y)=_
      rw [←map_mul,←pow_two,idemp]
    have trace : LinearMap.trace K A e=0 := LinearMap.congr_fun (LinearMap.mem_ker.mp hx) y
    rw [proj.isProj_range.trace] at trace
    have low := (Submodule.finrank_le (LinearMap.range e)).trans_lt small
    have dim := Nat.eq_zero_of_dvd_of_lt ((CharP.cast_eq_zero_iff K p _).mp trace) low
    have bot : LinearMap.range e = ⊥ := Submodule.finrank_eq_zero.mp dim
    have zero := LinearMap.range_eq_bot.mp bot
    have bad := LinearMap.congr_fun zero (1:A)
    change (x*y)*1=0 at bad
    exact ne (by simpa only [mul_one] using bad)
  · intro nil
    apply LinearMap.mem_ker.mpr
    ext y
    change Algebra.trace K A (x*y)=0
    rw [Algebra.trace_apply]
    apply (LinearMap.isNilpotent_trace_of_isNilpotent _).eq_zero
    exact ((Commute.all x y).isNilpotent_mul_right nil).map (Algebra.lmul K A)
theorem radical_specialization {B : Type*} [CommRing B] [Algebra K B] [FiniteDimensional K B]
    (p : ℕ) [CharP K p] (a : Module.finrank K A<p) (b : Module.finrank K B<p)
    (φ : A →ₐ[K] B) :
    Module.finrank K (LinearMap.ker (Algebra.traceForm K A)) ≤
      Module.finrank K (LinearMap.ker φ.toLinearMap) + Module.finrank K (LinearMap.ker (Algebra.traceForm K B)) := by
  let U:=LinearMap.ker (Algebra.traceForm K A)
  let V:=LinearMap.ker (Algebra.traceForm K B)
  let g : U→ₗ[K]V := (φ.toLinearMap.comp U.subtype).codRestrict V (fun x=>
    (trace_radical p b _).mpr (((trace_radical p a _).mp x.property).map φ))
  let lift : LinearMap.ker g →ₗ[K] LinearMap.ker φ.toLinearMap :=
    (U.subtype.comp (LinearMap.ker g).subtype).codRestrict _ (fun x=>by
      apply LinearMap.mem_ker.mpr
      exact congrArg Subtype.val (LinearMap.mem_ker.mp x.property))
  have inj : Function.Injective lift := by
    intro x y eq
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun w : LinearMap.ker φ.toLinearMap=>(w:A)) eq
  have ker := LinearMap.finrank_le_finrank_of_injective (f:=lift) inj
  have ran := Submodule.finrank_le (LinearMap.range g)
  have both := g.finrank_range_add_finrank_ker
  change Module.finrank K U≤_+Module.finrank K V
  omega
end Lower6960.TraceSpecialization
end
end Merged_R6960TraceSpecialization
section Merged_R6960TameTrace
noncomputable section
namespace Lower6960.TameTrace
open Algebra
variable {A B K C : Type*} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B]
    [UniqueFactorizationMonoid B] [Algebra A B] [Field K] [CommRing C]
    [Algebra K C] [FiniteDimensional K C]
private theorem first_layer (b : B) (bn : b≠0) (w : B) (nw : ¬b∣w)
    (red : B→+*C) (ker : ∀z,red z=0 ↔ b∣z) :
    ∃ m u:B,w*m=b*u ∧ ¬IsNilpotent (red u) := by
  obtain ⟨b',u,g,cop,gb,gu⟩ := UniqueFactorizationMonoid.exists_reduced_factors b bn w
  have nu : ¬IsUnit b' := by
    intro unit
    apply nw
    rw [←gb,←gu]
    exact mul_dvd_mul_left g unit.dvd
  refine ⟨b',u,by rw [←gb,←gu]; ring,?_⟩
  rintro ⟨n,hn⟩
  have dvd : b∣u^n := (ker _).mp (by rw [map_pow,hn])
  have part : b'∣b := gb ▸ dvd_mul_left ..
  have rel : IsRelPrime b' (u^n) := cop.pow_right
  exact nu (rel dvd_rfl (part.trans dvd))
theorem no_second_layer (π : A) (πn : π≠0) (bn : algebraMap A B π≠0)
    (base : A→+*K) (red : B→+*C) (surj : Function.Surjective red)
    (kerA : ∀z,base z=0 ↔ π∣z) (kerB : ∀z,red z=0 ↔ algebraMap A B π∣z)
    (trace_comp : ∀z,base (Algebra.trace A B z)=Algebra.trace K C (red z))
    (p : ℕ) [CharP K p] (small : Module.finrank K C<p)
    (w : B) (deep : ∀s,π^2∣Algebra.trace A B (w*s)) :
    algebraMap A B π∣w := by
  by_contra nw
  obtain ⟨m,u,eq,nu⟩ := first_layer (algebraMap A B π) bn w nw red kerB
  apply nu
  apply (TraceSpecialization.trace_radical p small _).mp
  apply LinearMap.mem_ker.mpr
  ext y
  obtain ⟨s,rfl⟩ := surj y
  change Algebra.trace K C (red u*red s)=0
  rw [←map_mul,←trace_comp]
  apply (kerA _).mpr
  have multiple := deep (m*s)
  rw [←mul_assoc,eq,mul_assoc,←Algebra.smul_def,map_smul,smul_eq_mul,pow_two] at multiple
  exact (mul_dvd_mul_iff_left πn).mp multiple
end Lower6960.TameTrace
end
end Merged_R6960TameTrace
section Merged_R6960CollisionTameOrder
set_option maxRecDepth 18000
set_option maxHeartbeats 5100000
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.CollisionTame
noncomputable section
open Matrix Module IsLocalRing
open scoped Matrix BigOperators
section Pairing
variable {A B K C ι : Type*} [CommRing A] [IsDomain A]
  [CommRing B] [IsDomain B] [UniqueFactorizationMonoid B] [Algebra A B]
  [Field K] [CommRing C] [Algebra K C] [FiniteDimensional K C] [Fintype ι] [DecidableEq ι]
omit [DecidableEq ι] in
private theorem trace_one_layer (π : A) (pn : π≠0) (bn : algebraMap A B π≠0)
    (base : A→+*K) (red : B→+*C) (onto : Function.Surjective red)
    (kerA : ∀ z,base z=0 ↔ π∣z) (kerB : ∀ z,red z=0 ↔ algebraMap A B π∣z)
    (tr : ∀ z,base (Algebra.trace A B z)=Algebra.trace K C (red z))
    (p : ℕ) [CharP K p] (small : finrank K C<p) (b : Basis ι A B) :
    ∀ u : ι→A,(∀ i,π^2∣((Algebra.traceMatrix A b)*ᵥu) i) → ∀ i,π∣u i := by
  intro u deep
  let w := b.equivFun.symm u
  have wsum : (∑ i,u i • b i)=w := (b.equivFun_symm_apply u).symm
  have row (i : ι) : Algebra.trace A B (w*b i)=((Algebra.traceMatrix A b)*ᵥu) i := by
    rw [←wsum,Finset.sum_mul,map_sum]
    change (∑ j, Algebra.trace A B ((u j • b j)*b i)) =
      ∑ j,Algebra.traceMatrix A b i j * u j
    apply Finset.sum_congr rfl
    intro j _
    rw [smul_mul_assoc,map_smul]
    simp only [smul_eq_mul,Algebra.traceMatrix_apply,Algebra.traceForm_apply,mul_comm (b j),mul_comm (u j)]
  have killed (z : B) : π^2∣Algebra.trace A B (w*z) := by
    have eq : (∑ i,b.equivFun z i • b i)=z :=
      (b.equivFun_symm_apply (b.equivFun z)).symm.trans (b.equivFun.symm_apply_apply z)
    conv_rhs => rw [←eq,Finset.mul_sum,map_sum]
    apply Finset.dvd_sum
    intro i _
    rw [mul_smul_comm,map_smul,smul_eq_mul,row]
    exact dvd_mul_of_dvd_right (deep i) _
  obtain ⟨q,hq⟩ := TameTrace.no_second_layer π pn bn base red onto kerA kerB tr p small w killed
  have eq : w=π • q := by simpa only [Algebra.smul_def] using hq
  have uv : u=π • b.equivFun q := by
    have exp := congrArg b.equivFun eq
    rw [b.equivFun.map_smul] at exp
    exact (b.equivFun.apply_symm_apply u).symm.trans exp
  intro i
  exact ⟨b.equivFun q i,congrFun uv i⟩
end Pairing
section Normalization
attribute [local instance] Ideal.Quotient.field
variable {A E : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [Field E] [Algebra A E]
abbrev LocalOrder (A E : Type*) [CommRing A] [Field E] [Algebra A E] := integralClosure A E
abbrev ClosedOrder (A E : Type*) [CommRing A] [IsLocalRing A] [Field E] [Algebra A E] :=
  LocalOrder A E ⧸ (Ideal.map (algebraMap A (LocalOrder A E)) (maximalIdeal A))
omit [IsDomain A] [IsDiscreteValuationRing A] in
private theorem scalar_inj (F : Type*) [Field F] [Algebra A F] [IsFractionRing A F]
    [Algebra F E] [IsScalarTower A F E] : Function.Injective (algebraMap A E) := by
  rw [IsScalarTower.algebraMap_eq A F E]
  exact (algebraMap F E).injective.comp (IsFractionRing.injective _ _)
private theorem torsionFreeField (F : Type*) [Field F] [Algebra A F] [IsFractionRing A F]
    [Algebra F E] [IsScalarTower A F E] : Module.IsTorsionFree A E := by
  apply Module.IsTorsionFree.of_smul_eq_zero
  intro a x zero
  rw [Algebra.smul_def,mul_eq_zero] at zero
  exact zero.imp (fun ha=>scalar_inj F (ha.trans (map_zero _).symm)) id
theorem normalization_pid (F : Type*) [Field F] [Algebra A F] [IsFractionRing A F]
    [Algebra F E] [IsScalarTower A F E] [FiniteDimensional F E] [Algebra.IsSeparable F E] : IsPrincipalIdealRing (LocalOrder A E) := by
  let B := LocalOrder A E
  let : IsDedekindDomain B := IsIntegralClosure.isDedekindDomain A F E B
  have baseInj : Function.Injective (algebraMap A B) := fun _ _ eq=>
    scalar_inj F (congrArg Subtype.val eq)
  let : Module.IsTorsionFree A B := Module.IsTorsionFree.of_smul_eq_zero fun a x eq=>by
    rw [Algebra.smul_def,mul_eq_zero] at eq
    exact eq.imp (fun ha=>baseInj (ha.trans (map_zero _).symm)) id
  have covers : {I : Ideal B | I.IsMaximal} ⊆ (maximalIdeal A).primesOver B := by
    intro P hp
    let : P.IsMaximal := hp
    have pm : (P.under A).IsMaximal := Ideal.isMaximal_under_of_isIntegral_of_isMaximal P
    exact ⟨hp.isPrime,⟨(IsLocalRing.eq_maximalIdeal pm).symm⟩⟩
  exact IsPrincipalIdealRing.of_finite_maximals ((IsDedekindDomain.primesOver_finite (maximalIdeal A) B).subset covers)
variable {F : Type*} [Field F] [Algebra A F] [IsFractionRing A F] [Algebra F E]
  [IsScalarTower A F E] [FiniteDimensional F E] [Algebra.IsSeparable F E]
theorem normalized_trace_order (p : ℕ) [CharP (ResidueField A) p] (small : finrank F E<p)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι A (LocalOrder A E))
    (π : A) (pir : Irreducible π) :
    IsDiscreteValuationRing.addVal A ((Algebra.traceMatrix A b).det) =
      ((Fintype.card ι-((Algebra.traceMatrix A b).map (residue A)).rank : ℕ):ℕ∞) := by
  classical
  let B := LocalOrder A E
  let m := maximalIdeal A
  let mx := m.map (algebraMap A B)
  let red : B→+*ClosedOrder A E := Ideal.Quotient.mk mx
  let base : A→+*(A ⧸ maximalIdeal A) := Ideal.Quotient.mk _
  let : IsPrincipalIdealRing B := normalization_pid (A:=A) (E:=E) F
  let : Module.Finite A B := Module.Finite.of_basis b
  let : Module.Free A B := Module.Free.of_basis b
  let : Module.IsTorsionFree A E := torsionFreeField F
  let : CharP (A ⧸ maximalIdeal A) p := inferInstanceAs (CharP (ResidueField A) p)
  let rb := IsLocalRing.basisQuotient b
  let : FiniteDimensional (A ⧸ maximalIdeal A) (ClosedOrder A E) := Module.Finite.of_basis rb
  have dim : finrank (A ⧸ maximalIdeal A) (ClosedOrder A E)<p := by
    rw [IsLocalRing.finrank_quotient_map,IsIntegralClosure.rank A F E B]
    exact small
  have kerA (z : A) : base z=0 ↔ π∣z := by
    change Ideal.Quotient.mk m z=0 ↔ _
    exact (Ideal.Quotient.eq_zero_iff_mem).trans (by
      change z∈maximalIdeal A ↔ π∣z
      rw [pir.maximalIdeal_eq,Ideal.mem_span_singleton])
  have kerB (z : B) : red z=0 ↔ algebraMap A B π∣z := by
    change Ideal.Quotient.mk (Ideal.map (algebraMap A B) (maximalIdeal A)) z=0 ↔ _
    rw [Ideal.Quotient.eq_zero_iff_mem,pir.maximalIdeal_eq,Ideal.map_span,Set.image_singleton,
      Ideal.mem_span_singleton]
  have comp (z : B) : base (Algebra.trace A B z)=Algebra.trace (A ⧸ maximalIdeal A) (ClosedOrder A E) (red z) :=
    (Algebra.trace_quotient_mk z).symm
  have nonunit (z : A) : ¬IsUnit z ↔ π∣z := by
    change z∈(maximalIdeal A) ↔ _
    rw [pir.maximalIdeal_eq,Ideal.mem_span_singleton]
  have bn : algebraMap A B π≠0 := by
    intro bad
    apply pir.ne_zero
    apply scalar_inj (A:=A) (E:=E) F
    rw [map_zero]
    exact congrArg Subtype.val bad
  have smith := matrix_order_corank π pir (Algebra.traceMatrix A b) base kerA nonunit
    (trace_one_layer π pir.ne_zero bn base red Ideal.Quotient.mk_surjective kerA kerB comp p dim b)
  have eq := (IsDiscreteValuationRing.addVal_eq_iff_associated _ _).mpr smith
  rwa [AddValuation.map_pow,IsDiscreteValuationRing.addVal_uniformizer pir,nsmul_eq_mul,mul_one] at eq
end Normalization
end
end Lower6960.CollisionTame
end Merged_R6960CollisionTameOrder
section Merged_R6960CollisionTameBranch
set_option maxRecDepth 17000
set_option maxHeartbeats 4700000
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.CollisionTame
noncomputable section
open Ideal IsLocalRing
open scoped Matrix
variable {R : Type*} [CommRing R] [IsDomain R]
private theorem primeCompl_le (P : Ideal R) [P.IsPrime] : P.primeCompl≤nonZeroDivisors R := by
  intro z hz
  apply mem_nonZeroDivisors_iff_ne_zero.mpr
  rintro rfl
  exact (Ideal.mem_primeCompl_iff.mp hz) (P.zero_mem)
theorem branch_algebraMap_injective (P : Ideal R) [P.IsPrime] :
    Function.Injective (algebraMap R (Localization.AtPrime P)) :=
  IsLocalization.injective _ (primeCompl_le P)
omit [IsDomain R] in
theorem branch_maximal (P : Ideal R) [P.IsPrime] (q : R) (span : P=Ideal.span {q}) :
    maximalIdeal (Localization.AtPrime P)=Ideal.span {algebraMap R (Localization.AtPrime P) q} := by
  let A := Localization.AtPrime P
  calc
    _ = P.map (algebraMap R A) := (IsLocalization.AtPrime.map_eq_maximalIdeal P A).symm
    _ = (Ideal.span {q}).map (algebraMap R A) := congrArg (Ideal.map (algebraMap R A)) span
    _ = _ := by rw [Ideal.map_span,Set.image_singleton]
theorem principal_prime_dvr [IsNoetherianRing R] (P : Ideal R) [P.IsPrime] (q : R) (nonzero : q≠0)
    (span : P=Ideal.span {q}) : IsDiscreteValuationRing (Localization.AtPrime P) := by
  let A := Localization.AtPrime P
  let : IsNoetherianRing A := IsLocalization.isNoetherianRing P.primeCompl A inferInstance
  have ideal := branch_maximal P q span
  have field : ¬IsField A := by
    rw [IsLocalRing.isField_iff_maximalIdeal_eq,ideal,Ideal.span_singleton_eq_bot]
    exact (map_ne_zero_iff _ (branch_algebraMap_injective P)).mpr nonzero
  have principal : (maximalIdeal A).IsPrincipal := ⟨_,ideal⟩
  exact ((IsDiscreteValuationRing.TFAE A field).out 5 1).mp principal
theorem branch_uniformizer (P : Ideal R) [P.IsPrime] (q : R) (nonzero : q≠0)
    (span : P=Ideal.span {q}) : Irreducible (algebraMap R (Localization.AtPrime P) q) :=
  IsDiscreteValuationRing.irreducible_of_span_eq_maximalIdeal _
    ((map_ne_zero_iff _ (branch_algebraMap_injective P)).mpr nonzero) (branch_maximal P q span)
omit [IsDomain R] in
private theorem residue_kernel (P : Ideal R) [P.IsPrime] (x : R) :
    residue (Localization.AtPrime P) (algebraMap R _ x)=0 ↔ x∈P := by
  change Ideal.Quotient.mk (maximalIdeal (Localization.AtPrime P)) (algebraMap R _ x)=0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem]
  change x∈(maximalIdeal (Localization.AtPrime P)).under R ↔ x∈P
  rw [IsLocalization.AtPrime.under_maximalIdeal (Localization.AtPrime P) P]
def branchResidue (P : Ideal R) [P.IsPrime] : R ⧸ P →+* ResidueField (Localization.AtPrime P) :=
  Ideal.Quotient.lift P ((residue (Localization.AtPrime P)).comp (algebraMap R _))
    (fun x h=>(residue_kernel P x).mpr h)
omit [IsDomain R] in
@[simp] theorem branchResidue_mk (P : Ideal R) [P.IsPrime] (x : R) :
    branchResidue P (Ideal.Quotient.mk P x)=residue (Localization.AtPrime P) (algebraMap R _ x) :=
  rfl
omit [IsDomain R] in
theorem branchResidue_injective (P : Ideal R) [P.IsPrime] : Function.Injective (branchResidue P) := by
  apply (injective_iff_map_eq_zero (branchResidue P)).mpr
  intro a hz
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective a
  exact Ideal.Quotient.eq_zero_iff_mem.mpr ((residue_kernel P x).mp hz)
omit [IsDomain R] in
theorem branch_power_dvd_iff [DecompositionMonoid R] (P : Ideal R) [P.IsPrime] (q : R) (pir : Irreducible q)
    (span : P=Ideal.span {q}) (n : ℕ) (a : R) :
    (algebraMap R (Localization.AtPrime P) q)^n∣algebraMap R (Localization.AtPrime P) a ↔ q^n∣a := by
  let A := Localization.AtPrime P
  let j := algebraMap R A
  constructor
  · intro hd
    have hP : (P^n).map j=Ideal.span {(j q)^n} := by
      rw [Ideal.map_pow,IsLocalization.AtPrime.map_eq_maximalIdeal P A,
        branch_maximal P q span,Ideal.span_singleton_pow]
    have hz : j a∈(P^n).map j := hP.symm ▸ Ideal.mem_span_singleton.mpr hd
    obtain ⟨m,hm,hma⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff P.primeCompl A (P^n) a).mp hz
    have notdiv : ¬q∣m := by
      intro dv
      apply (Ideal.mem_primeCompl_iff.mp hm)
      rw [span]
      exact Ideal.mem_span_singleton.mpr dv
    have src : q^n∣m*a := by
      have eq : P^n=Ideal.span {q^n} := congrArg (fun I : Ideal R=>I^n) span |>.trans (Ideal.span_singleton_pow _ _)
      exact Ideal.mem_span_singleton.mp (eq ▸ hma)
    exact ((pir.isRelPrime_iff_not_dvd).mpr notdiv).pow_left.dvd_of_dvd_mul_left src
  · intro dv
    rw [←map_pow]
    exact map_dvd (algebraMap R A) dv
theorem branch_order [IsNoetherianRing R] [DecompositionMonoid R] (P : Ideal R) [P.IsPrime] (q : R) (pir : Irreducible q)
    (span : P=Ideal.span {q}) (a : R) :
    let : IsDiscreteValuationRing (Localization.AtPrime P) := principal_prime_dvr P q pir.ne_zero span
    IsDiscreteValuationRing.addVal (Localization.AtPrime P) (algebraMap R (Localization.AtPrime P) a)=
      emultiplicity q a := by
  let A := Localization.AtPrime P
  let : IsDiscreteValuationRing A := principal_prime_dvr P q pir.ne_zero span
  let j := algebraMap R A
  change IsDiscreteValuationRing.addVal A (j a)=_
  apply ENat.eq_of_forall_natCast_le_iff
  intro n
  have val : IsDiscreteValuationRing.addVal A ((j q)^n)=(n:ℕ∞) := by
    rw [AddValuation.map_pow,IsDiscreteValuationRing.addVal_uniformizer (branch_uniformizer P q pir.ne_zero span),
      nsmul_eq_mul,mul_one]
  rw [←pow_dvd_iff_le_emultiplicity,←val,IsDiscreteValuationRing.addVal_le_iff_dvd]
  exact branch_power_dvd_iff P q pir span n a
variable {F : Type*} [Field F] [Algebra R F] [IsFractionRing R F]
def branchFractionHom (P : Ideal R) [P.IsPrime] : Localization.AtPrime P →+* F :=
  IsLocalization.lift (M:=P.primeCompl) (g:=algebraMap R F) fun r=>
    IsUnit.mk0 _ ((map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr
      (mem_nonZeroDivisors_iff_ne_zero.mp (primeCompl_le P r.property)))
@[simp] theorem branchFractionHom_apply (P : Ideal R) [P.IsPrime] (x : R) :
    branchFractionHom (F:=F) P (algebraMap R (Localization.AtPrime P) x)=algebraMap R F x :=
  IsLocalization.lift_eq _ _
theorem branchFraction_isFractionRing (P : Ideal R) [P.IsPrime] :
    let : Algebra (Localization.AtPrime P) F := (branchFractionHom (F:=F) P).toAlgebra
    IsFractionRing (Localization.AtPrime P) F := by
  let A := Localization.AtPrime P
  let : Algebra A F := (branchFractionHom (F:=F) P).toAlgebra
  let : IsScalarTower R A F := IsScalarTower.of_algebraMap_eq (R:=R) (S:=A) (A:=F)
    (branchFractionHom_apply (F:=F) P · |>.symm)
  exact IsFractionRing.isFractionRing_of_isDomain_of_isLocalization P.primeCompl A F
theorem trace_order_from_local_matrix [IsNoetherianRing R] [DecompositionMonoid R]
    (P : Ideal R) [P.IsPrime] (q : R) (pir : Irreducible q) (span : P=Ideal.span {q})
    {F E ι : Type*} [Field F] [Field E] [Fintype ι] [DecidableEq ι]
    [Algebra (Localization.AtPrime P) F] [IsFractionRing (Localization.AtPrime P) F]
    [Algebra (Localization.AtPrime P) E] [Algebra F E] [IsScalarTower (Localization.AtPrime P) F E]
    [FiniteDimensional F E] [Algebra.IsSeparable F E]
    (p : ℕ) [CharP (ResidueField (Localization.AtPrime P)) p] (small : Module.finrank F E<p)
    (b : Module.Basis ι (Localization.AtPrime P) (LocalOrder (Localization.AtPrime P) E))
    (M : Matrix ι ι R)
    (actual : M.map (algebraMap R (Localization.AtPrime P)) = Algebra.traceMatrix (Localization.AtPrime P) b) :
    emultiplicity q M.det=
      ((Fintype.card ι-((M.map (Ideal.Quotient.mk P)).map (branchResidue P)).rank : ℕ):ℕ∞) := by
  let A := Localization.AtPrime P
  let : IsDiscreteValuationRing A := principal_prime_dvr P q pir.ne_zero span
  let j := algebraMap R A
  have det : j M.det=(Algebra.traceMatrix A b).det := by
    have eq : (M.map j).det=j M.det := ((algebraMap R A).map_det M).symm
    exact eq.symm.trans (congrArg Matrix.det actual)
  have mapped : (Algebra.traceMatrix A b).map (residue A)=
      (M.map (Ideal.Quotient.mk P)).map (branchResidue P) := by rw [←actual]; rfl
  have ord := normalized_trace_order p small b (j q) (branch_uniformizer P q pir.ne_zero span)
  rw [←det,branch_order P q pir span,mapped] at ord
  exact ord
end
end Lower6960.CollisionTame
end Merged_R6960CollisionTameBranch
end ZMerged_R6960CollisionTameBranch
end
end GroupLegacyPart105

section GroupLegacyPart106
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
section Merged_R6960NormalizedFiber
noncomputable section
namespace Lower6960.NormalizedFiber
open Polynomial
open scoped Polynomial
section
variable {A F : Type*} [CommRing A] [Field F]
private theorem clear_coeff [DecompositionMonoid A] (ι : A→+*F) (inj : Function.Injective ι) (a b : A) (ne : a≠0)
    (cop : IsRelPrime a b) (v : F) {u w : A} (hu : ι u=v*ι a) (hw : ι w=v*ι b) :
    ∃ q : A,ι q=v := by
  have cross : u*b=w*a := inj (by rw [map_mul,map_mul,hu,hw]; ring)
  have divides : a∣u*b := cross ▸ dvd_mul_left a w
  obtain ⟨q,hq⟩ := cop.dvd_of_dvd_mul_right divides
  refine ⟨q, mul_right_cancel₀ ((map_ne_zero_iff ι inj).mpr ne) ?_⟩
  rw [←hu,hq,map_mul,mul_comm]
variable [IsDomain A] [UniqueFactorizationMonoid A] {E : Type*} [Field E] [Algebra A E]
theorem integral_of_coprime_clearings (K : Type*) [Field K] [Algebra A K] [IsFractionRing A K]
    [Algebra K E] [IsScalarTower A K E] [FiniteDimensional K E]
    {a b : A} (na : a≠0) (nb : b≠0) (cop : IsRelPrime a b) (v : E)
    (ca : IsIntegral A (algebraMap A E a*v)) (cb : IsIntegral A (algebraMap A E b*v)) :
    IsIntegral A v := by
  let ι:=algebraMap A K
  let p:=minpoly K v
  have inj : Function.Injective ι := IsFractionRing.injective A K
  have : FaithfulSMul A E := (faithfulSMul_iff_algebraMap_injective A E).mpr
    (by rw [IsScalarTower.algebraMap_eq A K E]; exact (algebraMap K E).injective.comp inj)
  have vint : IsIntegral K v := Algebra.IsIntegral.isIntegral v
  have scaled (c : A) (cn : c≠0) (ci : IsIntegral A (algebraMap A E c*v)) (i : ℕ) :
      ι ((minpoly A (algebraMap A E c*v)).coeff i) = p.coeff i*ι (c^(p.natDegree-i)) := by
    have idpoly := minpoly.isIntegrallyClosed_eq_field_fractions' K ci
    have eq : algebraMap A E c*v = ι c • v := by
      simp only [ι,Algebra.smul_def,←IsScalarTower.algebraMap_apply]
    rw [eq,IsIntegrallyClosed.minpoly_smul ((map_ne_zero_iff ι inj).mpr cn) vint] at idpoly
    have d := congrArg (fun q : (Polynomial K)=>q.coeff i) idpoly
    simpa only [p,eq,coeff_map,coeff_scaleRoots,map_pow,ι] using d.symm
  have lift : p∈Polynomial.lifts ι := by
    apply (lifts_iff_coeff_lifts _).mpr
    intro i
    let n:=p.natDegree-i
    have disjoint : IsRelPrime (a^n) b := cop.pow_left
    exact clear_coeff ι inj (a^n) (b^n) (pow_ne_zero _ na) disjoint.pow_right
      (p.coeff i) (scaled a na ca i) (scaled b nb cb i)
  obtain ⟨q,hq⟩ := lift
  change q.map ι=p at hq
  have monic : q.Monic := by
    apply inj.monic_map_iff.mpr
    rw [hq]; exact minpoly.monic vint
  refine ⟨q,monic,?_⟩
  have root := minpoly.aeval K v
  rw [←show p=minpoly K v from rfl,←hq,aeval_map_algebraMap] at root
  exact root
theorem cancel_on_normalization (K : Type*) [Field K] [Algebra A K] [IsFractionRing A K]
    [Algebra K E] [IsScalarTower A K E] [FiniteDimensional K E]
    {a b : A} (na : a≠0) (nb : b≠0) (cop : IsRelPrime a b)
    (u : integralClosure A E)
    (div : algebraMap A (integralClosure A E) a ∣ algebraMap A (integralClosure A E) b*u) :
    algebraMap A (integralClosure A E) a∣u := by
  obtain ⟨s,eq⟩ := div
  have inj : Function.Injective (algebraMap A E) := by
    rw [IsScalarTower.algebraMap_eq A K E]
    exact (algebraMap K E).injective.comp (IsFractionRing.injective A K)
  have av := (map_ne_zero_iff _ inj).mpr na
  let v := (u:E)/algebraMap A E a
  have aa : algebraMap A E a*v=u := by dsimp [v]; field_simp
  have bb : algebraMap A E b*v=s := by
    have eq' : algebraMap A E b*(u:E)=algebraMap A E a*(s:E) := congrArg Subtype.val eq
    dsimp [v]
    field_simp
    simpa only [mul_comm (s:E)] using eq'
  have vi := integral_of_coprime_clearings K na nb cop v (aa ▸ u.property) (bb ▸ s.property)
  exact ⟨⟨v,vi⟩,Subtype.ext aa.symm⟩
end
section Plane
variable {k : Type*} [Field k]
abbrev Plane (k : Type*) [Field k] := Polynomial (Polynomial k)
variable (E : Type*) [Field E] [Algebra (Plane k) E]
abbrev Order (k E : Type*) [Field k] [Field E] [Algebra (Plane k) E] := integralClosure (Plane k) E
def sliceIdeal (z : k) : Ideal (Order k E) :=
  Ideal.span {algebraMap (Plane k) (Order k E) (Polynomial.X-C (C z))}
abbrev Fiber (z : k) : Type _ := @HasQuotient.Quotient (↥(Order k E)) _
  (Ideal.instHasQuotient (R:=↥(Order k E))) (sliceIdeal E z)
def quotientMap (z : k) := @Ideal.Quotient.mk (↥(Order k E)) (Order k E).toRing (sliceIdeal E z)
theorem quotientMap_surjective (z : k) : Function.Surjective (quotientMap E z) :=
  fun u=>Ideal.Quotient.mk_surjective u
def baseMap (z : k) : (Polynomial k) →+* Fiber E z :=
  ((Ideal.Quotient.mk _).comp (algebraMap (Plane k) (Order k E))).comp C
variable [Algebra (FractionRing (Plane k)) E] [IsScalarTower (Plane k) (FractionRing (Plane k)) E]
    [FiniteDimensional (FractionRing (Plane k)) E]
theorem torsion_free (z : k) (q : (Polynomial k)) (nz : q≠0) (u : Fiber E z)
    (zero : baseMap E z q * u=0) : u=0 := by
  obtain ⟨v,rfl⟩ := Ideal.Quotient.mk_surjective u
  let a : Plane k := Polynomial.X-C (C z)
  let b : Plane k := C q
  have div : algebraMap (Plane k) (Order k E) a ∣ (algebraMap (Plane k) (Order k E) b)*v :=
    Ideal.mem_span_singleton.mp ((Ideal.Quotient.eq_zero_iff_mem).mp
      (show Ideal.Quotient.mk (sliceIdeal E z) (_*v)=0 by
        simpa only [map_mul,baseMap,b,RingHom.comp_apply] using zero))
  have an : a≠0 := X_sub_C_ne_zero _
  have bn : b≠0 := C_ne_zero.mpr nz
  have cop : IsRelPrime a b := (irreducible_X_sub_C _).isRelPrime_iff_not_dvd.mpr (by
    intro h
    exact nz (by simpa [b,Polynomial.IsRoot] using (dvd_iff_isRoot.mp h)))
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  exact Ideal.mem_span_singleton.mpr
    (cancel_on_normalization (FractionRing (Plane k)) an bn cop v div)
omit [Algebra (FractionRing (Plane k)) E] [IsScalarTower (Plane k) (FractionRing (Plane k)) E]
    [FiniteDimensional (FractionRing (Plane k)) E] in
theorem specialize (z : k) (f : Plane k) :
    Ideal.Quotient.mk (sliceIdeal E z) (algebraMap (Plane k) (Order k E) f) =
      baseMap E z (f.eval (C z)) := by
  apply Ideal.Quotient.eq.mpr
  apply Ideal.mem_span_singleton.mpr
  have h := map_dvd (algebraMap (Plane k) (Order k E)) (X_sub_C_dvd_sub_C_eval (a:=C z) (p:=f))
  simpa only [map_sub] using h
private theorem finite_image {A R M N : Type*} [Semiring A] [Semiring R]
    [AddCommMonoid M] [AddCommMonoid N] [Module A M] [Module R N] [source : Module.Finite A M]
    (f : M →+ N) (surj : Function.Surjective f) (specializeScalar : A→R)
    (compat : ∀ a v,f (a • v)=specializeScalar a • f v) : Module.Finite R N := by
  classical
  obtain ⟨s,span⟩ := source.1
  let t:=s.image f
  refine ⟨⟨t,top_unique ?_⟩⟩
  intro u trivialMem
  clear trivialMem
  obtain ⟨v,rfl⟩ := surj u
  have inside : v∈Submodule.span A (s : Set M) := span ▸ Submodule.mem_top
  induction inside using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span (Finset.mem_image_of_mem f hx)
  | zero => exact f.map_zero ▸ Submodule.zero_mem _
  | add a b _ _ ha hb => exact (f.map_add a b) ▸ Submodule.add_mem _ ha hb
  | smul c a _ ha => exact (compat c a) ▸ Submodule.smul_mem _ _ ha
set_option maxHeartbeats 1400000 in
theorem finite_free [Algebra.IsSeparable (FractionRing (Plane k)) E] (z : k) :
    letI : Module (Polynomial k) (Fiber E z) := Module.compHom (Fiber E z) (baseMap E z)
    Module.Finite (Polynomial k) (Fiber E z) ∧ Module.Free (Polynomial k) (Fiber E z) := by
  classical
  let : Module (Polynomial k) (Fiber E z) := Module.compHom (Fiber E z) (baseMap E z)
  have sourceFin : Module.Finite (Plane k) (Order k E) :=
    IsIntegralClosure.finite (Plane k) (FractionRing (Plane k)) E (Order k E)
  let m:=quotientMap E z
  have fin : Module.Finite (Polynomial k) (Fiber E z) :=
    finite_image (A:=Plane k) (R:=(Polynomial k)) (M:=↥(Order k E)) (N:=Fiber E z)
      m.toAddMonoidHom (quotientMap_surjective E z) (fun c=>c.eval (C z)) (by
        intro c v
        rw [Algebra.smul_def c v]
        change m (algebraMap (Plane k) (Order k E) c*v) = baseMap E z (c.eval (C z)) * m v
        rw [map_mul]; exact congrArg (·*m v) (specialize E z c))
  have tor : Module.IsTorsionFree (Polynomial k) (Fiber E z) := by
    apply Module.IsTorsionFree.of_smul_eq_zero
    intro r u eq
    by_cases zero : r=0
    · exact Or.inl zero
    · exact Or.inr (torsion_free E z r zero u eq)
  exact ⟨fin,inferInstance⟩
end Plane
end Lower6960.NormalizedFiber
end
end Merged_R6960NormalizedFiber
section Merged_R6960ChartIntegrality
noncomputable section
namespace Lower6960.ChartIntegrality
open Polynomial
open scoped Polynomial
variable {A F E : Type*} [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A]
    [Field F] [Algebra A F] [IsFractionRing A F] [Field E] [Algebra F E]
    [Algebra A E] [IsScalarTower A F E] [FiniteDimensional F E]
private theorem in_base (v : F) (loc : ∀ q : A,Irreducible q →
    ∃ d c : A, ¬q∣d ∧ algebraMap A F c=v*algebraMap A F d) :
    ∃ c : A,algebraMap A F c=v := by
  classical
  let a:=IsFractionRing.num A v
  let b:A:=IsFractionRing.den A v
  let i:=algebraMap A F
  have inj:=IsFractionRing.injective A F
  have nb : b≠0 := mem_nonZeroDivisors_iff_ne_zero.mp (IsFractionRing.den A v).property
  have eq : i a=v*i b := (div_eq_iff ((map_ne_zero_iff _ inj).mpr nb)).mp (IsFractionRing.mk'_num_den' A v)
  have unit : IsUnit b := by
    by_contra nu
    obtain ⟨q,ir,dv⟩ := WfDvdMonoid.exists_irreducible_factor nu nb
    obtain ⟨d,c,nd,hc⟩ := loc q ir
    have cross : a*d=c*b := inj (by
      change i (a*d)=i (c*b); rw [map_mul,map_mul,eq,hc]; ring)
    have product : q∣a*d := cross ▸ dv.trans (dvd_mul_left ..)
    have qa := (ir.prime.dvd_mul.mp product).resolve_right nd
    exact ir.not_isUnit (IsFractionRing.num_den_reduced A v qa dv)
  obtain ⟨u,hu⟩ := unit
  refine ⟨a*↑u⁻¹,?_⟩
  rw [map_mul,eq,←hu,mul_assoc,←map_mul,Units.mul_inv,map_one,mul_one]
theorem integral_from_places (F : Type*) [Field F] [Algebra A F] [IsFractionRing A F]
    [Algebra F E] [IsScalarTower A F E] [FiniteDimensional F E]
    (x : E) (loc : ∀ q : A,Irreducible q →
      ∃ d : A, ¬q∣d ∧ IsIntegral A (algebraMap A E d*x)) : IsIntegral A x := by
  let ι:=algebraMap A F
  have inj : Function.Injective ι := IsFractionRing.injective A F
  have : FaithfulSMul A E := (faithfulSMul_iff_algebraMap_injective A E).mpr
    (by rw [IsScalarTower.algebraMap_eq A F E]; exact (algebraMap F E).injective.comp inj)
  let f:=minpoly F x
  have intF : IsIntegral F x := Algebra.IsIntegral.isIntegral x
  have lift : f∈Polynomial.lifts ι := by
    apply (lifts_iff_coeff_lifts _).mpr
    intro j
    apply in_base (f.coeff j)
    intro q ir
    obtain ⟨d,nd,di⟩ := loc q ir
    have dn : d≠0 := fun eq=>nd (eq ▸ dvd_zero _)
    let n:=f.natDegree-j
    refine ⟨d^n,(minpoly A (algebraMap A E d*x)).coeff j,
      fun div=>nd (ir.prime.dvd_of_dvd_pow div),?_⟩
    have mp:=minpoly.isIntegrallyClosed_eq_field_fractions' F di
    have scale : algebraMap A E d*x=ι d • x := by
      simp only [ι,Algebra.smul_def,←IsScalarTower.algebraMap_apply]
    rw [scale,IsIntegrallyClosed.minpoly_smul ((map_ne_zero_iff _ inj).mpr dn) intF] at mp
    have c:=congrArg (fun g : (Polynomial F)=>g.coeff j) mp
    simpa only [n,f,scale,coeff_map,coeff_scaleRoots,map_pow,ι] using c.symm
  obtain ⟨g,hg⟩:=lift
  change g.map ι=f at hg
  have monic : g.Monic := inj.monic_map_iff.mpr (hg ▸ minpoly.monic intF)
  refine ⟨g,monic,?_⟩
  have root : aeval x f=0 := minpoly.aeval F x
  rwa [←hg,aeval_map_algebraMap] at root
end Lower6960.ChartIntegrality
end
end Merged_R6960ChartIntegrality
end
end GroupLegacyPart106

section GroupLegacyPart107
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
section ZMerged_R6960LineEulerPolynomial
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.LineEuler
noncomputable section
open Polynomial Module Submodule
open scoped Polynomial BigOperators
variable {k ι : Type*} [Field k] [Fintype ι] [DecidableEq ι]
theorem polynomial_cokernel (A : Matrix ι ι (Polynomial k)) (nonzero : A.det≠0) :
    FiniteDimensional k ((ι→(Polynomial k)) ⧸ LinearMap.range (Matrix.toLin' A)) ∧
    Module.finrank k ((ι→(Polynomial k)) ⧸ LinearMap.range (Matrix.toLin' A)) = A.det.natDegree := by
  let f := Matrix.toLin' A
  let N := LinearMap.range f
  have inj : Function.Injective f :=
    Matrix.mulVec_injective_of_det_mem_nonZeroDivisors (mem_nonZeroDivisors_iff_ne_zero.mpr nonzero)
  let e : (ι→(Polynomial k)) ≃ₗ[(Polynomial k)] N := LinearEquiv.ofInjective f inj
  have rank : Module.finrank (Polynomial k) N = Module.finrank (Polynomial k) (ι→(Polynomial k)) := e.finrank_eq.symm
  let b := Pi.basisFun (Polynomial k) ι
  let top := smithNormalFormTopBasis b rank
  let bot := smithNormalFormBotBasis b rank
  let a := smithNormalFormCoeffs b rank
  have anz (i : ι) : a i≠0 := smithNormalFormCoeffs_ne_zero b rank i
  let e' : (ι→(Polynomial k)) ≃ₗ[(Polynomial k)] N := top.equiv bot (Equiv.refl ι)
  let g : (ι→(Polynomial k)) →ₗ[(Polynomial k)] (ι→(Polynomial k)) := N.subtype ∘ₗ e'.toLinearMap
  have comp : N.subtype ∘ₗ e.toLinearMap = f := by ext x; rfl
  have asso := LinearMap.associated_det_comp_equiv N.subtype e e'
  rw [comp] at asso
  change Associated (LinearMap.det f) (LinearMap.det g) at asso
  have mat : LinearMap.toMatrix top top g = Matrix.diagonal a := by
    apply Matrix.ext
    intro i j
    rw [LinearMap.toMatrix_apply]
    change top.repr (↑(e' (top j)) : ι→(Polynomial k)) i = _
    have ej : (↑(e' (top j)) : ι→(Polynomial k))=a j • top j := calc
      _ = ↑(bot j) := congrArg Subtype.val (Basis.equiv_apply (b:=top) (b':=bot) (e:=Equiv.refl ι) (i:=j))
      _ = _ := smithNormalFormBotBasis_def b rank j
    rw [ej,top.repr.map_smul,Finsupp.smul_apply,Basis.repr_self,Matrix.diagonal_apply]
    by_cases same : j=i
    · subst i
      simp only [Finsupp.single_eq_same,smul_eq_mul,mul_one,ite_true]
    · rw [Finsupp.single_eq_of_ne (Ne.symm same),smul_zero]
      simp only [Ne.symm same,ite_false]
  rw [LinearMap.det_toLin',←LinearMap.det_toMatrix top,mat,Matrix.det_diagonal] at asso
  let : ∀ i, FiniteDimensional k ((Polynomial k) ⧸ Ideal.span ({a i} : Set (Polynomial k))) :=
    fun i=>(AdjoinRoot.powerBasis (anz i)).finite
  let dec := N.quotientEquivPiSpan b rank
  have finite : FiniteDimensional k ((ι→(Polynomial k)) ⧸ N) :=
    FiniteDimensional.of_injective (dec.restrictScalars k).toLinearMap dec.injective
  refine ⟨finite,?_⟩
  calc
    Module.finrank k ((ι→(Polynomial k)) ⧸ N) = ∑ i, Module.finrank k ((Polynomial k) ⧸ Ideal.span ({a i} : Set (Polynomial k))) :=
      Submodule.finrank_quotient_eq_sum k b rank
    _ = ∑ i, (a i).natDegree := Finset.sum_congr rfl fun i _=>(AdjoinRoot.powerBasis (anz i)).finrank
    _ = (∏ i,a i).natDegree := (natDegree_prod _ _ (fun i _=>anz i)).symm
    _ = A.det.natDegree := (natDegree_eq_of_degree_eq (degree_eq_degree_of_associated asso)).symm
end
end Lower6960.LineEuler
end ZMerged_R6960LineEulerPolynomial
section ZMerged_R6960LineEulerComparison
set_option maxHeartbeats 3400000
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.LineEuler
noncomputable section
open Module Submodule LinearMap
variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
theorem compare_lattices (F A B : Submodule k V) (inc : A≤B) (cover : F⊔B=⊤)
    [FiniteDimensional k ↥(F⊓B)] [FiniteDimensional k (B ⧸ A.comap B.subtype)] :
    FiniteDimensional k ↥(F⊓A) ∧ FiniteDimensional k (V ⧸ (F⊔A)) ∧
    finrank k ↥(F⊓A) + finrank k (B ⧸ A.comap B.subtype) =
      finrank k (V ⧸ (F⊔A)) + finrank k ↥(F⊓B) := by
  let D := A.comap B.subtype
  let P := F⊔A
  let toB : ↥(F⊓B) →ₗ[k] B := Submodule.inclusion inf_le_right
  let f : ↥(F⊓B) →ₗ[k] (B ⧸ D) := D.mkQ ∘ₗ toB
  let g : (B ⧸ D) →ₗ[k] (V ⧸ P) := D.mapQ P B.subtype fun y hy=>Submodule.mem_sup_right hy
  have eval_g (b : B) : g (D.mkQ b)=P.mkQ (b:V) := rfl
  have eval_f (b : ↥(F⊓B)) : f b=D.mkQ (toB b) := rfl
  have g_surj : Function.Surjective g := by
    intro v
    obtain ⟨v,rfl⟩ := P.mkQ_surjective v
    have mem : v∈F⊔B := cover.symm ▸ Submodule.mem_top
    obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp mem
    refine ⟨D.mkQ ⟨y,hy⟩,?_⟩
    have zero : P.mkQ x=0 := by
      rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
      exact Submodule.mem_sup_left hx
    rw [eval_g,map_add,zero,zero_add]
  have exact_fg : f.range = g.ker := by
    ext v
    constructor
    · rintro ⟨x,rfl⟩
      rw [LinearMap.mem_ker,eval_f,eval_g,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
      exact Submodule.mem_sup_left x.property.1
    · intro hv
      obtain ⟨b,rfl⟩ := D.mkQ_surjective v
      rw [LinearMap.mem_ker,eval_g,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at hv
      obtain ⟨x,hx,y,hy,h⟩ := Submodule.mem_sup.mp hv
      have xB : x∈B := by
        rw [show x=(b:V)-y by rw [←h,add_sub_cancel_right]]
        exact B.sub_mem b.property (inc hy)
      refine ⟨⟨x,⟨hx,xB⟩⟩,?_⟩
      rw [eval_f,←sub_eq_zero,←map_sub,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
      change x-(b:V)∈A
      rw [←h,sub_add_cancel_left]
      exact A.neg_mem hy
  have e : ↥(F⊓A) ≃ₗ[k] f.ker := by
    let into : ↥(F⊓A) →ₗ[k] ↥(F⊓B) := Submodule.inclusion (inf_le_inf_left _ inc)
    have kernel (v : ↥(F⊓B)) : v∈f.ker ↔ (v:V)∈A := by
      rw [LinearMap.mem_ker,eval_f,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
      rfl
    let i := into.codRestrict f.ker fun v=>(kernel (into v)).mpr v.property.2
    refine LinearEquiv.ofBijective i ⟨fun v w eq=>Subtype.ext (congrArg (fun z : f.ker=>(z.1:V)) eq),?_⟩
    intro z
    exact ⟨⟨z.1,⟨z.1.property.1,(kernel z.1).mp z.property⟩⟩,rfl⟩
  have : FiniteDimensional k (V ⧸ P) := FiniteDimensional.of_surjective g g_surj
  have : FiniteDimensional k ↥(F⊓A) := FiniteDimensional.of_injective e.toLinearMap e.injective
  have hf := LinearMap.finrank_range_add_finrank_ker f
  have hg := LinearMap.finrank_range_add_finrank_ker g
  rw [exact_fg,←e.finrank_eq] at hf
  rw [LinearMap.range_eq_top.mpr g_surj,finrank_top] at hg
  exact ⟨inferInstance,inferInstance,by dsimp only [P,D] at *; omega⟩
end
end Lower6960.LineEuler
end ZMerged_R6960LineEulerComparison
section ZMerged_R6960LineEulerFree
section Merged_R6960LineEulerCharts
set_option maxHeartbeats 3400000
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.LineEuler
noncomputable section
open LaurentPolynomial Polynomial Module Submodule
open scoped Polynomial BigOperators
abbrev Laurent (k : Type*) [Field k] := LaurentPolynomial k
variable {k ι : Type*} [Field k]
def infinityEmbedding : (Polynomial k) →ₐ[k] Laurent k := invert.toAlgHom.comp Polynomial.toLaurentAlg
@[simp] theorem infinityEmbedding_apply (f : (Polynomial k)) :
    infinityEmbedding f=invert f.toLaurent := rfl
theorem infinityEmbedding_injective : Function.Injective (infinityEmbedding (k:=k)) :=
  (invert (R:=k)).injective.comp Polynomial.toLaurent_injective
def shiftPolynomial (N : ℕ) : (Polynomial k) →ₗ[k] Laurent k :=
  (LinearMap.mul k (Laurent k) (T (N:ℤ))).comp infinityEmbedding.toLinearMap
@[simp] theorem shiftPolynomial_apply (N : ℕ) (f : (Polynomial k)) :
    shiftPolynomial N f=T (N:ℤ)*infinityEmbedding f := rfl
theorem coeff_shift (f : Laurent k) (N m : ℤ) : (T N*f).coeff m=f.coeff (m-N) := by
  change ((AddMonoidAlgebra.single N 1)*f).coeff m=_
  rw [AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff (m-N) (by intro v _; omega),one_mul]
private theorem range_finitePolynomial :
    LinearMap.range (Polynomial.toLaurentAlg (R:=k)).toLinearMap =
      AddMonoidAlgebra.supported k k (Set.Ici (0:ℤ)) := by
  apply le_antisymm
  · rintro _ ⟨p,rfl⟩
    change ↑p.toLaurent.coeff.support ⊆ Set.Ici (0:ℤ)
    rw [support_coeff_toLaurent]
    intro n hn
    obtain ⟨m,_,rfl⟩ := Finset.mem_map.mp hn
    exact Int.natCast_nonneg m
  · rw [AddMonoidAlgebra.supported_eq_span_single]
    apply Submodule.span_le.mpr
    rintro _ ⟨m,hm,rfl⟩
    refine ⟨Polynomial.X ^ m.toNat,?_⟩
    change (Polynomial.X ^ m.toNat : (Polynomial k)).toLaurent=T m
    rw [Polynomial.toLaurent_X_pow,Int.toNat_of_nonneg hm]
theorem range_shiftPolynomial (N : ℕ) :
    LinearMap.range (shiftPolynomial (k:=k) N) = AddMonoidAlgebra.supported k k (Set.Iic (N:ℤ)) := by
  apply le_antisymm
  · rintro _ ⟨p,rfl⟩
    apply AddMonoidAlgebra.mem_supported'.mpr
    intro m hm
    rw [shiftPolynomial_apply,coeff_shift,infinityEmbedding_apply,invert_apply]
    apply Finsupp.notMem_support_iff.mp
    rw [support_coeff_toLaurent]
    intro h
    obtain ⟨j,_,hj⟩ := Finset.mem_map.mp h
    change (j:ℤ)= -(m-(N:ℤ)) at hj
    change ¬m≤(N:ℤ) at hm
    omega
  · rw [AddMonoidAlgebra.supported_eq_span_single]
    apply Submodule.span_le.mpr
    rintro _ ⟨m,hm,rfl⟩
    refine ⟨Polynomial.X ^ ((N:ℤ)-m).toNat,?_⟩
    change shiftPolynomial N _=T m
    rw [shiftPolynomial_apply,infinityEmbedding_apply,Polynomial.toLaurent_X_pow,invert_T,←T_add]
    congr 1
    change m≤(N:ℤ) at hm
    omega
private theorem shiftPolynomial_injective (N : ℕ) : Function.Injective (shiftPolynomial (k:=k) N) := by
  intro p q eq
  apply infinityEmbedding_injective
  have cancel := congrArg (fun x : Laurent k=>T (-(N:ℤ))*x) eq
  simpa only [shiftPolynomial_apply,←mul_assoc,←T_add,neg_add_cancel,T_zero,one_mul] using cancel
def finiteLattice (k ι : Type*) [Field k] : Submodule k (ι→Laurent k) :=
  Submodule.pi Set.univ fun _=>AddMonoidAlgebra.supported k k (Set.Ici (0:ℤ))
def upperLattice (k ι : Type*) [Field k] (N : ℕ) : Submodule k (ι→Laurent k) :=
  Submodule.pi Set.univ fun _=>AddMonoidAlgebra.supported k k (Set.Iic (N:ℤ))
theorem mem_finiteLattice (v : ι→Laurent k) : v∈finiteLattice k ι ↔
    ∃ p : ι→(Polynomial k), ∀ i,(p i).toLaurent=v i := by
  classical
  change (∀ i : ι,i∈Set.univ→v i∈AddMonoidAlgebra.supported k k (Set.Ici (0:ℤ))) ↔ _
  simp only [Set.mem_univ,forall_true_left,←range_finitePolynomial,LinearMap.mem_range]
  exact ⟨fun h=>⟨fun i=>(h i).choose,fun i=>(h i).choose_spec⟩,fun ⟨p,hp⟩ i=>⟨p i,hp i⟩⟩
def shiftVector (N : ℕ) : (ι→(Polynomial k)) →ₗ[k] (ι→Laurent k) :=
  LinearMap.pi fun i=>(shiftPolynomial N).comp (LinearMap.proj i)
@[simp] theorem shiftVector_apply (N : ℕ) (p : ι→(Polynomial k)) (i : ι) :
    shiftVector N p i=T (N:ℤ)*infinityEmbedding (p i) := rfl
theorem range_shiftVector (N : ℕ) : LinearMap.range (shiftVector (k:=k) (ι:=ι) N)=upperLattice k ι N := by
  classical
  ext v
  change (∃ p : ι→(Polynomial k),shiftVector N p=v) ↔
    ∀ i : ι,i∈Set.univ→ v i∈AddMonoidAlgebra.supported k k (Set.Iic (N:ℤ))
  simp only [Set.mem_univ,forall_true_left,←range_shiftPolynomial,LinearMap.mem_range]
  constructor
  · rintro ⟨p,rfl⟩ i
    exact ⟨p i,rfl⟩
  · intro h
    choose p hp using h
    exact ⟨p,funext hp⟩
def upperEquiv (N : ℕ) : (ι→(Polynomial k)) ≃ₗ[k] upperLattice k ι N := by
  let j := (shiftVector (k:=k) (ι:=ι) N).codRestrict (upperLattice k ι N)
    (fun p=>(range_shiftVector (k:=k) (ι:=ι) N) ▸ LinearMap.mem_range_self _ p)
  refine LinearEquiv.ofBijective j ⟨?_,?_⟩
  · intro p q h
    exact funext fun i=>shiftPolynomial_injective N (congrFun (congrArg Subtype.val h) i)
  · intro q
    have mq : (q:ι→Laurent k)∈(shiftVector (k:=k) (ι:=ι) N).range := (range_shiftVector (k:=k) (ι:=ι) N).symm ▸ q.property
    obtain ⟨p,hp⟩ := mq
    exact ⟨p,Subtype.ext hp⟩
@[simp] theorem upperEquiv_val (N : ℕ) (p : ι→(Polynomial k)) :
    ((upperEquiv N p):ι→Laurent k)=shiftVector N p := rfl
theorem finite_sup_upper (N : ℕ) : finiteLattice k ι⊔upperLattice k ι N=⊤ := by
  classical
  apply eq_top_iff.mpr
  intro v _
  let vf (i : ι) : Laurent k := AddMonoidAlgebra.ofCoeff ((v i).coeff.filter (fun n=>0≤n))
  refine Submodule.mem_sup.mpr ⟨vf,?_,v-vf,?_,by abel⟩
  · intro i _
    apply AddMonoidAlgebra.mem_supported'.mpr
    intro m hm
    change ¬0≤m at hm
    change ((v i).coeff.filter (fun n=>0≤n)) m=0
    simp [hm]
  · intro i _
    apply AddMonoidAlgebra.mem_supported'.mpr
    intro m hm
    change ¬m≤(N:ℤ) at hm
    have p : 0≤m := by omega
    change ((v i).coeff-((v i).coeff.filter (fun n=>0≤n))) m=0
    simp [p]
variable [Fintype ι]
theorem finite_inter_upper (N : ℕ) :
    FiniteDimensional k ↥(finiteLattice k ι⊓upperLattice k ι N) ∧
      finrank k ↥(finiteLattice k ι⊓upperLattice k ι N)=Fintype.card ι*(N+1) := by
  classical
  let I := Set.Icc (0:ℤ) (N:ℤ)
  let S := AddMonoidAlgebra.supported k k I
  let V := finiteLattice k ι⊓upperLattice k ι N
  let e : V ≃ₗ[k] (ι→S) := {
    toFun := fun v i=>⟨v.1 i,fun m hm=>⟨v.property.1 i (Set.mem_univ _) hm,v.property.2 i (Set.mem_univ _) hm⟩⟩
    invFun := fun v=>⟨fun i=>v i,⟨fun i _ m hm=>(v i).property hm |>.1,fun i _ m hm=>(v i).property hm |>.2⟩⟩
    left_inv := fun _=>rfl
    right_inv := fun _=>rfl
    map_add' := fun _ _=>rfl
    map_smul' := fun _ _=>rfl }
  let e' : V ≃ₗ[k] (ι→I→₀ k) := e.trans (LinearEquiv.piCongrRight fun _=>AddMonoidAlgebra.supportedEquivFinsupp I)
  have memI (m : ℤ) : m∈Finset.Icc (0:ℤ) (N:ℤ) ↔ m∈I := Finset.mem_Icc
  let : Fintype I := Fintype.ofFinset (Finset.Icc (0:ℤ) (N:ℤ)) memI
  have card : Fintype.card I=N+1 := (Fintype.card_ofFinset _ memI).trans (by rw [Int.card_Icc]; omega)
  have finite : FiniteDimensional k V := FiniteDimensional.of_injective e'.toLinearMap e'.injective
  refine ⟨finite,?_⟩
  change finrank k V=_
  rw [e'.finrank_eq,Module.finrank_pi_fintype]
  simp [Module.finrank_finsupp_self,card]
end
end Lower6960.LineEuler
end Merged_R6960LineEulerCharts
section Merged_R6960LineEulerTransition
set_option maxHeartbeats 4300000
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.LineEuler
noncomputable section
open LaurentPolynomial Polynomial Module
open scoped Polynomial BigOperators
variable {k ι : Type*} [Field k]
theorem unit_monomial (f : Laurent k) (h : IsUnit f) :
    ∃ (c : k) (j : ℤ),c≠0 ∧ f=LaurentPolynomial.C c*T j := by
  obtain ⟨u,rfl⟩ := h
  obtain ⟨n,a,ea⟩ := LaurentPolynomial.exists_T_pow (u:Laurent k)
  obtain ⟨m,b,eb⟩ := LaurentPolynomial.exists_T_pow (↑u⁻¹:Laurent k)
  have product : a*b=(Polynomial.X : (Polynomial k))^(n+m) := by
    apply Polynomial.toLaurent_injective
    rw [map_mul,ea,eb,Polynomial.toLaurent_X_pow]
    rw [mul_mul_mul_comm,Units.mul_inv,one_mul,←T_add]
    push_cast
    rfl
  obtain ⟨j,_,h⟩ := (dvd_prime_pow (Polynomial.prime_X (R:=k)) (n+m)).mp (show a∣_ from ⟨b,product.symm⟩)
  obtain ⟨v,hv⟩ := h.symm
  let c := (v:(Polynomial k)).coeff 0
  have vC : (v:(Polynomial k))=Polynomial.C c := eq_C_of_natDegree_eq_zero (natDegree_coe_units v)
  have cn : c≠0 := by
    intro z
    exact v.ne_zero (by rw [vC,z,map_zero])
  have aa : a=(Polynomial.X : (Polynomial k))^j*Polynomial.C c := by
    rw [vC] at hv
    exact hv.symm
  refine ⟨c,(j:ℤ)-n,cn,?_⟩
  have shifted : (u:Laurent k)*T (n:ℤ)=LaurentPolynomial.C c*T (j:ℤ) := by
    rw [←ea,aa,map_mul,Polynomial.toLaurent_X_pow,Polynomial.toLaurent_C,mul_comm]
  calc
    (u:Laurent k) = ((u:Laurent k)*T (n:ℤ))*T (-(n:ℤ)) := by
      rw [mul_assoc,←T_add,add_neg_cancel,T_zero,mul_one]
    _ = LaurentPolynomial.C c*T ((j:ℤ)-n) := by rw [shifted,mul_assoc,T_sub]
variable [Fintype ι]
theorem clear_transition (G : Matrix ι ι (Laurent k)) :
    ∃ (N : ℕ) (A : Matrix ι ι (Polynomial k)), G=(T (R:=k) (N:ℤ)) • A.map (infinityEmbedding (k:=k)) := by
  classical
  let N := Finset.univ.sup fun i : ι=>Finset.univ.sup fun j : ι=>(G i j).coeff.support.sup Int.toNat
  have bound (i j : ι) {m : ℤ} (hm : m∈(G i j).coeff.support) : m≤(N:ℤ) := by
    have a := Finset.le_sup (f:=Int.toNat) hm
    have b := Finset.le_sup (f:=fun j : ι=>(G i j).coeff.support.sup Int.toNat) (Finset.mem_univ j)
    have c : (Finset.univ.sup fun j : ι=>(G i j).coeff.support.sup Int.toNat)≤N :=
      Finset.le_sup (f:=fun i : ι=>Finset.univ.sup fun j : ι=>(G i j).coeff.support.sup Int.toNat)
        (Finset.mem_univ i)
    have d := a.trans (b.trans c)
    omega
  have fit (i j : ι) : ∃ p : (Polynomial k),shiftPolynomial N p=G i j := by
    change G i j∈LinearMap.range (shiftPolynomial N)
    rw [range_shiftPolynomial]
    exact AddMonoidAlgebra.mem_supported.mpr (fun _ hm=>bound i j hm)
  choose a ha using fit
  refine ⟨N,a,?_⟩
  apply Matrix.ext
  intro i j
  exact (ha i j).symm
variable [DecidableEq ι]
theorem transition_degree (G : Matrix ι ι (Laurent k)) (unit : IsUnit G)
    (N : ℕ) (A : Matrix ι ι (Polynomial k)) (clear : G=(T (R:=k) (N:ℤ)) • A.map (infinityEmbedding (k:=k))) :
    A.det≠0 ∧ ∃ d : ℤ, G.det.degree=(d:WithBot ℤ) ∧
      d=(Fintype.card ι:ℤ)*(N:ℤ)-(A.det.natDegree:ℤ) := by
  let M : ℤ := (Fintype.card ι:ℤ)*(N:ℤ)
  have unitDet : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp unit
  have mapDet : (A.map (infinityEmbedding (k:=k))).det=infinityEmbedding A.det :=
    ((infinityEmbedding (k:=k)).toRingHom.map_det A).symm
  have factor : G.det = (T M : Laurent k)*infinityEmbedding A.det := by
    rw [clear,Matrix.det_smul,mapDet,LaurentPolynomial.T_pow]
  have nz : A.det≠0 := by
    intro h
    exact unitDet.ne_zero (by rw [factor,h,map_zero,mul_zero])
  obtain ⟨c,d,cn,hd⟩ := unit_monomial G.det unitDet
  have monomial : infinityEmbedding A.det=LaurentPolynomial.C c*T (d-M) := calc
    _ = (T (-M):Laurent k)*G.det := by rw [factor,←mul_assoc,←T_add,neg_add_cancel,T_zero,one_mul]
    _ = _ := by rw [hd,mul_left_comm,←T_add]; congr 2; omega
  have direct : A.det.toLaurent = LaurentPolynomial.C c*T (M-d) := by
    have eq := congrArg (invert (R:=k)) monomial
    simpa only [infinityEmbedding_apply,involutive_invert A.det.toLaurent,map_mul,invert_C,invert_T,neg_sub] using eq
  have supp : A.det.toLaurent.coeff.support={M-d} := by
    rw [direct,support_coeff_C_mul_T_of_ne_zero cn]
  have degreeMem : (A.det.natDegree:ℤ)∈A.det.toLaurent.coeff.support := by
    rw [support_coeff_toLaurent]
    exact Finset.mem_map.mpr ⟨_,natDegree_mem_support_of_nonzero nz,rfl⟩
  have deg := Finset.mem_singleton.mp (supp ▸ degreeMem)
  exact ⟨nz,d,by rw [hd,degree_C_mul_T _ _ cn],by change d=M-_; omega⟩
end
end Lower6960.LineEuler
end Merged_R6960LineEulerTransition
section Merged_R6960LineEuler
set_option maxHeartbeats 4400000
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.LineEuler
noncomputable section
open LaurentPolynomial Polynomial Module Submodule
open scoped Polynomial BigOperators
variable {k ι : Type*} [Field k] [Fintype ι] [DecidableEq ι]
def transitionLattice (G : Matrix ι ι (Laurent k)) : Submodule k (ι→Laurent k) :=
  (upperLattice k ι 0).map ((Matrix.toLin' G).restrictScalars k)
abbrev H0 (G : Matrix ι ι (Laurent k)) := ↥(finiteLattice k ι⊓transitionLattice G)
abbrev H1 (G : Matrix ι ι (Laurent k)) := (ι→Laurent k) ⧸ (finiteLattice k ι⊔transitionLattice G)
private theorem action_commutes (G : Matrix ι ι (Laurent k)) (N : ℕ) (A : Matrix ι ι (Polynomial k))
    (clear : G=(T (R:=k) (N:ℤ)) • A.map (infinityEmbedding (k:=k))) (v : ι→(Polynomial k)) :
    Matrix.toLin' G (shiftVector 0 v)=shiftVector N (Matrix.toLin' A v) := by
  funext i
  rw [Matrix.toLin'_apply,shiftVector_apply,Matrix.toLin'_apply]
  change (∑ j, G i j * (T (0:ℤ)*infinityEmbedding (v j))) =
    T (N:ℤ)*infinityEmbedding (∑ j, A i j*v j)
  rw [clear,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.map_apply,T_zero,one_mul,map_mul,mul_assoc]
theorem transition_eq_cleared (G : Matrix ι ι (Laurent k)) (N : ℕ) (A : Matrix ι ι (Polynomial k))
    (clear : G=(T (R:=k) (N:ℤ)) • A.map (infinityEmbedding (k:=k))) :
    transitionLattice G=((Matrix.toLin' A).range.restrictScalars k).map (shiftVector N) := by
  rw [transitionLattice,←range_shiftVector 0]
  ext v
  constructor
  · rintro ⟨w,⟨p,rfl⟩,rfl⟩
    exact ⟨Matrix.toLin' A p,⟨p,rfl⟩,(action_commutes G N A clear p).symm⟩
  · rintro ⟨w,⟨p,rfl⟩,rfl⟩
    exact ⟨shiftVector 0 p,⟨p,rfl⟩,action_commutes G N A clear p⟩
private def relative_quotient (G : Matrix ι ι (Laurent k)) (N : ℕ) (A : Matrix ι ι (Polynomial k))
    (clear : G=(T (R:=k) (N:ℤ)) • A.map (infinityEmbedding (k:=k))) :
    ((ι→(Polynomial k)) ⧸ (Matrix.toLin' A).range) ≃ₗ[k]
      ((upperLattice k ι N) ⧸ (transitionLattice G).comap (upperLattice k ι N).subtype) := by
  let B := upperLattice k ι N
  let D := (transitionLattice G).comap B.subtype
  let R := (Matrix.toLin' A).range.restrictScalars k
  change ((ι→(Polynomial k)) ⧸ R) ≃ₗ[k] (B ⧸ D)
  let e : (ι→(Polynomial k)) ≃ₗ[k] B := upperEquiv N
  refine Submodule.Quotient.equiv R D e ?_
  ext v
  change (∃ p∈R,e p=v) ↔ (v:ι→Laurent k)∈transitionLattice G
  rw [transition_eq_cleared G N A clear]
  change (∃ p∈R,e p=v) ↔ ∃ p∈R,shiftVector N p=(v:ι→Laurent k)
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact ⟨p,hp,rfl⟩
  · rintro ⟨p,hp,eq⟩
    exact ⟨p,hp,Subtype.ext eq⟩
theorem euler_index (G : Matrix ι ι (Laurent k)) (unit : IsUnit G) :
    FiniteDimensional k (H0 G) ∧ FiniteDimensional k (H1 G) ∧
    ∃ d : ℤ,G.det.degree=(d:WithBot ℤ) ∧
      (finrank k (H0 G):ℤ)-(finrank k (H1 G):ℤ)=(Fintype.card ι:ℤ)+d := by
  obtain ⟨N,A,clear⟩ := clear_transition G
  obtain ⟨an,d,d_eq,d_value⟩ := transition_degree G unit N A clear
  obtain ⟨finiteQ,degQ⟩ := polynomial_cokernel A an
  obtain ⟨finiteI,degI⟩ := finite_inter_upper (k:=k) (ι:=ι) N
  let B := upperLattice k ι N
  let C := transitionLattice G
  let F := finiteLattice k ι
  let equiv := relative_quotient G N A clear
  let : FiniteDimensional k (B ⧸ C.comap B.subtype) :=
    FiniteDimensional.of_surjective equiv.toLinearMap equiv.surjective
  have inc : C≤B := by
    intro v hv
    change v∈transitionLattice G at hv
    rw [transition_eq_cleared G N A clear] at hv
    obtain ⟨p,_,rfl⟩ := hv
    exact (upperEquiv N p).property
  have relativeDim : finrank k (B ⧸ C.comap B.subtype)=A.det.natDegree := equiv.finrank_eq.symm.trans degQ
  obtain ⟨finite0,finite1,eq⟩ := compare_lattices F C B inc (finite_sup_upper N)
  refine ⟨finite0,finite1,d,d_eq,?_⟩
  rw [relativeDim,degI] at eq
  change finrank k (H0 G)+A.det.natDegree=finrank k (H1 G)+Fintype.card ι*(N+1) at eq
  rw [Nat.mul_add,Nat.mul_one] at eq
  have eqZ := congrArg (fun n : ℕ=>(n:ℤ)) eq
  push_cast at eqZ
  omega
end
end Lower6960.LineEuler
end Merged_R6960LineEuler
section Merged_R6960LineEulerNormalization
set_option maxHeartbeats 5200000
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.LineEuler
noncomputable section
open Polynomial LaurentPolynomial Module
open scoped Polynomial BigOperators Matrix
variable {k : Type*} [Field k]
def chartEmbedding (infinity : Bool) : (Polynomial k) →ₐ[k] Laurent k :=
  if infinity then infinityEmbedding else Polynomial.toLaurentAlg
theorem chartLocalization (s : Bool) :
    let : Algebra (Polynomial k) (Laurent k) := (chartEmbedding (k:=k) s).toRingHom.toAlgebra
    IsLocalization.Away (Polynomial.X : (Polynomial k)) (Laurent k) := by
  let : Algebra (Polynomial k) (Laurent k) := (chartEmbedding (k:=k) s).toRingHom.toAlgebra
  have inj : Function.Injective (chartEmbedding (k:=k) s) := by
    cases s
    · exact Polynomial.toLaurent_injective
    · exact infinityEmbedding_injective
  apply IsLocalization.Away.mk (Polynomial.X : (Polynomial k))
  · change IsUnit (chartEmbedding s (Polynomial.X : (Polynomial k)))
    have eq : chartEmbedding s (Polynomial.X : (Polynomial k))=T (if s then -1 else 1) := by
      cases s <;> simp [chartEmbedding,Polynomial.toLaurent_X]
    rw [eq]
    exact isUnit_T _
  · intro z
    cases s with
    | false =>
      obtain ⟨n,p,hp⟩ := LaurentPolynomial.exists_T_pow z
      refine ⟨n,p,?_⟩
      change z*(chartEmbedding false (Polynomial.X : (Polynomial k)))^n=chartEmbedding false p
      rw [←map_pow]
      change z*(Polynomial.X^n : (Polynomial k)).toLaurent=p.toLaurent
      simpa only [Polynomial.toLaurent_X_pow] using hp.symm
    | true =>
      obtain ⟨n,p,hp⟩ := LaurentPolynomial.exists_T_pow (invert z)
      refine ⟨n,p,?_⟩
      change z*(chartEmbedding true (Polynomial.X : (Polynomial k)))^n=chartEmbedding true p
      rw [←map_pow]
      change z*invert (Polynomial.X^n : (Polynomial k)).toLaurent=invert p.toLaurent
      have e := congrArg (invert (R:=k)) hp
      rw [map_mul,involutive_invert z,invert_T] at e
      simpa only [Polynomial.toLaurent_X_pow,invert_T] using e.symm
  · intro x y eq
    exact ⟨0,by rw [inj eq]⟩
variable {E : Type*} [Field E] [Algebra (Laurent k) E]
abbrev chartOrder (s : Bool) :=
  @integralClosure (Polynomial k) E _ _ ((algebraMap (Laurent k) E).comp (chartEmbedding s).toRingHom).toAlgebra
abbrev torusOrder := integralClosure (Laurent k) E
def chartOrderMap (s : Bool) : chartOrder (k:=k) (E:=E) s →+* torusOrder (k:=k) (E:=E) := by
  let : Algebra (Polynomial k) (Laurent k) := (chartEmbedding (k:=k) s).toRingHom.toAlgebra
  let : Algebra (Polynomial k) E := ((algebraMap (Laurent k) E).comp (chartEmbedding s).toRingHom).toAlgebra
  let : IsScalarTower (Polynomial k) (Laurent k) E :=
    IsScalarTower.of_algebraMap_eq (R:=(Polynomial k)) (S:=Laurent k) (A:=E) fun _=>rfl
  exact Subring.inclusion (show (chartOrder (k:=k) (E:=E) s).toSubring≤(torusOrder (k:=k) (E:=E)).toSubring
    from fun _ hi=>IsIntegral.tower_top (show IsIntegral (Polynomial k) _ from hi))
@[simp] theorem chartOrderMap_val (s : Bool) (x : chartOrder (k:=k) (E:=E) s) :
    (chartOrderMap s x:E)=(x:E) := rfl
variable {ι : Type*}
private def localBasisData (s : Bool) (b : Basis ι (Polynomial k) (chartOrder (k:=k) (E:=E) s)) :
    {B : Basis ι (Laurent k) (torusOrder (k:=k) (E:=E)) //
      (∀ i,B i=chartOrderMap s (b i)) ∧
      ∀ x i,B.repr (chartOrderMap s x) i=chartEmbedding s (b.repr x i)} := by
  let : Algebra (Polynomial k) (Laurent k) := (chartEmbedding (k:=k) s).toRingHom.toAlgebra
  let : Algebra (Polynomial k) E := ((algebraMap (Laurent k) E).comp (chartEmbedding s).toRingHom).toAlgebra
  let : IsScalarTower (Polynomial k) (Laurent k) E :=
    IsScalarTower.of_algebraMap_eq (R:=(Polynomial k)) (S:=Laurent k) (A:=E) fun _=>rfl
  let A := chartOrder (k:=k) (E:=E) s
  let S := torusOrder (k:=k) (E:=E)
  let : Algebra (Polynomial k) S := ((algebraMap (Laurent k) S).comp (chartEmbedding s).toRingHom).toAlgebra
  let : Algebra A S := (chartOrderMap (k:=k) (E:=E) s).toAlgebra
  let : IsScalarTower (Polynomial k) (Laurent k) S :=
    IsScalarTower.of_algebraMap_eq (R:=(Polynomial k)) (S:=Laurent k) (A:=S) fun _=>rfl
  let : IsScalarTower A S E := IsScalarTower.of_algebraMap_eq (R:=A) (S:=S) (A:=E) fun _=>rfl
  let : IsScalarTower (Polynomial k) A S :=
    IsScalarTower.of_algebraMap_eq (R:=(Polynomial k)) (S:=A) (A:=S) fun _=>rfl
  let : IsScalarTower (Polynomial k) S E :=
    IsScalarTower.of_algebraMap_eq (R:=(Polynomial k)) (S:=S) (A:=E) fun _=>rfl
  let : IsLocalization.Away (Polynomial.X : (Polynomial k)) (Laurent k) := chartLocalization (k:=k) s
  have ux : IsUnit (algebraMap (Polynomial k) E (Polynomial.X : (Polynomial k))) := by
    change IsUnit (algebraMap (Laurent k) E (chartEmbedding s (Polynomial.X : (Polynomial k))))
    have mapX : chartEmbedding s (Polynomial.X : (Polynomial k))=T (if s then -1 else 1) := by
      cases s <;> simp [chartEmbedding,Polynomial.toLaurent_X]
    rw [mapX]
    exact (isUnit_T _).map _
  let : IsLocalization.Away (algebraMap (Polynomial k) E (Polynomial.X : (Polynomial k))) E :=
    IsLocalization.away_of_isUnit_of_bijective E ux Function.bijective_id
  let : IsLocalization.Away (algebraMap (Polynomial k) A (Polynomial.X : (Polynomial k))) S :=
    IsLocalization.Away.integralClosure (S:=E) (Rf:=Laurent k) (Sf:=E) (Polynomial.X : (Polynomial k))
  let powers := Submonoid.powers (Polynomial.X : (Polynomial k))
  refine ⟨b.localizationLocalization (Laurent k) powers S,?_,?_⟩
  · intro i
    exact b.localizationLocalization_apply (Laurent k) powers S i
  · intro x i
    exact b.localizationLocalization_repr_algebraMap (Laurent k) powers S x i
def localBasis (s : Bool) (b : Basis ι (Polynomial k) (chartOrder (k:=k) (E:=E) s)) :
    Basis ι (Laurent k) (torusOrder (k:=k) (E:=E)) := (localBasisData s b).1
@[simp] theorem localBasis_apply (s : Bool) (b : Basis ι (Polynomial k) (chartOrder (k:=k) (E:=E) s)) (i : ι) :
    localBasis s b i=chartOrderMap s (b i) := (localBasisData s b).2.1 i
@[simp] theorem localBasis_repr (s : Bool) (b : Basis ι (Polynomial k) (chartOrder (k:=k) (E:=E) s))
    (x : chartOrder (k:=k) (E:=E) s) (i : ι) :
    (localBasis s b).repr (chartOrderMap s x) i=chartEmbedding s (b.repr x i) := (localBasisData s b).2.2 x i
variable [Fintype ι] [DecidableEq ι]
def normalizedTransition (bf : Basis ι (Polynomial k) (chartOrder (k:=k) (E:=E) false))
    (bi : Basis ι (Polynomial k) (chartOrder (k:=k) (E:=E) true)) : Matrix ι ι (Laurent k) :=
  LinearMap.toMatrix' (((localBasis true bi).equivFun.symm.trans (localBasis false bf).equivFun).toLinearMap)
theorem normalizedTransition_unit (bf : Basis ι (Polynomial k) (chartOrder (k:=k) (E:=E) false))
    (bi : Basis ι (Polynomial k) (chartOrder (k:=k) (E:=E) true)) : IsUnit (normalizedTransition bf bi) := by
  let e := (localBasis true bi).equivFun.symm.trans (localBasis false bf).equivFun
  apply isUnit_iff_exists_inv.mpr
  refine ⟨LinearMap.toMatrix' e.symm.toLinearMap,?_⟩
  apply Matrix.toLin'.injective
  rw [normalizedTransition,Matrix.toLin'_mul,Matrix.toLin'_toMatrix',Matrix.toLin'_toMatrix',Matrix.toLin'_one]
  exact e.comp_symm
theorem normalizedTransition_mulVec (bf : Basis ι (Polynomial k) (chartOrder (k:=k) (E:=E) false))
    (bi : Basis ι (Polynomial k) (chartOrder (k:=k) (E:=E) true)) (v : ι→Laurent k) :
    normalizedTransition bf bi *ᵥ v=(localBasis false bf).equivFun ((localBasis true bi).equivFun.symm v) := by
  rw [←Matrix.toLin'_apply,normalizedTransition,Matrix.toLin'_toMatrix']
  rfl
def chartMatrix {s : Bool} (b : Basis ι (Polynomial k) (chartOrder (k:=k) (E:=E) s))
    (u : ι→chartOrder (k:=k) (E:=E) s) : Matrix ι ι (Polynomial k) := fun i j=>b.repr (u j) i
theorem normalized_join (bf : Basis ι (Polynomial k) (chartOrder (k:=k) (E:=E) false))
    (bi : Basis ι (Polynomial k) (chartOrder (k:=k) (E:=E) true))
    (x : ι→chartOrder (k:=k) (E:=E) false) (y : ι→chartOrder (k:=k) (E:=E) true) (width : ι→ℕ)
    (agree : ∀ j,(x j:E)=algebraMap (Laurent k) E (T (width j:ℤ))*(y j:E)) :
    (chartMatrix bf x).map (Polynomial.toLaurent (R:=k)) = normalizedTransition bf bi *
      (chartMatrix bi y).map (infinityEmbedding (k:=k)) * Matrix.diagonal (fun j=>T (width j:ℤ)) := by
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_diagonal]
  change chartEmbedding false (bf.repr (x j) i) =
    ((normalizedTransition bf bi) *ᵥ (fun u=>chartEmbedding true (bi.repr (y j) u))) i * T (width j:ℤ)
  have coord : (fun u=>chartEmbedding true (bi.repr (y j) u)) =
      (localBasis true bi).equivFun (chartOrderMap true (y j)) := by
    funext u
    rw [Basis.equivFun_apply,localBasis_repr]
  rw [coord,normalizedTransition_mulVec,LinearEquiv.symm_apply_apply]
  have tor : chartOrderMap false (x j)=T (R:=k) (width j:ℤ) • chartOrderMap true (y j) := by
    apply Subtype.ext
    rw [chartOrderMap_val,Subalgebra.coe_smul,chartOrderMap_val,Algebra.smul_def]
    exact agree j
  calc
    _ = (localBasis false bf).equivFun (chartOrderMap false (x j)) i := by
      rw [Basis.equivFun_apply,localBasis_repr]
    _ = _ := by
      rw [tor,(localBasis false bf).equivFun.map_smul]
      change T (width j:ℤ)*(localBasis false bf).equivFun (chartOrderMap true (y j)) i=_
      exact mul_comm _ _
theorem normalized_euler (bf : Basis ι (Polynomial k) (chartOrder (k:=k) (E:=E) false))
    (bi : Basis ι (Polynomial k) (chartOrder (k:=k) (E:=E) true)) :
    FiniteDimensional k (H0 (normalizedTransition bf bi)) ∧
    FiniteDimensional k (H1 (normalizedTransition bf bi)) ∧
    ∃ d : ℤ,(normalizedTransition bf bi).det.degree=(d:WithBot ℤ) ∧
      (finrank k (H0 (normalizedTransition bf bi)):ℤ)-(finrank k (H1 (normalizedTransition bf bi)):ℤ)=
        (Fintype.card ι:ℤ)+d :=
  euler_index _ (normalizedTransition_unit bf bi)
end
end Lower6960.LineEuler
end Merged_R6960LineEulerNormalization
section Merged_R6960LineEulerFree
set_option maxRecDepth 18000
set_option maxHeartbeats 4700000
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.LineEuler
noncomputable section
open Polynomial LaurentPolynomial Module
open scoped Polynomial BigOperators Matrix
open Lower6960.LineEuler (chartLocalization)
variable {k ι M U V : Type*} [Field k]
  [AddCommGroup M] [Module (Laurent k) M]
  [AddCommGroup U] [Module (Polynomial k) U] [AddCommGroup V] [Module (Polynomial k) V]
abbrev ChartMap (s : Bool) (U M : Type*) [AddCommGroup U] [Module (Polynomial k) U]
    [AddCommGroup M] [Module (Laurent k) M] :=
  letI : Module (Polynomial k) M := Module.compHom M (chartEmbedding (k:=k) s).toRingHom
  U→ₗ[(Polynomial k)] M
def IsChartLocalization (s : Bool) (f : ChartMap (k:=k) s U M) : Prop :=
  let : Module (Polynomial k) M := Module.compHom M (chartEmbedding (k:=k) s).toRingHom
  IsLocalizedModule (Submonoid.powers (Polynomial.X : (Polynomial k))) f
theorem isChartLocalization_of_clearing (s : Bool) (f : ChartMap (k:=k) s U M)
    (inj : Function.Injective f)
    (clearing : ∀ v : M,∃ (n : ℕ) (u : U), (chartEmbedding s (Polynomial.X : (Polynomial k)))^n • v=f u) :
    IsChartLocalization s f := by
  let : Algebra (Polynomial k) (Laurent k) := (chartEmbedding (k:=k) s).toRingHom.toAlgebra
  let : Module (Polynomial k) M := Module.compHom M (chartEmbedding (k:=k) s).toRingHom
  let powers := Submonoid.powers (Polynomial.X : (Polynomial k))
  let : IsLocalization powers (Laurent k) := Lower6960.LineEuler.chartLocalization (k:=k) s
  change IsLocalizedModule powers f
  constructor
  · intro a
    obtain ⟨u,hu⟩ := IsLocalization.map_units (Laurent k) a
    rw [Module.End.isUnit_iff]
    change Function.Bijective (fun v : M=>chartEmbedding s (a:(Polynomial k)) • v)
    change (u:Laurent k)=chartEmbedding s (a:(Polynomial k)) at hu
    rw [←hu]
    refine ⟨?_,?_⟩
    · intro x y eq
      have inv := congrArg (fun z : M=>(↑u⁻¹:Laurent k) • z) eq
      simpa only [←mul_smul,Units.inv_mul,one_smul] using inv
    · intro v
      refine ⟨(↑u⁻¹:Laurent k) • v,?_⟩
      change (u:Laurent k) • ((↑u⁻¹:Laurent k) • v)=v
      rw [←mul_smul,Units.mul_inv,one_smul]
  · intro v
    obtain ⟨n,u,eq⟩ := clearing v
    exact ⟨⟨u,⟨(Polynomial.X:(Polynomial k))^n,n,rfl⟩⟩,by
      change chartEmbedding s ((Polynomial.X:(Polynomial k))^n) • v=f u
      rw [map_pow,eq]⟩
  · intro x y eq
    exact ⟨1,by rw [inj eq]⟩
private def localFreeData (s : Bool) (b : Basis ι (Polynomial k) U) (f : ChartMap (k:=k) s U M)
    (loc : IsChartLocalization s f) :
    {B : Basis ι (Laurent k) M // (∀ i,B i=f (b i)) ∧
      ∀ u i,B.repr (f u) i=chartEmbedding s (b.repr u i)} := by
  let : Algebra (Polynomial k) (Laurent k) := (chartEmbedding (k:=k) s).toRingHom.toAlgebra
  let : Module (Polynomial k) M := Module.compHom M (chartEmbedding (k:=k) s).toRingHom
  let : IsScalarTower (Polynomial k) (Laurent k) M := ⟨fun p r v=>by
    change (chartEmbedding s p*r) • v=chartEmbedding s p • (r • v)
    exact mul_smul _ _ _⟩
  let : IsLocalization.Away (Polynomial.X : (Polynomial k)) (Laurent k) :=
    Lower6960.LineEuler.chartLocalization (k:=k) s
  let powers := Submonoid.powers (Polynomial.X : (Polynomial k))
  let : IsLocalizedModule powers f := loc
  refine ⟨b.ofIsLocalizedModule (Laurent k) powers f,?_,?_⟩
  · intro i
    exact b.ofIsLocalizedModule_apply (Laurent k) powers f i
  · intro u i
    exact b.ofIsLocalizedModule_repr_apply (Laurent k) powers f u i
def localFreeBasis (s : Bool) (b : Basis ι (Polynomial k) U) (f : ChartMap (k:=k) s U M)
    (loc : IsChartLocalization s f) : Basis ι (Laurent k) M := (localFreeData s b f loc).1
@[simp] theorem localFreeBasis_apply (s : Bool) (b : Basis ι (Polynomial k) U) (f : ChartMap (k:=k) s U M)
    (loc : IsChartLocalization s f) (i : ι) : localFreeBasis s b f loc i=f (b i) :=
  (localFreeData s b f loc).2.1 i
@[simp] theorem localFreeBasis_repr (s : Bool) (b : Basis ι (Polynomial k) U) (f : ChartMap (k:=k) s U M)
    (loc : IsChartLocalization s f) (u : U) (i : ι) :
    (localFreeBasis s b f loc).repr (f u) i=chartEmbedding s (b.repr u i) :=
  (localFreeData s b f loc).2.2 u i
def chartLattice (s : Bool) : Submodule k (ι→Laurent k) :=
  if s then upperLattice k ι 0 else finiteLattice k ι
theorem chartLattice_iff (s : Bool) (v : ι→Laurent k) : v∈chartLattice s ↔
    ∃ q : ι→(Polynomial k),∀ i,chartEmbedding s (q i)=v i := by
  cases s with
  | false => exact mem_finiteLattice v
  | true =>
    change v∈upperLattice k ι 0 ↔ _
    rw [←range_shiftVector 0,LinearMap.mem_range]
    constructor
    · rintro ⟨q,rfl⟩
      exact ⟨q,fun i=>by simp [chartEmbedding]⟩
    · rintro ⟨q,hq⟩
      exact ⟨q,funext fun i=>by simpa [chartEmbedding] using hq i⟩
private theorem coordinate_image [Finite ι] (s : Bool) (b : Basis ι (Polynomial k) U)
    (f : ChartMap (k:=k) s U M) (loc : IsChartLocalization s f) (v : M) :
    (localFreeBasis s b f loc).equivFun v∈chartLattice s ↔ ∃ u : U,f u=v := by
  rw [chartLattice_iff]
  constructor
  · rintro ⟨q,hq⟩
    refine ⟨b.equivFun.symm q,(localFreeBasis s b f loc).equivFun.injective (funext fun i=>?_ )⟩
    rw [Basis.equivFun_apply,localFreeBasis_repr,←Basis.equivFun_apply,LinearEquiv.apply_symm_apply]
    exact hq i
  · rintro ⟨u,rfl⟩
    exact ⟨b.equivFun u,fun i=>by rw [Basis.equivFun_apply,Basis.equivFun_apply,localFreeBasis_repr]⟩
variable [Fintype ι] [DecidableEq ι]
section Both
variable (bf : Basis ι (Polynomial k) U) (bi : Basis ι (Polynomial k) V)
    (ff : ChartMap (k:=k) false U M) (fi : ChartMap (k:=k) true V M)
    (lf : IsChartLocalization false ff) (li : IsChartLocalization true fi)
def freeTransition : Matrix ι ι (Laurent k) :=
  LinearMap.toMatrix' (((localFreeBasis true bi fi li).equivFun.symm.trans
    (localFreeBasis false bf ff lf).equivFun).toLinearMap)
theorem freeTransition_mulVec (v : ι→Laurent k) :
    freeTransition bf bi ff fi lf li *ᵥ v =
      (localFreeBasis false bf ff lf).equivFun ((localFreeBasis true bi fi li).equivFun.symm v) := by
  rw [←Matrix.toLin'_apply,freeTransition,Matrix.toLin'_toMatrix']
  rfl
theorem freeTransition_unit : IsUnit (freeTransition bf bi ff fi lf li) := by
  let e := (localFreeBasis true bi fi li).equivFun.symm.trans (localFreeBasis false bf ff lf).equivFun
  apply isUnit_iff_exists_inv.mpr
  refine ⟨LinearMap.toMatrix' e.symm.toLinearMap,?_⟩
  apply Matrix.toLin'.injective
  rw [freeTransition,Matrix.toLin'_mul,Matrix.toLin'_toMatrix',Matrix.toLin'_toMatrix',Matrix.toLin'_one]
  exact e.comp_symm
omit [DecidableEq ι] in
theorem free_finite_iff (v : M) :
    (localFreeBasis false bf ff lf).equivFun v∈finiteLattice k ι ↔ ∃ u : U,ff u=v :=
  coordinate_image false bf ff lf v
theorem free_infinity_iff (v : M) :
    (localFreeBasis false bf ff lf).equivFun v∈transitionLattice (freeTransition bf bi ff fi lf li) ↔
      ∃ w : V,fi w=v := by
  have i : (localFreeBasis true bi fi li).equivFun v∈upperLattice k ι 0 ↔ ∃ w : V,fi w=v :=
    coordinate_image true bi fi li v
  constructor
  · rintro ⟨w,hw,eq⟩
    apply i.mp
    change (freeTransition bf bi ff fi lf li)*ᵥw=(localFreeBasis false bf ff lf).equivFun v at eq
    rw [freeTransition_mulVec] at eq
    have v_eq := (localFreeBasis false bf ff lf).equivFun.injective eq
    have w_eq : w=(localFreeBasis true bi fi li).equivFun v := by
      rw [←v_eq,LinearEquiv.apply_symm_apply]
    exact w_eq ▸ hw
  · intro vi
    refine ⟨_,i.mpr vi,?_⟩
    change (freeTransition bf bi ff fi lf li)*ᵥ((localFreeBasis true bi fi li).equivFun v)=_
    rw [freeTransition_mulVec,LinearEquiv.symm_apply_apply]
theorem free_global_iff (v : M) :
    (localFreeBasis false bf ff lf).equivFun v ∈
      finiteLattice k ι⊓transitionLattice (freeTransition bf bi ff fi lf li) ↔
    (∃ u : U,ff u=v) ∧ (∃ w : V,fi w=v) :=
  and_congr (free_finite_iff bf ff lf v) (free_infinity_iff bf bi ff fi lf li v)
theorem free_boundary_iff (v : M) :
    (localFreeBasis false bf ff lf).equivFun v ∈
      finiteLattice k ι⊔transitionLattice (freeTransition bf bi ff fi lf li) ↔
    ∃ (u : U) (w : V),ff u+fi w=v := by
  let e := (localFreeBasis false bf ff lf).equivFun
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨x,hx,y,hy,eq⟩
    have ex : e (e.symm x)∈finiteLattice k ι := by rwa [LinearEquiv.apply_symm_apply]
    have ey : e (e.symm y)∈transitionLattice (freeTransition bf bi ff fi lf li) := by
      rwa [LinearEquiv.apply_symm_apply]
    obtain ⟨u,eu⟩ := (free_finite_iff bf ff lf (e.symm x)).mp ex
    obtain ⟨w,ew⟩ := (free_infinity_iff bf bi ff fi lf li (e.symm y)).mp ey
    refine ⟨u,w,e.injective ?_⟩
    rw [map_add,eu,ew,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
    exact eq
  · rintro ⟨u,w,rfl⟩
    exact ⟨e (ff u),(free_finite_iff bf ff lf _).mpr ⟨u,rfl⟩,e (fi w),
      (free_infinity_iff bf bi ff fi lf li _).mpr ⟨w,rfl⟩,(e.map_add _ _).symm⟩
end Both
end
end Lower6960.LineEuler
end Merged_R6960LineEulerFree
end ZMerged_R6960LineEulerFree
end
end GroupLegacyPart107

section GroupLegacyPart108
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option maxRecDepth 17000
set_option maxHeartbeats 4700000
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.CollisionTame
noncomputable section
open Matrix
open scoped Matrix BigOperators Pointwise
section Gram
variable {A M ι : Type*} [CommRing A] [AddCommMonoid M] [Module A M] [Fintype ι] [DecidableEq ι]
def tupleGram (tr : LinearMap.BilinForm A M) (u : ι→M) : Matrix ι ι A :=
  fun i j=>tr (u i) (u j)
def gramIdeal (tr : LinearMap.BilinForm A M) : Ideal A :=
  Ideal.span (Set.range (fun u : ι→M=>(tupleGram tr u).det))
theorem gramIdeal_mem (tr : LinearMap.BilinForm A M) (u : ι→M) :
    (tupleGram tr u).det∈gramIdeal (ι:=ι) tr := Ideal.subset_span ⟨u,rfl⟩
omit [Fintype ι] [DecidableEq ι] in
theorem tupleGram_smul (tr : LinearMap.BilinForm A M) (u : ι→M) (g : A) :
    tupleGram tr (fun i=>g • u i)=g^2 • tupleGram tr u := by
  apply Matrix.ext
  intro i j
  change tr (g • u i) (g • u j)=g^2*tr (u i) (u j)
  rw [tr.map_smul,LinearMap.smul_apply,(tr (u i)).map_smul]
  simp only [smul_eq_mul]
  ring
omit [DecidableEq ι] in
theorem tupleGram_change (tr : LinearMap.BilinForm A M) (u : ι→M) (T : Matrix ι ι A) :
    tupleGram tr (fun j=>∑ i,T i j • u i)=T.transpose*tupleGram tr u*T := by
  rw [mul_assoc]
  apply Matrix.ext
  intro i j
  simp only [tupleGram,Matrix.mul_apply,Matrix.transpose_apply,map_sum,LinearMap.sum_apply,
    LinearMap.map_smul,LinearMap.smul_apply,smul_eq_mul]
  simp only [Finset.mul_sum,mul_comm (T _ j)]
  exact Finset.sum_comm
theorem gramIdeal_clear (tr : LinearMap.BilinForm A M) (u : ι→M) (g : A)
    (clear : ∀ x : M,∃ t : ι→A,∑ i,t i • u i=g • x) :
    ∀ a∈gramIdeal (ι:=ι) tr, (tupleGram tr u).det∣g^(2*Fintype.card ι)*a := by
  let I := Ideal.span ({(tupleGram tr u).det} : Set A)
  have witnesses : gramIdeal (ι:=ι) tr ≤ Submodule.comap (LinearMap.mul A A (g^(2*Fintype.card ι))) I := by
    apply Ideal.span_le.mpr
    rintro _ ⟨v,rfl⟩
    change g^(2*Fintype.card ι)*(tupleGram tr v).det∈I
    choose t ht using fun j=>clear (v j)
    let T : Matrix ι ι A := fun i j=>t j i
    have eq : tupleGram tr (fun j=>g • v j)=T.transpose*tupleGram tr u*T := by
      rw [←tupleGram_change tr u T]
      exact congrArg (tupleGram tr) (funext fun i=>(ht i).symm)
    rw [tupleGram_smul] at eq
    have det := congrArg Matrix.det eq
    rw [Matrix.det_smul,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,←pow_mul] at det
    change g^(2*Fintype.card ι)*(tupleGram tr v).det∈Ideal.span {(tupleGram tr u).det}
    rw [det,Ideal.mem_span_singleton]
    exact ⟨T.det^2,by ring⟩
  intro a ha
  exact Ideal.mem_span_singleton.mp (witnesses ha)
theorem gramIdeal_basis (tr : LinearMap.BilinForm A M) (b : Module.Basis ι A M) :
    gramIdeal (ι:=ι) tr=Ideal.span {(tupleGram tr b).det} := by
  apply le_antisymm
  · intro a ha
    apply Ideal.mem_span_singleton.mpr
    have h := gramIdeal_clear tr b 1 (fun x=>⟨b.equivFun x,by
      rw [one_smul]
      exact (b.equivFun_symm_apply (b.equivFun x)).symm.trans (b.equivFun.symm_apply_apply x)⟩) a ha
    simpa only [one_pow,one_mul] using h
  · exact (Ideal.span_singleton_le_iff_mem _).mpr (gramIdeal_mem tr b)
end Gram
section Principal
variable {A : Type*} [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A] [IsNoetherianRing A]
omit [IsDomain A] in
theorem principal_of_clears (I : Ideal A)
    (patch : ∀ (P : Ideal A),P.IsMaximal→∃ (g d : A) (n : ℕ),g∉P ∧ d∈I ∧
      ∀ a∈I,d∣g^n*a) : I.IsPrincipal := by
  classical
  let : NormalizedGCDMonoid A := Classical.arbitrary _
  obtain ⟨G,hG⟩ := IsNoetherian.noetherian I
  let δ := G.gcd id
  have divides : I≤Ideal.span {δ} := by
    rw [←hG]
    apply Ideal.span_le.mpr
    exact fun _ h=>Ideal.mem_span_singleton.mpr (Finset.gcd_dvd h)
  have δmem : δ∈I := by
    by_contra notmem
    let J : Ideal A := Submodule.comap (LinearMap.mul A A δ) I
    have proper : J≠⊤ := by
      intro all
      have h : (1:A)∈J := all.symm ▸ Submodule.mem_top
      change δ*1∈I at h
      exact notmem (by simpa only [mul_one] using h)
    obtain ⟨P,hP,JP⟩ := Ideal.exists_le_maximal J proper
    obtain ⟨g,d,n,gn,dI,h⟩ := patch P hP
    have each : d∣G.gcd (fun r=>g^n*r) := Finset.dvd_gcd_iff.mpr fun a ha=>
      h a (hG ▸ Ideal.subset_span ha)
    have δdiv : d∣g^n*δ := each.trans (Finset.gcd_mul_left' (s:=G) (f:=id) (g^n)).dvd
    have inside : g^n∈J := by
      change δ*g^n∈I
      rw [mul_comm]
      obtain ⟨c,hc⟩ := δdiv
      rw [hc]
      exact I.mul_mem_right c dI
    exact gn (hP.isPrime.mem_of_pow_mem _ (JP inside))
  exact ⟨δ,le_antisymm divides ((Ideal.span_singleton_le_iff_mem _).mpr δmem)⟩
end Principal
end
end Lower6960.CollisionTame
end

section
section Merged_R6960CollisionTameFrames
set_option maxRecDepth 17000
set_option maxHeartbeats 4700000
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.CollisionTame
noncomputable section
open Module Submodule
open scoped Polynomial Pointwise BigOperators
section Lifts
variable {A K M N ι : Type*} [CommRing A] [IsDomain A] [WfDvdMonoid A]
  [CommRing K] [Nontrivial K] [AddCommGroup M] [Module A M] [Module.Finite A M]
  [Module.IsTorsionFree A M] [AddCommGroup N] [Module K N] [Fintype ι] [DecidableEq ι]
omit [DecidableEq ι] in
theorem lift_fibre_frame (a : A) (an : a≠0) (j : A→+*K) (jon : Function.Surjective j)
    (jker : ∀ u,j u=0 ↔ a∣u) (red : M→+N) (redon : Function.Surjective red)
    (redker : ∀ x,red x=0 ↔ ∃ y,x=a • y)
    (redsmul : ∀ r x,red (r • x)=j r • red x) (b : Basis ι K N) :
    ∃ (u : ι→M) (g : A) (f : (ι→A)→ₗ[A]M),
      (∀ i,red (u i)=b i) ∧ (∀ t,f t=∑ i,t i • u i) ∧
      Function.Injective f ∧ j g=1 ∧ ∀ x : M,∃ t,f t=g • x := by
  classical
  choose u hu using fun i=>redon (b i)
  let B := Pi.basisFun A ι
  let f := B.constr A u
  have sum (t : ι→A) : f t=∑ i,t i • u i := by
    rw [show f=B.constr A u from rfl,Basis.constr_apply_fintype]
    rfl
  have reduce (t : ι→A) : red (f t)=∑ i,j (t i) • b i := by
    rw [sum,map_sum]
    exact Finset.sum_congr rfl fun i _=>by rw [redsmul,hu]
  have aj : j a=0 := (jker a).mpr (dvd_refl a)
  have nonunit : ¬IsUnit a := fun u=>not_isUnit_zero (aj ▸ u.map j)
  have ker (t : ι→A) (ft : f t=0) : ∀ i,a∣t i := by
    have zero := reduce t
    rw [ft,map_zero] at zero
    exact fun i=>(jker _).mp (Fintype.linearIndependent_iff.mp b.linearIndependent _ zero.symm i)
  have inj : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro t ft
    have divisibility (n : ℕ) : ∃ v : ι→A, t=a^n • v ∧ f v=0 := by
      induction n with
      | zero => exact ⟨t,by simp,ft⟩
      | succ n ih =>
        obtain ⟨v,tv,fv⟩ := ih
        choose w hw using ker v fv
        have eq : v=a • w := funext hw
        have fw : f w=0 := by
          rw [eq,f.map_smul] at fv
          exact (smul_eq_zero_iff_right an).mp fv
        exact ⟨w,by rw [tv,eq,smul_smul,pow_succ],fw⟩
    funext i
    by_contra ni
    obtain ⟨n,nf⟩ := FiniteMultiplicity.of_not_isUnit nonunit ni
    obtain ⟨v,tv,_⟩ := divisibility (n+1)
    exact nf ⟨v i,congrFun tv i⟩
  have generates : (⊤ : Submodule A M)≤f.range⊔Ideal.span {a} • (⊤ : Submodule A M) := by
    intro x _
    choose c hc using fun i=>jon (b.equivFun (red x) i)
    have rep := b.equivFun.symm_apply_apply (red x)
    rw [Basis.equivFun_symm_apply] at rep
    have eq : red (f c)=red x := by
      rw [reduce]
      exact (Finset.sum_congr rfl fun i _=>by rw [hc]).trans rep
    obtain ⟨y,hy⟩ := (redker (x-f c)).mp (by rw [map_sub,eq,sub_self])
    refine Submodule.mem_sup.mpr ⟨f c,⟨c,rfl⟩,a • y,?_,?_⟩
    · rw [Submodule.ideal_span_singleton_smul]
      exact Submodule.smul_mem_pointwise_smul y a ⊤ Submodule.mem_top
    · rw [←hy]; abel
  have fg : (⊤ : Submodule A M).FG := Module.finite_def.mp inferInstance
  obtain ⟨g,gone,clear⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup fg le_rfl generates
  have eg : j g=1 := by
    have zero := (jker (g-1)).mpr (Ideal.mem_span_singleton.mp gone)
    rwa [map_sub,map_one,sub_eq_zero] at zero
  refine ⟨u,g,f,hu,sum,inj,eg,?_⟩
  intro x
  exact clear (Submodule.smul_mem_pointwise_smul x g ⊤ Submodule.mem_top)
end Lifts
section Localization
variable {A R M P ι : Type*} [CommRing A] [CommRing R] [Algebra A R]
  [AddCommMonoid M] [Module A M] [AddCommMonoid P] [Module A P] [Module R P]
  [IsScalarTower A R P] [Fintype ι] [DecidableEq ι]
theorem localized_fibre_frame (S : Submonoid A) [IsLocalization S R]
    (j : M→ₗ[A]P) [IsLocalizedModule S j] (jinj : Function.Injective j)
    (f : (ι→A)→ₗ[A]M) (finj : Function.Injective f) (g : S)
    (clear : ∀ x : M,∃ t,f t=(g:A) • x) :
    ∃ b : Basis ι R P,∀ i,b i=j (f (Pi.single i 1)) := by
  let h := j.comp f
  let : IsLocalizedModule S h := {
    map_units := IsLocalizedModule.map_units j
    surj := fun y=>by
      obtain ⟨⟨x,s⟩,hy⟩ := IsLocalizedModule.surj S j y
      obtain ⟨t,ht⟩ := clear x
      refine ⟨⟨t,g*s⟩,?_⟩
      change ((g:A)*(s:A)) • y=j (f t)
      rw [mul_smul,ht,map_smul]
      exact congrArg ((g:A) • ·) hy
    exists_of_eq := fun eq=>⟨1,congrArg (fun x : ι→A=>(1:A) • x) (finj (jinj eq))⟩ }
  let b := (Pi.basisFun A ι).ofIsLocalizedModule R S h
  refine ⟨b,fun i=>?_⟩
  rw [show b=(Pi.basisFun A ι).ofIsLocalizedModule R S h from rfl,
    Basis.ofIsLocalizedModule_apply,Pi.basisFun_apply]
  rfl
end Localization
section Actual
open Lower6960.NormalizedFiber (specialize)
open Polynomial NormalizedFiber
variable {k E : Type} [Field k] [Field E] [Algebra (Plane k) E]
  [Algebra (FractionRing (Plane k)) E] [IsScalarTower (Plane k) (FractionRing (Plane k)) E]
  [FiniteDimensional (FractionRing (Plane k)) E] [Algebra.IsSeparable (FractionRing (Plane k)) E]
theorem scalar_fibre_frame (z : k) :
    let : Module (Polynomial k) (Fiber E z) := Module.compHom (Fiber E z) (baseMap E z)
    ∃ (n : ℕ) (b : Basis (Fin n) (Polynomial k) (Fiber E z)) (u : Fin n→Order k E) (g : Plane k)
      (f : (Fin n→Plane k) →ₗ[Plane k] Order k E),
      (∀ i,quotientMap E z (u i)=b i) ∧ (∀ t,f t=∑ i,t i • u i) ∧
      Function.Injective f ∧ g.eval (C z)=1 ∧ ∀ x : Order k E,∃ t,f t=g • x := by
  classical
  let : Module (Polynomial k) (Fiber E z) := Module.compHom (Fiber E z) (baseMap E z)
  obtain ⟨fin,free⟩ := NormalizedFiber.finite_free E z
  let b := Module.finBasis (Polynomial k) (Fiber E z)
  let A := Plane k
  let M := Order k E
  let a : A := Polynomial.X-C (C z)
  let j : A→+*(Polynomial k) := evalRingHom (C z)
  have an : a≠0 := X_sub_C_ne_zero _
  have onto : Function.Surjective j := fun q=>⟨C q,eval_C⟩
  have jker (p : A) : j p=0 ↔ a∣p := by
    exact dvd_iff_isRoot.symm
  have redon := quotientMap_surjective E z
  have redker (x : M) : quotientMap E z x=0 ↔ ∃ y,x=a • y := by
    change (Ideal.Quotient.mk (sliceIdeal E z) x=0) ↔ _
    rw [Ideal.Quotient.eq_zero_iff_mem]
    change x∈Ideal.span {algebraMap A M a} ↔ _
    rw [Ideal.mem_span_singleton]
    simp only [dvd_def,Algebra.smul_def]
  have sc (r : A) (x : M) : quotientMap E z (r • x)=j r • quotientMap E z x := by
    rw [Algebra.smul_def,map_mul]
    change quotientMap E z (algebraMap A M r)*quotientMap E z x=baseMap E z (r.eval (C z))*quotientMap E z x
    exact congrArg (·*quotientMap E z x) (Lower6960.NormalizedFiber.specialize E z r)
  let : Module.Finite A M :=
    IsIntegralClosure.finite A (FractionRing A) E M
  have inj : Function.Injective (algebraMap A E) := by
    rw [IsScalarTower.algebraMap_eq A (FractionRing A) E]
    exact (algebraMap (FractionRing A) E).injective.comp (IsFractionRing.injective A (FractionRing A))
  let : Module.IsTorsionFree A E := by
    apply Module.IsTorsionFree.of_smul_eq_zero
    intro r x eq
    rw [Algebra.smul_def,mul_eq_zero] at eq
    exact eq.imp (fun hr=>inj (hr.trans (map_zero _).symm)) id
  let : Module.IsTorsionFree A M := inferInstanceAs (Module.IsTorsionFree (Plane k) (Order k E))
  obtain ⟨u,g,f,h1,h2,h3,h4,h5⟩ := lift_fibre_frame (M:=M) (N:=Fiber E z) a an j onto jker (quotientMap E z).toAddMonoidHom
    redon redker sc b
  exact ⟨_,b,u,g,f,h1,h2,h3,h4,h5⟩
theorem scalar_fibre_frames (z : k) :
    let A := Plane k
    let F := FractionRing A
    let ι := Fin (finrank F E)
    let : Module (Polynomial k) (Fiber E z) := Module.compHom (Fiber E z) (baseMap E z)
    ∃ (b : Basis ι (Polynomial k) (Fiber E z)) (bf : Basis ι F E)
      (u : ι→Order k E) (g : A),
      (∀ i,quotientMap E z (u i)=b i) ∧ (∀ i,bf i=(u i:E)) ∧
      g.eval (C z)=1 ∧ ∀ x : Order k E,∃ t : ι→A,(∑ i,t i • u i)=g • x := by
  classical
  let : Module (Polynomial k) (Fiber E z) := Module.compHom (Fiber E z) (baseMap E z)
  obtain ⟨n,b,u,g,f,red,sum,inj,one,clear⟩ := scalar_fibre_frame (E:=E) z
  let A := Plane k
  let F := FractionRing A
  let B := Order k E
  let S := nonZeroDivisors A
  let : IsLocalization (Algebra.algebraMapSubmonoid B S) E :=
    IsIntegralClosure.isLocalization A F E B
  let j : B→ₗ[A]E := (IsScalarTower.toAlgHom A B E).toLinearMap
  let : IsLocalizedModule S j := inferInstanceAs
    (IsLocalizedModule S (IsScalarTower.toAlgHom A B E).toLinearMap)
  have gn : g≠0 := by
    intro zero
    rw [zero,eval_zero] at one
    exact zero_ne_one one
  obtain ⟨bf,hbf⟩ := localized_fibre_frame (A:=A) (R:=F) (M:=B) (P:=E) (ι:=Fin n) S j
    Subtype.val_injective f inj ⟨g,mem_nonZeroDivisors_iff_ne_zero.mpr gn⟩ clear
  have n_eq : n=finrank F E := (Fintype.card_fin n).symm.trans (finrank_eq_card_basis bf).symm
  change n=finrank (FractionRing (Plane k)) E at n_eq
  subst n
  refine ⟨b,bf,u,g,red,?_,one,fun x=>?_⟩
  · intro i
    have single : f (Pi.single i 1)=u i := by
      rw [sum,Finset.sum_eq_single i]
      · simp
      · intro l _ neq
        simp [Ne.symm neq]
        exact zero_smul (Plane k) (u l)
      · simp
    rw [hbf,single]
    rfl
  · obtain ⟨t,h⟩ := clear x
    exact ⟨t,(sum t).symm.trans h⟩
theorem scalar_fibre_ranked_lifts (z : k) :
    ∃ (u : Fin (finrank (FractionRing (Plane k)) E)→Order k E) (g : Plane k),
      g.eval (C z)=1 ∧ ∀ x : Order k E,∃ t : Fin (finrank (FractionRing (Plane k)) E)→Plane k,
        (∑ i,t i • u i)=g • x := by
  obtain ⟨_,_,u,g,_,_,one,clear⟩ := scalar_fibre_frames (E:=E) z
  exact ⟨u,g,one,clear⟩
end Actual
end
end Lower6960.CollisionTame
end Merged_R6960CollisionTameFrames
section Merged_R6960CollisionTamePlaneDiscriminant
set_option maxRecDepth 17000
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.CollisionTame
noncomputable section
open Polynomial Module Matrix
open scoped Polynomial Matrix BigOperators
section FieldTrace
variable {A E : Type*} [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [IsNoetherianRing A]
  [Field E] [Algebra A E]
variable (F : Type*) [Field F] [Algebra A F] [IsFractionRing A F]
  [Algebra F E] [IsScalarTower A F E] [FiniteDimensional F E] [Algebra.IsSeparable F E]
omit [IsIntegrallyClosed A] [IsNoetherianRing A] in
theorem integralClosure_torsionFree (F : Type*) [Field F] [Algebra A F] [IsFractionRing A F]
  [Algebra F E] [IsScalarTower A F E] : Module.IsTorsionFree A (integralClosure A E) := by
  have inj : Function.Injective (algebraMap A E) := by
    rw [IsScalarTower.algebraMap_eq A F E]
    exact (algebraMap F E).injective.comp (IsFractionRing.injective A F)
  let : Module.IsTorsionFree A E := by
    apply Module.IsTorsionFree.of_smul_eq_zero
    intro a x eq
    rw [Algebra.smul_def,mul_eq_zero] at eq
    exact eq.imp (fun h=>inj (h.trans (map_zero _).symm)) id
  infer_instance
def integralTraceForm (F : Type*) [Field F] [Algebra A F] [IsFractionRing A F]
  [Algebra F E] [IsScalarTower A F E] [FiniteDimensional F E] [Algebra.IsSeparable F E] : LinearMap.BilinForm A (integralClosure A E) := by
  let B := integralClosure A E
  let : IsIntegrallyClosed B := integralClosure.isIntegrallyClosedOfFiniteExtension F
  let : Module.IsTorsionFree A B := integralClosure_torsionFree (E:=E) F
  let : Module.Finite A B := IsIntegralClosure.finite A F E B
  exact LinearMap.compr₂ (Algebra.lmul A B).toLinearMap (Algebra.intTrace A B)
theorem integralTraceForm_map (x y : integralClosure A E) :
    algebraMap A F (integralTraceForm (A:=A) (E:=E) F x y)=Algebra.trace F E ((x:E)*(y:E)) := by
  let B := integralClosure A E
  let : IsIntegrallyClosed B := integralClosure.isIntegrallyClosedOfFiniteExtension F
  let : Module.IsTorsionFree A B := integralClosure_torsionFree (E:=E) F
  let : Module.Finite A B := IsIntegralClosure.finite A F E B
  change algebraMap A F (Algebra.intTrace A B (x*y))=Algebra.trace F E ((x:E)*(y:E))
  exact Algebra.algebraMap_intTrace (K:=F) (L:=E) (x*y)
def normalizationDiscriminant (F : Type*) [Field F] [Algebra A F] [IsFractionRing A F]
  [Algebra F E] [IsScalarTower A F E] [FiniteDimensional F E] [Algebra.IsSeparable F E] : Ideal A :=
  gramIdeal (ι:=Fin (finrank F E)) (integralTraceForm (A:=A) (E:=E) F)
theorem normalizationDiscriminant_basis
    (b : Basis (Fin (finrank F E)) A (integralClosure A E)) :
    normalizationDiscriminant (A:=A) (E:=E) F=Ideal.span {(Algebra.traceMatrix A b).det} := by
  let B := integralClosure A E
  let : IsIntegrallyClosed B := integralClosure.isIntegrallyClosedOfFiniteExtension F
  let : Module.IsTorsionFree A B := integralClosure_torsionFree (E:=E) F
  let : Module.Finite A B := IsIntegralClosure.finite A F E B
  let : Module.Free A B := Module.Free.of_basis b
  have matrix : tupleGram (integralTraceForm (A:=A) (E:=E) F) b=Algebra.traceMatrix A b := by
    apply Matrix.ext
    intro i j
    change Algebra.intTrace A B (b i*b j)=Algebra.trace A B (b i*b j)
    rw [Algebra.intTrace_eq_trace]
  change gramIdeal (ι:=Fin (finrank F E)) (integralTraceForm (A:=A) (E:=E) F)=_
  rw [gramIdeal_basis _ b,matrix]
theorem normalizationDiscriminant_ne_bot : normalizationDiscriminant (A:=A) (E:=E) F≠⊥ := by
  classical
  obtain ⟨I,b,h⟩ := FiniteDimensional.exists_is_basis_integral A F E
  let e : I ≃ Fin (finrank F E) := Fintype.equivFinOfCardEq (finrank_eq_card_basis b).symm
  let be := b.reindex e
  let u (i : Fin (finrank F E)): integralClosure A E := ⟨be i,by
    change IsIntegral A (be i)
    simpa only [be,Basis.reindex_apply] using h (e.symm i)⟩
  have map_eq : (tupleGram (integralTraceForm (A:=A) (E:=E) F) u).map (algebraMap A F)=
      (Algebra.traceForm F E).toMatrix be := by
    apply Matrix.ext
    intro i j
    change algebraMap A F (integralTraceForm (A:=A) (E:=E) F (u i) (u j))=(Algebra.traceForm F E).toMatrix be i j
    rw [integralTraceForm_map,LinearMap.BilinForm.toMatrix_apply,Algebra.traceForm_apply]
  have right : ((Algebra.traceForm F E).toMatrix be).det≠0 :=
    det_traceForm_ne_zero be
  intro bot
  have mem := gramIdeal_mem (integralTraceForm (A:=A) (E:=E) F) u
  change (tupleGram (integralTraceForm (A:=A) (E:=E) F) u).det∈normalizationDiscriminant (A:=A) (E:=E) F at mem
  rw [bot,Ideal.mem_bot] at mem
  apply right
  have dm : ((tupleGram (integralTraceForm (A:=A) (E:=E) F) u).map (algebraMap A F)).det =
      algebraMap A F (tupleGram (integralTraceForm (A:=A) (E:=E) F) u).det :=
    ((algebraMap A F).map_det (tupleGram (integralTraceForm (A:=A) (E:=E) F) u)).symm
  rw [←map_eq,dm,mem,map_zero]
end FieldTrace
section Plane
open NormalizedFiber
variable {k E : Type} [Field k] [IsAlgClosed k] [Field E] [Algebra (Plane k) E]
  [Algebra (FractionRing (Plane k)) E] [IsScalarTower (Plane k) (FractionRing (Plane k)) E]
  [FiniteDimensional (FractionRing (Plane k)) E] [Algebra.IsSeparable (FractionRing (Plane k)) E]
theorem maximal_contains_scalar (P : Ideal (Plane k)) (hp : P.IsMaximal) :
    ∃ z : k, (Polynomial.X-C (C z) : Plane k)∈P := by
  let e := Bivariate.equivMvPolynomial k
  let Q := P.map e.toRingHom
  have hQ : Q.IsMaximal := hp.map_bijective _ e.bijective
  obtain ⟨x,hx⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal k hQ
  refine ⟨x 1,?_⟩
  have inside : e (Polynomial.X-C (C (x 1)))∈Q := by
    rw [hx,MvPolynomial.mem_vanishingIdeal_singleton_iff]
    simp [e,Bivariate.equivMvPolynomial_X,Bivariate.equivMvPolynomial_C_C]
  change (Polynomial.X-C (C (x 1)) : Plane k)∈Q.comap e.toRingHom at inside
  rwa [show Q.comap e.toRingHom=P from Ideal.comap_map_of_bijective _ e.bijective] at inside
private theorem plane_form_principal (tr : LinearMap.BilinForm (Plane k) (Order k E)) :
    (gramIdeal (A:=Plane k) (M:=Order k E) (ι:=Fin (finrank (FractionRing (Plane k)) E)) tr).IsPrincipal := by
  let A := Plane k
  let n := finrank (FractionRing A) E
  refine principal_of_clears (gramIdeal (ι:=Fin n) tr) fun P hp=>?_
  obtain ⟨z,cut⟩ := maximal_contains_scalar P hp
  obtain ⟨u,g,one,clears⟩ := scalar_fibre_ranked_lifts (E:=E) z
  have gn : g∉P := by
    intro inside
    have dvd : (Polynomial.X-C (C z))∣g-1 := dvd_iff_isRoot.mpr (by
      rw [IsRoot,eval_sub,one,eval_one,sub_self])
    obtain ⟨r,hr⟩ := dvd
    have diff : g-1∈P := hr.symm ▸ P.mul_mem_right r cut
    have uno : (1:A)∈P := by simpa only [sub_sub_cancel] using P.sub_mem inside diff
    apply hp.ne_top
    rw [Ideal.eq_top_iff_one]
    exact uno
  have patch : ∀ a∈gramIdeal (ι:=Fin n) tr, (tupleGram tr u).det∣g^(2*Fintype.card (Fin n))*a :=
    gramIdeal_clear tr u g clears
  exact ⟨g,(tupleGram tr u).det,2*Fintype.card (Fin n),gn,gramIdeal_mem tr u,patch⟩
theorem plane_discriminant_principal :
    (normalizationDiscriminant (A:=Plane k) (E:=E) (FractionRing (Plane k))).IsPrincipal :=
  plane_form_principal (integralTraceForm (A:=Plane k) (E:=E) (FractionRing (Plane k)))
end Plane
end
end Lower6960.CollisionTame
end Merged_R6960CollisionTamePlaneDiscriminant
end
end GroupLegacyPart108

section GroupLegacyPart109
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
section Merged_R6960CollisionTameDiscriminantLocalization
set_option maxRecDepth 18000
set_option maxHeartbeats 5100000
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.CollisionTame
noncomputable section
open Module Matrix
open scoped Matrix BigOperators
variable {A R F E : Type*} [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [IsNoetherianRing A]
  [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [IsNoetherianRing R]
  [Field F] [Field E] [Algebra A R] [Algebra A F] [Algebra A E] [Algebra R F] [Algebra R E] [Algebra F E]
  [IsScalarTower A R F] [IsScalarTower A R E] [IsScalarTower A F E] [IsScalarTower R F E]
  [IsFractionRing A F] [IsFractionRing R F] [FiniteDimensional F E] [Algebra.IsSeparable F E]
def integralsIncl : integralClosure A E→+*integralClosure R E :=
  Subring.inclusion (show (integralClosure A E).toSubring≤(integralClosure R E).toSubring
    from fun _ h=>(show IsIntegral A _ from h).tower_top)
theorem gram_map {ι : Type*} (u : ι→integralClosure A E) :
    (tupleGram (integralTraceForm (A:=A) (E:=E) F) u).map (algebraMap A R) =
      tupleGram (integralTraceForm (A:=R) (E:=E) F) (fun i=>integralsIncl (R:=R) (u i)) := by
  apply Matrix.ext
  intro i j
  apply IsFractionRing.injective R F
  change algebraMap R F (algebraMap A R (integralTraceForm (A:=A) (E:=E) F (u i) (u j)))=
    algebraMap R F (integralTraceForm (A:=R) (E:=E) F (integralsIncl (u i)) (integralsIncl (u j)))
  rw [←IsScalarTower.algebraMap_apply,integralTraceForm_map,integralTraceForm_map]
  rfl
theorem normalizationDiscriminant_map (S : Submonoid A) [IsLocalization S R] :
    (normalizationDiscriminant (A:=A) (E:=E) F).map (algebraMap A R)=
      normalizationDiscriminant (A:=R) (E:=E) F := by
  let e := finrank F E
  let trA := integralTraceForm (A:=A) (E:=E) F
  let trR := integralTraceForm (A:=R) (E:=E) F
  let iR := (normalizationDiscriminant (A:=A) (E:=E) F).map (algebraMap A R)
  let j := algebraMap A R
  apply le_antisymm
  · apply (Ideal.map_le_iff_le_comap).mpr
    apply Ideal.span_le.mpr
    rintro _ ⟨u,rfl⟩
    change j (tupleGram trA u).det∈gramIdeal (ι:=Fin e) trR
    have det : j (tupleGram trA u).det=(tupleGram trR (fun i=>integralsIncl (u i))).det :=
      (RingHom.map_det j _).trans (congrArg Matrix.det (gram_map u))
    rw [det]
    exact gramIdeal_mem trR _
  · change gramIdeal (ι:=Fin e) trR ≤ iR
    apply Ideal.span_le.mpr
    rintro _ ⟨v,rfl⟩
    classical
    choose a ha using fun i : Fin e=>IsIntegral.exists_multiple_integral_of_isLocalization S (v i:E) (v i).property
    let s : S := ∏ i,a i
    have clear (i : Fin e) : IsIntegral A ((s:A) • (v i:E)) := by
      obtain ⟨t,ht⟩ : a i∣s := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
      have es : (s:A)=(t:A)*(a i:A) := by rw [ht]; exact mul_comm _ _
      rw [es,mul_smul]
      exact (ha i).smul (t:A)
    let u (i : Fin e) : integralClosure A E := ⟨_,clear i⟩
    have scale (i : Fin e) : integralsIncl (u i)=j (s:A) • v i := by
      apply Subtype.ext
      change (s:A) • (v i:E)=_
      rw [Subalgebra.coe_smul,←IsScalarTower.algebraMap_smul R]
    have mapped : (tupleGram trA u).map j=(j (s:A))^2 • tupleGram trR v := by
      rw [gram_map,show (fun i=>integralsIncl (u i))=(fun i=>j (s:A) • v i) from funext scale,
        tupleGram_smul]
    have det : j (tupleGram trA u).det=(j (s:A))^(2*e)*(tupleGram trR v).det := by
      rw [show j (tupleGram trA u).det=((tupleGram trA u).map j).det from RingHom.map_det j _,
        mapped,det_smul,←pow_mul,Fintype.card_fin]
    have mem : j (tupleGram trA u).det∈iR := Ideal.mem_map_of_mem j (gramIdeal_mem trA u)
    rw [det] at mem
    exact (Ideal.unit_mul_mem_iff_mem iR ((IsLocalization.map_units R s).pow (2*e))).mp mem
end
end Lower6960.CollisionTame
end Merged_R6960CollisionTameDiscriminantLocalization
section Merged_R6960CollisionTameBranchFrame
set_option maxRecDepth 18000
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.CollisionTame
noncomputable section
open Ideal IsLocalRing Module Polynomial Matrix NormalizedFiber
open scoped Polynomial Matrix BigOperators
open Lower6960.CollisionTame (gram_map integralsIncl)
open Lower6960.CollisionTame (integralClosure_torsionFree)
variable {k E : Type} [Field k] [Field E] [Algebra (Plane k) E]
  [Algebra (FractionRing (Plane k)) E] [IsScalarTower (Plane k) (FractionRing (Plane k)) E]
  [FiniteDimensional (FractionRing (Plane k)) E] [Algebra.IsSeparable (FractionRing (Plane k)) E]
theorem branch_frame_trace_order {n : ℕ}
    (P : Ideal (Plane k)) [P.IsPrime] (q : Plane k) (pir : Irreducible q)
    (span : P=Ideal.span {q}) (p : ℕ) [CharP k p] (small : finrank (FractionRing (Plane k)) E<p)
    (u : Fin n→Order k E) (f : (Fin n→Plane k)→ₗ[Plane k]Order k E)
    (sum : ∀ t,f t=∑ i,t i • u i) (inj : Function.Injective f)
    (g : Plane k) (outside : g∉P) (clear : ∀ x : Order k E,∃ t,f t=g • x) :
    let T := tupleGram (integralTraceForm (A:=Plane k) (E:=E) (FractionRing (Plane k))) u
    emultiplicity q T.det=((n-((T.map (Ideal.Quotient.mk P)).map (branchResidue P)).rank : ℕ):ℕ∞) := by
  classical
  let A := Plane k
  let F := FractionRing A
  let D := Localization.AtPrime P
  let : IsDiscreteValuationRing D := principal_prime_dvr P q pir.ne_zero span
  let : Algebra D F := (branchFractionHom (F:=F) P).toAlgebra
  let : IsFractionRing D F := branchFraction_isFractionRing (F:=F) P
  let : IsScalarTower A D F := IsScalarTower.of_algebraMap_eq (R:=A) (S:=D) (A:=F) fun r=>
    (branchFractionHom_apply (F:=F) P r).symm
  let : Algebra D E := ((algebraMap F E).comp (branchFractionHom (F:=F) P)).toAlgebra
  let : IsScalarTower D F E := IsScalarTower.of_algebraMap_eq (R:=D) (S:=F) (A:=E) fun _=>rfl
  let : IsScalarTower A D E := IsScalarTower.of_algebraMap_eq (R:=A) (S:=D) (A:=E) fun r=>by
    change algebraMap A E r=algebraMap F E (branchFractionHom P (algebraMap A D r))
    rw [branchFractionHom_apply,IsScalarTower.algebraMap_apply A F E]
  let C := integralClosure D E
  let : CommRing C := @Subalgebra.toCommRing D E _ _ (inferInstance : Algebra D E) C
  let B := Order k E
  let incl : B→+*C := Lower6960.CollisionTame.integralsIncl
  let : Algebra B C := incl.toAlgebra
  let : Algebra A C := C.algebra'
  let : IsScalarTower A D C := IsScalarTower.of_algebraMap_eq (R:=A) (S:=D) (A:=C) fun r=>by
    apply Subtype.ext
    exact IsScalarTower.algebraMap_apply A D E r
  let : IsScalarTower A B C := IsScalarTower.of_algebraMap_eq (R:=A) (S:=B) (A:=C) fun a=>by
    apply Subtype.ext
    change algebraMap A E a=(incl (algebraMap A B a):E)
    rfl
  let : IsScalarTower B C E := IsScalarTower.of_algebraMap_eq (R:=B) (S:=C) (A:=E) fun _=>rfl
  let M := P.primeCompl
  let : IsLocalization (Algebra.algebraMapSubmonoid E M) E := by
    apply IsLocalization.of_le_isUnit
    rintro _ ⟨a,ha,rfl⟩
    have nz : a≠0 := fun eq=>(Ideal.mem_primeCompl_iff.mp ha) (eq.symm ▸ P.zero_mem)
    have ainj : Function.Injective (algebraMap A E) := by
      rw [IsScalarTower.algebraMap_eq A F E]
      exact (algebraMap F E).injective.comp (IsFractionRing.injective A F)
    exact IsUnit.mk0 _ ((map_ne_zero_iff _ ainj).mpr nz)
  let : IsLocalization (Algebra.algebraMapSubmonoid B M) C :=
    IsLocalization.integralClosure (S:=E) (Rf:=D) (Sf:=E) M
  let j := (IsScalarTower.toAlgHom A B C).toLinearMap
  let : IsLocalizedModule M j := inferInstanceAs (IsLocalizedModule M (IsScalarTower.toAlgHom A B C).toLinearMap)
  have jinj : Function.Injective j := fun x y eq=>Subtype.ext (congrArg (fun t : C=>(t:E)) eq)
  obtain ⟨b,basis⟩ := localized_fibre_frame (A:=A) (R:=D) (M:=B) (P:=C) M j jinj f inj
    ⟨g,Ideal.mem_primeCompl_iff.mpr outside⟩ clear
  have repr (i : Fin n) : b i=incl (u i) := by
    rw [basis]
    have l : f (Pi.single i 1)=u i := by
      rw [sum,Finset.sum_eq_single i]
      · simp
      · intro j _ ji
        simp [Ne.symm ji]
        exact zero_smul A (u j)
      · simp
    rw [l]
    rfl
  let : Module.Free D C := Module.Free.of_basis b
  let : Module.Finite D C := Module.Finite.of_basis b
  let : Module.IsTorsionFree D C := Lower6960.CollisionTame.integralClosure_torsionFree (A:=D) (E:=E) F
  let : IsIntegrallyClosed C := integralClosure.isIntegrallyClosedOfFiniteExtension F
  let tr := integralTraceForm (A:=A) (E:=E) F
  let T := tupleGram tr u
  have localMatrix : T.map (algebraMap A D)=Algebra.traceMatrix D b := by
    calc
      _ = tupleGram (integralTraceForm (A:=D) (E:=E) F) (fun i=>incl (u i)) :=
        Lower6960.CollisionTame.gram_map (A:=A) (R:=D) (F:=F) (E:=E) u
      _ = _ := by
        rw [show (fun i=>incl (u i))=(b:Fin n→C) from funext fun i=>(repr i).symm]
        apply Matrix.ext
        intro i j
        change Algebra.intTrace D C (b i*b j)=Algebra.trace D C (b i*b j)
        rw [Algebra.intTrace_eq_trace]
  let charMap : k→+*ResidueField D := (residue D).comp ((algebraMap A D).comp (Polynomial.C.comp Polynomial.C))
  let : CharP (ResidueField D) p := charP_of_injective_ringHom charMap.injective p
  have h := trace_order_from_local_matrix P q pir span p small b T localMatrix
  simpa only [Fintype.card_fin] using h
end
end Lower6960.CollisionTame
end Merged_R6960CollisionTameBranchFrame
end

section
set_option maxRecDepth 18000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.CollisionTame
noncomputable section
open Polynomial Module NormalizedFiber
open scoped Polynomial Matrix BigOperators
open Lower6960.NormalizedFiber (specialize)
variable {k E : Type} [Field k] [Field E] [Algebra (Plane k) E]
  [Algebra (FractionRing (Plane k)) E] [IsScalarTower (Plane k) (FractionRing (Plane k)) E]
  [FiniteDimensional (FractionRing (Plane k)) E] [Algebra.IsSeparable (FractionRing (Plane k)) E]
local instance fibreRing (z : k) : CommRing (Fiber E z) :=
  @Ideal.Quotient.commRing (↥(Order k E)) ((Order k E).toCommRing) (sliceIdeal E z)
local instance fibreAlgebra (z : k) : Algebra (Polynomial k) (Fiber E z) :=
  @RingHom.toAlgebra (Polynomial k) (Fiber E z) _ (fibreRing (E:=E) z).toCommSemiring (baseMap E z)
private abbrev FieldDegree (k E : Type) [Field k] [Field E] [Algebra (FractionRing (Plane k)) E] :=
  Fin (finrank (FractionRing (Plane k)) E)
omit [Algebra (FractionRing (Plane k)) E] [IsScalarTower (Plane k) (FractionRing (Plane k)) E]
  [FiniteDimensional (FractionRing (Plane k)) E] [Algebra.IsSeparable (FractionRing (Plane k)) E] in
private theorem quotient_smul (z : k) (a : Plane k) (x : Order k E) :
    quotientMap E z (a • x)=a.eval (C z) • quotientMap E z x := by
  rw [Algebra.smul_def,map_mul,Algebra.smul_def]
  change quotientMap E z (algebraMap (Plane k) (Order k E) a)*quotientMap E z x=
    baseMap E z (a.eval (C z))*quotientMap E z x
  exact congrArg (· * quotientMap E z x) (Lower6960.NormalizedFiber.specialize E z a)
theorem trace_reduces_on_fibre (z : k) (b : Basis (FieldDegree k E) (Polynomial k) (Fiber E z))
    (bf : Basis (FieldDegree k E) (FractionRing (Plane k)) E)
    (u : FieldDegree k E→Order k E) (g : Plane k)
    (red : ∀ i,quotientMap E z (u i)=b i) (gen : ∀ i,bf i=(u i:E))
    (one : g.eval (C z)=1)
    (patch : ∀ w : Order k E,∃ t : FieldDegree k E→Plane k,(∑ i,t i • u i)=g • w)
    (x : Order k E) :
    (integralTraceForm (A:=Plane k) (E:=E) (FractionRing (Plane k)) x 1).eval (C z)=
      Algebra.trace (Polynomial k) (Fiber E z) (quotientMap E z x) := by
  let A := Plane k
  let F := FractionRing A
  let j := algebraMap A F
  let ev := evalRingHom (C z)
  choose c hc using fun i=>patch (x*u i)
  have sumF (i : FieldDegree k E) :
      (∑ l,j (c i l) • bf l)=((g • x:Order k E):E)*bf i := by
    calc
      _ = ((∑ l,c i l • u l : Order k E):E) := by
        rw [show (((∑ l,c i l • u l : Order k E)):E) = ∑ l,((c i l • u l : Order k E):E)
          from (map_sum (Order k E).val _ _)]
        apply Finset.sum_congr rfl
        intro l _
        rw [gen,Subalgebra.coe_smul,IsScalarTower.algebraMap_smul]
      _ = _ := by
        rw [hc,gen]
        change g • ((x:E)*(u i:E))=(g • (x:E))*(u i:E)
        rw [smul_mul_assoc]
  have sumk (i : FieldDegree k E) :
      (∑ l,ev (c i l) • b l)=quotientMap E z x*b i := by
    calc
      _ = quotientMap E z (∑ l,c i l • u l) := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun l _=>by rw [quotient_smul,red]; rfl
      _ = _ := by rw [hc,quotient_smul,one,one_smul,map_mul,red]
  have eq : integralTraceForm (A:=A) (E:=E) F (g • x) 1=∑ i,c i i := by
    apply IsFractionRing.injective A F
    rw [integralTraceForm_map,Subalgebra.coe_one,mul_one,map_sum,Algebra.trace_eq_matrix_trace bf]
    unfold Matrix.trace
    apply Finset.sum_congr rfl
    intro i _
    rw [Matrix.diag_apply,Algebra.leftMulMatrix_eq_repr_mul,←sumF i,bf.repr_sum_self]
  have fromA := congrArg ev eq
  rw [(integralTraceForm (A:=A) (E:=E) F).map_smul,LinearMap.smul_apply,smul_eq_mul,map_mul,map_sum] at fromA
  change g.eval (C z)*(integralTraceForm (A:=A) (E:=E) F x 1).eval (C z)=∑ i,ev (c i i) at fromA
  rw [one,one_mul] at fromA
  rw [fromA,Algebra.trace_eq_matrix_trace b]
  unfold Matrix.trace
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.diag_apply,Algebra.leftMulMatrix_eq_repr_mul,←sumk i,b.repr_sum_self]
theorem gram_reduces_on_fibre (z : k) (b : Basis (FieldDegree k E) (Polynomial k) (Fiber E z))
    (bf : Basis (FieldDegree k E) (FractionRing (Plane k)) E)
    (u : FieldDegree k E→Order k E) (g : Plane k)
    (red : ∀ i,quotientMap E z (u i)=b i) (gen : ∀ i,bf i=(u i:E))
    (one : g.eval (C z)=1)
    (patch : ∀ w : Order k E,∃ t : FieldDegree k E→Plane k,(∑ i,t i • u i)=g • w) :
    (tupleGram (integralTraceForm (A:=Plane k) (E:=E) (FractionRing (Plane k))) u).map (evalRingHom (C z))=
      Algebra.traceMatrix (Polynomial k) b := by
  apply Matrix.ext
  intro i j
  have same : integralTraceForm (A:=Plane k) (E:=E) (FractionRing (Plane k)) (u i) (u j)=
      integralTraceForm (A:=Plane k) (E:=E) (FractionRing (Plane k)) (u i*u j) 1 := by
    apply IsFractionRing.injective (Plane k) (FractionRing (Plane k))
    rw [integralTraceForm_map,integralTraceForm_map,Subalgebra.coe_mul,Subalgebra.coe_one,mul_one]
  change (integralTraceForm (A:=Plane k) (E:=E) (FractionRing (Plane k)) (u i) (u j)).eval (C z)=_
  rw [same,trace_reduces_on_fibre z b bf u g red gen one patch,map_mul,red,red,
    Algebra.traceMatrix_apply,Algebra.traceForm_apply]
theorem fibre_trace_det_associated (δ : Plane k)
    (principal : normalizationDiscriminant (A:=Plane k) (E:=E) (FractionRing (Plane k))=Ideal.span {δ})
    (z : k) :
    ∃ b : Basis (FieldDegree k E) (Polynomial k) (Fiber E z),
      Associated (Algebra.traceMatrix (Polynomial k) b).det (δ.eval (C z)) := by
  obtain ⟨b,bf,u,g,red,gen,one,patch⟩ := scalar_fibre_frames (E:=E) z
  let tr := integralTraceForm (A:=Plane k) (E:=E) (FractionRing (Plane k))
  let n := Fintype.card (FieldDegree k E)
  let D := (tupleGram tr u).det
  let j := evalRingHom (C z)
  have divides : δ∣D := by
    have mem : D∈normalizationDiscriminant (A:=Plane k) (E:=E) (FractionRing (Plane k)) :=
      gramIdeal_mem tr u
    rw [principal,Ideal.mem_span_singleton] at mem
    exact mem
  have δmem : δ∈normalizationDiscriminant (A:=Plane k) (E:=E) (FractionRing (Plane k)) := by
    rw [principal]; exact Ideal.subset_span (Set.mem_singleton δ)
  have clear : D∣g^(2*n)*δ := gramIdeal_clear tr u g patch δ δmem
  have rev : j D∣j δ := by
    have d := map_dvd j clear
    rw [map_mul,map_pow,show j g=1 from one,one_pow,one_mul] at d
    exact d
  have eq := congrArg Matrix.det (gram_reduces_on_fibre z b bf u g red gen one patch)
  have det : j D=(Algebra.traceMatrix (Polynomial k) b).det := (RingHom.map_det j _).trans eq
  exact ⟨b,det ▸ (dvd_dvd_iff_associated.mp ⟨rev,map_dvd j divides⟩)⟩
end
end Lower6960.CollisionTame
end

section
set_option maxRecDepth 18000
set_option maxHeartbeats 5200000
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.CollisionTame
noncomputable section
open Polynomial Matrix LaurentPolynomial LineEuler Module
open scoped Polynomial Matrix BigOperators
variable {k E ι : Type*} [Field k] [Field E] [Algebra (Laurent k) E]
  [Fintype ι] [DecidableEq ι]
theorem trace_matrix_on_torus (s : Bool) (b : Basis ι (Polynomial k) (chartOrder (k:=k) (E:=E) s)) :
    (Algebra.traceMatrix (Polynomial k) b).map (chartEmbedding s (k:=k))=
      Algebra.traceMatrix (Laurent k) (localBasis s b) := by
  have tr (x : chartOrder (k:=k) (E:=E) s) : chartEmbedding s (Algebra.trace (Polynomial k) _ x)=
      Algebra.trace (Laurent k) _ (chartOrderMap s x) := by
    rw [Algebra.trace_eq_matrix_trace b,Algebra.trace_eq_matrix_trace (localBasis s b)]
    unfold Matrix.trace
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    change chartEmbedding s ((Algebra.leftMulMatrix b x) i i)=
      ((Algebra.leftMulMatrix (localBasis s b) (chartOrderMap s x)) i i)
    rw [Algebra.leftMulMatrix_eq_repr_mul,Algebra.leftMulMatrix_eq_repr_mul,
      localBasis_apply,←map_mul,localBasis_repr]
  apply Matrix.ext
  intro i j
  simp only [Matrix.map_apply,Algebra.traceMatrix_apply,Algebra.traceForm_apply,localBasis_apply,←map_mul]
  exact tr (b i*b j)
private theorem transition_expansion
    (bf : Basis ι (Polynomial k) (chartOrder (k:=k) (E:=E) false))
    (bi : Basis ι (Polynomial k) (chartOrder (k:=k) (E:=E) true)) (i : ι) :
    (∑ j,normalizedTransition bf bi j i • localBasis false bf j)=localBasis true bi i := by
  let fin := localBasis false bf
  let inf := localBasis true bi
  have coord : normalizedTransition bf bi *ᵥ Pi.single i (1:Laurent k) = fin.equivFun (inf i) := by
    rw [normalizedTransition_mulVec]
    have s : inf.equivFun (inf i)=Pi.single i 1 := by
      funext j
      rw [Basis.equivFun_apply,Basis.repr_self]
      simp only [Finsupp.single_eq_pi_single]
    rw [←s,LinearEquiv.symm_apply_apply]
  have repr : ∀ j,normalizedTransition bf bi j i=fin.equivFun (inf i) j := by
    rw [Matrix.mulVec_single_one] at coord
    exact fun j=>congrFun coord j
  rw [show (∑ j,normalizedTransition bf bi j i • fin j)=(∑ j,fin.equivFun (inf i) j • fin j)
    from Finset.sum_congr rfl (fun j _=>congrArg (· • fin j) (repr j))]
  exact (fin.equivFun_symm_apply (fin.equivFun (inf i))).symm.trans (fin.equivFun.symm_apply_apply (inf i))
theorem normalized_trace_transition
    (bf : Basis ι (Polynomial k) (chartOrder (k:=k) (E:=E) false))
    (bi : Basis ι (Polynomial k) (chartOrder (k:=k) (E:=E) true)) :
    invert ((Algebra.traceMatrix (Polynomial k) bi).det.toLaurent)=
      (normalizedTransition bf bi).det^2*(Algebra.traceMatrix (Polynomial k) bf).det.toLaurent := by
  let G := normalizedTransition bf bi
  let X := Algebra.traceMatrix (Polynomial k) bf
  let Z := Algebra.traceMatrix (Polynomial k) bi
  let M := (Algebra.traceMatrix (Laurent k) (localBasis false bf))
  let N := (Algebra.traceMatrix (Laurent k) (localBasis true bi))
  have change : N=G.transpose*M*G := by
    let tr := Algebra.traceForm (Laurent k) (torusOrder (k:=k) (E:=E))
    change tupleGram tr (localBasis true bi)=G.transpose*tupleGram tr (localBasis false bf)*G
    rw [←tupleGram_change]
    exact congrArg (tupleGram tr) (funext fun i=>(transition_expansion bf bi i).symm)
  have finDet : M.det=X.det.toLaurent := by
    have h := congrArg Matrix.det (trace_matrix_on_torus false bf)
    have det : (X.map (chartEmbedding false (k:=k))).det=chartEmbedding false X.det :=
      ((chartEmbedding false (k:=k)).toRingHom.map_det X).symm
    exact h.symm.trans det
  have infDet : N.det=infinityEmbedding Z.det := by
    have h := congrArg Matrix.det (trace_matrix_on_torus true bi)
    have det : (Z.map (chartEmbedding true (k:=k))).det=chartEmbedding true Z.det :=
      ((chartEmbedding true (k:=k)).toRingHom.map_det Z).symm
    exact h.symm.trans det
  change infinityEmbedding Z.det=G.det^2*X.det.toLaurent
  rw [←infDet,change,det_mul,det_mul,det_transpose,finDet]
  ring
end
end Lower6960.CollisionTame
end
end GroupLegacyPart109

section GroupLegacyPart110
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
section Merged_R6960CollisionTameOverlapUnit
set_option maxRecDepth 17000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.CollisionTame
noncomputable section
open Polynomial LaurentPolynomial
open scoped Polynomial
section Unit
variable {R : Type*} [CommRing R] [IsDomain R]
theorem laurent_unit_over_domain (f : LaurentPolynomial R) (unit : IsUnit f) :
    ∃ (c : R) (m : ℤ),IsUnit c ∧ f=LaurentPolynomial.C c*T m := by
  obtain ⟨u,rfl⟩ := unit
  obtain ⟨n,a,ea⟩ := LaurentPolynomial.exists_T_pow (u:LaurentPolynomial R)
  obtain ⟨l,b,eb⟩ := LaurentPolynomial.exists_T_pow (↑u⁻¹:LaurentPolynomial R)
  have ab : a*b=(Polynomial.X : (Polynomial R))^(n+l) := by
    apply Polynomial.toLaurent_injective
    rw [map_mul,ea,eb,Polynomial.toLaurent_X_pow,mul_mul_mul_comm,Units.mul_inv,one_mul,←T_add]
    push_cast
    rfl
  obtain ⟨j,_,assoc⟩ := (dvd_prime_pow (Polynomial.prime_X (R:=R)) (n+l)).mp (show a∣_ from ⟨b,ab.symm⟩)
  obtain ⟨v,hv⟩ := assoc.symm
  obtain ⟨c,cu,cv⟩ := Polynomial.isUnit_iff.mp v.isUnit
  have aa : a=(Polynomial.X : (Polynomial R))^j*Polynomial.C c := by rw [cv,hv]
  refine ⟨c,(j:ℤ)-n,cu,?_⟩
  have shifted : (u:LaurentPolynomial R)*T (n:ℤ)=LaurentPolynomial.C c*T (j:ℤ) := by
    rw [←ea,aa,map_mul,Polynomial.toLaurent_X_pow,Polynomial.toLaurent_C,mul_comm]
  calc
    (u:LaurentPolynomial R) = ((u:LaurentPolynomial R)*T (n:ℤ))*T (-(n:ℤ)) := by
      rw [mul_assoc,←T_add,add_neg_cancel,T_zero,mul_one]
    _ = LaurentPolynomial.C c*T ((j:ℤ)-n) := by rw [shifted,mul_assoc,T_sub]
end Unit
section CoefficientMap
variable {R S : Type*} [CommRing R] [CommRing S]
private def unitT (S : Type*) [CommRing S] : (LaurentPolynomial S)ˣ :=
  ⟨T 1,T (-1),by rw [←T_add,show (1:ℤ)+(-1)=0 by decide,T_zero],
    by rw [←T_add,show (-1:ℤ)+1=0 by decide,T_zero]⟩
def laurentCoefficients (f : R→+*S) : LaurentPolynomial R→+*LaurentPolynomial S :=
  LaurentPolynomial.eval₂ (LaurentPolynomial.C.comp f) (unitT S)
@[simp] theorem laurentCoefficients_C (f : R→+*S) (a : R) :
    laurentCoefficients f (LaurentPolynomial.C a)=LaurentPolynomial.C (f a) :=
  LaurentPolynomial.eval₂_C _ _ _
@[simp] theorem laurentCoefficients_T (f : R→+*S) (m : ℤ) :
    laurentCoefficients f (T m)=T m := by
  cases m with
  | ofNat n =>
    change laurentCoefficients f (T (n:ℤ))=T (n:ℤ)
    rw [laurentCoefficients,LaurentPolynomial.eval₂_T_n]
    change (T (1:ℤ):LaurentPolynomial S)^n=T (n:ℤ)
    rw [T_pow,mul_one]
  | negSucc n =>
    change laurentCoefficients f (T (-(↑(n+1):ℤ)))=T (-(↑(n+1):ℤ))
    rw [laurentCoefficients,LaurentPolynomial.eval₂_T_neg_n]
    change (T (-1):LaurentPolynomial S)^(n+1)=T (-(↑(n+1):ℤ))
    rw [T_pow,mul_neg_one]
@[simp] theorem laurentCoefficients_polynomial (f : R→+*S) (p : (Polynomial R)) :
    laurentCoefficients f p.toLaurent=(p.map f).toLaurent := by
  have eq : (laurentCoefficients f).comp Polynomial.toLaurent=
      Polynomial.toLaurent.comp (Polynomial.mapRingHom f) := by
    apply Polynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply,Polynomial.toLaurent_C,Polynomial.coe_mapRingHom,
        Polynomial.map_C,laurentCoefficients_C]
    · simp only [RingHom.comp_apply,Polynomial.toLaurent_X,Polynomial.coe_mapRingHom,
        Polynomial.map_X,laurentCoefficients_T]
  exact RingHom.congr_fun eq p
@[simp] theorem laurentCoefficients_inverse (f : R→+*S) (p : (Polynomial R)) :
    laurentCoefficients f (invert p.toLaurent)=invert ((p.map f).toLaurent) := by
  let v := (invert (R:=S)).toRingEquiv.toRingHom
  let u := (invert (R:=R)).toRingEquiv.toRingHom
  have eq : (laurentCoefficients f).comp (u.comp Polynomial.toLaurent)=
      v.comp (Polynomial.toLaurent.comp (Polynomial.mapRingHom f)) := by
    apply Polynomial.ringHom_ext
    · intro a
      change laurentCoefficients f (invert ((Polynomial.C a).toLaurent))=
        invert (((Polynomial.C a).map f).toLaurent)
      simp only [Polynomial.toLaurent_C,Polynomial.map_C,invert_C,laurentCoefficients_C]
    · change laurentCoefficients f (invert ((Polynomial.X (R:=R)).toLaurent))=
        invert (((Polynomial.X (R:=R)).map f).toLaurent)
      simp only [Polynomial.toLaurent_X,Polynomial.map_X,invert_T,laurentCoefficients_T]
  exact RingHom.congr_fun eq p
end CoefficientMap
section Degree
variable {k K : Type*} [Field k] [Field K]
theorem plane_overlap_unit (δfin δinf : (Polynomial (Polynomial k)))
    (glue : (Ideal.span {δfin.toLaurent} : Ideal (LaurentPolynomial (Polynomial k)))=
      Ideal.span {invert δinf.toLaurent}) :
    ∃ (c : k) (m : ℤ),c≠0 ∧
      δfin.toLaurent=LaurentPolynomial.C (Polynomial.C c)*T m*invert δinf.toLaurent := by
  have assoc : Associated (invert δinf.toLaurent) δfin.toLaurent :=
    Ideal.span_singleton_eq_span_singleton.mp glue.symm
  obtain ⟨u,hu⟩ := assoc
  obtain ⟨a,m,au,eq⟩ := laurent_unit_over_domain (u:LaurentPolynomial (Polynomial k)) u.isUnit
  obtain ⟨c,cu,hc⟩ := Polynomial.isUnit_iff.mp au
  refine ⟨c,m,cu.ne_zero,?_⟩
  rw [←hu,eq,←hc,mul_comm]
private theorem associated_constant {u v : (Polynomial K)} (h : Associated u v) :
    ∃ c : K, c≠0 ∧ u=Polynomial.C c*v := by
  obtain ⟨x,hx⟩ := h.symm
  obtain ⟨c,cu,eq⟩ := Polynomial.isUnit_iff.mp x.isUnit
  exact ⟨c,cu.ne_zero,by rw [←hx,eq,mul_comm]⟩
theorem overlap_transition_exponent (δfin δinf : (Polynomial (Polynomial k))) (c : k) (cn : c≠0) (m : ℤ)
    (glue : δfin.toLaurent=LaurentPolynomial.C (Polynomial.C c)*T m*invert δinf.toLaurent)
    (spec : (Polynomial k)→+*K) (nonzero : δfin.map spec≠0)
    (finDisc infDisc : (Polynomial K)) (hf : Associated finDisc (δfin.map spec))
    (hi : Associated infDisc (δinf.map spec))
    (G : LaurentPolynomial K) (gUnit : IsUnit G)
    (trace : invert infDisc.toLaurent=G^2*finDisc.toLaurent) :
    ∃ d : ℤ,G.degree=(d:WithBot ℤ) ∧ 2*d+m=0 := by
  let fin := (δfin.map spec).toLaurent
  let inf := invert (δinf.map spec).toLaurent
  let scalar := spec (Polynomial.C c)
  have scalar_ne : scalar≠0 := (map_ne_zero_iff _ (spec.comp Polynomial.C).injective).mpr cn
  have h := congrArg (laurentCoefficients spec) glue
  have specialized : fin=LaurentPolynomial.C scalar*T m*inf := by
    simpa only [fin,inf,scalar,map_mul,laurentCoefficients_polynomial,laurentCoefficients_inverse,
      laurentCoefficients_C,laurentCoefficients_T] using h
  have fn : fin≠0 := (map_ne_zero_iff _ Polynomial.toLaurent_injective).mpr nonzero
  have inn : inf≠0 := by
    intro z
    exact fn (by rw [specialized,z,mul_zero])
  obtain ⟨a,an,eqf⟩ := associated_constant hf
  obtain ⟨b,bn,eqi⟩ := associated_constant hi
  have F := congrArg (Polynomial.toLaurent (R:=K)) eqf
  rw [map_mul,Polynomial.toLaurent_C] at F
  change finDisc.toLaurent=LaurentPolynomial.C a*fin at F
  have I := congrArg ((invert (R:=K)).toRingEquiv.toRingHom.comp (Polynomial.toLaurent (R:=K))) eqi
  change invert infDisc.toLaurent=invert ((Polynomial.C b*(δinf.map spec)).toLaurent) at I
  rw [map_mul,Polynomial.toLaurent_C,map_mul,invert_C] at I
  obtain ⟨w,d,wn,mon⟩ := LineEuler.unit_monomial G gUnit
  rw [I,F,specialized,mon] at trace
  have eq : LaurentPolynomial.C b * inf = LaurentPolynomial.C (w^2*a*scalar)*T (d+d+m)*inf := by
    rw [map_mul,map_mul,map_pow,T_add,T_add,pow_two]
    convert trace using 1; ring
  have base := mul_right_cancel₀ inn eq
  have degree := congrArg LaurentPolynomial.degree base
  rw [LaurentPolynomial.degree_C bn,degree_C_mul_T _ _ (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 wn) an) scalar_ne)] at degree
  have z := WithBot.coe_inj.mp degree
  exact ⟨d,by rw [mon,degree_C_mul_T _ _ wn],by omega⟩
end Degree
end
end Lower6960.CollisionTame
end Merged_R6960CollisionTameOverlapUnit
section Merged_R6960CollisionTameOverlapFreeTrace
set_option maxRecDepth 18000
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.CollisionTame
noncomputable section
open Polynomial Matrix Module LineEuler LaurentPolynomial
open scoped Polynomial Matrix BigOperators
variable {k U V M ι : Type*} [Field k] [CommRing U] [CommRing V] [CommRing M]
  [Algebra (Polynomial k) U] [Algebra (Polynomial k) V] [Algebra (Laurent k) M] [Fintype ι] [DecidableEq ι]
theorem free_trace_matrix_on_torus (s : Bool) (b : Basis ι (Polynomial k) U)
    (f : ChartMap (k:=k) s U M) (loc : IsChartLocalization s f)
    (r : U→+*M) (agree : ∀ x,f x=r x) :
    (Algebra.traceMatrix (Polynomial k) b).map (chartEmbedding s (k:=k))=
      Algebra.traceMatrix (Laurent k) (localFreeBasis s b f loc) := by
  let B := localFreeBasis s b f loc
  have tr (x : U) : chartEmbedding s (Algebra.trace (Polynomial k) U x)=Algebra.trace (Laurent k) M (r x) := by
    rw [Algebra.trace_eq_matrix_trace b,Algebra.trace_eq_matrix_trace B]
    unfold Matrix.trace
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    change chartEmbedding s ((Algebra.leftMulMatrix b x) i i)=((Algebra.leftMulMatrix B (r x)) i i)
    rw [Algebra.leftMulMatrix_eq_repr_mul,Algebra.leftMulMatrix_eq_repr_mul,
      show B i=r (b i) from (localFreeBasis_apply s b f loc i).trans (agree _),←map_mul,←agree]
    exact (localFreeBasis_repr s b f loc _ i).symm
  apply Matrix.ext
  intro i j
  simp only [Matrix.map_apply,Algebra.traceMatrix_apply,Algebra.traceForm_apply,localFreeBasis_apply,
    agree,←map_mul]
  exact tr (b i*b j)
section Both
variable (bf : Basis ι (Polynomial k) U) (bi : Basis ι (Polynomial k) V)
  (ff : ChartMap (k:=k) false U M) (fi : ChartMap (k:=k) true V M)
  (lf : IsChartLocalization false ff) (li : IsChartLocalization true fi)
private theorem free_expansion (i : ι) :
    (∑ j,freeTransition bf bi ff fi lf li j i • localFreeBasis false bf ff lf j)=localFreeBasis true bi fi li i := by
  let fin := localFreeBasis false bf ff lf
  let inf := localFreeBasis true bi fi li
  have coord : freeTransition bf bi ff fi lf li *ᵥ Pi.single i (1:Laurent k) = fin.equivFun (inf i) := by
    rw [freeTransition_mulVec]
    have same : inf.equivFun (inf i)=Pi.single i 1 := by
      funext j
      rw [Basis.equivFun_apply,Basis.repr_self]
      simp only [Finsupp.single_eq_pi_single]
    rw [←same,LinearEquiv.symm_apply_apply]
  have repr : ∀ j,freeTransition bf bi ff fi lf li j i=fin.equivFun (inf i) j := by
    rw [Matrix.mulVec_single_one] at coord
    exact fun j=>congrFun coord j
  rw [show (∑ j,freeTransition bf bi ff fi lf li j i • fin j)=(∑ j,fin.equivFun (inf i) j • fin j)
    from Finset.sum_congr rfl (fun j _=>congrArg (· • fin j) (repr j))]
  exact (fin.equivFun_symm_apply (fin.equivFun (inf i))).symm.trans (fin.equivFun.symm_apply_apply (inf i))
theorem free_trace_transition (r0 : U→+*M) (r1 : V→+*M)
    (h0 : ∀ x,ff x=r0 x) (h1 : ∀ x,fi x=r1 x) :
    invert ((Algebra.traceMatrix (Polynomial k) bi).det.toLaurent)=
      (freeTransition bf bi ff fi lf li).det^2*(Algebra.traceMatrix (Polynomial k) bf).det.toLaurent := by
  let G := freeTransition bf bi ff fi lf li
  let tr := Algebra.traceForm (Laurent k) M
  let X := Algebra.traceMatrix (Polynomial k) bf
  let Y := Algebra.traceMatrix (Polynomial k) bi
  let D := Algebra.traceMatrix (Laurent k) (localFreeBasis false bf ff lf)
  let N := Algebra.traceMatrix (Laurent k) (localFreeBasis true bi fi li)
  have change : N=G.transpose*D*G := by
    change tupleGram tr (localFreeBasis true bi fi li)=G.transpose*tupleGram tr (localFreeBasis false bf ff lf)*G
    rw [←tupleGram_change]
    exact congrArg (tupleGram tr) (funext fun i=>(free_expansion bf bi ff fi lf li i).symm)
  have detF : D.det=X.det.toLaurent := by
    have eq := congrArg Matrix.det (free_trace_matrix_on_torus false bf ff lf r0 h0)
    have det : (X.map (chartEmbedding false (k:=k))).det=chartEmbedding false X.det :=
      ((chartEmbedding false (k:=k)).toRingHom.map_det X).symm
    exact eq.symm.trans det
  have detI : N.det=invert Y.det.toLaurent := by
    have eq := congrArg Matrix.det (free_trace_matrix_on_torus true bi fi li r1 h1)
    have det : (Y.map (chartEmbedding true (k:=k))).det=chartEmbedding true Y.det :=
      ((chartEmbedding true (k:=k)).toRingHom.map_det Y).symm
    exact eq.symm.trans det
  change invert Y.det.toLaurent=G.det^2*X.det.toLaurent
  rw [←detI,change,det_mul,det_mul,det_transpose,detF]
  ring
end Both
end
end Lower6960.CollisionTame
end Merged_R6960CollisionTameOverlapFreeTrace
end

section
set_option maxRecDepth 18000
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.CollisionMarked
noncomputable section
open CollisionTame Module Algebra Matrix Polynomial
variable {A B F K E : Type*}
    [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [IsNoetherianRing A]
    [CommRing B] [IsDomain B] [IsIntegrallyClosed B] [IsNoetherianRing B]
    [Field F] [Field K] [Field E]
    [Algebra A F] [IsFractionRing A F] [Algebra B K] [IsFractionRing B K]
    [Algebra A E] [Algebra B E] [Algebra F E] [Algebra K E]
    [IsScalarTower A F E] [IsScalarTower B K E]
    [FiniteDimensional F E] [FiniteDimensional K E]
    [Algebra.IsSeparable F E] [Algebra.IsSeparable K E]
theorem discriminant_transport (e:A≃+*B) (f:F≃+*K)
    (base : ∀ a,algebraMap B K (e a)=f (algebraMap A F a))
    (root : ∀ x,algebraMap K E (f x)=algebraMap F E x) :
    (normalizationDiscriminant (A:=A) (E:=E) F).map e.toRingHom =
      normalizationDiscriminant (A:=B) (E:=E) K := by
  classical
  have hbase (a:A) : algebraMap B E (e a)=algebraMap A E a := by
    rw [IsScalarTower.algebraMap_apply B K E,base,root,←IsScalarTower.algebraMap_apply]
  have int (x:E) : IsIntegral A x↔IsIntegral B x := by
    constructor
    · rintro ⟨p,pm,hp⟩
      refine ⟨p.map e.toRingHom,pm.map _,?_⟩
      rw [eval₂_map,show (algebraMap B E).comp e.toRingHom=algebraMap A E from RingHom.ext hbase]
      exact hp
    · rintro ⟨p,pm,hp⟩
      have back (b:B) : algebraMap A E (e.symm b)=algebraMap B E b := by rw [←hbase,e.apply_symm_apply]
      refine ⟨p.map e.symm.toRingHom,pm.map _,?_⟩
      rw [eval₂_map,show (algebraMap A E).comp e.symm.toRingHom=algebraMap B E from RingHom.ext back]
      exact hp
  let Q : integralClosure A E≃integralClosure B E := {
    toFun := fun a=>⟨a,(int _).mp a.property⟩
    invFun := fun b=>⟨b,(int _).mpr b.property⟩
    left_inv := fun _=>rfl
    right_inv := fun _=>rfl }
  let b := Module.finBasis F E
  let c := b.mapCoeffs f (fun a x=>by simp only [Algebra.smul_def,root])
  have eq : finrank K E=finrank F E :=
    (finrank_eq_card_basis c).trans (Fintype.card_fin _)
  have tr (x:E) : f (Algebra.trace F E x)=Algebra.trace K E x := by
    have same : (algebraMap K E).comp f.toRingHom=
      (RingEquiv.refl E).toRingHom.comp (algebraMap F E) := RingHom.ext root
    have h := Algebra.trace_eq_of_equiv_equiv f (RingEquiv.refl E) same x
    exact (congrArg f h).trans (f.apply_symm_apply _)
  let u := integralTraceForm (A:=A) (E:=E) F
  let v := integralTraceForm (A:=B) (E:=E) K
  have fm (a b:integralClosure A E) : e (u a b)=v (Q a) (Q b) := by
    apply IsFractionRing.injective B K
    rw [base]
    change f (algebraMap A F (integralTraceForm (A:=A) (E:=E) F a b)) =
      algebraMap B K (integralTraceForm (A:=B) (E:=E) K (Q a) (Q b))
    rw [integralTraceForm_map,integralTraceForm_map]
    exact tr _
  let I := Fin (finrank F E)
  have det (a:I→integralClosure A E) : e ((tupleGram u a).det) = (tupleGram v (Q ∘ a)).det := by
    have mat : (tupleGram u a).map e=(tupleGram v (Q ∘ a)) := by
      apply Matrix.ext
      intro i l
      exact fm (a i) (a l)
    exact (e.toRingHom.map_det _).trans (congrArg Matrix.det mat)
  unfold normalizationDiscriminant
  rw [eq]
  change (gramIdeal (ι:=I) u).map e.toRingHom=gramIdeal (ι:=I) v
  apply le_antisymm
  · apply (Ideal.map_le_iff_le_comap).mpr
    apply Ideal.span_le.mpr
    rintro _ ⟨a,rfl⟩
    change e (tupleGram u a).det∈gramIdeal (ι:=I) v
    rw [det]
    exact gramIdeal_mem v _
  · apply Ideal.span_le.mpr
    rintro _ ⟨a,rfl⟩
    have h : Q ∘ (Q.symm ∘ a)=a := by funext i; exact Q.apply_symm_apply (a i)
    have hd := det (Q.symm ∘ a)
    rw [h] at hd
    change (tupleGram v a).det∈(gramIdeal (ι:=I) u).map e.toRingHom
    rw [←hd]
    exact Ideal.mem_map_of_mem e.toRingHom (gramIdeal_mem u (Q.symm ∘ a))
end
end Lower6960.CollisionMarked
end

section
set_option maxRecDepth 18000
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency.types false
namespace Lower6960.CollisionMarked
noncomputable section
open Polynomial
open scoped Polynomial
variable {k V Bf Bi : Type*} [Field k] [CommRing V] [CommRing Bf] [CommRing Bi]
  [Algebra (Polynomial k) Bi]
theorem boundary_clearings (φ : Bi→+*V) (a : (Polynomial k)→+*V)
    (scalars : ∀ f,φ (algebraMap (Polynomial k) Bi f)=a f)
    (w : V) (n : ℕ) (D : (Polynomial k)) (unit : D.eval 0≠0)
    (p : ∃ u : Bi,φ u=a (Polynomial.X^n)*w)
    (d : ∃ u : Bi,φ u=a D*w) : ∃ u : Bi,φ u=w := by
  have nx : ¬ (Polynomial.X:(Polynomial k))∣D := by
    intro dv
    obtain ⟨g,hg⟩ := dv
    apply unit
    rw [hg,eval_mul,eval_X,zero_mul]
  have cp : IsCoprime ((Polynomial.X:(Polynomial k))^n) D :=
    (irreducible_X.coprime_iff_not_dvd.mpr nx).pow_left
  obtain ⟨x,y,xy⟩ := cp
  obtain ⟨u,hu⟩ := p
  obtain ⟨v,hv⟩ := d
  refine ⟨x • u+y • v,?_⟩
  simp only [Algebra.smul_def,map_add,map_mul,scalars,hu,hv]
  calc _ = a (x*Polynomial.X^n+y*D)*w := by rw [map_add,map_mul,map_mul]; ring
       _ = w := by rw [xy,map_one,one_mul]
theorem marked_multiple_two_charts (ι : k→+*V) (X : Vˣ)
    (φf : Bf→+*V) (φi : Bi→+*V)
    (scalars : ∀ f,φi (algebraMap (Polynomial k) Bi f)=f.eval₂ ι (↑X⁻¹))
    (common : ∀ u : Bf,∃ n : ℕ,∃ v : Bi,φi v=((↑X⁻¹:V)^n)*φf u)
    (η : V) (D : (Polynomial k)) (unit : D.eval 0≠0)
    (clears : ∃ v : Bi,φi v=D.eval₂ ι (↑X⁻¹)*η)
    (h : (Polynomial k)) (a : ℕ) (deg : h.natDegree≤a)
    (finite : ∃ u : Bf,φf u=h.eval₂ ι (X:V)*η) :
    ∃ (u : Bf) (v : Bi),φf u=h.eval₂ ι (X:V)*η ∧
      φi v=((↑X⁻¹:V)^a)*φf u := by
  obtain ⟨u,hu⟩ := finite
  obtain ⟨n,y,hy⟩ := common u
  obtain ⟨z,hz⟩ := clears
  let w : V := ((↑X⁻¹:V)^a)*φf u
  let j := eval₂RingHom ι (↑X⁻¹:V)
  have jX : j Polynomial.X=(↑X⁻¹:V) := eval₂_X ι (↑X⁻¹:V)
  have power_clear : ∃ v : Bi,φi v=j (Polynomial.X^n)*w := by
    refine ⟨((Polynomial.X:(Polynomial k))^a) • y,?_⟩
    rw [Algebra.smul_def,map_mul,scalars,hy]
    change j (Polynomial.X^a)*_ = _
    rw [map_pow,map_pow,jX]
    unfold w
    ring
  let : Invertible (X:V) := invertibleOfLeftInverse (X:V) (↑X⁻¹:V) X.inv_mul
  have h_reflect : (h.reflect a).eval₂ ι (↑X⁻¹:V)=(↑X⁻¹:V)^a*h.eval₂ ι (X:V) := by
    have eq := eval₂_reflect_mul_pow ι (X:V) a h deg
    change (h.reflect a).eval₂ ι (↑X⁻¹:V)*(X:V)^a=h.eval₂ ι (X:V) at eq
    rw [←eq,mul_left_comm,←mul_pow,Units.inv_mul,one_pow,mul_one]
  have det_clear : ∃ v : Bi,φi v=j D*w := by
    refine ⟨(h.reflect a) • z,?_⟩
    rw [Algebra.smul_def,map_mul,scalars,hz,h_reflect]
    change _ = D.eval₂ ι (↑X⁻¹:V)*w
    unfold w
    rw [hu]
    ring
  obtain ⟨v,hv⟩ := boundary_clearings φi j scalars w n D unit power_clear det_clear
  exact ⟨u,v,hu,hv⟩
end
end Lower6960.CollisionMarked
end

section
noncomputable section
namespace Lower6960.ShortOde
open Module Polynomial Finset
variable {F V W : Type} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W] [FiniteDimensional F V]
theorem exceptional_polynomial (L : F → V →ₗ[F] W) (D : ℕ)
    (hp : ∀ (f : W →ₗ[F] F) (v : V), ∃ P : F[X], P.natDegree ≤ D ∧
      ∀ z, P.eval z = f (L z v)) (z₀ : F) (h₀ : (L z₀).ker = ⊥) :
    ∃ P : F[X], P ≠ 0 ∧ P.natDegree ≤ finrank F V * D ∧
      ∀ z, (∃ v, v ≠ 0 ∧ L z v = 0) → P.eval z = 0 := by
  classical
  obtain ⟨g, hg⟩ := (L z₀).exists_leftInverse_of_injective h₀
  let I := Fin (finrank F V)
  let b := finBasis F V
  choose r deg val using fun (i j : I) => hp (b.coord i ∘ₗ g) (b j)
  let M : Matrix I I F[X] := Matrix.of r
  have spec (z : F) : M.det.eval z = LinearMap.det (g ∘ₗ L z) := by
    change evalRingHom z M.det = _
    rw [RingHom.map_det, ← LinearMap.det_toMatrix b]
    congr 1
    ext i j
    rw [LinearMap.toMatrix_apply]
    exact val i j z
  refine ⟨M.det, ?_, ?_, ?_⟩
  · intro zero
    have h := spec z₀
    rw [zero, eval_zero, hg, LinearMap.det_id] at h
    exact zero_ne_one h
  · have h := FrobeniusLocator.natDegree_det_le_row_sum M (fun _ => D) deg
    simpa [I] using h
  · rintro z ⟨v, hv, hit⟩
    rw [spec, LinearMap.det_eq_zero_iff_ker_ne_bot]
    intro h
    exact hv ((LinearMap.ker_eq_bot'.mp h) v (by simp [hit]))
theorem polynomial_entry {E : Type} [Field E] [Algebra F E]
    (f : E →ₗ[F] F) (P : E[X]) (D : ℕ) (width : P.natDegree ≤ D) :
    ∃ Q : F[X], Q.natDegree ≤ D ∧ ∀ z, Q.eval z = f (P.eval (algebraMap F E z)) := by
  let Q := ∑ i ∈ range (D+1), C (f (P.coeff i)) * X^i
  refine ⟨Q, ?_, ?_⟩
  · apply natDegree_sum_le_of_forall_le
    intro i hi
    exact (natDegree_C_mul_le _ _).trans (by simpa using Nat.le_of_lt_succ (mem_range.mp hi))
  · intro z
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le width), map_sum]
    unfold Q
    rw [eval_finsetSum]
    apply sum_congr rfl
    intro i _
    rw [eval_mul, eval_C, eval_pow, eval_X, ← map_pow, mul_comm (P.coeff i),
      ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
end Lower6960.ShortOde
end
end

section
noncomputable section
namespace Lower6960.ShortOde
open Polynomial Finset
variable {F E : Type} [Field F] [Field E]
private theorem euler_coeff (P : F[X]) (n : ℕ) :
    (X * P.derivative).coeff n = P.coeff n * (n : F) := by
  cases n with
  | zero => simp
  | succ n => rw [coeff_X_mul, coeff_derivative, Nat.cast_succ]
private theorem euler_degree (P : F[X]) :
    (X * P.derivative).natDegree ≤ P.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n h
  rw [euler_coeff, coeff_eq_zero_of_natDegree_lt h, zero_mul]
private theorem same_degree {p : ℕ} [CharP F p] {P Q : F[X]}
    (hp : P ≠ 0) (hq : Q ≠ 0) (pd : P.natDegree < p) (qd : Q.natDegree < p)
    (wr : P.derivative * Q = P * Q.derivative) :
    P.natDegree = Q.natDegree := by
  have eq : X * P.derivative * Q = P * (X * Q.derivative) := by
    rw [mul_assoc, wr, mul_left_comm]
  have h := congrArg (fun R : F[X] => R.coeff (P.natDegree + Q.natDegree)) eq
  rw [coeff_mul_add_eq_of_natDegree_le (euler_degree P) le_rfl,
    coeff_mul_add_eq_of_natDegree_le le_rfl (euler_degree Q), euler_coeff, euler_coeff,
    coeff_natDegree, coeff_natDegree] at h
  apply CharP.natCast_injOn_Iio F p pd qd
  apply mul_left_cancel₀ (leadingCoeff_ne_zero.mpr hp)
  apply mul_right_cancel₀ (leadingCoeff_ne_zero.mpr hq)
  rw [h, mul_assoc, mul_comm (Q.natDegree : F)]
theorem same_zero {p : ℕ} [CharP F p] {P Q : F[X]}
    (hp : P ≠ 0) (hq : Q ≠ 0) (pd : P.natDegree < p) (qd : Q.natDegree < p)
    (wr : P.derivative * Q = P * Q.derivative) {x : F} (hx : P.eval x = 0) :
    Q.eval x = 0 := by
  have eq := same_degree hp hq pd qd wr
  let R := C P.leadingCoeff * Q - C Q.leadingCoeff * P
  have rd : R.natDegree ≤ P.natDegree :=
    (natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans eq.ge)
      (natDegree_C_mul_le _ _))
  have zero : R = 0 := by
    by_contra hr
    have w : P.derivative * R = P * R.derivative := by
      simp only [R, derivative_sub, derivative_C_mul]
      linear_combination C P.leadingCoeff * wr
    have de := same_degree hp hr pd (lt_of_le_of_lt rd pd) w
    have vanish : R.coeff P.natDegree = 0 := by
      unfold R
      rw [coeff_sub, coeff_C_mul, coeff_C_mul, coeff_natDegree, eq, coeff_natDegree,
        mul_comm, sub_self]
    rw [de, coeff_natDegree] at vanish
    exact leadingCoeff_ne_zero.mpr hr vanish
  have h := congrArg (fun S : F[X] => S.eval x) zero
  simp only [R, eval_sub, eval_mul, eval_C, hx, mul_zero, sub_zero, eval_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (leadingCoeff_ne_zero.mpr hp)
theorem wronskian (j : F[X] →+* E) (inj : Function.Injective j) {a b : E} (ha : a ≠ 0)
    {P Q : F[X]} (p : a * j P.derivative + b * j P = 0)
    (q : a * j Q.derivative + b * j Q = 0) :
    P.derivative * Q = P * Q.derivative := by
  apply inj
  rw [map_mul, map_mul]
  apply mul_left_cancel₀ ha
  linear_combination j Q * p - j P * q
end Lower6960.ShortOde
end
end
end GroupLegacyPart110
end UnitLegacyPart110

section UnitLegacyPart111
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
noncomputable section
namespace Lower6960.ShortOde
open Module Polynomial Finset
variable {F E : Type} [Field F] [Field E] [Algebra F E]
theorem root_count {ι : Type} (s : Finset ι) {v : ι → F}
    (inj : Set.InjOn v s) {P : F[X]} (nz : P ≠ 0)
    (zero : ∀ a ∈ s, P.eval (v a) = 0) : s.card ≤ P.natDegree := by
  classical
  rw [← card_image_of_injOn inj]
  apply card_le_degree_of_subset_roots
  intro x hx
  obtain ⟨a, ha, rfl⟩ := mem_image.mp (show x ∈ s.image v from hx)
  exact (mem_roots nz).mpr (zero a ha)
variable (j : F[X] →ₐ[F] E) (A B C₀ : E[X])
def equation (z : F) (P : F[X]) (c : F) : E :=
  A.eval (algebraMap F E z) * j P.derivative +
  B.eval (algebraMap F E z) * j P + C₀.eval (algebraMap F E z) * algebraMap F E c
def system (d : ℕ) (x u y v z : F) :
    (degreeLT F (d+1) × F) →ₗ[F] E × F × F where
  toFun a := (equation j A B C₀ z a.1 a.2,
    (a.1 : F[X]).eval x - a.2 * u, (a.1 : F[X]).eval y - a.2 * v)
  map_add' := by
    rintro ⟨P,c⟩ ⟨Q,t⟩
    apply Prod.ext
    · simp [equation]; ring
    · apply Prod.ext <;> simp <;> ring
  map_smul' := by
    rintro α ⟨P,c⟩
    apply Prod.ext
    · have h : j (C α) = algebraMap F E α := j.commutes α
      simp [equation, Algebra.smul_def, h]; ring
    · apply Prod.ext <;> simp <;> ring
theorem pair_price {D : ℕ} (hA : A.natDegree ≤ D) (hB : B.natDegree ≤ D)
    (hC : C₀.natDegree ≤ D) (d : ℕ) (x u y v z₀ : F)
    (trivial : ∀ P : F[X], P.natDegree ≤ d → ∀ c : F, equation j A B C₀ z₀ P c = 0 →
      P.eval x = c * u → P.eval y = c * v → P = 0 ∧ c = 0)
    {ι : Type} (T : Finset ι) (label : ι → F) (inj : Set.InjOn label T)
    (sol : ∀ a ∈ T, ∃ P : F[X], P.natDegree ≤ d ∧ equation j A B C₀ (label a) P 1 = 0 ∧
      P.eval x = u ∧ P.eval y = v) : T.card ≤ (d+2)*D := by
  classical
  let : Module.Finite F (degreeLT F (d+1)) := Module.Finite.equiv (degreeLTEquiv F (d+1)).symm
  let L := system j A B C₀ d x u y v
  have h₀ : (L z₀).ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨P,c⟩ h
    change (equation j A B C₀ z₀ P c, (P : F[X]).eval x - c*u, (P : F[X]).eval y - c*v) = (0,0,0) at h
    rw [Prod.mk.injEq,Prod.mk.injEq,sub_eq_zero,sub_eq_zero] at h
    have pd : (P : F[X]).natDegree ≤ d := by
      by_cases p : (P : F[X]) = 0
      · simp [p]
      · exact Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt p).mpr (mem_degreeLT.mp P.property))
    obtain ⟨a,b⟩ := trivial P pd c h.1 h.2.1 h.2.2
    exact Prod.ext (Subtype.ext a) b
  have poly (f : E × F × F →ₗ[F] F) (a : degreeLT F (d+1) × F) :
      ∃ R : F[X], R.natDegree ≤ D ∧ ∀ z, R.eval z = f (L z a) := by
    let P : F[X] := a.1
    let Q := C (j P.derivative) * A + C (j P) * B + C (algebraMap F E a.2) * C₀
    have bound : Q.natDegree ≤ D := natDegree_add_le_of_degree_le
      (natDegree_add_le_of_degree_le ((natDegree_C_mul_le _ _).trans hA)
        ((natDegree_C_mul_le _ _).trans hB)) ((natDegree_C_mul_le _ _).trans hC)
    have val (z : F) : Q.eval (algebraMap F E z) = equation j A B C₀ z P a.2 := by
      simp only [Q,equation,eval_add,eval_mul,eval_C]; ring
    obtain ⟨R,r,e⟩ := polynomial_entry (f ∘ₗ LinearMap.inl F E (F × F)) Q D bound
    refine ⟨R + C (f (0, P.eval x - a.2*u, P.eval y - a.2*v)),
      natDegree_add_le_of_degree_le r (by simp), ?_⟩
    intro z
    rw [eval_add, eval_C, e, val, LinearMap.comp_apply, LinearMap.inl_apply, ← map_add]
    simp only [Prod.mk_add_mk, zero_add, add_zero]
    rfl
  obtain ⟨R,nz,deg,zero⟩ := exceptional_polynomial L D poly z₀ h₀
  have size : finrank F (degreeLT F (d+1) × F) = d+2 := by
    rw [finrank_prod, (degreeLTEquiv F (d+1)).finrank_eq, finrank_self, finrank_pi, Fintype.card_fin]
  rw [size] at deg
  refine (root_count T inj nz ?_).trans deg
  intro a ha
  obtain ⟨P,pd,e,m,n⟩ := sol a ha
  have cut : P ∈ degreeLT F (d+1) :=
    mem_degreeLT.mpr ((natDegree_le_iff_degree_le.mp pd).trans_lt (by exact_mod_cast Nat.lt_succ_self d))
  refine zero (label a) ⟨(⟨P,cut⟩,1),fun h=>one_ne_zero (congrArg Prod.snd h),?_⟩
  change (equation j A B C₀ (label a) P 1, P.eval x - 1*u, P.eval y - 1*v) = (0,0,0)
  simp [e,m,n]
end Lower6960.ShortOde
end
end

section
noncomputable section
namespace Lower6960.ShortOde
open Module Polynomial Finset
variable {F E I Γ : Type} [Field F] [Field E] [Algebra F E]
  (j : F[X] →ₐ[F] E) (A B C₀ : E[X]) (z₀ : F)
  (node word : I → F) (d : ℕ)
def clean (i : I) : Prop :=
  ∀ P : F[X], P.natDegree ≤ d → equation j A B C₀ z₀ P 0 = 0 →
    P.eval (node i) = 0 → P = 0
def first (i : I) (P : F[X]) : Prop :=
  P.natDegree ≤ d ∧ equation j A B C₀ z₀ P 1 = 0 ∧ P.eval (node i) = word i
theorem bad_count (hj : Function.Injective j) (nodes : Function.Injective node)
    {p : ℕ} [CharP F p] (small : d < p) (slope : A.eval (algebraMap F E z₀) ≠ 0)
    (s : Finset I) (hs : ∀ i ∈ s, ¬ clean j A B C₀ z₀ node d i) : s.card ≤ d := by
  classical
  rcases s.eq_empty_or_nonempty with h | ⟨a,ha⟩
  · simp [h]
  have bad (i) (hi : i ∈ s) := hs i hi
  unfold clean at bad
  push Not at bad
  obtain ⟨Q,qd,q,_,qn⟩ := bad a ha
  refine (root_count s nodes.injOn qn ?_).trans qd
  intro i hi
  obtain ⟨P,pd,u,e,pn⟩ := bad i hi
  simp only [equation, map_zero, mul_zero, add_zero] at u q
  exact same_zero pn qn (pd.trans_lt small) (qd.trans_lt small)
    (wronskian j.toRingHom hj slope u q) e
theorem first_unique {i : I} (ok : clean j A B C₀ z₀ node d i) {P Q : F[X]}
    (p : first j A B C₀ z₀ node word d i P)
    (q : first j A B C₀ z₀ node word d i Q) : P = Q := by
  rcases p with ⟨pd,pe,px⟩
  rcases q with ⟨qd,qe,qx⟩
  apply sub_eq_zero.mp
  refine ok (P-Q) ((natDegree_sub_le _ _).trans (max_le pd qd)) ?_ ?_
  · simp only [equation, map_zero, mul_zero, add_zero, map_sub, map_one, mul_one] at pe qe ⊢
    linear_combination pe - qe
  · rw [eval_sub,px,qx,sub_self]
theorem first_pair {i : I} (ok : clean j A B C₀ z₀ node d i)
    {y : I} (miss : ¬∃ Q, first j A B C₀ z₀ node word d i Q ∧ Q.eval (node y) = word y)
    (P : F[X]) (pd : P.natDegree ≤ d) (c : F)
    (eq : equation j A B C₀ z₀ P c = 0)
    (px : P.eval (node i) = c * word i) (py : P.eval (node y) = c * word y) :
    P = 0 ∧ c = 0 := by
  by_cases hz : c = 0
  · subst c
    exact ⟨ok P pd eq (by simpa using px),rfl⟩
  exfalso
  apply miss
  refine ⟨c⁻¹ • P, ⟨(natDegree_smul_le _ _).trans pd,?_,?_⟩,?_⟩
  · have aux : equation j A B C₀ z₀ (c⁻¹ • P) 1 =
        algebraMap F E c⁻¹ * equation j A B C₀ z₀ P c := by
      simp only [equation,map_smul,map_one]
      simp only [Algebra.smul_def,map_inv₀]
      have inv : (algebraMap F E c)⁻¹ * algebraMap F E c = 1 :=
        inv_mul_cancel₀ ((map_ne_zero_iff _ (algebraMap F E).injective).mpr hz)
      linear_combination -C₀.eval (algebraMap F E z₀) * inv
    rw [aux,eq,mul_zero]
  · rw [eval_smul,px, smul_eq_mul, inv_mul_cancel_left₀ hz]
  · rw [eval_smul,py, smul_eq_mul, inv_mul_cancel_left₀ hz]
variable [Fintype I]
private theorem ratio {n a d s N H : ℕ} (sa : s ≤ d) (da : d < a) (an : a ≤ n)
    (bound : N * (a-s) ≤ (n-s) * H) : N ≤ (n-d) * H / (a-d) := by
  have sd := sa.trans da.le
  have sn := sd.trans an
  have dn := da.le.trans an
  have h : (n-s) * (a-d) ≤ (n-d) * (a-s) := by
    have diff : (0 : ℤ) ≤ ((n : ℤ)-a) * ((d : ℤ)-s) :=
      mul_nonneg (by omega) (by omega)
    zify [sd,sn,dn,da.le]
    nlinarith only [diff]
  apply (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt da)).mpr
  apply Nat.le_of_mul_le_mul_right _ (Nat.sub_pos_of_lt (sa.trans_lt da))
  calc
    N * (a-d) * (a-s) = N * (a-s) * (a-d) := by ring
    _ ≤ (n-s) * H * (a-d) := Nat.mul_le_mul_right _ bound
    _ = (n-s) * (a-d) * H := by ring
    _ ≤ (n-d) * (a-s) * H := Nat.mul_le_mul_right _ h
    _ = (n-d) * H * (a-s) := by ring
private theorem first_count {i : I} (ok : clean j A B C₀ z₀ node d i)
    (nodes : Function.Injective node) {a D : ℕ} (da : d < a) (an : a ≤ Fintype.card I)
    (hA : A.natDegree ≤ D) (hB : B.natDegree ≤ D) (hC : C₀.natDegree ≤ D)
    (T : Finset Γ) (label : Γ → F) (linj : Set.InjOn label T)
    (P : Γ → F[X]) (pinj : Set.InjOn P T) (s : Γ → Finset I)
    (size : ∀ γ ∈ T, a ≤ (s γ).card) (val : ∀ γ ∈ T, ∀ k ∈ s γ, (P γ).eval (node k) = word k)
    (deg : ∀ γ ∈ T, (P γ).natDegree ≤ d)
    (ode : ∀ γ ∈ T, equation j A B C₀ (label γ) (P γ) 1 = 0)
    (hit : ∀ γ ∈ T, i ∈ s γ) :
    T.card ≤ (Fintype.card I - d) * ((d+2)*D) / (a-d) + 1 := by
  classical
  let except (γ : Γ) := equation j A B C₀ z₀ (P γ) 1 = 0
  have first_of (γ : Γ) (h : γ ∈ T) (e : except γ) : first j A B C₀ z₀ node word d i (P γ) :=
    ⟨deg γ h, e, val γ h i (hit γ h)⟩
  have few : (T.filter except).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨tx,ex⟩ := mem_filter.mp hx
    obtain ⟨ty,ey⟩ := mem_filter.mp hy
    exact pinj tx ty (first_unique j A B C₀ z₀ node word d ok (first_of x tx ex) (first_of y ty ey))
  let U := T.filter fun γ => ¬ except γ
  have sub : U ⊆ T := filter_subset _ _
  let Y := univ.filter fun y : I =>
    ∃ Q, first j A B C₀ z₀ node word d i Q ∧ Q.eval (node y) = word y
  have overlap (γ : Γ) (h : γ ∈ U) : (s γ ∩ Y).card ≤ d := by
    rcases (s γ ∩ Y).eq_empty_or_nonempty with e | ⟨k,hk⟩
    · simp [e]
    have tg := sub h
    obtain ⟨Q,q,_⟩ := (mem_filter.mp (mem_inter.mp hk).2).2
    have nz : P γ - Q ≠ 0 := by
      intro zero
      apply (mem_filter.mp h).2
      unfold except
      rw [sub_eq_zero.mp zero]
      exact q.2.1
    refine (root_count _ nodes.injOn nz ?_).trans
      ((natDegree_sub_le _ _).trans (max_le (deg γ tg) q.1))
    intro y hy
    obtain ⟨mem,my⟩ := mem_inter.mp hy
    obtain ⟨R,r,ev⟩ := (mem_filter.mp my).2
    rw [eval_sub,val γ tg y mem,first_unique j A B C₀ z₀ node word d ok q r,ev,sub_self]
  let V := (univ : Finset I) \ Y
  let edge (γ : Γ) (y : I) : Prop := y ∈ s γ
  have lower (γ) (h : γ ∈ U) : a-min d Y.card ≤ (bipartiteAbove edge V γ).card := by
    have le : (s γ \ Y).card ≤ (bipartiteAbove edge V γ).card := by
      apply card_le_card
      intro y hy
      have yh := mem_sdiff.mp hy
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, yh.2⟩,yh.1⟩
    have eq := card_sdiff_add_card_inter (s γ) Y
    have h0 := card_le_card (inter_subset_right (s₁:=s γ) (s₂:=Y))
    have h1 := overlap γ h
    have h2 := size γ (sub h)
    omega
  have upper (y) (h : y ∈ V) : (bipartiteBelow edge U y).card ≤ (d+2)*D := by
    have ms : ¬ ∃ Q, first j A B C₀ z₀ node word d i Q ∧ Q.eval (node y) = word y :=
      fun e => (mem_sdiff.mp h).2 (mem_filter.mpr ⟨mem_univ _,e⟩)
    have sub' : bipartiteBelow edge U y ⊆ T := (filter_subset _ _).trans sub
    refine pair_price j A B C₀ hA hB hC d (node i) (word i) (node y) (word y) z₀
      (first_pair j A B C₀ z₀ node word d ok ms) _ label (linj.mono sub') ?_
    intro γ he
    have tg := sub' he
    exact ⟨P γ, deg γ tg, ode γ tg, val γ tg i (hit γ tg),val γ tg y (mem_filter.mp he).2⟩
  have upperV : V.card ≤ Fintype.card I - min d Y.card := by
    rw [show V = univ \ Y from rfl,card_sdiff_of_subset (subset_univ _),card_univ]
    exact Nat.sub_le_sub_left (min_le_right _ _) _
  have bound : U.card ≤ (Fintype.card I - d) * ((d+2)*D) / (a-d) :=
    ratio (min_le_left _ _) da an ((card_mul_le_card_mul edge lower upper).trans
      (Nat.mul_le_mul_right _ upperV))
  have count : (T.filter except).card + U.card = T.card := card_filter_add_card_filter_not except
  omega
def countCap (n a d D : ℕ) := (n-d) * ((n-d) * ((d+2)*D) / (a-d) + 1) / (a-d)
theorem count (hj : Function.Injective j) (nodes : Function.Injective node)
    {p : ℕ} [CharP F p] (small : d < p) (slope : A.eval (algebraMap F E z₀) ≠ 0)
    {a D : ℕ} (da : d < a) (an : a ≤ Fintype.card I)
    (hA : A.natDegree ≤ D) (hB : B.natDegree ≤ D) (hC : C₀.natDegree ≤ D)
    (T : Finset Γ) (label : Γ → F) (linj : Set.InjOn label T)
    (P : Γ → F[X]) (pinj : Set.InjOn P T) (s : Γ → Finset I)
    (size : ∀ γ ∈ T, a ≤ (s γ).card) (val : ∀ γ ∈ T, ∀ k ∈ s γ, (P γ).eval (node k) = word k)
    (deg : ∀ γ ∈ T, (P γ).natDegree ≤ d)
    (ode : ∀ γ ∈ T, equation j A B C₀ (label γ) (P γ) 1 = 0) :
    T.card ≤ countCap (Fintype.card I) a d D := by
  classical
  let X := univ.filter (clean j A B C₀ z₀ node d)
  let Y := univ.filter fun i => ¬ clean j A B C₀ z₀ node d i
  have bad : Y.card ≤ d := bad_count j A B C₀ z₀ node d hj nodes small slope Y
    fun _ h => (mem_filter.mp h).2
  let edge (γ : Γ) (i : I) : Prop := i ∈ s γ
  have lower (γ) (tg : γ ∈ T) : a - Y.card ≤ (bipartiteAbove edge X γ).card := by
    have le : (s γ \ Y).card ≤ (bipartiteAbove edge X γ).card := by
      apply card_le_card
      intro i hi
      have h := mem_sdiff.mp hi
      have ci : clean j A B C₀ z₀ node d i := by
        by_contra e
        exact h.2 (mem_filter.mpr ⟨mem_univ _,e⟩)
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,ci⟩,h.1⟩
    have eq := card_sdiff_add_card_inter (s γ) Y
    have b := card_le_card (inter_subset_right (s₁ := s γ) (s₂ := Y))
    have c := size γ tg
    omega
  have upper (i) (hi : i ∈ X) :
      (bipartiteBelow edge T i).card ≤ (Fintype.card I - d) * ((d+2)*D) / (a-d) + 1 := by
    have sub : bipartiteBelow edge T i ⊆ T := filter_subset _ _
    exact first_count j A B C₀ z₀ node word d (mem_filter.mp hi).2 nodes da an hA hB hC
      _ label (linj.mono sub) P (pinj.mono sub) s (fun _ h=>size _ (sub h))
      (fun _ h=>val _ (sub h)) (fun _ h=>deg _ (sub h)) (fun _ h=>ode _ (sub h))
      (fun _ h=>(mem_filter.mp h).2)
  have total : X.card + Y.card = Fintype.card I :=
    (card_filter_add_card_filter_not (clean j A B C₀ z₀ node d)).trans card_univ
  have bound := card_mul_le_card_mul edge lower upper
  rw [show X.card = Fintype.card I - Y.card by omega] at bound
  exact ratio bad da an bound
end Lower6960.ShortOde
end
end
end UnitLegacyPart111
