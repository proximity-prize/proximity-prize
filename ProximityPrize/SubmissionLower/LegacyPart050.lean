import ProximityPrize.SubmissionLower.LegacyPart030
import Mathlib.Algebra.Algebra.Subalgebra.Tower
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.FieldTheory.RatFunc.Valuation
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.FieldTheory.SeparableDegree
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.NumberTheory.FunctionField
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.AdicCompletion.RingHom
import Mathlib.RingTheory.Adjoin.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Conductor
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Ramification
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Ideal.Norm.RelNorm
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Regular
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Localization.NormTrace
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.OrderOfVanishing.Noetherian
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Ideal
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.RingTheory.Regular.Free
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.RootsOfUnity.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.RingTheory.Trace.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.RingTheory.Valuation.Discrete.Basic
import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Noetherian.Defs
import ProximityPrize.SubmissionLower.LegacyPart048
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
section
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
namespace P2CechCore7000
noncomputable section
section Laur2Charts
variable(C:Type*)[Field C]
abbrev Laur2:=AddMonoidAlgebra C (ℤ×ℤ)
def mon(i j:ℤ):Laur2 C:=AddMonoidAlgebra.single (i,j) (1:C)
variable{C}
lemma mon_zero_zero:mon C 0 0=1:=rfl
lemma mon_mul(i₁ j₁ i₂ j₂:ℤ):mon C i₁ j₁*mon C i₂ j₂=mon C (i₁+i₂) (j₁+j₂):=by
 unfold mon
 rw[AddMonoidAlgebra.single_mul_single,one_mul]
 rfl
lemma mon_pow(i j:ℤ)(n:ℕ):(mon C i j)^n=mon C (n*i) (n*j):=by
 induction n with
 | zero=>simp[mon_zero_zero]
 | succ k ih=>
  rw[pow_succ,ih,mon_mul]
  congr 1<;>push_cast<;>ring
lemma mon_mul_neg(i j:ℤ):mon C i j*mon C (-i) (-j)=1:=by
 rw[mon_mul,add_neg_cancel,add_neg_cancel,mon_zero_zero]
lemma mul_mon_coeff(f:Laur2 C)(i j a b:ℤ):
  (mon C i j*f).coeff (a,b)=f.coeff (a-i,b-j):=by
 unfold mon
 rw[AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff (m₂:=(a-i,b-j)) (fun x _=>by
  constructor
  · intro h;ext
    · have:=congr_arg Prod.fst h;dsimp at this;omega
    · have:=congr_arg Prod.snd h;dsimp at this;omega
  · rintro rfl;ext<;>dsimp<;>omega),one_mul]
def laurFilter(P:ℤ×ℤ→ Prop)[DecidablePred P](f:Laur2 C):Laur2 C:=
 AddMonoidAlgebra.ofCoeff (f.coeff.filter P)
@[simp]
lemma laurFilter_coeff(P:ℤ×ℤ→ Prop)[DecidablePred P](f:Laur2 C)(p:ℤ×ℤ):
  (laurFilter P f).coeff p=if P p then f.coeff p else 0:=by
 change (f.coeff.filter P) p=_
 exact Finsupp.filter_apply P f.coeff p
def coneSubalg(P:ℤ×ℤ→ Prop)(h0:P (0,0))
  (hadd:∀p q,P p→ P q→ P (p+q)):Subalgebra C (Laur2 C) where
 carrier:={f:Laur2 C | ∀p∈f.coeff.support,P p}
 mul_mem':=by
  intro f g hf hg p hp
  have hmem:=AddMonoidAlgebra.support_coeff_mul_subset f g hp
  rw[Finset.mem_add] at hmem
  obtain⟨x,hx,y,hy,rfl⟩:=hmem
  exact hadd x y (hf x hx) (hg y hy)
 one_mem':=by
  intro p hp
  have h1:(1:Laur2 C).coeff=Finsupp.single (0,0) (1:C):=rfl
  rw[h1] at hp
  have:p=(0,0):=Finset.mem_singleton.mp (Finsupp.support_single_subset hp)
  rwa[this]
 add_mem':=by
  intro f g hf hg p hp
  rcases Finset.mem_union.mp (Finsupp.support_add hp) with h | h
  · exact hf p h
  · exact hg p h
 zero_mem':=by intro p hp;simp at hp
 algebraMap_mem':=fun c p hp=>by
  have h1:(algebraMap C (Laur2 C) c).coeff=Finsupp.single (0,0) c:=rfl
  rw[h1] at hp
  have:p=(0,0):=Finset.mem_singleton.mp (Finsupp.support_single_subset hp)
  rwa[this]
variable(C)
def A0:Subalgebra C (Laur2 C):=
 coneSubalg (fun p=>0≤p.1∧0≤p.2) ⟨le_rfl,le_rfl⟩
  (fun _ _ hp hq=>⟨add_nonneg hp.1 hq.1,add_nonneg hp.2 hq.2⟩)
def A1:Subalgebra C (Laur2 C):=
 coneSubalg (fun p=>p.1+p.2≤0∧0≤p.2) ⟨by omega,le_rfl⟩
  (fun _ _ hp hq=>⟨by dsimp;omega,add_nonneg hp.2 hq.2⟩)
def A2:Subalgebra C (Laur2 C):=
 coneSubalg (fun p=>p.1+p.2≤0∧0≤p.1) ⟨by omega,le_rfl⟩
  (fun _ _ hp hq=>⟨by dsimp;omega,add_nonneg hp.2 hq.2⟩)
def A01:Subalgebra C (Laur2 C):=
 coneSubalg (fun p=>0≤p.2) le_rfl (fun _ _ hp hq=>add_nonneg hp hq)
def A02:Subalgebra C (Laur2 C):=
 coneSubalg (fun p=>0≤p.1) le_rfl (fun _ _ hp hq=>add_nonneg hp hq)
def A12:Subalgebra C (Laur2 C):=
 coneSubalg (fun p=>p.1+p.2≤0) (by omega) (fun _ _ hp hq=>by dsimp;omega)
variable{C}
lemma mon_mem_A0{i j:ℤ}(hi:0≤ i)(hj:0≤j):mon C i j∈A0 C:=by
 intro p hp
 have:p=(i,j):=Finset.mem_singleton.mp (Finsupp.support_single_subset hp)
 rw[this];exact⟨hi,hj⟩
lemma mon_mem_A1{i j:ℤ}(hij:i+j≤0)(hj:0≤j):mon C i j∈A1 C:=by
 intro p hp
 have:p=(i,j):=Finset.mem_singleton.mp (Finsupp.support_single_subset hp)
 rw[this];exact⟨hij,hj⟩
lemma mon_mem_A2{i j:ℤ}(hij:i+j≤0)(hi:0≤ i):mon C i j∈A2 C:=by
 intro p hp
 have:p=(i,j):=Finset.mem_singleton.mp (Finsupp.support_single_subset hp)
 rw[this];exact⟨hij,hi⟩
lemma mon_mem_A01{i j:ℤ}(hj:0≤j):mon C i j∈A01 C:=by
 intro p hp
 have:p=(i,j):=Finset.mem_singleton.mp (Finsupp.support_single_subset hp)
 rw[this];exact hj
lemma mon_mem_A02{i j:ℤ}(hi:0≤ i):mon C i j∈A02 C:=by
 intro p hp
 have:p=(i,j):=Finset.mem_singleton.mp (Finsupp.support_single_subset hp)
 rw[this];exact hi
lemma mon_mem_A12{i j:ℤ}(hij:i+j≤0):mon C i j∈A12 C:=by
 intro p hp
 have:p=(i,j):=Finset.mem_singleton.mp (Finsupp.support_single_subset hp)
 rw[this];exact hij
def uA0:A0 C:=⟨mon C 1 0,mon_mem_A0 (by omega) le_rfl⟩
def vA0:A0 C:=⟨mon C 0 1,mon_mem_A0 le_rfl (by omega)⟩
def uInvA1:A1 C:=⟨mon C (-1) 0,mon_mem_A1 (by omega) le_rfl⟩
def vuA1:A1 C:=⟨mon C (-1) 1,mon_mem_A1 (by omega) (by omega)⟩
def vInvA2:A2 C:=⟨mon C 0 (-1),mon_mem_A2 (by omega) le_rfl⟩
def uvA2:A2 C:=⟨mon C 1 (-1),mon_mem_A2 (by omega) (by omega)⟩
def vA01:A01 C:=⟨mon C 0 1,mon_mem_A01 (by omega)⟩
def uA02:A02 C:=⟨mon C 1 0,mon_mem_A02 (by omega)⟩
def uInvA12:A12 C:=⟨mon C (-1) 0,mon_mem_A12 (by omega)⟩
lemma A0_le_A01:A0 C≤A01 C:=fun _ hf p hp=>(hf p hp).2
lemma A1_le_A01:A1 C≤A01 C:=fun _ hf p hp=>(hf p hp).2
lemma A0_le_A02:A0 C≤A02 C:=fun _ hf p hp=>(hf p hp).1
lemma A2_le_A02:A2 C≤A02 C:=fun _ hf p hp=>(hf p hp).2
lemma A1_le_A12:A1 C≤A12 C:=fun _ hf p hp=>(hf p hp).1
lemma A2_le_A12:A2 C≤A12 C:=fun _ hf p hp=>(hf p hp).1
def inc0_01:A0 C →ₐ[C] A01 C:=Subalgebra.inclusion A0_le_A01
def inc1_01:A1 C →ₐ[C] A01 C:=Subalgebra.inclusion A1_le_A01
def inc0_02:A0 C →ₐ[C] A02 C:=Subalgebra.inclusion A0_le_A02
def inc2_02:A2 C →ₐ[C] A02 C:=Subalgebra.inclusion A2_le_A02
def inc1_12:A1 C →ₐ[C] A12 C:=Subalgebra.inclusion A1_le_A12
def inc2_12:A2 C →ₐ[C] A12 C:=Subalgebra.inclusion A2_le_A12
def inc01_012:A01 C →ₐ[C] Laur2 C:=(A01 C).val
def inc02_012:A02 C →ₐ[C] Laur2 C:=(A02 C).val
def inc12_012:A12 C →ₐ[C] Laur2 C:=(A12 C).val
def uUnit01:(A01 C)ˣ:=
 ⟨⟨mon C 1 0,mon_mem_A01 le_rfl⟩,⟨mon C (-1) 0,mon_mem_A01 le_rfl⟩,
  Subtype.ext (mon_mul_neg 1 0),Subtype.ext (by change mon C (-1) 0*mon C 1 0=1;rw[mon_mul];simp[mon_zero_zero])⟩
def vUnit02:(A02 C)ˣ:=
 ⟨⟨mon C 0 1,mon_mem_A02 le_rfl⟩,⟨mon C 0 (-1),mon_mem_A02 le_rfl⟩,
  Subtype.ext (mon_mul_neg 0 1),Subtype.ext (by change mon C 0 (-1)*mon C 0 1=1;rw[mon_mul];simp[mon_zero_zero])⟩
def vuUnit12:(A12 C)ˣ:=
 ⟨⟨mon C (-1) 1,mon_mem_A12 (by omega)⟩,⟨mon C 1 (-1),mon_mem_A12 (by omega)⟩,
  Subtype.ext (by change mon C (-1) 1*mon C 1 (-1)=1;rw[mon_mul];simp[mon_zero_zero]),
  Subtype.ext (by change mon C 1 (-1)*mon C (-1) 1=1;rw[mon_mul];simp[mon_zero_zero])⟩
def uUnit012:(Laur2 C)ˣ:=
 ⟨mon C 1 0,mon C (-1) 0,mon_mul_neg 1 0,by rw[mon_mul];simp[mon_zero_zero]⟩
def vUnit012:(Laur2 C)ˣ:=
 ⟨mon C 0 1,mon C 0 (-1),mon_mul_neg 0 1,by rw[mon_mul];simp[mon_zero_zero]⟩
lemma A0_eq_adjoin:A0 C=Algebra.adjoin C ({mon C 1 0,mon C 0 1}:Set (Laur2 C)):=by
 apply le_antisymm
 · intro f hf
   rw[←AddMonoidAlgebra.sum_coeff_single f,Finsupp.sum]
   refine(Algebra.adjoin C _).sum_mem fun p hp=> ?_
   have⟨h1,h2⟩:=hf p hp
   have hsmul:AddMonoidAlgebra.single p (f.coeff p) =
     algebraMap C (Laur2 C) (f.coeff p)*(mon C 1 0^p.1.toNat*mon C 0 1^p.2.toNat):=by
    rw[mon_pow,mon_pow,mon_mul]
    have h1':(p.1.toNat:ℤ)=p.1:=Int.toNat_of_nonneg h1
    have h2':(p.2.toNat:ℤ)=p.2:=Int.toNat_of_nonneg h2
    simp only[mul_one,mul_zero,add_zero,zero_add,h1',h2']
    change AddMonoidAlgebra.single p (f.coeff p) =
     AddMonoidAlgebra.single (0,0) (f.coeff p)*AddMonoidAlgebra.single (p.1,p.2) 1
    rw[AddMonoidAlgebra.single_mul_single,mul_one]
    congr 1;ext<;>simp
   rw[hsmul]
   exact(Algebra.adjoin C _).mul_mem ((Algebra.adjoin C _).algebraMap_mem _)
    ((Algebra.adjoin C _).mul_mem
     ((Algebra.adjoin C _).toSubring.pow_mem (Algebra.subset_adjoin (Set.mem_insert _ _)) _)
     ((Algebra.adjoin C _).toSubring.pow_mem (Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl)) _))
 · refine Algebra.adjoin_le ?_
   rintro _ (rfl | rfl)
   · exact mon_mem_A0 (by omega) le_rfl
   · exact mon_mem_A0 le_rfl (by omega)
lemma A1_eq_adjoin:A1 C=Algebra.adjoin C ({mon C (-1) 0,mon C (-1) 1}:Set (Laur2 C)):=by
 apply le_antisymm
 · intro f hf
   rw[←AddMonoidAlgebra.sum_coeff_single f,Finsupp.sum]
   refine(Algebra.adjoin C _).sum_mem fun p hp=> ?_
   have⟨h1,h2⟩:=hf p hp
   let a:=(-(p.1+p.2)).toNat
   let b:=p.2.toNat
   have ha:(a:ℤ)= -(p.1+p.2):=Int.toNat_of_nonneg (by omega)
   have hb:(b:ℤ)=p.2:=Int.toNat_of_nonneg h2
   have hsmul:AddMonoidAlgebra.single p (f.coeff p) =
     algebraMap C (Laur2 C) (f.coeff p)*(mon C (-1) 0^a*mon C (-1) 1^b):=by
    rw[mon_pow,mon_pow,mon_mul]
    have hfst:(a:ℤ)*(-1)+(b:ℤ)*(-1)=p.1:=by rw[ha,hb];omega
    have hsnd:(a:ℤ)*0+(b:ℤ)*1=p.2:=by rw[hb];omega
    rw[hfst,hsnd]
    change AddMonoidAlgebra.single p (f.coeff p) =
     AddMonoidAlgebra.single (0,0) (f.coeff p)*AddMonoidAlgebra.single (p.1,p.2) 1
    rw[AddMonoidAlgebra.single_mul_single,mul_one]
    congr 1;ext<;>simp
   rw[hsmul]
   exact(Algebra.adjoin C _).mul_mem ((Algebra.adjoin C _).algebraMap_mem _)
    ((Algebra.adjoin C _).mul_mem
     ((Algebra.adjoin C _).toSubring.pow_mem (Algebra.subset_adjoin (Set.mem_insert _ _)) _)
     ((Algebra.adjoin C _).toSubring.pow_mem (Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl)) _))
 · refine Algebra.adjoin_le ?_
   rintro _ (rfl | rfl)
   · exact mon_mem_A1 (by omega) le_rfl
   · exact mon_mem_A1 (by omega) (by omega)
lemma A2_eq_adjoin:A2 C=Algebra.adjoin C ({mon C 0 (-1),mon C 1 (-1)}:Set (Laur2 C)):=by
 apply le_antisymm
 · intro f hf
   rw[←AddMonoidAlgebra.sum_coeff_single f,Finsupp.sum]
   refine(Algebra.adjoin C _).sum_mem fun p hp=> ?_
   have⟨h1,h2⟩:=hf p hp
   let a:=(-(p.1+p.2)).toNat
   let b:=p.1.toNat
   have ha:(a:ℤ)= -(p.1+p.2):=Int.toNat_of_nonneg (by omega)
   have hb:(b:ℤ)=p.1:=Int.toNat_of_nonneg h2
   have hsmul:AddMonoidAlgebra.single p (f.coeff p) =
     algebraMap C (Laur2 C) (f.coeff p)*(mon C 0 (-1)^a*mon C 1 (-1)^b):=by
    rw[mon_pow,mon_pow,mon_mul]
    have hfst:(a:ℤ)*0+(b:ℤ)*1=p.1:=by rw[hb];omega
    have hsnd:(a:ℤ)*(-1)+(b:ℤ)*(-1)=p.2:=by rw[ha,hb];omega
    rw[hfst,hsnd]
    change AddMonoidAlgebra.single p (f.coeff p) =
     AddMonoidAlgebra.single (0,0) (f.coeff p)*AddMonoidAlgebra.single (p.1,p.2) 1
    rw[AddMonoidAlgebra.single_mul_single,mul_one]
    congr 1;ext<;>simp
   rw[hsmul]
   exact(Algebra.adjoin C _).mul_mem ((Algebra.adjoin C _).algebraMap_mem _)
    ((Algebra.adjoin C _).mul_mem
     ((Algebra.adjoin C _).toSubring.pow_mem (Algebra.subset_adjoin (Set.mem_insert _ _)) _)
     ((Algebra.adjoin C _).toSubring.pow_mem (Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl)) _))
 · refine Algebra.adjoin_le ?_
   rintro _ (rfl | rfl)
   · exact mon_mem_A2 (by omega) le_rfl
   · exact mon_mem_A2 (by omega) (by omega)
instance instFiniteTypeA0:Algebra.FiniteType C (A0 C):=by
 rw[A0_eq_adjoin];exact Algebra.FiniteType.adjoin_of_finite (Set.toFinite _)
instance instFiniteTypeA1:Algebra.FiniteType C (A1 C):=by
 rw[A1_eq_adjoin];exact Algebra.FiniteType.adjoin_of_finite (Set.toFinite _)
instance instFiniteTypeA2:Algebra.FiniteType C (A2 C):=by
 rw[A2_eq_adjoin];exact Algebra.FiniteType.adjoin_of_finite (Set.toFinite _)
instance instIsNoetherianRingA0:IsNoetherianRing (A0 C):=Algebra.FiniteType.isNoetherianRing C (A0 C)
instance instIsNoetherianRingA1:IsNoetherianRing (A1 C):=Algebra.FiniteType.isNoetherianRing C (A1 C)
instance instIsNoetherianRingA2:IsNoetherianRing (A2 C):=Algebra.FiniteType.isNoetherianRing C (A2 C)
end Laur2Charts
section P2CohDef
structure IsAwayLoc{R S:Type*} [CommRing R] [CommRing S]
  {M N:Type*} [AddCommGroup M][AddCommGroup N][Module R M][Module S N]
  (i:R →+* S)(s:R)(f:M→N):Prop where
 map_smul:∀(a:R) (x:M),f (a•x)=i a•f x
 surj:∀y:N, ∃(n:ℕ) (x:M),f x=(i s)^n•y
 ker:∀x:M,f x=0→ ∃n:ℕ,s^n•x=0
structure P2Coh.{u,v} (C:Type u) [Field C] where
 M0:Type v
 M1:Type v
 M2:Type v
 M01:Type v
 M02:Type v
 M12:Type v
 M012:Type v
 [ag0:AddCommGroup M0]
 [ag1:AddCommGroup M1]
 [ag2:AddCommGroup M2]
 [ag01:AddCommGroup M01]
 [ag02:AddCommGroup M02]
 [ag12:AddCommGroup M12]
 [ag012:AddCommGroup M012]
 [modC0:Module C M0]
 [modC1:Module C M1]
 [modC2:Module C M2]
 [modC01:Module C M01]
 [modC02:Module C M02]
 [modC12:Module C M12]
 [modC012:Module C M012]
 [mod0:Module (A0 C) M0]
 [mod1:Module (A1 C) M1]
 [mod2:Module (A2 C) M2]
 [mod01:Module (A01 C) M01]
 [mod02:Module (A02 C) M02]
 [mod12:Module (A12 C) M12]
 [mod012:Module (Laur2 C) M012]
 [tower0:IsScalarTower C (A0 C) M0]
 [tower1:IsScalarTower C (A1 C) M1]
 [tower2:IsScalarTower C (A2 C) M2]
 [tower01:IsScalarTower C (A01 C) M01]
 [tower02:IsScalarTower C (A02 C) M02]
 [tower12:IsScalarTower C (A12 C) M12]
 [tower012:IsScalarTower C (Laur2 C) M012]
 [fin0:Module.Finite (A0 C) M0]
 [fin1:Module.Finite (A1 C) M1]
 [fin2:Module.Finite (A2 C) M2]
 r0_01:M0 →ₗ[C] M01
 r1_01:M1 →ₗ[C] M01
 r0_02:M0 →ₗ[C] M02
 r2_02:M2 →ₗ[C] M02
 r1_12:M1 →ₗ[C] M12
 r2_12:M2 →ₗ[C] M12
 r01_012:M01 →ₗ[C] M012
 r02_012:M02 →ₗ[C] M012
 r12_012:M12 →ₗ[C] M012
 loc0_01:IsAwayLoc (inc0_01 (C:=C)).toRingHom uA0 r0_01
 loc1_01:IsAwayLoc (inc1_01 (C:=C)).toRingHom uInvA1 r1_01
 loc0_02:IsAwayLoc (inc0_02 (C:=C)).toRingHom vA0 r0_02
 loc2_02:IsAwayLoc (inc2_02 (C:=C)).toRingHom vInvA2 r2_02
 loc1_12:IsAwayLoc (inc1_12 (C:=C)).toRingHom vuA1 r1_12
 loc2_12:IsAwayLoc (inc2_12 (C:=C)).toRingHom uvA2 r2_12
 loc01_012:IsAwayLoc (inc01_012 (C:=C)).toRingHom vA01 r01_012
 loc02_012:IsAwayLoc (inc02_012 (C:=C)).toRingHom uA02 r02_012
 loc12_012:IsAwayLoc (inc12_012 (C:=C)).toRingHom uInvA12 r12_012
 comm0:∀x:M0,r01_012 (r0_01 x)=r02_012 (r0_02 x)
 comm1:∀x:M1,r01_012 (r1_01 x)=r12_012 (r1_12 x)
 comm2:∀x:M2,r02_012 (r2_02 x)=r12_012 (r2_12 x)
attribute [instance] P2Coh.ag0 P2Coh.ag1 P2Coh.ag2 P2Coh.ag01 P2Coh.ag02 P2Coh.ag12 P2Coh.ag012
 P2Coh.modC0 P2Coh.modC1 P2Coh.modC2 P2Coh.modC01 P2Coh.modC02 P2Coh.modC12 P2Coh.modC012
 P2Coh.mod0 P2Coh.mod1 P2Coh.mod2 P2Coh.mod01 P2Coh.mod02 P2Coh.mod12 P2Coh.mod012
 P2Coh.tower0 P2Coh.tower1 P2Coh.tower2 P2Coh.tower01 P2Coh.tower02 P2Coh.tower12 P2Coh.tower012
 P2Coh.fin0 P2Coh.fin1 P2Coh.fin2
namespace P2Coh
variable{C:Type*} [Field C]
structure Hom(F G:P2Coh C) where
 f0:F.M0 →ₗ[A0 C] G.M0
 f1:F.M1 →ₗ[A1 C] G.M1
 f2:F.M2 →ₗ[A2 C] G.M2
 f01:F.M01 →ₗ[A01 C] G.M01
 f02:F.M02 →ₗ[A02 C] G.M02
 f12:F.M12 →ₗ[A12 C] G.M12
 f012:F.M012 →ₗ[Laur2 C] G.M012
 comm0_01:∀x,f01 (F.r0_01 x)=G.r0_01 (f0 x)
 comm1_01:∀x,f01 (F.r1_01 x)=G.r1_01 (f1 x)
 comm0_02:∀x,f02 (F.r0_02 x)=G.r0_02 (f0 x)
 comm2_02:∀x,f02 (F.r2_02 x)=G.r2_02 (f2 x)
 comm1_12:∀x,f12 (F.r1_12 x)=G.r1_12 (f1 x)
 comm2_12:∀x,f12 (F.r2_12 x)=G.r2_12 (f2 x)
 comm01_012:∀x,f012 (F.r01_012 x)=G.r01_012 (f01 x)
 comm02_012:∀x,f012 (F.r02_012 x)=G.r02_012 (f02 x)
 comm12_012:∀x,f012 (F.r12_012 x)=G.r12_012 (f12 x)
structure Hom.Surjective{F G:P2Coh C} (φ:Hom F G):Prop where
 s0:Function.Surjective φ.f0
 s1:Function.Surjective φ.f1
 s2:Function.Surjective φ.f2
 s01:Function.Surjective φ.f01
 s02:Function.Surjective φ.f02
 s12:Function.Surjective φ.f12
 s012:Function.Surjective φ.f012
lemma surj_of_awayLoc{R S:Type*} [CommRing R][CommRing S]
  {M₁ M₂ N₁ N₂:Type*} [AddCommGroup M₁][AddCommGroup M₂][AddCommGroup N₁][AddCommGroup N₂]
  [Module R M₁][Module R M₂][Module S N₁][Module S N₂]
  {i:R →+* S}{s:R}(his:IsUnit (i s))
  {r₁:M₁→N₁}{r₂:M₂→N₂}
  (_h1:IsAwayLoc i s r₁)(h2:IsAwayLoc i s r₂)
  {fM:M₁ →ₗ[R] M₂}{fN:N₁ →ₗ[S] N₂}
  (hcomm:∀x,fN (r₁ x)=r₂ (fM x))
  (hsurj:Function.Surjective fM):
  Function.Surjective fN:=by
 intro y
 obtain⟨n,x₂,hx₂⟩:=h2.surj y
 obtain⟨x₁,rfl⟩:=hsurj x₂
 obtain⟨us,hus⟩:=his
 refine⟨((us⁻¹:Sˣ):S)^n•r₁ x₁, ?_⟩
 rw[map_smul,hcomm,hx₂,smul_smul, ←mul_pow, ←hus,Units.inv_mul,one_pow,one_smul]
lemma Hom.surjective_of_charts{F G:P2Coh C}(φ:Hom F G)
  (h0:Function.Surjective φ.f0)(h1:Function.Surjective φ.f1)(h2:Function.Surjective φ.f2):
  φ.Surjective:=by
 have h01:Function.Surjective φ.f01:=
  surj_of_awayLoc (uUnit01 (C:=C)).isUnit F.loc0_01 G.loc0_01 φ.comm0_01 h0
 have h02:Function.Surjective φ.f02:=
  surj_of_awayLoc (vUnit02 (C:=C)).isUnit F.loc0_02 G.loc0_02 φ.comm0_02 h0
 have h12:Function.Surjective φ.f12:=
  surj_of_awayLoc (vuUnit12 (C:=C)).isUnit F.loc1_12 G.loc1_12 φ.comm1_12 h1
 have h012:Function.Surjective φ.f012:=
  surj_of_awayLoc (vUnit012 (C:=C)).isUnit F.loc01_012 G.loc01_012 φ.comm01_012 h01
 exact⟨h0,h1,h2,h01,h02,h12,h012⟩
private def kerRes{C R S:Type*} [Field C][CommRing R][CommRing S]
  {M₁ M₂ N₁ N₂:Type*} [AddCommGroup M₁][AddCommGroup M₂][AddCommGroup N₁][AddCommGroup N₂]
  [Module C M₁][Module C M₂][Module C N₁][Module C N₂]
  [Module R M₁][Module R M₂][Module S N₁][Module S N₂]
  [Algebra C R][Algebra C S]
  [IsScalarTower C R M₁][IsScalarTower C S N₁]
  (r₁:M₁ →ₗ[C] N₁)(r₂:M₂ →ₗ[C] N₂)
  (fM:M₁ →ₗ[R] M₂)(fN:N₁ →ₗ[S] N₂)
  (hcomm:∀x,fN (r₁ x)=r₂ (fM x)):
  LinearMap.ker fM →ₗ[C] LinearMap.ker fN where
 toFun x:=⟨r₁ x.1,by rw[LinearMap.mem_ker,hcomm,LinearMap.mem_ker.mp x.2,map_zero]⟩
 map_add' x y:=Subtype.ext (map_add r₁ x.1 y.1)
 map_smul' c x:=Subtype.ext (map_smul r₁ c x.1)
lemma ker_awayLoc{C R S:Type*} [Field C][CommRing R][CommRing S]
  {M₁ M₂ N₁ N₂:Type*} [AddCommGroup M₁][AddCommGroup M₂][AddCommGroup N₁][AddCommGroup N₂]
  [Module C M₁][Module C M₂][Module C N₁][Module C N₂]
  [Module R M₁][Module R M₂][Module S N₁][Module S N₂]
  [Algebra C R][Algebra C S]
  [IsScalarTower C R M₁][IsScalarTower C S N₁]
  {i:R →+* S}{s:R}
  {r₁:M₁ →ₗ[C] N₁}{r₂:M₂ →ₗ[C] N₂}
  (h1:IsAwayLoc i s r₁)(h2:IsAwayLoc i s r₂)
  {fM:M₁ →ₗ[R] M₂}{fN:N₁ →ₗ[S] N₂}
  (hcomm:∀x,fN (r₁ x)=r₂ (fM x)):
  IsAwayLoc i s (kerRes r₁ r₂ fM fN hcomm):=by
 refine⟨fun a x=>Subtype.ext (h1.map_smul a x.1),fun y=> ?_,fun x hx=> ?_⟩
 · obtain⟨n,x,hx⟩:=h1.surj y.1
   have h0:r₂ (fM x)=0:=by rw[←hcomm,hx,map_smul,LinearMap.mem_ker.mp y.2,smul_zero]
   obtain⟨m,hm⟩:=h2.ker (fM x) h0
   refine⟨m+n,⟨s^m•x,by rw[LinearMap.mem_ker,map_smul,hm]⟩,Subtype.ext ?_⟩
   change r₁ (s^m•x)=(i s)^(m+n)•y.1
   rw[h1.map_smul,map_pow,hx,smul_smul, ←pow_add]
 · obtain⟨n,hn⟩:=h1.ker x.1 (congr_arg Subtype.val hx)
   exact⟨n,Subtype.ext hn⟩
def kerCoh{F G:P2Coh C}(φ:Hom F G):P2Coh C where
 M0:=LinearMap.ker φ.f0
 M1:=LinearMap.ker φ.f1
 M2:=LinearMap.ker φ.f2
 M01:=LinearMap.ker φ.f01
 M02:=LinearMap.ker φ.f02
 M12:=LinearMap.ker φ.f12
 M012:=LinearMap.ker φ.f012
 fin0:=Module.Finite.iff_fg.mpr (IsNoetherian.noetherian (LinearMap.ker φ.f0))
 fin1:=Module.Finite.iff_fg.mpr (IsNoetherian.noetherian (LinearMap.ker φ.f1))
 fin2:=Module.Finite.iff_fg.mpr (IsNoetherian.noetherian (LinearMap.ker φ.f2))
 r0_01:=kerRes F.r0_01 G.r0_01 φ.f0 φ.f01 φ.comm0_01
 r1_01:=kerRes F.r1_01 G.r1_01 φ.f1 φ.f01 φ.comm1_01
 r0_02:=kerRes F.r0_02 G.r0_02 φ.f0 φ.f02 φ.comm0_02
 r2_02:=kerRes F.r2_02 G.r2_02 φ.f2 φ.f02 φ.comm2_02
 r1_12:=kerRes F.r1_12 G.r1_12 φ.f1 φ.f12 φ.comm1_12
 r2_12:=kerRes F.r2_12 G.r2_12 φ.f2 φ.f12 φ.comm2_12
 r01_012:=kerRes F.r01_012 G.r01_012 φ.f01 φ.f012 φ.comm01_012
 r02_012:=kerRes F.r02_012 G.r02_012 φ.f02 φ.f012 φ.comm02_012
 r12_012:=kerRes F.r12_012 G.r12_012 φ.f12 φ.f012 φ.comm12_012
 loc0_01:=ker_awayLoc F.loc0_01 G.loc0_01 φ.comm0_01
 loc1_01:=ker_awayLoc F.loc1_01 G.loc1_01 φ.comm1_01
 loc0_02:=ker_awayLoc F.loc0_02 G.loc0_02 φ.comm0_02
 loc2_02:=ker_awayLoc F.loc2_02 G.loc2_02 φ.comm2_02
 loc1_12:=ker_awayLoc F.loc1_12 G.loc1_12 φ.comm1_12
 loc2_12:=ker_awayLoc F.loc2_12 G.loc2_12 φ.comm2_12
 loc01_012:=ker_awayLoc F.loc01_012 G.loc01_012 φ.comm01_012
 loc02_012:=ker_awayLoc F.loc02_012 G.loc02_012 φ.comm02_012
 loc12_012:=ker_awayLoc F.loc12_012 G.loc12_012 φ.comm12_012
 comm0:=fun x=>Subtype.ext (F.comm0 x.1)
 comm1:=fun x=>Subtype.ext (F.comm1 x.1)
 comm2:=fun x=>Subtype.ext (F.comm2 x.1)
def kerIncl{F G:P2Coh C}(φ:Hom F G):Hom (kerCoh φ) F where
 f0:=(LinearMap.ker φ.f0).subtype
 f1:=(LinearMap.ker φ.f1).subtype
 f2:=(LinearMap.ker φ.f2).subtype
 f01:=(LinearMap.ker φ.f01).subtype
 f02:=(LinearMap.ker φ.f02).subtype
 f12:=(LinearMap.ker φ.f12).subtype
 f012:=(LinearMap.ker φ.f012).subtype
 comm0_01:=fun _=>rfl
 comm1_01:=fun _=>rfl
 comm0_02:=fun _=>rfl
 comm2_02:=fun _=>rfl
 comm1_12:=fun _=>rfl
 comm2_12:=fun _=>rfl
 comm01_012:=fun _=>rfl
 comm02_012:=fun _=>rfl
 comm12_012:=fun _=>rfl
structure SES(A B D:P2Coh C) where
 ι:Hom A B
 π:Hom B D
 inj0:Function.Injective ι.f0
 inj1:Function.Injective ι.f1
 inj2:Function.Injective ι.f2
 inj01:Function.Injective ι.f01
 inj02:Function.Injective ι.f02
 inj12:Function.Injective ι.f12
 inj012:Function.Injective ι.f012
 surj0:Function.Surjective π.f0
 surj1:Function.Surjective π.f1
 surj2:Function.Surjective π.f2
 surj01:Function.Surjective π.f01
 surj02:Function.Surjective π.f02
 surj12:Function.Surjective π.f12
 surj012:Function.Surjective π.f012
 exact0:∀x,π.f0 x=0↔x∈Set.range ι.f0
 exact1:∀x,π.f1 x=0↔x∈Set.range ι.f1
 exact2:∀x,π.f2 x=0↔x∈Set.range ι.f2
 exact01:∀x,π.f01 x=0↔x∈Set.range ι.f01
 exact02:∀x,π.f02 x=0↔x∈Set.range ι.f02
 exact12:∀x,π.f12 x=0↔x∈Set.range ι.f12
 exact012:∀x,π.f012 x=0↔x∈Set.range ι.f012
def sesOfSurj{F G:P2Coh C}(φ:Hom F G)(hφ:φ.Surjective):SES (kerCoh φ) F G where
 ι:=kerIncl φ
 π:=φ
 inj0:=Subtype.val_injective
 inj1:=Subtype.val_injective
 inj2:=Subtype.val_injective
 inj01:=Subtype.val_injective
 inj02:=Subtype.val_injective
 inj12:=Subtype.val_injective
 inj012:=Subtype.val_injective
 surj0:=hφ.s0
 surj1:=hφ.s1
 surj2:=hφ.s2
 surj01:=hφ.s01
 surj02:=hφ.s02
 surj12:=hφ.s12
 surj012:=hφ.s012
 exact0:=fun x=>⟨fun h=>⟨⟨x,h⟩,rfl⟩,fun ⟨y,hy⟩=>hy ▸ y.2⟩
 exact1:=fun x=>⟨fun h=>⟨⟨x,h⟩,rfl⟩,fun ⟨y,hy⟩=>hy ▸ y.2⟩
 exact2:=fun x=>⟨fun h=>⟨⟨x,h⟩,rfl⟩,fun ⟨y,hy⟩=>hy ▸ y.2⟩
 exact01:=fun x=>⟨fun h=>⟨⟨x,h⟩,rfl⟩,fun ⟨y,hy⟩=>hy ▸ y.2⟩
 exact02:=fun x=>⟨fun h=>⟨⟨x,h⟩,rfl⟩,fun ⟨y,hy⟩=>hy ▸ y.2⟩
 exact12:=fun x=>⟨fun h=>⟨⟨x,h⟩,rfl⟩,fun ⟨y,hy⟩=>hy ▸ y.2⟩
 exact012:=fun x=>⟨fun h=>⟨⟨x,h⟩,rfl⟩,fun ⟨y,hy⟩=>hy ▸ y.2⟩
end P2Coh
end P2CohDef
section CechComplex
variable{C:Type*} [Field C]
namespace P2Coh
abbrev C0(F:P2Coh C):=F.M0×F.M1×F.M2
abbrev C1(F:P2Coh C):=F.M01×F.M02×F.M12
abbrev C2(F:P2Coh C):=F.M012
def d0(F:P2Coh C):C0 F →ₗ[C] C1 F where
 toFun x:=(F.r1_01 x.2.1-F.r0_01 x.1,F.r2_02 x.2.2-F.r0_02 x.1,F.r2_12 x.2.2-F.r1_12 x.2.1)
 map_add' x y:=by
  ext<;>dsimp<;>simp only[map_add]<;>abel
 map_smul' c x:=by
  ext<;>dsimp<;>simp only[map_smul,smul_sub]
def d1(F:P2Coh C):C1 F →ₗ[C] C2 F where
 toFun y:=F.r12_012 y.2.2-F.r02_012 y.2.1+F.r01_012 y.1
 map_add' x y:=by
  dsimp;simp only[map_add];abel
 map_smul' c x:=by
  dsimp;simp only[map_smul,smul_add,smul_sub]
lemma d1_d0(F:P2Coh C)(x:C0 F):d1 F (d0 F x)=0:=by
 dsimp[d0,d1]
 simp only[map_sub, ←F.comm0, ←F.comm1, ←F.comm2]
 abel
abbrev H0(F:P2Coh C):=LinearMap.ker (d0 F)
def B1(F:P2Coh C):Submodule C (LinearMap.ker (d1 F)):=
 (LinearMap.range (d0 F)).comap (LinearMap.ker (d1 F)).subtype
abbrev H1(F:P2Coh C):=LinearMap.ker (d1 F) ⧸ B1 F
abbrev H2(F:P2Coh C):=C2 F ⧸ LinearMap.range (d1 F)
def C0_map{F G:P2Coh C}(φ:Hom F G):C0 F →ₗ[C] C0 G where
 toFun x:=(φ.f0 x.1,φ.f1 x.2.1,φ.f2 x.2.2)
 map_add' _ _:=by ext<;>simp
 map_smul' c x:=by
  ext
  · exact(φ.f0.restrictScalars C).map_smul c x.1
  · exact(φ.f1.restrictScalars C).map_smul c x.2.1
  · exact(φ.f2.restrictScalars C).map_smul c x.2.2
def C1_map{F G:P2Coh C}(φ:Hom F G):C1 F →ₗ[C] C1 G where
 toFun y:=(φ.f01 y.1,φ.f02 y.2.1,φ.f12 y.2.2)
 map_add' _ _:=by ext<;>simp
 map_smul' c y:=by
  ext
  · exact(φ.f01.restrictScalars C).map_smul c y.1
  · exact(φ.f02.restrictScalars C).map_smul c y.2.1
  · exact(φ.f12.restrictScalars C).map_smul c y.2.2
def C2_map{F G:P2Coh C}(φ:Hom F G):C2 F →ₗ[C] C2 G:=
 φ.f012.restrictScalars C
lemma C1_map_d0{F G:P2Coh C}(φ:Hom F G)(x:C0 F):
  C1_map φ (d0 F x)=d0 G (C0_map φ x):=by
 ext<;>dsimp[C0_map,C1_map,d0]
 · rw[map_sub,φ.comm1_01,φ.comm0_01]
 · rw[map_sub,φ.comm2_02,φ.comm0_02]
 · rw[map_sub,φ.comm2_12,φ.comm1_12]
lemma C2_map_d1{F G:P2Coh C}(φ:Hom F G)(y:C1 F):
  C2_map φ (d1 F y)=d1 G (C1_map φ y):=by
 dsimp[C1_map,C2_map,d1]
 rw[map_add,map_sub,φ.comm12_012,φ.comm02_012,φ.comm01_012]
def H0_map{F G:P2Coh C}(φ:Hom F G):H0 F →ₗ[C] H0 G where
 toFun x:=⟨C0_map φ x.1,by rw[LinearMap.mem_ker, ←C1_map_d0,LinearMap.mem_ker.mp x.2,map_zero]⟩
 map_add' x y:=Subtype.ext (map_add (C0_map φ) x.1 y.1)
 map_smul' c x:=Subtype.ext (map_smul (C0_map φ) c x.1)
def Z1_map{F G:P2Coh C}(φ:Hom F G):LinearMap.ker (d1 F) →ₗ[C] LinearMap.ker (d1 G) where
 toFun y:=⟨C1_map φ y.1,by rw[LinearMap.mem_ker, ←C2_map_d1,LinearMap.mem_ker.mp y.2,map_zero]⟩
 map_add' x y:=Subtype.ext (map_add (C1_map φ) x.1 y.1)
 map_smul' c x:=Subtype.ext (map_smul (C1_map φ) c x.1)
def H1_map{F G:P2Coh C}(φ:Hom F G):H1 F →ₗ[C] H1 G:=
 Submodule.mapQ (B1 F) (B1 G) (Z1_map φ) (by
  rintro y ⟨x,hx⟩
  refine⟨C0_map φ x, ?_⟩
  change d0 G (C0_map φ x)=C1_map φ y.1
  rw[←C1_map_d0,hx];rfl)
def H2_map{F G:P2Coh C}(φ:Hom F G):H2 F →ₗ[C] H2 G:=
 Submodule.mapQ (LinearMap.range (d1 F)) (LinearMap.range (d1 G)) (C2_map φ) (by
  rintro _ ⟨y,rfl⟩
  exact⟨C1_map φ y,(C2_map_d1 φ y).symm⟩)
section LongExact
variable{A B D:P2Coh C}(E:SES A B D)
lemma C0_inj:Function.Injective (C0_map E.ι):=fun x y h=>by
 ext
 · exact E.inj0 (congr_arg Prod.fst h)
 · exact E.inj1 (congr_arg (fun p=>p.2.1) h)
 · exact E.inj2 (congr_arg (fun p=>p.2.2) h)
lemma C1_inj:Function.Injective (C1_map E.ι):=fun x y h=>by
 ext
 · exact E.inj01 (congr_arg Prod.fst h)
 · exact E.inj02 (congr_arg (fun p=>p.2.1) h)
 · exact E.inj12 (congr_arg (fun p=>p.2.2) h)
lemma C2_inj:Function.Injective (C2_map E.ι):=E.inj012
lemma C0_surj:Function.Surjective (C0_map E.π):=fun z=>by
 obtain⟨x0,hx0⟩:=E.surj0 z.1
 obtain⟨x1,hx1⟩:=E.surj1 z.2.1
 obtain⟨x2,hx2⟩:=E.surj2 z.2.2
 exact⟨(x0,x1,x2),by ext<;>assumption⟩
lemma C1_surj:Function.Surjective (C1_map E.π):=fun z=>by
 obtain⟨x01,hx01⟩:=E.surj01 z.1
 obtain⟨x02,hx02⟩:=E.surj02 z.2.1
 obtain⟨x12,hx12⟩:=E.surj12 z.2.2
 exact⟨(x01,x02,x12),by ext<;>assumption⟩
lemma C2_surj:Function.Surjective (C2_map E.π):=E.surj012
lemma C0_exact(x:C0 B):C0_map E.π x=0↔x∈Set.range (C0_map E.ι):=by
 constructor
 · intro h
   obtain⟨a0,ha0⟩:=(E.exact0 x.1).mp (congr_arg Prod.fst h)
   obtain⟨a1,ha1⟩:=(E.exact1 x.2.1).mp (congr_arg (fun p=>p.2.1) h)
   obtain⟨a2,ha2⟩:=(E.exact2 x.2.2).mp (congr_arg (fun p=>p.2.2) h)
   exact⟨(a0,a1,a2),by ext<;>assumption⟩
 · rintro ⟨a,rfl⟩
   ext
   · exact(E.exact0 _).mpr ⟨a.1,rfl⟩
   · exact(E.exact1 _).mpr ⟨a.2.1,rfl⟩
   · exact(E.exact2 _).mpr ⟨a.2.2,rfl⟩
lemma C1_exact(y:C1 B):C1_map E.π y=0↔y∈Set.range (C1_map E.ι):=by
 constructor
 · intro h
   obtain⟨a01,ha01⟩:=(E.exact01 y.1).mp (congr_arg Prod.fst h)
   obtain⟨a02,ha02⟩:=(E.exact02 y.2.1).mp (congr_arg (fun p=>p.2.1) h)
   obtain⟨a12,ha12⟩:=(E.exact12 y.2.2).mp (congr_arg (fun p=>p.2.2) h)
   exact⟨(a01,a02,a12),by ext<;>assumption⟩
 · rintro ⟨a,rfl⟩
   ext
   · exact(E.exact01 _).mpr ⟨a.1,rfl⟩
   · exact(E.exact02 _).mpr ⟨a.2.1,rfl⟩
   · exact(E.exact12 _).mpr ⟨a.2.2,rfl⟩
lemma C2_exact(z:C2 B):C2_map E.π z=0↔z∈Set.range (C2_map E.ι):=E.exact012 z
private lemma delta0_spec(z:H0 D):
  ∃a:LinearMap.ker (d1 A), ∃b:C0 B,C0_map E.π b=z.1∧C1_map E.ι a.1=d0 B b:=by
 obtain⟨b,hb⟩:=C0_surj E z.1
 have hπd:C1_map E.π (d0 B b)=0:=by rw[C1_map_d0,hb,LinearMap.mem_ker.mp z.2]
 obtain⟨a,ha⟩:=(C1_exact E _).mp hπd
 have hda:d1 A a=0:=C2_inj E (by rw[map_zero,C2_map_d1,ha,d1_d0])
 exact⟨⟨a,hda⟩,b,hb,ha⟩
private lemma delta0_wellDef{z:H0 D}{a₁ a₂:LinearMap.ker (d1 A)}{b₁ b₂:C0 B}
  (hb₁:C0_map E.π b₁=z.1)(ha₁:C1_map E.ι a₁.1=d0 B b₁)
  (hb₂:C0_map E.π b₂=z.1)(ha₂:C1_map E.ι a₂.1=d0 B b₂):
  Submodule.Quotient.mk (p:=B1 A) a₁=Submodule.Quotient.mk (p:=B1 A) a₂:=by
 rw[Submodule.Quotient.eq]
 have hdiff:C0_map E.π (b₁-b₂)=0:=by rw[map_sub,hb₁,hb₂,sub_self]
 obtain⟨c,hc⟩:=(C0_exact E _).mp hdiff
 refine⟨c,C1_inj E ?_⟩
 change C1_map E.ι (d0 A c)=C1_map E.ι (a₁.1-a₂.1)
 rw[C1_map_d0,hc,map_sub,map_sub,ha₁,ha₂]
def delta0:H0 D →ₗ[C] H1 A where
 toFun z:=Submodule.Quotient.mk (p:=B1 A) (delta0_spec E z).choose
 map_add' z₁ z₂:=by
  obtain⟨b₁,hb₁,ha₁⟩:=(delta0_spec E z₁).choose_spec
  obtain⟨b₂,hb₂,ha₂⟩:=(delta0_spec E z₂).choose_spec
  obtain⟨b₁₂,hb₁₂,ha₁₂⟩:=(delta0_spec E (z₁+z₂)).choose_spec
  rw[←Submodule.Quotient.mk_add]
  exact delta0_wellDef E (b₂:=b₁+b₂) hb₁₂ ha₁₂ (by rw[map_add,hb₁,hb₂];rfl) (by
   change C1_map E.ι ((delta0_spec E z₁).choose.1+(delta0_spec E z₂).choose.1)=_
   rw[map_add,map_add,ha₁,ha₂])
 map_smul' c z:=by
  obtain⟨b,hb,ha⟩:=(delta0_spec E z).choose_spec
  obtain⟨bc,hbc,hac⟩:=(delta0_spec E (c•z)).choose_spec
  dsimp only[RingHom.id_apply]
  rw[←Submodule.Quotient.mk_smul]
  exact delta0_wellDef E (b₂:=c•b) hbc hac (by rw[map_smul,hb];rfl) (by
   change C1_map E.ι (c•(delta0_spec E z).choose.1)=_
   rw[map_smul,map_smul,ha])
lemma delta0_eq{z:H0 D}{a:LinearMap.ker (d1 A)}{b:C0 B}
  (hb:C0_map E.π b=z.1)(ha:C1_map E.ι a.1=d0 B b):
  delta0 E z=Submodule.Quotient.mk (p:=B1 A) a:=by
 obtain⟨b₀,hb₀,ha₀⟩:=(delta0_spec E z).choose_spec
 exact delta0_wellDef E hb₀ ha₀ hb ha
private lemma delta1_spec(z:LinearMap.ker (d1 D)):
  ∃a:C2 A, ∃b:C1 B,C1_map E.π b=z.1∧C2_map E.ι a=d1 B b:=by
 obtain⟨b,hb⟩:=C1_surj E z.1
 have hπd:C2_map E.π (d1 B b)=0:=by rw[C2_map_d1,hb,LinearMap.mem_ker.mp z.2]
 obtain⟨a,ha⟩:=(C2_exact E _).mp hπd
 exact⟨a,b,hb,ha⟩
private lemma delta1_wellDef{z₁ z₂:LinearMap.ker (d1 D)}(hz:z₁-z₂∈B1 D)
  {a₁ a₂:C2 A}{b₁ b₂:C1 B}
  (hb₁:C1_map E.π b₁=z₁.1)(ha₁:C2_map E.ι a₁=d1 B b₁)
  (hb₂:C1_map E.π b₂=z₂.1)(ha₂:C2_map E.ι a₂=d1 B b₂):
  Submodule.Quotient.mk (p:=LinearMap.range (d1 A)) a₁ =
   Submodule.Quotient.mk (p:=LinearMap.range (d1 A)) a₂:=by
 rw[Submodule.Quotient.eq]
 obtain⟨wD,hwD⟩:=hz
 obtain⟨wB,hwB⟩:=C0_surj E wD
 have hdiff:C1_map E.π (b₁-b₂-d0 B wB)=0:=by
  rw[map_sub,map_sub,hb₁,hb₂,C1_map_d0,hwB]
  change z₁.1-z₂.1-d0 D wD=0
  rw[hwD];exact sub_self _
 obtain⟨c,hc⟩:=(C1_exact E _).mp hdiff
 refine⟨c,C2_inj E ?_⟩
 rw[C2_map_d1,hc,map_sub,map_sub,d1_d0,sub_zero,map_sub,ha₁,ha₂]
private def delta1_pre:LinearMap.ker (d1 D) →ₗ[C] H2 A where
 toFun z:=Submodule.Quotient.mk (p:=LinearMap.range (d1 A)) (delta1_spec E z).choose
 map_add' z₁ z₂:=by
  obtain⟨b₁,hb₁,ha₁⟩:=(delta1_spec E z₁).choose_spec
  obtain⟨b₂,hb₂,ha₂⟩:=(delta1_spec E z₂).choose_spec
  obtain⟨b₁₂,hb₁₂,ha₁₂⟩:=(delta1_spec E (z₁+z₂)).choose_spec
  rw[←Submodule.Quotient.mk_add]
  exact delta1_wellDef E (b₂:=b₁+b₂) (by rw[sub_self];exact(B1 D).zero_mem) hb₁₂ ha₁₂
   (by rw[map_add,hb₁,hb₂];rfl) (by rw[map_add,map_add,ha₁,ha₂])
 map_smul' c z:=by
  obtain⟨b,hb,ha⟩:=(delta1_spec E z).choose_spec
  obtain⟨bc,hbc,hac⟩:=(delta1_spec E (c•z)).choose_spec
  dsimp only[RingHom.id_apply]
  rw[←Submodule.Quotient.mk_smul]
  exact delta1_wellDef E (b₂:=c•b) (by rw[sub_self];exact(B1 D).zero_mem) hbc hac
   (by rw[map_smul,hb];rfl) (by rw[map_smul,map_smul,ha])
def delta1:H1 D →ₗ[C] H2 A:=
 Submodule.liftQ (B1 D) (delta1_pre E) (by
  intro z hz
  obtain⟨b,hb,ha⟩:=(delta1_spec E z).choose_spec
  have h0:=delta1_wellDef E (z₁:=z) (z₂:=0) (a₂:=0) (b₂:=0)
   (by simpa using hz) hb ha (map_zero _) (by simp)
  exact(LinearMap.mem_ker (f:=delta1_pre E)).mpr (by simpa[delta1_pre] using h0))
lemma delta1_eq{z:LinearMap.ker (d1 D)}{a:C2 A}{b:C1 B}
  (hb:C1_map E.π b=z.1)(ha:C2_map E.ι a=d1 B b):
  delta1 E (Submodule.Quotient.mk z)=Submodule.Quotient.mk a:=by
 change Submodule.Quotient.mk (delta1_spec E z).choose=Submodule.Quotient.mk a
 obtain⟨b₀,hb₀,ha₀⟩:=(delta1_spec E z).choose_spec
 exact delta1_wellDef E (by rw[sub_self];exact(B1 D).zero_mem) hb₀ ha₀ hb ha
lemma H0_ι_inj:Function.Injective (H0_map E.ι):=fun _x _y h=>
 Subtype.ext (C0_inj E (congr_arg Subtype.val h))
lemma exact_H0B:LinearMap.ker (H0_map E.π)=LinearMap.range (H0_map E.ι):=by
 ext x;simp only[LinearMap.mem_ker,LinearMap.mem_range]
 constructor
 · intro h
   obtain⟨a,ha⟩:=(C0_exact E x.1).mp (congr_arg Subtype.val h)
   have ha0:d0 A a=0:=C1_inj E (by rw[map_zero,C1_map_d0,ha,LinearMap.mem_ker.mp x.2])
   exact⟨⟨a,ha0⟩,Subtype.ext ha⟩
 · rintro ⟨a,rfl⟩
   exact Subtype.ext ((C0_exact E _).mpr ⟨a.1,rfl⟩)
lemma exact_H0D:LinearMap.ker (delta0 E)=LinearMap.range (H0_map E.π):=by
 ext z;simp only[LinearMap.mem_ker,LinearMap.mem_range]
 constructor
 · intro h
   obtain⟨b,hb,ha⟩:=(delta0_spec E z).choose_spec
   have hmem:(delta0_spec E z).choose∈B1 A:=(Submodule.Quotient.mk_eq_zero (B1 A)).mp h
   obtain⟨a0,ha0⟩:=hmem
   refine⟨⟨b-C0_map E.ι a0, ?_⟩,Subtype.ext ?_⟩
   · rw[LinearMap.mem_ker,map_sub, ←C1_map_d0, ←ha]
     have ha0':d0 A a0=(delta0_spec E z).choose.1:=ha0
     rw[ha0',sub_self]
   · change C0_map E.π (b-C0_map E.ι a0)=z.1
     rw[map_sub,hb,(C0_exact E _).mpr ⟨a0,rfl⟩,sub_zero]
 · rintro ⟨b,rfl⟩
   rw[delta0_eq E (a:=0) (b:=b.1) rfl (by rw[ZeroMemClass.coe_zero,map_zero,LinearMap.mem_ker.mp b.2])]
   rfl
lemma exact_H1A:LinearMap.ker (H1_map E.ι)=LinearMap.range (delta0 E):=by
 ext q;obtain⟨a,rfl⟩:=Submodule.Quotient.mk_surjective _ q
 simp only[LinearMap.mem_ker,LinearMap.mem_range]
 constructor
 · intro h
   have hmem:Z1_map E.ι a∈B1 B:=(Submodule.Quotient.mk_eq_zero (B1 B)).mp h
   obtain⟨b,hb⟩:=hmem
   have hdz:d0 D (C0_map E.π b)=0:=by
    rw[←C1_map_d0,hb]
    exact(C1_exact E _).mpr ⟨a.1,rfl⟩
   exact⟨⟨C0_map E.π b,hdz⟩,delta0_eq E rfl hb.symm⟩
 · rintro ⟨z,hz⟩
   obtain⟨b,hb,ha⟩:=(delta0_spec E z).choose_spec
   rw[←hz]
   change Submodule.Quotient.mk (Z1_map E.ι (delta0_spec E z).choose)=0
   rw[Submodule.Quotient.mk_eq_zero]
   exact⟨b,ha.symm⟩
lemma exact_H1B:LinearMap.ker (H1_map E.π)=LinearMap.range (H1_map E.ι):=by
 ext q;obtain⟨b,rfl⟩:=Submodule.Quotient.mk_surjective _ q
 simp only[LinearMap.mem_ker,LinearMap.mem_range]
 constructor
 · intro h
   have hmem:Z1_map E.π b∈B1 D:=(Submodule.Quotient.mk_eq_zero (B1 D)).mp h
   obtain⟨wD,hwD⟩:=hmem
   obtain⟨wB,hwB⟩:=C0_surj E wD
   have hπ0:C1_map E.π (b.1-d0 B wB)=0:=by
    rw[map_sub,C1_map_d0,hwB,hwD];exact sub_self _
   obtain⟨a,ha⟩:=(C1_exact E _).mp hπ0
   have hda:d1 A a=0:=C2_inj E (by rw[map_zero,C2_map_d1,ha,map_sub,LinearMap.mem_ker.mp b.2,d1_d0,sub_self])
   refine⟨Submodule.Quotient.mk ⟨a,hda⟩, ?_⟩
   change Submodule.Quotient.mk (Z1_map E.ι ⟨a,hda⟩)=Submodule.Quotient.mk b
   rw[Submodule.Quotient.eq]
   refine⟨-wB, ?_⟩
   change d0 B (-wB)=C1_map E.ι a-b.1
   rw[ha,map_neg];abel
 · rintro ⟨qA,hqA⟩
   obtain⟨a,rfl⟩:=Submodule.Quotient.mk_surjective _ qA
   rw[←hqA]
   change Submodule.Quotient.mk (Z1_map E.π (Z1_map E.ι a))=0
   rw[Submodule.Quotient.mk_eq_zero]
   exact⟨0,by rw[map_zero];exact((C1_exact E _).mpr ⟨a.1,rfl⟩).symm⟩
lemma exact_H1D:LinearMap.ker (delta1 E)=LinearMap.range (H1_map E.π):=by
 ext q;obtain⟨z,rfl⟩:=Submodule.Quotient.mk_surjective _ q
 simp only[LinearMap.mem_ker,LinearMap.mem_range]
 constructor
 · intro h
   obtain⟨b,hb,ha⟩:=(delta1_spec E z).choose_spec
   have hmem:(delta1_spec E z).choose∈LinearMap.range (d1 A):=
    (Submodule.Quotient.mk_eq_zero _).mp h
   obtain⟨a1,ha1⟩:=hmem
   have hdb:d1 B (b-C1_map E.ι a1)=0:=by
    rw[map_sub, ←C2_map_d1,ha1,ha,sub_self]
   refine⟨Submodule.Quotient.mk ⟨b-C1_map E.ι a1,hdb⟩, ?_⟩
   change Submodule.Quotient.mk (Z1_map E.π ⟨b-C1_map E.ι a1,hdb⟩)=Submodule.Quotient.mk z
   congr 1;apply Subtype.ext
   change C1_map E.π (b-C1_map E.ι a1)=z.1
   rw[map_sub,hb,(C1_exact E _).mpr ⟨a1,rfl⟩,sub_zero]
 · rintro ⟨qB,hqB⟩
   obtain⟨b,rfl⟩:=Submodule.Quotient.mk_surjective _ qB
   rw[←hqB]
   change delta1 E (Submodule.Quotient.mk (Z1_map E.π b))=0
   rw[delta1_eq E (a:=0) (b:=b.1) rfl (by rw[map_zero,LinearMap.mem_ker.mp b.2])]
   rfl
lemma exact_H2A:LinearMap.ker (H2_map E.ι)=LinearMap.range (delta1 E):=by
 ext q;obtain⟨a,rfl⟩:=Submodule.Quotient.mk_surjective _ q
 simp only[LinearMap.mem_ker,LinearMap.mem_range]
 constructor
 · intro h
   have hmem:C2_map E.ι a∈LinearMap.range (d1 B):=(Submodule.Quotient.mk_eq_zero _).mp h
   obtain⟨b,hb⟩:=hmem
   have hdz:d1 D (C1_map E.π b)=0:=by rw[←C2_map_d1,hb];exact(C2_exact E _).mpr ⟨a,rfl⟩
   exact⟨Submodule.Quotient.mk ⟨C1_map E.π b,hdz⟩,delta1_eq E rfl hb.symm⟩
 · rintro ⟨qD,hqD⟩
   obtain⟨z,rfl⟩:=Submodule.Quotient.mk_surjective _ qD
   obtain⟨b,hb,ha⟩:=(delta1_spec E z).choose_spec
   rw[←hqD]
   change Submodule.Quotient.mk (C2_map E.ι (delta1_spec E z).choose)=0
   rw[Submodule.Quotient.mk_eq_zero]
   exact⟨b,ha.symm⟩
lemma exact_H2B:LinearMap.ker (H2_map E.π)=LinearMap.range (H2_map E.ι):=by
 ext q;obtain⟨b,rfl⟩:=Submodule.Quotient.mk_surjective _ q
 simp only[LinearMap.mem_ker,LinearMap.mem_range]
 constructor
 · intro h
   have hmem:C2_map E.π b∈LinearMap.range (d1 D):=(Submodule.Quotient.mk_eq_zero _).mp h
   obtain⟨wD,hwD⟩:=hmem
   obtain⟨wB,hwB⟩:=C1_surj E wD
   have hπ0:C2_map E.π (b-d1 B wB)=0:=by rw[map_sub,C2_map_d1,hwB,hwD,sub_self]
   obtain⟨a,ha⟩:=(C2_exact E _).mp hπ0
   refine⟨Submodule.Quotient.mk a, ?_⟩
   change Submodule.Quotient.mk (C2_map E.ι a)=Submodule.Quotient.mk b
   rw[Submodule.Quotient.eq]
   exact⟨-wB,by rw[ha,map_neg];abel⟩
 · rintro ⟨qA,hqA⟩
   obtain⟨a,rfl⟩:=Submodule.Quotient.mk_surjective _ qA
   rw[←hqA]
   change Submodule.Quotient.mk (C2_map E.π (C2_map E.ι a))=0
   rw[Submodule.Quotient.mk_eq_zero]
   exact⟨0,by rw[map_zero];exact((C2_exact E _).mpr ⟨a,rfl⟩).symm⟩
lemma H2_π_surj:Function.Surjective (H2_map E.π):=by
 intro q;obtain⟨z,rfl⟩:=Submodule.Quotient.mk_surjective _ q
 obtain⟨b,rfl⟩:=C2_surj E z
 exact⟨Submodule.Quotient.mk b,rfl⟩
lemma finiteDimensional_of_exact{U V W:Type*} [AddCommGroup U][AddCommGroup V][AddCommGroup W]
  [Module C U][Module C V][Module C W][FiniteDimensional C U][FiniteDimensional C W]
  (f:U →ₗ[C] V)(g:V →ₗ[C] W)(hex:LinearMap.ker g=LinearMap.range f):
  FiniteDimensional C V:=by
 have hsurj:Function.Surjective f.rangeRestrict:=fun ⟨_,x,hx⟩=>⟨x,Subtype.ext hx⟩
 have:FiniteDimensional C (LinearMap.ker g):=by
  rw[hex];exact Module.Finite.of_surjective f.rangeRestrict hsurj
 have:FiniteDimensional C (V ⧸ LinearMap.ker g):=
  FiniteDimensional.of_injective (Submodule.liftQ (LinearMap.ker g) g le_rfl)
   (LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot (LinearMap.ker g) g le_rfl le_rfl))
 exact Module.Finite.of_submodule_quotient (LinearMap.ker g)
def chi(F:P2Coh C):ℤ:=
 (Module.finrank C (H0 F):ℤ)-(Module.finrank C (H1 F):ℤ)+(Module.finrank C (H2 F):ℤ)
private lemma rank_nullity_int{U V:Type*} [AddCommGroup U][AddCommGroup V]
  [Module C U][Module C V][FiniteDimensional C U](f:U →ₗ[C] V):
  (Module.finrank C (LinearMap.range f):ℤ)+(Module.finrank C (LinearMap.ker f):ℤ) =
   (Module.finrank C U:ℤ):=by
 exact_mod_cast LinearMap.finrank_range_add_finrank_ker f
theorem chi_add_of_ses(E:SES A B D)
  [FiniteDimensional C (H0 A)][FiniteDimensional C (H1 A)][FiniteDimensional C (H2 A)]
  [FiniteDimensional C (H0 B)][FiniteDimensional C (H1 B)][FiniteDimensional C (H2 B)]
  [FiniteDimensional C (H0 D)][FiniteDimensional C (H1 D)][FiniteDimensional C (H2 D)]:
  chi B=chi A+chi D:=by
 have h1:=rank_nullity_int (H0_map E.ι)
 have h2:=rank_nullity_int (H0_map E.π)
 have h3:=rank_nullity_int (delta0 E)
 have h4:=rank_nullity_int (H1_map E.ι)
 have h5:=rank_nullity_int (H1_map E.π)
 have h6:=rank_nullity_int (delta1 E)
 have h7:=rank_nullity_int (H2_map E.ι)
 have h8:=rank_nullity_int (H2_map E.π)
 have hk1:Module.finrank C (LinearMap.ker (H0_map E.ι))=0:=by
  rw[LinearMap.ker_eq_bot.mpr (H0_ι_inj E)];exact finrank_bot C _
 have hr8:Module.finrank C (LinearMap.range (H2_map E.π))=Module.finrank C (H2 D):=by
  rw[LinearMap.range_eq_top.mpr (H2_π_surj E)];exact finrank_top C _
 rw[hk1,Nat.cast_zero,add_zero] at h1
 rw[exact_H0B E] at h2
 rw[exact_H0D E] at h3
 rw[exact_H1A E] at h4
 rw[exact_H1B E] at h5
 rw[exact_H1D E] at h6
 rw[exact_H2A E] at h7
 rw[exact_H2B E,hr8] at h8
 unfold chi
 omega
end LongExact
end P2Coh
end CechComplex
section SerreFiniteness
variable{C:Type*} [Field C]
def coneMod{C:Type*} [Field C](A:Subalgebra C (Laur2 C))(P Q:ℤ×ℤ→ Prop)
  (hA:∀a∈A, ∀p∈a.coeff.support,P p)
  (hact:∀p q,P p→Q q→Q (p+q)):
  Submodule A (Laur2 C) where
 carrier:={f:Laur2 C | ∀p∈f.coeff.support,Q p}
 add_mem':=fun hf hg p hp=>(Finset.mem_union.mp (Finsupp.support_add hp)).elim (hf p) (hg p)
 zero_mem':=fun p hp=>by simp at hp
 smul_mem':=fun a f hf p hp=>by
  have hmem:=AddMonoidAlgebra.support_coeff_mul_subset a.1 f hp
  rw[Finset.mem_add] at hmem
  obtain⟨x,hx,y,hy,rfl⟩:=hmem
  exact hact x y (hA a.1 a.2 x hx) (hf y hy)
private abbrev O_M0(C:Type*)[Field C]:Submodule (A0 C) (Laur2 C):=
 coneMod (A0 C) (fun p=>0≤p.1∧0≤p.2) (fun p=>0≤p.1∧0≤p.2)
  (fun _ ha=>ha) (fun _ _ hp hq=>⟨add_nonneg hp.1 hq.1,add_nonneg hp.2 hq.2⟩)
private abbrev O_M1(C:Type*)[Field C](m:ℤ):Submodule (A1 C) (Laur2 C):=
 coneMod (A1 C) (fun p=>p.1+p.2≤0∧0≤p.2) (fun p=>p.1+p.2≤ m∧0≤p.2)
  (fun _ ha=>ha) (fun _ _ hp hq=>⟨by dsimp;omega,add_nonneg hp.2 hq.2⟩)
private abbrev O_M2(C:Type*)[Field C](m:ℤ):Submodule (A2 C) (Laur2 C):=
 coneMod (A2 C) (fun p=>p.1+p.2≤0∧0≤p.1) (fun p=>p.1+p.2≤ m∧0≤p.1)
  (fun _ ha=>ha) (fun _ _ hp hq=>⟨by dsimp;omega,add_nonneg hp.2 hq.2⟩)
private abbrev O_M01(C:Type*)[Field C]:Submodule (A01 C) (Laur2 C):=
 coneMod (A01 C) (fun p=>0≤p.2) (fun p=>0≤p.2)
  (fun _ ha=>ha) (fun _ _=>add_nonneg)
private abbrev O_M02(C:Type*)[Field C]:Submodule (A02 C) (Laur2 C):=
 coneMod (A02 C) (fun p=>0≤p.1) (fun p=>0≤p.1)
  (fun _ ha=>ha) (fun _ _=>add_nonneg)
private abbrev O_M12(C:Type*)[Field C](m:ℤ):Submodule (A12 C) (Laur2 C):=
 coneMod (A12 C) (fun p=>p.1+p.2≤0) (fun p=>p.1+p.2≤ m)
  (fun _ ha=>ha) (fun _ _ hp hq=>by dsimp;omega)
private lemma cone_awayLoc{R S:Subalgebra C (Laur2 C)}(hRS:R≤S)
  {M:Submodule R (Laur2 C)}{N:Submodule S (Laur2 C)}(hMN:∀x:M,x.1∈N)
  (a b:ℤ)(hs:mon C a b∈R)
  (hsurj:∀y:N, ∃n:ℕ,mon C ((n:ℤ)*a) ((n:ℤ)*b)*y.1∈M):
  IsAwayLoc (Subalgebra.inclusion hRS).toRingHom ⟨mon C a b,hs⟩
   (fun x:M=>(⟨x.1,hMN x⟩:N)):=by
 refine⟨fun _ _=>rfl,fun y=> ?_,fun x hx=>⟨0,by
  rw[pow_zero,one_smul];exact Subtype.ext (congr_arg (Subtype.val:N→ Laur2 C) hx)⟩⟩
 obtain⟨n,hn⟩:=hsurj y
 refine⟨n,⟨mon C ((n:ℤ)*a) ((n:ℤ)*b)*y.1,hn⟩,Subtype.ext ?_⟩
 change mon C ((n:ℤ)*a) ((n:ℤ)*b)*y.1=(mon C a b)^n*y.1
 rw[mon_pow]
private lemma cone_awayLoc_top{R:Subalgebra C (Laur2 C)}
  {M:Submodule R (Laur2 C)}
  (a b:ℤ)(hs:mon C a b∈R)
  (hsurj:∀y:Laur2 C, ∃n:ℕ,mon C ((n:ℤ)*a) ((n:ℤ)*b)*y∈M):
  IsAwayLoc R.val.toRingHom ⟨mon C a b,hs⟩ (fun x:M=>x.1):=by
 refine⟨fun _ _=>rfl,fun y=> ?_,fun x hx=>⟨0,by rw[pow_zero,one_smul];exact Subtype.ext hx⟩⟩
 obtain⟨n,hn⟩:=hsurj y
 refine⟨n,⟨mon C ((n:ℤ)*a) ((n:ℤ)*b)*y,hn⟩, ?_⟩
 change mon C ((n:ℤ)*a) ((n:ℤ)*b)*y=(mon C a b)^n*y
 rw[mon_pow]
private lemma O_fin0(C:Type*)[Field C]:Module.Finite (A0 C) (O_M0 C):=by
 refine Module.Finite.of_surjective (LinearMap.toSpanSingleton (A0 C) (O_M0 C)
  ⟨mon C 0 0,fun p hp=>by
   have:=Finset.mem_singleton.mp (Finsupp.support_single_subset hp);rw[this];exact⟨le_rfl,le_rfl⟩⟩) ?_
 intro x;exact⟨⟨x.1,x.2⟩,Subtype.ext (by change x.1*1=x.1;exact mul_one x.1)⟩
private lemma O_fin1(C:Type*)[Field C](m:ℤ):Module.Finite (A1 C) (O_M1 C m):=by
 refine Module.Finite.of_surjective (LinearMap.toSpanSingleton (A1 C) (O_M1 C m)
  ⟨mon C m 0,fun p hp=>by
   have:=Finset.mem_singleton.mp (Finsupp.support_single_subset hp);rw[this];exact⟨by omega,le_rfl⟩⟩) ?_
 intro x
 have hmem:mon C (-m) 0*x.1∈A1 C:=by
  intro p hp
  have h1:=Finsupp.mem_support_iff.mp hp
  rw[mul_mon_coeff] at h1
  have h2:=x.2 (p.1-(-m),p.2-0) (Finsupp.mem_support_iff.mpr h1)
  dsimp at h2;exact⟨by omega,by omega⟩
 exact⟨⟨mon C (-m) 0*x.1,hmem⟩,Subtype.ext (by
  change (mon C (-m) 0*x.1)*mon C m 0=x.1
  rw[mul_comm (mon C (-m) 0),mul_assoc,mon_mul];simp[mon_zero_zero])⟩
private lemma O_fin2(C:Type*)[Field C](m:ℤ):Module.Finite (A2 C) (O_M2 C m):=by
 refine Module.Finite.of_surjective (LinearMap.toSpanSingleton (A2 C) (O_M2 C m)
  ⟨mon C 0 m,fun p hp=>by
   have:=Finset.mem_singleton.mp (Finsupp.support_single_subset hp);rw[this];exact⟨by omega,le_rfl⟩⟩) ?_
 intro x
 have hmem:mon C 0 (-m)*x.1∈A2 C:=by
  intro p hp
  have h1:=Finsupp.mem_support_iff.mp hp
  rw[mul_mon_coeff] at h1
  have h2:=x.2 (p.1-0,p.2-(-m)) (Finsupp.mem_support_iff.mpr h1)
  dsimp at h2;exact⟨by omega,by omega⟩
 exact⟨⟨mon C 0 (-m)*x.1,hmem⟩,Subtype.ext (by
  change (mon C 0 (-m)*x.1)*mon C 0 m=x.1
  rw[mul_comm (mon C 0 (-m)),mul_assoc,mon_mul];simp[mon_zero_zero])⟩
def O_P2(C:Type*)[Field C](m:ℤ):P2Coh C where
 M0:=O_M0 C
 M1:=O_M1 C m
 M2:=O_M2 C m
 M01:=O_M01 C
 M02:=O_M02 C
 M12:=O_M12 C m
 M012:=Laur2 C
 fin0:=O_fin0 C
 fin1:=O_fin1 C m
 fin2:=O_fin2 C m
 r0_01:={ toFun:=fun x=>⟨x.1,fun p hp=>(x.2 p hp).2⟩,map_add':=fun _ _=>rfl,map_smul':=fun _ _=>rfl }
 r1_01:={ toFun:=fun x=>⟨x.1,fun p hp=>(x.2 p hp).2⟩,map_add':=fun _ _=>rfl,map_smul':=fun _ _=>rfl }
 r0_02:={ toFun:=fun x=>⟨x.1,fun p hp=>(x.2 p hp).1⟩,map_add':=fun _ _=>rfl,map_smul':=fun _ _=>rfl }
 r2_02:={ toFun:=fun x=>⟨x.1,fun p hp=>(x.2 p hp).2⟩,map_add':=fun _ _=>rfl,map_smul':=fun _ _=>rfl }
 r1_12:={ toFun:=fun x=>⟨x.1,fun p hp=>(x.2 p hp).1⟩,map_add':=fun _ _=>rfl,map_smul':=fun _ _=>rfl }
 r2_12:={ toFun:=fun x=>⟨x.1,fun p hp=>(x.2 p hp).1⟩,map_add':=fun _ _=>rfl,map_smul':=fun _ _=>rfl }
 r01_012:={ toFun:=fun x=>x.1,map_add':=fun _ _=>rfl,map_smul':=fun _ _=>rfl }
 r02_012:={ toFun:=fun x=>x.1,map_add':=fun _ _=>rfl,map_smul':=fun _ _=>rfl }
 r12_012:={ toFun:=fun x=>x.1,map_add':=fun _ _=>rfl,map_smul':=fun _ _=>rfl }
 loc0_01:=cone_awayLoc A0_le_A01 (fun x p hp=>(x.2 p hp).2) 1 0 (uA0 (C:=C)).2 (fun y=>by
  let n:ℕ:=y.1.coeff.support.sup fun p=>(-p.1).toNat
  refine⟨n,fun p hp=> ?_⟩
  have h1:=Finsupp.mem_support_iff.mp hp;rw[mul_mon_coeff] at h1
  have hmem:=Finsupp.mem_support_iff.mpr h1
  have hle:(-(p.1-(n:ℤ)*1)).toNat≤n:=Finset.le_sup (f:=fun q:ℤ×ℤ=>(-q.1).toNat) hmem
  have hy2:=y.2 _ hmem;dsimp at hy2 ⊢;exact⟨by omega,by omega⟩)
 loc1_01:=cone_awayLoc A1_le_A01 (fun x p hp=>(x.2 p hp).2) (-1) 0 (uInvA1 (C:=C)).2 (fun y=>by
  let n:ℕ:=y.1.coeff.support.sup fun p=>(p.1+p.2-m).toNat
  refine⟨n,fun p hp=> ?_⟩
  have h1:=Finsupp.mem_support_iff.mp hp;rw[mul_mon_coeff] at h1
  have hmem:=Finsupp.mem_support_iff.mpr h1
  have hle:((p.1-(n:ℤ)*(-1))+(p.2-(n:ℤ)*0)-m).toNat≤n:=
   Finset.le_sup (f:=fun q:ℤ×ℤ=>(q.1+q.2-m).toNat) hmem
  have hy2:=y.2 _ hmem;dsimp at hy2 ⊢;exact⟨by omega,by omega⟩)
 loc0_02:=cone_awayLoc A0_le_A02 (fun x p hp=>(x.2 p hp).1) 0 1 (vA0 (C:=C)).2 (fun y=>by
  let n:ℕ:=y.1.coeff.support.sup fun p=>(-p.2).toNat
  refine⟨n,fun p hp=> ?_⟩
  have h1:=Finsupp.mem_support_iff.mp hp;rw[mul_mon_coeff] at h1
  have hmem:=Finsupp.mem_support_iff.mpr h1
  have hle:(-(p.2-(n:ℤ)*1)).toNat≤n:=Finset.le_sup (f:=fun q:ℤ×ℤ=>(-q.2).toNat) hmem
  have hy2:=y.2 _ hmem;dsimp at hy2 ⊢;exact⟨by omega,by omega⟩)
 loc2_02:=cone_awayLoc A2_le_A02 (fun x p hp=>(x.2 p hp).2) 0 (-1) (vInvA2 (C:=C)).2 (fun y=>by
  let n:ℕ:=y.1.coeff.support.sup fun p=>(p.1+p.2-m).toNat
  refine⟨n,fun p hp=> ?_⟩
  have h1:=Finsupp.mem_support_iff.mp hp;rw[mul_mon_coeff] at h1
  have hmem:=Finsupp.mem_support_iff.mpr h1
  have hle:((p.1-(n:ℤ)*0)+(p.2-(n:ℤ)*(-1))-m).toNat≤n:=
   Finset.le_sup (f:=fun q:ℤ×ℤ=>(q.1+q.2-m).toNat) hmem
  have hy2:=y.2 _ hmem;dsimp at hy2 ⊢;exact⟨by omega,by omega⟩)
 loc1_12:=cone_awayLoc A1_le_A12 (fun x p hp=>(x.2 p hp).1) (-1) 1 (vuA1 (C:=C)).2 (fun y=>by
  let n:ℕ:=y.1.coeff.support.sup fun p=>(-p.2).toNat
  refine⟨n,fun p hp=> ?_⟩
  have h1:=Finsupp.mem_support_iff.mp hp;rw[mul_mon_coeff] at h1
  have hmem:=Finsupp.mem_support_iff.mpr h1
  have hle:(-(p.2-(n:ℤ)*1)).toNat≤n:=Finset.le_sup (f:=fun q:ℤ×ℤ=>(-q.2).toNat) hmem
  have hy2:=y.2 _ hmem;dsimp at hy2 ⊢;exact⟨by omega,by omega⟩)
 loc2_12:=cone_awayLoc A2_le_A12 (fun x p hp=>(x.2 p hp).1) 1 (-1) (uvA2 (C:=C)).2 (fun y=>by
  let n:ℕ:=y.1.coeff.support.sup fun p=>(-p.1).toNat
  refine⟨n,fun p hp=> ?_⟩
  have h1:=Finsupp.mem_support_iff.mp hp;rw[mul_mon_coeff] at h1
  have hmem:=Finsupp.mem_support_iff.mpr h1
  have hle:(-(p.1-(n:ℤ)*1)).toNat≤n:=Finset.le_sup (f:=fun q:ℤ×ℤ=>(-q.1).toNat) hmem
  have hy2:=y.2 _ hmem;dsimp at hy2 ⊢;exact⟨by omega,by omega⟩)
 loc01_012:=cone_awayLoc_top 0 1 (vA01 (C:=C)).2 (fun y=>by
  let n:ℕ:=y.coeff.support.sup fun p=>(-p.2).toNat
  refine⟨n,fun p hp=> ?_⟩
  have h1:=Finsupp.mem_support_iff.mp hp;rw[mul_mon_coeff] at h1
  have hmem:=Finsupp.mem_support_iff.mpr h1
  have hle:(-(p.2-(n:ℤ)*1)).toNat≤n:=Finset.le_sup (f:=fun q:ℤ×ℤ=>(-q.2).toNat) hmem
  dsimp at hle ⊢;omega)
 loc02_012:=cone_awayLoc_top 1 0 (uA02 (C:=C)).2 (fun y=>by
  let n:ℕ:=y.coeff.support.sup fun p=>(-p.1).toNat
  refine⟨n,fun p hp=> ?_⟩
  have h1:=Finsupp.mem_support_iff.mp hp;rw[mul_mon_coeff] at h1
  have hmem:=Finsupp.mem_support_iff.mpr h1
  have hle:(-(p.1-(n:ℤ)*1)).toNat≤n:=Finset.le_sup (f:=fun q:ℤ×ℤ=>(-q.1).toNat) hmem
  dsimp at hle ⊢;omega)
 loc12_012:=cone_awayLoc_top (-1) 0 (uInvA12 (C:=C)).2 (fun y=>by
  let n:ℕ:=y.coeff.support.sup fun p=>(p.1+p.2-m).toNat
  refine⟨n,fun p hp=> ?_⟩
  have h1:=Finsupp.mem_support_iff.mp hp;rw[mul_mon_coeff] at h1
  have hmem:=Finsupp.mem_support_iff.mpr h1
  have hle:((p.1-(n:ℤ)*(-1))+(p.2-(n:ℤ)*0)-m).toNat≤n:=
   Finset.le_sup (f:=fun q:ℤ×ℤ=>(q.1+q.2-m).toNat) hmem
  dsimp at hle ⊢;omega)
 comm0:=fun _=>rfl
 comm1:=fun _=>rfl
 comm2:=fun _=>rfl
theorem finiteDimensional_H0_O_P2(m:ℤ):FiniteDimensional C (P2Coh.H0 (O_P2 C m)):=by
 let S:Finset (ℤ×ℤ):=
  (Finset.Icc 0 m) ×ˢ (Finset.Icc 0 m)
 let ev:P2Coh.H0 (O_P2 C m) →ₗ[C] (S→ C):=
  { toFun:=fun x p=>x.1.1.1.coeff p.1
    map_add':=fun x y=>funext fun p=>by change (x.1.1.1+y.1.1.1).coeff p.1=_;simp
    map_smul':=fun c x=>funext fun p=>by change (c•x.1.1.1).coeff p.1=_;simp }
 refine FiniteDimensional.of_injective ev fun x y hxy=> ?_
 have heq0:x.1.1.1=y.1.1.1:=by
  apply AddMonoidAlgebra.ext;apply Finsupp.ext;intro p
  have hx_ker:=LinearMap.mem_ker.mp x.2
  have hy_ker:=LinearMap.mem_ker.mp y.2
  have hx01:x.1.2.1.1=x.1.1.1:=sub_eq_zero.mp (congr_arg (fun q=>q.1.1) hx_ker)
  have hy01:y.1.2.1.1=y.1.1.1:=sub_eq_zero.mp (congr_arg (fun q=>q.1.1) hy_ker)
  by_cases hp:p∈S
  · exact congr_fun hxy ⟨p,hp⟩
  · have hx0:x.1.1.1.coeff p=0:=by
     by_contra hne
     have hmem:=Finsupp.mem_support_iff.mpr hne
     have h0:=x.1.1.2 p hmem
     have h1:=x.1.2.1.2 p (by rwa[hx01])
     exact hp (Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨h0.1,by omega⟩,Finset.mem_Icc.mpr ⟨h0.2,by omega⟩⟩)
    have hy0:y.1.1.1.coeff p=0:=by
     by_contra hne
     have hmem:=Finsupp.mem_support_iff.mpr hne
     have h0:=y.1.1.2 p hmem
     have h1:=y.1.2.1.2 p (by rwa[hy01])
     exact hp (Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨h0.1,by omega⟩,Finset.mem_Icc.mpr ⟨h0.2,by omega⟩⟩)
    rw[hx0,hy0]
 have hx_ker:=LinearMap.mem_ker.mp x.2
 have hy_ker:=LinearMap.mem_ker.mp y.2
 have hx01:x.1.2.1.1=x.1.1.1:=sub_eq_zero.mp (congr_arg (fun q=>q.1.1) hx_ker)
 have hx02:x.1.2.2.1=x.1.1.1:=sub_eq_zero.mp (congr_arg (fun q=>q.2.1.1) hx_ker)
 have hy01:y.1.2.1.1=y.1.1.1:=sub_eq_zero.mp (congr_arg (fun q=>q.1.1) hy_ker)
 have hy02:y.1.2.2.1=y.1.1.1:=sub_eq_zero.mp (congr_arg (fun q=>q.2.1.1) hy_ker)
 apply Subtype.ext
 ext:1
 · exact Subtype.ext heq0
 · ext:1
   · exact Subtype.ext (by rw[hx01,hy01,heq0])
   · exact Subtype.ext (by rw[hx02,hy02,heq0])
theorem subsingleton_H1_O_P2(m:ℤ):Subsingleton (P2Coh.H1 (O_P2 C m)):=by
 refine⟨fun q₁ q₂=> ?_⟩
 suffices h0:∀q:P2Coh.H1 (O_P2 C m),q=0 by rw[h0 q₁,h0 q₂]
 intro q
 obtain⟨y,rfl⟩:=Submodule.Quotient.mk_surjective _ q
 rw[Submodule.Quotient.mk_eq_zero]
 have hcoc:y.1.2.2.1-y.1.2.1.1+y.1.1.1=0:=LinearMap.mem_ker.mp y.2
 let g0:(O_P2 C m).M0:=⟨-(laurFilter (fun p=>0≤p.1∧0≤p.2∧m<p.1+p.2) y.1.1.1),fun p hp=>by
  have h:=Finsupp.mem_support_iff.mp hp
  rw[AddMonoidAlgebra.coeff_neg,Finsupp.neg_apply,neg_ne_zero,laurFilter_coeff] at h
  split_ifs at h with hc
  · exact⟨hc.1,hc.2.1⟩
  · exact absurd rfl h⟩
 let g1:(O_P2 C m).M1:=⟨laurFilter (fun p=>p.1+p.2≤ m∧0≤p.2) y.1.1.1,fun p hp=>by
  have h:=Finsupp.mem_support_iff.mp hp
  rw[laurFilter_coeff] at h
  split_ifs at h with hc
  · exact hc
  · exact absurd rfl h⟩
 let g2:(O_P2 C m).M2:=⟨laurFilter (fun p=>p.1+p.2≤ m∧0≤p.1) y.1.2.1.1,fun p hp=>by
  have h:=Finsupp.mem_support_iff.mp hp
  rw[laurFilter_coeff] at h
  split_ifs at h with hc
  · exact hc
  · exact absurd rfl h⟩
 have hcoc_p:∀p:ℤ×ℤ,y.1.2.2.1.coeff p-y.1.2.1.1.coeff p+y.1.1.1.coeff p=0:=fun p=>by
  have:=congr_arg (fun f:Laur2 C=>f.coeff p) hcoc;simpa using this
 have h01_supp:∀p:ℤ×ℤ, ¬ (0≤p.2)→y.1.1.1.coeff p=0:=fun p h=>by
  by_contra hne;exact h (y.1.1.2 p (Finsupp.mem_support_iff.mpr hne))
 have h02_supp:∀p:ℤ×ℤ, ¬ (0≤p.1)→y.1.2.1.1.coeff p=0:=fun p h=>by
  by_contra hne;exact h (y.1.2.1.2 p (Finsupp.mem_support_iff.mpr hne))
 have h12_supp:∀p:ℤ×ℤ, ¬ (p.1+p.2≤ m)→y.1.2.2.1.coeff p=0:=fun p h=>by
  by_contra hne;exact h (y.1.2.2.2 p (Finsupp.mem_support_iff.mpr hne))
 refine⟨(g0,g1,g2), ?_⟩
 ext:1
 · apply Subtype.ext;apply AddMonoidAlgebra.ext;apply Finsupp.ext;intro p
   change g1.1.coeff p-g0.1.coeff p=y.1.1.1.coeff p
   have hc:=hcoc_p p
   simp only[g0,g1,AddMonoidAlgebra.coeff_neg,Finsupp.neg_apply,laurFilter_coeff]
   by_cases ha:0≤p.1<;>by_cases hb:0≤p.2<;>by_cases hcm:p.1+p.2≤ m
   · simp only[ha,hb,hcm,and_self, ↓reduceIte,show ¬ (m<p.1+p.2) by omega,and_false,neg_zero,sub_zero]
   · have hlt:m<p.1+p.2:=by omega
     simp only[ha,hb,hcm,hlt,and_self,false_and, ↓reduceIte,sub_neg_eq_add,zero_add]
   · have h0:=h01_supp p hb
     simp[hb,h0]
   · have h0:=h01_supp p hb
     simp only[hb,and_false,false_and, ↓reduceIte,neg_zero,sub_zero,h0]
   · simp only[ha,hb,hcm,and_self,false_and, ↓reduceIte,neg_zero,sub_zero]
   · have h02:=h02_supp p ha
     have h12:=h12_supp p hcm
     have h01:y.1.1.1.coeff p=0:=by rw[h02,h12] at hc;simpa using hc
     simp only[ha,hcm,false_and, ↓reduceIte,neg_zero,sub_zero,h01]
   · have h0:=h01_supp p hb
     simp[hb,h0]
   · have h0:=h01_supp p hb
     simp only[hb,and_false,false_and, ↓reduceIte,neg_zero,sub_zero,h0]
 · ext:1
   · apply Subtype.ext;apply AddMonoidAlgebra.ext;apply Finsupp.ext;intro p
     change g2.1.coeff p-g0.1.coeff p=y.1.2.1.1.coeff p
     have hc:=hcoc_p p
     simp only[g0,g2,AddMonoidAlgebra.coeff_neg,Finsupp.neg_apply,laurFilter_coeff]
     by_cases ha:0≤p.1<;>by_cases hb:0≤p.2<;>by_cases hcm:p.1+p.2≤ m
     · simp only[ha,hb,hcm,and_self, ↓reduceIte,show ¬ (m<p.1+p.2) by omega,and_false,neg_zero,sub_zero]
     · have hlt:m<p.1+p.2:=by omega
       have h12:=h12_supp p hcm
       have heq:y.1.1.1.coeff p=y.1.2.1.1.coeff p:=by rw[h12,zero_sub,neg_add_eq_zero] at hc;exact hc.symm
       simp only[ha,hb,hcm,hlt,and_self,false_and, ↓reduceIte,sub_neg_eq_add,zero_add,heq]
     · simp only[ha,hb,hcm,and_self,false_and,and_false, ↓reduceIte,neg_zero,sub_zero]
     · have h01:=h01_supp p hb
       have h12:=h12_supp p hcm
       have h02:y.1.2.1.1.coeff p=0:=by rw[h01,h12] at hc;simpa using hc
       simp only[hb,hcm,false_and,and_false, ↓reduceIte,neg_zero,sub_zero,h02]
     · have h0:=h02_supp p ha
       simp only[ha,and_false,false_and, ↓reduceIte,neg_zero,sub_zero,h0]
     · have h0:=h02_supp p ha
       simp only[ha,and_false,false_and, ↓reduceIte,neg_zero,sub_zero,h0]
     · have h0:=h02_supp p ha
       simp only[ha,and_false,false_and, ↓reduceIte,neg_zero,sub_zero,h0]
     · have h0:=h02_supp p ha
       simp only[ha,and_false,false_and, ↓reduceIte,neg_zero,sub_zero,h0]
   · apply Subtype.ext;apply AddMonoidAlgebra.ext;apply Finsupp.ext;intro p
     change g2.1.coeff p-g1.1.coeff p=y.1.2.2.1.coeff p
     have hc:=hcoc_p p
     simp only[g1,g2,laurFilter_coeff]
     by_cases ha:0≤p.1<;>by_cases hb:0≤p.2<;>by_cases hcm:p.1+p.2≤ m
     · have heq:y.1.2.1.1.coeff p-y.1.1.1.coeff p=y.1.2.2.1.coeff p:=by
        have:y.1.2.2.1.coeff p=y.1.2.1.1.coeff p-y.1.1.1.coeff p:=
         eq_sub_of_add_eq (sub_eq_zero.mp (by rw[←hc];ring))
        exact this.symm
       simp only[ha,hb,hcm,and_self, ↓reduceIte,heq]
     · have h12:=h12_supp p hcm
       simp only[hcm,false_and, ↓reduceIte,sub_zero,h12]
     · have h01:=h01_supp p hb
       have heq:y.1.2.1.1.coeff p=y.1.2.2.1.coeff p:=by rw[h01,add_zero,sub_eq_zero] at hc;exact hc.symm
       simp only[ha,hb,hcm,and_self,and_false, ↓reduceIte,sub_zero,heq]
     · have h12:=h12_supp p hcm
       simp only[hcm,false_and, ↓reduceIte,sub_zero,h12]
     · have h02:=h02_supp p ha
       have heq: -y.1.1.1.coeff p=y.1.2.2.1.coeff p:=by rw[h02,sub_zero] at hc;exact(eq_neg_of_add_eq_zero_left hc).symm
       simp only[ha,hb,hcm,and_self,and_false, ↓reduceIte,zero_sub,heq]
     · have h12:=h12_supp p hcm
       simp only[hcm,false_and, ↓reduceIte,sub_zero,h12]
     · have h01:=h01_supp p hb
       have h02:=h02_supp p ha
       have h12:y.1.2.2.1.coeff p=0:=by rw[h01,h02] at hc;simpa using hc
       simp only[ha,hb,and_false, ↓reduceIte,sub_zero,h12]
     · have h12:=h12_supp p hcm
       simp only[hcm,false_and, ↓reduceIte,sub_zero,h12]
theorem finiteDimensional_H2_O_P2(m:ℤ):FiniteDimensional C (P2Coh.H2 (O_P2 C m)):=by
 let S:Finset (ℤ×ℤ):=(Finset.Icc (m+2) (-1)) ×ˢ (Finset.Icc (m+2) (-1))
 let ψ:(S→ C) →ₗ[C] (O_P2 C m).C2:=
  { toFun:=fun c=>(∑p:S,AddMonoidAlgebra.single p.1 (c p):Laur2 C)
    map_add':=fun c₁ c₂=>by
     change (∑p:S,AddMonoidAlgebra.single p.1 ((c₁+c₂) p):Laur2 C) =
      (∑p:S,AddMonoidAlgebra.single p.1 (c₁ p))+(∑p:S,AddMonoidAlgebra.single p.1 (c₂ p))
     rw[←Finset.sum_add_distrib]
     refine Finset.sum_congr rfl fun p _=>AddMonoidAlgebra.single_add _ _ _
    map_smul':=fun r c=>by
     change (∑p:S,AddMonoidAlgebra.single p.1 ((r•c) p):Laur2 C) =
      r•(∑p:S,AddMonoidAlgebra.single p.1 (c p))
     rw[Finset.smul_sum]
     refine Finset.sum_congr rfl fun p _=>by rw[Pi.smul_apply,AddMonoidAlgebra.smul_single] }
 let φ:(S→ C) →ₗ[C] P2Coh.H2 (O_P2 C m):=
  (Submodule.mkQ (LinearMap.range (P2Coh.d1 (O_P2 C m)))).comp ψ
 refine Module.Finite.of_surjective φ fun q=> ?_
 obtain⟨z,rfl⟩:=Submodule.Quotient.mk_surjective _ q
 let z':Laur2 C:=z
 refine⟨fun p=>z'.coeff p.1, ?_⟩
 change Submodule.Quotient.mk (ψ fun p=>z'.coeff p.1)=Submodule.Quotient.mk z
 rw[Submodule.Quotient.eq]
 let r:Laur2 C:=(∑p:S,AddMonoidAlgebra.single p.1 (z'.coeff p.1))-z'
 have hr_bad:∀p:ℤ×ℤ,p.1<0→p.2<0→m<p.1+p.2→ r.coeff p=0:=fun p h1 h2 h3=>by
  have hpS:p∈S:=Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,
   Finset.mem_Icc.mpr ⟨by omega,by omega⟩⟩
  change (∑q:S,AddMonoidAlgebra.single q.1 (z'.coeff q.1)).coeff p-z'.coeff p=0
  have hsum:(∑q:S,AddMonoidAlgebra.single q.1 (z'.coeff q.1)).coeff p =
    ∑q:S,(AddMonoidAlgebra.single q.1 (z'.coeff q.1)).coeff p:=by
   rw[AddMonoidAlgebra.coeff_sum];exact map_sum (Finsupp.applyAddHom p) _ _
  rw[hsum,Finset.sum_eq_single (⟨p,hpS⟩:S)
   (fun q _ hne=>by
    change (Finsupp.single q.1 (z'.coeff q.1)) p=0
    rw[Finsupp.single_apply]
    simp[show q.1≠p from fun h=>hne (Subtype.ext h)])
   (fun h=>absurd (Finset.mem_univ _) h)]
  change (Finsupp.single p (z'.coeff p)) p-z'.coeff p=0
  rw[Finsupp.single_eq_same,sub_self]
 let y01:(O_P2 C m).M01:=⟨laurFilter (fun p=>0≤p.2) r,fun p hp=>by
  have h:=Finsupp.mem_support_iff.mp hp;rw[laurFilter_coeff] at h
  split_ifs at h with hc;exact hc;exact absurd rfl h⟩
 let y02:(O_P2 C m).M02:=⟨-(laurFilter (fun p=>p.2<0∧0≤p.1) r),fun p hp=>by
  have h:=Finsupp.mem_support_iff.mp hp
  rw[AddMonoidAlgebra.coeff_neg,Finsupp.neg_apply,neg_ne_zero,laurFilter_coeff] at h
  split_ifs at h with hc;exact hc.2;exact absurd rfl h⟩
 let y12:(O_P2 C m).M12:=⟨laurFilter (fun p=>p.2<0∧p.1<0∧p.1+p.2≤ m) r,fun p hp=>by
  have h:=Finsupp.mem_support_iff.mp hp;rw[laurFilter_coeff] at h
  split_ifs at h with hc;exact hc.2.2;exact absurd rfl h⟩
 refine⟨(y01,y02,y12), ?_⟩
 change (y12.1-y02.1+y01.1:Laur2 C)=r
 apply AddMonoidAlgebra.ext;apply Finsupp.ext;intro p
 change y12.1.coeff p-y02.1.coeff p+y01.1.coeff p=r.coeff p
 simp only[y01,y02,y12,AddMonoidAlgebra.coeff_neg,Finsupp.neg_apply,laurFilter_coeff]
 by_cases h2:0≤p.2
 · have h2':¬ (p.2<0):=by omega
   simp only[h2,h2',false_and, ↓reduceIte,neg_zero,sub_zero,zero_add]
 · have h2':p.2<0:=by omega
   by_cases h1:0≤p.1
   · have h1':¬ (p.1<0):=by omega
     simp only[h2,h2',h1,h1',and_self,false_and,and_false, ↓reduceIte,sub_neg_eq_add,zero_add,add_zero]
   · have h1':p.1<0:=by omega
     by_cases h3:p.1+p.2≤ m
     · simp only[h2,h2',h1,h1',h3,and_self,and_false, ↓reduceIte,neg_zero,sub_zero,add_zero]
     · have h3':m<p.1+p.2:=by omega
       simp only[h2,h2',h1,h1',h3,and_false, ↓reduceIte,neg_zero,sub_zero,add_zero,hr_bad p h1' h2' h3']
private lemma pi_awayLoc{R S:Type*} [CommRing R][CommRing S]
  {M N:Type*} [AddCommGroup M][AddCommGroup N][Module R M][Module S N]
  {i:R →+* S}{s:R}{f:M→N}(hf:IsAwayLoc i s f)(n:ℕ):
  IsAwayLoc i s (fun (x:Fin n→M) j=>f (x j)):=by
 classical
 refine⟨fun a x=>funext fun j=>hf.map_smul a (x j),fun y=> ?_,fun x hx=> ?_⟩
 · choose k x' hx' using fun j=>hf.surj (y j)
   let N:=Finset.univ.sup k
   refine⟨N,fun j=>s^(N-k j)•x' j,funext fun j=> ?_⟩
   change f (s^(N-k j)•x' j)=(i s)^N•y j
   have hle:k j≤N:=Finset.le_sup (Finset.mem_univ j)
   rw[hf.map_smul,map_pow,hx' j,smul_smul, ←pow_add,Nat.sub_add_cancel hle]
 · choose k hk using fun j=>hf.ker (x j) (congr_fun hx j)
   let N:=Finset.univ.sup k
   refine⟨N,funext fun j=> ?_⟩
   change s^N•x j=0
   have hle:k j≤N:=Finset.le_sup (Finset.mem_univ j)
   rw[←Nat.sub_add_cancel hle,pow_add,mul_smul,hk j,smul_zero]
def finSumO(C: Type*)[Field C](n: ℕ)(m: ℤ): P2Coh C where
  M0:= Fin n→ (O_P2 C m).M0
  M1:= Fin n→ (O_P2 C m).M1
  M2:= Fin n→ (O_P2 C m).M2
  M01:= Fin n→ (O_P2 C m).M01
  M02:= Fin n→ (O_P2 C m).M02
  M12:= Fin n→ (O_P2 C m).M12
  M012:= Fin n→ (O_P2 C m).M012
  r0_01:= { toFun:= fun x i=>(O_P2 C m).r0_01 (x i), map_add':= fun _ _=>funext fun _=>map_add _ _ _,
             map_smul':= fun c x=>funext fun i=>(O_P2 C m).r0_01.map_smul c (x i) }
  r1_01:= { toFun:= fun x i=>(O_P2 C m).r1_01 (x i), map_add':= fun _ _=>funext fun _=>map_add _ _ _,
             map_smul':= fun c x=>funext fun i=>(O_P2 C m).r1_01.map_smul c (x i) }
  r0_02:= { toFun:= fun x i=>(O_P2 C m).r0_02 (x i), map_add':= fun _ _=>funext fun _=>map_add _ _ _,
             map_smul':= fun c x=>funext fun i=>(O_P2 C m).r0_02.map_smul c (x i) }
  r2_02:= { toFun:= fun x i=>(O_P2 C m).r2_02 (x i), map_add':= fun _ _=>funext fun _=>map_add _ _ _,
             map_smul':= fun c x=>funext fun i=>(O_P2 C m).r2_02.map_smul c (x i) }
  r1_12:= { toFun:= fun x i=>(O_P2 C m).r1_12 (x i), map_add':= fun _ _=>funext fun _=>map_add _ _ _,
             map_smul':= fun c x=>funext fun i=>(O_P2 C m).r1_12.map_smul c (x i) }
  r2_12:= { toFun:= fun x i=>(O_P2 C m).r2_12 (x i), map_add':= fun _ _=>funext fun _=>map_add _ _ _,
             map_smul':= fun c x=>funext fun i=>(O_P2 C m).r2_12.map_smul c (x i) }
  r01_012:= { toFun:= fun x i=>(O_P2 C m).r01_012 (x i), map_add':= fun _ _=>funext fun _=>map_add _ _ _,
               map_smul':= fun c x=>funext fun i=>(O_P2 C m).r01_012.map_smul c (x i) }
  r02_012:= { toFun:= fun x i=>(O_P2 C m).r02_012 (x i), map_add':= fun _ _=>funext fun _=>map_add _ _ _,
               map_smul':= fun c x=>funext fun i=>(O_P2 C m).r02_012.map_smul c (x i) }
  r12_012:= { toFun:= fun x i=>(O_P2 C m).r12_012 (x i), map_add':= fun _ _=>funext fun _=>map_add _ _ _,
               map_smul':= fun c x=>funext fun i=>(O_P2 C m).r12_012.map_smul c (x i) }
  loc0_01:= pi_awayLoc (O_P2 C m).loc0_01 n
  loc1_01:= pi_awayLoc (O_P2 C m).loc1_01 n
  loc0_02:= pi_awayLoc (O_P2 C m).loc0_02 n
  loc2_02:= pi_awayLoc (O_P2 C m).loc2_02 n
  loc1_12:= pi_awayLoc (O_P2 C m).loc1_12 n
  loc2_12:= pi_awayLoc (O_P2 C m).loc2_12 n
  loc01_012:= pi_awayLoc (O_P2 C m).loc01_012 n
  loc02_012:= pi_awayLoc (O_P2 C m).loc02_012 n
  loc12_012:= pi_awayLoc (O_P2 C m).loc12_012 n
  comm0:= fun x=>funext fun i=>(O_P2 C m).comm0 (x i)
  comm1:= fun x=>funext fun i=>(O_P2 C m).comm1 (x i)
  comm2:= fun x=>funext fun i=>(O_P2 C m).comm2 (x i)
lemma finiteDimensional_H0_finSumO(n:ℕ)(m:ℤ):FiniteDimensional C (P2Coh.H0 (finSumO C n m)):=by
 have:=finiteDimensional_H0_O_P2 (C:=C) m
 let get0:(finSumO C n m).M0→(Fin n→(O_P2 C m).M0):=id
 let get1:(finSumO C n m).M1→(Fin n→(O_P2 C m).M1):=id
 let get2:(finSumO C n m).M2→(Fin n→(O_P2 C m).M2):=id
 let φ:P2Coh.H0 (finSumO C n m) →ₗ[C] (Fin n→ P2Coh.H0 (O_P2 C m)):=
  { toFun:=fun x i=>⟨(get0 x.1.1 i,get1 x.1.2.1 i,get2 x.1.2.2 i),by
     have h:=LinearMap.mem_ker.mp x.2
     have h1:(O_P2 C m).r1_01 (get1 x.1.2.1 i)-(O_P2 C m).r0_01 (get0 x.1.1 i)=0:=
      congr_fun (congr_arg Prod.fst h:(fun j=>(O_P2 C m).r1_01 (get1 x.1.2.1 j)-(O_P2 C m).r0_01 (get0 x.1.1 j))=0) i
     have h2:(O_P2 C m).r2_02 (get2 x.1.2.2 i)-(O_P2 C m).r0_02 (get0 x.1.1 i)=0:=
      congr_fun (congr_arg (fun p=>p.2.1) h:(fun j=>(O_P2 C m).r2_02 (get2 x.1.2.2 j)-(O_P2 C m).r0_02 (get0 x.1.1 j))=0) i
     have h3:(O_P2 C m).r2_12 (get2 x.1.2.2 i)-(O_P2 C m).r1_12 (get1 x.1.2.1 i)=0:=
      congr_fun (congr_arg (fun p=>p.2.2) h:(fun j=>(O_P2 C m).r2_12 (get2 x.1.2.2 j)-(O_P2 C m).r1_12 (get1 x.1.2.1 j))=0) i
     exact Prod.ext h1 (Prod.ext h2 h3)⟩
    map_add':=fun _ _=>funext fun _=>rfl
    map_smul':=fun _ _=>funext fun _=>rfl }
 refine FiniteDimensional.of_injective φ fun x y h=>Subtype.ext ?_
 refine Prod.ext (funext fun i=>congr_arg (fun z=>z.1.1) (congr_fun h i))
  (Prod.ext (funext fun i=>congr_arg (fun z=>z.1.2.1) (congr_fun h i))
   (funext fun i=>congr_arg (fun z=>z.1.2.2) (congr_fun h i)))
lemma finiteDimensional_H1_finSumO(n:ℕ)(m:ℤ):FiniteDimensional C (P2Coh.H1 (finSumO C n m)):=by
 have hsub:Subsingleton (P2Coh.H1 (finSumO C n m)):=⟨fun q₁ q₂=>by
  suffices h0:∀q:P2Coh.H1 (finSumO C n m),q=0 by rw[h0 q₁,h0 q₂]
  intro q;obtain⟨y,rfl⟩:=Submodule.Quotient.mk_surjective _ q
  rw[Submodule.Quotient.mk_eq_zero]
  let y01:Fin n→(O_P2 C m).M01:=y.1.1
  let y02:Fin n→(O_P2 C m).M02:=y.1.2.1
  let y12:Fin n→(O_P2 C m).M12:=y.1.2.2
  have hcoord:∀i:Fin n, ∃x:P2Coh.C0 (O_P2 C m),P2Coh.d0 (O_P2 C m) x=(y01 i,y02 i,y12 i):=fun i=>by
   have hyi:P2Coh.d1 (O_P2 C m) (y01 i,y02 i,y12 i)=0:=
    congr_fun (LinearMap.mem_ker.mp y.2:(fun j=>P2Coh.d1 (O_P2 C m) (y01 j,y02 j,y12 j))=0) i
   have h0:=(subsingleton_H1_O_P2 (C:=C) m).elim
    (Submodule.Quotient.mk (p:=P2Coh.B1 (O_P2 C m)) ⟨(y01 i,y02 i,y12 i),hyi⟩) 0
   exact(Submodule.Quotient.mk_eq_zero _).mp h0
  choose xi hxi using hcoord
  refine⟨((fun i=>(xi i).1:(finSumO C n m).M0),(fun i=>(xi i).2.1:(finSumO C n m).M1),
   (fun i=>(xi i).2.2:(finSumO C n m).M2)), ?_⟩
  exact Prod.ext (funext fun i=>congr_arg Prod.fst (hxi i))
   (Prod.ext (funext fun i=>congr_arg (fun p=>p.2.1) (hxi i))
    (funext fun i=>congr_arg (fun p=>p.2.2) (hxi i)))⟩
 exact Module.Finite.of_surjective (0:(Fin 0→ C) →ₗ[C] P2Coh.H1 (finSumO C n m))
  fun x=>⟨0,hsub.elim _ x⟩
lemma finiteDimensional_H2_finSumO(n:ℕ)(m:ℤ):FiniteDimensional C (P2Coh.H2 (finSumO C n m)):=by
 have:=finiteDimensional_H2_O_P2 (C:=C) m
 let get2:(finSumO C n m).C2→(Fin n→(O_P2 C m).C2):=id
 let φ:P2Coh.H2 (finSumO C n m) →ₗ[C] (Fin n→ P2Coh.H2 (O_P2 C m)):=
  Submodule.liftQ _
   { toFun:=fun z i=>Submodule.Quotient.mk (get2 z i)
     map_add':=fun _ _=>funext fun _=>rfl
     map_smul':=fun _ _=>funext fun _=>rfl }
   (by
    rintro _ ⟨y,rfl⟩
    let y01:Fin n→(O_P2 C m).M01:=y.1
    let y02:Fin n→(O_P2 C m).M02:=y.2.1
    let y12:Fin n→(O_P2 C m).M12:=y.2.2
    exact funext fun i=>(Submodule.Quotient.mk_eq_zero _).mpr ⟨(y01 i,y02 i,y12 i),rfl⟩)
 refine FiniteDimensional.of_injective φ fun q₁ q₂ h=> ?_
 obtain⟨z₁,rfl⟩:=Submodule.Quotient.mk_surjective _ q₁
 obtain⟨z₂,rfl⟩:=Submodule.Quotient.mk_surjective _ q₂
 rw[Submodule.Quotient.eq]
 have hcoord:∀i:Fin n, ∃y:P2Coh.C1 (O_P2 C m),P2Coh.d1 (O_P2 C m) y=get2 z₁ i-get2 z₂ i:=fun i=>
  (Submodule.Quotient.eq (p:=LinearMap.range (P2Coh.d1 (O_P2 C m)))).mp (congr_fun h i)
 choose yi hyi using hcoord
 exact⟨((fun i=>(yi i).1:(finSumO C n m).M01),(fun i=>(yi i).2.1:(finSumO C n m).M02),
  (fun i=>(yi i).2.2:(finSumO C n m).M12)),funext hyi⟩
def homFromO {F : P2Coh C} (k : ℕ) (s0 : F.M0) (s1 : F.M1) (s2 : F.M2)
    (h01 : F.r1_01 s1 = ((uUnit01 (C := C))⁻¹ : (A01 C)ˣ).1 ^ k • F.r0_01 s0)
    (h02 : F.r2_02 s2 = ((vUnit02 (C := C))⁻¹ : (A02 C)ˣ).1 ^ k • F.r0_02 s0)
    (h12 : F.r1_12 s1 = (vuUnit12 (C := C)).1 ^ k • F.r2_12 s2) :
    P2Coh.Hom (O_P2 C (-(k : ℤ))) F where
  f0 := { toFun := fun a => (⟨a.1, a.2⟩ : A0 C) • s0
          map_add' := fun a b => add_smul (⟨a.1, a.2⟩ : A0 C) ⟨b.1, b.2⟩ s0
          map_smul' := fun r a => mul_smul r ⟨a.1, a.2⟩ s0 }
  f1 := { toFun := fun a => (⟨mon C (k : ℤ) 0 * a.1, by
              intro p hp
              have h1 := Finsupp.mem_support_iff.mp hp
              rw [mul_mon_coeff] at h1
              have h2 := a.2 _ (Finsupp.mem_support_iff.mpr h1)
              dsimp at h2; exact ⟨by omega, by omega⟩⟩ : A1 C) • s1
          map_add' := fun a b => by
            rw [← add_smul]; congr 1; apply Subtype.ext
            change mon C (k : ℤ) 0 * (a.1 + b.1) = mon C (k : ℤ) 0 * a.1 + mon C (k : ℤ) 0 * b.1
            exact mul_add _ _ _
          map_smul' := fun r a => by
            dsimp only [RingHom.id_apply]; rw [← mul_smul]; congr 1; apply Subtype.ext
            change mon C (k : ℤ) 0 * (r.1 * a.1) = r.1 * (mon C (k : ℤ) 0 * a.1); ring }
  f2 := { toFun := fun a => (⟨mon C 0 (k : ℤ) * a.1, by
              intro p hp
              have h1 := Finsupp.mem_support_iff.mp hp
              rw [mul_mon_coeff] at h1
              have h2 := a.2 _ (Finsupp.mem_support_iff.mpr h1)
              dsimp at h2; exact ⟨by omega, by omega⟩⟩ : A2 C) • s2
          map_add' := fun a b => by
            rw [← add_smul]; congr 1; apply Subtype.ext
            change mon C 0 (k : ℤ) * (a.1 + b.1) = mon C 0 (k : ℤ) * a.1 + mon C 0 (k : ℤ) * b.1
            exact mul_add _ _ _
          map_smul' := fun r a => by
            dsimp only [RingHom.id_apply]; rw [← mul_smul]; congr 1; apply Subtype.ext
            change mon C 0 (k : ℤ) * (r.1 * a.1) = r.1 * (mon C 0 (k : ℤ) * a.1); ring }
  f01 := { toFun := fun a => (⟨a.1, a.2⟩ : A01 C) • F.r0_01 s0
           map_add' := fun a b => add_smul (⟨a.1, a.2⟩ : A01 C) ⟨b.1, b.2⟩ _
           map_smul' := fun r a => mul_smul r ⟨a.1, a.2⟩ _ }
  f02 := { toFun := fun a => (⟨a.1, a.2⟩ : A02 C) • F.r0_02 s0
           map_add' := fun a b => add_smul (⟨a.1, a.2⟩ : A02 C) ⟨b.1, b.2⟩ _
           map_smul' := fun r a => mul_smul r ⟨a.1, a.2⟩ _ }
  f12 := { toFun := fun a => (⟨mon C (k : ℤ) 0 * a.1, by
              intro p hp
              have h1 := Finsupp.mem_support_iff.mp hp
              rw [mul_mon_coeff] at h1
              have h2 := a.2 _ (Finsupp.mem_support_iff.mpr h1)
              dsimp at h2; omega⟩ : A12 C) • F.r1_12 s1
           map_add' := fun a b => by
             rw [← add_smul]; congr 1; apply Subtype.ext
             change mon C (k : ℤ) 0 * (a.1 + b.1) = mon C (k : ℤ) 0 * a.1 + mon C (k : ℤ) 0 * b.1
             exact mul_add _ _ _
           map_smul' := fun r a => by
             dsimp only [RingHom.id_apply]; rw [← mul_smul]; congr 1; apply Subtype.ext
             change mon C (k : ℤ) 0 * (r.1 * a.1) = r.1 * (mon C (k : ℤ) 0 * a.1); ring }
  f012 := { toFun := fun a => (id a : Laur2 C) • F.r01_012 (F.r0_01 s0)
            map_add' := fun a b => add_smul (id a : Laur2 C) (id b : Laur2 C) _
            map_smul' := fun r a => mul_smul r (id a : Laur2 C) _ }
  comm0_01 := fun a => by
    change (⟨a.1, _⟩ : A01 C) • F.r0_01 s0 = F.r0_01 ((⟨a.1, a.2⟩ : A0 C) • s0)
    rw [F.loc0_01.map_smul]; rfl
  comm1_01 := fun a => by
    change (⟨a.1, _⟩ : A01 C) • F.r0_01 s0 = F.r1_01 ((⟨mon C (k : ℤ) 0 * a.1, _⟩ : A1 C) • s1)
    rw [F.loc1_01.map_smul, h01, smul_smul]
    congr 1; apply Subtype.ext
    change a.1 = (mon C (k : ℤ) 0 * a.1) * (mon C (-1) 0) ^ k
    rw [mon_pow, mul_comm (mon C (k : ℤ) 0), mul_assoc]
    have h1 : mon C (k : ℤ) 0 * mon C ((k : ℤ) * (-1)) ((k : ℤ) * 0) = 1 := by
      rw [mon_mul]; simp [mon_zero_zero]
    rw [h1, mul_one]
  comm0_02 := fun a => by
    change (⟨a.1, _⟩ : A02 C) • F.r0_02 s0 = F.r0_02 ((⟨a.1, a.2⟩ : A0 C) • s0)
    rw [F.loc0_02.map_smul]; rfl
  comm2_02 := fun a => by
    change (⟨a.1, _⟩ : A02 C) • F.r0_02 s0 = F.r2_02 ((⟨mon C 0 (k : ℤ) * a.1, _⟩ : A2 C) • s2)
    rw [F.loc2_02.map_smul, h02, smul_smul]
    congr 1; apply Subtype.ext
    change a.1 = (mon C 0 (k : ℤ) * a.1) * (mon C 0 (-1)) ^ k
    rw [mon_pow, mul_comm (mon C 0 (k : ℤ)), mul_assoc]
    have h1 : mon C 0 (k : ℤ) * mon C ((k : ℤ) * 0) ((k : ℤ) * (-1)) = 1 := by
      rw [mon_mul]; simp [mon_zero_zero]
    rw [h1, mul_one]
  comm1_12 := fun a => by
    change (⟨mon C (k : ℤ) 0 * a.1, _⟩ : A12 C) • F.r1_12 s1 =
      F.r1_12 ((⟨mon C (k : ℤ) 0 * a.1, _⟩ : A1 C) • s1)
    rw [F.loc1_12.map_smul]; rfl
  comm2_12 := fun a => by
    change (⟨mon C (k : ℤ) 0 * a.1, _⟩ : A12 C) • F.r1_12 s1 =
      F.r2_12 ((⟨mon C 0 (k : ℤ) * a.1, _⟩ : A2 C) • s2)
    rw [F.loc2_12.map_smul, h12, smul_smul]
    congr 1; apply Subtype.ext
    change (mon C (k : ℤ) 0 * a.1) * (mon C (-1) 1) ^ k = mon C 0 (k : ℤ) * a.1
    rw [mon_pow, mul_comm (mon C (k : ℤ) 0), mul_assoc]
    have h1 : mon C (k : ℤ) 0 * mon C ((k : ℤ) * (-1)) ((k : ℤ) * 1) = mon C 0 (k : ℤ) := by
      rw [mon_mul]; simp
    rw [h1, mul_comm]
  comm01_012 := fun a => by
    change a.1 • F.r01_012 (F.r0_01 s0) = F.r01_012 ((⟨a.1, a.2⟩ : A01 C) • F.r0_01 s0)
    rw [F.loc01_012.map_smul]; rfl
  comm02_012 := fun a => by
    change a.1 • F.r01_012 (F.r0_01 s0) = F.r02_012 ((⟨a.1, a.2⟩ : A02 C) • F.r0_02 s0)
    rw [F.loc02_012.map_smul, ← F.comm0]; rfl
  comm12_012 := fun a => by
    change a.1 • F.r01_012 (F.r0_01 s0) = F.r12_012 ((⟨mon C (k : ℤ) 0 * a.1, _⟩ : A12 C) • F.r1_12 s1)
    rw [F.loc12_012.map_smul, ← F.comm1, h01, F.loc01_012.map_smul, smul_smul]
    congr 1
    change a.1 = (mon C (k : ℤ) 0 * a.1) * (mon C (-1) 0) ^ k
    rw [mon_pow, mul_comm (mon C (k : ℤ) 0), mul_assoc]
    have h1 : mon C (k : ℤ) 0 * mon C ((k : ℤ) * (-1)) ((k : ℤ) * 0) = 1 := by
      rw [mon_mul]; simp [mon_zero_zero]
    rw [h1, mul_one]
private lemma lift_section_M0(F:P2Coh C)(g:F.M0):
  ∃(k:ℕ) (s1:F.M1) (s2:F.M2),
   F.r1_01 s1=((uUnit01 (C:=C))⁻¹:(A01 C)ˣ).1^k•F.r0_01 g ∧
   F.r2_02 s2=((vUnit02 (C:=C))⁻¹:(A02 C)ˣ).1^k•F.r0_02 g ∧
   F.r1_12 s1=(vuUnit12 (C:=C)).1^k•F.r2_12 s2:=by
 obtain⟨n1,x1,hx1⟩:=F.loc1_01.surj (F.r0_01 g)
 obtain⟨n2,x2,hx2⟩:=F.loc2_02.surj (F.r0_02 g)
 let k0:=max n1 n2
 let y1:F.M1:=(uInvA1 (C:=C))^(k0-n1)•x1
 let y2:F.M2:=(vInvA2 (C:=C))^(k0-n2)•x2
 have hy1:F.r1_01 y1=((uUnit01 (C:=C))⁻¹:(A01 C)ˣ).1^k0•F.r0_01 g:=by
  rw[F.loc1_01.map_smul,map_pow,hx1,smul_smul, ←pow_add,Nat.sub_add_cancel (le_max_left n1 n2)];rfl
 have hy2:F.r2_02 y2=((vUnit02 (C:=C))⁻¹:(A02 C)ˣ).1^k0•F.r0_02 g:=by
  rw[F.loc2_02.map_smul,map_pow,hx2,smul_smul, ←pow_add,Nat.sub_add_cancel (le_max_right n1 n2)];rfl
 have hdiff0:F.r12_012 (F.r1_12 y1-(vuUnit12 (C:=C)).1^k0•F.r2_12 y2)=0:=by
  rw[map_sub, ←F.comm1,F.loc12_012.map_smul, ←F.comm2,hy1,hy2,
   F.loc01_012.map_smul,F.loc02_012.map_smul, ←F.comm0,smul_smul]
  suffices heq:inc01_012.toRingHom (((uUnit01 (C:=C))⁻¹:(A01 C)ˣ).1^k0) =
    inc12_012.toRingHom ((vuUnit12 (C:=C)).1^k0)*inc02_012.toRingHom (((vUnit02 (C:=C))⁻¹:(A02 C)ˣ).1^k0) by
   rw[heq,sub_self]
  change (mon C (-1) 0)^k0=(mon C (-1) 1)^k0*(mon C 0 (-1))^k0
  rw[←mul_pow,mon_mul];simp
 obtain⟨m,hm⟩:=F.loc12_012.ker _ hdiff0
 refine⟨k0+m,(uInvA1 (C:=C))^m•y1,(vInvA2 (C:=C))^m•y2, ?_, ?_, ?_⟩
 · rw[F.loc1_01.map_smul,map_pow,hy1,smul_smul]
   congr 1;apply Subtype.ext;change (mon C (-1) 0)^m*(mon C (-1) 0)^k0=(mon C (-1) 0)^(k0+m)
   rw[←pow_add,add_comm]
 · rw[F.loc2_02.map_smul,map_pow,hy2,smul_smul]
   congr 1;apply Subtype.ext;change (mon C 0 (-1))^m*(mon C 0 (-1))^k0=(mon C 0 (-1))^(k0+m)
   rw[←pow_add,add_comm]
 · rw[F.loc1_12.map_smul,F.loc2_12.map_smul,smul_smul]
   have hsm:(inc1_12.toRingHom ((uInvA1 (C:=C))^m))•F.r1_12 y1=(uInvA12 (C:=C))^m•F.r1_12 y1:=by
    congr 1
   rw[hsm]
   have hm':(uInvA12 (C:=C))^m•F.r1_12 y1=((uInvA12 (C:=C))^m*(vuUnit12 (C:=C)).1^k0)•F.r2_12 y2:=by
    rw[smul_sub,sub_eq_zero,smul_smul] at hm;exact hm
   rw[hm'];congr 1;apply Subtype.ext
   change (mon C (-1) 0)^m*(mon C (-1) 1)^k0=(mon C (-1) 1)^(k0+m)*(mon C 0 (-1))^m
   rw[mon_pow,mon_pow,mon_pow,mon_pow,mon_mul,mon_mul];congr 1<;>push_cast<;>ring
private lemma lift_section_M1(F:P2Coh C)(g:F.M1):
  ∃(k:ℕ) (s0:F.M0) (s2:F.M2),
   F.r1_01 g=((uUnit01 (C:=C))⁻¹:(A01 C)ˣ).1^k•F.r0_01 s0 ∧
   F.r2_02 s2=((vUnit02 (C:=C))⁻¹:(A02 C)ˣ).1^k•F.r0_02 s0 ∧
   F.r1_12 g=(vuUnit12 (C:=C)).1^k•F.r2_12 s2:=by
 obtain⟨n0,x0,hx0⟩:=F.loc0_01.surj (F.r1_01 g)
 obtain⟨n2,x2,hx2⟩:=F.loc2_12.surj (F.r1_12 g)
 let k0:=max n0 n2
 let y0:F.M0:=(uA0 (C:=C))^(k0-n0)•x0
 let y2:F.M2:=(uvA2 (C:=C))^(k0-n2)•x2
 have hy0:F.r0_01 y0=(uUnit01 (C:=C)).1^k0•F.r1_01 g:=by
  rw[F.loc0_01.map_smul,map_pow,hx0,smul_smul]
  congr 1;apply Subtype.ext;change (mon C 1 0)^(k0-n0)*(mon C 1 0)^n0=(mon C 1 0)^k0
  rw[←pow_add,Nat.sub_add_cancel (le_max_left n0 n2)]
 have hy2:F.r2_12 y2=((vuUnit12 (C:=C))⁻¹:(A12 C)ˣ).1^k0•F.r1_12 g:=by
  rw[F.loc2_12.map_smul,map_pow,hx2,smul_smul]
  congr 1;apply Subtype.ext;change (mon C 1 (-1))^(k0-n2)*(mon C 1 (-1))^n2=(mon C 1 (-1))^k0
  rw[←pow_add,Nat.sub_add_cancel (le_max_right n0 n2)]
 have hdiff0:F.r02_012 (F.r2_02 y2-((vUnit02 (C:=C))⁻¹:(A02 C)ˣ).1^k0•F.r0_02 y0)=0:=by
  rw[map_sub,F.comm2,hy2,F.loc12_012.map_smul, ←F.comm1,F.loc02_012.map_smul, ←F.comm0,hy0,
   F.loc01_012.map_smul,smul_smul]
  suffices heq:inc12_012.toRingHom (((vuUnit12 (C:=C))⁻¹:(A12 C)ˣ).1^k0) =
    inc02_012.toRingHom (((vUnit02 (C:=C))⁻¹:(A02 C)ˣ).1^k0)*inc01_012.toRingHom ((uUnit01 (C:=C)).1^k0) by
   rw[heq,sub_self]
  change (mon C 1 (-1))^k0=(mon C 0 (-1))^k0*(mon C 1 0)^k0
  rw[←mul_pow,mon_mul];simp
 obtain⟨m,hm⟩:=F.loc02_012.ker _ hdiff0
 refine⟨k0+m,(uA0 (C:=C))^m•y0,(uvA2 (C:=C))^m•y2, ?_, ?_, ?_⟩
 · rw[F.loc0_01.map_smul,map_pow,hy0,smul_smul,smul_smul]
   have h1:(((uUnit01 (C:=C))⁻¹:(A01 C)ˣ).1^(k0+m)*(inc0_01.toRingHom (uA0 (C:=C)))^m)*(uUnit01 (C:=C)).1^k0=1:=by
    apply Subtype.ext;change ((mon C (-1) 0)^(k0+m)*(mon C 1 0)^m)*(mon C 1 0)^k0=1
    rw[mul_assoc, ←pow_add,add_comm m k0, ←mul_pow,mon_mul];simp[mon_zero_zero]
   rw[h1,one_smul]
 · rw[F.loc2_02.map_smul,F.loc0_02.map_smul,smul_smul]
   have hsm:inc2_02.toRingHom ((uvA2 (C:=C))^m)=(uA02 (C:=C))^m*((vUnit02 (C:=C))⁻¹:(A02 C)ˣ).1^m:=by
    apply Subtype.ext;change (mon C 1 (-1))^m=(mon C 1 0)^m*(mon C 0 (-1))^m
    rw[←mul_pow,mon_mul];simp
   rw[hsm,mul_comm ((uA02 (C:=C))^m),mul_smul]
   have hm':(uA02 (C:=C))^m•F.r2_02 y2=((uA02 (C:=C))^m*((vUnit02 (C:=C))⁻¹:(A02 C)ˣ).1^k0)•F.r0_02 y0:=by
    rw[smul_sub,sub_eq_zero,smul_smul] at hm;exact hm
   rw[hm',smul_smul];congr 1;apply Subtype.ext
   change (mon C 0 (-1))^m*((mon C 1 0)^m*(mon C 0 (-1))^k0) =
    (mon C 0 (-1))^(k0+m)*(mon C 1 0)^m
   rw[pow_add];ring
 · rw[F.loc2_12.map_smul,map_pow,hy2,smul_smul,smul_smul]
   have h1:((vuUnit12 (C:=C)).1^(k0+m)*inc2_12.toRingHom (uvA2 (C:=C))^m)*((vuUnit12 (C:=C))⁻¹:(A12 C)ˣ).1^k0=1:=by
    apply Subtype.ext;change ((mon C (-1) 1)^(k0+m)*(mon C 1 (-1))^m)*(mon C 1 (-1))^k0=1
    rw[mul_assoc, ←pow_add,add_comm m k0, ←mul_pow,mon_mul];simp[mon_zero_zero]
   rw[h1,one_smul]
private lemma lift_section_M2(F:P2Coh C)(g:F.M2):
  ∃(k:ℕ) (s0:F.M0) (s1:F.M1),
   F.r1_01 s1=((uUnit01 (C:=C))⁻¹:(A01 C)ˣ).1^k•F.r0_01 s0 ∧
   F.r2_02 g=((vUnit02 (C:=C))⁻¹:(A02 C)ˣ).1^k•F.r0_02 s0 ∧
   F.r1_12 s1=(vuUnit12 (C:=C)).1^k•F.r2_12 g:=by
 obtain⟨n0,x0,hx0⟩:=F.loc0_02.surj (F.r2_02 g)
 obtain⟨n1,x1,hx1⟩:=F.loc1_12.surj (F.r2_12 g)
 let k0:=max n0 n1
 let y0:F.M0:=(vA0 (C:=C))^(k0-n0)•x0
 let y1:F.M1:=(vuA1 (C:=C))^(k0-n1)•x1
 have hy0:F.r0_02 y0=(vUnit02 (C:=C)).1^k0•F.r2_02 g:=by
  rw[F.loc0_02.map_smul,map_pow,hx0,smul_smul]
  congr 1;apply Subtype.ext;change (mon C 0 1)^(k0-n0)*(mon C 0 1)^n0=(mon C 0 1)^k0
  rw[←pow_add,Nat.sub_add_cancel (le_max_left n0 n1)]
 have hy1:F.r1_12 y1=(vuUnit12 (C:=C)).1^k0•F.r2_12 g:=by
  rw[F.loc1_12.map_smul,map_pow,hx1,smul_smul]
  congr 1;apply Subtype.ext;change (mon C (-1) 1)^(k0-n1)*(mon C (-1) 1)^n1=(mon C (-1) 1)^k0
  rw[←pow_add,Nat.sub_add_cancel (le_max_right n0 n1)]
 have hdiff0:F.r01_012 (F.r1_01 y1-((uUnit01 (C:=C))⁻¹:(A01 C)ˣ).1^k0•F.r0_01 y0)=0:=by
  rw[map_sub,F.comm1,hy1,F.loc12_012.map_smul, ←F.comm2,F.loc01_012.map_smul,F.comm0,hy0,
   F.loc02_012.map_smul,smul_smul]
  suffices heq:inc12_012.toRingHom ((vuUnit12 (C:=C)).1^k0) =
    inc01_012.toRingHom (((uUnit01 (C:=C))⁻¹:(A01 C)ˣ).1^k0)*inc02_012.toRingHom ((vUnit02 (C:=C)).1^k0) by
   rw[heq,sub_self]
  change (mon C (-1) 1)^k0=(mon C (-1) 0)^k0*(mon C 0 1)^k0
  rw[←mul_pow,mon_mul];simp
 obtain⟨m,hm⟩:=F.loc01_012.ker _ hdiff0
 refine⟨k0+m,(vA0 (C:=C))^m•y0,(vuA1 (C:=C))^m•y1, ?_, ?_, ?_⟩
 · rw[F.loc1_01.map_smul,F.loc0_01.map_smul,smul_smul]
   have hsm:inc1_01.toRingHom ((vuA1 (C:=C))^m)=(vA01 (C:=C))^m*((uUnit01 (C:=C))⁻¹:(A01 C)ˣ).1^m:=by
    apply Subtype.ext;change (mon C (-1) 1)^m=(mon C 0 1)^m*(mon C (-1) 0)^m
    rw[←mul_pow,mon_mul];simp
   rw[hsm,mul_comm ((vA01 (C:=C))^m),mul_smul]
   have hm':(vA01 (C:=C))^m•F.r1_01 y1=((vA01 (C:=C))^m*((uUnit01 (C:=C))⁻¹:(A01 C)ˣ).1^k0)•F.r0_01 y0:=by
    rw[smul_sub,sub_eq_zero,smul_smul] at hm;exact hm
   rw[hm',smul_smul];congr 1;apply Subtype.ext
   change (mon C (-1) 0)^m*((mon C 0 1)^m*(mon C (-1) 0)^k0) =
    (mon C (-1) 0)^(k0+m)*(mon C 0 1)^m
   rw[pow_add];ring
 · rw[F.loc0_02.map_smul,map_pow,hy0,smul_smul,smul_smul]
   have h1:(((vUnit02 (C:=C))⁻¹:(A02 C)ˣ).1^(k0+m)*(inc0_02.toRingHom (vA0 (C:=C)))^m)*(vUnit02 (C:=C)).1^k0=1:=by
    apply Subtype.ext;change ((mon C 0 (-1))^(k0+m)*(mon C 0 1)^m)*(mon C 0 1)^k0=1
    rw[mul_assoc, ←pow_add,add_comm m k0, ←mul_pow,mon_mul];simp[mon_zero_zero]
   rw[h1,one_smul]
 · rw[F.loc1_12.map_smul,map_pow,hy1,smul_smul]
   congr 1;apply Subtype.ext;change (mon C (-1) 1)^m*(mon C (-1) 1)^k0=(mon C (-1) 1)^(k0+m)
   rw[←pow_add,add_comm]
def sumHomFromO {F : P2Coh C} {n : ℕ} {k : ℕ} (φ : Fin n → P2Coh.Hom (O_P2 C (-(k : ℤ))) F) :
    P2Coh.Hom (finSumO C n (-(k : ℤ))) F where
  f0 := { toFun := fun x => ∑ i, (φ i).f0 ((x : Fin n → (O_P2 C (-(k : ℤ))).M0) i)
          map_add' := fun x y => by
            change ∑ i, (φ i).f0 ((x : Fin n → _) i + (y : Fin n → _) i) = _
            simp only [map_add, Finset.sum_add_distrib]
          map_smul' := fun r x => by
            change ∑ i, (φ i).f0 (r • (x : Fin n → _) i) = r • ∑ i, (φ i).f0 ((x : Fin n → _) i)
            simp only [map_smul, Finset.smul_sum] }
  f1 := { toFun := fun x => ∑ i, (φ i).f1 ((x : Fin n → (O_P2 C (-(k : ℤ))).M1) i)
          map_add' := fun x y => by
            change ∑ i, (φ i).f1 ((x : Fin n → _) i + (y : Fin n → _) i) = _
            simp only [map_add, Finset.sum_add_distrib]
          map_smul' := fun r x => by
            change ∑ i, (φ i).f1 (r • (x : Fin n → _) i) = r • ∑ i, (φ i).f1 ((x : Fin n → _) i)
            simp only [map_smul, Finset.smul_sum] }
  f2 := { toFun := fun x => ∑ i, (φ i).f2 ((x : Fin n → (O_P2 C (-(k : ℤ))).M2) i)
          map_add' := fun x y => by
            change ∑ i, (φ i).f2 ((x : Fin n → _) i + (y : Fin n → _) i) = _
            simp only [map_add, Finset.sum_add_distrib]
          map_smul' := fun r x => by
            change ∑ i, (φ i).f2 (r • (x : Fin n → _) i) = r • ∑ i, (φ i).f2 ((x : Fin n → _) i)
            simp only [map_smul, Finset.smul_sum] }
  f01 := { toFun := fun x => ∑ i, (φ i).f01 ((x : Fin n → (O_P2 C (-(k : ℤ))).M01) i)
           map_add' := fun x y => by
             change ∑ i, (φ i).f01 ((x : Fin n → _) i + (y : Fin n → _) i) = _
             simp only [map_add, Finset.sum_add_distrib]
           map_smul' := fun r x => by
             change ∑ i, (φ i).f01 (r • (x : Fin n → _) i) = r • ∑ i, (φ i).f01 ((x : Fin n → _) i)
             simp only [map_smul, Finset.smul_sum] }
  f02 := { toFun := fun x => ∑ i, (φ i).f02 ((x : Fin n → (O_P2 C (-(k : ℤ))).M02) i)
           map_add' := fun x y => by
             change ∑ i, (φ i).f02 ((x : Fin n → _) i + (y : Fin n → _) i) = _
             simp only [map_add, Finset.sum_add_distrib]
           map_smul' := fun r x => by
             change ∑ i, (φ i).f02 (r • (x : Fin n → _) i) = r • ∑ i, (φ i).f02 ((x : Fin n → _) i)
             simp only [map_smul, Finset.smul_sum] }
  f12 := { toFun := fun x => ∑ i, (φ i).f12 ((x : Fin n → (O_P2 C (-(k : ℤ))).M12) i)
           map_add' := fun x y => by
             change ∑ i, (φ i).f12 ((x : Fin n → _) i + (y : Fin n → _) i) = _
             simp only [map_add, Finset.sum_add_distrib]
           map_smul' := fun r x => by
             change ∑ i, (φ i).f12 (r • (x : Fin n → _) i) = r • ∑ i, (φ i).f12 ((x : Fin n → _) i)
             simp only [map_smul, Finset.smul_sum] }
  f012 := { toFun := fun x => ∑ i, (φ i).f012 ((x : Fin n → (O_P2 C (-(k : ℤ))).M012) i)
            map_add' := fun x y => by
              change ∑ i, (φ i).f012 ((x : Fin n → _) i + (y : Fin n → _) i) = _
              simp only [map_add, Finset.sum_add_distrib]
            map_smul' := fun r x => by
              change ∑ i, (φ i).f012 (r • (x : Fin n → _) i) = r • ∑ i, (φ i).f012 ((x : Fin n → _) i)
              simp only [map_smul, Finset.smul_sum] }
  comm0_01 := fun x => by
    change ∑ i, (φ i).f01 ((O_P2 C (-(k : ℤ))).r0_01 ((x : Fin n → (O_P2 C (-(k : ℤ))).M0) i)) =
      F.r0_01 (∑ i, (φ i).f0 ((x : Fin n → (O_P2 C (-(k : ℤ))).M0) i))
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ => (φ i).comm0_01 _
  comm1_01 := fun x => by
    change ∑ i, (φ i).f01 ((O_P2 C (-(k : ℤ))).r1_01 ((x : Fin n → (O_P2 C (-(k : ℤ))).M1) i)) =
      F.r1_01 (∑ i, (φ i).f1 ((x : Fin n → (O_P2 C (-(k : ℤ))).M1) i))
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ => (φ i).comm1_01 _
  comm0_02 := fun x => by
    change ∑ i, (φ i).f02 ((O_P2 C (-(k : ℤ))).r0_02 ((x : Fin n → (O_P2 C (-(k : ℤ))).M0) i)) =
      F.r0_02 (∑ i, (φ i).f0 ((x : Fin n → (O_P2 C (-(k : ℤ))).M0) i))
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ => (φ i).comm0_02 _
  comm2_02 := fun x => by
    change ∑ i, (φ i).f02 ((O_P2 C (-(k : ℤ))).r2_02 ((x : Fin n → (O_P2 C (-(k : ℤ))).M2) i)) =
      F.r2_02 (∑ i, (φ i).f2 ((x : Fin n → (O_P2 C (-(k : ℤ))).M2) i))
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ => (φ i).comm2_02 _
  comm1_12 := fun x => by
    change ∑ i, (φ i).f12 ((O_P2 C (-(k : ℤ))).r1_12 ((x : Fin n → (O_P2 C (-(k : ℤ))).M1) i)) =
      F.r1_12 (∑ i, (φ i).f1 ((x : Fin n → (O_P2 C (-(k : ℤ))).M1) i))
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ => (φ i).comm1_12 _
  comm2_12 := fun x => by
    change ∑ i, (φ i).f12 ((O_P2 C (-(k : ℤ))).r2_12 ((x : Fin n → (O_P2 C (-(k : ℤ))).M2) i)) =
      F.r2_12 (∑ i, (φ i).f2 ((x : Fin n → (O_P2 C (-(k : ℤ))).M2) i))
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ => (φ i).comm2_12 _
  comm01_012 := fun x => by
    change ∑ i, (φ i).f012 ((O_P2 C (-(k : ℤ))).r01_012 ((x : Fin n → (O_P2 C (-(k : ℤ))).M01) i)) =
      F.r01_012 (∑ i, (φ i).f01 ((x : Fin n → (O_P2 C (-(k : ℤ))).M01) i))
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ => (φ i).comm01_012 _
  comm02_012 := fun x => by
    change ∑ i, (φ i).f012 ((O_P2 C (-(k : ℤ))).r02_012 ((x : Fin n → (O_P2 C (-(k : ℤ))).M02) i)) =
      F.r02_012 (∑ i, (φ i).f02 ((x : Fin n → (O_P2 C (-(k : ℤ))).M02) i))
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ => (φ i).comm02_012 _
  comm12_012 := fun x => by
    change ∑ i, (φ i).f012 ((O_P2 C (-(k : ℤ))).r12_012 ((x : Fin n → (O_P2 C (-(k : ℤ))).M12) i)) =
      F.r12_012 (∑ i, (φ i).f12 ((x : Fin n → (O_P2 C (-(k : ℤ))).M12) i))
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ => (φ i).comm12_012 _
theorem exists_surj_from_finSumO(F: P2Coh C):
    ∃(n k: ℕ) (φ: P2Coh.Hom (finSumO C n (-(k: ℤ))) F), φ.Surjective:= by
  classical
  obtain⟨n0, g0, hg0⟩:= Module.Finite.exists_fin (R:= A0 C) (M:= F.M0)
  obtain⟨n1, g1, hg1⟩:= Module.Finite.exists_fin (R:= A1 C) (M:= F.M1)
  obtain⟨n2, g2, hg2⟩:= Module.Finite.exists_fin (R:= A2 C) (M:= F.M2)
  choose k0 s01 s02 h0_01 h0_02 h0_12 using fun i=>lift_section_M0 F (g0 i)
  choose k1 s10 s12 h1_01 h1_02 h1_12 using fun i=>lift_section_M1 F (g1 i)
  choose k2 s20 s21 h2_01 h2_02 h2_12 using fun i=>lift_section_M2 F (g2 i)
  let K0:= Finset.univ.sup k0
  let K1:= Finset.univ.sup k1
  let K2:= Finset.univ.sup k2
  let K:= max K0 (max K1 K2)

  let φ0: Fin n0→ P2Coh.Hom (O_P2 C (-(K: ℤ))) F:= fun i=>
    let d:= K - k0 i
    have hK: k0 i + d= K:= Nat.add_sub_cancel' (le_trans (Finset.le_sup (Finset.mem_univ i)) (le_max_left _ _))
    homFromO K (g0 i) ((uInvA1 (C:= C)) ^ d • s01 i) ((vInvA2 (C:= C)) ^ d • s02 i)
      (by rw[F.loc1_01.map_smul, map_pow, h0_01 i, smul_smul]
          congr 1;apply Subtype.ext;change (mon C (-1) 0) ^ d * (mon C (-1) 0) ^ (k0 i)= (mon C (-1) 0) ^ K
          rw[←pow_add, add_comm, hK])
      (by rw[F.loc2_02.map_smul, map_pow, h0_02 i, smul_smul]
          congr 1;apply Subtype.ext;change (mon C 0 (-1)) ^ d * (mon C 0 (-1)) ^ (k0 i)= (mon C 0 (-1)) ^ K
          rw[←pow_add, add_comm, hK])
      (by rw[F.loc1_12.map_smul, F.loc2_12.map_smul, h0_12 i, smul_smul, smul_smul]
          congr 1;apply Subtype.ext
          change (mon C (-1) 0) ^ d * (mon C (-1) 1) ^ (k0 i)= (mon C (-1) 1) ^ K * (mon C 0 (-1)) ^ d
          rw[←hK, mon_pow, mon_pow, mon_pow, mon_pow, mon_mul, mon_mul];congr 1<;>push_cast<;>ring)
  let φ1: Fin n1→ P2Coh.Hom (O_P2 C (-(K: ℤ))) F:= fun i=>
    let d:= K - k1 i
    have hK: k1 i + d= K:= Nat.add_sub_cancel' (le_trans (Finset.le_sup (Finset.mem_univ i))
      (le_trans (le_max_left _ _) (le_max_right _ _)))
    homFromO K ((uA0 (C:= C)) ^ d • s10 i) (g1 i) ((uvA2 (C:= C)) ^ d • s12 i)
      (by rw[F.loc0_01.map_smul, map_pow, smul_smul, ←hK, pow_add]
          have h1: (((uUnit01 (C:= C))⁻¹: (A01 C)ˣ).1 ^ (k1 i) *
              ((uUnit01 (C:= C))⁻¹: (A01 C)ˣ).1 ^ d) * (inc0_01.toRingHom (uA0 (C:= C))) ^ d =
              ((uUnit01 (C:= C))⁻¹: (A01 C)ˣ).1 ^ (k1 i):= by
            apply Subtype.ext;change ((mon C (-1) 0) ^ k1 i * (mon C (-1) 0) ^ d) * (mon C 1 0) ^ d= (mon C (-1) 0) ^ k1 i
            rw[mul_assoc, ←mul_pow, mon_mul];simp[mon_zero_zero]
          rw[h1];exact h1_01 i)
      (by rw[F.loc2_02.map_smul, F.loc0_02.map_smul, h1_02 i, smul_smul, smul_smul]
          congr 1;apply Subtype.ext
          change (mon C 1 (-1)) ^ d * (mon C 0 (-1)) ^ k1 i= (mon C 0 (-1)) ^ K * (mon C 1 0) ^ d
          rw[←hK, mon_pow, mon_pow, mon_pow, mon_pow, mon_mul, mon_mul];congr 1<;>push_cast<;>ring)
      (by rw[F.loc2_12.map_smul, map_pow, smul_smul, ←hK, pow_add]
          have h1: ((vuUnit12 (C:= C)).1 ^ k1 i * (vuUnit12 (C:= C)).1 ^ d) * (inc2_12.toRingHom (uvA2 (C:= C))) ^ d =
              (vuUnit12 (C:= C)).1 ^ k1 i:= by
            apply Subtype.ext;change ((mon C (-1) 1) ^ k1 i * (mon C (-1) 1) ^ d) * (mon C 1 (-1)) ^ d= (mon C (-1) 1) ^ k1 i
            rw[mul_assoc, ←mul_pow, mon_mul];simp[mon_zero_zero]
          rw[h1];exact h1_12 i)
  let φ2: Fin n2→ P2Coh.Hom (O_P2 C (-(K: ℤ))) F:= fun i=>
    let d:= K - k2 i
    have hK: k2 i + d= K:= Nat.add_sub_cancel' (le_trans (Finset.le_sup (Finset.mem_univ i))
      (le_trans (le_max_right _ _) (le_max_right _ _)))
    homFromO K ((vA0 (C:= C)) ^ d • s20 i) ((vuA1 (C:= C)) ^ d • s21 i) (g2 i)
      (by rw[F.loc1_01.map_smul, F.loc0_01.map_smul, h2_01 i, smul_smul, smul_smul]
          congr 1;apply Subtype.ext
          change (mon C (-1) 1) ^ d * (mon C (-1) 0) ^ k2 i= (mon C (-1) 0) ^ K * (mon C 0 1) ^ d
          rw[←hK, mon_pow, mon_pow, mon_pow, mon_pow, mon_mul, mon_mul];congr 1<;>push_cast<;>ring)
      (by rw[F.loc0_02.map_smul, map_pow, smul_smul, ←hK, pow_add]
          have h1: (((vUnit02 (C:= C))⁻¹: (A02 C)ˣ).1 ^ k2 i *
              ((vUnit02 (C:= C))⁻¹: (A02 C)ˣ).1 ^ d) * (inc0_02.toRingHom (vA0 (C:= C))) ^ d =
              ((vUnit02 (C:= C))⁻¹: (A02 C)ˣ).1 ^ k2 i:= by
            apply Subtype.ext;change ((mon C 0 (-1)) ^ k2 i * (mon C 0 (-1)) ^ d) * (mon C 0 1) ^ d= (mon C 0 (-1)) ^ k2 i
            rw[mul_assoc, ←mul_pow, mon_mul];simp[mon_zero_zero]
          rw[h1];exact h2_02 i)
      (by rw[F.loc1_12.map_smul, map_pow, h2_12 i, smul_smul]
          congr 1;apply Subtype.ext;change (mon C (-1) 1) ^ d * (mon C (-1) 1) ^ (k2 i)= (mon C (-1) 1) ^ K
          rw[←pow_add, add_comm, hK])

  let φall: Fin (n0 + n1 + n2)→ P2Coh.Hom (O_P2 C (-(K: ℤ))) F:=
    Fin.addCases (Fin.addCases φ0 φ1) φ2
  let Φ:= sumHomFromO φall
  refine⟨n0 + n1 + n2, K, Φ, Φ.surjective_of_charts ?_ ?_ ?_⟩
  ·
    have hgen:∀i: Fin n0, g0 i∈ LinearMap.range Φ.f0:= fun i=>by
      let idx: Fin (n0 + n1 + n2):= Fin.castAdd n2 (Fin.castAdd n1 i)
      let e0: (O_P2 C (-(K: ℤ))).M0:= ⟨mon C 0 0, fun p hp=>by
        have:= Finset.mem_singleton.mp (Finsupp.support_single_subset hp);rw[this];exact⟨le_rfl, le_rfl⟩⟩
      let e: Fin (n0 + n1 + n2)→ (O_P2 C (-(K: ℤ))).M0:= fun j=>if j= idx then e0 else 0
      refine⟨e, ?_⟩
      change ∑j, (φall j).f0 (e j)= g0 i
      rw[Finset.sum_eq_single idx (fun j _ hne=>by simp only[e, hne, ↓reduceIte, map_zero])
        (fun h=>absurd (Finset.mem_univ _) h)]
      simp only[e, ↓reduceIte, φall, idx, Fin.addCases_left]
      change (1: A0 C) • g0 i= g0 i;exact one_smul _ _
    intro y
    have hy: y∈ Submodule.span (A0 C) (Set.range g0):= by rw[hg0];trivial
    exact Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩;exact hgen i) hy
  ·
    have hgen:∀i: Fin n1, g1 i∈ LinearMap.range Φ.f1:= fun i=>by
      let idx: Fin (n0 + n1 + n2):= Fin.castAdd n2 (Fin.natAdd n0 i)
      let e1: (O_P2 C (-(K: ℤ))).M1:= ⟨mon C (-(K: ℤ)) 0, fun p hp=>by
        have:= Finset.mem_singleton.mp (Finsupp.support_single_subset hp);rw[this];exact⟨by omega, le_rfl⟩⟩
      let e: Fin (n0 + n1 + n2)→ (O_P2 C (-(K: ℤ))).M1:= fun j=>if j= idx then e1 else 0
      refine⟨e, ?_⟩
      change ∑j, (φall j).f1 (e j)= g1 i
      rw[Finset.sum_eq_single idx (fun j _ hne=>by simp only[e, hne, ↓reduceIte, map_zero])
        (fun h=>absurd (Finset.mem_univ _) h)]
      simp only[e, ↓reduceIte, φall, idx, Fin.addCases_left, Fin.addCases_right]
      convert one_smul (A1 C) (g1 i)
      change (⟨mon C (K: ℤ) 0 * mon C (-(K: ℤ)) 0, _⟩: A1 C) • g1 i= (1: A1 C) • g1 i
      congr 1;apply Subtype.ext;change mon C (K: ℤ) 0 * mon C (-(K: ℤ)) 0= 1;rw[mon_mul];simp[mon_zero_zero]
    intro y
    have hy: y∈ Submodule.span (A1 C) (Set.range g1):= by rw[hg1];trivial
    exact Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩;exact hgen i) hy
  ·
    have hgen:∀i: Fin n2, g2 i∈ LinearMap.range Φ.f2:= fun i=>by
      let idx: Fin (n0 + n1 + n2):= Fin.natAdd (n0 + n1) i
      let e2: (O_P2 C (-(K: ℤ))).M2:= ⟨mon C 0 (-(K: ℤ)), fun p hp=>by
        have:= Finset.mem_singleton.mp (Finsupp.support_single_subset hp);rw[this];exact⟨by omega, le_rfl⟩⟩
      let e: Fin (n0 + n1 + n2)→ (O_P2 C (-(K: ℤ))).M2:= fun j=>if j= idx then e2 else 0
      refine⟨e, ?_⟩
      change ∑j, (φall j).f2 (e j)= g2 i
      rw[Finset.sum_eq_single idx (fun j _ hne=>by simp only[e, hne, ↓reduceIte, map_zero])
        (fun h=>absurd (Finset.mem_univ _) h)]
      simp only[e, ↓reduceIte, φall, idx, Fin.addCases_right]
      convert one_smul (A2 C) (g2 i)
      change (⟨mon C 0 (K: ℤ) * mon C 0 (-(K: ℤ)), _⟩: A2 C) • g2 i= (1: A2 C) • g2 i
      congr 1;apply Subtype.ext;change mon C 0 (K: ℤ) * mon C 0 (-(K: ℤ))= 1;rw[mon_mul];simp[mon_zero_zero]
    intro y
    have hy: y∈ Submodule.span (A2 C) (Set.range g2):= by rw[hg2];trivial
    exact Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩;exact hgen i) hy
theorem finiteDimensional_H2(F:P2Coh C):FiniteDimensional C (P2Coh.H2 F):=by
 obtain⟨n,k,φ,hφ⟩:=exists_surj_from_finSumO F
 let E:=P2Coh.sesOfSurj φ hφ
 have:=finiteDimensional_H2_finSumO (C:=C) n (-(k:ℤ))
 exact Module.Finite.of_surjective (P2Coh.H2_map E.π) (P2Coh.H2_π_surj E)
theorem finiteDimensional_H1(F:P2Coh C):FiniteDimensional C (P2Coh.H1 F):=by
 obtain⟨n,k,φ,hφ⟩:=exists_surj_from_finSumO F
 let E:=P2Coh.sesOfSurj φ hφ
 have:=finiteDimensional_H1_finSumO (C:=C) n (-(k:ℤ))
 have:=finiteDimensional_H2 (P2Coh.kerCoh φ)
 exact P2Coh.finiteDimensional_of_exact (P2Coh.H1_map E.π) (P2Coh.delta1 E) (P2Coh.exact_H1D E)
theorem finiteDimensional_H0(F:P2Coh C):FiniteDimensional C (P2Coh.H0 F):=by
 obtain⟨n,k,φ,hφ⟩:=exists_surj_from_finSumO F
 let E:=P2Coh.sesOfSurj φ hφ
 have:=finiteDimensional_H0_finSumO (C:=C) n (-(k:ℤ))
 have:=finiteDimensional_H1 (P2Coh.kerCoh φ)
 exact P2Coh.finiteDimensional_of_exact (P2Coh.H0_map E.π) (P2Coh.delta0 E) (P2Coh.exact_H0D E)
theorem chi_add_of_ses{A B D:P2Coh C}(E:P2Coh.SES A B D):
  P2Coh.chi B=P2Coh.chi A+P2Coh.chi D:=by
 have:=finiteDimensional_H0 A;have:=finiteDimensional_H1 A;have:=finiteDimensional_H2 A
 have:=finiteDimensional_H0 B;have:=finiteDimensional_H1 B;have:=finiteDimensional_H2 B
 have:=finiteDimensional_H0 D;have:=finiteDimensional_H1 D;have:=finiteDimensional_H2 D
 exact P2Coh.chi_add_of_ses E
end SerreFiniteness
end
end P2CechCore7000
end
end
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

namespace P2CechSerre7000
set_option autoImplicit false
noncomputable section
open IsLocalRing LocalSurface2D7000 SurfaceAtlas7000 SurfaceInter7000 ProjNoetherP27000 P2CechCore7000
section LaurEmbed
variable{C K:Type*} [Field C][Field K][Algebra C K]
private def laurMonHom{S:SmoothProjSurface C K}(π:P2Projection S):
  Multiplicative (ℤ×ℤ) →* K where
 toFun p:=π.u^(Multiplicative.toAdd p).1*π.v^(Multiplicative.toAdd p).2
 map_one':=by simp
 map_mul' p q:=by
  change π.u^((Multiplicative.toAdd p).1+(Multiplicative.toAdd q).1) *
    π.v^((Multiplicative.toAdd p).2+(Multiplicative.toAdd q).2)=_
  rw[zpow_add₀ π.u_ne0,zpow_add₀ π.v_ne0];ring
def laurEmbed{S:SmoothProjSurface C K}(π:P2Projection S):Laur2 C →ₐ[C] K:=
 AddMonoidAlgebra.liftNCAlgHom (Algebra.ofId C K) (laurMonHom π) fun _ _=>Algebra.commutes _ _
lemma laurEmbed_single{S:SmoothProjSurface C K}(π:P2Projection S)(p:ℤ×ℤ)(c:C):
  laurEmbed π (AddMonoidAlgebra.single p c)=algebraMap C K c*(π.u^p.1*π.v^p.2):=by
 change AddMonoidAlgebra.liftNC (Algebra.ofId C K).toRingHom (laurMonHom π) (AddMonoidAlgebra.single p c)=_
 rw[AddMonoidAlgebra.liftNC_single];rfl
lemma laurEmbed_mon{S:SmoothProjSurface C K}(π:P2Projection S)(i j:ℤ):
  laurEmbed π (mon C i j)=π.u^i*π.v^j:=by
 unfold mon;rw[laurEmbed_single,map_one,one_mul]
lemma laurEmbed_apply{S:SmoothProjSurface C K}(π:P2Projection S)(f:Laur2 C):
  laurEmbed π f= ∑p∈f.coeff.support,algebraMap C K (f.coeff p)*(π.u^p.1*π.v^p.2):=by
 conv_lhs=>rw[←AddMonoidAlgebra.sum_coeff_single f,Finsupp.sum]
 rw[map_sum]
 exact Finset.sum_congr rfl fun p _=>laurEmbed_single π p (f.coeff p)
lemma laurEmbed_injective{S:SmoothProjSurface C K}(π:P2Projection S):
  Function.Injective (laurEmbed π):=by
 rw[injective_iff_map_eq_zero]
 intro f hf
 classical
 let N:ℕ:=f.coeff.support.sup fun p=>max (-p.1).toNat (-p.2).toNat
 let g:Laur2 C:=mon C (N:ℤ) (N:ℤ)*f
 have hg_nonneg:∀p∈g.coeff.support,0≤p.1∧0≤p.2:=fun p hp=>by
  have h1:=Finsupp.mem_support_iff.mp hp
  rw[mul_mon_coeff] at h1
  have hmem:=Finsupp.mem_support_iff.mpr h1
  have hle:max (-(p.1-(N:ℤ))).toNat (-(p.2-(N:ℤ))).toNat≤N:=
   Finset.le_sup (f:=fun q:ℤ×ℤ=>max (-q.1).toNat (-q.2).toNat) hmem
  omega
 have hg_ev0:laurEmbed π g=0:=by
  rw[map_mul,hf,mul_zero]
 let P:MvPolynomial (Fin 2) C:=
  ∑p∈g.coeff.support,
   MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ![p.1.toNat,p.2.toNat]) (g.coeff p)
 have hP_ev:MvPolynomial.aeval (![π.u,π.v]:Fin 2→K) P=0:=by
  rw[←hg_ev0,laurEmbed_apply,map_sum]
  refine Finset.sum_congr rfl fun p hp=> ?_
  obtain⟨hp1,hp2⟩:=hg_nonneg p hp
  rw[MvPolynomial.aeval_monomial,Finsupp.prod_fintype _ _ (fun _=>pow_zero _),Fin.prod_univ_two]
  have h0:(Finsupp.equivFunOnFinite.symm ![p.1.toNat,p.2.toNat]) 0=p.1.toNat:=rfl
  have h1:(Finsupp.equivFunOnFinite.symm ![p.1.toNat,p.2.toNat]) 1=p.2.toNat:=rfl
  rw[h0,h1]
  simp only[Matrix.cons_val_zero,Matrix.cons_val_one]
  rw[←zpow_natCast π.u, ←zpow_natCast π.v,Int.toNat_of_nonneg hp1,Int.toNat_of_nonneg hp2]
 have hP0:P=0:=(algebraicIndependent_iff.mp π.algIndep) P hP_ev
 have hg0:g=0:=by
  apply AddMonoidAlgebra.ext;apply Finsupp.ext;intro p
  rw[AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply]
  by_cases hp:p∈g.coeff.support
  · obtain⟨hp1,hp2⟩:=hg_nonneg p hp
    let e:Fin 2 →₀ ℕ:=Finsupp.equivFunOnFinite.symm ![p.1.toNat,p.2.toNat]
    have hce:P.coeff e=0:=by rw[hP0];simp
    rw[MvPolynomial.coeff_sum] at hce
    rw[Finset.sum_eq_single p
     (fun q hq hne=>by
      rw[MvPolynomial.coeff_monomial]
      have hne':Finsupp.equivFunOnFinite.symm ![q.1.toNat,q.2.toNat]≠e:=by
       intro heq;apply hne
       obtain⟨hq1,hq2⟩:=hg_nonneg q hq
       have h0:q.1.toNat=p.1.toNat:=congr_arg (fun v=>v 0) heq
       have h1:q.2.toNat=p.2.toNat:=congr_arg (fun v=>v 1) heq
       ext<;>omega
      simp[hne'])
     (fun h=>absurd hp h),MvPolynomial.coeff_monomial] at hce
    simpa[e] using hce
  · exact Finsupp.notMem_support_iff.mp hp
 have hf_eq:f=mon C (-(N:ℤ)) (-(N:ℤ))*g:=by
  dsimp only[g];rw[←mul_assoc,mon_mul];simp[mon_zero_zero]
 rw[hf_eq,hg0,mul_zero]
lemma laurEmbed_A0_le_P0{S:SmoothProjSurface C K}(π:P2Projection S){a:Laur2 C}(ha:a∈A0 C):
  laurEmbed π a∈π.P 0:=by
 rw[A0_eq_adjoin] at ha
 refine Algebra.adjoin_induction ?_ (fun c=>by rw[AlgHom.commutes];exact(π.P 0).algebraMap_mem c)
  (fun _ _ _ _ h1 h2=>by rw[map_add];exact(π.P 0).add_mem h1 h2)
  (fun _ _ _ _ h1 h2=>by rw[map_mul];exact(π.P 0).mul_mem h1 h2) ha
 rintro _ (rfl | rfl)
 · rw[laurEmbed_mon,zpow_one,zpow_zero,mul_one];exact π.ratio_y_mem_P 0 1
 · rw[laurEmbed_mon,zpow_zero,zpow_one,one_mul];exact π.ratio_y_mem_P 0 2
lemma laurEmbed_A1_le_P1{S:SmoothProjSurface C K}(π:P2Projection S){a:Laur2 C}(ha:a∈A1 C):
  laurEmbed π a∈π.P 1:=by
 rw[A1_eq_adjoin] at ha
 refine Algebra.adjoin_induction ?_ (fun c=>by rw[AlgHom.commutes];exact(π.P 1).algebraMap_mem c)
  (fun _ _ _ _ h1 h2=>by rw[map_add];exact(π.P 1).add_mem h1 h2)
  (fun _ _ _ _ h1 h2=>by rw[map_mul];exact(π.P 1).mul_mem h1 h2) ha
 rintro _ (rfl | rfl)
 · rw[laurEmbed_mon,zpow_neg_one,zpow_zero,mul_one]
   change (π.y 1/π.y 0)⁻¹∈π.P 1;rw[inv_div];exact π.ratio_y_mem_P 1 0
 · rw[laurEmbed_mon,zpow_neg_one,zpow_one]
   have hvu:π.u⁻¹*π.v=π.y 2/π.y 1:=by
    change (π.y 1/π.y 0)⁻¹*(π.y 2/π.y 0)=π.y 2/π.y 1
    field_simp [π.y_ne0 0,π.y_ne0 1]
   rw[hvu];exact π.ratio_y_mem_P 1 2
lemma laurEmbed_A2_le_P2{S:SmoothProjSurface C K}(π:P2Projection S){a:Laur2 C}(ha:a∈A2 C):
  laurEmbed π a∈π.P 2:=by
 rw[A2_eq_adjoin] at ha
 refine Algebra.adjoin_induction ?_ (fun c=>by rw[AlgHom.commutes];exact(π.P 2).algebraMap_mem c)
  (fun _ _ _ _ h1 h2=>by rw[map_add];exact(π.P 2).add_mem h1 h2)
  (fun _ _ _ _ h1 h2=>by rw[map_mul];exact(π.P 2).mul_mem h1 h2) ha
 rintro _ (rfl | rfl)
 · rw[laurEmbed_mon,zpow_zero,zpow_neg_one,one_mul]
   change (π.y 2/π.y 0)⁻¹∈π.P 2;rw[inv_div];exact π.ratio_y_mem_P 2 0
 · rw[laurEmbed_mon,zpow_one,zpow_neg_one]
   have huv:π.u*π.v⁻¹=π.y 1/π.y 2:=by
    change (π.y 1/π.y 0)*(π.y 2/π.y 0)⁻¹=π.y 1/π.y 2
    field_simp [π.y_ne0 0,π.y_ne0 2]
   rw[huv];exact π.ratio_y_mem_P 2 1
lemma mem_P0_exists_A0{S:SmoothProjSurface C K}(π:P2Projection S){x:K}(hx:x∈π.P 0):
  ∃a:A0 C,laurEmbed π a.1=x:=by
 refine Algebra.adjoin_induction ?_
  (fun c=>⟨algebraMap C (A0 C) c,by rw[Subalgebra.coe_algebraMap,AlgHom.commutes]⟩)
  (fun _ _ _ _ ⟨a,ha⟩ ⟨b,hb⟩=>⟨a+b,by rw[Subalgebra.coe_add,map_add,ha,hb]⟩)
  (fun _ _ _ _ ⟨a,ha⟩ ⟨b,hb⟩=>⟨a*b,by rw[Subalgebra.coe_mul,map_mul,ha,hb]⟩) hx
 rintro _ ⟨b,rfl⟩
 fin_cases b
 · exact⟨1,by rw[OneMemClass.coe_one,map_one];exact(div_self (π.y_ne0 0)).symm⟩
 · exact⟨uA0,by change laurEmbed π (mon C 1 0)=π.y 1/π.y 0;rw[laurEmbed_mon,zpow_one,zpow_zero,mul_one];rfl⟩
 · exact⟨vA0,by change laurEmbed π (mon C 0 1)=π.y 2/π.y 0;rw[laurEmbed_mon,zpow_zero,zpow_one,one_mul];rfl⟩
lemma mem_P1_exists_A1{S:SmoothProjSurface C K}(π:P2Projection S){x:K}(hx:x∈π.P 1):
  ∃a:A1 C,laurEmbed π a.1=x:=by
 refine Algebra.adjoin_induction ?_
  (fun c=>⟨algebraMap C (A1 C) c,by rw[Subalgebra.coe_algebraMap,AlgHom.commutes]⟩)
  (fun _ _ _ _ ⟨a,ha⟩ ⟨b,hb⟩=>⟨a+b,by rw[Subalgebra.coe_add,map_add,ha,hb]⟩)
  (fun _ _ _ _ ⟨a,ha⟩ ⟨b,hb⟩=>⟨a*b,by rw[Subalgebra.coe_mul,map_mul,ha,hb]⟩) hx
 rintro _ ⟨b,rfl⟩
 fin_cases b
 · refine⟨uInvA1, ?_⟩
   change laurEmbed π (mon C (-1) 0)=π.y 0/π.y 1
   rw[laurEmbed_mon,zpow_neg_one,zpow_zero,mul_one];change (π.y 1/π.y 0)⁻¹=_;rw[inv_div]
 · exact⟨1,by rw[OneMemClass.coe_one,map_one];exact(div_self (π.y_ne0 1)).symm⟩
 · refine⟨vuA1, ?_⟩
   change laurEmbed π (mon C (-1) 1)=π.y 2/π.y 1
   rw[laurEmbed_mon,zpow_neg_one,zpow_one]
   change (π.y 1/π.y 0)⁻¹*(π.y 2/π.y 0)=π.y 2/π.y 1
   field_simp [π.y_ne0 0,π.y_ne0 1]
lemma mem_P2_exists_A2{S:SmoothProjSurface C K}(π:P2Projection S){x:K}(hx:x∈π.P 2):
  ∃a:A2 C,laurEmbed π a.1=x:=by
 refine Algebra.adjoin_induction ?_
  (fun c=>⟨algebraMap C (A2 C) c,by rw[Subalgebra.coe_algebraMap,AlgHom.commutes]⟩)
  (fun _ _ _ _ ⟨a,ha⟩ ⟨b,hb⟩=>⟨a+b,by rw[Subalgebra.coe_add,map_add,ha,hb]⟩)
  (fun _ _ _ _ ⟨a,ha⟩ ⟨b,hb⟩=>⟨a*b,by rw[Subalgebra.coe_mul,map_mul,ha,hb]⟩) hx
 rintro _ ⟨b,rfl⟩
 fin_cases b
 · refine⟨vInvA2, ?_⟩
   change laurEmbed π (mon C 0 (-1))=π.y 0/π.y 2
   rw[laurEmbed_mon,zpow_zero,zpow_neg_one,one_mul];change (π.y 2/π.y 0)⁻¹=_;rw[inv_div]
 · refine⟨uvA2, ?_⟩
   change laurEmbed π (mon C 1 (-1))=π.y 1/π.y 2
   rw[laurEmbed_mon,zpow_one,zpow_neg_one]
   change (π.y 1/π.y 0)*(π.y 2/π.y 0)⁻¹=π.y 1/π.y 2
   field_simp [π.y_ne0 0,π.y_ne0 2]
 · exact⟨1,by rw[OneMemClass.coe_one,map_one];exact(div_self (π.y_ne0 2)).symm⟩
def equivP0{S:SmoothProjSurface C K}(π:P2Projection S):A0 C ≃ₐ[C] π.P 0:=
 AlgEquiv.ofBijective
  ((laurEmbed π).comp (A0 C).val |>.codRestrict (π.P 0) fun a=>laurEmbed_A0_le_P0 π a.2)
  ⟨fun _ _ h=>Subtype.ext (laurEmbed_injective π (congr_arg Subtype.val h)),
   fun y=>let⟨a,ha⟩:=mem_P0_exists_A0 π y.2;⟨a,Subtype.ext ha⟩⟩
def equivP1{S:SmoothProjSurface C K}(π:P2Projection S):A1 C ≃ₐ[C] π.P 1:=
 AlgEquiv.ofBijective
  ((laurEmbed π).comp (A1 C).val |>.codRestrict (π.P 1) fun a=>laurEmbed_A1_le_P1 π a.2)
  ⟨fun _ _ h=>Subtype.ext (laurEmbed_injective π (congr_arg Subtype.val h)),
   fun y=>let⟨a,ha⟩:=mem_P1_exists_A1 π y.2;⟨a,Subtype.ext ha⟩⟩
def equivP2{S:SmoothProjSurface C K}(π:P2Projection S):A2 C ≃ₐ[C] π.P 2:=
 AlgEquiv.ofBijective
  ((laurEmbed π).comp (A2 C).val |>.codRestrict (π.P 2) fun a=>laurEmbed_A2_le_P2 π a.2)
  ⟨fun _ _ h=>Subtype.ext (laurEmbed_injective π (congr_arg Subtype.val h)),
   fun y=>let⟨a,ha⟩:=mem_P2_exists_A2 π y.2;⟨a,Subtype.ext ha⟩⟩
lemma laurEmbed_A01_mem_D{S:SmoothProjSurface C K}(π:P2Projection S){D:S.toProjModel.PrimeDiv}
  (h0:π.B 0≤D.1)(h1:π.B 1≤D.1){a:Laur2 C}(ha:a∈A01 C):
  laurEmbed π a∈D.1:=by
 rw[laurEmbed_apply]
 refine D.1.sum_mem fun p hp=>D.1.mul_mem (D.1.algebraMap_mem _) ?_
 have hp2:0≤p.2:=ha p hp
 have hu:π.u∈D.1:=h0 (π.P_le_B 0 (π.ratio_y_mem_P 0 1))
 have huinv:π.u⁻¹∈D.1:=by
  have:π.y 0/π.y 1∈D.1:=h1 (π.P_le_B 1 (π.ratio_y_mem_P 1 0))
  change (π.y 1/π.y 0)⁻¹∈D.1;rwa[inv_div]
 have hv:π.v∈D.1:=h0 (π.P_le_B 0 (π.ratio_y_mem_P 0 2))
 have hupow:π.u^p.1∈D.1:=by
  cases p.1 with
  | ofNat n=>change π.u^(n:ℤ)∈D.1;rw[zpow_natCast];exact D.1.toSubring.pow_mem hu n
  | negSucc n=>rw[zpow_negSucc, ←inv_pow];exact D.1.toSubring.pow_mem huinv (n+1)
 have hvpow:π.v^p.2∈D.1:=by
  rw[←Int.toNat_of_nonneg hp2,zpow_natCast];exact D.1.toSubring.pow_mem hv p.2.toNat
 exact D.1.mul_mem hupow hvpow
lemma laurEmbed_A02_mem_D{S:SmoothProjSurface C K}(π:P2Projection S){D:S.toProjModel.PrimeDiv}
  (h0:π.B 0≤D.1)(h2:π.B 2≤D.1){a:Laur2 C}(ha:a∈A02 C):
  laurEmbed π a∈D.1:=by
 rw[laurEmbed_apply]
 refine D.1.sum_mem fun p hp=>D.1.mul_mem (D.1.algebraMap_mem _) ?_
 have hp1:0≤p.1:=ha p hp
 have hu:π.u∈D.1:=h0 (π.P_le_B 0 (π.ratio_y_mem_P 0 1))
 have hv:π.v∈D.1:=h0 (π.P_le_B 0 (π.ratio_y_mem_P 0 2))
 have hvinv:π.v⁻¹∈D.1:=by
  have:π.y 0/π.y 2∈D.1:=h2 (π.P_le_B 2 (π.ratio_y_mem_P 2 0))
  change (π.y 2/π.y 0)⁻¹∈D.1;rwa[inv_div]
 have hupow:π.u^p.1∈D.1:=by
  rw[←Int.toNat_of_nonneg hp1,zpow_natCast];exact D.1.toSubring.pow_mem hu p.1.toNat
 have hvpow:π.v^p.2∈D.1:=by
  cases p.2 with
  | ofNat n=>change π.v^(n:ℤ)∈D.1;rw[zpow_natCast];exact D.1.toSubring.pow_mem hv n
  | negSucc n=>rw[zpow_negSucc, ←inv_pow];exact D.1.toSubring.pow_mem hvinv (n+1)
 exact D.1.mul_mem hupow hvpow
lemma laurEmbed_A12_mem_D{S:SmoothProjSurface C K}(π:P2Projection S){D:S.toProjModel.PrimeDiv}
  (h1:π.B 1≤D.1)(h2:π.B 2≤D.1){a:Laur2 C}(ha:a∈A12 C):
  laurEmbed π a∈D.1:=by
 rw[laurEmbed_apply]
 refine D.1.sum_mem fun p hp=>D.1.mul_mem (D.1.algebraMap_mem _) ?_
 have hsum:p.1+p.2≤0:=ha p hp
 have huinv:π.u⁻¹∈D.1:=by
  have:π.y 0/π.y 1∈D.1:=h1 (π.P_le_B 1 (π.ratio_y_mem_P 1 0))
  change (π.y 1/π.y 0)⁻¹∈D.1;rwa[inv_div]
 have hvinv:π.v⁻¹∈D.1:=by
  have:π.y 0/π.y 2∈D.1:=h2 (π.P_le_B 2 (π.ratio_y_mem_P 2 0))
  change (π.y 2/π.y 0)⁻¹∈D.1;rwa[inv_div]
 have hvu:π.u⁻¹*π.v∈D.1:=by
  have:π.y 2/π.y 1∈D.1:=h1 (π.P_le_B 1 (π.ratio_y_mem_P 1 2))
  rwa[show π.y 2/π.y 1=π.u⁻¹*π.v from by
   change π.y 2/π.y 1=(π.y 1/π.y 0)⁻¹*(π.y 2/π.y 0);field_simp [π.y_ne0 0,π.y_ne0 1]] at this
 have huv:π.u*π.v⁻¹∈D.1:=by
  have:π.y 1/π.y 2∈D.1:=h2 (π.P_le_B 2 (π.ratio_y_mem_P 2 1))
  rwa[show π.y 1/π.y 2=π.u*π.v⁻¹ from by
   change π.y 1/π.y 2=(π.y 1/π.y 0)*(π.y 2/π.y 0)⁻¹;field_simp [π.y_ne0 0,π.y_ne0 2]] at this
 by_cases hp2:0≤p.2
 · let a':=(-(p.1+p.2)).toNat
   let b':=p.2.toNat
   have hEq:π.u^p.1*π.v^p.2=(π.u⁻¹)^a'*(π.u⁻¹*π.v)^b':=by
    rw[mul_pow, ←zpow_natCast, ←zpow_natCast, ←zpow_natCast,inv_zpow,inv_zpow,
     ←zpow_neg, ←zpow_neg, ←mul_assoc, ←zpow_add₀ π.u_ne0]
    congr 1
    · congr 1;simp only[a',b',Int.toNat_of_nonneg (show 0≤ -(p.1+p.2) by omega),
       Int.toNat_of_nonneg hp2];omega
    · congr 1;exact(Int.toNat_of_nonneg hp2).symm
   rw[hEq];exact D.1.mul_mem (D.1.toSubring.pow_mem huinv a') (D.1.toSubring.pow_mem hvu b')
 · by_cases hp1:0≤p.1
   · let a':=(-(p.1+p.2)).toNat
     let b':=p.1.toNat
     have hEq:π.u^p.1*π.v^p.2=(π.v⁻¹)^a'*(π.u*π.v⁻¹)^b':=by
      rw[mul_pow, ←zpow_natCast, ←zpow_natCast, ←zpow_natCast,inv_zpow,inv_zpow,
       ←zpow_neg, ←zpow_neg,mul_comm (π.v^(-(a':ℤ))),mul_assoc,mul_comm (π.v^(-(b':ℤ))),
       ←zpow_add₀ π.v_ne0]
      congr 1
      · congr 1;exact(Int.toNat_of_nonneg hp1).symm
      · congr 1;simp only[a',b',Int.toNat_of_nonneg (show 0≤ -(p.1+p.2) by omega),
         Int.toNat_of_nonneg hp1];omega
     rw[hEq];exact D.1.mul_mem (D.1.toSubring.pow_mem hvinv a') (D.1.toSubring.pow_mem huv b')
   · have hp1':0≤ -p.1:=by omega
     have hp2':0≤ -p.2:=by omega
     have hEq:π.u^p.1*π.v^p.2=(π.u⁻¹)^(-p.1).toNat*(π.v⁻¹)^(-p.2).toNat:=by
      rw[←zpow_natCast, ←zpow_natCast,inv_zpow,inv_zpow, ←zpow_neg, ←zpow_neg,
       Int.toNat_of_nonneg hp1',Int.toNat_of_nonneg hp2',neg_neg,neg_neg]
     rw[hEq];exact D.1.mul_mem (D.1.toSubring.pow_mem huinv _) (D.1.toSubring.pow_mem hvinv _)
lemma laurEmbed_Laur2_mem_D{S:SmoothProjSurface C K}(π:P2Projection S){D:S.toProjModel.PrimeDiv}
  (h0:π.B 0≤D.1)(h1:π.B 1≤D.1)(h2:π.B 2≤D.1)(a:Laur2 C):
  laurEmbed π a∈D.1:=by
 rw[laurEmbed_apply]
 refine D.1.sum_mem fun p _=>D.1.mul_mem (D.1.algebraMap_mem _) ?_
 have hu:π.u∈D.1:=h0 (π.P_le_B 0 (π.ratio_y_mem_P 0 1))
 have huinv:π.u⁻¹∈D.1:=by
  have:π.y 0/π.y 1∈D.1:=h1 (π.P_le_B 1 (π.ratio_y_mem_P 1 0))
  change (π.y 1/π.y 0)⁻¹∈D.1;rwa[inv_div]
 have hv:π.v∈D.1:=h0 (π.P_le_B 0 (π.ratio_y_mem_P 0 2))
 have hvinv:π.v⁻¹∈D.1:=by
  have:π.y 0/π.y 2∈D.1:=h2 (π.P_le_B 2 (π.ratio_y_mem_P 2 0))
  change (π.y 2/π.y 0)⁻¹∈D.1;rwa[inv_div]
 have hupow:π.u^p.1∈D.1:=by
  cases p.1 with
  | ofNat n=>change π.u^(n:ℤ)∈D.1;rw[zpow_natCast];exact D.1.toSubring.pow_mem hu n
  | negSucc n=>rw[zpow_negSucc, ←inv_pow];exact D.1.toSubring.pow_mem huinv (n+1)
 have hvpow:π.v^p.2∈D.1:=by
  cases p.2 with
  | ofNat n=>change π.v^(n:ℤ)∈D.1;rw[zpow_natCast];exact D.1.toSubring.pow_mem hv n
  | negSucc n=>rw[zpow_negSucc, ←inv_pow];exact D.1.toSubring.pow_mem hvinv (n+1)
 exact D.1.mul_mem hupow hvpow
structure KOver{S:SmoothProjSurface C K} (π:P2Projection S) where
 val:K
namespace KOver
variable{S:SmoothProjSurface C K}{π:P2Projection S}
@[ext] lemma ext {x y:KOver π} (h:x.val=y.val):x=y:=by
 cases x;cases y;congr
instance:AddCommGroup (KOver π) where
 add x y:=⟨x.val+y.val⟩
 zero:=⟨0⟩
 neg x:=⟨-x.val⟩
 sub x y:=⟨x.val-y.val⟩
 nsmul n x:=⟨n•x.val⟩
 zsmul n x:=⟨n•x.val⟩
 add_assoc _ _ _:=ext (add_assoc _ _ _)
 zero_add _:=ext (zero_add _)
 add_zero _:=ext (add_zero _)
 neg_add_cancel _:=ext (neg_add_cancel _)
 add_comm _ _:=ext (add_comm _ _)
 sub_eq_add_neg _ _:=ext (sub_eq_add_neg _ _)
 nsmul_zero _:=ext (zero_smul ℕ _)
 nsmul_succ _ _:=ext (succ_nsmul _ _)
 zsmul_zero' _:=ext (zero_smul ℤ _)
 zsmul_succ' n x:=ext (by change ((n:ℤ)+1)•x.val=(n:ℤ)•x.val+x.val;rw[add_smul,one_smul])
 zsmul_neg' n x:=ext (by change (Int.negSucc n)•x.val= -((n+1:ℤ)•x.val);rw[Int.negSucc_eq,neg_smul])
instance:Module C (KOver π) where
 smul c x:=⟨algebraMap C K c*x.val⟩
 one_smul x:=ext (by change algebraMap C K 1*x.val=x.val;rw[map_one,one_mul])
 mul_smul c d x:=ext (by change algebraMap C K (c*d)*x.val=algebraMap C K c*(algebraMap C K d*x.val);rw[map_mul,mul_assoc])
 smul_zero c:=ext (mul_zero _)
 smul_add c x y:=ext (mul_add _ _ _)
 add_smul c d x:=ext (by change algebraMap C K (c+d)*x.val=algebraMap C K c*x.val+algebraMap C K d*x.val;rw[map_add,add_mul])
 zero_smul x:=ext (by change algebraMap C K 0*x.val=0;rw[map_zero,zero_mul])
instance:Module (Laur2 C) (KOver π) where
 smul f x:=⟨laurEmbed π f*x.val⟩
 one_smul x:=ext (by change laurEmbed π 1*x.val=x.val;rw[map_one,one_mul])
 mul_smul f g x:=ext (by change laurEmbed π (f*g)*x.val=laurEmbed π f*(laurEmbed π g*x.val);rw[map_mul,mul_assoc])
 smul_zero f:=ext (mul_zero _)
 smul_add f x y:=ext (mul_add _ _ _)
 add_smul f g x:=ext (by change laurEmbed π (f+g)*x.val=laurEmbed π f*x.val+laurEmbed π g*x.val;rw[map_add,add_mul])
 zero_smul x:=ext (by change laurEmbed π 0*x.val=0;rw[map_zero,zero_mul])
instance:IsScalarTower C (Laur2 C) (KOver π) where
 smul_assoc c f x:=ext (by
  change laurEmbed π (c•f)*x.val=algebraMap C K c*(laurEmbed π f*x.val)
  rw[Algebra.smul_def,map_mul,AlgHom.commutes,mul_assoc])
@[simp] lemma val_zero:(0:KOver π).val=0:=rfl
@[simp] lemma val_add (x y:KOver π):(x+y).val=x.val+y.val:=rfl
@[simp] lemma val_sub (x y:KOver π):(x-y).val=x.val-y.val:=rfl
@[simp] lemma val_neg (x:KOver π):(-x).val= -x.val:=rfl
@[simp] lemma val_smul_C (c:C) (x:KOver π):(c•x).val=algebraMap C K c*x.val:=rfl
@[simp] lemma val_smul_laur (f:Laur2 C) (x:KOver π):(f•x).val=laurEmbed π f*x.val:=rfl
@[simp] lemma val_smul_subalg {A:Subalgebra C (Laur2 C)} (a:A) (x:KOver π):
  (a•x).val=laurEmbed π a.1*x.val:=rfl
end KOver
end LaurEmbed
section OrdValHelpers
variable{C K:Type*} [Field C][Field K][Algebra C K]
lemma ordVal_one(S:SmoothProjSurface C K)(D:S.toProjModel.PrimeDiv):S.ordVal D 1=0:=
 dvrOrd_one D.1
lemma ordVal_mul(S:SmoothProjSurface C K)(D:S.toProjModel.PrimeDiv){f g:K}(hf:f≠0)(hg:g≠0):
  S.ordVal D (f*g)=S.ordVal D f+S.ordVal D g:=
 dvrOrd_mul D.1 hf hg
lemma ordVal_inv(S:SmoothProjSurface C K)(D:S.toProjModel.PrimeDiv)(f:K):
  S.ordVal D f⁻¹= -S.ordVal D f:=
 dvrOrd_inv D.1 f
lemma ordVal_pow(S:SmoothProjSurface C K)(D:S.toProjModel.PrimeDiv){f:K}(hf:f≠0)(n:ℕ):
  S.ordVal D (f^n)=(n:ℤ)*S.ordVal D f:=by
 induction n with
 | zero=>simp[ordVal_one]
 | succ n ih=>
  rw[pow_succ,ordVal_mul S D (pow_ne_zero n hf) hf,ih];push_cast;ring
lemma ordVal_zpow(S:SmoothProjSurface C K)(D:S.toProjModel.PrimeDiv){f:K}(hf:f≠0)(n:ℤ):
  S.ordVal D (f^n)=n*S.ordVal D f:=by
 cases n with
 | ofNat m=>change S.ordVal D (f^(m:ℤ))=(m:ℤ)*S.ordVal D f;rw[zpow_natCast,ordVal_pow S D hf m]
 | negSucc m=>
  rw[zpow_negSucc,ordVal_inv,ordVal_pow S D hf (m+1),Int.negSucc_eq];push_cast;ring
lemma ordVal_add_ge_min(S:SmoothProjSurface C K)(D:S.toProjModel.PrimeDiv)
  {f g:K}(hf:f≠0)(hg:g≠0)(hfg:f+g≠0):
  min (S.ordVal D f) (S.ordVal D g)≤S.ordVal D (f+g):=
 dvrOrd_add_ge_min D.1 hf hg hfg
lemma ordVal_nonneg_iff(S:SmoothProjSurface C K)(D:S.toProjModel.PrimeDiv){f:K}(hf:f≠0):
  0≤S.ordVal D f↔f∈D.1:=
 dvrOrd_nonneg_iff D.1 hf
lemma ordVal_eq_zero_iff_unit(S:SmoothProjSurface C K)(D:S.toProjModel.PrimeDiv){f:K}(hf:f≠0):
  S.ordVal D f=0↔ ∃h:f∈D.1,IsUnit (⟨f,h⟩:D.1):=
 dvrOrd_eq_zero_iff_unit D.1 hf
lemma ordVal_irreducible(S:SmoothProjSurface C K)(D:S.toProjModel.PrimeDiv)
  {ϖ:D.1}(hϖ:Irreducible ϖ):S.ordVal D ϖ.1=1:=by
 have hϖ0:ϖ≠0:=hϖ.ne_zero
 change dvrOrd D.1 ϖ.1=1
 rw[dvrOrd_of_mem D.1 hϖ0]
 have hnat:dvrOrdNat ϖ=1:=by
  set ϖ₀:=(IsDiscreteValuationRing.exists_irreducible D.1).choose
  have hϖ₀:Irreducible ϖ₀:=(IsDiscreteValuationRing.exists_irreducible D.1).choose_spec
  obtain⟨u,hu⟩:=dvrOrdNat_spec hϖ0
  have hpos:1≤dvrOrdNat ϖ:=(dvrOrdNat_pos_iff_mem_maximalIdeal hϖ0).mpr ((IsLocalRing.mem_maximalIdeal _).mpr hϖ.not_isUnit)
  have hle1:dvrOrdNat ϖ≤1:=by
   by_contra hgt;push Not at hgt
   have hsplit:ϖ=((u:D.1)*ϖ₀)*ϖ₀^(dvrOrdNat ϖ-1):=by
    conv_lhs=>rw[hu]
    rw[mul_assoc, ←pow_succ',Nat.sub_add_cancel hpos]
   rcases hϖ.isUnit_or_isUnit hsplit with hu1 | hu2
   · exact hϖ₀.not_isUnit (isUnit_of_mul_isUnit_right hu1)
   · exact hϖ₀.not_isUnit ((isUnit_pow_iff (by omega:dvrOrdNat ϖ-1≠0)).mp hu2)
  omega
 exact_mod_cast hnat
end OrdValHelpers
section OSheafDef
variable{C K:Type*} [Field C][IsAlgClosed C][Field K][Algebra C K]
def divSpace(S:SmoothProjSurface C K)(E:S.Div):Submodule C K where
 carrier:={x:K | x=0∨ ∀D:S.toProjModel.PrimeDiv, -E D≤S.ordVal D x}
 zero_mem':=Or.inl rfl
 add_mem':=fun {x y} hx hy=>by
  by_cases hxy:x+y=0
  · exact Or.inl hxy
  · right;intro D
    by_cases hx0:x=0
    · have hy0:y≠0:=fun h0=>hxy (by rw[hx0,h0,add_zero])
      rw[hx0,zero_add];exact hy.resolve_left hy0 D
    · by_cases hy0:y=0
      · rw[hy0,add_zero];exact hx.resolve_left hx0 D
      · exact le_trans (le_min (hx.resolve_left hx0 D) (hy.resolve_left hy0 D))
         (ordVal_add_ge_min S D hx0 hy0 hxy)
 smul_mem':=fun c {x} hx=>by
  by_cases hc:c=0
  · left;rw[hc,zero_smul]
  · by_cases hx0:x=0
    · left;rw[hx0,smul_zero]
    · right;intro D
      have hcK:algebraMap C K c≠0:=(map_ne_zero _).mpr hc
      have hord_c:S.ordVal D (algebraMap C K c)=0:=by
       refine(ordVal_eq_zero_iff_unit S D hcK).mpr ⟨D.1.algebraMap_mem c, ?_⟩
       exact isUnit_iff_exists_inv.mpr ⟨⟨algebraMap C K c⁻¹,D.1.algebraMap_mem c⁻¹⟩,
        Subtype.ext (by change algebraMap C K c*algebraMap C K c⁻¹=1;rw[←map_mul,mul_inv_cancel₀ hc,map_one])⟩
      rw[Algebra.smul_def,ordVal_mul S D hcK hx0,hord_c,zero_add]
      exact hx.resolve_left hx0 D
omit [IsAlgClosed C] in
lemma mem_divSpace_iff{S:SmoothProjSurface C K}{E:S.Div}{x:K}:
  x∈divSpace S E↔x=0∨ ∀D:S.toProjModel.PrimeDiv, -E D≤S.ordVal D x:=Iff.rfl
def sectSubmod{S:SmoothProjSurface C K}(π:P2Projection S)(A:Subalgebra C (Laur2 C))
  (U:S.toProjModel.PrimeDiv→ Prop)
  (hAU:∀D:S.toProjModel.PrimeDiv,U D→ ∀a∈A,laurEmbed π a∈D.1)
  (E:S.Div):Submodule A (KOver π) where
 carrier:={x:KOver π | x.val=0∨ ∀D:S.toProjModel.PrimeDiv,U D→ -E D≤S.ordVal D x.val}
 zero_mem':=Or.inl rfl
 add_mem':=fun {x y} hx hy=>by
  by_cases hxy:(x+y).val=0
  · exact Or.inl hxy
  · right;intro D hUD
    by_cases hx0:x.val=0
    · have hy0:y.val≠0:=fun h0=>hxy (by simp[hx0,h0])
      rw[KOver.val_add,hx0,zero_add];exact hy.resolve_left hy0 D hUD
    · by_cases hy0:y.val=0
      · rw[KOver.val_add,hy0,add_zero];exact hx.resolve_left hx0 D hUD
      · exact le_trans (le_min (hx.resolve_left hx0 D hUD) (hy.resolve_left hy0 D hUD))
         (ordVal_add_ge_min S D hx0 hy0 hxy)
 smul_mem':=fun a {x} hx=>by
  by_cases hax:(a•x).val=0
  · exact Or.inl hax
  · right;intro D hUD
    have hax':laurEmbed π a.1*x.val≠0:=hax
    have ha0:laurEmbed π a.1≠0:=left_ne_zero_of_mul hax'
    have hx0:x.val≠0:=right_ne_zero_of_mul hax'
    have ha_nn:0≤S.ordVal D (laurEmbed π a.1):=
     (ordVal_nonneg_iff S D ha0).mpr (hAU D hUD a.1 a.2)
    change -E D≤S.ordVal D (laurEmbed π a.1*x.val)
    rw[ordVal_mul S D ha0 hx0]
    have hx_ge:=hx.resolve_left hx0 D hUD
    omega
def sectSubmodTop{S:SmoothProjSurface C K}(π:P2Projection S)(E:S.Div):
  Submodule (Laur2 C) (KOver π) where
 carrier:={x:KOver π | x.val=0∨ ∀D:S.toProjModel.PrimeDiv,
  π.B 0≤D.1→π.B 1≤D.1→π.B 2≤D.1→ -E D≤S.ordVal D x.val}
 zero_mem':=Or.inl rfl
 add_mem':=fun {x y} hx hy=>by
  by_cases hxy:(x+y).val=0
  · exact Or.inl hxy
  · right;intro D h0 h1 h2
    by_cases hx0:x.val=0
    · have hy0:y.val≠0:=fun h=>hxy (by simp[hx0,h])
      rw[KOver.val_add,hx0,zero_add];exact hy.resolve_left hy0 D h0 h1 h2
    · by_cases hy0:y.val=0
      · rw[KOver.val_add,hy0,add_zero];exact hx.resolve_left hx0 D h0 h1 h2
      · exact le_trans (le_min (hx.resolve_left hx0 D h0 h1 h2) (hy.resolve_left hy0 D h0 h1 h2))
         (ordVal_add_ge_min S D hx0 hy0 hxy)
 smul_mem':=fun a {x} hx=>by
  by_cases hax:(a•x).val=0
  · exact Or.inl hax
  · right;intro D h0 h1 h2
    have hax':laurEmbed π a*x.val≠0:=hax
    have ha0:laurEmbed π a≠0:=left_ne_zero_of_mul hax'
    have hx0:x.val≠0:=right_ne_zero_of_mul hax'
    have ha_nn:0≤S.ordVal D (laurEmbed π a):=
     (ordVal_nonneg_iff S D ha0).mpr (laurEmbed_Laur2_mem_D π h0 h1 h2 a)
    change -E D≤S.ordVal D (laurEmbed π a*x.val)
    rw[ordVal_mul S D ha0 hx0]
    have hx_ge:=hx.resolve_left hx0 D h0 h1 h2
    omega
private lemma sect_awayLoc{S:SmoothProjSurface C K}(π:P2Projection S)
  {A B:Subalgebra C (Laur2 C)}(hAB:A≤B)
  {U V:S.toProjModel.PrimeDiv→ Prop}
  {hAU:∀D,U D→ ∀f∈A,laurEmbed π f∈D.1}
  {hBV:∀D,V D→ ∀f∈B,laurEmbed π f∈D.1}
  (hVU:∀D,V D→U D)(E:S.Div)
  (a b:Fin 3)(hUa:∀D,U D→π.B a≤D.1)
  (hVb:∀D,U D→π.B b≤D.1→V D)
  (s:A)(hs:laurEmbed π s.1=π.y b/π.y a):
  IsAwayLoc (Subalgebra.inclusion hAB).toRingHom s
   (fun x:sectSubmod π A U hAU E=>
    (⟨x.1,x.2.imp id fun h D hV=>h D (hVU D hV)⟩:sectSubmod π B V hBV E)):=by
 classical
 refine⟨fun _ _=>rfl,fun y=> ?_,fun x hx=>⟨0,by
  rw[pow_zero,one_smul]
  exact Subtype.ext (congr_arg (Subtype.val:sectSubmod π B V hBV E→KOver π) hx)⟩⟩
 by_cases hy0:y.1.val=0
 · refine⟨0,0,Subtype.ext (KOver.ext ?_)⟩
   rw[pow_zero,one_smul];exact hy0.symm
 · have hs0:laurEmbed π s.1≠0:=by rw[hs];exact div_ne_zero (π.y_ne0 b) (π.y_ne0 a)
   let F:Finset S.toProjModel.PrimeDiv:=(S.principalDiv y.1.val).support ∪ E.support
   let n:ℕ:=F.sup fun D=>(-E D-S.ordVal D y.1.val).toNat
   have hmem:((s:A).1^n•y.1:KOver π)∈sectSubmod π A U hAU E:=by
    right;intro D hUD
    rw[KOver.val_smul_laur,map_pow]
    rw[ordVal_mul S D (pow_ne_zero n hs0) hy0,ordVal_pow S D hs0 n]
    have hs_nn:0≤S.ordVal D (laurEmbed π s.1):=
     (ordVal_nonneg_iff S D hs0).mpr (hAU D hUD s.1 s.2)
    by_cases hDb:π.B b≤D.1
    · have hyD:=y.2.resolve_left hy0 D (hVb D hUD hDb)
      have hmul_nn:0≤(n:ℤ)*S.ordVal D (laurEmbed π s.1):=mul_nonneg (Nat.cast_nonneg n) hs_nn
      omega
    · have hHa:π.hyperplaneDiv a D=0:=(π.hyperplaneDiv_eq_zero_iff a D).mpr (hUa D hUD)
      have hHb_ne:π.hyperplaneDiv b D≠0:=fun h0=>hDb ((π.hyperplaneDiv_eq_zero_iff b D).mp h0)
      have hHb_nn:0≤π.hyperplaneDiv b D:=π.hyperplaneDiv_nonneg b D
      have hs_pos:1≤S.ordVal D (laurEmbed π s.1):=by
       have hlin:=congr_arg (fun div:S.Div=>div D) (π.hyperplaneDiv_eq_add_principalDiv a b)
       rw[Finsupp.add_apply,hHa,zero_add,S.principalDiv_apply (div_ne_zero (π.y_ne0 b) (π.y_ne0 a))] at hlin
       rw[hs, ←hlin];omega
      by_cases hDF:D∈F
      · have hle:(-E D-S.ordVal D y.1.val).toNat≤n:=
         Finset.le_sup (f:=fun D'=>(-E D'-S.ordVal D' y.1.val).toNat) hDF
        have h1:(n:ℤ)≤(n:ℤ)*S.ordVal D (laurEmbed π s.1):=by
         calc (n:ℤ)=(n:ℤ)*1:=(mul_one _).symm
          _≤(n:ℤ)*S.ordVal D (laurEmbed π s.1):=mul_le_mul_of_nonneg_left hs_pos (Nat.cast_nonneg n)
        omega
      · have hD1:S.ordVal D y.1.val=0:=by
         have hnot:D∉(S.principalDiv y.1.val).support:=fun h=>hDF (Finset.mem_union_left _ h)
         have h0:=Finsupp.notMem_support_iff.mp hnot
         rwa[S.principalDiv_apply hy0] at h0
        have hD2:E D=0:=Finsupp.notMem_support_iff.mp (fun h=>hDF (Finset.mem_union_right _ h))
        have hmul_nn:0≤(n:ℤ)*S.ordVal D (laurEmbed π s.1):=mul_nonneg (Nat.cast_nonneg n) hs_nn
        omega
   refine⟨n,⟨(s:A).1^n•y.1,hmem⟩,Subtype.ext (KOver.ext ?_)⟩
   change laurEmbed π (s.1^n)*y.1.val=laurEmbed π (s.1^n)*y.1.val
   rfl
private lemma sect_awayLoc_top{S:SmoothProjSurface C K}(π:P2Projection S)
  {A:Subalgebra C (Laur2 C)}
  {U:S.toProjModel.PrimeDiv→ Prop}
  {hAU:∀D,U D→ ∀f∈A,laurEmbed π f∈D.1}
  (hVU:∀D,π.B 0≤D.1→π.B 1≤D.1→π.B 2≤D.1→U D)(E:S.Div)
  (a b:Fin 3)(hUa:∀D,U D→π.B a≤D.1)
  (hVb:∀D,U D→π.B b≤D.1→π.B 0≤D.1∧π.B 1≤D.1∧π.B 2≤D.1)
  (s:A)(hs:laurEmbed π s.1=π.y b/π.y a):
  IsAwayLoc A.val.toRingHom s
   (fun x:sectSubmod π A U hAU E=>
    (⟨x.1,x.2.imp id fun h D h0 h1 h2=>h D (hVU D h0 h1 h2)⟩:sectSubmodTop π E)):=by
 classical
 refine⟨fun _ _=>rfl,fun y=> ?_,fun x hx=>⟨0,by
  rw[pow_zero,one_smul]
  exact Subtype.ext (congr_arg (Subtype.val:sectSubmodTop π E→KOver π) hx)⟩⟩
 by_cases hy0:y.1.val=0
 · refine⟨0,0,Subtype.ext (KOver.ext ?_)⟩
   rw[pow_zero,one_smul];exact hy0.symm
 · have hs0:laurEmbed π s.1≠0:=by rw[hs];exact div_ne_zero (π.y_ne0 b) (π.y_ne0 a)
   let F:Finset S.toProjModel.PrimeDiv:=(S.principalDiv y.1.val).support ∪ E.support
   let n:ℕ:=F.sup fun D=>(-E D-S.ordVal D y.1.val).toNat
   have hmem:(s.1^n•y.1:KOver π)∈sectSubmod π A U hAU E:=by
    right;intro D hUD
    rw[KOver.val_smul_laur,map_pow]
    rw[ordVal_mul S D (pow_ne_zero n hs0) hy0,ordVal_pow S D hs0 n]
    have hs_nn:0≤S.ordVal D (laurEmbed π s.1):=
     (ordVal_nonneg_iff S D hs0).mpr (hAU D hUD s.1 s.2)
    by_cases hDb:π.B b≤D.1
    · obtain⟨h0,h1,h2⟩:=hVb D hUD hDb
      have hyD:=y.2.resolve_left hy0 D h0 h1 h2
      have hmul_nn:0≤(n:ℤ)*S.ordVal D (laurEmbed π s.1):=mul_nonneg (Nat.cast_nonneg n) hs_nn
      omega
    · have hHa:π.hyperplaneDiv a D=0:=(π.hyperplaneDiv_eq_zero_iff a D).mpr (hUa D hUD)
      have hHb_ne:π.hyperplaneDiv b D≠0:=fun h0=>hDb ((π.hyperplaneDiv_eq_zero_iff b D).mp h0)
      have hHb_nn:0≤π.hyperplaneDiv b D:=π.hyperplaneDiv_nonneg b D
      have hs_pos:1≤S.ordVal D (laurEmbed π s.1):=by
       have hlin:=congr_arg (fun div:S.Div=>div D) (π.hyperplaneDiv_eq_add_principalDiv a b)
       rw[Finsupp.add_apply,hHa,zero_add,S.principalDiv_apply (div_ne_zero (π.y_ne0 b) (π.y_ne0 a))] at hlin
       rw[hs, ←hlin];omega
      by_cases hDF:D∈F
      · have hle:(-E D-S.ordVal D y.1.val).toNat≤n:=
         Finset.le_sup (f:=fun D'=>(-E D'-S.ordVal D' y.1.val).toNat) hDF
        have h1:(n:ℤ)≤(n:ℤ)*S.ordVal D (laurEmbed π s.1):=by
         calc (n:ℤ)=(n:ℤ)*1:=(mul_one _).symm
          _≤(n:ℤ)*S.ordVal D (laurEmbed π s.1):=mul_le_mul_of_nonneg_left hs_pos (Nat.cast_nonneg n)
        omega
      · have hD1:S.ordVal D y.1.val=0:=by
         have hnot:D∉(S.principalDiv y.1.val).support:=fun h=>hDF (Finset.mem_union_left _ h)
         have h0:=Finsupp.notMem_support_iff.mp hnot
         rwa[S.principalDiv_apply hy0] at h0
        have hD2:E D=0:=Finsupp.notMem_support_iff.mp (fun h=>hDF (Finset.mem_union_right _ h))
        have hmul_nn:0≤(n:ℤ)*S.ordVal D (laurEmbed π s.1):=mul_nonneg (Nat.cast_nonneg n) hs_nn
        omega
   refine⟨n,⟨s.1^n•y.1,hmem⟩,Subtype.ext (KOver.ext ?_)⟩
   change laurEmbed π (s.1^n)*y.1.val=laurEmbed π (s.1^n)*y.1.val
   rfl
omit [IsAlgClosed C] in
lemma exists_clearing_denom_B{S:SmoothProjSurface C K}(π:P2Projection S)(a:Fin 3)(E:S.Div):
  ∃t:π.B a,t.1≠0∧ ∀D:S.toProjModel.PrimeDiv,π.B a≤D.1→E D≤S.ordVal D t.1:=by
 classical
 have:IsFractionRing (π.B a) K:=π.B_isFractionRing a
 have hex_r:∀D:S.toProjModel.PrimeDiv,π.B a≤D.1→ ∃r:π.B a,r.1≠0∧1≤S.ordVal D r.1:=by
  intro D hBa
  obtain⟨ϖ,hϖ⟩:=IsDiscreteValuationRing.exists_irreducible D.1
  have hϖ0:ϖ.1≠0:=fun h0=>hϖ.ne_zero (Subtype.ext h0)
  obtain⟨r,s,hs,hEq⟩:=IsFractionRing.div_surjective (A:=π.B a) ϖ.1
  have hs0:s.1≠0:=fun h0=>nonZeroDivisors.ne_zero hs (Subtype.ext h0)
  have hr_eq:r.1=ϖ.1*s.1:=by
   have h1:r.1/s.1=ϖ.1:=hEq
   rw[div_eq_iff hs0] at h1;exact h1
  have hr0:r.1≠0:=by rw[hr_eq];exact mul_ne_zero hϖ0 hs0
  have hϖ_ord:S.ordVal D ϖ.1=1:=ordVal_irreducible S D hϖ
  have hs_nn:0≤S.ordVal D s.1:=(ordVal_nonneg_iff S D hs0).mpr (hBa s.2)
  refine⟨r,hr0, ?_⟩
  rw[hr_eq,ordVal_mul S D hϖ0 hs0,hϖ_ord];omega
 let S_pos:Finset S.toProjModel.PrimeDiv:=E.support.filter fun D=>π.B a≤D.1
 let r_of:S.toProjModel.PrimeDiv→π.B a:=fun D=>
  if h:π.B a≤D.1 then (hex_r D h).choose else 1
 have hr_ne0:∀D,(r_of D).1≠0:=fun D=>by
  dsimp only[r_of];split_ifs with h
  · exact(hex_r D h).choose_spec.1
  · exact one_ne_zero
 let t:π.B a:= ∏D∈S_pos,(r_of D)^(E D).toNat
 have ht_val:t.1= ∏D∈S_pos,(r_of D).1^(E D).toNat:=by
  change (π.B a).val (∏D∈S_pos,(r_of D)^(E D).toNat)=_
  rw[map_prod (π.B a).val];exact Finset.prod_congr rfl fun D _=>map_pow (π.B a).val _ _
 have ht0:t.1≠0:=by
  rw[ht_val];exact Finset.prod_ne_zero_iff.mpr fun D _=>pow_ne_zero _ (hr_ne0 D)
 refine⟨t,ht0,fun D hBa=> ?_⟩
 by_cases hED:E D≤0
 · exact le_trans hED ((ordVal_nonneg_iff S D ht0).mpr (hBa t.2))
 · have hD_mem:D∈S_pos:=Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr (by omega),hBa⟩
   have hprod_ord:∀s:Finset S.toProjModel.PrimeDiv,
     S.ordVal D (∏D'∈s,(r_of D').1^(E D').toNat) =
      ∑D'∈s,((E D').toNat:ℤ)*S.ordVal D (r_of D').1:=fun s=>by
    induction s using Finset.induction_on with
    | empty=>simp[ordVal_one]
    | insert D' s hD' ih=>
     rw[Finset.prod_insert hD',Finset.sum_insert hD']
     have h1:(r_of D').1^(E D').toNat≠0:=pow_ne_zero _ (hr_ne0 D')
     have h2:(∏D''∈s,(r_of D'').1^(E D'').toNat)≠0:=
      Finset.prod_ne_zero_iff.mpr fun D'' _=>pow_ne_zero _ (hr_ne0 D'')
     rw[ordVal_mul S D h1 h2,ordVal_pow S D (hr_ne0 D')];exact congr_arg (_ + ·) ih
   rw[ht_val,hprod_ord S_pos]
   have hnn_all:∀D'∈S_pos,0≤((E D').toNat:ℤ)*S.ordVal D (r_of D').1:=fun D' _=>
    mul_nonneg (Nat.cast_nonneg _) ((ordVal_nonneg_iff S D (hr_ne0 D')).mpr (hBa (r_of D').2))
   have hterm:E D≤((E D).toNat:ℤ)*S.ordVal D (r_of D).1:=by
    have h1:1≤S.ordVal D (r_of D).1:=by
     simp only[r_of,hBa, ↓reduceDIte];exact(hex_r D hBa).choose_spec.2
    have h2:((E D).toNat:ℤ)=E D:=Int.toNat_of_nonneg (by omega)
    rw[h2];calc E D=E D*1:=(mul_one _).symm
     _≤E D*S.ordVal D (r_of D).1:=mul_le_mul_of_nonneg_left h1 (by omega)
   exact le_trans hterm (Finset.single_le_sum hnn_all hD_mem)
private lemma sect_finite{S: SmoothProjSurface C K}(π: P2Projection S)(a: Fin 3)
    (A: Subalgebra C (Laur2 C))[IsNoetherianRing A]
    (hAU:∀D: S.toProjModel.PrimeDiv, π.B a≤ D.1→ ∀f∈ A, laurEmbed π f∈ D.1)
    (eP: A ≃ₐ[C] π.P a)(heP:∀r: A, (eP r).1= laurEmbed π r.1)(E: S.Div):
    Module.Finite A (sectSubmod π A (fun D=>π.B a≤ D.1) hAU E):= by
  obtain⟨t, ht0, ht_ord⟩:= exists_clearing_denom_B π a E
  let _: Algebra (π.P a) (π.B a):= π.instAlgebraPB a
  let _: Module A (π.B a):= Module.compHom (π.B a) eP.toRingHom
  have hfinB: Module.Finite A (π.B a):= by
    have hfinP: Module.Finite (π.P a) (π.B a):= π.B_finite_over_P a
    obtain⟨n, g, hg⟩:= Module.Finite.exists_fin (R:= π.P a) (M:= π.B a)
    refine Module.Finite.of_surjective
      ({ toFun:= fun (c: Fin n→ A)=> ∑i, c i • g i
         map_add':= fun _ _=>by simp only[Pi.add_apply, add_smul, Finset.sum_add_distrib]
         map_smul':= fun r c=>by
           dsimp only[RingHom.id_apply];rw[Finset.smul_sum]
           refine Finset.sum_congr rfl fun i _=> ?_
           change (r * c i) • g i= r • (c i • g i);exact mul_smul _ _ _ }:
        (Fin n→ A) →ₗ[A] π.B a) ?_
    intro b
    have hb: b∈ Submodule.span (π.P a) (Set.range g):= by rw[hg];trivial
    rw[Finsupp.mem_span_range_iff_exists_finsupp] at hb
    obtain⟨c, hc⟩:= hb
    refine⟨fun i=>eP.symm (c i), ?_⟩
    dsimp only[LinearMap.coe_mk, AddHom.coe_mk]
    rw[←hc, Finsupp.sum_fintype c (fun i a=>a • g i) (fun _=>zero_smul _ _)]
    refine Finset.sum_congr rfl fun i _=> ?_
    change eP (eP.symm (c i)) • g i= c i • g i
    rw[AlgEquiv.apply_symm_apply]
  have hnoethB: IsNoetherian A (π.B a):= isNoetherian_of_isNoetherianRing_of_finite A (π.B a)
  let φ: sectSubmod π A (fun D=>π.B a≤ D.1) hAU E →ₗ[A] π.B a:=
    { toFun:= fun x=>⟨t.1 * x.1.val, (π.mem_B_iff_forall_primeDiv a _).mpr fun D hBa=>by
        by_cases hx0: x.1.val= 0
        · rw[hx0, mul_zero];exact D.1.zero_mem
        · refine(ordVal_nonneg_iff S D (mul_ne_zero ht0 hx0)).mp ?_
          rw[ordVal_mul S D ht0 hx0]
          have h1:= ht_ord D hBa
          have h2:= x.2.resolve_left hx0 D hBa
          omega⟩
      map_add':= fun x y=>Subtype.ext (mul_add _ _ _)
      map_smul':= fun r x=>Subtype.ext (by
        change t.1 * (laurEmbed π r.1 * x.1.val)= (eP r).1 * (t.1 * x.1.val)
        rw[heP];ring) }
  have hφ_inj: Function.Injective φ:= fun x y h=>
    Subtype.ext (KOver.ext (mul_left_cancel₀ ht0 (congr_arg Subtype.val h)))
  have hfin_rg: Module.Finite A (LinearMap.range φ):=
    Module.Finite.iff_fg.mpr (IsNoetherian.noetherian (LinearMap.range φ))
  exact Module.Finite.of_injective (LinearMap.rangeRestrict φ) fun x y h=>
    hφ_inj (congr_arg Subtype.val h)
private abbrev OSh_M0{S:SmoothProjSurface C K}(π:P2Projection S)(E:S.Div):=
 sectSubmod π (A0 C) (fun D=>π.B 0≤D.1) (fun _ h0 _ ha=>h0 (π.P_le_B 0 (laurEmbed_A0_le_P0 π ha))) E
private abbrev OSh_M1{S:SmoothProjSurface C K}(π:P2Projection S)(E:S.Div):=
 sectSubmod π (A1 C) (fun D=>π.B 1≤D.1) (fun _ h1 _ ha=>h1 (π.P_le_B 1 (laurEmbed_A1_le_P1 π ha))) E
private abbrev OSh_M2{S:SmoothProjSurface C K}(π:P2Projection S)(E:S.Div):=
 sectSubmod π (A2 C) (fun D=>π.B 2≤D.1) (fun _ h2 _ ha=>h2 (π.P_le_B 2 (laurEmbed_A2_le_P2 π ha))) E
private abbrev OSh_M01{S:SmoothProjSurface C K}(π:P2Projection S)(E:S.Div):=
 sectSubmod π (A01 C) (fun D=>π.B 0≤D.1∧π.B 1≤D.1)
  (fun _ h _ ha=>laurEmbed_A01_mem_D π h.1 h.2 ha) E
private abbrev OSh_M02{S:SmoothProjSurface C K}(π:P2Projection S)(E:S.Div):=
 sectSubmod π (A02 C) (fun D=>π.B 0≤D.1∧π.B 2≤D.1)
  (fun _ h _ ha=>laurEmbed_A02_mem_D π h.1 h.2 ha) E
private abbrev OSh_M12{S:SmoothProjSurface C K}(π:P2Projection S)(E:S.Div):=
 sectSubmod π (A12 C) (fun D=>π.B 1≤D.1∧π.B 2≤D.1)
  (fun _ h _ ha=>laurEmbed_A12_mem_D π h.1 h.2 ha) E
def OSheaf{S:SmoothProjSurface C K}(π:P2Projection S)(E:S.Div):P2Coh C where
 M0:=OSh_M0 π E
 M1:=OSh_M1 π E
 M2:=OSh_M2 π E
 M01:=OSh_M01 π E
 M02:=OSh_M02 π E
 M12:=OSh_M12 π E
 M012:=sectSubmodTop π E
 fin0:=sect_finite π 0 (A0 C) _ (equivP0 π) (fun _=>rfl) E
 fin1:=sect_finite π 1 (A1 C) _ (equivP1 π) (fun _=>rfl) E
 fin2:=sect_finite π 2 (A2 C) _ (equivP2 π) (fun _=>rfl) E
 r0_01:={ toFun:=fun x=>⟨x.1,x.2.imp id fun h D hV=>h D hV.1⟩,map_add':=fun _ _=>rfl,map_smul':=fun _ _=>rfl }
 r1_01:={ toFun:=fun x=>⟨x.1,x.2.imp id fun h D hV=>h D hV.2⟩,map_add':=fun _ _=>rfl,map_smul':=fun _ _=>rfl }
 r0_02:={ toFun:=fun x=>⟨x.1,x.2.imp id fun h D hV=>h D hV.1⟩,map_add':=fun _ _=>rfl,map_smul':=fun _ _=>rfl }
 r2_02:={ toFun:=fun x=>⟨x.1,x.2.imp id fun h D hV=>h D hV.2⟩,map_add':=fun _ _=>rfl,map_smul':=fun _ _=>rfl }
 r1_12:={ toFun:=fun x=>⟨x.1,x.2.imp id fun h D hV=>h D hV.1⟩,map_add':=fun _ _=>rfl,map_smul':=fun _ _=>rfl }
 r2_12:={ toFun:=fun x=>⟨x.1,x.2.imp id fun h D hV=>h D hV.2⟩,map_add':=fun _ _=>rfl,map_smul':=fun _ _=>rfl }
 r01_012:={ toFun:=fun x=>⟨x.1,x.2.imp id fun h D h0 h1 _=>h D ⟨h0,h1⟩⟩,map_add':=fun _ _=>rfl,map_smul':=fun _ _=>rfl }
 r02_012:={ toFun:=fun x=>⟨x.1,x.2.imp id fun h D h0 _ h2=>h D ⟨h0,h2⟩⟩,map_add':=fun _ _=>rfl,map_smul':=fun _ _=>rfl }
 r12_012:={ toFun:=fun x=>⟨x.1,x.2.imp id fun h D _ h1 h2=>h D ⟨h1,h2⟩⟩,map_add':=fun _ _=>rfl,map_smul':=fun _ _=>rfl }
 loc0_01:=sect_awayLoc π A0_le_A01 (fun _ h=>h.1) E 0 1 (fun _ h=>h) (fun _ h0 h1=>⟨h0,h1⟩) uA0 (by
  change laurEmbed π (mon C 1 0)=π.y 1/π.y 0;rw[laurEmbed_mon,zpow_one,zpow_zero,mul_one];rfl)
 loc1_01:=sect_awayLoc π A1_le_A01 (fun _ h=>h.2) E 1 0 (fun _ h=>h) (fun _ h1 h0=>⟨h0,h1⟩) uInvA1 (by
  change laurEmbed π (mon C (-1) 0)=π.y 0/π.y 1
  rw[laurEmbed_mon,zpow_neg_one,zpow_zero,mul_one];change (π.y 1/π.y 0)⁻¹=_;rw[inv_div])
 loc0_02:=sect_awayLoc π A0_le_A02 (fun _ h=>h.1) E 0 2 (fun _ h=>h) (fun _ h0 h2=>⟨h0,h2⟩) vA0 (by
  change laurEmbed π (mon C 0 1)=π.y 2/π.y 0;rw[laurEmbed_mon,zpow_zero,zpow_one,one_mul];rfl)
 loc2_02:=sect_awayLoc π A2_le_A02 (fun _ h=>h.2) E 2 0 (fun _ h=>h) (fun _ h2 h0=>⟨h0,h2⟩) vInvA2 (by
  change laurEmbed π (mon C 0 (-1))=π.y 0/π.y 2
  rw[laurEmbed_mon,zpow_zero,zpow_neg_one,one_mul];change (π.y 2/π.y 0)⁻¹=_;rw[inv_div])
 loc1_12:=sect_awayLoc π A1_le_A12 (fun _ h=>h.1) E 1 2 (fun _ h=>h) (fun _ h1 h2=>⟨h1,h2⟩) vuA1 (by
  change laurEmbed π (mon C (-1) 1)=π.y 2/π.y 1
  rw[laurEmbed_mon,zpow_neg_one,zpow_one]
  change (π.y 1/π.y 0)⁻¹*(π.y 2/π.y 0)=π.y 2/π.y 1;field_simp [π.y_ne0 0,π.y_ne0 1])
 loc2_12:=sect_awayLoc π A2_le_A12 (fun _ h=>h.2) E 2 1 (fun _ h=>h) (fun _ h2 h1=>⟨h1,h2⟩) uvA2 (by
  change laurEmbed π (mon C 1 (-1))=π.y 1/π.y 2
  rw[laurEmbed_mon,zpow_one,zpow_neg_one]
  change (π.y 1/π.y 0)*(π.y 2/π.y 0)⁻¹=π.y 1/π.y 2;field_simp [π.y_ne0 0,π.y_ne0 2])
 loc01_012:=sect_awayLoc_top π (fun _ h0 h1 _=>⟨h0,h1⟩) E 0 2 (fun _ h=>h.1) (fun _ h h2=>⟨h.1,h.2,h2⟩) vA01 (by
  change laurEmbed π (mon C 0 1)=π.y 2/π.y 0;rw[laurEmbed_mon,zpow_zero,zpow_one,one_mul];rfl)
 loc02_012:=sect_awayLoc_top π (fun _ h0 _ h2=>⟨h0,h2⟩) E 0 1 (fun _ h=>h.1) (fun _ h h1=>⟨h.1,h1,h.2⟩) uA02 (by
  change laurEmbed π (mon C 1 0)=π.y 1/π.y 0;rw[laurEmbed_mon,zpow_one,zpow_zero,mul_one];rfl)
 loc12_012:=sect_awayLoc_top π (fun _ _ h1 h2=>⟨h1,h2⟩) E 1 0 (fun _ h=>h.1) (fun _ h h0=>⟨h0,h.1,h.2⟩) uInvA12 (by
  change laurEmbed π (mon C (-1) 0)=π.y 0/π.y 1
  rw[laurEmbed_mon,zpow_neg_one,zpow_zero,mul_one];change (π.y 1/π.y 0)⁻¹=_;rw[inv_div])
 comm0:=fun _=>rfl
 comm1:=fun _=>rfl
 comm2:=fun _=>rfl
def H0_OSheaf_equiv_divSpace{S:SmoothProjSurface C K}(π:P2Projection S)(E:S.Div):
  P2Coh.H0 (OSheaf π E) ≃ₗ[C] divSpace S E where
 toFun s:=⟨(s.1.1:OSh_M0 π E).1.val,by
  have hker:=LinearMap.mem_ker.mp s.2
  have h01:(s.1.2.1:OSh_M1 π E).1.val=(s.1.1:OSh_M0 π E).1.val:=
   sub_eq_zero.mp (congr_arg (fun z:OSh_M01 π E=>z.1.val) (congr_arg Prod.fst hker))
  have h02:(s.1.2.2:OSh_M2 π E).1.val=(s.1.1:OSh_M0 π E).1.val:=
   sub_eq_zero.mp (congr_arg (fun z:OSh_M02 π E=>z.1.val) (congr_arg (fun p=>p.2.1) hker))
  by_cases hx0:(s.1.1:OSh_M0 π E).1.val=0
  · exact Or.inl hx0
  · right;intro D
    obtain⟨a,ha⟩:=π.cover_primeDiv D
    fin_cases a
    · exact(s.1.1:OSh_M0 π E).2.resolve_left hx0 D ha
    · rw[←h01];exact(s.1.2.1:OSh_M1 π E).2.resolve_left (by rwa[h01]) D ha
    · rw[←h02];exact(s.1.2.2:OSh_M2 π E).2.resolve_left (by rwa[h02]) D ha⟩
 invFun f:=⟨(⟨⟨f.1⟩,f.2.imp id fun h D _=>h D⟩,
        ⟨⟨f.1⟩,f.2.imp id fun h D _=>h D⟩,
        ⟨⟨f.1⟩,f.2.imp id fun h D _=>h D⟩),
  LinearMap.mem_ker.mpr (Prod.ext (sub_self _) (Prod.ext (sub_self _) (sub_self _)))⟩
 map_add' _ _:=rfl
 map_smul' c s:=Subtype.ext (by
  change algebraMap C K c*(s.1.1:OSh_M0 π E).1.val=c•(s.1.1:OSh_M0 π E).1.val
  exact(Algebra.smul_def c _).symm)
 left_inv s:=by
  have hker:=LinearMap.mem_ker.mp s.2
  have h01:(s.1.2.1:OSh_M1 π E).1.val=(s.1.1:OSh_M0 π E).1.val:=
   sub_eq_zero.mp (congr_arg (fun z:OSh_M01 π E=>z.1.val) (congr_arg Prod.fst hker))
  have h02:(s.1.2.2:OSh_M2 π E).1.val=(s.1.1:OSh_M0 π E).1.val:=
   sub_eq_zero.mp (congr_arg (fun z:OSh_M02 π E=>z.1.val) (congr_arg (fun p=>p.2.1) hker))
  apply Subtype.ext
  refine Prod.ext (Subtype.ext (KOver.ext rfl))
   (Prod.ext (Subtype.ext (KOver.ext h01.symm)) (Subtype.ext (KOver.ext h02.symm)))
 right_inv _:=rfl
theorem finiteDimensional_divSpace{S:SmoothProjSurface C K}(π:P2Projection S)(E:S.Div):
  FiniteDimensional C (divSpace S E):=by
 have:=P2CechCore7000.finiteDimensional_H0 (OSheaf π E)
 exact Module.Finite.of_surjective (H0_OSheaf_equiv_divSpace π E).toLinearMap
  (H0_OSheaf_equiv_divSpace π E).surjective
lemma finrank_H0_OSheaf{S:SmoothProjSurface C K}(π:P2Projection S)(E:S.Div):
  Module.finrank C (P2Coh.H0 (OSheaf π E))=Module.finrank C (divSpace S E):=
 LinearEquiv.finrank_eq (H0_OSheaf_equiv_divSpace π E)
private def mulHom {S : SmoothProjSurface C K} (π : P2Projection S) (E : S.Div)
    {g : K} (hg : g ≠ 0) :
    P2Coh.Hom (OSheaf π (E + S.principalDiv g)) (OSheaf π E) := by
  have hord_shift : ∀ {U : S.toProjModel.PrimeDiv → Prop} {x : K},
      (x = 0 ∨ ∀ D, U D → -(E + S.principalDiv g) D ≤ S.ordVal D x) →
      (g * x = 0 ∨ ∀ D, U D → -E D ≤ S.ordVal D (g * x)) := fun {U x} hx => by
    by_cases hx0 : x = 0
    · left; rw [hx0, mul_zero]
    · right; intro D hUD
      have h1 := hx.resolve_left hx0 D hUD
      rw [Finsupp.add_apply, S.principalDiv_apply hg] at h1
      rw [ordVal_mul S D hg hx0]
      omega
  refine
    { f0 := { toFun := fun x => (⟨⟨g * (x : OSh_M0 π _).1.val⟩, hord_shift (x : OSh_M0 π _).2⟩ : OSh_M0 π E)
              map_add' := fun x y => Subtype.ext (KOver.ext (mul_add _ _ _))
              map_smul' := fun r x => Subtype.ext (KOver.ext (by
                change g * (laurEmbed π r.1 * (x : OSh_M0 π _).1.val) = laurEmbed π r.1 * (g * (x : OSh_M0 π _).1.val); ring)) }
      f1 := { toFun := fun x => (⟨⟨g * (x : OSh_M1 π _).1.val⟩, hord_shift (x : OSh_M1 π _).2⟩ : OSh_M1 π E)
              map_add' := fun x y => Subtype.ext (KOver.ext (mul_add _ _ _))
              map_smul' := fun r x => Subtype.ext (KOver.ext (by
                change g * (laurEmbed π r.1 * (x : OSh_M1 π _).1.val) = laurEmbed π r.1 * (g * (x : OSh_M1 π _).1.val); ring)) }
      f2 := { toFun := fun x => (⟨⟨g * (x : OSh_M2 π _).1.val⟩, hord_shift (x : OSh_M2 π _).2⟩ : OSh_M2 π E)
              map_add' := fun x y => Subtype.ext (KOver.ext (mul_add _ _ _))
              map_smul' := fun r x => Subtype.ext (KOver.ext (by
                change g * (laurEmbed π r.1 * (x : OSh_M2 π _).1.val) = laurEmbed π r.1 * (g * (x : OSh_M2 π _).1.val); ring)) }
      f01 := { toFun := fun x => (⟨⟨g * (x : OSh_M01 π _).1.val⟩, hord_shift (x : OSh_M01 π _).2⟩ : OSh_M01 π E)
               map_add' := fun x y => Subtype.ext (KOver.ext (mul_add _ _ _))
               map_smul' := fun r x => Subtype.ext (KOver.ext (by
                 change g * (laurEmbed π r.1 * (x : OSh_M01 π _).1.val) = laurEmbed π r.1 * (g * (x : OSh_M01 π _).1.val); ring)) }
      f02 := { toFun := fun x => (⟨⟨g * (x : OSh_M02 π _).1.val⟩, hord_shift (x : OSh_M02 π _).2⟩ : OSh_M02 π E)
               map_add' := fun x y => Subtype.ext (KOver.ext (mul_add _ _ _))
               map_smul' := fun r x => Subtype.ext (KOver.ext (by
                 change g * (laurEmbed π r.1 * (x : OSh_M02 π _).1.val) = laurEmbed π r.1 * (g * (x : OSh_M02 π _).1.val); ring)) }
      f12 := { toFun := fun x => (⟨⟨g * (x : OSh_M12 π _).1.val⟩, hord_shift (x : OSh_M12 π _).2⟩ : OSh_M12 π E)
               map_add' := fun x y => Subtype.ext (KOver.ext (mul_add _ _ _))
               map_smul' := fun r x => Subtype.ext (KOver.ext (by
                 change g * (laurEmbed π r.1 * (x : OSh_M12 π _).1.val) = laurEmbed π r.1 * (g * (x : OSh_M12 π _).1.val); ring)) }
      f012 := { toFun := fun x => (⟨⟨g * (x : sectSubmodTop π _).1.val⟩, by
                  have hx := (x : sectSubmodTop π _).2
                  by_cases hx0 : (x : sectSubmodTop π _).1.val = 0
                  · left; rw [hx0, mul_zero]
                  · right; intro D h0 h1 h2
                    have h := hx.resolve_left hx0 D h0 h1 h2
                    rw [Finsupp.add_apply, S.principalDiv_apply hg] at h
                    rw [ordVal_mul S D hg hx0]
                    omega⟩ : sectSubmodTop π E)
                map_add' := fun x y => Subtype.ext (KOver.ext (mul_add _ _ _))
                map_smul' := fun r x => Subtype.ext (KOver.ext (by
                  change g * (laurEmbed π r * (x : sectSubmodTop π _).1.val) = laurEmbed π r * (g * (x : sectSubmodTop π _).1.val); ring)) }
      comm0_01 := fun _ => rfl
      comm1_01 := fun _ => rfl
      comm0_02 := fun _ => rfl
      comm2_02 := fun _ => rfl
      comm1_12 := fun _ => rfl
      comm2_12 := fun _ => rfl
      comm01_012 := fun _ => rfl
      comm02_012 := fun _ => rfl
      comm12_012 := fun _ => rfl }
theorem chi_OSheaf_add_principalDiv{S:SmoothProjSurface C K}(π:P2Projection S)(E:S.Div)
  {g:K}(hg:g≠0):
  P2Coh.chi (OSheaf π (E+S.principalDiv g))=P2Coh.chi (OSheaf π E):=by
 let φ:=mulHom π E hg
 have hsurj:φ.Surjective:=by
  refine φ.surjective_of_charts ?_ ?_ ?_
  · intro y
    have hmem:(⟨g⁻¹*(y:OSh_M0 π E).1.val⟩:KOver π)∈OSh_M0 π (E+S.principalDiv g):=by
     by_cases hy0:(y:OSh_M0 π E).1.val=0
     · left;rw[hy0,mul_zero]
     · right;intro D hD
       rw[Finsupp.add_apply,S.principalDiv_apply hg,ordVal_mul S D (inv_ne_zero hg) hy0,ordVal_inv S D g]
       have h:=(y:OSh_M0 π E).2.resolve_left hy0 D hD;omega
    exact⟨(⟨⟨g⁻¹*(y:OSh_M0 π E).1.val⟩,hmem⟩:OSh_M0 π _),Subtype.ext (KOver.ext (mul_inv_cancel_left₀ hg _))⟩
  · intro y
    have hmem:(⟨g⁻¹*(y:OSh_M1 π E).1.val⟩:KOver π)∈OSh_M1 π (E+S.principalDiv g):=by
     by_cases hy0:(y:OSh_M1 π E).1.val=0
     · left;rw[hy0,mul_zero]
     · right;intro D hD
       rw[Finsupp.add_apply,S.principalDiv_apply hg,ordVal_mul S D (inv_ne_zero hg) hy0,ordVal_inv S D g]
       have h:=(y:OSh_M1 π E).2.resolve_left hy0 D hD;omega
    exact⟨(⟨⟨g⁻¹*(y:OSh_M1 π E).1.val⟩,hmem⟩:OSh_M1 π _),Subtype.ext (KOver.ext (mul_inv_cancel_left₀ hg _))⟩
  · intro y
    have hmem:(⟨g⁻¹*(y:OSh_M2 π E).1.val⟩:KOver π)∈OSh_M2 π (E+S.principalDiv g):=by
     by_cases hy0:(y:OSh_M2 π E).1.val=0
     · left;rw[hy0,mul_zero]
     · right;intro D hD
       rw[Finsupp.add_apply,S.principalDiv_apply hg,ordVal_mul S D (inv_ne_zero hg) hy0,ordVal_inv S D g]
       have h:=(y:OSh_M2 π E).2.resolve_left hy0 D hD;omega
    exact⟨(⟨⟨g⁻¹*(y:OSh_M2 π E).1.val⟩,hmem⟩:OSh_M2 π _),Subtype.ext (KOver.ext (mul_inv_cancel_left₀ hg _))⟩
 let E_ses:=P2Coh.sesOfSurj φ hsurj
 have hchi:=P2CechCore7000.chi_add_of_ses E_ses
 have hker0:P2Coh.chi (P2Coh.kerCoh φ)=0:=by
  have hker_m0:∀z:(P2Coh.kerCoh φ).M0,z=0:=fun z=>by
   have h0:φ.f0 z.1=0:=z.2
   have hv:g*(z.1:OSh_M0 π _).1.val=0:=congr_arg (fun w:OSh_M0 π E=>w.1.val) h0
   exact Subtype.ext (Subtype.ext (KOver.ext ((mul_eq_zero.mp hv).resolve_left hg)))
  have hker_m1:∀z:(P2Coh.kerCoh φ).M1,z=0:=fun z=>by
   have h0:φ.f1 z.1=0:=z.2
   have hv:g*(z.1:OSh_M1 π _).1.val=0:=congr_arg (fun w:OSh_M1 π E=>w.1.val) h0
   exact Subtype.ext (Subtype.ext (KOver.ext ((mul_eq_zero.mp hv).resolve_left hg)))
  have hker_m2:∀z:(P2Coh.kerCoh φ).M2,z=0:=fun z=>by
   have h0:φ.f2 z.1=0:=z.2
   have hv:g*(z.1:OSh_M2 π _).1.val=0:=congr_arg (fun w:OSh_M2 π E=>w.1.val) h0
   exact Subtype.ext (Subtype.ext (KOver.ext ((mul_eq_zero.mp hv).resolve_left hg)))
  have hker_m01:∀z:(P2Coh.kerCoh φ).M01,z=0:=fun z=>by
   have h0:φ.f01 z.1=0:=z.2
   have hv:g*(z.1:OSh_M01 π _).1.val=0:=congr_arg (fun w:OSh_M01 π E=>w.1.val) h0
   exact Subtype.ext (Subtype.ext (KOver.ext ((mul_eq_zero.mp hv).resolve_left hg)))
  have hker_m02:∀z:(P2Coh.kerCoh φ).M02,z=0:=fun z=>by
   have h0:φ.f02 z.1=0:=z.2
   have hv:g*(z.1:OSh_M02 π _).1.val=0:=congr_arg (fun w:OSh_M02 π E=>w.1.val) h0
   exact Subtype.ext (Subtype.ext (KOver.ext ((mul_eq_zero.mp hv).resolve_left hg)))
  have hker_m12:∀z:(P2Coh.kerCoh φ).M12,z=0:=fun z=>by
   have h0:φ.f12 z.1=0:=z.2
   have hv:g*(z.1:OSh_M12 π _).1.val=0:=congr_arg (fun w:OSh_M12 π E=>w.1.val) h0
   exact Subtype.ext (Subtype.ext (KOver.ext ((mul_eq_zero.mp hv).resolve_left hg)))
  have hker_m012:∀z:(P2Coh.kerCoh φ).M012,z=0:=fun z=>by
   have h0:φ.f012 z.1=0:=z.2
   have hv:g*(z.1:sectSubmodTop π _).1.val=0:=congr_arg (fun w:sectSubmodTop π E=>w.1.val) h0
   exact Subtype.ext (Subtype.ext (KOver.ext ((mul_eq_zero.mp hv).resolve_left hg)))
  have hs0:Subsingleton (P2Coh.H0 (P2Coh.kerCoh φ)):=⟨fun a b=>Subtype.ext (by
   have hzero:∀z:P2Coh.H0 (P2Coh.kerCoh φ),z.1=0:=fun z=>
    Prod.ext (hker_m0 z.1.1) (Prod.ext (hker_m1 z.1.2.1) (hker_m2 z.1.2.2))
   rw[hzero a,hzero b])⟩
  have hs1:Subsingleton (P2Coh.H1 (P2Coh.kerCoh φ)):=⟨fun a b=>by
   obtain⟨x,rfl⟩:=Submodule.Quotient.mk_surjective _ a
   obtain⟨y,rfl⟩:=Submodule.Quotient.mk_surjective _ b
   congr 1;apply Subtype.ext
   have hzero:∀z:P2Coh.C1 (P2Coh.kerCoh φ),z=0:=fun z=>
    Prod.ext (hker_m01 z.1) (Prod.ext (hker_m02 z.2.1) (hker_m12 z.2.2))
   rw[hzero x.1,hzero y.1]⟩
  have hs2:Subsingleton (P2Coh.H2 (P2Coh.kerCoh φ)):=⟨fun a b=>by
   obtain⟨x,rfl⟩:=Submodule.Quotient.mk_surjective _ a
   obtain⟨y,rfl⟩:=Submodule.Quotient.mk_surjective _ b
   congr 1;rw[hker_m012 x,hker_m012 y]⟩
  unfold P2Coh.chi
  rw[Module.finrank_zero_of_subsingleton,Module.finrank_zero_of_subsingleton,
   Module.finrank_zero_of_subsingleton];simp
 rw[hker0,zero_add] at hchi
 exact hchi
end OSheafDef
section ChartPrimeLoc
variable{C K:Type*} [Field C][IsAlgClosed C][Field K][Algebra C K]
lemma locSubalgebra_B_eq_primeDiv{S:SmoothProjSurface C K}(π:P2Projection S)(a:Fin 3)
  (D:S.toProjModel.PrimeDiv)(hBa:π.B a≤D.1):
  let q_D:Ideal (π.B a):=(maximalIdeal D.1).comap (Subalgebra.inclusion hBa).toRingHom
  q_D.IsPrime∧q_D.height=1∧D.1=locSubalgebra (π.B a) q_D:=by
 intro q_D
 have hq_prime:q_D.IsPrime:=Ideal.IsPrime.comap _
 have:IsFractionRing (π.B a) K:=π.B_isFractionRing a
 have hq_ne_bot:q_D≠ ⊥ := by
  obtain⟨ϖ,hϖ⟩:=IsDiscreteValuationRing.exists_irreducible D.1
  have hϖ0:ϖ.1≠0:=fun h0=>hϖ.ne_zero (Subtype.ext h0)
  obtain⟨r,s,hs,hEq⟩:=IsFractionRing.div_surjective (A:=π.B a) ϖ.1
  have hs0:s.1≠0:=fun h0=>nonZeroDivisors.ne_zero hs (Subtype.ext h0)
  have hr_eq:r.1=ϖ.1*s.1:=by
   have h1:r.1/s.1=ϖ.1:=hEq;rw[div_eq_iff hs0] at h1;exact h1
  have hr0:r≠0:=fun h0=>mul_ne_zero hϖ0 hs0 (by rw[←hr_eq,h0];rfl)
  have hr_in:r∈q_D:=by
   change (⟨r.1,hBa r.2⟩:D.1)∈maximalIdeal D.1
   have:(⟨r.1,hBa r.2⟩:D.1)=ϖ*⟨s.1,hBa s.2⟩:=Subtype.ext hr_eq
   rw[this]
   exact(maximalIdeal D.1).mul_mem_right _ ((IsLocalRing.mem_maximalIdeal _).mpr hϖ.not_isUnit)
  intro hbot;rw[hbot] at hr_in;exact hr0 hr_in
 have hq_nmax:¬ q_D.IsMaximal:=by
  intro hmax
  have:Algebra.FiniteType C (π.B a):=π.B_finiteType a
  have:IsLocalRing (locSubalgebra (π.B a) q_D):=locSubalgebra_isLocalRing (π.B a) q_D
  have hsurjC:Function.Surjective (algebraMap C (IsLocalRing.ResidueField (locSubalgebra (π.B a) q_D))):=
   (ProjModel.isMaximal_iff_residueField_surjective (π.B a) q_D).mp hmax
  have hB_res:∀b:π.B a, ∃c:C,
    IsLocalRing.residue D.1 ⟨b.1,hBa b.2⟩=algebraMap C (IsLocalRing.ResidueField D.1) c:=by
   intro b
   obtain⟨c,hc⟩:=hsurjC (IsLocalRing.residue (locSubalgebra (π.B a) q_D)
    ⟨b.1,⟨b,1,hq_prime.one_notMem,by simp⟩⟩)
   refine⟨c, ?_⟩
   have hdiff:(⟨b.1-algebraMap C K c,(locSubalgebra (π.B a) q_D).sub_mem
     ⟨b,1,hq_prime.one_notMem,by simp⟩ ((locSubalgebra (π.B a) q_D).algebraMap_mem c)⟩:
     locSubalgebra (π.B a) q_D)∈maximalIdeal (locSubalgebra (π.B a) q_D):=by
    rw[←Ideal.Quotient.eq_zero_iff_mem]
    change IsLocalRing.residue _ _=0
    rw[show(⟨b.1-algebraMap C K c,_⟩:locSubalgebra (π.B a) q_D) =
     ⟨b.1,⟨b,1,hq_prime.one_notMem,by simp⟩⟩-algebraMap C _ c from Subtype.ext rfl,
     map_sub, ←hc]
    exact sub_self _
   have hbc_qD:b-algebraMap C (π.B a) c∈q_D:=by
    by_contra hnot
    have hunit:IsUnit (⟨b.1-algebraMap C K c,(locSubalgebra (π.B a) q_D).sub_mem
      ⟨b,1,hq_prime.one_notMem,by simp⟩ ((locSubalgebra (π.B a) q_D).algebraMap_mem c)⟩:
      locSubalgebra (π.B a) q_D):=isUnit_iff_exists_inv.mpr
     ⟨⟨(b.1-algebraMap C K c)⁻¹,⟨1,b-algebraMap C (π.B a) c,hnot,by simp⟩⟩,
      Subtype.ext (mul_inv_cancel₀ fun h0=>hnot (by
       have:b-algebraMap C (π.B a) c=0:=Subtype.ext h0
       rw[this];exact q_D.zero_mem))⟩
    exact(IsLocalRing.mem_maximalIdeal _).mp hdiff hunit
   have hbc_mD:(⟨b.1,hBa b.2⟩:D.1)-algebraMap C D.1 c∈maximalIdeal D.1:=hbc_qD
   have h0:IsLocalRing.residue D.1 ((⟨b.1,hBa b.2⟩:D.1)-algebraMap C D.1 c)=0:=
    Ideal.Quotient.eq_zero_iff_mem.mpr hbc_mD
   rw[map_sub] at h0
   exact sub_eq_zero.mp h0
  obtain⟨j₀,q₀,hq₀_p,_,hq₀_nmax,hD_eq⟩:=D.2
  have hAj₀_le:S.affineChart j₀≤D.1:=by
   rw[hD_eq];exact fun x hx=>⟨⟨x,hx⟩,1,hq₀_p.one_notMem,by simp⟩
  have hA_res:∀x:S.affineChart j₀, ∃c:C,
    IsLocalRing.residue D.1 ⟨x.1,hAj₀_le x.2⟩=algebraMap C (IsLocalRing.ResidueField D.1) c:=by
   obtain⟨c₀,hc₀⟩:=hB_res ⟨S.coords j₀/π.y a,π.ratio_g_mem_B a j₀⟩
   have hc₀_ne:c₀≠0:=by
    intro h0;rw[h0,map_zero] at hc₀
    have hmem:(⟨S.coords j₀/π.y a,hBa (π.ratio_g_mem_B a j₀)⟩:D.1)∈maximalIdeal D.1:=
     Ideal.Quotient.eq_zero_iff_mem.mp hc₀
    have hy_in:π.y a/S.coords j₀∈D.1:=hAj₀_le (linFormK_div_mem_affineChart S.toProjModel (π.coeff a) j₀)
    have h1:(1:D.1)=⟨S.coords j₀/π.y a,hBa (π.ratio_g_mem_B a j₀)⟩*⟨π.y a/S.coords j₀,hy_in⟩:=
     Subtype.ext (by change 1=(S.coords j₀/π.y a)*(π.y a/S.coords j₀);field_simp [S.coords_ne_zero j₀,π.y_ne0 a])
    have h1m:(1:D.1)∈maximalIdeal D.1:=by rw[h1];exact(maximalIdeal D.1).mul_mem_right _ hmem
    exact(maximalIdeal.isMaximal D.1).ne_top (Ideal.eq_top_of_isUnit_mem _ h1m isUnit_one)
   have hall:∀y (hy:y∈S.affineChart j₀), ∃c:C,
     IsLocalRing.residue D.1 ⟨y,hAj₀_le hy⟩=algebraMap C (IsLocalRing.ResidueField D.1) c:=by
    intro y hy
    refine Algebra.adjoin_induction
     (p:=fun z hz=> ∃c:C,IsLocalRing.residue D.1 ⟨z,hAj₀_le hz⟩=algebraMap C _ c)
     ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨i,rfl⟩
      obtain⟨ci,hci⟩:=hB_res ⟨S.coords i/π.y a,π.ratio_g_mem_B a i⟩
      refine⟨ci/c₀, ?_⟩
      have hmul:(⟨S.coords i/S.coords j₀,hAj₀_le (S.toProjModel.ratio_mem_affineChart i j₀)⟩:D.1) *
        ⟨S.coords j₀/π.y a,hBa (π.ratio_g_mem_B a j₀)⟩ =
        ⟨S.coords i/π.y a,hBa (π.ratio_g_mem_B a i)⟩:=Subtype.ext (by
       change (S.coords i/S.coords j₀)*(S.coords j₀/π.y a)=S.coords i/π.y a
       field_simp [S.coords_ne_zero j₀,π.y_ne0 a])
      have hres_mul:=congr_arg (IsLocalRing.residue D.1) hmul
      rw[map_mul,hc₀,hci] at hres_mul
      have hc₀_L:algebraMap C (IsLocalRing.ResidueField D.1) c₀≠0:=(map_ne_zero _).mpr hc₀_ne
      apply mul_right_cancel₀ hc₀_L
      rw[hres_mul, ←map_mul,div_mul_cancel₀ _ hc₀_ne]
    · intro c;exact⟨c,rfl⟩
    · rintro u v hu hv ⟨c₁,h₁⟩ ⟨c₂,h₂⟩
      refine⟨c₁+c₂, ?_⟩
      have:(⟨u+v,hAj₀_le ((S.affineChart j₀).add_mem hu hv)⟩:D.1)=⟨u,hAj₀_le hu⟩+⟨v,hAj₀_le hv⟩:=rfl
      rw[this,map_add,h₁,h₂,map_add]
    · rintro u v hu hv ⟨c₁,h₁⟩ ⟨c₂,h₂⟩
      refine⟨c₁*c₂, ?_⟩
      have:(⟨u*v,hAj₀_le ((S.affineChart j₀).mul_mem hu hv)⟩:D.1)=⟨u,hAj₀_le hu⟩*⟨v,hAj₀_le hv⟩:=rfl
      rw[this,map_mul,h₁,h₂,map_mul]
   intro x;exact hall x.1 x.2
  have hsurj_D:Function.Surjective (algebraMap C (IsLocalRing.ResidueField D.1)):=by
   intro z
   obtain⟨y,rfl⟩:=Ideal.Quotient.mk_surjective z
   have hy_mem:y.1∈locSubalgebra (S.affineChart j₀) q₀:=hD_eq ▸ y.2
   obtain⟨r,s,hs,hy_eq⟩:=hy_mem
   obtain⟨cr,hcr⟩:=hA_res r
   obtain⟨cs,hcs⟩:=hA_res s
   have hcs_ne:cs≠0:=by
    intro h0;rw[h0,map_zero] at hcs
    have hs_m:(⟨s.1,hAj₀_le s.2⟩:D.1)∈maximalIdeal D.1:=Ideal.Quotient.eq_zero_iff_mem.mp hcs
    have hsinv:s.1⁻¹∈D.1:=by rw[hD_eq];exact⟨1,s,hs,by simp⟩
    have hs0:s.1≠0:=fun h0=>hs (by rw[show s=0 from Subtype.ext h0];exact q₀.zero_mem)
    have h1:(1:D.1)=⟨s.1,hAj₀_le s.2⟩*⟨s.1⁻¹,hsinv⟩:=Subtype.ext (mul_inv_cancel₀ hs0).symm
    exact(maximalIdeal.isMaximal D.1).ne_top (Ideal.eq_top_of_isUnit_mem _ (h1 ▸ (maximalIdeal D.1).mul_mem_right _ hs_m) isUnit_one)
   refine⟨cr/cs, ?_⟩
   have hys:y*⟨s.1,hAj₀_le s.2⟩=⟨r.1,hAj₀_le r.2⟩:=Subtype.ext (by
    have hs0:s.1≠0:=fun h0=>hs (by rw[show s=0 from Subtype.ext h0];exact q₀.zero_mem)
    change y.1*s.1=r.1;rw[hy_eq,div_mul_cancel₀ _ hs0])
   have hres:=congr_arg (IsLocalRing.residue D.1) hys
   rw[map_mul,hcs,hcr] at hres
   have hcs_L:algebraMap C (IsLocalRing.ResidueField D.1) cs≠0:=(map_ne_zero _).mpr hcs_ne
   apply mul_right_cancel₀ hcs_L
   rw[←map_mul,div_mul_cancel₀ _ hcs_ne, ←hres];rfl
  exact hq₀_nmax (by
   have:Algebra.FiniteType C (S.affineChart j₀):=S.toProjModel.affineChart_finiteType j₀
   rw[ProjModel.isMaximal_iff_residueField_surjective (S.affineChart j₀) q₀]
   have:IsLocalRing (locSubalgebra (S.affineChart j₀) q₀):=locSubalgebra_isLocalRing (S.affineChart j₀) q₀
   let e:D.1 ≃ₐ[C] locSubalgebra (S.affineChart j₀) q₀:=Subalgebra.equivOfEq _ _ hD_eq
   intro z
   obtain⟨c,hc⟩:=hsurj_D ((IsLocalRing.ResidueField.mapEquiv e.toRingEquiv).symm z)
   refine⟨c, ?_⟩
   have h1:=congr_arg (IsLocalRing.ResidueField.mapEquiv e.toRingEquiv) hc
   rw[RingEquiv.apply_symm_apply] at h1
   rw[←h1]
   exact(SurfaceAtlas7000.residueField_mapEquiv_algebraMap e c).symm)
 obtain⟨m,hm_max,hq_le_m⟩:=Ideal.exists_le_maximal q_D hq_prime.ne_top
 have hq_lt_m:q_D< m:=lt_of_le_of_ne hq_le_m fun h=>hq_nmax (h ▸ hm_max)
 have hq_ht:q_D.height=1:=by
  obtain⟨P,hP⟩:=π.closedPt_of_maximal_B a m hm_max
  have:IsSmoothLocal2D P.1:=S.smooth_at P
  have hdim2:ringKrullDim (locSubalgebra (π.B a) m)=2:=by
   rw[←hP];exact IsSmoothLocal2D.ringKrullDim_eq_two (R:=P.1)
  let _:Algebra (π.B a) (locSubalgebra (π.B a) m):=
   (Subalgebra.inclusion (show π.B a≤locSubalgebra (π.B a) m from
    fun x hx=>⟨⟨x,hx⟩,1,hm_max.isPrime.one_notMem,by simp⟩)).toAlgebra
  have:IsLocalization.AtPrime (locSubalgebra (π.B a) m) m:=locSubalgebra_isLocalization (π.B a) m
  let eM:Localization.AtPrime m ≃+* locSubalgebra (π.B a) m:=
   (IsLocalization.algEquiv m.primeCompl (Localization.AtPrime m) (locSubalgebra (π.B a) m)).toRingEquiv
  have hm_ht:m.height=2:=by
   have h:=IsLocalization.AtPrime.ringKrullDim_eq_height m (Localization.AtPrime m)
   rw[ringKrullDim_eq_of_ringEquiv eM,hdim2] at h
   exact WithBot.coe_injective h.symm
  have hq_ge1:1≤q_D.height:=by
   have:(⊥ : Ideal (π.B a)).IsPrime:=Ideal.isPrime_bot
   have hlt:(⊥ : Ideal (π.B a))<q_D:=lt_of_le_of_ne bot_le hq_ne_bot.symm
   calc (1:ℕ∞)=0+1:=(zero_add 1).symm
    _≤(⊥ : Ideal (π.B a)).height+1:=add_le_add zero_le le_rfl
    _≤q_D.height:=Ideal.height_add_one_le_of_lt_of_isPrime hlt
  have hq_le1:q_D.height≤1:=by
   have:m.IsPrime:=hm_max.isPrime
   have hlt2:q_D.height+1≤ m.height:=Ideal.height_add_one_le_of_lt_of_isPrime hq_lt_m
   rw[hm_ht] at hlt2
   cases hq:q_D.height with
   | top=>rw[hq] at hlt2;simp at hlt2
   | coe k=>
    rw[hq] at hlt2
    have hk:k+1≤2:=by exact_mod_cast hlt2
    exact_mod_cast (show k≤1 by omega)
  exact le_antisymm hq_le1 hq_ge1
 obtain⟨D₀,hD₀⟩:=π.primeDiv_of_height_one_B a q_D hq_ht
 have hD₀_le:D₀.1≤D.1:=by
  rw[hD₀]
  rintro x ⟨r,s,hs,rfl⟩
  have hs_u:IsUnit (⟨s.1,hBa s.2⟩:D.1):=by
   by_contra hnu;exact hs ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
  obtain⟨u,hu⟩:=hs_u
  have hsinv:s.1⁻¹∈D.1:=by
   have h1:s.1*(u⁻¹:(D.1)ˣ).1.1=1:=by
    have:=congr_arg Subtype.val u.mul_inv
    change u.1.1*(u⁻¹:(D.1)ˣ).1.1=1 at this
    rwa[←congr_arg Subtype.val hu]
   rw[inv_eq_of_mul_eq_one_right h1];exact(u⁻¹:(D.1)ˣ).1.2
  rw[div_eq_mul_inv];exact D.1.mul_mem (hBa r.2) hsinv
 have hD₀_m:∀x:D₀.1,x∈maximalIdeal D₀.1→(⟨x.1,hD₀_le x.2⟩:D.1)∈maximalIdeal D.1:=by
  intro x hx
  have hx_mem:x.1∈locSubalgebra (π.B a) q_D:=hD₀ ▸ x.2
  obtain⟨r,s,hs,hEq⟩:=hx_mem
  have hr_qD:r∈q_D:=by
   by_contra hr_not
   have hxu:IsUnit x:=isUnit_iff_exists_inv.mpr ⟨⟨s.1/r.1,hD₀.symm ▸ ⟨s,r,hr_not,rfl⟩⟩,Subtype.ext (by
    have hr0:r.1≠0:=fun h0=>hr_not (by rw[show r=0 from Subtype.ext h0];exact q_D.zero_mem)
    have hs0:s.1≠0:=fun h0=>hs (by rw[show s=0 from Subtype.ext h0];exact q_D.zero_mem)
    change x.1*(s.1/r.1)=1;rw[hEq];field_simp [hr0,hs0])⟩
   exact(IsLocalRing.mem_maximalIdeal _).mp hx hxu
  have hs_u:IsUnit (⟨s.1,hBa s.2⟩:D.1):=by
   by_contra hnu;exact hs ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
  obtain⟨u,hu⟩:=hs_u
  have hsinv:s.1⁻¹∈D.1:=by
   have h1:s.1*(u⁻¹:(D.1)ˣ).1.1=1:=by
    have:=congr_arg Subtype.val u.mul_inv
    change u.1.1*(u⁻¹:(D.1)ˣ).1.1=1 at this
    rwa[←congr_arg Subtype.val hu]
   rw[inv_eq_of_mul_eq_one_right h1];exact(u⁻¹:(D.1)ˣ).1.2
  have hmul:(⟨x.1,hD₀_le x.2⟩:D.1)=⟨r.1,hBa r.2⟩*⟨s.1⁻¹,hsinv⟩:=Subtype.ext (by
   change x.1=r.1*s.1⁻¹;rw[hEq,div_eq_mul_inv])
  rw[hmul];exact(maximalIdeal D.1).mul_mem_right _ hr_qD
 have hD_eq_D₀:D.1=D₀.1:=by
  refine le_antisymm (fun x hx=> ?_) hD₀_le
  by_contra hx_not
  have hxinv:x⁻¹∈dvrValuationSubring D₀.1:=(dvrValuationSubring D₀.1).mem_or_inv_mem x |>.resolve_left hx_not
  have hxm0:(⟨x⁻¹,hxinv⟩:D₀.1)∈maximalIdeal D₀.1:=by
   rw[IsLocalRing.mem_maximalIdeal,mem_nonunits_iff]
   intro hu
   obtain⟨u,hu'⟩:=hu
   have hx_in:x∈D₀.1:=by
    have h1:x⁻¹*(u⁻¹:(D₀.1)ˣ).1.1=1:=by
     have:=congr_arg Subtype.val u.mul_inv
     change u.1.1*(u⁻¹:(D₀.1)ˣ).1.1=1 at this
     have hu_val:u.1.1=x⁻¹:=congr_arg Subtype.val hu'
     rwa[←hu_val]
    have hx0:x≠0:=fun h0=>hx_not (h0 ▸ D₀.1.zero_mem)
    have heq:(u⁻¹:(D₀.1)ˣ).1.1=x:=by
     have:=congr_arg (x * ·) h1
     rw[←mul_assoc,mul_inv_cancel₀ hx0,one_mul,mul_one] at this;exact this
    exact heq ▸ (u⁻¹:(D₀.1)ˣ).1.2
   exact hx_not hx_in
  have hxmD:=hD₀_m ⟨x⁻¹,hxinv⟩ hxm0
  have hx0:x≠0:=fun h0=>hx_not (h0 ▸ D₀.1.zero_mem)
  have h1:(1:D.1)=⟨x,hx⟩*⟨x⁻¹,hD₀_le hxinv⟩:=Subtype.ext (mul_inv_cancel₀ hx0).symm
  exact(maximalIdeal.isMaximal D.1).ne_top (Ideal.eq_top_of_isUnit_mem _ (h1 ▸ (maximalIdeal D.1).mul_mem_left _ hxmD) isUnit_one)
 exact⟨hq_prime,hq_ht,hD_eq_D₀.trans hD₀⟩
lemma exists_chart_section_exact_ord{S:SmoothProjSurface C K}(π:P2Projection S)(a:Fin 3)
  (E:S.Div)(D:S.toProjModel.PrimeDiv)(hBa:π.B a≤D.1):
  ∃x:K,x≠0∧S.ordVal D x= -E D ∧
   ∀D':S.toProjModel.PrimeDiv,π.B a≤D'.1→ -E D'≤S.ordVal D' x:=by
 classical
 obtain⟨ϖ,hϖ⟩:=IsDiscreteValuationRing.exists_irreducible D.1
 have hϖ0:ϖ.1≠0:=fun h0=>hϖ.ne_zero (Subtype.ext h0)
 have hϖ_ord:S.ordVal D ϖ.1=1:=ordVal_irreducible S D hϖ
 let x₀:K:=ϖ.1^(-E D)
 have hx₀0:x₀≠0:=zpow_ne_zero _ hϖ0
 have hx₀_ordD:S.ordVal D x₀= -E D:=by
  rw[ordVal_zpow S D hϖ0 (-E D),hϖ_ord,mul_one]
 let q_D:Ideal (π.B a):=(maximalIdeal D.1).comap (Subalgebra.inclusion hBa).toRingHom
 obtain⟨hqD_prime,_,hD_loc⟩:=locSubalgebra_B_eq_primeDiv π a D hBa
 have hex_sep:∀D':S.toProjModel.PrimeDiv,D'≠D→π.B a≤D'.1 →
   ∃s:π.B a,s∉q_D∧1≤S.ordVal D' s.1:=by
  intro D' hne hBa'
  let q_D':Ideal (π.B a):=(maximalIdeal D'.1).comap (Subalgebra.inclusion hBa').toRingHom
  obtain⟨hqD'_p,hqD'_ht,hD'_loc⟩:=locSubalgebra_B_eq_primeDiv π a D' hBa'
  have hnot_le:¬ q_D'≤q_D:=by
   intro hle
   have hq_eq:q_D'=q_D:=by
    by_contra hqne
    have hlt:q_D'<q_D:=lt_of_le_of_ne hle hqne
    have hht_le:q_D'.height+1≤q_D.height:=Ideal.height_add_one_le_of_lt_of_isPrime hlt
    have hqD_ht:q_D.height=1:=(locSubalgebra_B_eq_primeDiv π a D hBa).2.1
    rw[hqD'_ht,hqD_ht] at hht_le
    have h21:(2:ℕ)≤1:=by exact_mod_cast hht_le
    omega
   have hD_eq:D'.1=D.1:=by
    rw[hD'_loc,hD_loc]
    ext x
    change (∃r s:π.B a,s∉q_D'∧x=r.1/s.1)↔(∃r s:π.B a,s∉q_D∧x=r.1/s.1)
    rw[hq_eq]
   exact hne (Subtype.ext hD_eq)
  have⟨s,hs_in,hs_not⟩:∃s,s∈q_D'∧s∉q_D:=by
   by_contra hall;push Not at hall;exact hnot_le hall
  have hs0:s.1≠0:=fun h0=>hs_not (by rw[show s=0 from Subtype.ext h0];exact q_D.zero_mem)
  have hord_pos:1≤S.ordVal D' s.1:=by
   have hnn:=(ordVal_nonneg_iff S D' hs0).mpr (hBa' s.2)
   have hne0:S.ordVal D' s.1≠0:=fun h0=>by
    obtain⟨_,hu⟩:=(ordVal_eq_zero_iff_unit S D' hs0).mp h0
    exact(IsLocalRing.mem_maximalIdeal _).mp hs_in hu
   omega
  exact⟨s,hs_not,hord_pos⟩
 let S_bad:Finset S.toProjModel.PrimeDiv:=
  (((S.principalDiv x₀).support ∪ E.support).erase D).filter fun D'=>π.B a≤D'.1
 let s_of:S.toProjModel.PrimeDiv→π.B a:=fun D'=>
  if h:D'≠D∧π.B a≤D'.1 then (hex_sep D' h.1 h.2).choose else 1
 have hs_not_qD:∀D',s_of D'∉q_D:=fun D'=>by
  dsimp only[s_of];split_ifs with h
  · exact(hex_sep D' h.1 h.2).choose_spec.1
  · exact hqD_prime.one_notMem
 have hs_ne0:∀D',(s_of D').1≠0:=fun D' h0=>
  hs_not_qD D' (by rw[show s_of D'=0 from Subtype.ext h0];exact q_D.zero_mem)
 let s_prod:π.B a:= ∏D'∈S_bad,(s_of D')^(-E D'-S.ordVal D' x₀).toNat
 have hs_prod_not_qD:s_prod∉q_D:=by
  have hprod_not:∀T:Finset S.toProjModel.PrimeDiv,
    (∏D'∈T,(s_of D')^(-E D'-S.ordVal D' x₀).toNat)∉q_D:=fun T=>by
   induction T using Finset.induction_on with
   | empty=>simp only[Finset.prod_empty];exact hqD_prime.one_notMem
   | insert D' T hD' ih=>
    rw[Finset.prod_insert hD']
    exact fun hmem=>(hqD_prime.mem_or_mem hmem).elim
     (fun hp=>hs_not_qD D' (hqD_prime.mem_of_pow_mem _ hp)) ih
  exact hprod_not S_bad
 have hs_prod_val:s_prod.1= ∏D'∈S_bad,(s_of D').1^(-E D'-S.ordVal D' x₀).toNat:=by
  change (π.B a).val _=_
  rw[map_prod (π.B a).val];exact Finset.prod_congr rfl fun D' _=>map_pow (π.B a).val _ _
 have hs_prod_ne0:s_prod.1≠0:=fun h0=>
  hs_prod_not_qD (by rw[show s_prod=0 from Subtype.ext h0];exact q_D.zero_mem)
 have hs_prod_ordD:S.ordVal D s_prod.1=0:=by
  refine(ordVal_eq_zero_iff_unit S D hs_prod_ne0).mpr ⟨hBa s_prod.2, ?_⟩
  by_contra hnu;exact hs_prod_not_qD ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
 refine⟨s_prod.1*x₀,mul_ne_zero hs_prod_ne0 hx₀0, ?_,fun D' hBa'=> ?_⟩
 · rw[ordVal_mul S D hs_prod_ne0 hx₀0,hs_prod_ordD,hx₀_ordD,zero_add]
 · rw[ordVal_mul S D' hs_prod_ne0 hx₀0]
   by_cases hEqD:D'=D
   · subst hEqD;rw[hs_prod_ordD,hx₀_ordD,zero_add]
   · by_cases hmem:D'∈S_bad
     · have hprod_ord:∀T:Finset S.toProjModel.PrimeDiv,
         S.ordVal D' (∏D''∈T,(s_of D'').1^(-E D''-S.ordVal D'' x₀).toNat) =
          ∑D''∈T,((-E D''-S.ordVal D'' x₀).toNat:ℤ)*S.ordVal D' (s_of D'').1:=fun T=>by
        induction T using Finset.induction_on with
        | empty=>simp[ordVal_one]
        | insert D'' T hD'' ih=>
         rw[Finset.prod_insert hD'',Finset.sum_insert hD'']
         have h1:=pow_ne_zero (-E D''-S.ordVal D'' x₀).toNat (hs_ne0 D'')
         have h2:(∏D₃∈T,(s_of D₃).1^(-E D₃-S.ordVal D₃ x₀).toNat)≠0:=
          Finset.prod_ne_zero_iff.mpr fun D₃ _=>pow_ne_zero (-E D₃-S.ordVal D₃ x₀).toNat (hs_ne0 D₃)
         rw[ordVal_mul S D' h1 h2,ordVal_pow S D' (hs_ne0 D'')];exact congr_arg (_ + ·) ih
       have hnn:∀D''∈S_bad,0≤((-E D''-S.ordVal D'' x₀).toNat:ℤ)*S.ordVal D' (s_of D'').1:=fun D'' _=>
        mul_nonneg (Nat.cast_nonneg _) ((ordVal_nonneg_iff S D' (hs_ne0 D'')).mpr (hBa' (s_of D'').2))
       have hsD'_pos:1≤S.ordVal D' (s_of D').1:=by
        dsimp only[s_of];split_ifs with h
        · exact(hex_sep D' hEqD hBa').choose_spec.2
        · exact absurd ⟨hEqD,hBa'⟩ h
       have hterm: -E D'-S.ordVal D' x₀≤((-E D'-S.ordVal D' x₀).toNat:ℤ)*S.ordVal D' (s_of D').1:=by
        calc -E D'-S.ordVal D' x₀≤((-E D'-S.ordVal D' x₀).toNat:ℤ):=Int.self_le_toNat _
         _=((-E D'-S.ordVal D' x₀).toNat:ℤ)*1:=(mul_one _).symm
         _≤((-E D'-S.ordVal D' x₀).toNat:ℤ)*S.ordVal D' (s_of D').1:=
          mul_le_mul_of_nonneg_left hsD'_pos (Nat.cast_nonneg _)
       have hge: -E D'-S.ordVal D' x₀≤S.ordVal D' s_prod.1:=by
        rw[hs_prod_val,hprod_ord S_bad];exact le_trans hterm (Finset.single_le_sum hnn hmem)
       omega
     · have hnot_in:D'∉(S.principalDiv x₀).support ∪ E.support:=fun hu=>
        hmem (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hEqD,hu⟩,hBa'⟩)
       have hord0:S.ordVal D' x₀=0:=by
        have h0:=Finsupp.notMem_support_iff.mp (fun h=>hnot_in (Finset.mem_union_left _ h))
        rwa[S.principalDiv_apply hx₀0] at h0
       have hE0:E D'=0:=Finsupp.notMem_support_iff.mp (fun h=>hnot_in (Finset.mem_union_right _ h))
       have hsnn:0≤S.ordVal D' s_prod.1:=(ordVal_nonneg_iff S D' hs_prod_ne0).mpr (hBa' s_prod.2)
       omega
end ChartPrimeLoc
section LaurentDualityBase
variable{C K:Type*} [Field C][Field K][Algebra C K]
def F0{S:SmoothProjSurface C K}(π:P2Projection S):IntermediateField C K:=
 IntermediateField.adjoin C ({π.u,π.v}:Set K)
lemma laurEmbed_mem_F0{S:SmoothProjSurface C K}(π:P2Projection S)(f:Laur2 C):
  laurEmbed π f∈F0 π:=by
 rw[laurEmbed_apply]
 refine(F0 π).sum_mem fun p _=>(F0 π).mul_mem ((F0 π).algebraMap_mem _) ?_
 have hu:π.u∈F0 π:=IntermediateField.subset_adjoin C _ (Set.mem_insert _ _)
 have hv:π.v∈F0 π:=IntermediateField.subset_adjoin C _ (Set.mem_insert_of_mem _ rfl)
 exact(F0 π).mul_mem ((F0 π).toSubfield.zpow_mem hu p.1) ((F0 π).toSubfield.zpow_mem hv p.2)
lemma P_le_F0{S:SmoothProjSurface C K}(π:P2Projection S)(a:Fin 3):
  π.P a≤(F0 π).toSubalgebra:=by
 intro x hx
 fin_cases a
 · obtain⟨f,rfl⟩:=mem_P0_exists_A0 π hx;exact laurEmbed_mem_F0 π f.1
 · obtain⟨f,rfl⟩:=mem_P1_exists_A1 π hx;exact laurEmbed_mem_F0 π f.1
 · obtain⟨f,rfl⟩:=mem_P2_exists_A2 π hx;exact laurEmbed_mem_F0 π f.1
private lemma exists_nonzero_multiple_in_P{S:SmoothProjSurface C K}(π:P2Projection S)(a:Fin 3)
  (q:π.B a)(hq:q≠0):
  ∃(c:π.P a) (d:π.B a),c≠0∧q.1*d.1=c.1:=by
 let _:Algebra (π.P a) (π.B a):=π.instAlgebraPB a
 have hfin:Module.Finite (π.P a) (π.B a):=π.B_finite_over_P a
 have hint:IsIntegral (π.P a) q:=(Algebra.IsIntegral.of_finite (π.P a) (π.B a)).1 q

 have hex:∃n:ℕ, ∃p:Polynomial (π.P a),p≠0∧p.natDegree=n ∧
   Polynomial.eval₂ (algebraMap (π.P a) (π.B a)) q p=0:=by
  obtain⟨p,hp_mon,hp_ev⟩:=hint
  exact⟨p.natDegree,p,hp_mon.ne_zero,rfl,hp_ev⟩
 classical
 let n:=Nat.find hex
 obtain⟨p,hp0,hp_deg,hp_ev⟩:=Nat.find_spec hex
 have hc0_ne:p.coeff 0≠0:=by
  intro hc0

  have hX_dvd:Polynomial.X∣p:=Polynomial.X_dvd_iff.mpr hc0
  obtain⟨p₁,hp₁⟩:=hX_dvd
  have hp₁_ne:p₁≠0:=fun h0=>hp0 (by rw[hp₁,h0,mul_zero])
  have hp₁_ev:Polynomial.eval₂ (algebraMap (π.P a) (π.B a)) q p₁=0:=by
   have hmul:q*Polynomial.eval₂ (algebraMap (π.P a) (π.B a)) q p₁=0:=by
    have h1:=Polynomial.eval₂_mul (algebraMap (π.P a) (π.B a)) q (p:=Polynomial.X) (q:=p₁)
    rw[Polynomial.eval₂_X, ←hp₁,hp_ev] at h1
    exact h1.symm
   exact(mul_eq_zero.mp hmul).resolve_left hq
  have hdeg_lt:p₁.natDegree<n:=by
   change p₁.natDegree<Nat.find hex
   rw[←hp_deg,hp₁,Polynomial.natDegree_X_mul hp₁_ne];omega
  exact Nat.find_min hex hdeg_lt ⟨p₁,hp₁_ne,rfl,hp₁_ev⟩

 have hdecomp:p=Polynomial.C (p.coeff 0)+Polynomial.X*p.divX:=by
  ext k;cases k with
  | zero=>simp
  | succ k=>simp[Polynomial.coeff_X_mul]
 have hev':algebraMap (π.P a) (π.B a) (p.coeff 0)+q*Polynomial.eval₂ (algebraMap (π.P a) (π.B a)) q p.divX=0:=by
  have h:=hp_ev
  conv_lhs at h=>rw[hdecomp]
  rw[Polynomial.eval₂_add,Polynomial.eval₂_C,Polynomial.eval₂_mul,Polynomial.eval₂_X] at h
  exact h
 refine⟨p.coeff 0, -(Polynomial.eval₂ (algebraMap (π.P a) (π.B a)) q p.divX),hc0_ne, ?_⟩
 have h1:q * -(Polynomial.eval₂ (algebraMap (π.P a) (π.B a)) q p.divX)=algebraMap (π.P a) (π.B a) (p.coeff 0):=by
  rw[mul_neg];exact eq_neg_of_add_eq_zero_right (by rw[add_comm];exact hev') |>.symm
 exact congr_arg Subtype.val h1
theorem finiteDimensional_F0_K{S:SmoothProjSurface C K}(π:P2Projection S):
  FiniteDimensional (F0 π) K:=by
 let _:Algebra (π.P 0) (π.B 0):=π.instAlgebraPB 0
 have hfin:Module.Finite (π.P 0) (π.B 0):=π.B_finite_over_P 0
 obtain⟨n,g,hg⟩:=Module.Finite.exists_fin (R:=π.P 0) (M:=π.B 0)
 have hspan_B:∀b:π.B 0,b.1∈Submodule.span (F0 π) (Set.range fun i=>(g i).1):=fun b=>by
  have hb:b∈Submodule.span (π.P 0) (Set.range g):=by rw[hg];trivial
  rw[Finsupp.mem_span_range_iff_exists_finsupp] at hb
  obtain⟨c,hc⟩:=hb
  have hval:b.1= ∑i:Fin n,(c i).1*(g i).1:=by
   rw[←hc,Finsupp.sum_fintype c (fun i a=>a•g i) (fun _=>zero_smul _ _)]
   change (π.B 0).val (∑i,_)=_
   rw[map_sum (π.B 0).val];rfl
  rw[hval]
  refine Submodule.sum_mem _ fun i _=> ?_
  have hci:(c i).1∈F0 π:=P_le_F0 π 0 (c i).2
  change (⟨(c i).1,hci⟩:F0 π)•(g i).1∈_
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)
 have htop:Submodule.span (F0 π) (Set.range fun i=>(g i).1)= ⊤ := top_unique fun z _=>by
  have:IsFractionRing (π.B 0) K:=π.B_isFractionRing 0
  obtain⟨r,q,hq,rfl⟩:=IsFractionRing.div_surjective (A:=π.B 0) z
  obtain⟨c,d,hc0,hqd⟩:=exists_nonzero_multiple_in_P π 0 q (nonZeroDivisors.ne_zero hq)
  have hqK:q.1≠0:=fun h0=>nonZeroDivisors.ne_zero hq (Subtype.ext h0)
  have hcK:c.1≠0:=fun h0=>hc0 (Subtype.ext h0)
  have hdK:d.1≠0:=fun h0=>hcK (by rw[←hqd,h0,mul_zero])
  have hz_eq:r.1/q.1=c.1⁻¹*(r*d).1:=by
   change r.1/q.1=c.1⁻¹*(r.1*d.1)
   rw[←hqd];field_simp [hqK,hdK]
  change r.1/q.1∈_
  rw[hz_eq]
  have hcinv:c.1⁻¹∈F0 π:=(F0 π).inv_mem (P_le_F0 π 0 c.2)
  exact Submodule.smul_mem _ (⟨c.1⁻¹,hcinv⟩:F0 π) (hspan_B (r*d))
 change Module.Finite (F0 π) K
 rw[Module.finite_def, ←htop]
 exact Submodule.fg_span (Set.finite_range _)
end LaurentDualityBase
section LaurentDuality
variable{C K:Type*} [Field C][IsAlgClosed C][Field K][Algebra C K]
private structure DualBasisData{S:SmoothProjSurface C K}(π:P2Projection S) where
 τ:K →ₗ[F0 π] F0 π
 pairEquiv:K ≃ₗ[F0 π] Module.Dual (F0 π) K
 pairEquiv_apply:∀w z:K,pairEquiv w z=τ (w*z)
 r:ℕ
 eBasis:Fin 3→Module.Basis (Fin r) (F0 π) K
 he_mem_B:∀(a:Fin 3) (t:Fin r),eBasis a t∈π.B a
 eStar:Fin 3→Fin r→K
 heStar_exp:∀(a:Fin 3) (z:K),z= ∑t:Fin r,(τ (z*eBasis a t)).1*eStar a t
 M:S.Div
 hM_bound:∀(a:Fin 3) (t:Fin r) (D:S.toProjModel.PrimeDiv),
  eStar a t≠0→ -M D≤S.ordVal D (eStar a t)
private def poleBoundDiv{S:SmoothProjSurface C K}{ι:Type*} [Fintype ι](f:ι→K):
  { M:S.Div // ∀(i:ι)(D:S.toProjModel.PrimeDiv),f i≠0→ -M D≤S.ordVal D (f i) }:=by
 classical
 let suppM:Finset S.toProjModel.PrimeDiv:=
  Finset.univ.biUnion fun i=>(S.principalDiv (f i)).support
 let supVal (D:S.toProjModel.PrimeDiv):ℕ:=
  Finset.univ.sup fun i=>(-S.ordVal D (f i)).toNat
 let M:S.Div:=Finsupp.onFinset suppM (fun D=>(supVal D:ℤ)) (fun D hD=>by
  by_contra hnot
  have hall0:∀i:ι,(-S.ordVal D (f i)).toNat=0:=fun i=>by
   by_cases hf0:f i=0
   · simp[hf0,SmoothProjSurface.ordVal,dvrOrd]
   · have hnot':D∉(S.principalDiv (f i)).support:=fun hm=>
      hnot (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hm⟩)
     have h0:=Finsupp.notMem_support_iff.mp hnot'
     rw[S.principalDiv_apply hf0] at h0;simp[h0]
  have hsup0:supVal D=0:=Nat.eq_zero_of_le_zero (Finset.sup_le fun i _=>le_of_eq (hall0 i))
  rw[hsup0,Nat.cast_zero] at hD;exact hD rfl)
 refine⟨M,fun i D _=> ?_⟩
 have hM_val:M D=(supVal D:ℤ):=Finsupp.onFinset_apply
 have hle:(-S.ordVal D (f i)).toNat≤ supVal D:=
  Finset.le_sup (f:=fun j:ι=>(-S.ordVal D (f j)).toNat) (Finset.mem_univ i)
 calc -M D= -(supVal D:ℤ):=by rw[hM_val]
  _≤ -((-S.ordVal D (f i)).toNat:ℤ):=neg_le_neg (Int.ofNat_le.mpr hle)
  _≤ -(-S.ordVal D (f i)):=neg_le_neg (Int.self_le_toNat _)
  _=S.ordVal D (f i):=neg_neg _
private def mkDualBasisData{S:SmoothProjSurface C K}(π:P2Projection S):DualBasisData π:=by
 classical
 have:FiniteDimensional (F0 π) K:=finiteDimensional_F0_K π
 have hτ_ex:=LinearMap.exists_leftInverse_of_injective (Algebra.linearMap (F0 π) K)
  (LinearMap.ker_eq_bot.mpr (algebraMap (F0 π) K).injective)
 let τ:K →ₗ[F0 π] F0 π:=hτ_ex.choose
 have hτ1:τ 1=1:=by
  have h:=LinearMap.congr_fun hτ_ex.choose_spec 1
  simpa using h
 let pair:K →ₗ[F0 π] Module.Dual (F0 π) K:=
  { toFun:=fun w=>
     { toFun:=fun z=>τ (w*z)
       map_add':=fun x y=>by rw[mul_add,map_add]
       map_smul':=fun c x=>by
        change τ (w*(c.1*x))=c*τ (w*x)
        rw[show w*(c.1*x)=c•(w*x) from by change w*(c.1*x)=c.1*(w*x);ring,map_smul];rfl }
    map_add':=fun w₁ w₂=>LinearMap.ext fun z=>by
     change τ ((w₁+w₂)*z)=τ (w₁*z)+τ (w₂*z);rw[add_mul,map_add]
    map_smul':=fun c w=>LinearMap.ext fun z=>by
     change τ ((c.1*w)*z)=c*τ (w*z)
     rw[show(c.1*w)*z=c•(w*z) from by change (c.1*w)*z=c.1*(w*z);ring,map_smul];rfl }
 have hpair_inj:Function.Injective pair:=by
  rw[injective_iff_map_eq_zero]
  intro w hw
  by_contra hw0
  have h1:=LinearMap.congr_fun hw w⁻¹
  change τ (w*w⁻¹)=0 at h1
  rw[mul_inv_cancel₀ hw0,hτ1] at h1
  exact one_ne_zero h1
 have hpair_bij:Function.Bijective pair:=
  ⟨hpair_inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
   (Subspace.dual_finrank_eq (K:=F0 π) (V:=K)).symm).mp hpair_inj⟩
 let pairEquiv:K ≃ₗ[F0 π] Module.Dual (F0 π) K:=LinearEquiv.ofBijective pair hpair_bij
 let r:=Module.finrank (F0 π) K
 let b0:Module.Basis (Fin r) (F0 π) K:=Module.finBasis (F0 π) K
 have hscale:∀(a:Fin 3) (t:Fin r), ∃c:π.P a,c≠0∧c.1*b0 t∈π.B a:=by
  intro a t
  have:IsFractionRing (π.B a) K:=π.B_isFractionRing a
  obtain⟨p,q,hq,hb_eq⟩:=IsFractionRing.div_surjective (A:=π.B a) (b0 t)
  obtain⟨c,d,hc0,hqd⟩:=exists_nonzero_multiple_in_P π a q (nonZeroDivisors.ne_zero hq)
  refine⟨c,hc0, ?_⟩
  have hqK:q.1≠0:=fun h0=>nonZeroDivisors.ne_zero hq (Subtype.ext h0)
  have heq:c.1*b0 t=(p*d).1:=by
   rw[←hb_eq];change c.1*(p.1/q.1)=p.1*d.1
   rw[←hqd];field_simp [hqK]
  rw[heq];exact(p*d).2
 let cScale (a:Fin 3) (t:Fin r):(F0 π)ˣ:=
  Units.mk0 ⟨(hscale a t).choose.1,P_le_F0 π a (hscale a t).choose.2⟩
   (fun h0=>(hscale a t).choose_spec.1 (Subtype.ext (congr_arg (fun x:F0 π=>x.1) h0)))
 let eBasis (a:Fin 3):Module.Basis (Fin r) (F0 π) K:=b0.unitsSMul (cScale a)
 have he_mem_B:∀(a:Fin 3) (t:Fin r),eBasis a t∈π.B a:=fun a t=>by
  dsimp only[eBasis];rw[Module.Basis.unitsSMul_apply]
  change (cScale a t:F0 π).1*b0 t∈π.B a
  exact(hscale a t).choose_spec.2
 let eStar (a:Fin 3) (t:Fin r):K:=pairEquiv.symm ((eBasis a).dualBasis t)
 have heStar_exp:∀(a:Fin 3) (z:K),
   z= ∑t:Fin r,(τ (z*eBasis a t)).1*eStar a t:=fun a z=>by
  apply hpair_inj
  apply(eBasis a).ext;intro s
  change τ (z*eBasis a s)=τ ((∑t:Fin r,(τ (z*eBasis a t)).1*eStar a t)*eBasis a s)
  rw[Finset.sum_mul,map_sum]
  rw[Finset.sum_eq_single s
   (fun t _ hne=>by
    have hsm:((τ (z*eBasis a t)).1*eStar a t)*eBasis a s =
      (τ (z*eBasis a t))•(eStar a t*eBasis a s):=by
     change ((τ (z*eBasis a t)).1*eStar a t)*eBasis a s=(τ (z*eBasis a t)).1*(eStar a t*eBasis a s);ring
    rw[hsm,map_smul]
    have hpair_st:τ (eStar a t*eBasis a s)=0:=by
     have h:=LinearMap.congr_fun (pairEquiv.apply_symm_apply ((eBasis a).dualBasis t)) (eBasis a s)
     change τ (eStar a t*eBasis a s)=(eBasis a).dualBasis t (eBasis a s) at h
     rw[h,(eBasis a).dualBasis_apply_self];simp[hne.symm]
    rw[hpair_st,smul_zero])
   (fun h=>absurd (Finset.mem_univ s) h)]
  have hsm:((τ (z*eBasis a s)).1*eStar a s)*eBasis a s =
    (τ (z*eBasis a s))•(eStar a s*eBasis a s):=by
   change ((τ (z*eBasis a s)).1*eStar a s)*eBasis a s=(τ (z*eBasis a s)).1*(eStar a s*eBasis a s);ring
  rw[hsm,map_smul]
  have hpair_ss:τ (eStar a s*eBasis a s)=1:=by
   have h:=LinearMap.congr_fun (pairEquiv.apply_symm_apply ((eBasis a).dualBasis s)) (eBasis a s)
   change τ (eStar a s*eBasis a s)=(eBasis a).dualBasis s (eBasis a s) at h
   rw[h,(eBasis a).dualBasis_apply_self];simp
  rw[hpair_ss,smul_eq_mul,mul_one]
 let pb:=poleBoundDiv (S:=S) (fun p:Fin 3×Fin r=>eStar p.1 p.2)
 exact⟨τ,pairEquiv,fun _ _=>rfl,r,eBasis,he_mem_B,eStar,heStar_exp,
  pb.1,fun a t D hne=>pb.2 (a,t) D hne⟩
private def dualLamTilde{S:SmoothProjSurface C K}(π:P2Projection S)(E:S.Div)
  (lam:Module.Dual C (P2Coh.H2 (OSheaf π E))):(OSheaf π E).M012 →ₗ[C] C:=
 lam.comp (Submodule.mkQ (LinearMap.range (P2Coh.d1 (OSheaf π E))))
private lemma dualLamTilde_M01{S:SmoothProjSurface C K}(π:P2Projection S)(E:S.Div)
  (lam:Module.Dual C (P2Coh.H2 (OSheaf π E)))(y:(OSheaf π E).M01):
  dualLamTilde π E lam ((OSheaf π E).r01_012 y)=0:=by
 change lam (Submodule.Quotient.mk ((OSheaf π E).r01_012 y))=0
 have hmem:(OSheaf π E).r01_012 y∈LinearMap.range (P2Coh.d1 (OSheaf π E)):=
  ⟨(y,0,0),by change (OSheaf π E).r12_012 0-(OSheaf π E).r02_012 0+(OSheaf π E).r01_012 y=_;simp⟩
 rw[(Submodule.Quotient.mk_eq_zero _).mpr hmem,map_zero]
private lemma dualLamTilde_M02{S:SmoothProjSurface C K}(π:P2Projection S)(E:S.Div)
  (lam:Module.Dual C (P2Coh.H2 (OSheaf π E)))(y:(OSheaf π E).M02):
  dualLamTilde π E lam ((OSheaf π E).r02_012 y)=0:=by
 change lam (Submodule.Quotient.mk ((OSheaf π E).r02_012 y))=0
 have hmem:(OSheaf π E).r02_012 y∈LinearMap.range (P2Coh.d1 (OSheaf π E)):=
  ⟨(0, -y,0),by change (OSheaf π E).r12_012 0-(OSheaf π E).r02_012 (-y)+(OSheaf π E).r01_012 0=_;simp⟩
 rw[(Submodule.Quotient.mk_eq_zero _).mpr hmem,map_zero]
private lemma dualLamTilde_M12{S:SmoothProjSurface C K}(π:P2Projection S)(E:S.Div)
  (lam:Module.Dual C (P2Coh.H2 (OSheaf π E)))(y:(OSheaf π E).M12):
  dualLamTilde π E lam ((OSheaf π E).r12_012 y)=0:=by
 change lam (Submodule.Quotient.mk ((OSheaf π E).r12_012 y))=0
 have hmem:(OSheaf π E).r12_012 y∈LinearMap.range (P2Coh.d1 (OSheaf π E)):=
  ⟨(0,0,y),by change (OSheaf π E).r12_012 y-(OSheaf π E).r02_012 0+(OSheaf π E).r01_012 0=_;simp⟩
 rw[(Submodule.Quotient.mk_eq_zero _).mpr hmem,map_zero]
private def dualTo012{S:SmoothProjSurface C K}(π:P2Projection S)(E:S.Div):
  (OSheaf π E).M0 →ₗ[C] (OSheaf π E).M012:=
 (OSheaf π E).r01_012.comp (OSheaf π E).r0_01
private lemma dual_vanish_M0{S:SmoothProjSurface C K}(π:P2Projection S)(E:S.Div)
  (x:(OSheaf π E).M0):
  ∃N:ℕ, ∀lam (i j:ℕ),N≤ i+j+2 →
   dualLamTilde π E lam (mon C (-1-(i:ℤ)) (-1-(j:ℤ))•dualTo012 π E x)=0:=by
 obtain⟨N,y12,hy12⟩:=(OSheaf π E).loc12_012.surj (dualTo012 π E x)
 refine⟨N,fun lam i j hij=> ?_⟩
 have hcoeff_mem:mon C ((N:ℤ)-1-(i:ℤ)) (-1-(j:ℤ))∈A12 C:=fun p hp=>by
  have:=Finset.mem_singleton.mp (Finsupp.support_single_subset hp);rw[this];dsimp;omega
 have hEq:mon C (-1-(i:ℤ)) (-1-(j:ℤ))•dualTo012 π E x =
   (OSheaf π E).r12_012 ((⟨mon C ((N:ℤ)-1-(i:ℤ)) (-1-(j:ℤ)),hcoeff_mem⟩:A12 C)•y12):=by
  rw[(OSheaf π E).loc12_012.map_smul,hy12,smul_smul]
  congr 1
  change mon C (-1-(i:ℤ)) (-1-(j:ℤ)) =
   mon C ((N:ℤ)-1-(i:ℤ)) (-1-(j:ℤ))*(mon C (-1) 0)^N
  rw[mon_pow,mon_mul];congr 1<;>ring
 rw[hEq];exact dualLamTilde_M12 π E lam _
private def dualPhiA0{S:SmoothProjSurface C K}(π:P2Projection S)(E:S.Div)
  (lam:Module.Dual C (P2Coh.H2 (OSheaf π E)))(x:(OSheaf π E).M0):A0 C:=
 let N:=(dual_vanish_M0 π E x).choose
 ∑i∈Finset.range N, ∑j∈Finset.range N,
  ⟨AddMonoidAlgebra.single ((i:ℤ),(j:ℤ))
   (dualLamTilde π E lam (mon C (-1-(i:ℤ)) (-1-(j:ℤ))•dualTo012 π E x)),fun p hp=>by
   have:=Finset.mem_singleton.mp (Finsupp.support_single_subset hp);rw[this]
   exact⟨Nat.cast_nonneg _,Nat.cast_nonneg _⟩⟩
private lemma dualPhiA0_coeff{S:SmoothProjSurface C K}(π:P2Projection S)(E:S.Div)
  (lam:Module.Dual C (P2Coh.H2 (OSheaf π E)))(x:(OSheaf π E).M0)(p:ℤ×ℤ):
  (dualPhiA0 π E lam x).1.coeff p =
   if 0≤p.1∧0≤p.2 then dualLamTilde π E lam (mon C (-1-p.1) (-1-p.2)•dualTo012 π E x) else 0:=by
 let N:=(dual_vanish_M0 π E x).choose
 have hval:(dualPhiA0 π E lam x).1= ∑i∈Finset.range N, ∑j∈Finset.range N,
   AddMonoidAlgebra.single ((i:ℤ),(j:ℤ)) (dualLamTilde π E lam (mon C (-1-(i:ℤ)) (-1-(j:ℤ))•dualTo012 π E x)):=by
  dsimp only[dualPhiA0]
  change (A0 C).val _=_
  rw[map_sum (A0 C).val];refine Finset.sum_congr rfl fun i _=>map_sum (A0 C).val _ _
 rw[hval,AddMonoidAlgebra.coeff_sum]
 have hsum1:(∑i∈Finset.range N,(∑j∈Finset.range N,
   AddMonoidAlgebra.single ((i:ℤ),(j:ℤ)) (dualLamTilde π E lam (mon C (-1-(i:ℤ)) (-1-(j:ℤ))•dualTo012 π E x))).coeff) p =
   ∑i∈Finset.range N, ∑j∈Finset.range N,
    (AddMonoidAlgebra.single ((i:ℤ),(j:ℤ)) (dualLamTilde π E lam (mon C (-1-(i:ℤ)) (-1-(j:ℤ))•dualTo012 π E x))).coeff p:=by
  let ev:(ℤ×ℤ →₀ C) →+ C:=Finsupp.applyAddHom p
  change ev _=_
  rw[map_sum ev]
  refine Finset.sum_congr rfl fun i _=> ?_
  rw[AddMonoidAlgebra.coeff_sum]
  exact map_sum ev _ _
 rw[hsum1]
 split_ifs with hp
 · by_cases hlt:p.1.toNat<N∧p.2.toNat<N
   · rw[Finset.sum_eq_single p.1.toNat
      (fun i _ hne=>Finset.sum_eq_zero fun j _=>by
       change (Finsupp.single ((i:ℤ),(j:ℤ)) _) p=0
       have hne':((i:ℤ),(j:ℤ))≠p:=fun h=>hne (by
        have:=congr_arg Prod.fst h;omega)
       rw[Finsupp.single_apply];simp only[hne', ↓reduceIte])
      (fun h=>absurd (Finset.mem_range.mpr hlt.1) h)]
     rw[Finset.sum_eq_single p.2.toNat
      (fun j _ hne=>by
       change (Finsupp.single ((p.1.toNat:ℤ),(j:ℤ)) _) p=0
       have hne':((p.1.toNat:ℤ),(j:ℤ))≠p:=fun h=>hne (by
        have:=congr_arg Prod.snd h;omega)
       rw[Finsupp.single_apply];simp only[hne', ↓reduceIte])
      (fun h=>absurd (Finset.mem_range.mpr hlt.2) h)]
     have hp_eq:((p.1.toNat:ℤ),(p.2.toNat:ℤ))=p:=
      Prod.ext (Int.toNat_of_nonneg hp.1) (Int.toNat_of_nonneg hp.2)
     change (Finsupp.single ((p.1.toNat:ℤ),(p.2.toNat:ℤ)) _) p=_
     rw[hp_eq,Finsupp.single_eq_same,Int.toNat_of_nonneg hp.1,Int.toNat_of_nonneg hp.2]
   · have hge:N≤p.1.toNat+p.2.toNat+2:=by omega
     have hv0:=(dual_vanish_M0 π E x).choose_spec lam p.1.toNat p.2.toNat hge
     rw[Int.toNat_of_nonneg hp.1,Int.toNat_of_nonneg hp.2] at hv0
     rw[hv0]
     refine Finset.sum_eq_zero fun i hi=>Finset.sum_eq_zero fun j hj=> ?_
     change (Finsupp.single ((i:ℤ),(j:ℤ)) _) p=0
     rw[Finsupp.single_apply]
     have hne:((i:ℤ),(j:ℤ))≠p:=fun h=>hlt ⟨by
      have:=congr_arg Prod.fst h;have:=Finset.mem_range.mp hi;omega,by
      have:=congr_arg Prod.snd h;have:=Finset.mem_range.mp hj;omega⟩
     simp[hne]
 · refine Finset.sum_eq_zero fun i _=>Finset.sum_eq_zero fun j _=> ?_
   change (Finsupp.single ((i:ℤ),(j:ℤ)) _) p=0
   rw[Finsupp.single_apply]
   have hne:((i:ℤ),(j:ℤ))≠p:=fun h=>hp ⟨by rw[←congr_arg Prod.fst h];exact Nat.cast_nonneg _,
    by rw[←congr_arg Prod.snd h];exact Nat.cast_nonneg _⟩
   simp[hne]
private lemma dualPhiA0_add{S:SmoothProjSurface C K}(π:P2Projection S)(E:S.Div)
  (lam:Module.Dual C (P2Coh.H2 (OSheaf π E)))(x y:(OSheaf π E).M0):
  dualPhiA0 π E lam (x+y)=dualPhiA0 π E lam x+dualPhiA0 π E lam y:=by
 apply Subtype.ext;apply AddMonoidAlgebra.ext;apply Finsupp.ext;intro p
 change (dualPhiA0 π E lam (x+y)).1.coeff p=(dualPhiA0 π E lam x).1.coeff p+(dualPhiA0 π E lam y).1.coeff p
 rw[dualPhiA0_coeff,dualPhiA0_coeff,dualPhiA0_coeff]
 split_ifs
 · rw[map_add,smul_add,map_add]
 · rw[add_zero]
private lemma dualPhiA0_smul_C{S:SmoothProjSurface C K}(π:P2Projection S)(E:S.Div)
  (lam:Module.Dual C (P2Coh.H2 (OSheaf π E)))(c:C)(x:(OSheaf π E).M0):
  dualPhiA0 π E lam (c•x)=c•dualPhiA0 π E lam x:=by
 apply Subtype.ext;apply AddMonoidAlgebra.ext;apply Finsupp.ext;intro p
 change (dualPhiA0 π E lam (c•x)).1.coeff p=c*(dualPhiA0 π E lam x).1.coeff p
 rw[dualPhiA0_coeff,dualPhiA0_coeff]
 split_ifs
 · rw[LinearMap.map_smul (dualTo012 π E),smul_comm,LinearMap.map_smul (dualLamTilde π E lam),smul_eq_mul]
 · rw[mul_zero]
private lemma dualPhiA0_smul_u{S:SmoothProjSurface C K}(π:P2Projection S)(E:S.Div)
  (lam:Module.Dual C (P2Coh.H2 (OSheaf π E)))(x:(OSheaf π E).M0):
  dualPhiA0 π E lam ((uA0 (C:=C))•x)=(uA0 (C:=C))*dualPhiA0 π E lam x:=by
 apply Subtype.ext;apply AddMonoidAlgebra.ext;apply Finsupp.ext;intro p
 change (dualPhiA0 π E lam ((uA0 (C:=C))•x)).1.coeff p=(mon C 1 0*(dualPhiA0 π E lam x).1).coeff p
 rw[dualPhiA0_coeff,mul_mon_coeff,dualPhiA0_coeff]
 have hto012:dualTo012 π E ((uA0 (C:=C))•x)=mon C 1 0•dualTo012 π E x:=by
  dsimp only[dualTo012];rw[LinearMap.comp_apply,(OSheaf π E).loc0_01.map_smul,(OSheaf π E).loc01_012.map_smul];rfl
 by_cases hp:0≤p.1∧0≤p.2
 · by_cases hp1:p.1=0
   · have hnot:¬ (0≤p.1-1∧0≤p.2-0):=by omega
     simp only[hp,and_self, ↓reduceIte,hnot]
     rw[hto012,smul_smul,mon_mul,show -1-p.1+1=0 by omega,show -1-p.2+0= -1-p.2 by omega]
     have hm02:mon C 0 (-1-p.2)∈A02 C:=fun q hq=>by
      have:=Finset.mem_singleton.mp (Finsupp.support_single_subset hq);rw[this]
     have hEq:mon C 0 (-1-p.2)•dualTo012 π E x =
       (OSheaf π E).r02_012 ((⟨mon C 0 (-1-p.2),hm02⟩:A02 C)•(OSheaf π E).r0_02 x):=by
      rw[(OSheaf π E).loc02_012.map_smul, ←(OSheaf π E).comm0];rfl
     rw[hEq];exact dualLamTilde_M02 π E lam _
   · have hpos:0≤p.1-1∧0≤p.2-0:=⟨by omega,by omega⟩
     simp only[hp,hpos,and_self, ↓reduceIte]
     rw[hto012,smul_smul,mon_mul,show -1-p.1+1= -1-(p.1-1) by omega,
      show -1-p.2+0= -1-(p.2-0) by omega]
 · have hnot:¬ (0≤p.1-1∧0≤p.2-0):=by omega
   simp only[hp,hnot, ↓reduceIte]
private lemma dualPhiA0_smul_v{S:SmoothProjSurface C K}(π:P2Projection S)(E:S.Div)
  (lam:Module.Dual C (P2Coh.H2 (OSheaf π E)))(x:(OSheaf π E).M0):
  dualPhiA0 π E lam ((vA0 (C:=C))•x)=(vA0 (C:=C))*dualPhiA0 π E lam x:=by
 apply Subtype.ext;apply AddMonoidAlgebra.ext;apply Finsupp.ext;intro p
 change (dualPhiA0 π E lam ((vA0 (C:=C))•x)).1.coeff p=(mon C 0 1*(dualPhiA0 π E lam x).1).coeff p
 rw[dualPhiA0_coeff,mul_mon_coeff,dualPhiA0_coeff]
 have hto012:dualTo012 π E ((vA0 (C:=C))•x)=mon C 0 1•dualTo012 π E x:=by
  dsimp only[dualTo012];rw[LinearMap.comp_apply,(OSheaf π E).loc0_01.map_smul,(OSheaf π E).loc01_012.map_smul];rfl
 by_cases hp:0≤p.1∧0≤p.2
 · by_cases hp2:p.2=0
   · have hnot:¬ (0≤p.1-0∧0≤p.2-1):=by omega
     simp only[hp,and_self, ↓reduceIte,hnot]
     rw[hto012,smul_smul,mon_mul,show -1-p.1+0= -1-p.1 by omega,show -1-p.2+1=0 by omega]
     have hm01:mon C (-1-p.1) 0∈A01 C:=fun q hq=>by
      have:=Finset.mem_singleton.mp (Finsupp.support_single_subset hq);rw[this]
     have hEq:mon C (-1-p.1) 0•dualTo012 π E x =
       (OSheaf π E).r01_012 ((⟨mon C (-1-p.1) 0,hm01⟩:A01 C)•(OSheaf π E).r0_01 x):=by
      rw[(OSheaf π E).loc01_012.map_smul];rfl
     rw[hEq];exact dualLamTilde_M01 π E lam _
   · have hpos:0≤p.1-0∧0≤p.2-1:=⟨by omega,by omega⟩
     simp only[hp,hpos,and_self, ↓reduceIte]
     rw[hto012,smul_smul,mon_mul,show -1-p.1+0= -1-(p.1-0) by omega,
      show -1-p.2+1= -1-(p.2-1) by omega]
 · have hnot:¬ (0≤p.1-0∧0≤p.2-1):=by omega
   simp only[hp,hnot, ↓reduceIte]
private lemma dualPhiA0_smul_A0{S:SmoothProjSurface C K}(π:P2Projection S)(E:S.Div)
  (lam:Module.Dual C (P2Coh.H2 (OSheaf π E)))(a:A0 C)(x:(OSheaf π E).M0):
  dualPhiA0 π E lam (a•x)=a*dualPhiA0 π E lam x:=by
 have ha_mem:a.1∈Algebra.adjoin C ({mon C 1 0,mon C 0 1}:Set (Laur2 C)):=A0_eq_adjoin (C:=C) ▸ a.2
 refine Algebra.adjoin_induction
  (p:=fun f hf=> ∀y:(OSheaf π E).M0,
   dualPhiA0 π E lam ((⟨f,A0_eq_adjoin (C:=C) ▸ hf⟩:A0 C)•y) =
    ⟨f,A0_eq_adjoin (C:=C) ▸ hf⟩*dualPhiA0 π E lam y)
  ?_ ?_ ?_ ?_ ha_mem x
 · rintro _ (rfl | rfl) y
   · exact dualPhiA0_smul_u π E lam y
   · exact dualPhiA0_smul_v π E lam y
 · intro c y
   have h1:(⟨algebraMap C (Laur2 C) c,(A0 C).algebraMap_mem c⟩:A0 C)•y=c•y:=by
    apply Subtype.ext;apply KOver.ext;change laurEmbed π (algebraMap C (Laur2 C) c)*_=algebraMap C K c*_
    rw[AlgHom.commutes]
   have h2:(⟨algebraMap C (Laur2 C) c,(A0 C).algebraMap_mem c⟩:A0 C)*dualPhiA0 π E lam y=c•dualPhiA0 π E lam y:=by
    apply Subtype.ext;exact(Algebra.smul_def c _).symm
   rw[h1,h2];exact dualPhiA0_smul_C π E lam c y
 · intro f g hf hg hMf hMg y
   let fa:A0 C:=⟨f,A0_eq_adjoin (C:=C) ▸ hf⟩
   let ga:A0 C:=⟨g,A0_eq_adjoin (C:=C) ▸ hg⟩
   have hfg_eq:(⟨f+g,A0_eq_adjoin (C:=C) ▸ (Algebra.adjoin C _).add_mem hf hg⟩:A0 C)=fa+ga:=rfl
   rw[hfg_eq,add_smul,dualPhiA0_add,hMf y,hMg y,add_mul]
 · intro f g hf hg hMf hMg y
   let fa:A0 C:=⟨f,A0_eq_adjoin (C:=C) ▸ hf⟩
   let ga:A0 C:=⟨g,A0_eq_adjoin (C:=C) ▸ hg⟩
   have hfg_eq:(⟨f*g,A0_eq_adjoin (C:=C) ▸ (Algebra.adjoin C _).mul_mem hf hg⟩:A0 C)=fa*ga:=rfl
   rw[hfg_eq,mul_smul,hMf,hMg,mul_assoc]
private lemma dual_clear_M0{S:SmoothProjSurface C K}(π:P2Projection S)(E:S.Div)(z:K):
  ∃(a:A0 C) (x:(OSheaf π E).M0),a≠0∧(x:OSh_M0 π E).1.val=laurEmbed π a.1*z:=by
 obtain⟨tE,htE0,htE_ord⟩:=exists_clearing_denom_B π 0 (-E)
 have:IsFractionRing (π.B 0) K:=π.B_isFractionRing 0
 obtain⟨p,q,hq,hz_eq⟩:=IsFractionRing.div_surjective (A:=π.B 0) z
 obtain⟨c1,d1,hc1,hqd⟩:=exists_nonzero_multiple_in_P π 0 q (nonZeroDivisors.ne_zero hq)
 obtain⟨c2,d2,hc2,htd⟩:=exists_nonzero_multiple_in_P π 0 tE (fun h0=>htE0 (congr_arg Subtype.val h0))
 have hc12_mem:c1.1*c2.1∈π.P 0:=(π.P 0).mul_mem c1.2 c2.2
 obtain⟨a,ha_eq⟩:=mem_P0_exists_A0 π hc12_mem
 have ha0:a≠0:=fun h0=>by
  rw[h0,ZeroMemClass.coe_zero,map_zero] at ha_eq
  have h1:c1.1≠0:=fun h=>hc1 (Subtype.ext h)
  have h2:c2.1≠0:=fun h=>hc2 (Subtype.ext h)
  exact mul_ne_zero h1 h2 ha_eq.symm
 have hqK:q.1≠0:=fun h0=>nonZeroDivisors.ne_zero hq (Subtype.ext h0)
 have hval_eq:laurEmbed π a.1*z=tE.1*(p*d1*d2).1:=by
  rw[ha_eq, ←hz_eq, ←hqd, ←htd]
  change (q.1*d1.1)*(tE.1*d2.1)*(p.1/q.1)=tE.1*(p.1*d1.1*d2.1)
  field_simp [hqK]
 have hmem:(⟨laurEmbed π a.1*z⟩:KOver π)∈OSh_M0 π E:=by
  rw[hval_eq]
  by_cases hpd0:(p*d1*d2).1=0
  · left;rw[hpd0,mul_zero]
  · right;intro D hD
    rw[ordVal_mul S D htE0 hpd0]
    have h1:=htE_ord D hD;rw[Finsupp.neg_apply] at h1
    have h2:0≤S.ordVal D (p*d1*d2).1:=(ordVal_nonneg_iff S D hpd0).mpr (hD (p*d1*d2).2)
    omega
 exact⟨a,⟨⟨laurEmbed π a.1*z⟩,hmem⟩,ha0,rfl⟩
private def dualPhiExtFun{S:SmoothProjSurface C K}(π:P2Projection S)(E:S.Div)
  (lam:Module.Dual C (P2Coh.H2 (OSheaf π E)))(z:K):F0 π:=
 let a:=(dual_clear_M0 π E z).choose
 let x:=(dual_clear_M0 π E z).choose_spec.choose
 ⟨laurEmbed π (dualPhiA0 π E lam x).1/laurEmbed π a.1,
  (F0 π).div_mem (laurEmbed_mem_F0 π _) (laurEmbed_mem_F0 π _)⟩
private lemma dualPhiExtFun_eq{S:SmoothProjSurface C K}(π:P2Projection S)(E:S.Div)
  (lam:Module.Dual C (P2Coh.H2 (OSheaf π E)))(z:K)(a:A0 C)(x:(OSheaf π E).M0)
  (ha0:a≠0)(hxz:(x:OSh_M0 π E).1.val=laurEmbed π a.1*z):
  (dualPhiExtFun π E lam z).1=laurEmbed π (dualPhiA0 π E lam x).1/laurEmbed π a.1:=by
 let a₀:=(dual_clear_M0 π E z).choose
 let x₀:=(dual_clear_M0 π E z).choose_spec.choose
 have ha₀0:a₀≠0:=(dual_clear_M0 π E z).choose_spec.choose_spec.1
 have hx₀z:(x₀:OSh_M0 π E).1.val=laurEmbed π a₀.1*z:=(dual_clear_M0 π E z).choose_spec.choose_spec.2
 have hax:a•x₀=a₀•x:=Subtype.ext (KOver.ext (by
  change laurEmbed π a.1*(x₀:OSh_M0 π E).1.val=laurEmbed π a₀.1*(x:OSh_M0 π E).1.val
  rw[hx₀z,hxz];ring))
 have hPhi_eq:a*dualPhiA0 π E lam x₀=a₀*dualPhiA0 π E lam x:=by
  rw[←dualPhiA0_smul_A0, ←dualPhiA0_smul_A0,hax]
 have hK_eq:laurEmbed π a.1*laurEmbed π (dualPhiA0 π E lam x₀).1 =
   laurEmbed π a₀.1*laurEmbed π (dualPhiA0 π E lam x).1:=by
  rw[←map_mul, ←map_mul];exact congr_arg (fun u:A0 C=>laurEmbed π u.1) hPhi_eq
 have haK:laurEmbed π a.1≠0:=fun h0=>ha0 (Subtype.ext (laurEmbed_injective π (by simpa using h0)))
 have ha₀K:laurEmbed π a₀.1≠0:=fun h0=>ha₀0 (Subtype.ext (laurEmbed_injective π (by simpa using h0)))
 change laurEmbed π (dualPhiA0 π E lam x₀).1/laurEmbed π a₀.1=laurEmbed π (dualPhiA0 π E lam x).1/laurEmbed π a.1
 rw[div_eq_div_iff ha₀K haK];linear_combination hK_eq
omit [IsAlgClosed C] in
private lemma F0_mem_frac_A0{S:SmoothProjSurface C K}(π:P2Projection S)(c:F0 π):
  ∃p q:A0 C,q≠0∧c.1=laurEmbed π p.1/laurEmbed π q.1:=by
 let R:Subfield K:=
  { carrier:={y:K | ∃p q:A0 C,q≠0∧y=laurEmbed π p.1/laurEmbed π q.1}
    mul_mem':=by
     rintro _ _ ⟨p₁,q₁,hq₁,rfl⟩ ⟨p₂,q₂,hq₂,rfl⟩
     exact⟨p₁*p₂,q₁*q₂,mul_ne_zero hq₁ hq₂,by
      rw[Subalgebra.coe_mul,Subalgebra.coe_mul,map_mul,map_mul,div_mul_div_comm]⟩
    one_mem':=⟨1,1,one_ne_zero,by simp⟩
    add_mem':=by
     rintro _ _ ⟨p₁,q₁,hq₁,rfl⟩ ⟨p₂,q₂,hq₂,rfl⟩
     have h1:laurEmbed π q₁.1≠0:=fun h=>hq₁ (Subtype.ext (laurEmbed_injective π (by simpa using h)))
     have h2:laurEmbed π q₂.1≠0:=fun h=>hq₂ (Subtype.ext (laurEmbed_injective π (by simpa using h)))
     exact⟨p₁*q₂+p₂*q₁,q₁*q₂,mul_ne_zero hq₁ hq₂,by
      rw[Subalgebra.coe_add,Subalgebra.coe_mul,Subalgebra.coe_mul,Subalgebra.coe_mul,
       map_add,map_mul,map_mul,map_mul];field_simp [h1,h2]⟩
    zero_mem':=⟨0,1,one_ne_zero,by simp⟩
    neg_mem':=by
     rintro _ ⟨p,q,hq,rfl⟩
     exact⟨-p,q,hq,by rw[Subalgebra.coe_neg,map_neg,neg_div]⟩
    inv_mem':=by
     rintro _ ⟨p,q,hq,rfl⟩
     by_cases hp0:p=0
     · exact⟨0,1,one_ne_zero,by simp[hp0]⟩
     · exact⟨q,p,hp0,by rw[inv_div]⟩ }
 have hmemC:∀k:C,algebraMap C K k∈R:=fun k=>
  ⟨algebraMap C (A0 C) k,1,one_ne_zero,by rw[OneMemClass.coe_one,map_one,div_one,Subalgebra.coe_algebraMap,AlgHom.commutes]⟩
 let Ralg:Subalgebra C K:={ R.toSubring with algebraMap_mem':=hmemC }
 have hle:F0 π≤IntermediateField.mk Ralg (fun x hx=>R.inv_mem hx):=by
  refine IntermediateField.adjoin_le_iff.mpr ?_
  rintro _ (rfl | rfl)
  · exact⟨uA0,1,one_ne_zero,by
     change π.u=laurEmbed π (mon C 1 0)/laurEmbed π 1;rw[laurEmbed_mon,map_one];simp⟩
  · exact⟨vA0,1,one_ne_zero,by
     change π.v=laurEmbed π (mon C 0 1)/laurEmbed π 1;rw[laurEmbed_mon,map_one];simp⟩
 exact hle c.2
private def dualPhiExt{S:SmoothProjSurface C K}(π:P2Projection S)(E:S.Div)
  (lam:Module.Dual C (P2Coh.H2 (OSheaf π E))):Module.Dual (F0 π) K where
 toFun:=dualPhiExtFun π E lam
 map_add' z₁ z₂:=Subtype.ext (by
  obtain⟨a₁,x₁,ha₁,hx₁⟩:=dual_clear_M0 π E z₁
  obtain⟨a₂,x₂,ha₂,hx₂⟩:=dual_clear_M0 π E z₂
  have ha₁₂:a₁*a₂≠0:=mul_ne_zero ha₁ ha₂
  have hx₁₂:(a₂•x₁+a₁•x₂:OSh_M0 π E).1.val=laurEmbed π (a₁*a₂).1*(z₁+z₂):=by
   change laurEmbed π a₂.1*(x₁:OSh_M0 π E).1.val+laurEmbed π a₁.1*(x₂:OSh_M0 π E).1.val=_
   rw[hx₁,hx₂,Subalgebra.coe_mul,map_mul];ring
  change (dualPhiExtFun π E lam (z₁+z₂)).1=(dualPhiExtFun π E lam z₁).1+(dualPhiExtFun π E lam z₂).1
  rw[dualPhiExtFun_eq π E lam (z₁+z₂) (a₁*a₂) (a₂•x₁+a₁•x₂) ha₁₂ hx₁₂,
   dualPhiExtFun_eq π E lam z₁ a₁ x₁ ha₁ hx₁,dualPhiExtFun_eq π E lam z₂ a₂ x₂ ha₂ hx₂,
   dualPhiA0_add,dualPhiA0_smul_A0,dualPhiA0_smul_A0]
  have h1:laurEmbed π a₁.1≠0:=fun h=>ha₁ (Subtype.ext (laurEmbed_injective π (by simpa using h)))
  have h2:laurEmbed π a₂.1≠0:=fun h=>ha₂ (Subtype.ext (laurEmbed_injective π (by simpa using h)))
  change (laurEmbed π (a₂.1*(dualPhiA0 π E lam x₁).1+a₁.1*(dualPhiA0 π E lam x₂).1))/laurEmbed π (a₁.1*a₂.1)=_
  rw[map_add,map_mul,map_mul,map_mul];field_simp [h1,h2])
 map_smul' c z:=Subtype.ext (by
  obtain⟨p,q,hq0,hc_eq⟩:=F0_mem_frac_A0 π c
  obtain⟨a,x,ha0,hx⟩:=dual_clear_M0 π E z
  have hqa0:q*a≠0:=mul_ne_zero hq0 ha0
  have hqK:laurEmbed π q.1≠0:=fun h=>hq0 (Subtype.ext (laurEmbed_injective π (by simpa using h)))
  have haK:laurEmbed π a.1≠0:=fun h=>ha0 (Subtype.ext (laurEmbed_injective π (by simpa using h)))
  have hpx:(p•x:OSh_M0 π E).1.val=laurEmbed π (q*a).1*(c.1*z):=by
   change laurEmbed π p.1*(x:OSh_M0 π E).1.val=laurEmbed π (q.1*a.1)*(c.1*z)
   rw[hx,hc_eq,map_mul];field_simp [hqK]
  change (dualPhiExtFun π E lam (c.1*z)).1=c.1*(dualPhiExtFun π E lam z).1
  rw[dualPhiExtFun_eq π E lam (c.1*z) (q*a) (p•x) hqa0 hpx,
   dualPhiExtFun_eq π E lam z a x ha0 hx,dualPhiA0_smul_A0]
  change laurEmbed π (p.1*(dualPhiA0 π E lam x).1)/laurEmbed π (q.1*a.1) =
   c.1*(laurEmbed π (dualPhiA0 π E lam x).1/laurEmbed π a.1)
  rw[hc_eq,map_mul,map_mul];field_simp [haK,hqK])
private lemma dualPhiExt_P0{S:SmoothProjSurface C K}(π:P2Projection S)(E:S.Div)
  (lam:Module.Dual C (P2Coh.H2 (OSheaf π E)))(x:(OSheaf π E).M0):
  (dualPhiExt π E lam (x:OSh_M0 π E).1.val).1∈π.P 0:=by
 have h1:=dualPhiExtFun_eq π E lam (x:OSh_M0 π E).1.val 1 x one_ne_zero (by simp)
 change (dualPhiExtFun π E lam (x:OSh_M0 π E).1.val).1∈π.P 0
 rw[h1,OneMemClass.coe_one,map_one,div_one]
 exact laurEmbed_A0_le_P0 π (dualPhiA0 π E lam x).2
private lemma dualPhiExt_P1{S:SmoothProjSurface C K}(π:P2Projection S)(E:S.Div)
  (lam:Module.Dual C (P2Coh.H2 (OSheaf π E)))(x:(OSheaf π E).M1):
  (dualPhiExt π E lam (x:OSh_M1 π E).1.val).1∈π.P 1:=by
 obtain⟨k,y0,hy0⟩:=(OSheaf π E).loc0_01.surj ((OSheaf π E).r1_01 x)
 have ha0:(uA0 (C:=C))^k≠0:=pow_ne_zero k (fun h0=>by
  have:=congr_arg (fun f:A0 C=>f.1.coeff (1,0)) h0
  simp[uA0,mon] at this)
 have hy0_val:(y0:OSh_M0 π E).1.val=laurEmbed π ((uA0 (C:=C))^k).1*(x:OSh_M1 π E).1.val:=by
  have h:=congr_arg (fun z:OSh_M01 π E=>z.1.val) hy0
  change (y0:OSh_M0 π E).1.val=laurEmbed π ((mon C 1 0)^k)*(x:OSh_M1 π E).1.val at h
  rw[Subalgebra.coe_pow];exact h
 have hPhi_eq:(dualPhiExt π E lam (x:OSh_M1 π E).1.val).1 =
   laurEmbed π (mon C (-(k:ℤ)) 0*(dualPhiA0 π E lam y0).1):=by
  have h1:=dualPhiExtFun_eq π E lam (x:OSh_M1 π E).1.val ((uA0 (C:=C))^k) y0 ha0 hy0_val
  change (dualPhiExtFun π E lam _).1=_
  rw[h1,map_mul,laurEmbed_mon,zpow_neg,zpow_natCast,zpow_zero,mul_one]
  have huK:laurEmbed π ((uA0 (C:=C))^k).1=π.u^k:=by
   rw[Subalgebra.coe_pow,map_pow];change (laurEmbed π (mon C 1 0))^k=_
   rw[laurEmbed_mon,zpow_one,zpow_zero,mul_one]
  rw[huK,div_eq_inv_mul]
 rw[hPhi_eq]
 refine laurEmbed_A1_le_P1 π fun p hp=> ?_
 have h1:=Finsupp.mem_support_iff.mp hp
 rw[mul_mon_coeff,dualPhiA0_coeff] at h1
 split_ifs at h1 with hpos
 · have hp2:0≤p.2:=by omega
   have hsum:p.1+p.2≤0:=by
    by_contra hgt;push Not at hgt
    have hto:dualTo012 π E y0=mon C (k:ℤ) 0•(OSheaf π E).r12_012 ((OSheaf π E).r1_12 x):=
     Subtype.ext (KOver.ext (by
      change (y0:OSh_M0 π E).1.val=laurEmbed π (mon C (k:ℤ) 0)*(x:OSh_M1 π E).1.val
      rw[hy0_val,Subalgebra.coe_pow,map_pow,laurEmbed_mon,zpow_natCast,zpow_zero,mul_one]
      change (laurEmbed π (mon C 1 0))^k*_=_
      rw[laurEmbed_mon,zpow_one,zpow_zero,mul_one]))
    have hm12:mon C (-1-p.1) (-1-p.2)∈A12 C:=fun q hq=>by
     have:=Finset.mem_singleton.mp (Finsupp.support_single_subset hq);rw[this];dsimp;omega
    have hEq:mon C (-1-(p.1-(-(k:ℤ)))) (-1-(p.2-0))•dualTo012 π E y0 =
      (OSheaf π E).r12_012 ((⟨mon C (-1-p.1) (-1-p.2),hm12⟩:A12 C)•(OSheaf π E).r1_12 x):=by
     rw[hto,smul_smul,mon_mul,(OSheaf π E).loc12_012.map_smul]
     congr 1;change mon C _ _=mon C (-1-p.1) (-1-p.2);congr 1<;>omega
    rw[hEq] at h1
    exact h1 (dualLamTilde_M12 π E lam _)
   exact⟨hsum,hp2⟩
 · exact absurd rfl h1
private lemma dualPhiExt_P2{S:SmoothProjSurface C K}(π:P2Projection S)(E:S.Div)
  (lam:Module.Dual C (P2Coh.H2 (OSheaf π E)))(x:(OSheaf π E).M2):
  (dualPhiExt π E lam (x:OSh_M2 π E).1.val).1∈π.P 2:=by
 obtain⟨k,y0,hy0⟩:=(OSheaf π E).loc0_02.surj ((OSheaf π E).r2_02 x)
 have ha0:(vA0 (C:=C))^k≠0:=pow_ne_zero k (fun h0=>by
  have:=congr_arg (fun f:A0 C=>f.1.coeff (0,1)) h0
  simp[vA0,mon] at this)
 have hy0_val:(y0:OSh_M0 π E).1.val=laurEmbed π ((vA0 (C:=C))^k).1*(x:OSh_M2 π E).1.val:=by
  have h:=congr_arg (fun z:OSh_M02 π E=>z.1.val) hy0
  change (y0:OSh_M0 π E).1.val=laurEmbed π ((mon C 0 1)^k)*(x:OSh_M2 π E).1.val at h
  rw[Subalgebra.coe_pow];exact h
 have hPhi_eq:(dualPhiExt π E lam (x:OSh_M2 π E).1.val).1 =
   laurEmbed π (mon C 0 (-(k:ℤ))*(dualPhiA0 π E lam y0).1):=by
  have h1:=dualPhiExtFun_eq π E lam (x:OSh_M2 π E).1.val ((vA0 (C:=C))^k) y0 ha0 hy0_val
  change (dualPhiExtFun π E lam _).1=_
  rw[h1,map_mul,laurEmbed_mon,zpow_neg,zpow_natCast,zpow_zero,one_mul]
  have hvK:laurEmbed π ((vA0 (C:=C))^k).1=π.v^k:=by
   rw[Subalgebra.coe_pow,map_pow];change (laurEmbed π (mon C 0 1))^k=_
   rw[laurEmbed_mon,zpow_zero,zpow_one,one_mul]
  rw[hvK,div_eq_inv_mul]
 rw[hPhi_eq]
 refine laurEmbed_A2_le_P2 π fun p hp=> ?_
 have h1:=Finsupp.mem_support_iff.mp hp
 rw[mul_mon_coeff,dualPhiA0_coeff] at h1
 split_ifs at h1 with hpos
 · have hp1:0≤p.1:=by omega
   have hsum:p.1+p.2≤0:=by
    by_contra hgt;push Not at hgt
    have hto:dualTo012 π E y0=mon C 0 (k:ℤ)•(OSheaf π E).r12_012 ((OSheaf π E).r2_12 x):=
     Subtype.ext (KOver.ext (by
      change (y0:OSh_M0 π E).1.val=laurEmbed π (mon C 0 (k:ℤ))*(x:OSh_M2 π E).1.val
      rw[hy0_val,Subalgebra.coe_pow,map_pow,laurEmbed_mon,zpow_natCast,zpow_zero,one_mul]
      change (laurEmbed π (mon C 0 1))^k*_=_
      rw[laurEmbed_mon,zpow_zero,zpow_one,one_mul]))
    have hm12:mon C (-1-p.1) (-1-p.2)∈A12 C:=fun q hq=>by
     have:=Finset.mem_singleton.mp (Finsupp.support_single_subset hq);rw[this];dsimp;omega
    have hEq:mon C (-1-(p.1-0)) (-1-(p.2-(-(k:ℤ))))•dualTo012 π E y0 =
      (OSheaf π E).r12_012 ((⟨mon C (-1-p.1) (-1-p.2),hm12⟩:A12 C)•(OSheaf π E).r2_12 x):=by
     rw[hto,smul_smul,mon_mul,(OSheaf π E).loc12_012.map_smul]
     congr 1;change mon C _ _=mon C (-1-p.1) (-1-p.2);congr 1<;>omega
    rw[hEq] at h1
    exact h1 (dualLamTilde_M12 π E lam _)
   exact⟨hsum,hp1⟩
 · exact absurd rfl h1
theorem exists_dual_bound_H2{S: SmoothProjSurface C K}(π: P2Projection S):
    ∃M: S.Div, ∀E: S.Div,
      Module.finrank C (P2Coh.H2 (OSheaf π E))≤ Module.finrank C (divSpace S (M - E)):= by
  classical
  let DB:= mkDualBasisData π
  refine⟨DB.M, fun E=> ?_⟩
  have: FiniteDimensional C (P2Coh.H2 (OSheaf π E)):= P2CechCore7000.finiteDimensional_H2 (OSheaf π E)
  have: FiniteDimensional C (divSpace S (DB.M - E)):= finiteDimensional_divSpace π (DB.M - E)
  let wOf (lam: Module.Dual C (P2Coh.H2 (OSheaf π E))): K:= DB.pairEquiv.symm (dualPhiExt π E lam)
  have hw_pair:∀lam (z: K), DB.τ (wOf lam * z)= dualPhiExt π E lam z:= fun lam z=>by
    rw[←DB.pairEquiv_apply]
    exact LinearMap.congr_fun (DB.pairEquiv.apply_symm_apply (dualPhiExt π E lam)) z
  have hw_mem:∀lam, wOf lam∈ divSpace S (DB.M - E):= fun lam=>by
    by_cases hw0: wOf lam= 0
    · exact Or.inl hw0
    · right;intro D
      obtain⟨a, ha⟩:= π.cover_primeDiv D
      obtain⟨x, hx0, hx_ordD, hx_all⟩:= exists_chart_section_exact_ord π a E D ha
      have hexp: wOf lam * x= ∑t: Fin DB.r, (dualPhiExt π E lam (DB.eBasis a t * x)).1 * DB.eStar a t:= by
        conv_lhs=>rw[DB.heStar_exp a (wOf lam * x)]
        refine Finset.sum_congr rfl fun t _=> ?_
        rw[show(wOf lam * x) * DB.eBasis a t= wOf lam * (DB.eBasis a t * x) by ring, hw_pair]
      have hterm_mem:∀t: Fin DB.r, (dualPhiExt π E lam (DB.eBasis a t * x)).1∈ D.1:= fun t=>by
        have het_x:∀D': S.toProjModel.PrimeDiv, π.B a≤ D'.1 →
            DB.eBasis a t * x= 0∨ -E D'≤ S.ordVal D' (DB.eBasis a t * x):= fun D' hD'=>by
          by_cases h0: DB.eBasis a t * x= 0
          · exact Or.inl h0
          · right
            have he0: DB.eBasis a t≠ 0:= left_ne_zero_of_mul h0
            rw[ordVal_mul S D' he0 hx0]
            have h1: 0≤ S.ordVal D' (DB.eBasis a t):= (ordVal_nonneg_iff S D' he0).mpr (hD' (DB.he_mem_B a t))
            have h2:= hx_all D' hD';omega
        have hP: (dualPhiExt π E lam (DB.eBasis a t * x)).1∈ π.P a:= by
          fin_cases a
          · exact dualPhiExt_P0 π E lam ⟨⟨DB.eBasis 0 t * x⟩, by
              by_cases h0: DB.eBasis 0 t * x= 0; · exact Or.inl h0
              · right;intro D' hD';exact(het_x D' hD').resolve_left h0⟩
          · exact dualPhiExt_P1 π E lam ⟨⟨DB.eBasis 1 t * x⟩, by
              by_cases h0: DB.eBasis 1 t * x= 0; · exact Or.inl h0
              · right;intro D' hD';exact(het_x D' hD').resolve_left h0⟩
          · exact dualPhiExt_P2 π E lam ⟨⟨DB.eBasis 2 t * x⟩, by
              by_cases h0: DB.eBasis 2 t * x= 0; · exact Or.inl h0
              · right;intro D' hD';exact(het_x D' hD').resolve_left h0⟩
        exact ha (π.P_le_B a hP)
      have hsum_ord:∀(T: Finset (Fin DB.r)) (f: Fin DB.r→ K),
          (∀t∈ T, f t= 0∨ -DB.M D≤ S.ordVal D (f t)) →
          (∑t∈ T, f t)= 0∨ -DB.M D≤ S.ordVal D (∑t∈ T, f t):= fun T f hf=>by
        induction T using Finset.induction_on with
        | empty=>left;simp
        | insert t T ht ih=>
          rw[Finset.sum_insert ht]
          have h1:= hf t (Finset.mem_insert_self t T)
          have h2:= ih fun t' ht'=>hf t' (Finset.mem_insert_of_mem ht')
          by_cases hsum0: f t + ∑t'∈ T, f t'= 0
          · exact Or.inl hsum0
          · right
            rcases h1 with h10 | h1ge
            · rw[h10, zero_add];exact h2.resolve_left (by simpa[h10] using hsum0)
            · rcases h2 with h20 | h2ge
              · rw[h20, add_zero];exact h1ge
              · by_cases hft0: f t= 0
                · rw[hft0, zero_add];exact h2ge
                · by_cases hT0: ∑t'∈ T, f t'= 0
                  · rw[hT0, add_zero];exact h1ge
                  · exact le_trans (le_min h1ge h2ge) (ordVal_add_ge_min S D hft0 hT0 hsum0)
      have hwx_ord: -DB.M D≤ S.ordVal D (wOf lam * x):= by
        have h:= hsum_ord Finset.univ (fun t=>(dualPhiExt π E lam (DB.eBasis a t * x)).1 * DB.eStar a t) fun t _=>by
          by_cases h0: (dualPhiExt π E lam (DB.eBasis a t * x)).1 * DB.eStar a t= 0
          · exact Or.inl h0
          · right
            have h1: (dualPhiExt π E lam (DB.eBasis a t * x)).1≠ 0:= left_ne_zero_of_mul h0
            have h2: DB.eStar a t≠ 0:= right_ne_zero_of_mul h0
            rw[ordVal_mul S D h1 h2]
            have ho1: 0≤ S.ordVal D (dualPhiExt π E lam (DB.eBasis a t * x)).1:=
              (ordVal_nonneg_iff S D h1).mpr (hterm_mem t)
            have ho2:= DB.hM_bound a t D h2;omega
        rw[←hexp] at h
        exact h.resolve_left (mul_ne_zero hw0 hx0)
      have hwx_split: S.ordVal D (wOf lam * x)= S.ordVal D (wOf lam) - E D:= by
        rw[ordVal_mul S D hw0 hx0, hx_ordD];ring
      rw[Finsupp.sub_apply];omega
  let embedDual: Module.Dual C (P2Coh.H2 (OSheaf π E)) →ₗ[C] divSpace S (DB.M - E):=
    { toFun:= fun lam=>⟨wOf lam, hw_mem lam⟩
      map_add':= fun l₁ l₂=>Subtype.ext (by
        apply DB.pairEquiv.injective;apply LinearMap.ext;intro z
        rw[DB.pairEquiv_apply, DB.pairEquiv_apply]
        change DB.τ (wOf (l₁ + l₂) * z)= DB.τ ((wOf l₁ + wOf l₂) * z)
        rw[add_mul, map_add, hw_pair, hw_pair, hw_pair]
        apply Subtype.ext
        obtain⟨a, x, ha0, hx⟩:= dual_clear_M0 π E z
        change (dualPhiExtFun π E (l₁ + l₂) z).1= (dualPhiExtFun π E l₁ z).1 + (dualPhiExtFun π E l₂ z).1
        rw[dualPhiExtFun_eq π E (l₁ + l₂) z a x ha0 hx, dualPhiExtFun_eq π E l₁ z a x ha0 hx,
          dualPhiExtFun_eq π E l₂ z a x ha0 hx, ←add_div]
        congr 1;rw[←map_add];congr 1
        apply AddMonoidAlgebra.ext;apply Finsupp.ext;intro p
        change (dualPhiA0 π E (l₁ + l₂) x).1.coeff p= (dualPhiA0 π E l₁ x).1.coeff p + (dualPhiA0 π E l₂ x).1.coeff p
        rw[dualPhiA0_coeff, dualPhiA0_coeff, dualPhiA0_coeff]
        split_ifs
        · rfl
        · rw[add_zero])
      map_smul':= fun c lam=>Subtype.ext (by
        apply DB.pairEquiv.injective;apply LinearMap.ext;intro z
        rw[DB.pairEquiv_apply, DB.pairEquiv_apply]
        simp only[RingHom.id_apply, Submodule.coe_smul, Algebra.smul_def]
        have hsm: (algebraMap C K c * wOf lam) * z= algebraMap C (F0 π) c • (wOf lam * z):= by
          change (algebraMap C K c * wOf lam) * z= algebraMap C K c * (wOf lam * z);ring
        rw[hsm, map_smul, hw_pair, hw_pair]
        apply Subtype.ext
        obtain⟨a, x, ha0, hx⟩:= dual_clear_M0 π E z
        change (dualPhiExtFun π E (c • lam) z).1= algebraMap C K c * (dualPhiExtFun π E lam z).1
        rw[dualPhiExtFun_eq π E (c • lam) z a x ha0 hx, dualPhiExtFun_eq π E lam z a x ha0 hx, ←mul_div_assoc]
        congr 1
        rw[←AlgHom.commutes (laurEmbed π) c, ←map_mul];congr 1
        apply AddMonoidAlgebra.ext;apply Finsupp.ext;intro p
        change (dualPhiA0 π E (c • lam) x).1.coeff p= (algebraMap C (Laur2 C) c * (dualPhiA0 π E lam x).1).coeff p
        rw[←Algebra.smul_def, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul,
          dualPhiA0_coeff, dualPhiA0_coeff]
        split_ifs
        · rfl
        · rw[mul_zero]) }
  have hembed_inj: Function.Injective embedDual:= by
    rw[injective_iff_map_eq_zero]
    intro lam hlam
    have hw0: wOf lam= 0:= congr_arg Subtype.val hlam
    have hPhi0:∀x: (OSheaf π E).M0, dualPhiA0 π E lam x= 0:= fun x=>by
      have h1: (dualPhiExt π E lam (x: OSh_M0 π E).1.val).1= 0:= by
        rw[←hw_pair, hw0, zero_mul, map_zero];rfl
      have h2:= dualPhiExtFun_eq π E lam (x: OSh_M0 π E).1.val 1 x one_ne_zero (by simp)
      rw[OneMemClass.coe_one, map_one, div_one] at h2
      have h3: laurEmbed π (dualPhiA0 π E lam x).1= 0:= h2.symm.trans h1
      exact Subtype.ext (laurEmbed_injective π (by simpa using h3))
    apply LinearMap.ext;intro q
    obtain⟨y, rfl⟩:= Submodule.Quotient.mk_surjective _ q
    change dualLamTilde π E lam y= 0
    obtain⟨n1, y01, hy01⟩:= (OSheaf π E).loc01_012.surj y
    obtain⟨n2, x0, hx0⟩:= (OSheaf π E).loc0_01.surj y01
    let N:= max (n1 + 1) (n2 + 1)
    let x: (OSheaf π E).M0:= ((uA0 (C:= C)) ^ (N - n2) * (vA0 (C:= C)) ^ (N - n1)) • x0
    have hy_eq: y= mon C (-(N: ℤ)) (-(N: ℤ)) • dualTo012 π E x:= by
      apply Subtype.ext;apply KOver.ext
      have h1: (y01: OSh_M01 π E).1.val= π.v ^ n1 * (y: sectSubmodTop π E).1.val:= by
        have h:= congr_arg (fun z: sectSubmodTop π E=>z.1.val) hy01
        change (y01: OSh_M01 π E).1.val= laurEmbed π ((mon C 0 1) ^ n1) * _ at h
        rw[map_pow, laurEmbed_mon, zpow_zero, zpow_one, one_mul] at h;exact h
      have h2: (x0: OSh_M0 π E).1.val= π.u ^ n2 * (y01: OSh_M01 π E).1.val:= by
        have h:= congr_arg (fun z: OSh_M01 π E=>z.1.val) hx0
        change (x0: OSh_M0 π E).1.val= laurEmbed π ((mon C 1 0) ^ n2) * _ at h
        rw[map_pow, laurEmbed_mon, zpow_one, zpow_zero, mul_one] at h;exact h
      change (y: sectSubmodTop π E).1.val =
        laurEmbed π (mon C (-(N: ℤ)) (-(N: ℤ))) *
        (laurEmbed π ((mon C 1 0) ^ (N - n2) * (mon C 0 1) ^ (N - n1)) * (x0: OSh_M0 π E).1.val)
      rw[h2, h1, map_mul, map_pow, map_pow, laurEmbed_mon, laurEmbed_mon, laurEmbed_mon,
        zpow_one, zpow_zero, mul_one, zpow_zero, zpow_one, one_mul, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
      have hN1: (N - n1) + n1= N:= Nat.sub_add_cancel (le_trans (Nat.le_succ n1) (le_max_left _ _))
      have hN2: (N - n2) + n2= N:= Nat.sub_add_cancel (le_trans (Nat.le_succ n2) (le_max_right _ _))
      calc (y: sectSubmodTop π E).1.val
          = ((π.u ^ N)⁻¹ * (π.v ^ N)⁻¹) * (π.u ^ N * π.v ^ N * (y: sectSubmodTop π E).1.val):= by
            have huN: π.u ^ N≠ 0:= pow_ne_zero N π.u_ne0
            have hvN: π.v ^ N≠ 0:= pow_ne_zero N π.v_ne0
            field_simp [huN, hvN]
        _= (π.u ^ N)⁻¹ * (π.v ^ N)⁻¹ * ((π.u ^ (N - n2) * π.v ^ (N - n1)) * (π.u ^ n2 * (π.v ^ n1 * (y: sectSubmodTop π E).1.val))):= by
            have hu: π.u ^ N= π.u ^ (N - n2) * π.u ^ n2:= by rw[←pow_add, hN2]
            have hv: π.v ^ N= π.v ^ (N - n1) * π.v ^ n1:= by rw[←pow_add, hN1]
            rw[hu, hv];ring
    have hcoeff:= congr_arg (fun f: A0 C=>f.1.coeff ((N - 1: ℕ), (N - 1: ℕ))) (hPhi0 x)
    rw[dualPhiA0_coeff] at hcoeff;simp only[Nat.cast_nonneg, and_self, ↓reduceIte] at hcoeff
    have hN_pos: 1≤ N:= le_trans (Nat.succ_le_succ (Nat.zero_le n1)) (le_max_left _ _)
    have hsub1: -1 - ((N - 1: ℕ): ℤ)= -(N: ℤ):= by omega
    rw[hsub1, ←hy_eq] at hcoeff
    exact hcoeff
  rw[←Subspace.dual_finrank_eq (K:= C) (V:= P2Coh.H2 (OSheaf π E))]
  exact LinearMap.finrank_le_finrank_of_injective hembed_inj
end LaurentDuality
end
end P2CechSerre7000
