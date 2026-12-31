import ProximityPrize.SubmissionLower.LegacyPart030
import ProximityPrize.Benchmark.TargetLower
import ArkLib.Data.CodingTheory.ListDecodability.AgreementRadius
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.TotallySplit
import Mathlib.Algebra.Azumaya.Basic
import Mathlib.Algebra.GCDMonoid.FinsetLemmas
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Data.NNRat.Floor
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.Algebra.AffineMonoid.UniqueSums
import Mathlib.RingTheory.GradedAlgebra.Radical
import Mathlib.RingTheory.Polynomial.UniversalFactorizationRing
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.Regular.Flat
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.GroupWithZero.Submonoid.CancelMulZero
import Mathlib.Algebra.Module.LocalizedModule.Exact
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.Data.ENat.BigOperators
import Mathlib.GroupTheory.CosetCover
import Mathlib.RingTheory.OrderOfVanishing.Basic
import Mathlib.RingTheory.RingHom.Surjective
import Mathlib.RingTheory.Valuation.AlgebraInstances
import Mathlib.RingTheory.Valuation.Discrete.RankOne
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.LinearAlgebra.FreeModule.Norm
import Mathlib.NumberTheory.RatFunc.Ostrowski
import Mathlib.RingTheory.Artinian.Algebra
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
section Merged_Fast014
set_option autoImplicit true
section
set_option backward.isDefEq.respectTransparency false
section
namespace FrobeniusLocator.Principal
noncomputable section
open Polynomial Finset CoreDefinitions Code LinearCode
open scoped BigOperators
local instance decidableBadSlope (P:Prop):Decidable P:=Classical.propDecidable P
variable{F ι:Type} [Field F][Fintype ι][DecidableEq ι]
def BadSlope(x:ι→F)(u v:ι→F)(k A:ℕ)(γ:F):Prop:=
 ∃S:Finset ι,A≤S.card ∧
  ExtendsOn x (fun i=>u i+γ*v i) k S ∧
  ¬ (ExtendsOn x u k S∧ExtendsOn x v k S)
end
end FrobeniusLocator.Principal
end
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
namespace FrobeniusLocator.Strata
noncomputable section
open Polynomial Finset
open scoped BigOperators
variable{F ι:Type} [Field F][Fintype ι][DecidableEq ι]
theorem eval_coefficient_map(σ:F →+* F)(P:(Polynomial F))(a:F)
  (ha:σ a=a):(P.map σ).eval a=σ (P.eval a):=by
 simpa only[ha] using (Polynomial.eval_map_apply σ a (p:=P))
end
end FrobeniusLocator.Strata
end
section
set_option maxHeartbeats 1000000
namespace FrobeniusLocator.Strata
noncomputable section
open Polynomial Finset Matrix
open scoped BigOperators
variable{F ι:Type} [Field F][DecidableEq F][Fintype ι][DecidableEq ι]
theorem root_nodes_card_le(x:ι→F)(hx:Function.Injective x)(P:(Polynomial F))(hP:P≠0)
  (S:Finset ι)(hS:∀i∈S,P.eval (x i)=0):S.card≤P.natDegree:=by
 have h:(S.image x).card≤P.natDegree:=Polynomial.card_le_degree_of_subset_roots
  (fun a ha=>(Polynomial.mem_roots hP).mpr (by
   obtain⟨i,hi,rfl⟩:=Finset.mem_image.mp ha
   exact hS i hi))
 simpa only[Finset.card_image_of_injective S hx] using h
end
end FrobeniusLocator.Strata
end
section
namespace FrobeniusLocator.Principal
noncomputable section
open Polynomial Finset CoreDefinitions Code LinearCode
open scoped BigOperators
variable{F ι:Type} [Field F][Fintype F][Fintype ι][DecidableEq ι]
theorem projected_mem_iff_extendsOn(x:ι ↪ F)(w:ι→F)
  (k:ℕ)[NeZero k](T:Finset ι):
  projectedWord w T∈projectedCodeSubmod (ReedSolomon.code x k) T↔
   ExtendsOn x w k T:=by
 classical
 rw[LinearCode.mem_projectedCodeSubmod_iff]
 constructor
 · rintro ⟨c,hc,hproj⟩
   obtain⟨P,hP,heval⟩:=ReedSolomon.mem_code_iff_eval_of_ne_zero.mp hc
   refine⟨P,Polynomial.degree_le_natDegree.trans_lt (by exact_mod_cast hP),?_⟩
   intro i hi
   have h:=congrFun hproj ⟨i,hi⟩
   change w i=c i at h
   exact(heval i).trans h.symm
 · rintro ⟨P,hP,hPv⟩
   have hPn:P.natDegree<k:=by
    by_cases h0:P=0
    · simpa[h0] using NeZero.pos k
    · exact(Polynomial.natDegree_lt_iff_degree_lt h0).mpr hP
   refine⟨fun i=>P.eval (x i), ?_, ?_⟩
   · exact ReedSolomon.mem_code_iff_eval_of_ne_zero.mpr ⟨P,hPn,fun _=>rfl⟩
   · funext i
     exact(hPv i.val i.property).symm
theorem isMCA_implies_badSlope(x:ι ↪ F)(U:Fin 2→ι→F)
  (k A:ℕ)[NeZero k](δ:ℝ)
  (hthreshold:∀T:Finset ι,
   (Fintype.card ι:ℝ)*(1-δ)≤T.card→ A≤T.card)
  (γ:F)(hmca:IsMCA (AffineLineGenerator F) (ReedSolomon.code x k) γ U δ):
  BadSlope x (U 0) (U 1) k A γ:=by
 classical
 obtain⟨T,hT,hcomb,j,hj⟩:=hmca
 refine⟨T,hthreshold T hT,?_,?_⟩
 · apply(projected_mem_iff_extendsOn x _ k T).mp
   simpa[AffineLineGenerator,Fin.sum_univ_two,smul_eq_mul,mul_comm] using hcomb
 · intro h
   fin_cases j
   · exact hj ((projected_mem_iff_extendsOn x _ k T).mpr h.1)
   · exact hj ((projected_mem_iff_extendsOn x _ k T).mpr h.2)
end
end FrobeniusLocator.Principal
end
end
section
namespace Sol1.C64
open Polynomial Code LinearCode CoreDefinitions
open ProximityPrize.Benchmark
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 0
abbrev K:=IRSProfile.Field
abbrev I:=IRSProfile.Index
abbrev NativePair:=Fin 2→I→Fin IRSProfile.interleaving→K
local instance:DecidableEq K:=Classical.decEq K
theorem native_field_card:Fintype.card K=(2130706433:ℕ)^6:=by
 rw[KoalaBear.card_ext6]
 rfl
theorem native_code_eq:IRSProfile.code =
  ((ReedSolomon.code IRSProfile.domain 131072)^⋈(Fin IRSProfile.interleaving)):=by
 unfold IRSProfile.code ReedSolomon.Interleaved.irsCode
 rfl
end
end Sol1.C64
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
set_option linter.constructorNameAsVariable false
namespace FrobeniusLocator.Native
noncomputable section
open Polynomial Finset Matrix CoreDefinitions Code
open ProximityPrize.Benchmark
open scoped BigOperators
abbrev K:=IRSProfile.Field
abbrev I:=IRSProfile.Index
abbrev p:ℕ:=2130706433
local instance decidableNativeFullRank (P:Prop):Decidable P:=Classical.propDecidable P
instance nativeCharP:CharP K p:=
 charP_of_injective_algebraMap
  (R:=KoalaBear.Field) (A:=K) (algebraMap KoalaBear.Field K).injective p
theorem native_domain_fixed(i:I):IRSProfile.domain i^p=IRSProfile.domain i:=by
 change (CompPoly.Extension.Ext.ofBaseRingHom KoalaBear.ext6Params
  (IRSProfile.baseNttDomain.node i))^p =
  CompPoly.Extension.Ext.ofBaseRingHom KoalaBear.ext6Params (IRSProfile.baseNttDomain.node i)
 rw[←map_pow]
 exact congrArg (CompPoly.Extension.Ext.ofBaseRingHom KoalaBear.ext6Params)
  (ZMod.pow_card (IRSProfile.baseNttDomain.node i))
end
end FrobeniusLocator.Native
end
end Merged_Fast014
section Merged_Fast015
set_option autoImplicit true
namespace Sol1.OneCount
noncomputable section
open Polynomial Code LinearCode CoreDefinitions
open ProximityPrize.Benchmark
open Sol1.FiniteRowProjection
section
abbrev K:=IRSProfile.Field
abbrev I:=IRSProfile.Index
abbrev scalarCode:ModuleCode I K K:=ReedSolomon.code IRSProfile.domain 131072
local instance:DecidableEq K:=Classical.decEq K
end
section
abbrev A16:=Fin 2→Fin IRSProfile.interleaving→K
abbrev R16:=Fin 2×Fin 8
def squaredCode:ModuleCode I K A16:=IRSProfile.code ^⋈ (Fin 2)
local instance:DecidableEq K:=Classical.decEq K
local instance:DecidableEq A16:=Classical.decEq A16
def flatten(f:I→ A16):I→R16→K:=fun i r↦f i r.1 r.2
theorem flatten_injective:Function.Injective flatten:=by
 intro f g h
 funext i j r
 exact congrFun (congrFun h i) (j,r)
theorem flatten_agreement_le(f w:I→ A16):
  agreementCard f w≤agreementCard (flatten f) (flatten w):=by
 apply agreementCard_mono f w (flatten f) (flatten w)
 intro i he
 funext r
 exact congrFun (congrFun he r.1) r.2
theorem flatten_rows_mem(f:I→ A16)(hf:f∈squaredCode):
  ∀r:R16,(fun i↦flatten f i r)∈scalarCode:=by
 change ∀j:Fin 2, ∀r:Fin 8,(fun i↦f i j r)∈scalarCode at hf
 intro r
 exact hf r.1 r.2
end
end
end Sol1.OneCount
end Merged_Fast015
end
end
section
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit true
section
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
namespace K1
noncomputable section
open Polynomial Matrix CoreDefinitions Code
open FrobeniusLocator
open ProximityPrize.Benchmark
open scoped BigOperators
abbrev K:=Native.K
abbrev I:=Native.I
abbrev node:=IRSProfile.domain
abbrev p:=Native.p
def twist:K →+* K:=frobenius K p
end
end K1
end
section
namespace K1_13
noncomputable section
open Polynomial K1
open scoped BigOperators
abbrev Geom:=AlgebraicClosure K
abbrev embed:=algebraMap K Geom
abbrev extend(S:(Polynomial K)):=S.map embed
abbrev Row(n:ℕ):=MvPolynomial (Fin n) (Polynomial Geom)
def jet(S:(Polynomial Geom)){n:ℕ}(i:Fin n):(Polynomial Geom):=hasseDeriv i.val S
def atJet{n:ℕ}(P:Row n)(S:(Polynomial Geom)):(Polynomial Geom):=
 MvPolynomial.eval (jet S) P
def shiftJet{n:ℕ}(P:Row n)(S:(Polynomial Geom)):Row n:=
 MvPolynomial.eval₂ MvPolynomial.C (fun i=>MvPolynomial.X i+MvPolynomial.C (jet S i)) P
def OrderAt{n:ℕ}(P:Row n)(S:(Polynomial Geom))(d:ℕ):Prop:=
 ∀m∈(shiftJet P S).support,d≤ m.sum (fun _ a=>a)
end
end K1_13
end
end

section
section Merged_PortFoundation
set_option autoImplicit true
section
namespace CJ0
noncomputable section
open Polynomial PolynomialDifferential ReedSolomon.HiddenDerivative
open scoped BigOperators
abbrev K:=FrobeniusLocator.Native.K
abbrev Node:=FrobeniusLocator.Native.I
abbrev node:=ProximityPrize.Benchmark.IRSProfile.domain
abbrev k:ℕ:=131072
abbrev close(A:ℕ) (w:Node→K):=ReedSolomon.closePolynomialSet node w k A
def ScalarList(A cap:ℕ):Prop:=
 ∀w:Node→K,(close A w).Finite∧(close A w).ncard≤cap
end
end CJ0
end
section
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
namespace P0
noncomputable section
open Polynomial Matrix CoreDefinitions Code
open FrobeniusLocator
open ProximityPrize.Benchmark
open scoped BigOperators NNReal
abbrev K:=Native.K
abbrev I:=Native.I
abbrev Words:=Fin 2→I→K
abbrev node:=IRSProfile.domain
abbrev p:=Native.p
abbrev k:ℕ:=131072
def twist:K →+* K:=frobenius K p
def amplitudeDegree(a₀ a₁:(Polynomial K)):ℕ:=max a₀.natDegree a₁.natDegree
end
end P0
end
end Merged_PortFoundation
end
end
section
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
section Merged_Pack_K1_13_6_1_4Geometry
set_option autoImplicit true
section
namespace K1_13_6
noncomputable section
open Polynomial K1 K1_13
open scoped BigOperators
abbrev GenericField:=FractionRing (Polynomial Geom)
abbrev GeoField:=AlgebraicClosure GenericField
end
end K1_13_6
end
end Merged_Pack_K1_13_6_1_4Geometry
section Merged_Fast023
set_option autoImplicit true
namespace K1_14
noncomputable section
open K1 Polynomial
section
open scoped BigOperators
abbrev L:=AlgebraicClosure K
abbrev FX:=FractionRing (Polynomial L)
abbrev Seeds:=MvPolynomial (Fin 2) FX
abbrev Equation:=Polynomial Seeds
def liftPoly(g:(Polynomial K)):(Polynomial L):=g.map (algebraMap K L)
def atX(g:(Polynomial K)):FX:=algebraMap (Polynomial L) FX (liftPoly g)
def seedEmbedding:K →+* FX:=
 (algebraMap (Polynomial L) FX).comp ((Polynomial.C:L →+* (Polynomial L)).comp (algebraMap K L))
def graphEval(z:K):Seeds →+* FX:=
 MvPolynomial.eval ![seedEmbedding z,(seedEmbedding z)^p]
def atMark(f:Equation)(z:K)(S:(Polynomial K)):FX:=
 f.eval₂ (graphEval z) (atX S)
abbrev Jet:=Polynomial Equation
structure Shape where
 m:ℕ
 B:ℕ
 J:ℕ
 U:ℕ
 deriving DecidableEq
def SeedBound(f:Equation)(b:ℕ):Prop:=
 ∀i,(f.coeff i).totalDegree≤b
def triangle(U:ℕ):ℕ:=(U+1)*(U+2)/2
def slots(U spent:ℕ):ℕ:=
 if spent≤U then triangle (U-spent) else 0
abbrev Banks:=Shape→ℕ→ Submodule FX Jet
def shapeSum(s:Shape)(g:ℕ→ℕ→ℕ):ℕ:=
 ∑q∈Finset.range (s.B+1), ∑j∈Finset.range (min q s.J+1),g q j
def jetAt(P:Jet)(z:K)(S:(Polynomial K)):FX:=
 P.eval₂ (eval₂RingHom (graphEval z) (atX S)) (atX S.derivative)
def translateSeed(i:Fin 2):Seeds →+* Polynomial Seeds:=
 MvPolynomial.eval₂Hom (C.comp MvPolynomial.C)
  (fun j=>C (MvPolynomial.X j:Seeds)+if j=i then Polynomial.X (R:=Seeds) else 0)
def seedHasse(i:Fin 2)(r:ℕ)(P:Jet):Jet:=
 P.sum fun j g=>monomial j (g.sum fun k c=>monomial k ((translateSeed i c).coeff r))
end
section
theorem trim(P:(Polynomial L))(h:ℕ)(hh:h≤P.natDegree):
  ∃H:(Polynomial L),H.Monic∧H.natDegree=h∧H∣P:=by
 classical
 have hc:0<(P.roots.powersetCard h).card:=by
  rw[Multiset.card_powersetCard,IsAlgClosed.card_roots_eq_natDegree]
  exact Nat.choose_pos hh
 obtain⟨s,hs⟩:=Multiset.card_pos_iff_exists_mem.mp hc
 obtain⟨hle,hsize⟩:=Multiset.mem_powersetCard.mp hs
 exact⟨_,monic_multisetProd_X_sub_C s,(natDegree_multiset_prod_X_sub_C_eq_card s).trans hsize,
  (Multiset.prod_dvd_prod_of_le (Multiset.map_le_map hle)).trans P.prod_multiset_X_sub_C_dvd⟩
theorem twist_lift(P:(Polynomial K)):
  liftPoly (P.map twist)=(liftPoly P).map (frobenius L p):=by
 simp only[liftPoly,Polynomial.map_map,twist,RingHom.frobenius_comm]
end
end
end K1_14
end Merged_Fast023
section Merged_Fast029
set_option autoImplicit true
section
namespace K1_14_2
noncomputable section
open K1 K1_14 Polynomial
open scoped BigOperators
def UsesSeed(G:Jet):Prop:=
 ∃j i,0<((G.coeff j).coeff i).totalDegree
abbrev ODE:=Polynomial (Polynomial FX)
def fixedAt(G:ODE)(S:(Polynomial K)):FX:=
 G.eval₂ (evalRingHom (atX S)) (atX S.derivative)
abbrev Ambient:=MvPolynomial (Fin 4) FX
abbrev RootAmbient:=MvPolynomial (Fin 3) FX
def rootSeeds:Seeds →+* RootAmbient:=
 (MvPolynomial.rename (Fin.castLE (by decide:2≤3))).toRingHom
def rootIncl:RootAmbient →+* Ambient:=
 (MvPolynomial.rename (Fin.castLE (by decide:3≤4))).toRingHom
def toRoot:Equation →+* RootAmbient:=eval₂RingHom rootSeeds (MvPolynomial.X 2)
def toJet:Jet →+* Ambient:=eval₂RingHom (rootIncl.comp toRoot) (MvPolynomial.X 3)
def rootMarkHom(z:K)(S:(Polynomial K)):RootAmbient →+* FX:=
 MvPolynomial.eval ![seedEmbedding z,(seedEmbedding z)^p,atX S]
def jetMarkHom(z:K)(S:(Polynomial K)):Ambient →+* FX:=
 MvPolynomial.eval ![seedEmbedding z,(seedEmbedding z)^p,atX S,atX S.derivative]
private theorem eval_root(a b y:FX)(f:Equation):
  MvPolynomial.eval ![a,b,y] (toRoot f)=f.eval₂ (MvPolynomial.eval ![a,b]) y:=by
 have hseed:(MvPolynomial.eval ![a,b,y]).comp rootSeeds=MvPolynomial.eval ![a,b]:=by
  apply RingHom.ext
  intro g
  change MvPolynomial.eval ![a,b,y] (MvPolynomial.rename (Fin.castLE (by decide:2≤3)) g)=_
  rw[MvPolynomial.eval_rename]
  have hvec: ![a,b,y] ∘ Fin.castLE (by decide:2≤3)= ![a,b]:=by
   funext i
   fin_cases i<;>rfl
  rw[hvec]
 change MvPolynomial.eval ![a,b,y] (f.eval₂ rootSeeds (MvPolynomial.X 2))=_
 rw[Polynomial.hom_eval₂,hseed,MvPolynomial.eval_X]
 rfl
private theorem eval_incl(a b y v:FX)(f:RootAmbient):
  MvPolynomial.eval ![a,b,y,v] (rootIncl f)=MvPolynomial.eval ![a,b,y] f:=by
 change MvPolynomial.eval ![a,b,y,v] (MvPolynomial.rename (Fin.castLE (by decide:3≤4)) f)=_
 rw[MvPolynomial.eval_rename]
 have hvec: ![a,b,y,v] ∘ Fin.castLE (by decide:3≤4)= ![a,b,y]:=by
  funext i
  fin_cases i<;>rfl
 rw[hvec]
theorem eval_rootIncl_toRoot(z:K)(S:(Polynomial K))(f:Equation):
  jetMarkHom z S (rootIncl (toRoot f))=atMark f z S:=
 (eval_incl (seedEmbedding z) _ _ _ (toRoot f)).trans (eval_root (seedEmbedding z) _ _ f)
theorem eval_toJet(z:K)(S:(Polynomial K))(P:Jet):
  jetMarkHom z S (toJet P)=jetAt P z S:=by
 have h:(jetMarkHom z S).comp (rootIncl.comp toRoot) =
   eval₂RingHom (graphEval z) (atX S):=by
  exact RingHom.ext (eval_rootIncl_toRoot z S)
 have hv:jetMarkHom z S (MvPolynomial.X 3)=atX S.derivative:=by
  simp[jetMarkHom]
 change jetMarkHom z S (P.eval₂ (rootIncl.comp toRoot) (MvPolynomial.X 3))=_
 rw[Polynomial.hom_eval₂,h,hv]
 rfl
def OnJet(I:Ideal Ambient)(z:K)(S:(Polynomial K)):Prop:=
 I≤RingHom.ker (jetMarkHom z S)
def OnRoot(I:Ideal RootAmbient)(z:K)(S:(Polynomial K)):Prop:=
 I≤RingHom.ker (rootMarkHom z S)
abbrev SeedField:=FractionRing Seeds
def generic(i:Fin 2):SeedField:=
 algebraMap Seeds SeedField (MvPolynomial.X i)
def seedLine{n:ℕ}(i j:Fin n):MvPolynomial (Fin n) SeedField:=
 MvPolynomial.X i+MvPolynomial.C (generic 0)*MvPolynomial.X j -
  MvPolynomial.C (generic 1)
def ySection{n:ℕ}(i:Fin n):MvPolynomial (Fin n) SeedField:=
 MvPolynomial.X i-MvPolynomial.C (generic 1)
abbrev CoordinateRing{R:Type} [CommRing R] (I:Ideal R):=R ⧸ I
abbrev JetSeedSection(I:Ideal Ambient):=
 CoordinateRing (I.map (MvPolynomial.map (algebraMap FX SeedField))⊔Ideal.span {seedLine 0 1})
abbrev JetYSection(I:Ideal Ambient):=
 CoordinateRing (I.map (MvPolynomial.map (algebraMap FX SeedField))⊔Ideal.span {ySection 2})
abbrev RootSeedSection(I:Ideal RootAmbient):=
 CoordinateRing (I.map (MvPolynomial.map (algebraMap FX SeedField))⊔Ideal.span {seedLine 0 1})
abbrev RootYSection(I:Ideal RootAmbient):=
 CoordinateRing (I.map (MvPolynomial.map (algebraMap FX SeedField))⊔Ideal.span {ySection 2})
def SmallRootCurve(I:Ideal RootAmbient)(g H:ℕ):Prop:=
 I.IsPrime ∧
  ∃C₀:MvPolynomial (Fin 2) L,Irreducible C₀ ∧
   I.comap rootSeeds =
    Ideal.span {(MvPolynomial.map
     ((algebraMap (Polynomial L) FX).comp (Polynomial.C:L →+* (Polynomial L))) C₀)} ∧
   Module.Finite SeedField (RootSeedSection I) ∧
   Module.finrank SeedField (RootSeedSection I)=C₀.totalDegree*g ∧
   Module.Finite SeedField (RootYSection I) ∧
   Module.finrank SeedField (RootYSection I)≤H
abbrev FibreRing:=MvPolynomial (Fin 2) SeedField
def mapGenericSeed:Ambient →+* FibreRing:=
 MvPolynomial.eval₂Hom (MvPolynomial.C.comp (algebraMap FX SeedField))
  ![MvPolynomial.C (generic 0),MvPolynomial.C (generic 1),MvPolynomial.X 0,MvPolynomial.X 1]
abbrev OverSeeds(I:Ideal Ambient):=
 CoordinateRing (I.map mapGenericSeed)
def mapGenericJets:Ambient →+* FibreRing:=
 MvPolynomial.eval₂Hom (MvPolynomial.C.comp (algebraMap FX SeedField))
  ![MvPolynomial.X 0,MvPolynomial.X 1,MvPolynomial.C (generic 0),MvPolynomial.C (generic 1)]
abbrev OverJets(I:Ideal Ambient):=
 CoordinateRing (I.map mapGenericJets)
end
end K1_14_2
end
section
set_option maxSynthPendingDepth 8
namespace K1_14_2_1
noncomputable section
open K1_14 K1_14_2 Polynomial UniqueFactorizationMonoid
private def divisible(V:Submodule FX Jet)(G:Jet):Submodule FX V where
 carrier:={Q | G∣(Q:Jet)}
 zero_mem':=dvd_zero G
 add_mem':=fun hP hQ=>dvd_add hP hQ
 smul_mem' a:=by
  rintro Q ⟨R,hR⟩
  exact⟨a•R,by
   change a•(Q:Jet)=G*(a•R)
   rw[hR,mul_smul_comm]⟩
theorem exists_layered(P:Jet)(hP:P≠0)(V:Submodule FX Jet)
  (hn:∃Q∈V,Q≠0)
  (hproper:∀G:Jet,Irreducible G→G∣P→0<G.natDegree→UsesSeed G →
   ∃Q∈V, ¬ G∣Q):
  ∃Q∈V,Q≠0 ∧
   ∀G:Jet,Irreducible G→G∣P→0<G.natDegree→UsesSeed G→ ¬ G∣Q:=by
 classical
 let:Infinite FX:=Infinite.of_injective _ (IsFractionRing.injective (Polynomial L) FX)
 let I:={H:Jet // H∈factors P}
 let:Finite I:=Set.finite_coe_iff.mpr (factors P).finite_toSet
 let tests:Option I→ Submodule FX V:=fun k=>
  match k with
  | none=> ⊥
  | some H=>
   if ∃G:Jet,Irreducible G∧G∣P∧0<G.natDegree∧UsesSeed G ∧
     Associated G H.val then divisible V H.val else ⊥
 have bot_proper:(⊥ : Submodule FX V)≠ ⊤ := by
  obtain⟨Q,hQ,hnQ⟩:=hn
  intro heq
  have hmem:(⟨Q,hQ⟩:V)∈(⊥ : Submodule FX V):=heq ▸ Submodule.mem_top
  exact hnQ (congrArg Subtype.val ((Submodule.mem_bot FX).mp hmem))
 have ht:∀k,tests k≠ ⊤ := by
  intro k
  cases k with
  | none=>exact bot_proper
  | some H=>
   change (if _ then divisible V H.val else ⊥)≠ ⊤
   split_ifs with h
   · obtain⟨G,hi,hd,hv,hs,ha⟩:=h
     obtain⟨Q,hQ,hnQ⟩:=hproper G hi hd hv hs
     intro heq
     have hmem:(⟨Q,hQ⟩:V)∈divisible V H.val:=heq ▸ Submodule.mem_top
     exact hnQ (ha.dvd.trans (show H.val∣Q from hmem))
   · exact bot_proper
 obtain⟨Q,hQ⟩:=
  Submodule.exists_forall_notMem_of_forall_ne_top (K:=FX) (M:=V) tests ht
 refine⟨Q.val,Q.property, ?_, ?_⟩
 · intro hz
   exact hQ none ((Submodule.mem_bot FX).mpr (Subtype.ext hz))
 · intro G hi hd hv hs hdiv
   obtain⟨H,hH,ha⟩:=exists_mem_factors_of_dvd hP hi hd
   let k:I:=⟨H,hH⟩
   apply hQ (some k)
   change Q∈(if _ then divisible V H else ⊥)
   rw[ite_eq_left ⟨G,hi,hd,hv,hs,ha⟩]
   exact ha.symm.dvd.trans hdiv
end
end K1_14_2_1
end
section
set_option backward.isDefEq.respectTransparency false
section
set_option maxHeartbeats 1000000
set_option maxSynthPendingDepth 8
namespace K1_14_3
noncomputable section
open K1 K1_14 Polynomial
open scoped BigOperators
abbrev JetPlane:=Polynomial (Polynomial FX)
abbrev Surface:=PrimeSpectrum Jet
def fixedEmbedding:JetPlane →+* Jet:=
 Polynomial.mapRingHom (Polynomial.mapRingHom MvPolynomial.C)
def fixedAt(G:JetPlane)(S:(Polynomial K)):FX:=
 G.eval₂ (evalRingHom (atX S)) (atX S.derivative)
def RowCaps(G:Jet)(s:Shape):Prop:=
 ∀v y,(G.coeff v).coeff y≠0 →
  y+v≤ s.B∧v≤ s.J∧((G.coeff v).coeff y).totalDegree≤ s.U
def SeedShift(h:ℕ)(rows:Banks)(s:Shape):Prop:=
 ∀W, ∀P∈rows s W, ∀i r,seedHasse i r P∈rows s (W+2*h*r)
def NoMovingCommon(P Q:Jet):Prop:=
 ∀D:Jet,Irreducible D→D∣P→D∣Q→0<D.natDegree →
  D∈Set.range fixedEmbedding
abbrev SeedField:=FractionRing Seeds
abbrev SeedClosure:=AlgebraicClosure SeedField
abbrev JetField:=FractionRing JetPlane
abbrev JetClosure:=AlgebraicClosure JetField
abbrev FibreJet:=Polynomial (Polynomial SeedClosure)
def seedGeneric:Seeds →+* SeedClosure:=
 (algebraMap SeedField SeedClosure).comp (algebraMap Seeds SeedField)
def jetGeneric:JetPlane →+* JetClosure:=
 let first:JetPlane →+* JetField:=algebraMap JetPlane JetField
 let second:JetField →+* JetClosure:=algebraMap JetField JetClosure
 second.comp first
def seedFibreEval(y v:SeedClosure):Jet →+* SeedClosure:=
 eval₂RingHom (eval₂RingHom seedGeneric y) v
def OnSeedFibre(q:Surface)(y v:SeedClosure):Prop:=
 RingHom.ker (seedFibreEval y v)=q.asIdeal
structure Parent(q:Surface):Prop where
 height_two:q.asIdeal.height=2
 seed_side:∃y v,OnSeedFibre q y v∧IsSeparable SeedField y∧IsSeparable SeedField v
 jet_side:∃g:Jet →+* JetClosure,
  g.comp fixedEmbedding=jetGeneric∧RingHom.ker g=q.asIdeal ∧
   ∀i:Fin 2,IsSeparable JetField (g (C (C (MvPolynomial.X i))))
def fibreRow(P:Jet):FibreJet:=P.map (Polynomial.mapRingHom seedGeneric)
def fibrePoint(y v:SeedClosure):Ideal FibreJet:=
 Ideal.span {C (R:=Polynomial SeedClosure) (Polynomial.X (R:=SeedClosure)-C y),
  Polynomial.X (R:=Polynomial SeedClosure)-C (C v)}
def OrderAt(q:Surface)(P:Jet)(m:ℕ):Prop:=
 ∀y v,OnSeedFibre q y v→fibreRow P∈fibrePoint y v^m
abbrev ClearedSeeds:=MvPolynomial (Fin 2) (Polynomial L)
abbrev ClearedEquation:=Polynomial ClearedSeeds
def liftEquation:ClearedEquation →+* Equation:=
 Polynomial.mapRingHom (MvPolynomial.map (algebraMap (Polynomial L) FX))
def clearedDx(g:ClearedEquation):ClearedEquation:=
 g.sum fun j a=>monomial j (∑e∈MvPolynomial.support a,MvPolynomial.monomial e (AddMonoidAlgebra.coeff a e).derivative)
def IsClearing(f:Equation)(g:ClearedEquation)(a:(Polynomial L)):Prop:=
 a≠0∧liftEquation g=C (MvPolynomial.C (algebraMap (Polynomial L) FX a))*f
inductive Slice where
 | seed | ordinate | mixed | jets
structure SeedCover where
 curve:Seeds
 curve_ne:curve≠0
 points:Finset (FX×FX)
def SeedCover.Covers(C:SeedCover)(z:K):Prop:=
 graphEval z C.curve=0∨(seedEmbedding z,seedEmbedding z^p)∈C.points
structure ProjectedProduct(qs:Finset Surface) (f:Equation):Prop where
 positive:0<f.natDegree
 primitive:f.IsPrimitive
 separable:(f.map (algebraMap Seeds SeedField)).Separable
 vanishes:∀q∈qs,C f∈q.asIdeal
 divides_leading:∀(P:Jet) (k:ℕ),P≠0 →
  (∀q∈qs,OrderAt q P k)→f^(k-P.natDegree)∣P.leadingCoeff
end
end K1_14_3
end
section
set_option maxSynthPendingDepth 8
section
namespace K1_14_2_2
noncomputable section
open K1 K1_14 K1_14_2 Polynomial
open scoped Classical
def RowCaps(P:Jet)(s:Shape):Prop:=
 ∀j i,(P.coeff j).coeff i≠0 →
  i+j≤ s.B∧j≤ s.J∧((P.coeff j).coeff i).totalDegree≤ s.U
def ODECaps(G:ODE)(B J:ℕ):Prop:=
 G≠0∧G.natDegree≤J∧ ∀j i,(G.coeff j).coeff i≠0→i+j≤B
def fixedIncl:ODE →+* Jet:=K1_14_3.fixedEmbedding
structure FixedPart(P:Jet) (s:Shape) where
 equation:ODE
 equation_caps:ODECaps equation s.B s.J
 residual:Jet
 factorization:P=fixedIncl equation*residual
 stripped:∀G:ODE,Irreducible (fixedIncl G)→ ¬ fixedIncl G∣residual
def fixedOn(G:ODE)(I:Ideal Ambient):Prop:=
 toJet (fixedIncl G)∈I
abbrev SectionField:=FractionRing (MvPolynomial (Fin 4) FX)
abbrev SectionAmbient:=MvPolynomial (Fin 4) SectionField
def sliceParameter(i:Fin 4):SectionField:=
 algebraMap (MvPolynomial (Fin 4) FX) SectionField (MvPolynomial.X i)
def sectionBase:Ambient →+* SectionAmbient:=MvPolynomial.map (algebraMap FX SectionField)
def sectionSeedLine:SectionAmbient:=
 MvPolynomial.X 0+MvPolynomial.C (sliceParameter 0)*MvPolynomial.X 1 -
  MvPolynomial.C (sliceParameter 2)
def sectionJetLine:SectionAmbient:=
 MvPolynomial.X 2+MvPolynomial.C (sliceParameter 1)*MvPolynomial.X 3 -
  MvPolynomial.C (sliceParameter 3)
abbrev OverOrdinate(I:Ideal Ambient):=
 CoordinateRing (I.map sectionBase⊔Ideal.span {sectionSeedLine,(MvPolynomial.X 2 -
  MvPolynomial.C (sliceParameter 3))})
abbrev OverMixed(I:Ideal Ambient):=
 CoordinateRing (I.map sectionBase⊔Ideal.span {sectionSeedLine,sectionJetLine})
def ordinateIncl:Polynomial FX →+* Ambient:=
 eval₂RingHom MvPolynomial.C (MvPolynomial.X 2)
def jetPlaneIncl:ODE →+* Ambient:=toJet.comp fixedIncl
structure Active(I:Ideal Ambient):Prop where
 prime:I.IsPrime
 dimension:ringKrullDim (CoordinateRing I)=2
 seed_finite:Module.Finite SeedField (OverSeeds I)
 ordinate_finite:Module.Finite SectionField (OverOrdinate I)
 mixed_finite:Module.Finite SectionField (OverMixed I)
 jet_finite:Module.Finite SeedField (OverJets I)
 seed_size:0<Module.finrank SeedField (OverSeeds I) ∧
  Module.finrank SeedField (OverSeeds I)<p
 mixed_lt:Module.finrank SectionField (OverMixed I)<p
 jet_lt:Module.finrank SeedField (OverJets I)<p
 ordinate_dominant:Function.Injective ((Ideal.Quotient.mk I).comp ordinateIncl)
def dual(I:Ideal Ambient):Prop:=0<Module.finrank SeedField (OverJets I)
def sectionDegree(I:Ideal Ambient):Fin 4→ℕ:=
 ![Module.finrank SeedField (OverSeeds I),Module.finrank SectionField (OverOrdinate I),
  Module.finrank SectionField (OverMixed I),Module.finrank SeedField (OverJets I)]
def mass(S:Finset (Ideal Ambient))(k:Fin 4):ℕ:=
 ∑I∈S,sectionDegree I k
def Fits(S:Finset (Ideal Ambient))(cap:Fin 4→ℕ):Prop:=
 ∀k,mass S k≤cap k
def orderOn(I:Ideal Ambient)(P:Jet)(m:ℕ):Prop:=
 let imageIdeal:=if dual I then ⊥ else (I.comap jetPlaneIncl).map jetPlaneIncl
 ∃a:Ambient,a∉I∧a*toJet P∈I^m⊔imageIdeal
def weight(s:Shape)(fee:Fin 3):Fin 4→ℕ:=
 ![![s.U,s.B-s.J,s.J,0],
  ![0,s.U,0,s.J],
  ![0,0,s.U,s.B]] fee
def dot(weight values:Fin 4→ℕ):ℕ:= ∑k,weight k*values k
def CurveGeometry(I:Ideal Ambient):Prop:=
 I.IsPrime∧ringKrullDim (CoordinateRing I)=1 ∧
  Module.Finite SeedField (JetSeedSection I) ∧
  0<Module.finrank SeedField (JetSeedSection I) ∧
  Module.Finite SeedField (JetYSection I)
structure CutCover where
 direct:Finset K
 curves:Finset (Ideal Ambient)
 geometric:∀I∈curves,CurveGeometry I
def curveSeedMass(C:Finset (Ideal Ambient)):ℕ:=
 ∑I∈C,Module.finrank SeedField (JetSeedSection I)
def curveYMass(C:Finset (Ideal Ambient)):ℕ:=
 ∑I∈C,Module.finrank SeedField (JetYSection I)
def CutCover.cost(C:CutCover)(fee:Fin 3):ℕ:=
 ![curveSeedMass C.curves,curveYMass C.curves,C.direct.card] fee
end
end K1_14_2_2
end
section
set_option maxHeartbeats 1000000
namespace K1_14_2_2
noncomputable section
open K1 K1_14 K1_14_2 Polynomial
open scoped Classical
theorem eval_fixed(z:K)(S:(Polynomial K))(G:ODE):
  jetMarkHom z S (toJet (fixedIncl G))=fixedAt G S:=by
 rw[eval_toJet]
 change (G.map (Polynomial.mapRingHom MvPolynomial.C)).eval₂
   (eval₂RingHom (graphEval z) (atX S)) (atX S.derivative) =
  G.eval₂ (evalRingHom (atX S)) (atX S.derivative)
 rw[eval₂_map]
 have h:(eval₂RingHom (graphEval z) (atX S)).comp (Polynomial.mapRingHom MvPolynomial.C) =
   evalRingHom (atX S):=by
  apply RingHom.ext
  intro f
  change (f.map MvPolynomial.C).eval₂ (graphEval z) (atX S)=f.eval (atX S)
  rw[eval₂_map, ←eval₂_id]
  have hc:(graphEval z).comp MvPolynomial.C=RingHom.id FX:=by
   ext c
   simp[graphEval]
  rw[hc]
 rw[h]
theorem mass_mono{S T:Finset (Ideal Ambient)}(h:S⊆T)(k:Fin 4):
  mass S k≤ mass T k:=
 Finset.sum_le_sum_of_subset_of_nonneg h (fun _ _ _=>Nat.zero_le _)
theorem sum_union_le{α:Type*}(f:α→ℕ)(A B:Finset α):
  (∑a∈A ∪ B,f a)≤(∑a∈A,f a) + ∑a∈B,f a:=by
 have h:=Finset.sum_union_inter (f:=f) (s₁:=A) (s₂:=B)
 omega
theorem sum_biUnion_le{α β:Type*}(A:Finset α)(B:α→Finset β)(f:β→ℕ):
  (∑x∈A.biUnion B,f x)≤ ∑i∈A, ∑x∈B i,f x:=by
 induction A using Finset.induction_on with
 | empty=>simp
 | @insert i A hi ih=>
  rw[Finset.biUnion_insert,Finset.sum_insert hi]
  exact(sum_union_le f _ _).trans (Nat.add_le_add_left ih _)
def joinCuts{α:Type*}(A:Finset α)(B:α→ CutCover):CutCover where
 direct:=A.biUnion (fun i=>(B i).direct)
 curves:=A.biUnion (fun i=>(B i).curves)
 geometric:=fun I hI=>by
  obtain⟨i,_,hi⟩:=Finset.mem_biUnion.mp hI
  exact(B i).geometric I hi
theorem joinCuts_cost{α:Type*}(A:Finset α)(B:α→ CutCover)(fee:Fin 3):
  (joinCuts A B).cost fee≤ ∑i∈A,(B i).cost fee:=by
 fin_cases fee
 · exact sum_biUnion_le _ _ _
 · exact sum_biUnion_le _ _ _
 · exact Finset.card_biUnion_le
theorem sum_dot(A:Finset (Ideal Ambient))(w:Fin 4→ℕ):
  (∑I∈A,dot w (sectionDegree I))=dot w (mass A):=by
 simp only[dot,mass,Finset.mul_sum]
 exact Finset.sum_comm
def emptyCut:CutCover:=
 ⟨∅, ∅,by simp⟩
theorem fits_mono{S T:Finset (Ideal Ambient)}{cap:Fin 4→ℕ}(hs:S⊆T)
  (ht:Fits T cap):Fits S cap:=
 fun k=>(mass_mono hs k).trans (ht k)
end
end K1_14_2_2
end
section
namespace K1_14_3_2
noncomputable section
open K1 K1_14 K1_14_3 Polynomial
open scoped BigOperators
def ordinarySeedDegree(f:Equation):ℕ:=
 f.support.sup fun y=>(f.coeff y).totalDegree
structure ProperPair(P Q:Jet):Prop where
 left_ne:P≠0
 right_ne:Q≠0
 no_common:∀D:Jet,Irreducible D→D∣P→ ¬ D∣Q
def markEval(z:K)(S:(Polynomial K)):Jet →+* FX:=
 eval₂RingHom (eval₂RingHom (graphEval z) (atX S)) (atX S.derivative)
end
end K1_14_3_2
end
end
section
namespace K1_14_3
noncomputable section
open K1 K1_14 Polynomial
open scoped BigOperators Classical
theorem seed_count{T:Finset K}{label:K→K}(hinj:Set.InjOn label (T:Set K))
  (C:SeedCover)(hdeg:C.curve.totalDegree<p)
  (hcover:∀γ∈T,C.Covers (label γ)):
  T.card≤(p+1)*C.curve.totalDegree+C.points.card:=by
 classical
 let zero:=T.filter (fun γ=>graphEval (label γ) C.curve=0)
 let other:=T.filter (fun γ=>graphEval (label γ) C.curve≠0)
 have inj:Set.InjOn (fun γ=>seedEmbedding (label γ)) (T:Set K):=
  fun _ ha _ hb h=>hinj ha hb (seedEmbedding.injective h)
 have hzero:zero.card≤(p+1)*C.curve.totalDegree:=by
  have hcard:(zero.image (fun γ=>seedEmbedding (label γ))).card=zero.card:=
   Finset.card_image_iff.mpr (inj.mono (by exact Finset.filter_subset _ _))
  have hb:=frobenius_coefficient_exception_count p
   C.curve.totalDegree C.curve.totalDegree (by decide) C.curve C.curve_ne
   (C.curve.degreeOf_le_totalDegree 0) hdeg (C.curve.degreeOf_le_totalDegree 1)
   (zero.image (fun γ=>seedEmbedding (label γ))) (by
    intro x hx
    obtain⟨γ,hγ,rfl⟩:=Finset.mem_image.mp hx
    exact(Finset.mem_filter.mp hγ).2)
  simpa only[hcard,Nat.add_mul,Nat.one_mul,Nat.add_comm (C.curve.totalDegree)] using hb
 have hother:other.card≤C.points.card:=by
  apply Finset.card_le_card_of_injOn
   (fun γ=>(seedEmbedding (label γ),seedEmbedding (label γ)^p))
  · intro γ hγ
    have hm:=Finset.mem_filter.mp (show γ∈other from hγ)
    exact(hcover γ hm.1).resolve_left hm.2
  · intro x hx y hy h
    exact inj (Finset.mem_filter.mp (show x∈other from hx)).1
     (Finset.mem_filter.mp (show y∈other from hy)).1 (congrArg Prod.fst h)
 rw[←Finset.card_filter_add_card_filter_not (s:=T)
  (p:=fun γ=>graphEval (label γ) C.curve=0)]
 exact Nat.add_le_add hzero hother
theorem scalar_atX_injective:Function.Injective atX:=
 (IsFractionRing.injective (Polynomial L) FX).comp
  (Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective)
def joinCovers{ι:Type*}(I:Finset ι)(C:ι→ SeedCover):SeedCover:=by
 classical
 exact⟨∏i∈I,(C i).curve,
  Finset.prod_ne_zero_iff.mpr (fun i _=>(C i).curve_ne),
  I.biUnion (fun i=>(C i).points)⟩
theorem joinCovers_degree{ι:Type*}(I:Finset ι)(C:ι→ SeedCover):
  (joinCovers I C).curve.totalDegree≤ ∑i∈I,(C i).curve.totalDegree:=
 MvPolynomial.totalDegree_finsetProd I _
theorem joinCovers_points{ι:Type*}(I:Finset ι)(C:ι→ SeedCover):
  (joinCovers I C).points.card≤ ∑i∈I,(C i).points.card:=
 Finset.card_biUnion_le
theorem joinCovers_covers{ι:Type*}{I:Finset ι}{C:ι→ SeedCover}{i:ι}
  (hi:i∈I){z:K}(hz:(C i).Covers z):
  (joinCovers I C).Covers z:=by
 classical
 rcases hz with h | h
 · left
   change graphEval z (∏j∈I,(C j).curve)=0
   rw[map_prod]
   exact Finset.prod_eq_zero hi h
 · exact Or.inr (Finset.mem_biUnion.mpr ⟨i,hi,h⟩)
end
end K1_14_3
end
end
end Merged_Fast029
end
end
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
section Merged_Fast042
section Merged_Numeric2Aux
set_option autoImplicit true
section
namespace CJ0
noncomputable section
open Polynomial Code LinearCode CoreDefinitions ToyProblem ProximityPrize.Benchmark
open Sol1.OneCount (A16 R16 scalarCode squaredCode flatten flatten_injective flatten_rows_mem flatten_agreement_le)
open Sol1.FiniteRowProjection
open scoped NNReal
theorem scalar_word_count{A cap}(hlist:ScalarList A cap)(w:Node→K)(P:Finset (Node→K))
  (hP:∀f∈P,f∈scalarCode∧A≤agreementCard f w):P.card≤cap:=by
 classical
 have:NeZero (k:ℕ):=⟨by decide⟩
 choose poly hdegree heval using fun f:P↦
  ReedSolomon.mem_code_iff_eval_of_ne_zero.mp (hP f.val f.property).1
 have hinj:Function.Injective poly:=by
  intro f g hfg
  apply Subtype.ext
  funext i
  calc
   f.val i=(poly f).eval (IRSProfile.domain i):=(heval f i).symm
   _=(poly g).eval (IRSProfile.domain i):=by rw[hfg]
   _=g.val i:=heval g i
 let polys:Finset (Polynomial K):=Finset.univ.image poly
 have hpolyscard:polys.card=P.card:=by
  dsimp[polys]
  rw[Finset.card_image_of_injective _ hinj]
  simp
 have hpolys:(polys:Set (Polynomial K)) ⊆
   close A w:=by
  intro q hq
  obtain⟨f,_hf,rfl⟩:=Finset.mem_image.mp hq
  refine⟨?_, ?_⟩
  · have hd:(poly f).natDegree<k:=hdegree f
    exact(Polynomial.degree_le_natDegree).trans_lt (by exact_mod_cast hd)
  · refine(hP f.val f.property).2.trans (Finset.card_le_card ?_)
    intro i hi
    apply(ReedSolomon.mem_polynomialAgreementSet node w (poly f) i).mpr
    have hfw:f.val i=w i:=by
     simpa only[Finset.mem_filter,Finset.mem_univ,true_and] using hi
    exact(heval f i).trans hfw
 obtain⟨hfinite,hbound⟩:=hlist w
 have hcount:=(Set.ncard_le_ncard hpolys hfinite).trans hbound
 have hcount':polys.card≤cap:=by simpa only[Set.ncard_coe_finset] using hcount
 rwa[hpolyscard] at hcount'
theorem squared_word_count{A cap}(hlist:ScalarList A cap)
  (hroom:(cap+1)^2≤Fintype.card K)(w:Node→ A16)(P:Finset (Node→ A16))
  (hP:∀f∈P,f∈squaredCode∧A≤agreementCard f w):P.card≤cap:=by
 classical
 let flattened:=P.image flatten
 have hflat:∀f∈flattened,
   (∀r:R16,(fun i↦f i r)∈scalarCode) ∧
    A≤agreementCard f (flatten w):=by
  intro f hf
  obtain⟨g,hg,rfl⟩:=Finset.mem_image.mp hf
  obtain⟨hcode,hagree⟩:=hP g hg
  exact⟨flatten_rows_mem g hcode,hagree.trans (flatten_agreement_le g w)⟩
 have hcount:=finset_vector_list_card_le scalarCode A cap hroom
  (scalar_word_count hlist) (flatten w) flattened hflat
 have hcard:flattened.card=P.card:=Finset.card_image_of_injective P flatten_injective
 rwa[hcard] at hcount
theorem squared_lambda_le{A cap}(hlist:ScalarList A cap)
  (hroom:(cap+1)^2≤Fintype.card K)(radius:ℝ)
  (hcut:∀f w:Node→ A16,(δᵣ(w,f):ℝ)≤radius→ A≤agreementCard f w):
  Code.Lambda (squaredCode:Set (Node→ A16)) radius≤(cap:ℕ∞):=by
 classical
 apply Code.Lambda_le_iff_forall_encard_le.mpr
 intro w
 have hfinite:(Code.closeCodewordsRel (squaredCode:Set (Node→ A16)) w radius).Finite:=
  Set.toFinite _
 have hcard:hfinite.toFinset.card≤cap:=by
  apply squared_word_count hlist hroom w hfinite.toFinset
  intro f hf
  obtain⟨hcode,hclose⟩:=Code.mem_closeCodewordsRel_iff.mp (hfinite.mem_toFinset.mp hf)
  exact⟨hcode,hcut f w hclose⟩
 calc
  (Code.closeCodewordsRel (squaredCode:Set (Node→ A16)) w radius).encard =
    (hfinite.toFinset.card:ℕ∞):=hfinite.encard_eq_coe_toFinset_card
  _≤(cap:ℕ∞):=by exact_mod_cast hcard
end
end CJ0
end
section
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
namespace P1
noncomputable section
open Polynomial Matrix CoreDefinitions Code FrobeniusLocator ProximityPrize.Benchmark
open scoped BigOperators NNReal
export P0 (K I Words node p k twist amplitudeDegree)
structure BadMarkAt(A:ℕ) (u:Words) (γ:K) where
 support:Finset I
 decoder:(Polynomial K)
 agreement:A≤ support.card
 degree:decoder.degree<k
 hits:∀i∈support,decoder.eval (node i)=u 0 i+γ*u 1 i
 nonjoint:¬ (ExtendsOn node (u 0) k support∧ExtendsOn node (u 1) k support)
structure ModelAt(maxHeight:ℕ) (u:Words) (deleted:Finset I) where
 shift:K
 pencil₀:(Polynomial K)
 pencil₁:(Polynomial K)
 pencil₀_degree:pencil₀.degree<k
 pencil₁_degree:pencil₁.degree<k
 E:(Polynomial K)
 factor:(Polynomial K)
 Q:(Polynomial K)
 A₀:(Polynomial K)
 A₁:(Polynomial K)
 word:I→K
 word_fixed:∀i,twist (word i)=word i
 word_deleted:∀i∈deleted,word i=0
 E_monic:E.Monic
 E_nodes:∀i,E.eval (node i)≠0
 factor_nodes:∀i∉deleted,factor.eval (node i)≠0
 coprime_factor:IsCoprime E factor
 offset_proper:Q.degree<E.degree
 offset_reduced:IsCoprime Q E
 adjacent_coprime:IsCoprime E (E.map twist)
 amplitudes_primitive:IsCoprime A₀ A₁
 first_amplitude_unit:IsCoprime A₀ E
 height_bound:E.natDegree+amplitudeDegree A₀ A₁≤ maxHeight
 first_word:∀i∉deleted,
  E.eval (node i)*(u 0 i+shift*u 1 i-pencil₀.eval (node i)) =
   factor.eval (node i)*A₀.eval (node i)*word i
 second_word:∀i∉deleted,
  E.eval (node i)*(u 1 i-pencil₁.eval (node i)) =
   Q.eval (node i)+factor.eval (node i)*A₁.eval (node i)*word i
def ModelAt.overhead{h u deleted}(M:ModelAt h u deleted):ℤ:=
 (M.E.natDegree:ℤ)-M.factor.natDegree-amplitudeDegree M.A₀ M.A₁
def ModelAt.label{h u deleted}(M:ModelAt h u deleted)(γ:K):K:=
 γ-M.shift
def ModelAt.amplitude{h u deleted}(M:ModelAt h u deleted)(γ:K):(Polynomial K):=
 M.A₀+Polynomial.C (M.label γ)*M.A₁
def ModelAt.decoder{h u deleted}(M:ModelAt h u deleted){A:ℕ}{γ:K}
  (B:BadMarkAt A u γ):(Polynomial K):=
 B.decoder-M.pencil₀-Polynomial.C (M.label γ)*M.pencil₁
structure MarkAt{A h:ℕ} {u deleted} (M:ModelAt h u deleted) (γ:K) (S:(Polynomial K)) where
 bad:BadMarkAt A u γ
 avoids_deleted:Disjoint bad.support deleted
 scalar_fixed:S.map twist=S
 scalar_degree:S=0∨(S.natDegree:ℤ)≤(k:ℤ)-1+M.overhead
 scalar_hits:∀i∈bad.support,S.eval (node i)=M.word i
 pole_unit:IsCoprime (M.amplitude γ) M.E
 identity:M.E*M.decoder bad-Polynomial.C (M.label γ)*M.Q =
  M.factor*M.amplitude γ*S
structure FamilyAt(A:ℕ) {h:ℕ} {u deleted} (M:ModelAt h u deleted) (Γ:Finset K) where
 scalar:K→(Polynomial K)
 mark:∀γ∈Γ,MarkAt (A:=A) M γ (scalar γ)
 distinct:Set.InjOn scalar (Γ:Set K)
end
end P1
end
end Merged_Numeric2Aux
section Merged_Pack_K1_14_3Split
set_option autoImplicit true
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 8
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
namespace K1_14_3
noncomputable section
open K1 K1_14 Polynomial
open scoped BigOperators Classical
def c7:Prop:=
 ∀qs:Finset Surface,qs.Nonempty→(∀q∈qs,Parent q) →
  ∃f:Equation,ProjectedProduct qs f
end
end K1_14_3
end
end Merged_Pack_K1_14_3Split
section Merged_Fast035
set_option autoImplicit true
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 8
set_option maxHeartbeats 800000
namespace K1_14_3_4
noncomputable section
open K1 K1_14 K1_14_3 K1_14_3_2 Polynomial
open scoped BigOperators
def graphCutter(g:ClearedEquation):Jet:=
 C (liftEquation (clearedDx g)) +
  (Polynomial.X (R:=Equation))*C (liftEquation g.derivative)
end
end K1_14_3_4
end
end Merged_Fast035
end Merged_Fast042
section Merged_Pack_K1_14_3_2_7Proof
section Merged_Pack_K1_14_2_1Arithmetic
set_option autoImplicit true
section
namespace K1_14_2_1
open K1 K1_14 K1_14_2 Finset
theorem twice_sum_linear(a b:ℤ)(n:ℕ):
  2*(∑j∈range n,(a+b*(j:ℤ))) =
   n*(2*a+b*((n:ℤ)-1)):=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[sum_range_succ,mul_add,ih]
  push_cast
  ring
end K1_14_2_1
end
end Merged_Pack_K1_14_2_1Arithmetic
section Merged_Pack_K1_14_2_1Split
set_option autoImplicit true
section
set_option maxSynthPendingDepth 8
namespace K1_14_2_1
noncomputable section
open K1 K1_14 K1_14_2 Polynomial Finset
def c1:Prop:=
 ∀(G P R:Jet) (U e:ℕ),
  Irreducible G→0<G.natDegree→UsesSeed G →
  P≠0→G∣P→U<p →
  (∀j i,((P.coeff j).coeff i).totalDegree≤U) →
  (∀(i:Fin 2)(r:ℕ),r<e→G∣seedHasse i r R) →
  G^e∣R
end
end K1_14_2_1
end
end Merged_Pack_K1_14_2_1Split
end Merged_Pack_K1_14_3_2_7Proof
end
