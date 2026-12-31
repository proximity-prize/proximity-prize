import ArkLib.ToMathlib.RingTheory.Nullstellensatz.AgreementIncidence
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.Algebra.Group.ForwardDiff
import ArkLib.Data.Polynomial.SpecializationAvoidance
import ArkLib.ToMathlib.LinearAlgebra.Matrix.Rank
import ArkLib.ToMathlib.RingTheory.MvPolynomial.AffineHilbertBidegree
import ArkLib.ToMathlib.RingTheory.MvPolynomial.AffineHilbertCappedDegree
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.FieldTheory.PurelyInseparable.Exponent
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.Depth.Rees
import Mathlib.RingTheory.Ideal.HasGoingUp
import Mathlib.RingTheory.LocalRing.Length
import Mathlib.RingTheory.LocalRing.Quotient
import Mathlib.RingTheory.Polynomial.Radical
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import Mathlib.RingTheory.Smooth.Field
import ArkLib.Data.MvPolynomial.WeightedOrder
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.NumberTheory.FLT.MasonStothers
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import ArkLib.Data.CodingTheory.HiddenDerivative.Interpolation.Symbolic.SourceColumn
import Mathlib.Data.Int.Interval
import ArkLib.Data.CodingTheory.HiddenDerivative.Interpolation.Local.GradedRank
import ArkLib.Data.CodingTheory.ProximityGenerator.AffineGenerator
import ArkLib.Data.CodingTheory.ProximityGenerator.Interleaving
import ArkLib.Data.CodingTheory.ReedSolomon.Interleaved
import ArkLib.Data.CodingTheory.ReedSolomon.ListDecodability.Capacity.CurveCertificate
import ArkLib.Data.MvPolynomial.RadicalSplit.Separable
import ArkLib.Data.MvPolynomial.WeightedDegree.Products
import ArkLib.Data.Polynomial.Differential.OrderZeroPresentation
import ArkLib.Data.Polynomial.ResultantDegree
import Mathlib.Data.Int.Star
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic
import ArkLib.Data.CodingTheory.HiddenDerivative.Interpolation.Symbolic.CurveCertificate
import ArkLib.Data.CodingTheory.HiddenDerivative.Interpolation.Local.Coordinates
import ArkLib.ToMathlib.LinearAlgebra.ShiftedPolynomialKernelHeight
import ArkLib.Data.CodingTheory.HiddenDerivative.Interpolation.Symbolic.LocalRank
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Separable
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import ArkLib.ToMathlib.RingTheory.Nullstellensatz.FiniteZeroLocus
import ArkLib.ToMathlib.RingTheory.MvPolynomial.AffineHilbertAlgHom
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Ring.Equiv
set_option Elab.async false
set_option linter.all false
section
section GroupLegacyPart001
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.


section
set_option autoImplicit false
section
set_option maxHeartbeats 650000
noncomputable section
namespace Koala73.Geometry
open MvPolynomial Finset
open scoped Classical
variable{σ E:Type*} [Field E][Finite σ]
abbrev RingN(σ E:Type*) [Field E]:=MvPolynomial σ E
abbrev dim(P:Ideal (RingN σ E)):=(affineHilbertPolynomial P).natDegree
def sites(T:Finset (σ→E))(P:Ideal (RingN σ E)):=
 T.filter fun x=>x∈zeroLocus E P
def vanish(T:Finset (σ→E))(g:RingN σ E):=
 T.filter fun x=>aeval x g=0
structure Cluster(b:ℕ) (T:Finset (σ→E)) (P:Ideal (RingN σ E)):Prop where
 prime:P.IsPrime
 positive:0<dim P
 dim_upper:dim P≤Nat.card σ
 on:∀x∈T,x∈zeroLocus E P
 many:affineDegree P*(b:ℚ)^dim P<(T.card:ℚ)
 cuts:∀g,g∉P→(vanish T g).card*b≤T.card*g.totalDegree
variable{b:ℕ}{T:Finset (σ→E)}{P:Ideal (RingN σ E)}
end Koala73.Geometry
end
end

section
set_option maxHeartbeats 600000
noncomputable section
namespace Koala73.Geometry
open Polynomial Filter
open scoped Classical
def Cap(V:ℕ→ℕ)(d:ℕ)(c:ℚ):Prop:=
 ∃Q:ℚ[X],Q.natDegree≤d∧Q.coeff d≤c ∧
  ∀ᶠ n:ℕ in atTop,(V n:ℚ)≤Q.eval (n:ℚ)
variable{V F G:ℕ→ℕ}{c e b:ℚ}{d t:ℕ}
theorem Cap.plus(hv:∀n,V n≤F n+G n)
  (hf:Cap F d c)(hg:Cap G d e)(hb:c+e≤b):Cap V d b:=by
 obtain⟨P,hp,cp,ep⟩:=hf
 obtain⟨Q,hq,cq,eq⟩:=hg
 refine⟨P+Q,natDegree_add_le_of_degree_le hp hq,?_,?_⟩
 · rw[coeff_add]
   exact(add_le_add cp cq).trans hb
 filter_upwards [ep,eq] with n hn hm
 rw[eval_add]
 exact(show(V n:ℚ)≤F n+G n by exact_mod_cast hv n).trans (add_le_add hn hm)
theorem cap_raise(h:Cap V d c)(hd:d<t)(hb:0≤b):Cap V t b:=by
 obtain⟨P,hp,_,he⟩:=h
 exact⟨P,hp.trans hd.le,(coeff_eq_zero_of_natDegree_lt (hp.trans_lt hd)).trans_le hb,he⟩
theorem cap_lower{P Q:ℚ[X]}(hp:P.natDegree≤d)(hq:Q.natDegree≤d)
  (hc:P.coeff d<Q.coeff d):
  ∀ᶠ n:ℕ in atTop,P.eval (n:ℚ)<Q.eval (n:ℚ):=by
 have he:0<(Q-P).coeff d:=by rw[coeff_sub];exact sub_pos.mpr hc
 have hd:(Q-P).natDegree=d:=le_antisymm
  ((natDegree_sub_le Q P).trans (max_le hq hp)) (le_natDegree_of_ne_zero he.ne')
 have h:∀ᶠ n:ℕ in atTop,0<(Q-P).eval (n:ℚ):=by
  rcases Nat.eq_zero_or_pos d with rfl|hn
  · filter_upwards with n
    exact(congrArg (eval (n:ℚ)) (eq_C_of_natDegree_eq_zero hd)).symm ▸
     (show 0<(C ((Q-P).coeff 0)).eval (n:ℚ) by rwa[eval_C])
  have hl:0≤(Q-P).leadingCoeff:=by rw[leadingCoeff,hd];exact he.le
  have hg:=tendsto_atTop_of_leadingCoeff_nonneg
   (natDegree_pos_iff_degree_pos.mp (hn.trans_eq hd.symm)) hl
  exact(hg.comp tendsto_natCast_atTop_atTop).eventually (eventually_gt_atTop _)
 simpa only[eval_sub,sub_pos] using h
theorem Cap.strict(hv:Cap V d c)(he:c<e):
  ∀ᶠ n:ℕ in atTop,(V n:ℚ)<e*(n:ℚ)^d:=by
 obtain⟨P,hp,hc,hv⟩:=hv
 have hd:(monomial d e).natDegree≤d:=by rw[natDegree_monomial];split<;>omega
 have hf:P.coeff d<(monomial d e).coeff d:=by simpa[coeff_monomial] using hc.trans_lt he
 filter_upwards [hv,cap_lower hp hd hf] with n h₁ h₂
 rw[eval_monomial] at h₂
 exact h₁.trans_lt h₂
theorem Cap.accumulate(hv:∀n,V (n+t)≤F (n+t)+V n)
  (hf:Cap F (d-1) c)(ht:0<t)(hd:0<d)(hb:0<b)
  (he:c<t*(d:ℚ)*b):Cap V d b:=by
 obtain⟨Q,hq,hc,hf⟩:=hf
 let P:=monomial d b
 have hp:P.natDegree=d:=by simp[P,natDegree_monomial,hb.ne']
 let S:=backwardDifference (t:ℚ) P
 have hs:S.natDegree≤d-1:=(natDegree_backwardDifference_le _ _).trans_eq (by rw[hp])
 have hc':Q.coeff (d-1)<S.coeff (d-1):=by
  have ha:=coeff_backwardDifference_natDegree_sub_one (t:ℚ) P
  rw[hp,show P.leadingCoeff=b from leadingCoeff_monomial _ _] at ha
  exact(hc.trans_lt he).trans_eq ha.symm
 obtain⟨N,hN⟩:=eventually_atTop.mp (hf.and (cap_lower hq hs hc'))
 let diff:=fun n:ℕ=>(V n:ℚ)-P.eval (n:ℚ)
 obtain⟨M,hM⟩:=((Set.finite_Iic (N+t)).image diff).bddAbove
 have hbd (n:ℕ):diff n≤M:=by
  induction n using Nat.strong_induction_on with
  | ind n ih=>
   rcases le_or_gt n (N+t) with hn|hn
   · exact hM (Set.mem_image_of_mem _ (Set.mem_Iic.mpr hn))
   have hvt:(V n:ℚ)≤F n+(V (n-t):ℚ):=by
    have a:=hv (n-t)
    rw[Nat.sub_add_cancel (by omega:t≤n)] at a
    exact_mod_cast a
   obtain⟨h₁,h₂⟩:=hN n (by omega)
   have hh:=ih (n-t) (by omega)
   unfold S at h₂
   rw[eval_backwardDifference,←Nat.cast_sub (by omega:t≤n)] at h₂
   unfold diff at hh ⊢
   linarith only[hvt,h₁,h₂,hh]
 refine⟨P+C M,natDegree_add_le_of_degree_le hp.le (by simp),?_,?_⟩
 · rw[coeff_add,coeff_C_of_ne_zero hd.ne',add_zero]
   simp[P,coeff_monomial]
 filter_upwards with n
 rw[eval_add,eval_C,add_comm]
 exact sub_le_iff_le_add.mp (hbd n)
end Koala73.Geometry
end
end

section
set_option maxHeartbeats 700000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry
open MvPolynomial Finset Filter
open scoped Classical
variable{σ k:Type*} [Field k]
local notation "R" => MvPolynomial σ k
def around(x:σ→k):R →ₐ[k] R:=aeval fun i=>C (x i)+X i
@[simp] theorem around_around (x:σ→k) (f:R):around x (around (-x) f)=f:=by
 have he:(around x).comp (around (-x))=AlgHom.id k R:=by
  ext i
  simp[around]
 exact DFunLike.congr_fun he f
def thick(x:σ→k)(s:ℕ):Ideal R:=
 (idealOfVars σ k^s).comap (around x)
theorem in_thick{x:σ→k}{s:ℕ}{f:R}:
  f∈thick x s↔ ∀a,Finsupp.degree a<s→(around x f).coeff a=0:=
 (mem_pow_idealOfVars_iff' s _)
theorem thick_mul{x:σ→k}{s t:ℕ}{f g:R}(hf:f∈thick x s)
  (hg:g∈thick x t):f*g∈thick x (s+t):=by
 change around x (f*g)∈idealOfVars σ k^(s+t)
 rw[map_mul,pow_add]
 exact Ideal.mul_mem_mul hf hg
theorem thick_one{x:σ→k}{f:R}:f∈thick x 1↔aeval x f=0:=by
 have he:(aeval (0:σ→k)).comp (around x)=aeval x:=by ext i;simp[around]
 have hc:(around x f).coeff 0=aeval x f:=by
  rw[←constantCoeff_eq,←eval_zero,←aeval_eq_eval]
  exact DFunLike.congr_fun he f
 rw[in_thick, ←hc]
 refine⟨fun h=>h 0 (by simp),fun h a ha=> ?_⟩
 rwa[(Finsupp.degree_eq_zero_iff a).mp (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ ha))]
theorem thick_anti(x:σ→k){a b:ℕ}(h:a≤b):thick x b≤thick x a:=
 fun _ hf=>in_thick.mpr fun i hi=>in_thick.mp hf i (hi.trans_le h)
theorem low_part(f:R)(N:ℕ):
  ∃g:R,g.totalDegree≤N∧f-g∈idealOfVars σ k^(N+1):=by
 let S:=f.support.filter fun i=>Finsupp.degree i≤N
 let g:= ∑i∈S,monomial i (f.coeff i)
 refine⟨g,totalDegree_finsetSum_le fun i hi=>
  (totalDegree_monomial_le _ _).trans (mem_filter.mp hi).2,?_⟩
 have he:f= ∑i∈f.support,monomial i (f.coeff i):=as_sum f
 have hs:S⊆f.support:=filter_subset _ _
 rw[←sum_sdiff hs] at he
 have hfg:f-g= ∑i∈f.support \ S,monomial i (f.coeff i):=sub_eq_of_eq_add he
 rw[hfg]
 apply Ideal.sum_mem
 intro i hi
 obtain⟨hm,hn⟩:=mem_sdiff.mp hi
 exact(monomial_mem_pow_idealOfVars_iff _ i (mem_support_iff.mp hm)).mpr
  (Nat.lt_of_not_ge fun h=>hn (mem_filter.mpr ⟨hm,h⟩))
theorem thick_equiv(x:σ→k)(N:ℕ):
  Nonempty (quotientDegreeLE (⊥ : Ideal R) N ≃ₗ[k] (R ⧸ thick x (N+1))):=by
 let q:=(Ideal.Quotient.mkₐ k (thick x (N+1))).comp (around (-x))
 let p:=Ideal.Quotient.liftₐ (⊥ : Ideal R) q (by simp)
 let F:=p.toLinearMap.domRestrict (quotientDegreeLE ⊥ N)
 have apply(g:R) (hg:g.totalDegree≤N):
   F ⟨Ideal.Quotient.mk ⊥ g,mk_mem_quotientDegreeLE hg⟩ =
    Ideal.Quotient.mk _ (around (-x) g):=rfl
 refine⟨LinearEquiv.ofBijective F ⟨?_,?_⟩⟩
 · refine(injective_iff_map_eq_zero F).mpr ?_
   rintro ⟨a,ha⟩ he
   obtain⟨g,hg,rfl⟩:=mem_quotientDegreeLE.mp ha
   rw[apply g hg,Ideal.Quotient.eq_zero_iff_mem,in_thick] at he
   have hz:g=0:=by
    by_contra hn
    obtain⟨i,hi⟩:=support_nonempty.mpr hn
    have ht:=he i (Nat.lt_succ_of_le ((le_totalDegree hi).trans hg))
    rw[around_around] at ht
    exact mem_support_iff.mp hi ht
   apply Subtype.ext
   change Ideal.Quotient.mk ⊥ g=0
   rw[hz,map_zero]
 · intro a
   obtain⟨f,rfl⟩:=Ideal.Quotient.mk_surjective a
   obtain⟨g,hg,he⟩:=low_part (around x f) N
   refine⟨⟨Ideal.Quotient.mk ⊥ g,mk_mem_quotientDegreeLE hg⟩,?_⟩
   rw[apply g hg]
   symm
   rw[Ideal.Quotient.eq]
   change around x (f-around (-x) g)∈idealOfVars σ k^(N+1)
   rwa[map_sub,around_around]
variable[Finite σ]
instance thick_finite (I:Ideal R) (x:σ→k) (N:ℕ):
  Module.Finite k (R ⧸ (I⊔thick x (N+1))):=by
 let F:=(thick_equiv x N).some
 let _:=Module.Finite.of_surjective F.toLinearMap F.surjective
 have h:thick x (N+1)≤I⊔thick x (N+1):=le_sup_right
 exact Module.Finite.of_surjective (Ideal.Quotient.factorₐ k h).toLinearMap
  (Ideal.Quotient.factor_surjective h)
def localSize(I:Ideal R)(x:σ→k)(N:ℕ):=
 Module.finrank k (R ⧸ (I⊔thick x (N+1)))
def volume(I:Ideal R)(T:Finset (σ→k))(N:ℕ):=
 ∑x∈T,localSize I x N
omit [Finite σ] in
theorem volume_bot(T:Finset (σ→k))(N:ℕ):volume ⊥ T N =
  T.card*affineHilbertFunction (⊥ : Ideal R) N:=by
 refine sum_const_nat fun x _=> ?_
 rw[localSize,bot_sup_eq]
 exact(thick_equiv x N).some.finrank_eq.symm
end Koala73.Geometry
end
end
end
end GroupLegacyPart001

section GroupLegacyPart002
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.


section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry
open MvPolynomial Finset Filter
open scoped Classical
variable{σ k:Type*} [Field k]
local notation "R" => MvPolynomial σ k
private def quotientMul(I:Ideal R)(g:R):
  (R ⧸ I.colon {g}) →ₗ[R] (R ⧸ I):=
 Submodule.liftQ (I.colon {g})
  ((Ideal.Quotient.mkₐ R I).toLinearMap.comp (LinearMap.mulLeft R g))
  (by
   intro x hx
   rw[LinearMap.mem_ker,LinearMap.comp_apply,LinearMap.mulLeft_apply,
    AlgHom.toLinearMap_apply,Ideal.Quotient.mkₐ_eq_mk,Ideal.Quotient.eq_zero_iff_mem]
   have hx':=Submodule.mem_colon_singleton.mp hx
   simpa[smul_eq_mul,mul_comm] using hx')
private theorem quotientMul_mk(I:Ideal R)(g x:R):
  quotientMul I g (Ideal.Quotient.mk (I.colon {g}) x)=Ideal.Quotient.mk I (g*x):=
 rfl
private theorem quotientMul_injective(I:Ideal R)(g:R):
  Function.Injective (quotientMul I g):=by
 rw[←LinearMap.ker_eq_bot,Submodule.eq_bot_iff]
 intro y hy
 obtain⟨x,rfl⟩:=Ideal.Quotient.mk_surjective y
 rw[LinearMap.mem_ker,quotientMul_mk,Ideal.Quotient.eq_zero_iff_mem] at hy
 rw[Ideal.Quotient.eq_zero_iff_mem,Submodule.mem_colon_singleton,smul_eq_mul,mul_comm]
 exact hy
private theorem quotientMul_exact(I:Ideal R)(g:R):
  Function.Exact (quotientMul I g)
   (Submodule.factor (le_sup_left:I≤I⊔Ideal.span {g})):=by
 rw[LinearMap.exact_iff]
 apply le_antisymm
 · intro y hy
   obtain⟨x,rfl⟩:=Ideal.Quotient.mk_surjective y
   rw[LinearMap.mem_ker] at hy
   change Ideal.Quotient.mk (I⊔Ideal.span {g}) x=0 at hy
   rw[Ideal.Quotient.eq_zero_iff_mem] at hy
   obtain⟨a,ha,b,hb,rfl⟩:=Submodule.mem_sup.mp hy
   obtain⟨c,rfl⟩:=Ideal.mem_span_singleton.mp hb
   refine⟨Ideal.Quotient.mk (I.colon {g}) c, ?_⟩
   rw[quotientMul_mk,map_add,Ideal.Quotient.eq_zero_iff_mem.mpr ha,zero_add,mul_comm]
 · rintro _ ⟨y,rfl⟩
   obtain⟨x,rfl⟩:=Ideal.Quotient.mk_surjective y
   rw[LinearMap.mem_ker,quotientMul_mk]
   change Ideal.Quotient.mk (I⊔Ideal.span {g}) (g*x)=0
   rw[Ideal.Quotient.eq_zero_iff_mem]
   exact Ideal.mem_sup_right (Ideal.mul_mem_right x _ (Ideal.mem_span_singleton_self g))
variable[Finite σ]
private theorem hilbert_step_any(I:Ideal (MvPolynomial σ k))
  (g:MvPolynomial σ k)(N:ℕ)(hN:g.totalDegree≤N):
  affineHilbertFunction (I⊔Ideal.span {g}) N +
   affineHilbertFunction (I.colon {g}) (N-g.totalDegree) ≤
  affineHilbertFunction I N:=by
 let J:=I⊔Ideal.span {g}
 let A:=I.colon {g}
 let q:=Ideal.Quotient.factorₐ k (show I≤J from le_sup_left)
 let cut:quotientDegreeLE I N →ₗ[k] quotientDegreeLE J N:=
  (q.toLinearMap.domRestrict _).codRestrict _ fun y=>by
   obtain⟨p,hp,hpy⟩:=mem_quotientDegreeLE.mp y.property
   change q y.val∈_
   rw[←hpy]
   exact mk_mem_quotientDegreeLE hp
 have hcut:Function.Surjective cut:=by
  intro y
  obtain⟨p,hp,hpy⟩:=mem_quotientDegreeLE.mp y.property
  exact⟨⟨Ideal.Quotient.mk I p,mk_mem_quotientDegreeLE hp⟩,Subtype.ext hpy⟩
 let mul:=(quotientMul I g).restrictScalars k
 let emb:quotientDegreeLE A (N-g.totalDegree) →ₗ[k] quotientDegreeLE I N:=
  (mul.domRestrict _).codRestrict _ fun y=>by
   obtain⟨p,hp,hpy⟩:=mem_quotientDegreeLE.mp y.property
   change quotientMul I g y.val∈_
   rw[←hpy,quotientMul_mk,mul_comm]
   exact mk_mem_quotientDegreeLE ((MvPolynomial.totalDegree_mul p g).trans (by omega))
 have hemb (y:quotientDegreeLE A (N-g.totalDegree)):emb y∈LinearMap.ker cut:=by
  rw[LinearMap.mem_ker]
  apply Subtype.ext
  change q (quotientMul I g y.val)=0
  have hex:=LinearMap.exact_iff.mp (quotientMul_exact I g)
  have hm:quotientMul I g y.val∈LinearMap.range (quotientMul I g):=
   LinearMap.mem_range_self _ _
  rw[←hex] at hm
  exact hm
 have hinj:Function.Injective (emb.codRestrict (LinearMap.ker cut) hemb):=by
  intro x y he
  exact Subtype.ext (quotientMul_injective I g (congrArg (fun z=>z.val.val) he))
 have hker:=LinearMap.finrank_le_finrank_of_injective hinj
 have hrank:=cut.finrank_range_add_finrank_ker
 rw[LinearMap.range_eq_top.mpr hcut,finrank_top] at hrank
 change affineHilbertFunction J N+affineHilbertFunction A (N-g.totalDegree)≤_
 unfold affineHilbertFunction
 omega
theorem hp_step(d:ℕ)(I:Ideal (MvPolynomial σ k))
  (g:MvPolynomial σ k)(hI:(affineHilbertPolynomial I).natDegree≤d):
  (affineHilbertPolynomial (I⊔Ideal.span {g})).coeff d +
   (affineHilbertPolynomial (I.colon {g})).coeff d ≤
  (affineHilbertPolynomial I).coeff d:=by
 let J:=I⊔Ideal.span {g}
 let A:=I.colon {g}
 let b:=g.totalDegree
 let S:=affineHilbertPolynomial J+Polynomial.taylor (-(b:ℚ)) (affineHilbertPolynomial A)
 have hA:(affineHilbertPolynomial A).natDegree≤d:=
  (natDegree_affineHilbertPolynomial_le_of_le Ideal.le_colon).trans hI
 have hJ:(affineHilbertPolynomial J).natDegree≤d:=
  (natDegree_affineHilbertPolynomial_le_of_le le_sup_left).trans hI
 have hS:S.natDegree≤d:=
  Polynomial.natDegree_add_le_of_degree_le hJ (by rwa[Polynomial.natDegree_taylor])
 have hc:S.coeff d≤(affineHilbertPolynomial I).coeff d:=by
  refine Polynomial.coeff_le_of_natDegree_le_of_eventually_eval_natCast_le hS hI ?_
  obtain⟨N₀,h₀⟩:=exists_eval_affineHilbertPolynomial A
  filter_upwards [eventually_eval_affineHilbertPolynomial J,
   eventually_eval_affineHilbertPolynomial I,
   eventually_ge_atTop (N₀+b)] with N h₁ h₂ hN
  have hb:b≤N:=by omega
  simp only[S,Polynomial.eval_add,Polynomial.taylor_eval,h₁,h₂, ←sub_eq_add_neg,
   ←Nat.cast_sub hb,h₀ (N-b) (by omega:N₀≤N-b)]
  exact_mod_cast hilbert_step_any I g N hb
 simpa only[S,Polynomial.coeff_add,Polynomial.coeff_taylor_of_natDegree_le _ hA] using hc
theorem hp_nonneg(d:ℕ)(P:Ideal (MvPolynomial σ k))
  (hP:(affineHilbertPolynomial P).natDegree≤d):
  0≤(affineHilbertPolynomial P).coeff d:=
 Polynomial.coeff_nonneg_of_natDegree_le_of_eventually_eval_natCast_nonneg
  hP (eventually_eval_affineHilbertPolynomial_nonneg P)
theorem local_step(I A:Ideal R)(g:R)(x:σ→k)(N t:ℕ)
  (ha:A≤I.colon {g})(hg:g∈thick x t):
  localSize I x (N+t)≤localSize (I⊔Ideal.span {g}) x (N+t)+localSize A x N:=by
 let L:=I⊔thick x (N+t+1)
 let B:=A⊔thick x (N+1)
 have hB:B≤L.colon {g}:=by
  apply sup_le
  · intro y hy
    exact Submodule.mem_colon_singleton.mpr
     (Ideal.mem_sup_left (Submodule.mem_colon_singleton.mp (ha hy)))
  · intro y hy
    rw[Submodule.mem_colon_singleton,smul_eq_mul]
    apply Ideal.mem_sup_right
    rw[show N+t+1=N+1+t by omega]
    exact thick_mul hy hg
 let q:=(Ideal.Quotient.factorₐ k (show L≤L⊔Ideal.span {g} from le_sup_left)).toLinearMap
 let v:=(quotientMul L g).restrictScalars k
 have he:LinearMap.ker q≤LinearMap.range v:=by
  intro y hy
  have hex:=LinearMap.exact_iff.mp (quotientMul_exact L g)
  exact(show y∈LinearMap.range (quotientMul L g) by rw[←hex];exact hy)
 have hb:Function.Surjective (Ideal.Quotient.factorₐ k hB).toLinearMap:=
  Ideal.Quotient.factor_surjective hB
 let _:Module.Finite k (R ⧸ B):=thick_finite A x N
 let _:Module.Finite k (R ⧸ L):=thick_finite I x (N+t)
 let _:Module.Finite k (R ⧸ L.colon {g}):=Module.Finite.of_surjective _ hb
 have hker:=(Submodule.finrank_mono he).trans
  (v.finrank_range_le.trans (LinearMap.finrank_le_finrank_of_surjective hb))
 have hr:=q.finrank_range_add_finrank_ker
 rw[LinearMap.range_eq_top.mpr (Ideal.Quotient.factor_surjective (show L≤L⊔Ideal.span {g} from le_sup_left)),finrank_top] at hr
 have hl:L⊔Ideal.span {g}=I⊔Ideal.span {g}⊔thick x (N+t+1):=sup_right_comm _ _ _
 unfold localSize
 rw[←hl]
 exact hr.ge.trans (Nat.add_le_add_left hker _)
theorem volume_step(I A:Ideal R)(g:R)(T:Finset (σ→k))(N t:ℕ)
  (ha:A≤I.colon {g})(hg:∀x∈T,g∈thick x t):
  volume I T (N+t)≤volume (I⊔Ideal.span {g}) T (N+t)+volume A T N:=by
 rw[volume,volume,volume,←sum_add_distrib]
 exact sum_le_sum fun x hx=>local_step I A g x N t ha (hg x hx)
theorem volume_subadd(I:Ideal R)(g:R)(T:Finset (σ→k))(N:ℕ):
  volume I T N≤volume (I⊔Ideal.span {g}) T N+volume (I.colon {g}) T N:=
 volume_step I _ g T N 0 le_rfl (fun _ _=>in_thick.mpr fun _ h=>by omega)
end Koala73.Geometry
end
end
end GroupLegacyPart002

section GroupLegacyPart003
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.


section
set_option autoImplicit false
section
set_option maxHeartbeats 700000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry
open MvPolynomial Finset Filter
open scoped Classical
variable{σ k:Type*} [Field k]
local notation "R" => MvPolynomial σ k
theorem thick_pow(x:σ→k)(n:ℕ):thick x 1^n≤thick x n:=by
 induction n with
 | zero=>intro f _;exact in_thick.mpr fun _ h=>by omega
 | succ n ih=>
  rw[pow_succ,Ideal.mul_le]
  exact fun _ ha _ hb=>thick_mul (ih ha) hb
theorem thick_apart(I:Ideal R){x y:σ→k}(hne:x≠y)(n:ℕ):
  IsCoprime (I⊔thick x n) (I⊔thick y n):=by
 obtain⟨j,hj⟩:=Function.ne_iff.mp hne
 let g:R:=(X j-C (x j))*C (y j-x j)⁻¹
 have hx:g∈thick x 1:=thick_one.mpr (by simp[g])
 have hy:1-g∈thick y 1:=
  thick_one.mpr (by simp[g,mul_inv_cancel₀ (sub_ne_zero.mpr hj.symm)])
 have hh:IsCoprime (thick x 1) (thick y 1):=by
  apply Ideal.isCoprime_iff_sup_eq.mpr
  apply(Ideal.eq_top_iff_one _).mpr
  simpa using Submodule.add_mem_sup hx hy
 have hp:IsCoprime (thick x 1^n) (thick y 1^n):=hh.pow
 rw[Ideal.isCoprime_iff_sup_eq,eq_top_iff,←Ideal.isCoprime_iff_sup_eq.mp hp]
 exact sup_le_sup ((thick_pow x n).trans le_sup_right) ((thick_pow y n).trans le_sup_right)
theorem localSize_off(I:Ideal R)(x:σ→k)(N:ℕ)(h:x∉zeroLocus k I):
  localSize I x N=0:=by
 have ho:I⊔thick x (N+1)= ⊤ := by
  by_contra hne
  obtain⟨P,hP,hIP⟩:=Ideal.exists_le_maximal _ hne
  have ht:thick x 1≤P:=fun g hg=>hP.isPrime.mem_of_pow_mem (N+1)
   (hIP (Ideal.mem_sup_right (thick_pow x (N+1) (Ideal.pow_mem_pow hg (N+1)))))
  apply h
  intro g hg
  by_contra hh
  let r:=aeval x g
  have hv:1-g*C r⁻¹∈P:=
   ht (thick_one.mpr (by
    rw[map_sub,map_one,map_mul,aeval_C]
    change 1-(aeval x g)*(aeval x g)⁻¹=0
    rw[mul_inv_cancel₀ hh,sub_self]))
  have hu:g*C r⁻¹∈P:=Ideal.mul_mem_right _ _ (hIP (Ideal.mem_sup_left hg))
  have:(1:R)∈P:=by simpa using P.add_mem hv hu
  exact hP.ne_top ((Ideal.eq_top_iff_one _).mpr this)
 rw[localSize,ho]
 exact Module.finrank_zero_of_subsingleton
theorem volume_sites(I:Ideal R)(T:Finset (σ→k))(N:ℕ):
  volume I (sites T I) N=volume I T N:=by
 refine sum_subset (filter_subset _ _) fun x hx hn=>localSize_off I x N ?_
 exact fun he=>hn (mem_filter.mpr ⟨hx,he⟩)
variable[Finite σ]
theorem volume_finite(I:Ideal R)[Module.Finite k (R ⧸ I)](T:Finset (σ→k))(N:ℕ):
  volume I T N≤Module.finrank k (R ⧸ I):=by
 let J:T→Ideal R:=fun x=>I⊔thick x.1 (N+1)
 have hp:Pairwise (Function.onFun IsCoprime J):=fun _ _ he=>
  thick_apart I (fun hx=>he (Subtype.ext hx)) (N+1)
 have hi (x:T):I≤J x:=le_sup_left
 let F:(R ⧸ I) →ₗ[k] ((x:T)→R ⧸ J x):=
  LinearMap.pi fun x=>(Ideal.Quotient.factorₐ k (hi x)).toLinearMap
 have hs:Function.Surjective F:=by
  intro y
  obtain⟨a,rfl⟩:=Ideal.quotientInfToPiQuotient_surj hp y
  obtain⟨g,rfl⟩:=Ideal.Quotient.mk_surjective a
  exact⟨Ideal.Quotient.mk I g,rfl⟩
 let _:∀x:T,Module.Finite k (R ⧸ J x):=fun x=>thick_finite I x.1 N
 have h:=LinearMap.finrank_le_finrank_of_surjective hs
 rw[Module.finrank_pi_fintype] at h
 rw[volume,←sum_coe_sort]
 exact h
theorem volume_dim_zero(I:Ideal R)(hi:dim I=0)(T:Finset (σ→k))(N:ℕ):
  (volume I T N:ℚ)≤(affineHilbertPolynomial I).coeff 0:=by
 let _:=natDegree_affineHilbertPolynomial_eq_zero_iff.mp hi
 rw[affineHilbertPolynomial_eq_C_finrank,Polynomial.coeff_C_zero]
 exact_mod_cast volume_finite I T N
end Koala73.Geometry
end
end
section
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry
open MvPolynomial Finset
open scoped Classical
variable{ι E:Type*} [Field E][Finite ι]

section
theorem diff_int(h:ℚ→ℚ)(n:ℕ)(hi:∀i:ℕ,n≤ i→ ∃a:ℤ,h i= ↑a)
  (d i:ℕ)(hn:n≤ i):∃a:ℤ,((fwdDiff 1)^[d] h) i= ↑a:=by
 induction d generalizing i with
 | zero=>exact hi i hn
 | succ d ih=>
  obtain⟨a,ha⟩:=ih (i+1) (by omega)
  obtain⟨b,hb⟩:=ih i hn
  refine⟨a-b,?_⟩
  rw[Function.iterate_succ_apply',fwdDiff,←Nat.cast_add_one,ha,hb,Int.cast_sub]
theorem degree_one{P:Ideal (RingN ι E)}(hp:P≠ ⊤):1≤affineDegree P:=by
 let H:=affineHilbertPolynomial P
 obtain⟨n,hn⟩:=exists_eval_affineHilbertPolynomial P
 have hi (i:ℕ) (h:n≤ i):∃a:ℤ,Polynomial.eval (i:ℚ) H= ↑a:=
  ⟨(affineHilbertFunction P i:ℤ),by rw[show H=affineHilbertPolynomial P from rfl,hn _ h,Int.cast_natCast]⟩
 obtain⟨a,ha⟩:=diff_int (fun x=>Polynomial.eval x H) n hi H.natDegree n le_rfl
 rw[H.fwdDiff_iter_degree_eq_factorial,Pi.smul_apply,Pi.natCast_apply,smul_eq_mul,mul_comm] at ha
 change affineDegree P=(a:ℚ) at ha
 have hq:=affineDegree_pos hp
 rw[ha] at hq ⊢
 have ht:0<a:=by exact_mod_cast hq
 exact_mod_cast (show(1:ℤ)≤a by omega)
end

section
variable{b:ℕ}{T:Finset (ι→E)}
theorem scaled_cluster{c:ℕ}(hc:0<c)(hb:0<b)(ht:c*b^Nat.card ι<T.card):
  ∃(U:Finset (ι→E)) (P:Ideal (RingN ι E)),U⊆T∧c<U.card∧Cluster b U P:=by
 classical
 let dense (P:Ideal (RingN ι E)):=P.IsPrime ∧
  affineDegree P*(c:ℚ)*(b:ℚ)^dim P<((sites T P).card:ℚ)
 have zero:dense ⊥ := by
  refine⟨inferInstance,?_⟩
  have hsites:sites T ⊥ = T:=filter_true_of_mem (fun x _=>by simp)
  rw[affineDegree_bot,one_mul,dim,natDegree_affineHilbertPolynomial_bot,hsites]
  exact_mod_cast ht
 let D:=fun d=> ∃(P:Ideal (RingN ι E)),dense P∧dim P=d
 have hd:∃d,D d:=⟨_,_,zero,rfl⟩
 obtain⟨P,⟨hp,hm⟩,hmin⟩:=Nat.find_spec hd
 let _:P.IsPrime:=hp
 have hlow:0<dim P:=by
  by_contra! hz
  have hh:=Nat.eq_zero_of_le_zero hz
  obtain⟨hf,hc'⟩:=finite_zeroLocus_and_ncard_le_affineDegree (K:=E) P hh
  have he:(sites T P:Set (ι→E))⊆zeroLocus E P:=
   fun x hx=>(mem_filter.mp hx).2
  have hle:=Set.ncard_le_ncard he hf
  rw[Set.ncard_coe_finset] at hle
  rw[hh,pow_zero,mul_one] at hm
  have hz':1≤(c:ℚ):=by exact_mod_cast hc
  exact not_lt_of_ge (((show((sites T P).card:ℚ)≤_ by exact_mod_cast hle).trans hc').trans
   (le_mul_of_one_le_right (affineDegree_nonneg _) hz')) hm
 have hu:dim P≤Nat.card ι:=by
  rw[hmin,←natDegree_affineHilbertPolynomial_bot (k:=E) (σ:=ι)]
  exact Nat.find_min' hd ⟨_,zero,rfl⟩
 let U:=sites T P
 have sub:U⊆T:=filter_subset _ _
 have hon:∀x∈U,x∈zeroLocus E P:=fun x hx=>(mem_filter.mp hx).2
 have hdg:=degree_one hp.ne_top
 have hbc:1≤(b:ℚ):=by exact_mod_cast hb
 have hcc:1≤(c:ℚ):=by exact_mod_cast hc
 have hu':(c:ℚ)<U.card:=
  lt_of_le_of_lt ((le_mul_of_one_le_left (Nat.cast_nonneg c) hdg).trans
   (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hbc))) hm
 refine⟨U,P,sub,by exact_mod_cast hu',hp,hlow,hu,hon,lt_of_le_of_lt
  (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (affineDegree_nonneg _) hcc)
   (by positivity)) hm,?_⟩
 intro g hg
 have hcut:((vanish U g).card:ℚ)≤g.totalDegree*affineDegree P*((c:ℚ)*(b:ℚ)^(dim P-1)):=by
  have he:(↑(vanish U g):Set (ι→E))=(U:Set _) ∩ {x | aeval x g=0}:=by
   ext x
   exact Finset.mem_filter
  rw[←Set.ncard_coe_finset,he]
  refine ncard_inter_cut_le_of_retained_le 1 hg le_rfl U
   (fun x hx=>⟨hon x hx,by simp⟩) (by positivity) ?_
  intro Q hQ
  have hQp:=(Ideal.mem_retainedMinimalPrimes.mp hQ).1
  have hdim:dim Q+1=dim P:=principalCut_natDegree_affineHilbertPolynomial_add_one hg hQp
  have hsmall:¬ D (dim Q):=Nat.find_min hd (by omega)
  have hQ0:((sites T Q).card:ℚ)≤affineDegree Q*(c:ℚ)*(b:ℚ)^(dim Q):=
   le_of_not_gt fun hx=>hsmall ⟨Q,⟨hQp.isPrime,hx⟩,rfl⟩
  have hsub:(U:Set (ι→E)) ∩ zeroLocus E Q⊆(sites T Q:Set (ι→E)):=
   fun x hx=>mem_filter.mpr ⟨sub hx.1,hx.2⟩
  have hn:=Set.ncard_le_ncard hsub (sites T Q).finite_toSet
  rw[Set.ncard_coe_finset] at hn
  rw[show dim P-1=dim Q by omega]
  rw[←mul_assoc]
  exact le_trans (by exact_mod_cast hn) hQ0
 have hr:(↑(vanish U g).card:ℚ)*b≤(U.card:ℚ)*g.totalDegree:=by
  calc
   _≤(g.totalDegree*affineDegree P*((c:ℚ)*(b:ℚ)^(dim P-1)))*b:=
    mul_le_mul_of_nonneg_right hcut (by positivity)
   _=affineDegree P*(c:ℚ)*(b:ℚ)^dim P*g.totalDegree:=by
    rw[mul_assoc,mul_assoc (c:ℚ),←pow_succ,Nat.sub_add_cancel hlow]
    ring
   _≤_:=mul_le_mul_of_nonneg_right hm.le (by positivity)
 exact_mod_cast hr
end

section
theorem in_vanish{g:RingN ι E}{x:ι→E}{T:Finset (ι→E)}(hx:x∈T)
  (hg:aeval x g=0):x∈vanish T g:=mem_filter.mpr ⟨hx,hg⟩
theorem focus_aux{L:Type} [Field L][DecidableEq L]
  (v:L→Fin 6→ L)(hinj:Function.Injective v){s:Finset L}(hs:(128400*70^6:ℕ)<s.card):
  ∃t⊆s,128400<t.card∧ ∀P:MvPolynomial (Fin 6) L,P.totalDegree≤7 →
   t.card<10*(t.filter fun z=>eval (v z) P=0).card →
   ∀z∈t,eval (v z) P=0:=by
 have ht:128400*70^Nat.card (Fin 6)<(s.image v).card:=by
  rw[card_image_of_injective _ hinj,Nat.card_eq_fintype_card,Fintype.card_fin]
  exact hs
 obtain⟨T,P,ht',hc,h⟩:=scaled_cluster (c:=128400) (b:=70) (T:=s.image v) (by decide) (by decide) ht
 let t:=s.filter fun z=>v z∈T
 have he:t.image v=T:=by
  apply Subset.antisymm
  · intro x hx
    obtain⟨z,hz,rfl⟩:=mem_image.mp hx
    exact(mem_filter.mp hz).2
  intro x hx
  obtain⟨z,hz,rfl⟩:=mem_image.mp (ht' hx)
  exact mem_image.mpr ⟨z,mem_filter.mpr ⟨hz,hx⟩,rfl⟩
 have hsize:t.card=T.card:=by rw[←he,card_image_of_injective _ hinj]
 refine⟨t,filter_subset _ _,by omega,?_⟩
 intro G hg hh z hz
 have hx:v z∈T:=(mem_filter.mp hz).2
 rw[←aeval_eq_eval]
 apply(mem_zeroLocus_iff.mp (h.on _ hx)) G
 by_contra hn
 have hsub:(t.filter fun z=>eval (v z) G=0).image v⊆vanish T G:=by
  intro x hx
  obtain⟨z,hz,rfl⟩:=mem_image.mp hx
  apply in_vanish (mem_filter.mp (mem_filter.mp hz).1).2
  rw[aeval_eq_eval]
  exact(mem_filter.mp hz).2
 have hle:=card_le_card hsub
 rw[card_image_of_injective _ hinj] at hle
 have hf:=(h.cuts G hn).trans (Nat.mul_le_mul_left _ hg)
 omega
end
end Koala73.Geometry
end
end
end
end GroupLegacyPart003

section GroupLegacyPart004
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.


section
set_option autoImplicit true
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace K1_14_2_2_7_4_4_6
noncomputable section
open scoped nonZeroDivisors
theorem finite_quotient{F B:Type} [Field F][CommRing B][IsDedekindDomain B]
  [Algebra F B][Algebra.FiniteType F B](J:Ideal B)(hJ:J≠ ⊥):
  Module.Finite F (B ⧸ J):=by
 apply(Module.finite_iff_krullDimLE_zero F (B ⧸ J)).2
 apply Ideal.krullDimLE_zero_quotient_iff_forall_minimalPrimes_isMaximal.2
 intro P hP
 exact hP.1.1.isMaximal (ne_bot_of_le_ne_bot hJ hP.1.2)
private theorem rank_quot_map{F M N:Type} [Field F][AddCommGroup M][Module F M]
  [AddCommGroup N][Module F N](g:M →ₗ[F] N)(hg:Function.Injective g)
  (U:Submodule F M):
  Module.rank F (N ⧸ U.map g)=Module.rank F (N ⧸ g.range)+Module.rank F (M ⧸ U):=by
 let e:M ≃ₗ[F] g.range:=LinearEquiv.ofInjective g hg
 let eq:(M ⧸ U) ≃ₗ[F] (↥g.range ⧸ U.map g.rangeRestrict):=
  Submodule.Quotient.equiv U _ e rfl
 rw[LinearMap.rank_quot_submodule_map_eq, ←eq.rank_eq]
variable{F A:Type} [Field F][CommRing A][IsDomain A][Algebra F A]
local notation "K" => FractionRing A
local notation "B" => integralClosure A (FractionRing A)
private theorem range_mul_span{R S:Type} [CommRing R][CommRing S][Algebra R S]
  (b:S):(Algebra.lmul R S b).range=(Ideal.span {b}:Ideal S).restrictScalars R:=by
 ext x
 change (∃y,b*y=x)↔x∈Ideal.span {b}
 rw[Ideal.mem_span_singleton]
 exact exists_congr fun _=>eq_comm
private theorem conductor[Module.Finite A B]:
  ∃d:A,d≠0∧ ∀b:B,d•b∈(Algebra.linearMap A B).range:=by
 obtain⟨s,hs⟩:=(Module.Finite.fg_top (R:=A) (M:=B))
 obtain⟨d,hd⟩:=IsLocalization.exist_integer_multiples (nonZeroDivisors A) s
  (algebraMap B K)
 refine⟨d,mem_nonZeroDivisors_iff_ne_zero.mp d.property, ?_⟩
 let m:B →ₗ[A] B:=d.val•LinearMap.id
 have hle:Submodule.span A (↑s:Set B)≤(Algebra.linearMap A B).range.comap m:=by
  apply Submodule.span_le.2
  intro b hb
  obtain⟨a,ha⟩:=hd b hb
  refine⟨a,Subtype.ext ?_⟩
  change algebraMap A K a=algebraMap B K (d.val•b)
  simpa only[Algebra.smul_def,map_mul, ←IsScalarTower.algebraMap_apply A B K] using ha
 rw[hs] at hle
 exact fun b=>hle (Submodule.mem_top (x:=b))
set_option maxHeartbeats 1000000 in
theorem compare_normalization[Algebra.FiniteType F A][Module.Finite A B]
  [IsDedekindDomain B](a:A)(ha:a≠0):
  Module.Finite F (A ⧸ Ideal.span {a}) ∧
   Module.finrank F (A ⧸ Ideal.span {a}) =
    Module.finrank F (B ⧸ Ideal.span {algebraMap A B a}):=by
 let:Algebra.FiniteType F B:=Algebra.FiniteType.trans ‹Algebra.FiniteType F A› inferInstance
 let i:A →ₗ[F] B:=(Algebra.algHom F A B).toLinearMap
 have hi:Function.Injective i:=by
  intro x y h
  exact IsFractionRing.injective A K (congrArg Subtype.val h)
 let U:=i.range
 let b:=algebraMap A B a
 have hb:b≠0:=fun he=>ha (hi (he.trans (map_zero _).symm))
 let g:=Algebra.lmul F B b
 have hg:Function.Injective g:=fun x y h=>mul_left_cancel₀ hb h
 let P:=(Ideal.span {a}:Ideal A).restrictScalars F
 have hmap:P.map i=U.map g:=by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain⟨z,rfl⟩:=Ideal.mem_span_singleton.mp (show y∈Ideal.span {a} from hy)
    exact⟨i z,⟨z,rfl⟩,(map_mul (algebraMap A B) a z).symm⟩
  · rintro ⟨_,⟨z,rfl⟩,rfl⟩
    exact⟨a*z,Ideal.mem_span_singleton.mpr ⟨z,rfl⟩,map_mul (algebraMap A B) a z⟩
 obtain⟨d,hd,hdcon⟩:=conductor (A:=A)
 let u:=Algebra.lmul F B (algebraMap A B d)
 have hu:u.range≤U:=by
  rintro _ ⟨x,rfl⟩
  obtain⟨y,hy⟩:=hdcon x
  exact⟨y,hy.trans (Algebra.smul_def d x)⟩
 have hdB:algebraMap A B d≠0:=fun he=>hd (hi (he.trans (map_zero _).symm))
 have hfd:Module.Finite F (B ⧸ Ideal.span {algebraMap A B d}):=
  finite_quotient _ (by simpa only[ne_eq,Ideal.span_singleton_eq_bot] using hdB)
 have:Module.Finite F (B ⧸ u.range):=by
  rw[show u.range=(Ideal.span {algebraMap A B d}:Ideal B).restrictScalars F
   from range_mul_span _]
  exact hfd
 have:Module.Finite F (B ⧸ U):=
  Module.Finite.of_surjective (Submodule.factor hu) (Submodule.factor_surjective hu)
 have hfb:Module.Finite F (B ⧸ Ideal.span {b}):=
  finite_quotient _ (by simpa only[ne_eq,Ideal.span_singleton_eq_bot] using hb)
 have:Module.Finite F (B ⧸ g.range):=by
  rw[show g.range=(Ideal.span {b}:Ideal B).restrictScalars F from range_mul_span _]
  exact hfb
 have h₁:=rank_quot_map i hi P
 have h₂:=rank_quot_map g hg U
 rw[hmap,h₂] at h₁
 have:Module.Finite F (A ⧸ P):=by
  apply(Module.rank_lt_aleph0_iff).mp
  apply(Cardinal.add_lt_aleph0_iff.mp (_:
   Module.rank F (B ⧸ U)+Module.rank F (A ⧸ P)<Cardinal.aleph0)).2
  rw[←h₁]
  exact Cardinal.add_lt_aleph0 (Module.rank_lt_aleph0 F _) (Module.rank_lt_aleph0 F _)
 refine⟨‹Module.Finite F (A ⧸ P)›, ?_⟩
 have he:=congrArg Cardinal.toNat h₁
 rw[Cardinal.toNat_add (Module.rank_lt_aleph0 F _) (Module.rank_lt_aleph0 F _),
  Cardinal.toNat_add (Module.rank_lt_aleph0 F _) (Module.rank_lt_aleph0 F _)] at he
 have he':Module.finrank F (B ⧸ g.range)+Module.finrank F (B ⧸ U) =
   Module.finrank F (B ⧸ U)+Module.finrank F (A ⧸ P):=he
 have hr:Module.finrank F (A ⧸ P)=Module.finrank F (B ⧸ g.range):=by omega
 rw[show g.range=(Ideal.span {b}:Ideal B).restrictScalars F from range_mul_span _] at hr
 exact hr
end
end K1_14_2_2_7_4_4_6
end
section
namespace FrobeniusLocator
noncomputable section
open Polynomial Finset Matrix
open scoped BigOperators
variable{F ι:Type*} [Field F][Fintype ι][DecidableEq ι]
def locator(x:ι→F)(S:Finset ι):(Polynomial F):=
 ∏i∈S,(X-C (x i))
theorem locator_monic(x:ι→F)(S:Finset ι):(locator x S).Monic:=
 Polynomial.monic_prod_of_monic S _ (fun _ _=>monic_X_sub_C _)
theorem locator_natDegree(x:ι→F)(S:Finset ι):
  (locator x S).natDegree=S.card:=by
 rw[locator,Polynomial.natDegree_prod_of_monic S _ (fun _ _=>monic_X_sub_C _)]
 simp
theorem locator_eval_zero(x:ι→F)(S:Finset ι)(i:ι)(hi:i∈S):
  (locator x S).eval (x i)=0:=by
 simp only[locator,eval_prod,eval_sub,eval_X,eval_C]
 exact Finset.prod_eq_zero hi (sub_self _)
variable(p:ℕ)[ExpChar F p]
end
end FrobeniusLocator
end
section
set_option backward.isDefEq.respectTransparency false
namespace FrobeniusLocator
noncomputable section
open Polynomial Finset Matrix
open scoped BigOperators
variable{F:Type*} [Field F]
local instance decidableMinorDegree (P:Prop):Decidable P:=Classical.propDecidable P
theorem natDegree_det_le_row_sum{c:Type*} [Fintype c][DecidableEq c]
  (M:Matrix c c (Polynomial F))(d:c→ℕ)(hM:∀i j,(M i j).natDegree≤d i):
  M.det.natDegree≤ ∑i,d i:=by
 rw[Matrix.det_apply]
 apply Polynomial.natDegree_sum_le_of_forall_le
 intro σ _
 have hs:(Equiv.Perm.sign σ • ∏i,M (σ i) i).natDegree =
   (∏i,M (σ i) i).natDegree:=by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · rw[h,one_smul]
  · rw[h,Units.neg_smul,one_smul,natDegree_neg]
 rw[hs]
 calc
  _≤ ∑i,(M (σ i) i).natDegree:=Polynomial.natDegree_prod_le _ _
  _≤ ∑i,d (σ i):=Finset.sum_le_sum (fun i _=>hM (σ i) i)
  _= ∑i,d i:=Equiv.sum_comp σ d
variable{ι:Type*} [Fintype ι][DecidableEq ι]
end
end FrobeniusLocator
end
section
namespace FrobeniusLocator
noncomputable section
open Polynomial Finset
variable{F ι:Type*} [Field F][Fintype ι][DecidableEq ι]
def ExtendsOn(x:ι→F)(w:ι→F)(k:ℕ)(S:Finset ι):Prop:=
 ∃P:(Polynomial F),P.degree<k∧ ∀i∈S,P.eval (x i)=w i
end
end FrobeniusLocator
end
end
end GroupLegacyPart004

section GroupLegacyPart005
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.


section
section ZMerged_Fast006
set_option autoImplicit true
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace K1_14_2_2_7_4_1
open scoped Polynomial
open MvPolynomial
private theorem infinite_good_slopes{k A:Type} [Field k][Infinite k]
  [CommRing A][Algebra k A](y v:A)
  (hvar:¬ IsAlgebraic k y∨ ¬ IsAlgebraic k v):
  {t:k | ¬ IsAlgebraic k (y+algebraMap k A t*v)}.Infinite:=by
 apply Set.infinite_of_finite_compl
 apply Set.Subsingleton.finite
 intro t ht u hu
 change ¬ ¬ IsAlgebraic k (y+algebraMap k A t*v) at ht
 change ¬ ¬ IsAlgebraic k (y+algebraMap k A u*v) at hu
 by_contra htu
 have ht':=isAlgebraic_iff_isIntegral.mp (not_not.mp ht)
 have hu':=isAlgebraic_iff_isIntegral.mp (not_not.mp hu)
 have hdiff:IsIntegral k (algebraMap k A (t-u)*v):=by
  convert ht'.sub hu' using 1
  rw[map_sub]
  ring
 have hv:IsIntegral k v:=by
  have h:=(isIntegral_algebraMap (R:=k) (A:=A) (x:=(t-u)⁻¹)).mul hdiff
  rw[←mul_assoc, ←map_mul,inv_mul_cancel₀ (sub_ne_zero.mpr htu),map_one,one_mul] at h
  exact h
 have hy:IsIntegral k y:=by
  have h:=ht'.sub ((isIntegral_algebraMap (R:=k) (A:=A) (x:=t)).mul hv)
  rwa[add_sub_cancel_right] at h
 exact hvar.elim (fun h=>h hy.isAlgebraic) (fun h=>h hv.isAlgebraic)
theorem parameter_injective_of_varying{k A:Type} [Field k][Infinite k]
  [CommRing A][Algebra k A](y v:A)
  (hvar:¬ IsAlgebraic k y∨ ¬ IsAlgebraic k v):
  Function.Injective (MvPolynomial.eval₂Hom (σ:=Fin 2)
   (Polynomial.C.comp (algebraMap k A))
   ![Polynomial.X,Polynomial.C y+Polynomial.X*Polynomial.C v]):=by
 let f:MvPolynomial (Fin 2) k →+* (Polynomial A):=
  MvPolynomial.eval₂Hom (Polynomial.C.comp (algebraMap k A))
   ![Polynomial.X,Polynomial.C y+Polynomial.X*Polynomial.C v]
 apply(injective_iff_map_eq_zero f).mpr
 intro P hP
 let good:Set k:={t | ¬ IsAlgebraic k (y+algebraMap k A t*v)}
 let box:Fin 2→ Set k:= ![good,Set.univ]
 have hbox (i:Fin 2):(box i).Infinite:=by
  fin_cases i
  · exact infinite_good_slopes y v hvar
  · exact Set.infinite_univ
 apply MvPolynomial.funext_set box hbox
 intro a ha
 have ht:a 0∈good:=ha 0 (Set.mem_univ _)
 let intercept:=y+algebraMap k A (a 0)*v
 let fixSlope:MvPolynomial (Fin 2) k →+* (Polynomial k):=
  MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.C (a 0),Polynomial.X]
 have hfix:(Polynomial.aeval intercept).toRingHom.comp fixSlope =
   (Polynomial.evalRingHom (algebraMap k A (a 0))).comp f:=by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp[fixSlope,f]
  · intro i
    fin_cases i
    · simp[fixSlope,f,intercept]
    · simp[fixSlope,f,intercept]
      exact mul_comm _ _
 have hfixP:fixSlope P=0:=by
  apply(transcendental_iff_injective.mp ht)
  change ((Polynomial.aeval intercept).toRingHom.comp fixSlope) P=_
  rw[hfix]
  simp[hP]
 have heval:(Polynomial.evalRingHom (a 1)).comp fixSlope=MvPolynomial.eval a:=by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp[fixSlope]
  · intro i
    fin_cases i<;>simp[fixSlope]
 rw[←heval]
 simp[hfixP]
theorem affine_dimension{k A:Type} [Field k][CommRing A][IsDomain A]
  [Algebra k A][Algebra.FiniteType k A]:
  ∃n:ℕ,ringKrullDim A=(n:WithBot ℕ∞)∧Algebra.trdeg k A=(n:Cardinal):=by
 obtain⟨n,g,hg_inj,hg_fin⟩:=exists_finite_inj_algHom_of_fg k A
 let B:=MvPolynomial (Fin n) k
 let:Algebra B A:=g.toRingHom.toAlgebra
 let:IsScalarTower k B A:=IsScalarTower.of_algHom g
 have:Module.Finite B A:=hg_fin
 have:Algebra.IsIntegral B A:=Algebra.IsIntegral.of_finite B A
 have:FaithfulSMul B A:=(faithfulSMul_iff_algebraMap_injective B A).mpr hg_inj
 have hdim:ringKrullDim B=(n:WithBot ℕ∞):=by
  simp[B,MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
   ringKrullDim_eq_zero_of_field]
 refine⟨n, ?_, ?_⟩
 · apply le_antisymm
   · rw[←hdim]
     apply Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap B A))
     intro a b hab
     exact Ideal.IsIntegral.under_lt_under (R:=B) (show a.asIdeal<b.asIdeal from hab)
   · obtain⟨l,hlen⟩:=Order.le_krullDim_iff.mp hdim.ge
     have:=l.head.isPrime
     have hle:(⊥ : Ideal A).under B≤l.head.asIdeal:=by
      change Ideal.comap (algebraMap B A) ⊥ ≤ l.head.asIdeal
      rw[←RingHom.ker_eq_comap_bot,
       (RingHom.injective_iff_ker_eq_bot _).mp (FaithfulSMul.algebraMap_injective B A)]
      exact bot_le
     obtain⟨P,_,hP,hPhead⟩:=Ideal.exists_ideal_over_prime_of_isIntegral l.head.asIdeal
      (⊥ : Ideal A) hle
     let:P.IsPrime:=hP
     let:P.LiesOver l.head.asIdeal:=⟨hPhead.symm⟩
     obtain⟨L,hL,_,_⟩:=Ideal.exists_ltSeries_of_hasGoingUp l P
     exact Order.le_krullDim_iff.mpr ⟨L,hL.trans hlen⟩
 · have h:=trdeg_add_eq k B (A:=A)
   rw[trdeg_eq_zero (R:=B) (A:=A),add_zero] at h
   simpa[B,MvPolynomial.trdeg_of_isDomain] using h.symm
theorem parameter_field_trdeg(k:Type)[Field k]:
  Algebra.trdeg k (FractionRing (MvPolynomial (Fin 2) k))=2:=by
 let P:=MvPolynomial (Fin 2) k
 let F:=FractionRing P
 have:Algebra.IsAlgebraic P F:=IsLocalization.isAlgebraic _ (nonZeroDivisors P)
 have:FaithfulSMul P F:=(faithfulSMul_iff_algebraMap_injective P F).mpr
  (IsFractionRing.injective P F)
 rw[←trdeg_add_eq k P (A:=F),trdeg_eq_zero (R:=P) (A:=F),add_zero]
 simp[P]
theorem affine_slice_dimension{k E A B:Type}
  [Field k][Field E][CommRing A][CommRing B][IsDomain A][IsDomain B]
  [Algebra k E][Algebra k A][Algebra k B][Algebra E B][IsScalarTower k E B]
  [Algebra.FiniteType k A][Algebra.FiniteType E B]
  (f:(Polynomial A) →ₐ[k] B)(hf:Function.Injective f)
  (hAlg:let:Algebra (Polynomial A) B:=f.toRingHom.toAlgebra;Algebra.IsAlgebraic (Polynomial A) B)
  (hE:Algebra.trdeg k E=2)(d:ℕ)
  (hdim:ringKrullDim A=((d+1:ℕ):WithBot ℕ∞)):
  ringKrullDim B=(d:WithBot ℕ∞):=by
 let:Algebra (Polynomial A) B:=f.toRingHom.toAlgebra
 let:IsScalarTower k (Polynomial A) B:=IsScalarTower.of_algHom f
 have:FaithfulSMul (Polynomial A) B:=(faithfulSMul_iff_algebraMap_injective _ _).mpr hf
 have:Algebra.IsAlgebraic (Polynomial A) B:=hAlg
 obtain⟨n,hdimA,htrdegA⟩:=affine_dimension (k:=k) (A:=A)
 obtain⟨m,hdimB,htrdegB⟩:=affine_dimension (k:=E) (A:=B)
 have hn:n=d+1:=by exact_mod_cast hdimA.symm.trans hdim
 have hSlope:=trdeg_add_eq k A (A:=(Polynomial A))
 rw[htrdegA,Polynomial.trdeg_of_isDomain] at hSlope
 have hSlice:=trdeg_add_eq k (Polynomial A) (A:=B)
 rw[trdeg_eq_zero (R:=(Polynomial A)) (A:=B),add_zero, ←hSlope] at hSlice
 have h:=trdeg_add_eq k E (A:=B)
 rw[hE,htrdegB, ←hSlice] at h
 have hm:(2+m:ℕ)=n+1:=by exact_mod_cast h
 rw[hdimB,show m=d by omega]
end K1_14_2_2_7_4_1
end
section
namespace K1_14_2_2_5_1
noncomputable section
open Polynomial
variable{M E:Type*} [Field M][Field E][Algebra M E]
def genericLine(x y:E):MvPolynomial (Fin 3) M →+* MvPolynomial (Fin 2) E:=
 MvPolynomial.eval₂Hom (MvPolynomial.C.comp (algebraMap M E))
  ![MvPolynomial.X 0,MvPolynomial.X 1,
   MvPolynomial.C x+MvPolynomial.X 0*MvPolynomial.C y]
private theorem algebraic_of_specialization(x y:E)(P:MvPolynomial (Fin 3) M)
  (hP:genericLine x y P=0)(b:Fin 3→M)(hb:MvPolynomial.eval b P≠0):
  IsAlgebraic M (x+algebraMap M E (b 0)*y):=by
 let f:MvPolynomial (Fin 3) M →+* (Polynomial M):=
  MvPolynomial.eval₂Hom C ![C (b 0),C (b 1),X]
 let v:E:=x+algebraMap M E (b 0)*y
 have he:(evalRingHom (b 2)).comp f=MvPolynomial.eval b:=by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp[f]
  · intro i
    fin_cases i<;>simp[f]
 have hf:f P≠0:=by
  intro hz
  apply hb
  rw[←he,RingHom.comp_apply,hz,map_zero]
 let s:MvPolynomial (Fin 2) E →+* E:=
  MvPolynomial.eval ![algebraMap M E (b 0),algebraMap M E (b 1)]
 have hs:(aeval v).toRingHom.comp f=s.comp (genericLine x y):=by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp[f,s,genericLine]
  · intro i
    fin_cases i<;>simp[f,s,genericLine,v]
 refine⟨f P,hf, ?_⟩
 change ((aeval v).toRingHom.comp f) P=0
 rw[hs,RingHom.comp_apply,hP,map_zero]
theorem genericLine_injective[Infinite M](x y:E)
  (ht:¬ (IsAlgebraic M x∧IsAlgebraic M y)):
  Function.Injective (genericLine (M:=M) x y):=by
 classical
 apply(injective_iff_map_eq_zero (genericLine (M:=M) x y)).mpr
 intro P hP
 by_contra hp
 have hex (Q:MvPolynomial (Fin 3) M) (hQ:Q≠0):
   ∃b:Fin 3→M,MvPolynomial.eval b Q≠0:=by
  by_contra! h
  apply hQ
  exact MvPolynomial.funext (fun b=>by rw[h b,map_zero])
 obtain⟨b,hb⟩:=hex P hp
 have hlin:(MvPolynomial.X 0-MvPolynomial.C (b 0):MvPolynomial (Fin 3) M)≠0:=
  fun h=>by
   have he:=congrArg (MvPolynomial.eval ![b 0+1,(0:M),0]) h
   simp at he
 obtain⟨d,hd⟩:=hex (P*(MvPolynomial.X 0-MvPolynomial.C (b 0))) (mul_ne_zero hp hlin)
 have hd':MvPolynomial.eval d P*(d 0-b 0)≠0:=by simpa using hd
 have hdb:=right_ne_zero_of_mul hd'
 have hb_alg:=algebraic_of_specialization x y P hP b hb
 have hd_alg:=algebraic_of_specialization x y P hP d (left_ne_zero_of_mul hd')
 have hdiff:IsAlgebraic M (algebraMap M E (d 0-b 0)*y):=by
  have h:=hd_alg.sub hb_alg
  convert h using 1
  rw[map_sub]
  ring
 have hy:IsAlgebraic M y:=by
  have h:=(isAlgebraic_algebraMap (A:=E) ((d 0-b 0)⁻¹)).mul hdiff
  have hn:algebraMap M E (d 0-b 0)≠0:=
   (map_ne_zero_iff (algebraMap M E) (algebraMap M E).injective).mpr hdb
  rw[map_inv₀, ←mul_assoc,inv_mul_cancel₀ hn,one_mul] at h
  exact h
 have hx:IsAlgebraic M x:=by
  simpa using hb_alg.sub ((isAlgebraic_algebraMap (A:=E) (b 0)).mul hy)
 exact ht ⟨hx,hy⟩
end
end K1_14_2_2_5_1
end
section
set_option autoImplicit false
set_option maxHeartbeats 750000
namespace K1_14_3R_3_1_3_1
section
open scoped BigOperators nonZeroDivisors
open Module
abbrev FrobeniusRing(A:Type) [CommRing A] (p n:ℕ) [ExpChar A p]:=
 (iterateFrobenius A p n).range
def FrobeniusLattices(A:Type)[CommRing A]:Prop:=
 ∀(p n:ℕ) [ExpChar A p] (w:Finset A),
  ∃T:Submodule (FrobeniusRing A p n) A,T.FG∧(w:Set A)⊆T ∧
   ∀(s:FrobeniusRing A p n) (a:A),s≠0→s•a∈T→a∈T
theorem finite_normalization(A K L:Type)[CommRing A][IsDomain A]
  [IsPrincipalIdealRing A][Field K][Field L][Algebra A K][IsFractionRing A K]
  [Algebra K L][Algebra A L][IsScalarTower A K L][FiniteDimensional K L]
  (hA:FrobeniusLattices A):Module.Finite A (integralClosure A L):=by
 classical
 let E:=separableClosure K L
 let B:=integralClosure A L
 let C:=integralClosure A E
 have:IsScalarTower A E L:=IsScalarTower.of_algebraMap_eq fun _=>rfl
 have:Module.Finite A C:=IsIntegralClosure.finite A K E C
 have:IsTorsionFree A E:= .trans_faithfulSMul A K E
 have:Module.Free A C:=IsIntegralClosure.module_free A K E C
 let p:=ringExpChar L
 have:ExpChar L p:=ringExpChar.expChar L
 have hAL:Function.Injective (algebraMap A L):=by
  rw[IsScalarTower.algebraMap_eq A K L]
  exact(algebraMap K L).injective.comp (IsFractionRing.injective A K)
 have:ExpChar A p:=(algebraMap A L).expChar hAL p
 have:ExpChar E p:=(algebraMap E L).expChar (algebraMap E L).injective p
 let n:=IsPurelyInseparable.exponent E L
 let S:=FrobeniusRing A p n
 let σ:A →+* S:=(iterateFrobenius A p n).rangeRestrict
 let e:A ≃+* S:=RingEquiv.ofBijective σ
  ⟨fun _ _ h=>iterateFrobenius_inj A p n (congrArg Subtype.val h),
   (iterateFrobenius A p n).rangeRestrict_surjective⟩
 have:RingHomInvPair (e:A →+* S) (e.symm:S →+* A):=RingHomInvPair.of_ringEquiv e
 have:RingHomInvPair (e.symm:S →+* A) (e:A →+* S):=RingHomInvPair.of_ringEquiv e.symm
 have:IsNoetherianRing S:=isNoetherianRing_of_ringEquiv A e
 let φ:L →+* E:=IsPurelyInseparable.iterateFrobenius E L p (n:=n) le_rfl
 have hφ (b:L):algebraMap E L (φ b)=b^p^n:=
  IsPurelyInseparable.algebraMap_iterateFrobenius E p le_rfl b
 have hmem (b:B):φ b.val∈integralClosure A E:=by
  change IsIntegral A (φ b.val)
  apply(IntermediateField.coe_isIntegral_iff (R:=A)).mp
  change IsIntegral A (algebraMap E L (φ b.val))
  rw[hφ]
  exact(show IsIntegral A b.val from b.property).pow _
 let g:B →+* C:=
  (φ.comp (integralClosure A L).val.toRingHom).codRestrict (integralClosure A E).toSubring hmem
 let f:B →ₛₗ[(e:A →+* S)] C:=
  { g with
    map_smul' a b:=by
     apply Subtype.ext
     apply(algebraMap E L).injective
     change algebraMap E L (φ (a•b.val)) =
      algebraMap E L ((a^p^n)•φ b.val)
     simp only[Algebra.smul_def]
     rw[hφ,mul_pow,map_mul, ←IsScalarTower.algebraMap_apply A E L,map_pow,hφ] }
 have hf:Function.Injective f:=by
  intro b b' hb
  apply Subtype.ext
  apply iterateFrobenius_inj L p n
  change b.val^p^n=b'.val^p^n
  rw[←hφ, ←hφ]
  exact congrArg (fun c:C=>algebraMap E L c.val) hb
 obtain⟨ι,b,hb⟩:=FiniteDimensional.exists_is_basis_integral A K L
 let J:=Module.Free.ChooseBasisIndex A C
 let v:Basis J A C:=Module.Free.chooseBasis A C
 let w (i:ι):B:=⟨b i,hb i⟩
 let r:B →ₛₗ[(e:A →+* S)] (J→ A):=
  (v.equivFun.toLinearMap.restrictScalars S).comp f
 have hr:Function.Injective r:=v.equivFun.injective.comp hf
 let coeffs:=(Finset.univ:Finset (ι×J)).image (fun ij=>r (w ij.1) ij.2)
 obtain⟨T,hT,hcoeffs,hsat⟩:=hA p n coeffs
 have hw (i:ι) (j:J):r (w i) j∈T:=
  hcoeffs (Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,rfl⟩)
 have hr_mem (z:B) (j:J):r z j∈T:=by
  obtain⟨d,hd⟩:=IsLocalization.exist_integer_multiples_of_finite A⁰ (b.repr z.val)
  choose a ha using hd
  have hdenom:(d:A)•z= ∑i,a i•w i:=by
   apply Subtype.ext
   change (d:A)•z.val=(integralClosure A L).val (∑i,a i•w i)
   rw[map_sum]
   calc
    _= ∑i,(b.repr ((d:A)•z.val) i)•b i:=(b.sum_repr _).symm
    _=_:=by
     apply Finset.sum_congr rfl
     intro i _
     have hrepr:b.repr ((d:A)•z.val) i=algebraMap A K (a i):=by
      rw[←IsScalarTower.algebraMap_smul K (d:A) z.val,
       LinearEquiv.map_smul,Finsupp.smul_apply]
      exact(IsScalarTower.algebraMap_smul K (d:A) _).trans (ha i).symm
     rw[hrepr]
     exact IsScalarTower.algebraMap_smul K (a i) (b i)
  have hd0:(e:A →+* S) d≠0:=
   e.map_ne_zero_iff.mpr (mem_nonZeroDivisors_iff_ne_zero.mp d.property)
  apply hsat ((e:A →+* S) d) _ hd0
  have h:=congrFun (congrArg r hdenom) j
  simp only[map_smulₛₗ,map_sum,Pi.smul_apply,Finset.sum_apply] at h
  rw[h]
  exact Submodule.sum_mem T (fun i _=>T.smul_mem _ (hw i j))
 have:Module.Finite S T:=Module.Finite.of_fg hT
 let q:B →ₛₗ[(e:A →+* S)] (J→T):=
  { toFun:=fun z j=>⟨r z j,hr_mem z j⟩
    map_add':=fun a b=>by
     ext j
     exact congrFun (map_add r a b) j
    map_smul':=fun a b=>by
     ext j
     exact congrFun (map_smulₛₗ r a b) j }
 apply Module.Finite.of_injective q
 intro a b hab
 exact hr (funext fun j=>congrArg (fun u:J→T=>(u j:A)) hab)
end
section
open Polynomial
open scoped Polynomial
theorem polynomial_frobenius_lattices(k:Type)[Field k]:FrobeniusLattices (Polynomial k):=by
 classical
 intro p n _ w
 have:ExpChar k p:=Polynomial.C.expChar Polynomial.C_injective p
 let R:=(iterateFrobenius k p n).fieldRange
 let S:=FrobeniusRing (Polynomial k) p n
 let D:=w.biUnion fun a=>a.coeffs
 let K:=IntermediateField.adjoin R (D:Set k)
 let f:K →+* k:=K.subtype
 have hr (a:k):IsIntegral R a:=by
  apply IsIntegral.of_pow (expChar_pow_pos k p n)
  exact isIntegral_algebraMap (x:=(iterateFrobenius k p n).rangeRestrictField a)
 let V:Subalgebra S (Polynomial k):=
  { (mapRingHom f).range.toSubsemiring with
    algebraMap_mem':=fun s=>by
     obtain⟨a,ha⟩:=s.property
     let g:k →+* K:=(algebraMap R K).comp (iterateFrobenius k p n).rangeRestrictField
     change ∃b:(Polynomial K),b.map f=(s:(Polynomial k))
     refine⟨(expand k (p^n) a).map g, ?_⟩
     rw[Polynomial.map_map]
     change (expand k (p^n) a).map (iterateFrobenius k p n)=(s:(Polynomial k))
     rw[map_iterateFrobenius_expand, ←iterateFrobenius_def,ha] }
 let U:Subalgebra S (Polynomial k):=Algebra.adjoin S (insert X (C '' (D:Set k)))
 have huX:X∈U:=Algebra.subset_adjoin (Set.mem_insert _ _)
 have huC (a:k) (ha:a∈K):C a∈U:=by
  change a∈K.toSubalgebra at ha
  change a∈(IntermediateField.adjoin R (D:Set k)).toSubalgebra at ha
  rw[IntermediateField.adjoin_toSubalgebra_of_isAlgebraic (fun a _=>(hr a).isAlgebraic)] at ha
  induction ha using Algebra.adjoin_induction with
  | mem a ha=>exact Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨a,ha,rfl⟩)
  | algebraMap r=>
   obtain⟨c,hc⟩:=r.property
   have hs:C (r:k)∈(iterateFrobenius (Polynomial k) p n).range:=by
    refine⟨C c, ?_⟩
    rw[iterateFrobenius_def, ←map_pow]
    exact congrArg C hc
   exact U.algebraMap_mem ⟨_,hs⟩
  | add a b _ _ ha hb=>simpa only[map_add] using U.add_mem ha hb
  | mul a b _ _ ha hb=>simpa only[map_mul] using U.mul_mem ha hb
 have hVU:V=U:=by
  apply le_antisymm
  · intro a ha
    obtain⟨b,rfl⟩:∃b:(Polynomial K),b.map f=a:=ha
    induction b using Polynomial.induction_on' with
    | add a b ha hb=>simpa only[Polynomial.map_add] using U.add_mem ha hb
    | monomial i c=>
     rw[Polynomial.map_monomial, ←C_mul_X_pow_eq_monomial]
     exact U.mul_mem (huC c c.property) (U.pow_mem huX i)
  · apply Algebra.adjoin_le
    rintro _ (rfl | ⟨c,hc,rfl⟩)
    · exact⟨X,Polynomial.map_X f⟩
    · exact⟨C ⟨c,IntermediateField.subset_adjoin R _ hc⟩,Polynomial.map_C f⟩
 refine⟨V.toSubmodule, ?_, ?_, ?_⟩
 · rw[hVU]
   apply fg_adjoin_of_finite ((D.finite_toSet.image C).insert X)
   intro a _
   apply IsIntegral.of_pow (expChar_pow_pos (Polynomial k) p n)
   exact isIntegral_algebraMap (x:=(iterateFrobenius (Polynomial k) p n).rangeRestrict a)
 · intro a ha
   change a∈Polynomial.lifts f
   apply(Polynomial.lifts_iff_coeffs_subset_range a).mpr
   intro c hc
   have hD:c∈D:=Finset.mem_biUnion.mpr ⟨a,ha,hc⟩
   exact⟨⟨c,IntermediateField.subset_adjoin R _ hD⟩,rfl⟩
 · intro s a hs0 hs
   change (s:(Polynomial k))*a∈V at hs
   obtain⟨s',hs'⟩:∃s':(Polynomial K),s'.map f=(s:(Polynomial k)):=V.algebraMap_mem s
   obtain⟨b,hb⟩:∃b:(Polynomial K),b.map f=(s:(Polynomial k))*a:=hs
   have hd:s'.map f∣b.map f:=⟨a,by rw[hb,hs']⟩
   obtain⟨a',ha'⟩:=(Polynomial.map_dvd_map' f).mp hd
   refine⟨a', ?_⟩
   change a'.map f=a
   apply mul_left_cancel₀ (show(s:(Polynomial k))≠0 from fun h=>hs0 (Subtype.ext h))
   rw[←hs', ←Polynomial.map_mul, ←ha',hb,hs']
end
end K1_14_3R_3_1_3_1
end
end ZMerged_Fast006
section ZMerged_Fast012
section Merged_Fast012
set_option autoImplicit true
section
namespace K1_13_5_3
noncomputable section
open MvPolynomial
open scoped BigOperators
theorem mem_capped{F:Type*} [Field F](g:MvPolynomial (Fin 2) F){j r:ℕ}
  (hj:g.totalDegree≤j)(hr:g.degreeOf 1≤r):
  g∈restrictCappedDegree (Fin 2) F 1 j r:=by
 intro m hm
 exact⟨(le_totalDegree hm).trans hj,(monomial_le_degreeOf 1 hm).trans hr⟩
theorem capped_cut_card{F:Type*} [Field F]{b c j r:ℕ}
  (hb:0<b)(hc:0<c){g:MvPolynomial (Fin 2) F}
  (hg0:g≠0)(hprime:(Ideal.span {g}).IsPrime)
  (hg:g∈restrictCappedDegree (Fin 2) F 1 j r)
  {q:MvPolynomial (Fin 2) F}(hq:q∈restrictCappedDegree (Fin 2) F 1 b c)
  (hproper:q∉Ideal.span {g})(S:Finset (Fin 2→F))
  (hS:∀x∈S,aeval x g=0∧aeval x q=0):
  S.card≤cappedDegreeMixedVolume j r b c:=by
 classical
 let E:=cappedDegreeExponents (Fin 2) 1 b c
 let φ:=monomialMap F E
 let P:=(Ideal.span {g}).comap φ
 have hq':q∈restrictSupport F E:=by simpa only[restrictCappedDegree,E] using hq
 let cut:=monomialLift q hq'
 let T:=S.image (monomialPoint E)
 have hφ:Function.Surjective φ:=monomialMap_cappedDegreeExponents_surjective hb hc
 have hE:=single_mem_cappedDegreeExponents (σ:=Fin 2) (i:=1) hb hc
 have hcut_map:φ cut=q:=monomialMap_monomialLift q hq'
 have:P.IsPrime:=hprime.comap φ.toRingHom
 have hdim:(affineHilbertPolynomial P).natDegree=1:=by
  have h:=natDegree_affineHilbertPolynomial_comap_span_singleton_add_one_of_surjective
   φ hφ hg0 hprime.ne_top
  rw[Nat.card_eq_fintype_card,Fintype.card_fin] at h
  change (affineHilbertPolynomial P).natDegree+1=2 at h
  omega
 have hcut:cut∉P:=by
  change φ cut∉Ideal.span {g}
  rw[hcut_map]
  exact hproper
 have hT:∀z∈T,z∈zeroLocus F P∧aeval z cut=0:=by
  intro z hz
  obtain⟨x,hx,rfl⟩:=Finset.mem_image.mp hz
  constructor
  · rw[monomialPoint_mem_zeroLocus_comap_iff hE]
    simpa[zeroLocus_span] using (hS x hx).1
  · rw[aeval_monomialPoint]
    change aeval x (φ cut)=0
    rw[hcut_map]
    exact(hS x hx).2
 have h:=ncard_inter_cut_le_of_retained_le (P:=P) (1:MvPolynomial E F) hcut
  (totalDegree_monomialLift_le_one q hq') T
  (fun z hz=>⟨(hT z hz).1,by simp⟩) (c:=1) zero_le_one (by
   intro Q hQ
   have hm:=(Ideal.mem_retainedMinimalPrimes.mp hQ).1
   have hz:=principalCut_natDegree_affineHilbertPolynomial_add_one hcut hm
   rw[hdim] at hz
   obtain⟨hf,hbound⟩:=finite_zeroLocus_and_ncard_le_affineDegree (K:=F) Q (by omega)
   rw[mul_one]
   have hcard:=Set.ncard_le_ncard (s:=(T:Set (E→F)) ∩ zeroLocus F Q)
    Set.inter_subset_right hf
   exact le_trans (by exact_mod_cast hcard) hbound)
 have hset:(T:Set (E→F)) ∩ {z | aeval z cut=0}=T:=
  Set.inter_eq_left.mpr (fun z hz=>(hT z hz).2)
 rw[hset,Set.ncard_coe_finset,Nat.cast_one,one_mul,mul_one] at h
 change ((S.image (monomialPoint E)).card:ℚ)≤affineDegree P at h
 rw[Finset.card_image_of_injective _ (monomialPoint_injective hE)] at h
 exact_mod_cast h.trans (affineDegree_comap_cappedDegree_span_singleton_le hb hc hg0 hg)
end
end K1_13_5_3
end
section
set_option autoImplicit false
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace K1_11
noncomputable section
open MvPolynomial Finset
variable{F:Type*} [Field F]
theorem eq_zero_of_many_contacts{ι:Type*}(S:Finset ι)(x:ι→F)
  (hx:Function.Injective x)(m:ℕ)(Q:Polynomial F)
  (hcontact:∀i∈S,(Polynomial.X-Polynomial.C (x i))^m∣Q)
  (hdeg:Q.natDegree<m*S.card):Q=0:=by
 classical
 by_contra hQ
 have hp:(∏i∈S,(Polynomial.X-Polynomial.C (x i))^m)∣Q:=by
  apply Finset.prod_dvd_of_coprime
  · intro i hi j hj hij
    exact(Polynomial.pairwise_coprime_X_sub_C hx hij).pow
  · exact hcontact
 have hd:=Polynomial.natDegree_le_of_dvd hp hQ
 have hne:∀i∈S,(Polynomial.X-Polynomial.C (x i))^m≠0:=by
  intro i hi
  exact pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)
 rw[Polynomial.natDegree_prod _ _ hne] at hd
 simp only[Polynomial.natDegree_pow,Polynomial.natDegree_X_sub_C,Nat.mul_one,
  Finset.sum_const,smul_eq_mul] at hd
 nlinarith
end
end K1_11
end
section
set_option maxHeartbeats 1000000
section
namespace K1_14
noncomputable section
open MvPolynomial Finset
variable{F:Type*} [Field F]
def graphExponent(p:ℕ)(e:Fin 2 →₀ ℕ):ℕ:=e 0+p*e 1
def frobeniusGraph(p:ℕ):MvPolynomial (Fin 2) F →ₐ[F] Polynomial F:=
 aeval ![Polynomial.X,Polynomial.X^p]
theorem graphExponent_injOn(p:ℕ)(hp:0<p):
  Set.InjOn (graphExponent p) {e:Fin 2 →₀ ℕ | e 0<p}:=by
 intro e he f hf h
 have hm:=congrArg (fun n:ℕ=>n%p) h
 simp only[graphExponent,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt he,Nat.mod_eq_of_lt hf] at hm
 have hmul:p*e 1=p*f 1:=by unfold graphExponent at h;omega
 have h1:e 1=f 1:=Nat.eq_of_mul_eq_mul_left hp hmul
 ext i
 fin_cases i<;>assumption
theorem frobeniusGraph_monomial(p:ℕ)(e:Fin 2 →₀ ℕ)(a:F):
  frobeniusGraph p (monomial e a)=Polynomial.monomial (graphExponent p e) a:=by
 rw[frobeniusGraph,aeval_monomial]
 simp[Finsupp.prod_fintype,Fin.prod_univ_succ,graphExponent,←pow_mul,←pow_add,Polynomial.C_mul_X_pow_eq_monomial]
theorem frobeniusGraph_coeff(p:ℕ)(hp:0<p)(Q:MvPolynomial (Fin 2) F)
  (hdegree:Q.degreeOf 0<p)(e:Fin 2 →₀ ℕ)(he:e∈Q.support):
  (frobeniusGraph p Q).coeff (graphExponent p e)=Q.coeff e:=by
 classical
 have hex:frobeniusGraph p Q=∑f∈Q.support,Polynomial.monomial (graphExponent p f) (Q.coeff f):=by
  conv_lhs=>rw[Q.as_sum]
  simp only[map_sum,frobeniusGraph_monomial]
 rw[hex,Polynomial.finsetSum_coeff]
 trans ((Polynomial.monomial (graphExponent p e) (Q.coeff e)).coeff (graphExponent p e))
 · apply Finset.sum_eq_single_of_mem e he
   intro f hf hfe
   rw[Polynomial.coeff_monomial,Finsupp.single_apply,ite_eq_right]
   intro h
   apply hfe
   apply graphExponent_injOn p hp
   · exact(le_degreeOf_of_mem_support 0 hf).trans_lt hdegree
   · exact(le_degreeOf_of_mem_support 0 he).trans_lt hdegree
   · exact h
 · simp
theorem frobeniusGraph_ne_zero(p:ℕ)(hp:0<p)(Q:MvPolynomial (Fin 2) F)
  (hQ:Q≠0)(hdegree:Q.degreeOf 0<p):frobeniusGraph p Q≠0:=by
 obtain⟨e,he⟩:=support_nonempty.mpr hQ
 intro hz
 have hh:=frobeniusGraph_coeff p hp Q hdegree e he
 rw[hz,Polynomial.coeff_zero] at hh
 exact(mem_support_iff.mp he) hh.symm
theorem frobeniusGraph_degree(p a b:ℕ)(Q:MvPolynomial (Fin 2) F)
  (hA:Q.degreeOf 0≤a)(hB:Q.degreeOf 1≤b):
  (frobeniusGraph p Q).natDegree≤a+p*b:=by
 apply(natDegree_aeval_le_weightedTotalDegree ![Polynomial.X,Polynomial.X^p] Q).trans
 apply Finset.sup_le
 intro e he
 have h0:=(le_degreeOf_of_mem_support 0 he).trans hA
 have h1:=(le_degreeOf_of_mem_support 1 he).trans hB
 simp[Finsupp.weight_apply,Finsupp.sum_fintype,Fin.sum_univ_succ,smul_eq_mul]
 nlinarith
theorem frobenius_coefficient_exception_count(p a b:ℕ)(hp:0<p)
  (Q:MvPolynomial (Fin 2) F)(hQ:Q≠0)(hA:Q.degreeOf 0≤a)(ha:a<p)
  (hB:Q.degreeOf 1≤b)(Γ:Finset F)
  (hΓ:∀γ∈Γ,MvPolynomial.eval ![γ,γ^p] Q=0):Γ.card≤a+p*b:=by
 have hn:=frobeniusGraph_ne_zero p hp Q hQ (hA.trans_lt ha)
 have hcard:Γ.card≤(frobeniusGraph p Q).natDegree:=by
  apply Polynomial.card_le_degree_of_subset_roots
  intro γ hγ
  apply(Polynomial.mem_roots hn).mpr
  have he:(frobeniusGraph p Q).eval γ=MvPolynomial.eval ![γ,γ^p] Q:=by
   have hmap:(Polynomial.evalRingHom γ).comp (frobeniusGraph (F:=F) p).toRingHom=
     MvPolynomial.eval ![γ,γ^p]:=by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp[frobeniusGraph]
    · intro i
      fin_cases i<;>simp[frobeniusGraph]
   exact RingHom.congr_fun hmap Q
  change (frobeniusGraph p Q).eval γ=0
  rw[he]
  exact hΓ γ hγ
 exact hcard.trans (frobeniusGraph_degree p a b Q hA hB)
end
end K1_14
end
section
namespace K1_10
noncomputable section
open MvPolynomial Finset
variable{F:Type*} [Field F]
def graphExponent(p:ℕ)(e:Fin 2 →₀ ℕ):ℕ:=e 0+p*e 1
def frobeniusGraph(p:ℕ):MvPolynomial (Fin 2) F →ₐ[F] Polynomial F:=
 aeval ![Polynomial.X,Polynomial.X^p]
theorem graphExponent_injOn(p:ℕ)(hp:0<p):
  Set.InjOn (graphExponent p) {e:Fin 2 →₀ ℕ | e 0<p}:=by
 intro e he f hf h
 have hm:=congrArg (fun n:ℕ=>n%p) h
 simp only[graphExponent,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt he,Nat.mod_eq_of_lt hf] at hm
 have hmul:p*e 1=p*f 1:=by unfold graphExponent at h;omega
 have h1:e 1=f 1:=Nat.eq_of_mul_eq_mul_left hp hmul
 ext i
 fin_cases i<;>assumption
theorem frobeniusGraph_monomial(p:ℕ)(e:Fin 2 →₀ ℕ)(a:F):
  frobeniusGraph p (monomial e a)=Polynomial.monomial (graphExponent p e) a:=by
 rw[frobeniusGraph,aeval_monomial]
 simp[Finsupp.prod_fintype,Fin.prod_univ_succ,graphExponent,←pow_mul,←pow_add,Polynomial.C_mul_X_pow_eq_monomial]
theorem frobeniusGraph_coeff(p:ℕ)(hp:0<p)(Q:MvPolynomial (Fin 2) F)
  (hdegree:Q.degreeOf 0<p)(e:Fin 2 →₀ ℕ)(he:e∈Q.support):
  (frobeniusGraph p Q).coeff (graphExponent p e)=Q.coeff e:=by
 classical
 have hex:frobeniusGraph p Q=∑f∈Q.support,Polynomial.monomial (graphExponent p f) (Q.coeff f):=by
  conv_lhs=>rw[Q.as_sum]
  simp only[map_sum,frobeniusGraph_monomial]
 rw[hex,Polynomial.finsetSum_coeff]
 trans ((Polynomial.monomial (graphExponent p e) (Q.coeff e)).coeff (graphExponent p e))
 · apply Finset.sum_eq_single_of_mem e he
   intro f hf hfe
   have hdistinct:graphExponent p f≠graphExponent p e:=by
    intro h
    apply hfe
    apply graphExponent_injOn p hp
    · exact(le_degreeOf_of_mem_support 0 hf).trans_lt hdegree
    · exact(le_degreeOf_of_mem_support 0 he).trans_lt hdegree
    · exact h
   simp[Polynomial.coeff_monomial,hdistinct]
 · simp
theorem frobeniusGraph_ne_zero(p:ℕ)(hp:0<p)(Q:MvPolynomial (Fin 2) F)
  (hQ:Q≠0)(hdegree:Q.degreeOf 0<p):frobeniusGraph p Q≠0:=by
 obtain⟨e,he⟩:=support_nonempty.mpr hQ
 intro hz
 have hh:=frobeniusGraph_coeff p hp Q hdegree e he
 rw[hz,Polynomial.coeff_zero] at hh
 exact(mem_support_iff.mp he) hh.symm
theorem frobeniusGraph_degree(p a b:ℕ)(Q:MvPolynomial (Fin 2) F)
  (hA:Q.degreeOf 0≤a)(hB:Q.degreeOf 1≤b):
  (frobeniusGraph p Q).natDegree≤a+p*b:=by
 apply(natDegree_aeval_le_weightedTotalDegree ![Polynomial.X,Polynomial.X^p] Q).trans
 apply Finset.sup_le
 intro e he
 have h0:=(le_degreeOf_of_mem_support 0 he).trans hA
 have h1:=(le_degreeOf_of_mem_support 1 he).trans hB
 simp[Finsupp.weight_apply,Finsupp.sum_fintype,Fin.sum_univ_succ,smul_eq_mul]
 nlinarith
theorem frobenius_coefficient_exception_count(p a b:ℕ)(hp:0<p)
  (Q:MvPolynomial (Fin 2) F)(hQ:Q≠0)(hA:Q.degreeOf 0≤a)(ha:a<p)
  (hB:Q.degreeOf 1≤b)(Γ:Finset F)
  (hΓ:∀γ∈Γ,MvPolynomial.eval ![γ,γ^p] Q=0):Γ.card≤a+p*b:=by
 have hn:=frobeniusGraph_ne_zero p hp Q hQ (hA.trans_lt ha)
 have hcard:Γ.card≤(frobeniusGraph p Q).natDegree:=by
  apply Polynomial.card_le_degree_of_subset_roots
  intro γ hγ
  apply(Polynomial.mem_roots hn).mpr
  have he:(frobeniusGraph p Q).eval γ=MvPolynomial.eval ![γ,γ^p] Q:=by
   have hmap:(Polynomial.evalRingHom γ).comp (frobeniusGraph (F:=F) p).toRingHom=
     MvPolynomial.eval ![γ,γ^p]:=by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp[frobeniusGraph]
    · intro i
      fin_cases i<;>simp[frobeniusGraph]
   exact RingHom.congr_fun hmap Q
  change (frobeniusGraph p Q).eval γ=0
  rw[he]
  exact hΓ γ hγ
 exact hcard.trans (frobeniusGraph_degree p a b Q hA hB)
end
end K1_10
end
end
end
namespace K1_14_2_2_4_4
noncomputable section
open IsLocalRing
section
theorem linear_length{R:Type*} [CommRing R][IsLocalRing R][IsNoetherianRing R]
  {x f g:R}{n:ℕ}(hx:x∈maximalIdeal R)
  (hd:1<(maximalIdeal R).height)
  (hf:f∈(maximalIdeal R)^n⊔Ideal.span {x})
  (hg:g∈(maximalIdeal R)^n⊔Ideal.span {x}):
  (n:ℕ∞)≤Module.length R (R ⧸ Ideal.span {f,g}):=by
 let m:=maximalIdeal R
 let A:Ideal R:=Ideal.span {x}
 let J (i:ℕ):=A⊔m^i
 have hno (i:ℕ):¬ m^i≤A:=by
  intro h
  have hmin:m∈A.minimalPrimes:=by
   refine⟨⟨inferInstance,(Ideal.span_singleton_le_iff_mem m).mpr hx⟩, ?_⟩
   intro P hP _
   exact fun z hz=>hP.1.mem_of_pow_mem i (hP.2 (h (Ideal.pow_mem_pow hz i)))
  let _:A.IsPrincipal:=⟨⟨x,rfl⟩⟩
  exact(not_le_of_gt hd)
   (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes_of_isLocalRing A hmin)
 have hstep (i:ℕ):J (i+1)<J i:=by
  refine lt_of_le_of_ne (sup_le_sup_left (Ideal.pow_le_pow_right (Nat.le_succ i)) _) ?_
  intro he
  apply hno i
  apply Submodule.le_of_le_smul_of_le_jacobson_bot (I:=m) (IsNoetherian.noetherian _)
  · exact(IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge
  · change m^i≤A⊔m•m^i
    rw[smul_eq_mul, ←pow_succ']
    change m^i≤J (i+1)
    rw[he]
    exact le_sup_right
 have hlength (i:ℕ):(i:ℕ∞)≤Order.coheight (J i:Submodule R R):=by
  induction i with
  | zero=>simp
  | succ i ih=>
    rw[Nat.cast_succ]
    exact(add_le_add_left ih 1).trans
     (Order.coheight_add_one_le (show(J (i+1):Submodule R R)<J i from hstep i))
 rw[Module.length_quotient]
 apply(hlength n).trans
 apply Order.coheight_anti
 apply Ideal.span_le.mpr
 simpa[J,A,m,Set.insert_subset_iff,Set.singleton_subset_iff,sup_comm] using And.intro hf hg
def triangle:ℕ→ℕ
 | 0=>0
 | k+1=>triangle k+(k+1)
private theorem two_mul_triangle(k:ℕ):2*triangle k=k*(k+1):=by
 induction k with
 | zero=>rfl
 | succ k ih=>
   change 2*(triangle k+(k+1))=(k+1)*(k+1+1)
   nlinarith
private theorem triangle_truncation(k:ℕ):
  triangle (k+k+1)=(k+1)^2+(triangle k+triangle k):=by
 have h:=two_mul_triangle k
 have H:=two_mul_triangle (k+k+1)
 nlinarith
def multiplyToQuotient{R:Type*} [CommRing R](A B:Ideal R)(x:R)
  (hx:∀r∈A,r*x∈B):(R ⧸ A) →ₗ[R] (R ⧸ B):=
 A.liftQ ((LinearMap.id:R →ₗ[R] R).smulRight (Ideal.Quotient.mk B x)) (by
  intro r hr
  simpa[Algebra.smul_def, ←map_mul,Ideal.Quotient.eq_zero_iff_mem] using hx r hr)
theorem multiplyToQuotient_mk{R:Type*} [CommRing R](A B:Ideal R)(x:R)
  (hx:∀r∈A,r*x∈B)(r:R):
  multiplyToQuotient A B x hx (Ideal.Quotient.mk A r)=Ideal.Quotient.mk B (r*x):=by
 change r•Ideal.Quotient.mk B x=_
 simp[Algebra.smul_def]
theorem square_length_of_hilbert{R:Type*} [CommRing R](m:Ideal R)
  (hh:∀i,Module.length R (R ⧸ m^i)=(triangle i:ℕ∞))
  {f g:R}{n:ℕ}(hn:0<n)(hf:f∈m^n)(hg:g∈m^n):
  (↑(n^2:ℕ):ℕ∞)≤Module.length R (R ⧸ Ideal.span {f,g}):=by
 obtain⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hn.ne'
 let T:=m^(k+k+1)
 let J:Ideal R:=Ideal.span {f,g}
 have hmul (x:R) (hx:x∈m^(k+1)) (r:R) (hr:r∈m^k):
   r*x∈T:=by
  have h:=Ideal.mul_mem_mul hr hx
  rwa[←pow_add, ←Nat.add_assoc] at h
 let F:=multiplyToQuotient (m^k) T f (hmul f hf)
 let G:=multiplyToQuotient (m^k) T g (hmul g hg)
 let H:=LinearMap.coprod F G
 let q:=Submodule.factor (show(T:Submodule R R)≤T⊔J from le_sup_left)
 have hker:LinearMap.ker q=LinearMap.range H:=by
  ext z
  obtain⟨z,rfl⟩:=Ideal.Quotient.mk_surjective z
  change Ideal.Quotient.mk (T⊔J) z=0↔Ideal.Quotient.mk T z∈LinearMap.range H
  rw[Ideal.Quotient.eq_zero_iff_mem]
  constructor
  · rintro hz
    obtain⟨a,ha,b,hb,rfl⟩:=Submodule.mem_sup.mp hz
    obtain⟨c,d,rfl⟩:=Ideal.mem_span_pair.mp hb
    refine⟨(Ideal.Quotient.mk _ c,Ideal.Quotient.mk _ d), ?_⟩
    simp[H,F,G,multiplyToQuotient_mk,map_add,
     Ideal.Quotient.eq_zero_iff_mem.mpr ha]
  · rintro ⟨⟨c,d⟩,he⟩
    obtain⟨c,rfl⟩:=Ideal.Quotient.mk_surjective c
    obtain⟨d,rfl⟩:=Ideal.Quotient.mk_surjective d
    have he':Ideal.Quotient.mk T (c*f+d*g)=Ideal.Quotient.mk T z:=by
     simpa[H,F,G,multiplyToQuotient_mk,map_add] using he
    rw[Ideal.Quotient.eq] at he'
    have hz:z=(-(c*f+d*g-z))+(c*f+d*g):=by ring
    rw[hz]
    exact(T⊔J).add_mem (Ideal.mem_sup_left (T.neg_mem he'))
     (Ideal.mem_sup_right (Ideal.mem_span_pair.mpr ⟨c,d,rfl⟩))
 have hq:=Module.length_eq_add_of_exact (LinearMap.ker q).subtype q
  (Submodule.subtype_injective _) (Submodule.factor_surjective _)
  (LinearMap.exact_subtype_ker_map q)
 have hsmall:=Module.length_le_of_surjective H.rangeRestrict H.surjective_rangeRestrict
 rw[←hker,Module.length_prod,hh] at hsmall
 have hsum:(↑((k+1)^2:ℕ):ℕ∞)+((triangle k:ℕ∞)+triangle k) ≤
   Module.length R (R ⧸ (T⊔J:Ideal R))+((triangle k:ℕ∞)+triangle k):=by
  rw[←Nat.cast_add, ←Nat.cast_add, ←triangle_truncation, ←hh]
  change Module.length R (R ⧸ T)≤_
  rw[hq,Nat.cast_add,add_comm (Module.length R ↥(LinearMap.ker q))]
  exact add_le_add_right hsmall _
 exact((ENat.add_le_add_iff_right (by rw[←Nat.cast_add];exact ENat.natCast_ne_top _)).mp hsum).trans
  (Module.length_le_of_surjective (Submodule.factor (show J≤T⊔J from le_sup_right))
   (Submodule.factor_surjective _))
end
section
private theorem length_of_colon{R:Type*} [CommRing R](A B:Ideal R)(x:R)
  (h:∀r,r*x∈B↔r∈A):
  Module.length R (R ⧸ B) =
   Module.length R (R ⧸ A)+Module.length R (R ⧸ (B⊔Ideal.span {x}:Ideal R)):=by
 let f:=multiplyToQuotient A B x (fun r hr=>(h r).mpr hr)
 let q:=Submodule.factor (show(B:Submodule R R)≤B⊔Ideal.span {x} from le_sup_left)
 have hfi:Function.Injective f:=by
  apply(LinearMap.ker_eq_bot).mp
  apply eq_bot_iff.mpr
  intro u hu
  obtain⟨u,rfl⟩:=Ideal.Quotient.mk_surjective u
  change f (Ideal.Quotient.mk A u)=0 at hu
  rw[show f (Ideal.Quotient.mk A u)=Ideal.Quotient.mk B (u*x) from
   multiplyToQuotient_mk _ _ _ _ _,Ideal.Quotient.eq_zero_iff_mem] at hu
  change Ideal.Quotient.mk A u=0
  exact Ideal.Quotient.eq_zero_iff_mem.mpr ((h u).mp hu)
 have hqf:Function.Exact f q:=by
  apply LinearMap.exact_iff.mpr
  ext u
  obtain⟨u,rfl⟩:=Ideal.Quotient.mk_surjective u
  change Ideal.Quotient.mk (B⊔Ideal.span {x}) u=0↔
   Ideal.Quotient.mk B u∈LinearMap.range f
  rw[Ideal.Quotient.eq_zero_iff_mem]
  constructor
  · rintro hu
    obtain⟨a,ha,b,hb,rfl⟩:=Submodule.mem_sup.mp hu
    obtain⟨c,rfl⟩:=Ideal.mem_span_singleton.mp hb
    refine⟨Ideal.Quotient.mk A c, ?_⟩
    simp[f,multiplyToQuotient_mk,map_add,Ideal.Quotient.eq_zero_iff_mem.mpr ha,mul_comm]
  · rintro ⟨z,hz⟩
    obtain⟨z,rfl⟩:=Ideal.Quotient.mk_surjective z
    have hz':=Ideal.Quotient.eq.mp
     (hz.symm.trans (multiplyToQuotient_mk A B x (fun r hr=>(h r).mpr hr) z))
    have hs:=(B⊔Ideal.span {x}).add_mem (Ideal.mem_sup_left hz')
     (Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨z,mul_comm _ _⟩))
    rwa[sub_add_cancel] at hs
 exact Module.length_eq_add_of_exact f q hfi (Submodule.factor_surjective _) hqf
private theorem power_decompose{R:Type*} [CommRing R]
  {m X Y:Ideal R}(h:m=X⊔Y)(k:ℕ):
  m^(k+1)=X*m^k⊔Y^(k+1):=by
 have hX:X≤ m:=h ▸ le_sup_left
 have hY:Y≤ m:=h ▸ le_sup_right
 induction k with
 | zero=>simpa using h
 | succ k ih=>
   apply le_antisymm
   · calc
      m^(k+1+1)=X*m^(k+1)⊔Y*m^(k+1):=by
       rw[pow_succ']
       exact(congrArg (fun I=>I*m^(k+1)) h).trans (Ideal.sup_mul _ _ _)
      _=X*m^(k+1)⊔(Y*(X*m^k)⊔Y^(k+1+1)):=by
       congr 1
       conv_lhs=>rw[ih]
       rw[Ideal.mul_sup, ←pow_succ']
      _≤_:=by
       rw[←sup_assoc]
       apply sup_le_sup_right
       apply sup_le le_rfl
       rw[←mul_assoc,mul_comm Y X,mul_assoc,pow_succ']
       exact Ideal.mul_mono le_rfl (Ideal.mul_mono hY le_rfl)
   · apply sup_le
     · calc
        X*m^(k+1)≤ m*m^(k+1):=Ideal.mul_mono hX le_rfl
        _=m^(k+1+1):=(pow_succ' _ _).symm
     · exact pow_le_pow_left' hY _
private theorem quotient_length_two_generators{R:Type*} [CommRing R][IsLocalRing R]
  [IsDomain R]{x y:R}(hx:x≠0)(hprime:(Ideal.span {x}:Ideal R).IsPrime)
  (hy:y∉(Ideal.span {x}:Ideal R))
  (hmax:maximalIdeal R=(Ideal.span {x}:Ideal R)⊔Ideal.span {y})(k:ℕ):
  Module.length R (R ⧸ (maximalIdeal R)^k)=(triangle k:ℕ∞):=by
 let m:=maximalIdeal R
 let X:Ideal R:=Ideal.span {x}
 let Y:Ideal R:=Ideal.span {y}
 have hxm:x∈m:=by
  change x∈maximalIdeal R
  rw[hmax]
  exact Ideal.mem_sup_left (Ideal.mem_span_singleton_self x)
 have hym:y∈m:=by
  change y∈maximalIdeal R
  rw[hmax]
  exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self y)
 have hyY (i:ℕ):y^i∈Y^i:=Ideal.pow_mem_pow (Ideal.mem_span_singleton_self y) i
 have hpow (i:ℕ):X⊔m^i=X⊔Y^i:=by
  cases i with
  | zero=>simp
  | succ i=>
    rw[power_decompose hmax, ←sup_assoc,
     sup_eq_left.mpr (Ideal.mul_le_left:X*m^i≤X)]
 have hcolonX (i:ℕ) (r:R):r*x∈m^(i+1)↔r∈m^i:=by
  constructor
  · intro h
    rw[power_decompose hmax] at h
    obtain⟨a,ha,b,hb,hab⟩:=Submodule.mem_sup.mp h
    obtain⟨c,hc,rfl⟩:=Ideal.mem_span_singleton_mul.mp ha
    rw[Ideal.span_singleton_pow] at hb
    obtain⟨d,rfl⟩:=Ideal.mem_span_singleton.mp hb
    have hbX:y^(i+1)*d∈X:=by
     rw[show y^(i+1)*d=r*x-x*c by rw[←hab];ring]
     apply X.sub_mem<;>exact Ideal.mem_span_singleton.mpr (by
      first | exact⟨r,mul_comm _ _⟩ | exact⟨c,rfl⟩)
    have hdX:d∈X:=(hprime.mem_or_mem hbX).resolve_left
     (fun hp=>hy (hprime.mem_of_pow_mem _ hp))
    obtain⟨e,rfl⟩:=Ideal.mem_span_singleton.mp hdX
    have hr:r=c+y^(i+1)*e:=by
     apply mul_left_cancel₀ hx
     calc
      x*r=r*x:=mul_comm _ _
      _=x*c+y^(i+1)*(x*e):=hab.symm
      _=x*(c+y^(i+1)*e):=by ring
    rw[hr]
    exact(m^i).add_mem hc ((m^i).mul_mem_right _
     (Ideal.pow_le_pow_right (Nat.le_succ i) (Ideal.pow_mem_pow hym _)))
  · intro hr
    rw[pow_succ]
    exact Ideal.mul_mem_mul hr hxm
 have hcolonY (i:ℕ) (r:R):
   r*y∈X⊔Y^(i+1)↔r∈X⊔Y^i:=by
  constructor
  · intro h
    obtain⟨a,ha,b,hb,hab⟩:=Submodule.mem_sup.mp h
    rw[Ideal.span_singleton_pow] at hb
    obtain⟨c,rfl⟩:=Ideal.mem_span_singleton.mp hb
    have hh:(r-y^i*c)*y∈X:=by
     have he:a=r*y-y^(i+1)*c:=eq_sub_of_add_eq hab
     convert ha using 1
     rw[he,pow_succ]
     ring
    exact(Submodule.mem_sup.mpr
     ⟨r-y^i*c,(hprime.mem_or_mem hh).resolve_right hy,y^i*c,
      (Y^i).mul_mem_right _ (hyY i),sub_add_cancel _ _⟩)
  · intro h
    obtain⟨a,ha,b,hb,rfl⟩:=Submodule.mem_sup.mp h
    rw[add_mul]
    have hbY:b*y∈Y^(i+1):=by
     rw[pow_succ]
     exact Ideal.mul_mem_mul hb (Ideal.mem_span_singleton_self y)
    exact(X⊔Y^(i+1)).add_mem (Ideal.mem_sup_left (X.mul_mem_right _ ha))
     (Ideal.mem_sup_right hbY)
 have hm_one:Module.length R (R ⧸ m)=1:=by
  rw[Module.length_quotient]
  have hc:IsCoatom (m:Submodule R R):=Ideal.isMaximal_def.mp (maximalIdeal.isMaximal R)
  apply le_antisymm
  · apply(Order.coheight_le_coe_iff (n:=1)).mpr
    intro z hz
    rw[hc.2 z hz]
    simp
  · simpa using (Order.coheight_add_one_le hc.lt_top)
 have hYLength (i:ℕ):Module.length R (R ⧸ (X⊔Y^i:Ideal R))=(i:ℕ∞):=by
  induction i with
  | zero=>simp
  | succ i ih=>
    have he:(X⊔Y^(i+1))⊔Y=m:=by
     rw[sup_assoc,sup_eq_right.mpr (Ideal.pow_le_pow_right (show 1≤ i+1 by omega)
      |>.trans_eq (pow_one Y)), ←hmax]
    rw[length_of_colon _ _ y (hcolonY i),ih,he,hm_one,Nat.cast_succ]
 induction k with
 | zero=>simp[triangle]
 | succ k ih=>
   change Module.length R (R ⧸ m^(k+1))=_
   rw[length_of_colon _ _ x (hcolonX k),ih,sup_comm,hpow,hYLength,triangle]
   simp only[Nat.cast_add,Nat.cast_succ]
theorem regular_surface_hilbert{R:Type*} [CommRing R][IsDomain R]
  [UniqueFactorizationMonoid R][IsRegularLocalRing R](hd:ringKrullDim R=2)(i:ℕ):
  Module.length R (R ⧸ (maximalIdeal R)^i)=(triangle i:ℕ∞):=by
 classical
 let m:=maximalIdeal R
 have hdim:m.spanFinrank=2:=by
  have h:=(IsRegularLocalRing.spanFinrank_maximalIdeal (R:=R)).trans hd
  exact_mod_cast h
 have hfg:(m:Submodule R R).FG:=IsNoetherian.noetherian _
 obtain⟨s,hs,hspan⟩:=Submodule.FG.exists_span_finset_card_eq_spanFinrank hfg
 rw[hdim] at hs
 obtain⟨x,y,_,rfl⟩:=Finset.card_eq_two.mp hs
 have hmax:m=(Ideal.span {x}:Ideal R)⊔Ideal.span {y}:=by
  rw[←Ideal.span_insert]
  simpa only[Finset.coe_insert,Finset.coe_singleton] using hspan.symm
 have not_principal (z:R):m≠Ideal.span {z}:=by
  intro he
  have ht:=Submodule.spanFinrank_span_le_ncard_of_finite (R:=R) (Set.finite_singleton z)
  change (Ideal.span {z}).spanFinrank≤_ at ht
  rw[←he,hdim,Set.ncard_singleton] at ht
  omega
 have hx:x∈m:=hmax ▸ Ideal.mem_sup_left (Ideal.mem_span_singleton_self x)
 have hy':y∉(Ideal.span {x}:Ideal R):=fun hy=>
  not_principal x (hmax.trans (sup_eq_left.mpr (Ideal.span_singleton_le_iff_mem _ |>.mpr hy)))
 have hx':x∉m^2:=by
  intro h
  apply not_principal y
  apply le_antisymm _ (hmax ▸ le_sup_right)
  apply Submodule.le_of_le_smul_of_le_jacobson_bot (I:=m) (IsNoetherian.noetherian _)
  · exact(IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge
  · rw[smul_eq_mul, ←pow_two]
    calc
     m=(Ideal.span {x}:Ideal R)⊔Ideal.span {y}:=hmax
     _≤_:=sup_le
      ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_sup_right h)) le_sup_left
 have hp:Prime x:=irreducible_iff_prime.mp
  ⟨(mem_maximalIdeal _).mp hx,fun a b hab=>by
   by_contra! hn
   apply hx'
   simpa[←hab,pow_two] using Ideal.mul_mem_mul
    ((mem_maximalIdeal _).mpr hn.1) ((mem_maximalIdeal _).mpr hn.2)⟩
 exact quotient_length_two_generators hp.ne_zero ((Ideal.span_singleton_prime hp.ne_zero).mpr hp) hy' hmax i
end
end
end K1_14_2_2_4_4
section
namespace Sol1
open Finset Module
theorem exists_avoiding_subspaces_card_le
  {K V I:Type*} [Field K][Fintype K][AddCommGroup V][Module K V]
  [Fintype V][FiniteDimensional K V]
  (s:Finset I)(p:I→ Submodule K V)
  (hp:∀i∈s,p i≠ ⊤)(hs:s.card≤Fintype.card K):
  ∃v:V, ∀i∈s,v∉p i:=by
 classical
 by_cases he:s= ∅
 · subst s
   exact⟨0,by simp⟩
 obtain⟨i₀,hi₀⟩:=Finset.nonempty_iff_ne_empty.mpr he
 let q:=Fintype.card K
 let d:=Module.finrank K V
 let N:=q^(d-1)
 have hq:1<q:=Fintype.one_lt_card
 have hd:0<d:=lt_of_le_of_lt (Nat.zero_le _) (Submodule.finrank_lt (hp i₀ hi₀))
 have hN:0<N:=pow_pos (by omega:0<q) _
 have hfull:q*N=Fintype.card V:=by
  rw[Module.card_eq_pow_finrank (K:=K)]
  exact(mul_comm _ _).trans (Nat.pow_pred_mul hd)
 let A:I→Finset V:=fun i=>Finset.univ.filter fun x=>x∈p i
 have hz:∀i,(0:V)∈A i:=by intro i;simp[A]
 have hA:∀i∈s,(A i).card≤N:=by
  intro i hi
  change (Finset.univ.filter fun x:V=>x∈p i).card≤N
  rw[←Fintype.card_subtype (fun x:V=>x∈p i)]
  rw[Module.card_eq_pow_finrank (K:=K)]
  change q^Module.finrank K (p i)≤q^(d-1)
  have hr:=Submodule.finrank_lt (hp i hi)
  gcongr
  omega
 let U:=s.biUnion fun i=>(A i).erase 0
 have hU:U.card≤q*(N-1):=by
  apply(Finset.card_biUnion_le_card_mul s (fun i=>(A i).erase 0) (N-1) ?_).trans
  · exact Nat.mul_le_mul_right _ hs
  · intro i hi
    have hzero:=Finset.card_erase_add_one (hz i)
    have hbound:=hA i hi
    omega
 have hcomp:(Finset.univ.erase (0:V)).card+1=Fintype.card V:=by
  simpa using (Finset.card_erase_add_one (Finset.mem_univ (0:V)))
 have hstrict:U.card<(Finset.univ.erase (0:V)).card:=by
  have hprod:q*(N-1)=q*N-q:=by
   rw[Nat.mul_sub_left_distrib,Nat.mul_one]
  rw[hprod,hfull] at hU
  have hV:q≤Fintype.card V:=by
   rw[←hfull]
   nlinarith
  omega
 obtain⟨v,hv,hvU⟩:=Finset.exists_mem_notMem_of_card_lt_card hstrict
 refine⟨v, ?_⟩
 intro i hi hvp
 apply hvU
 exact Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_erase.mpr
  ⟨(Finset.mem_erase.mp hv).1,by simpa[A] using hvp⟩⟩
theorem exists_row_projection
  {K I R:Type*} [Field K][Fintype K][Fintype R]
  (s:Finset I)(v:I→R→K)
  (hv:∀i∈s,v i≠0)(hs:s.card≤Fintype.card K):
  ∃lambda:R→K, ∀i∈s,(∑j,lambda j*v i j)≠0:=by
 classical
 let f:I→((R→K) →ₗ[K] K):=fun i=>
  { toFun:=fun lambda=> ∑j,lambda j*v i j
    map_add':=by intro a b;simp[add_mul,Finset.sum_add_distrib]
    map_smul':=by intro a b;simp[Finset.mul_sum,mul_assoc] }
 have hp:∀i∈s,LinearMap.ker (f i)≠ ⊤ := by
  intro i hi htop
  obtain⟨j,hj⟩:∃j,v i j≠0:=by
   by_contra hn
   push_neg at hn
   exact hv i hi (funext hn)
  have heval:f i (Pi.single j 1)=v i j:=by simp[f,Pi.single_apply]
  have hz:(Pi.single j 1:R→K)∈LinearMap.ker (f i):=by rw[htop];trivial
  change f i (Pi.single j 1)=0 at hz
  exact hj (heval.symm.trans hz)
 obtain⟨lambda,hlambda⟩:=exists_avoiding_subspaces_card_le s
  (fun i=>LinearMap.ker (f i)) hp hs
 exact⟨lambda,by simpa[f] using hlambda⟩
end Sol1
end
section
namespace Sol1.FiniteRowProjection
noncomputable section
open scoped BigOperators
variable{K I R:Type*} [Field K][Fintype K][Fintype R]
def project(lambda:R→K)(f:I→R→K):I→K:=
 fun i↦ ∑r,lambda r*f i r
omit [Field K] [Fintype K] [Fintype R] in
private theorem exists_coordinate_ne{f g:I→R→K}(hne:f≠g):
  ∃i,f i≠g i:=by
 by_contra h
 push Not at h
 exact hne (funext h)
theorem exists_project_injective(P:Finset (I→R→K))
  (hroom:P.card^2≤Fintype.card K):
  ∃lambda:R→K,Set.InjOn (project (I:=I) lambda) (P:Set (I→R→K)):=by
 classical
 let pairs:=(P.product P).filter fun fg↦fg.1≠fg.2
 let coordinate:pairs→I:=fun fg↦
  Classical.choose (exists_coordinate_ne (Finset.mem_filter.mp fg.property).2)
 let residual:pairs→R→K:=fun fg↦fg.val.1 (coordinate fg)-fg.val.2 (coordinate fg)
 have hresidual:∀fg:pairs,residual fg≠0:=by
  intro fg
  exact sub_ne_zero.mpr (Classical.choose_spec
   (exists_coordinate_ne (Finset.mem_filter.mp fg.property).2))
 have hpairs:(Finset.univ:Finset pairs).card≤Fintype.card K:=by
  rw[Finset.card_univ,Fintype.card_coe]
  calc
   pairs.card≤(P.product P).card:=Finset.card_filter_le _ _
   _=P.card^2:=by simp[pow_two]
   _≤Fintype.card K:=hroom
 obtain⟨lambda,hlambda⟩:=Sol1.exists_row_projection
  (Finset.univ:Finset pairs) residual (fun fg _↦hresidual fg) hpairs
 refine⟨lambda, ?_⟩
 intro f hf g hg heq
 by_contra hne
 let fg:pairs:=⟨(f,g),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hf,hg⟩,hne⟩⟩
 apply hlambda fg (Finset.mem_univ _)
 have he:=congrFun heq (coordinate fg)
 change (∑r,lambda r*f (coordinate fg) r) =
  ∑r,lambda r*g (coordinate fg) r at he
 change (∑r,lambda r*(f (coordinate fg) r-g (coordinate fg) r))=0
 simpa only[mul_sub,Finset.sum_sub_distrib] using sub_eq_zero.mpr he
omit [Fintype K] in
theorem project_mem(C:Submodule K (I→K))(lambda:R→K)
  (f:I→R→K)(hf:∀r,(fun i↦f i r)∈C):project lambda f∈C:=by
 classical
 have hm:(∑r,lambda r•(fun i↦f i r))∈C:=
  C.sum_mem (fun r _↦C.smul_mem (lambda r) (hf r))
 have heq:project lambda f= ∑r,lambda r•(fun i↦f i r):=by
  ext i
  simp[project]
 rw[heq]
 exact hm
open Classical in
def agreementCard[Fintype I]{A:Type*}(f w:I→ A):ℕ:=
 (Finset.univ.filter fun i↦f i=w i).card
omit [Field K] [Fintype K] [Fintype R] in
theorem agreementCard_mono[Fintype I]{A B:Type*}
  (f w:I→ A)(g z:I→B)(h:∀i,f i=w i→ g i=z i):
  agreementCard f w≤agreementCard g z:=by
 classical
 apply Finset.card_le_card
 intro i hi
 exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h i (Finset.mem_filter.mp hi).2⟩
omit [Fintype K] in
theorem agreementCard_le_project[Fintype I](lambda:R→K)(f w:I→R→K):
  agreementCard f w≤agreementCard (project lambda f) (project lambda w):=by
 classical
 apply agreementCard_mono
 intro i he
 simp only[project,he]
theorem finset_vector_list_card_le[Fintype I]
  (C:Submodule K (I→K))(A B:ℕ)
  (hroom:(B+1)^2≤Fintype.card K)
  (hscalar:∀w:I→K, ∀P:Finset (I→K),
   (∀f∈P,f∈C∧A≤agreementCard f w)→ P.card≤B)
  (w:I→R→K)(P:Finset (I→R→K))
  (hP:∀f∈P,(∀r,(fun i↦f i r)∈C)∧A≤agreementCard f w):
  P.card≤B:=by
 classical
 by_contra hlarge
 have hsize:B+1≤P.card:=by omega
 obtain⟨Q,hQP,hQcard⟩:=Finset.exists_subset_card_eq hsize
 obtain⟨lambda,hinj⟩:=exists_project_injective Q (by simpa only[hQcard] using hroom)
 have hprojected:∀f∈Q.image (project lambda),
   f∈C∧A≤agreementCard f (project lambda w):=by
  intro f hf
  obtain⟨g,hg,rfl⟩:=Finset.mem_image.mp hf
  obtain⟨hcode,hagree⟩:=hP g (hQP hg)
  exact⟨project_mem C lambda g hcode,
   hagree.trans (agreementCard_le_project lambda g w)⟩
 have hbound:=hscalar (project lambda w) (Q.image (project lambda)) hprojected
 rw[Finset.card_image_of_injOn hinj,hQcard] at hbound
 omega
end
end Sol1.FiniteRowProjection
end
section
namespace Sol1.C64
open Code LinearCode CoreDefinitions
noncomputable section
open scoped BigOperators
set_option maxRecDepth 10000
set_option maxHeartbeats 0
variable{K I R:Type} [Field K][Fintype K][Fintype I][Fintype R]
theorem exists_projected_bad_family(C D:ModuleCode I K K)(delta:ℝ)
  (U:Fin 2→I→R→K)(hU:∀j r,(fun i↦U j i r)∈D)
  (S:Finset K)(hs:(S.card:ℕ∞)≤ENat.card K)
  (hbad:∀gamma∈S,IsMCA (AffineLineGenerator K) (C^⋈R) gamma U delta):
  ∃V:Fin 2→I→K,(∀j,V j∈D) ∧
   ∀gamma∈S,IsMCA (AffineLineGenerator K) C gamma V delta:=by
 classical
 choose! T hT using hbad
 obtain⟨lambda,hlambda⟩:=Code.exists_rowFunctional_forall_notMem C U S T hs
  (fun gamma hg↦(hT gamma hg).2.2)
 let V:Fin 2→I→K:=fun j i↦ ∑r,lambda r•U j i r
 refine⟨V,?_,?_⟩
 · intro j
   have heq:V j= ∑r,lambda r•(fun i↦U j i r):=by
    ext i
    simp[V]
   rw[heq]
   exact D.sum_mem (fun r _↦D.smul_mem (lambda r) (hU j r))
 · intro gamma hg
   refine⟨T gamma,(hT gamma hg).1,?_,hlambda gamma hg⟩
   have hcomb:=Code.projectedWord_rowCombination_mem C _ (T gamma) lambda (hT gamma hg).2.1
   have hfun:(fun i↦ ∑r,lambda r•(∑j,(AffineLineGenerator K gamma j)•U j i) r) =
     fun i↦ ∑j,(AffineLineGenerator K gamma j)•V j i:=by
    funext i
    simp only[V,Finset.sum_apply,Pi.smul_apply,Finset.smul_sum]
    rw[Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _↦Finset.sum_congr rfl fun r _↦smul_comm _ _ _
   rwa[hfun] at hcomb
theorem restricted_interleaved_card_le(C D:ModuleCode I K K)(delta:ℝ)(B:ℕ)
  (hroom:B+1≤Fintype.card K)
  (hscalar:∀V:Fin 2→I→K,(∀j,V j∈D)→ ∀S:Finset K,
   (∀gamma∈S,IsMCA (AffineLineGenerator K) C gamma V delta)→ S.card≤B)
  (U:Fin 2→I→R→K)(hU:∀j r,(fun i↦U j i r)∈D)
  (S:Finset K)(hbad:∀gamma∈S,IsMCA (AffineLineGenerator K) (C^⋈R) gamma U delta):
  S.card≤B:=by
 classical
 by_contra hlarge
 have hsize:B+1≤S.card:=by omega
 obtain⟨Q,hQS,hQcard⟩:=Finset.exists_subset_card_eq hsize
 have hroom':(Q.card:ℕ∞)≤ENat.card K:=by
  rw[hQcard,ENat.card_eq_coe_fintype_card]
  exact_mod_cast hroom
 obtain⟨V,hV,hbadV⟩:=exists_projected_bad_family C D delta U hU Q hroom'
  (fun gamma hg↦hbad gamma (hQS hg))
 have hcount:=hscalar V hV Q hbadV
 rw[hQcard] at hcount
 omega
end
end Sol1.C64
end
end Merged_Fast012
end ZMerged_Fast012
end
end GroupLegacyPart005
end
section GroupLegacyPart006
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.


section
set_option autoImplicit false
section
set_option maxHeartbeats 750000
namespace Koala73
open Finset
noncomputable section
abbrev Jet(d:ℕ):=Fin (d+1)→ℕ
def deg{d:ℕ}(e:Jet d):= ∑i,e i
def wt{d:ℕ}(e:Jet d):= ∑i,e i*i.val
def grade(d q:ℕ):Finset (Jet d):=
 (Fintype.piFinset (fun _=>range (q+1))).filter (fun e=>deg e=q)
variable{d q r:ℕ}
@[simp] theorem mem_grade {e:Jet d}:e∈grade d q↔deg e=q:=by
 rw[grade,mem_filter]
 refine⟨And.right,fun h=>⟨Fintype.mem_piFinset.mpr fun i=>mem_range.mpr ?_,h⟩⟩
 have hh:e i≤deg e:=single_le_sum (f:=e) (fun _ _=>Nat.zero_le _) (mem_univ i)
 omega
theorem grade_zero(d:ℕ):grade d 0={0}:=by
 ext e
 rw[mem_grade,mem_singleton]
 refine⟨fun h=>funext fun i=> ?_,fun h=>by simp[h,deg]⟩
 have hh:e i≤deg e:=single_le_sum (f:=e) (fun _ _=>Nat.zero_le _) (mem_univ i)
 exact Nat.eq_zero_of_le_zero (hh.trans h.le)
def mass(d q v:ℕ):ℕ:= ∑e∈grade d q,(v-wt e)
@[simp] theorem mass_qzero (d v:ℕ):mass d 0 v=v:=by
 simp[mass,grade_zero,wt]
@[simp] theorem mass_dzero (q v:ℕ):mass 0 q v=v:=by
 have hh:grade 0 q={fun _=>q}:=by
  ext e
  rw[mem_grade,mem_singleton]
  change (∑i:Fin 1,e i)=q↔(e:Fin 1→ℕ)=_
  rw[Fin.sum_univ_one]
  refine⟨fun h=>funext fun i=> ?_,fun h=>by rw[h]⟩
  have h0:i=0:=by omega
  exact(congrArg e h0).trans h
 simp[mass,hh,wt]
private def appendJet(e:Jet d)(k:ℕ):Jet (d+1):=Fin.snoc e k
private def dropJet(e:Jet (d+1)):Jet d:=fun i=>e i.castSucc
@[simp] private lemma drop_append (e:Jet d) (k:ℕ):dropJet (appendJet e k)=e:=by
 ext i
 simp[dropJet,appendJet]
@[simp] private lemma last_append (e:Jet d) (k:ℕ):
  appendJet e k (Fin.last (d+1))=k:=by simp[appendJet]
@[simp] private lemma append_drop (e:Jet (d+1)):
  appendJet (dropJet e) (e (Fin.last (d+1)))=e:=by
 ext i
 induction i using Fin.lastCases<;>simp[appendJet,dropJet]
@[simp] private lemma deg_append (e:Jet d) (k:ℕ):
  deg (appendJet e k)=deg e+k:=by
 simp[deg,Fin.sum_univ_castSucc,appendJet]
@[simp] private lemma wt_append (e:Jet d) (k:ℕ):
  wt (appendJet e k)=wt e+k*(d+1):=by
 unfold wt
 rw[Fin.sum_univ_castSucc]
 simp[appendJet]
private lemma deg_drop_add(e:Jet (d+1)):
  deg (dropJet e)+e (Fin.last (d+1))=deg e:=by
 rw[←deg_append,append_drop]
theorem mass_step(d q v:ℕ):
  mass (d+1) (q+1) v=mass d (q+1) v+mass (d+1) q (v-(d+1)):=by
 let last:=Fin.last (d+1)
 unfold mass
 rw[←sum_filter_add_sum_filter_not _ (fun e=>e last=0)]
 congr 1
 · refine sum_bij' (fun e _=>dropJet e) (fun e _=>appendJet e 0) ?_ ?_ ?_ ?_ ?_
   · intro e h
     obtain⟨h1,h2⟩:=mem_filter.mp h
     simp[mem_grade,←mem_grade.mp h1,←deg_drop_add e,show e (Fin.last (d+1))=0 from h2]
   · intro e h
     simp[mem_filter,mem_grade.mp h,last]
   · intro e h
     rw[←(mem_filter.mp h).2]
     exact append_drop e
   · intro e _
     simp
   · intro e h
     have hw:=wt_append (dropJet e) (e last)
     rw[show appendJet (dropJet e) (e last)=e from append_drop e,(mem_filter.mp h).2] at hw
     simp[hw]
 · let dec:Jet (d+1)→Jet (d+1):=fun e=>appendJet (dropJet e) (e last-1)
   let inc:Jet (d+1)→Jet (d+1):=fun e=>appendJet (dropJet e) (e last+1)
   have deq (e:Jet (d+1)):deg (dropJet e)+e last=deg e:=deg_drop_add e
   refine sum_bij' (fun e _=>dec e) (fun e _=>inc e) ?_ ?_ ?_ ?_ ?_
   · intro e h
     obtain⟨h1,h2⟩:=mem_filter.mp h
     have a:=mem_grade.mp h1
     have:=deq e
     simp only[mem_grade,dec,deg_append]
     omega
   · intro e h
     have a:=mem_grade.mp h
     have:=deq e
     refine mem_filter.mpr ⟨?_,by simp[inc,last]⟩
     simp only[mem_grade,inc,deg_append]
     omega
   · intro e h
     have hn:0<e (Fin.last (d+1)):=Nat.pos_of_ne_zero (mem_filter.mp h).2
     simp only[dec,inc,last,drop_append,last_append,Nat.sub_add_cancel hn,append_drop]
   · intro e _
     simp[dec,inc,last]
   · intro e h
     have hn:0<e last:=Nat.pos_of_ne_zero (mem_filter.mp h).2
     have hw:=wt_append (dropJet e) (e last)
     rw[show appendJet (dropJet e) (e last)=e from append_drop e] at hw
     have hv:wt e=wt (dec e)+(d+1):=by
      simp only[dec,wt_append,hw,Nat.sub_mul,one_mul]
      have:=Nat.mul_le_mul_right (d+1) hn
      omega
     rw[hv,add_comm (wt (dec e)),Nat.sub_sub]
end
end Koala73
end

section
set_option maxHeartbeats 800000
namespace Koala73
open Finset
def boxDiff:ℕ→ℕ→(ℕ→ℤ)→ℕ→ℤ
 | 0,_,U,v=>U v
 | d+1,q,U,v=>boxDiff d q U v-boxDiff d q U (v-(q+d+1))
private lemma box_low(d q:ℕ)(U:ℕ→ℤ)(v:ℕ):
  boxDiff (d+1) q U v =
   boxDiff d (q+1) U v-boxDiff d (q+1) U (v-(q+1)):=by
 induction d generalizing v with
 | zero=>simp[boxDiff]
 | succ d ih=>
  rw[boxDiff,ih,ih]
  conv_rhs=>rw[boxDiff,boxDiff]
  rw[show q+(d+1)+1=q+1+d+1 by omega,
    show v-(q+1+d+1)-(q+1)=v-(q+1)-(q+1+d+1) by omega]
  ring
private lemma box_shift(d q r V:ℕ)(U W:ℕ→ℤ)
  (step:∀v≤V,U v-U (v-r)=W v)(v:ℕ)(hv:v≤V):
  boxDiff d q U v-boxDiff d q U (v-r)=boxDiff d q W v:=by
 induction d generalizing v with
 | zero=>exact step v hv
 | succ d ih=>
  rw[boxDiff,boxDiff,boxDiff,←ih v hv,←ih _ (Nat.le_trans (Nat.sub_le v _) hv)]
  rw[show v-r-(q+d+1)=v-(q+d+1)-r by omega]
  ring
structure TableOK(U:ℕ→ℕ→ℕ) (D V:ℕ):Prop where
 base:∀v≤V,U 0 v=v
 step:∀d<D, ∀v≤V,U (d+1) v=U d v+U (d+1) (v-(d+1))
def readBox(U:ℕ→ℕ→ℕ)(d q v:ℕ):ℕ:=
 (boxDiff d q (fun r=>(U d r:ℤ)) v).toNat
theorem TableOK.correct{U:ℕ→ℕ→ℕ}{D V:ℕ}(hu:TableOK U D V)
  (d q v:ℕ)(hd:d≤D)(hv:v≤V):
  boxDiff d q (fun r=>(U d r:ℤ)) v=(mass d q v:ℤ):=by
 induction d generalizing q v with
 | zero=>simp[boxDiff,hu.base v hv]
 | succ d ih=>
  let A:=fun r=>(U (d+1) r:ℤ)
  let B:=fun r=>(U d r:ℤ)
  have st (r:ℕ) (hr:r≤V):A r-A (r-(d+1))=B r:=by
   dsimp[A,B]
   have:=hu.step d hd r hr
   omega
  change boxDiff (d+1) q A v=_
  induction q generalizing v with
  | zero=>
   rw[boxDiff,zero_add,box_shift d 0 (d+1) V A B st v hv,ih 0 v (by omega) hv]
   simp
  | succ q hq=>
   rw[mass_step,Nat.cast_add,←hq (v-(d+1)) (by omega),←ih (q+1) v (by omega) hv]
   rw[boxDiff,box_low d q,←box_shift d (q+1) (d+1) V A B st v hv]
   rw[show v-(d+1)-(q+1)=v-(q+1+d+1) by omega]
   ring
theorem TableOK.read{U:ℕ→ℕ→ℕ}{D V:ℕ}(hu:TableOK U D V)
  (d q v:ℕ)(hd:d≤D)(hv:v≤V):readBox U d q v=mass d q v:=by
 unfold readBox
 rw[hu.correct d q v hd hv,Int.toNat_natCast]
def slice(d q W:ℕ):=(grade d q).filter (fun e=>wt e≤W)
@[simp] lemma mem_slice {d q W:ℕ} {e:Jet d}:
  e∈slice d q W↔deg e=q∧wt e≤W:=by simp[slice]
theorem mass_succ(d q W:ℕ):
  mass d q (W+1)=mass d q W+(slice d q W).card:=by
 unfold mass slice
 rw[Finset.card_filter,←sum_add_distrib]
 apply sum_congr rfl
 intro e _
 split<;>omega
theorem source_bill(d q W J:ℕ):
  (∑e∈slice d q W,(J+wt e-W)) =
  J*(slice d q W).card+mass d q (W-J)-mass d q W:=by
 have on (r:ℕ) (hr:r≤W):
   mass d q r= ∑e∈slice d q W,(r-wt e):=by
  unfold mass slice
  refine(sum_subset (filter_subset _ _) ?_).symm
  intro i hi hn
  have h:¬wt i≤W:=fun h=>hn (mem_filter.mpr ⟨hi,h⟩)
  omega
 rw[on (W-J) (Nat.sub_le _ _),on W le_rfl]
 have h:(∑e∈slice d q W,(J+wt e-W))+(∑e∈slice d q W,(W-wt e)) =
   J*(slice d q W).card + ∑e∈slice d q W,(W-J-wt e):=by
  rw[Nat.mul_comm J,←smul_eq_mul,←Finset.sum_const,←sum_add_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro e he
  have:=(mem_slice.mp he).2
  omega
 omega
end Koala73
end
section
set_option maxHeartbeats 600000

section
namespace Koala73
open Finset
noncomputable section
end
def sumNat(f:ℕ→ℕ):ℕ→ℕ
 | 0=>0
 | n+1=>sumNat f n+f n
lemma sumNat_eq(f:ℕ→ℕ)(n:ℕ):sumNat f n= ∑q∈range n,f q:=by
 induction n with
 | zero=>simp[sumNat]
 | succ _ ih=>rw[sumNat,ih,sum_range_succ]
def allNat(f:ℕ→Bool):ℕ→Bool
 | 0=>true
 | n+1=>f n && allNat f n
theorem allNat_get{f:ℕ→Bool}{n:ℕ}(h:allNat f n)(i:ℕ)(hi:i<n):
  f i=true:=by
 induction n with
 | zero=>omega
 | succ n ih=>
  rw[allNat,Bool.and_eq_true] at h
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | h'
  · exact h.1
  · exact ih h.2 h'
def tableCheck(U:ℕ→ℕ→ℕ)(D V:ℕ):=
 allNat (fun v=>U 0 v == v) (V+1) &&
 allNat (fun d=>allNat (fun v=>
  U (d+1) v == U d v+U (d+1) (v-(d+1))) (V+1)) D
theorem tableOK_of_check{U:ℕ→ℕ→ℕ}{D V:ℕ}(h:tableCheck U D V):
  TableOK U D V:=by
 rw[tableCheck,Bool.and_eq_true] at h
 constructor
 · intro v hv
   exact beq_iff_eq.mp (allNat_get h.1 v (by omega))
 · intro d hd v hv
   exact beq_iff_eq.mp (allNat_get (allNat_get h.2 d hd) v (by omega))
def fastCard(U:ℕ→ℕ→ℕ)(d q W:ℕ):=
 readBox U d q (W+1)-readBox U d q W
variable{U:ℕ→ℕ→ℕ}{d W V B m:ℕ}
lemma fastCard_eq(hu:TableOK U d V)(hW:W<V)(q:ℕ):
  fastCard U d q W=(slice d q W).card:=by
 rw[fastCard,hu.read _ _ _ le_rfl hW,hu.read _ _ _ le_rfl hW.le,mass_succ]
 omega
end Koala73
end

section
noncomputable section
namespace Koala73
open Finset PolynomialDifferential ReedSolomon.HiddenDerivative
abbrev InExp(d:ℕ):=JetVariable d →₀ ℕ
abbrev OutExp(d:ℕ):=LocalVariable d →₀ ℕ
abbrev Ix(d:ℕ):=Σ _q:ℕ,Σ _e:Jet d,ℕ
variable{d B W:ℕ}
def expOf(i:Ix d):InExp d:=Finsupp.equivFunOnFinite.symm
 (fun x=>x.elim i.2.2 i.2.1)
def inJet(u:InExp d):Jet d:=fun j=>u (some j)
@[simp] theorem inJet_exp (i:Ix d):inJet (expOf i)=i.2.1:=by rfl
@[simp] theorem exp_x (i:Ix d):expOf i none=i.2.2:=by rfl
theorem degree_in(u:InExp d):deg (inJet u)=totalJetDegree u:=by
 simp[deg,inJet,totalJetDegree,Finsupp.weight_eq_sum,Fintype.sum_option]
theorem weight_in(u:InExp d):wt (inJet u)=fullDerivativeJetWeight u:=by
 simp[wt,inJet,fullDerivativeJetWeight,Finsupp.weight_eq_sum,Fintype.sum_option,
  jetDerivativeWeight]
theorem eval_weight_le(K:ℕ)(u:InExp d):
  u.weight (differentialWeight K)≤u none+K*totalJetDegree u:=by
 rw[←degree_in,deg,Finsupp.weight_eq_sum,Fintype.sum_option,
  differentialWeight_none,smul_eq_mul,mul_one,Finset.mul_sum]
 apply Nat.add_le_add_left
 apply sum_le_sum
 intro i _
 rw[smul_eq_mul,mul_comm,differentialWeight_some]
 exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
def inSet(d W B:ℕ)(h:ℕ→Jet d→ℕ):Finset (Ix d):=
 (range (B+1)).sigma fun q=>(slice d q W).sigma fun e=>range (h q e)
theorem mem_inSet{h:ℕ→Jet d→ℕ}{i:Ix d}:
  i∈inSet d W B h↔i.1≤B∧(deg i.2.1=i.1∧wt i.2.1≤W)∧i.2.2<h i.1 i.2.1:=by
 simp[inSet]
theorem expOf_injOn(d W B:ℕ)(h:ℕ→Jet d→ℕ):
  Set.InjOn expOf (↑(inSet d W B h):Set (Ix d)):=by
 rintro ⟨q,e,x⟩ h1 ⟨r,f,y⟩ h2 he
 have hq:deg e=q:=(mem_inSet.mp h1).2.1.1
 have hr:deg f=r:=(mem_inSet.mp h2).2.1.1
 have hef:e=f:=congrArg inJet he
 have hxy:x=y:=congrArg (fun u:InExp d=>u none) he
 subst f y
 rw[←hq,←hr]
def source(d W B L K:ℕ):=(inSet d W B (fun q _=>L-K*q)).image expOf
theorem source_bounds{L K:ℕ}{u:InExp d}(h:u∈source d W B L K):
  totalJetDegree u≤B∧fullDerivativeJetWeight u≤W ∧
   u.weight (differentialWeight K)<L:=by
 obtain⟨i,hi,rfl⟩:=mem_image.mp h
 obtain⟨hb,⟨hq,hw⟩,hx⟩:=mem_inSet.mp hi
 rw[←degree_in,←weight_in,inJet_exp,hq]
 refine⟨hb,hw,(eval_weight_le _ _).trans_lt ?_⟩
 rw[exp_x,←degree_in,inJet_exp,hq]
 omega
def early(d W B:ℕ)(cut:ℕ→ℕ):=
 (inSet d W B (fun q e=>cut q+wt e-W)).image expOf
theorem early_mem{u:InExp d}(cut:ℕ→ℕ)(hb:totalJetDegree u≤B)
  (hw:fullDerivativeJetWeight u≤W)
  (hx:u none+W<cut (totalJetDegree u)+fullDerivativeJetWeight u):
  u∈early d W B cut:=by
 let i:Ix d:=⟨totalJetDegree u,inJet u,u none⟩
 refine mem_image.mpr ⟨i,mem_inSet.mpr ?_,?_⟩
 · simp only[i,degree_in,weight_in]
   exact⟨hb,⟨trivial,hw⟩,by omega⟩
 · ext j
   cases j<;>rfl
def outJet(e:OutExp d):Jet d:=
 Fin.snoc (fun i:Fin d=>e (localY i)) (e (localE d))
theorem degree_out(e:OutExp d):
  deg (outJet e)=e.weight (localJetDegreeWeight d):=by
 rw[deg,Fin.sum_univ_castSucc]
 simp[outJet,Finsupp.weight_eq_sum,Fintype.sum_option,localJetDegreeWeight,
  localY,localE,localAux,add_comm]
theorem weight_out(e:OutExp d):
  wt (outJet e)=(∑i:Fin d,e (localY i)*i.val)+d*e (localE d):=by
 rw[wt,Fin.sum_univ_castSucc]
 simp[outJet,mul_comm]
def lateIx(d W B m:ℕ)(cut:ℕ→ℕ):Finset (Ix d):=
 (range (B+1)).sigma fun q=>
  (grade d q).sigma fun e=>range (m+W-q-cut q-wt e)
def toLocal(W:ℕ)(cut:ℕ→ℕ)(i:Ix d):OutExp d:=
 Finsupp.equivFunOnFinite.symm fun
  | none=>i.2.2+i.1+wt i.2.1+cut i.1-W-d*i.2.1 (Fin.last d)
  | some none=>i.2.1 (Fin.last d)
  | some (some j)=>i.2.1 j.castSucc
def late(d W B m:ℕ)(cut:ℕ→ℕ):=(lateIx d W B m cut).image (toLocal W cut)
theorem late_mem{m:ℕ}{e:OutExp d}{q:ℕ}(cut:ℕ→ℕ)
  (hq:deg (outJet e)=q)(hb:q≤B)(hlow:localContactOrder d e< m)
  (h:q+wt (outJet e)+cut q≤localContactOrder d e+W):
  e∈late d W B m cut:=by
 let r:=localContactOrder d e+W-(q+wt (outJet e)+cut q)
 let i:Ix d:=⟨q,outJet e,r⟩
 refine mem_image.mpr ⟨i,?_,?_⟩
 · simp only[i,lateIx,mem_sigma,mem_range,mem_grade,r]
   omega
 · ext j
   rcases j with _ | _ | j
   · change r+q+wt (outJet e)+cut q-W-d*outJet e (Fin.last d)=e (localT d)
     have hh:outJet e (Fin.last d)=e (localE d):=Fin.snoc_last _ _
     rw[hh]
     unfold r
     have hv:=localContactOrder_eq e
     omega
   · change outJet e (Fin.last d)=e (localE d)
     simp[outJet]
   · change outJet e j.castSucc=e (localY j)
     simp[outJet]
end Koala73
end
end
end

section
set_option maxHeartbeats 700000
noncomputable section
namespace Koala73
open Finset MvPolynomial PolynomialDifferential ReedSolomon.HiddenDerivative
variable{d m B W:ℕ}{R:Type*} [CommRing R]
def leftWt:JetVariable d→ℤ
 | none=> -1
 | some i=>i.val
def rightWt:LocalVariable d→ℤ
 | none=> -1
 | some none=>1
 | some (some i)=>(i.val:ℤ)+1
theorem shift_weight(d:ℕ):
  (localCorrection (R:=R) d).IsWeightedHomogeneous rightWt 0:=by
 rw[←mem_weightedHomogeneousSubmodule]
 refine Submodule.sum_mem _ fun j _=> ?_
 rw[mem_weightedHomogeneousSubmodule]
 have hX:=isWeightedHomogeneous_X R (rightWt (d:=d))
 have h:=((isWeightedHomogeneous_C rightWt ((-1:R)^j.val)).mul
  ((hX (localT d)).pow (j.val+1))).mul (hX (localY j))
 simpa[rightWt,localT,localY,nsmul_eq_mul] using h
theorem image_weight(v:JetVariable d):
  (unscaledLocalImage d (0:R) 0 v).IsWeightedHomogeneous rightWt (leftWt v):=by
 have hX:=isWeightedHomogeneous_X R (rightWt (d:=d))
 rcases v with _ | j
 · simpa[unscaledLocalImage,leftWt,rightWt,localT] using hX (localT d)
 · refine Fin.cases ?_ (fun i=> ?_) j
   · have h:(X (localT d)*X (localE d):LocalPolynomial R d).IsWeightedHomogeneous
       rightWt 0:=by
      simpa[rightWt,localT,localE,localAux] using (hX (localT d)).mul (hX (localE d))
     simpa[unscaledLocalImage,leftWt] using (shift_weight d).add h
   · simpa[unscaledLocalImage,leftWt,rightWt,localY] using hX (localY i)
theorem weight_left(u:InExp d):
  u.weight leftWt=(fullDerivativeJetWeight u:ℤ)-(u none:ℤ):=by
 rw[←weight_in]
 simp[Finsupp.weight_eq_sum,Fintype.sum_option,leftWt,wt,inJet,nsmul_eq_mul]
 ring
theorem weight_right(e:OutExp d):
  e.weight rightWt=(deg (outJet e):ℤ)+wt (outJet e)-localContactOrder d e:=by
 rw[degree_out,weight_out,localContactOrder_eq]
 simp[Finsupp.weight_eq_sum,Fintype.sum_option,localJetDegreeWeight,localT,localY,localE,localAux,
  rightWt,nsmul_eq_mul,mul_add,sum_add_distrib]
 ring
theorem row_support{u:InExp d}(c:R)(cut:ℕ→ℕ)(hb:totalJetDegree u≤B)
  (hw:fullDerivativeJetWeight u≤W)(hl:u∉early d W B cut):
  ∀e∈(localConstraintAt m 0 0 (monomial u c)).support,e∈late d W B m cut:=by
 intro e he
 have hne:=mem_support_iff.mp he
 have hlow:localContactOrder d e< m:=by
  change (projectLowContact m (unscaledLocalSubstitution d 0 0 (monomial u c))).coeff e≠0 at hne
  rw[coeff_projectLowContact] at hne
  exact of_not_not fun nh=>hne (if_neg nh)
 have hq:deg (outJet e)=totalJetDegree u:=by
  rw[degree_out]
  exact of_not_not fun hn=>hne (coeff_localConstraintAt_eq_zero_of_weight_ne 0
   (isWeightedHomogeneous_monomial jetDegreeWeight u c rfl) e hn)
 have hsub:(unscaledLocalSubstitution d 0 0 (monomial u c)).IsWeightedHomogeneous
   rightWt (u.weight leftWt):=
  (isWeightedHomogeneous_monomial leftWt u c rfl).bind₁ image_weight
 have hs:e.weight rightWt=u.weight leftWt:=
  of_not_not fun hn=>hne ((hsub.weightedTruncation _ m).coeff_eq_zero e hn)
 rw[weight_left,weight_right,hq] at hs
 have hx:=mt (early_mem cut hb hw) hl
 exact late_mem cut hq hb hlow (by omega)
end Koala73
end
end

section
set_option maxHeartbeats 500000
noncomputable section
namespace Koala73
open Polynomial Finset
open scoped Matrix
variable{F E ι κ R:Type*} [Field F][Field E][Zero R]
def part(M:Matrix ι κ R)(wr:ι→ℕ)(q:ℕ):Matrix ι κ R:=
 fun i j=>if wr i=q then M i j else 0
theorem layered_kernel[Finite ι][Fintype κ](M:Matrix ι κ F[X])
  (wr:ι→ℕ)(wc:κ→ℕ)(b h:ℕ)
  (hcol:∀j,wc j≤b)
  (hdegree:∀i j,wr i≤wc j→(M i j).natDegree≤wc j-wr i)
  (hzero:∀i j,wc j<wr i→M i j=0)
  (φ:F[X] →+* E)(hinj:Function.Injective φ)(charge:ℕ→ℕ)
  (hr:∀q≤b,((part M wr q).map φ).rank≤charge q)
  (hs: ∑q∈range (b+1),charge q*(h+1-q) < ∑j,(h+1-wc j)):
  ∃v:κ→F[X],v≠0∧M *ᵥ v=0 ∧
   (∀j,v j∈degreeLT F (h+1-wc j))∧Ideal.span (Set.range v)= ⊤ := by
 classical
 let r (q:Fin (b+1)):=((part M wr q).map φ).rank
 choose sel hsel using fun q:Fin (b+1)=>
  (part M wr q).exists_rows_submatrix_mulVec_eq_zero_iff φ hinj
 let I:=Σ q:Fin (b+1),Fin (r q)
 let A:Matrix I κ F[X]:=fun i j=>part M wr i.1 (sel i.1 i.2) j
 let wt:I→ℕ:=fun i=>i.1
 have hsum: ∑i:I,(h+1-wt i) < ∑j,(h+1-wc j):=by
  refine lt_of_le_of_lt ?_ hs
  rw[←Fin.sum_univ_eq_sum_range]
  unfold I wt
  rw[Fintype.sum_sigma]
  apply sum_le_sum
  intro q _
  simp only[sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (hr _ (Nat.le_of_lt_succ q.isLt))
 obtain⟨v,hv,hAv,hdeg,hprim⟩:=
  A.exists_primitive_ne_zero_mulVec_eq_zero_shifted_degreeLT_of_natDegree_le
   wt wc h (by
    intro i j hi
    unfold A part
    split
    next hh=>rw[←show wr (sel i.1 i.2)=wt i from hh] at hi ⊢;exact hdegree _ _ hi
    next=>simp)
   (by
    intro i j hi
    unfold A part
    split
    next hh=>exact hzero _ _ (by rw[hh];exact hi)
    next=>rfl) hsum
 refine⟨v,hv,?_,hdeg,hprim⟩
 have he (q:Fin (b+1)):part M wr q *ᵥ v=0:=by
  apply(hsel q v).mp
  funext k
  exact congrFun hAv (⟨q,k⟩:I)
 funext i
 by_cases hi:wr i≤b
 · have hm:=congrFun (he ⟨wr i,Nat.lt_succ_of_le hi⟩) i
   simpa only[part,Matrix.mulVec,dotProduct,ite_true] using hm
 · change ∑j,M i j*v j=0
   exact sum_eq_zero fun j _=>by rw[hzero i j ((hcol j).trans_lt (by omega)),zero_mul]
end Koala73
end
end

section
set_option maxHeartbeats 600000
noncomputable section
namespace Koala73
open Finset MvPolynomial PolynomialDifferential ReedSolomon.HiddenDerivative
variable{d W B m q:ℕ}
def inPart(d W q:ℕ)(cut:ℕ→ℕ):=
 ((slice d q W).sigma fun e=>range (cut q+wt e-W)).image
  (fun i=>expOf (d:=d) ⟨q,i⟩)
def outPart(d W m q:ℕ)(cut:ℕ→ℕ):=
 ((grade d q).sigma fun e=>range (m+W-q-cut q-wt e)).image
  (fun i=>toLocal (d:=d) W cut ⟨q,i⟩)
def inPrice(d W q:ℕ)(cut:ℕ→ℕ):=
 ∑e∈slice d q W,(cut q+wt e-W)
def outPrice(d W m q:ℕ)(cut:ℕ→ℕ):=mass d q (m+W-q-cut q)
def price(d W m:ℕ)(cut:ℕ→ℕ)(q:ℕ):=
 inPrice d W q cut+outPrice d W m q cut
theorem in_part_card(cut:ℕ→ℕ):(inPart d W q cut).card≤ inPrice d W q cut:=by
 refine card_image_le.trans_eq ?_
 simp[card_sigma,inPrice]
theorem out_part_card(cut:ℕ→ℕ):
  (outPart d W m q cut).card≤outPrice d W m q cut:=by
 refine card_image_le.trans_eq ?_
 simp[card_sigma,outPrice,mass]
theorem in_of_early{u:InExp d}{cut:ℕ→ℕ}
  (hu:u∈early d W B cut)(hq:totalJetDegree u=q):
  u∈inPart d W q cut:=by
 obtain⟨i,hi,rfl⟩:=mem_image.mp hu
 rw[←degree_in,inJet_exp] at hq
 obtain⟨_,he⟩:=mem_sigma.mp hi
 have heq:i.1=q:=(mem_slice.mp (mem_sigma.mp he).1).1.symm.trans hq
 rcases i with ⟨j,t⟩
 change j=q at heq
 subst j
 exact mem_image.mpr ⟨t,he,rfl⟩
theorem outJet_toLocal(cut:ℕ→ℕ)(W:ℕ)(i:Ix d):
  outJet (toLocal W cut i)=i.2.1:=by
 ext j
 refine Fin.lastCases ?_ (fun l=> ?_) j
 · simp[outJet,toLocal,localY,localE,localAux]
 · simp[outJet,toLocal,localY,localE,localAux]
theorem out_of_late{e:OutExp d}{cut:ℕ→ℕ}
  (he:e∈late d W B m cut)(hq:deg (outJet e)=q):
  e∈outPart d W m q cut:=by
 obtain⟨i,hi,rfl⟩:=mem_image.mp he
 rw[outJet_toLocal] at hq
 obtain⟨_,ht⟩:=mem_sigma.mp hi
 have heq:i.1=q:=(mem_grade.mp (mem_sigma.mp ht).1).symm.trans hq
 rcases i with ⟨j,t⟩
 change j=q at heq
 subst j
 exact mem_image.mpr ⟨t,ht,rfl⟩
theorem local_part_degree{F:Type*} [Field F](u:InExp d)(c:F)(e:OutExp d)
  (he:e∈(localConstraintAt m 0 0 (monomial u c)).support):
  deg (outJet e)=totalJetDegree u:=by
 rw[degree_out]
 exact of_not_not fun hn=>(mem_support_iff.mp he) (coeff_localConstraintAt_eq_zero_of_weight_ne 0
  (isWeightedHomogeneous_monomial jetDegreeWeight u c rfl) e hn)
end Koala73
end
end

section
set_option maxHeartbeats 700000
namespace Koala73
open Finset PolynomialDifferential ReedSolomon.HiddenDerivative
noncomputable section
def srcShift(d W B L K H:ℕ):=
 ∑q∈range (B+1),(slice d q W).card*(L-K*q)*(H+1-q)
def billShift(d W B m H:ℕ)(cut:ℕ→ℕ):=
 ∑q∈range (B+1),price d W m cut q*(H+1-q)
theorem source_shifts(d W B L K H:ℕ):
  ∑j,(H+1-totalJetDegree (SourceColumn.enumerate (source d W B L K) j).exponent) =
   srcShift d W B L K H:=by
 let s:=source d W B L K
 have h: ∑j,(H+1-totalJetDegree (SourceColumn.enumerate s j).exponent) =
   ∑u∈s,(H+1-totalJetDegree u):=by
  simp only[SourceColumn.exponent_enumerate]
  rw[Equiv.sum_comp (Fintype.equivFin (↑s)).symm (fun i=>H+1-totalJetDegree i.val)]
  exact sum_attach s (fun u=>H+1-totalJetDegree u)
 rw[h]
 unfold s source
 rw[sum_image (expOf_injOn _ _ _ _),inSet,sum_sigma,srcShift]
 apply sum_congr rfl
 intro q hq
 rw[sum_sigma,Nat.mul_assoc,←Nat.nsmul_eq_mul (slice d q W).card,←sum_const]
 apply sum_congr rfl
 intro e he
 simp only[←degree_in,inJet_exp,(mem_slice.mp he).1,sum_const,card_range,smul_eq_mul]
end
def fastShiftSource(U:ℕ→ℕ→ℕ)(d W B L K H:ℕ):=
 sumNat (fun q=>fastCard U d q W*(L-K*q)*(H+1-q)) (B+1)
def fastShiftBill(U:ℕ→ℕ→ℕ)(d W B m H:ℕ)(cut:ℕ→ℕ):=
 sumNat (fun q=>
  ((cut q*fastCard U d q W+readBox U d q (W-cut q)-readBox U d q W) +
  readBox U d q (m+W-q-cut q))*(H+1-q)) (B+1)
variable{U:ℕ→ℕ→ℕ}{d W V B m:ℕ}
lemma fastShiftSource_eq(hu:TableOK U d V)(hW:W<V)(B L K H:ℕ):
  fastShiftSource U d W B L K H=srcShift d W B L K H:=by
 simp only[fastShiftSource,sumNat_eq,fastCard_eq hu hW,srcShift]
lemma fastShiftBill_eq(hu:TableOK U d V)(hW:W<V){cut:ℕ→ℕ}
  (hv:allNat (fun q=>decide (m+W-q-cut q≤V)) (B+1))(H:ℕ):
  fastShiftBill U d W B m H cut=billShift d W B m H cut:=by
 rw[fastShiftBill,sumNat_eq,billShift]
 apply sum_congr rfl
 intro q hq
 have h:m+W-q-cut q≤V:=of_decide_eq_true (allNat_get hv q (mem_range.mp hq))
 rw[fastCard_eq hu hW,hu.read _ _ _ le_rfl (show W-cut q≤V by omega),
  hu.read _ _ _ le_rfl hW.le,hu.read _ _ _ le_rfl h,price,inPrice,outPrice,source_bill]
end Koala73
end
end
end GroupLegacyPart006

section GroupLegacyPart007
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.


section
set_option autoImplicit false
section
set_option maxHeartbeats 900000
noncomputable section
namespace Koala73
open Finset MvPolynomial PolynomialDifferential ReedSolomon.HiddenDerivative
variable{d m B W:ℕ}{F:Type*} [Field F]{ι κ:Type*} [Fintype ι][Fintype κ]
def rwgt(r:LowContactIndex d m):=r.1.weight (localJetDegreeWeight d)
def pwgt(r:ι×LowContactIndex d m):=rwgt r.2
theorem local_layer_bound(q:ℕ)(cut:ℕ→ℕ)(a y:F)(P:κ→DifferentialPolynomial F d)
  (hb:∀j u,u∈(P j).support→totalJetDegree u≤B)
  (hw:∀j u,u∈(P j).support→fullDerivativeJetWeight u≤W):
  Matrix.rank (part (fun r j=>localConstraintCoordinatesAt m a y (P j) r:
   Matrix (LowContactIndex d m) κ F) rwgt q)≤price d W m cut q:=by
 classical
 let M:Matrix (LowContactIndex d m) κ F:=part (fun r j=>
  localConstraintCoordinatesAt m a y (P j) r) rwgt q
 let U:=restrictSupport F (↑(inPart d W q cut):Set (InExp d))
 let V:=restrictSupport F (↑(outPart d W m q cut):Set (OutExp d))
 let bU:=basisRestrictSupport F (↑(inPart d W q cut):Set (InExp d))
 let bV:=basisRestrictSupport F (↑(outPart d W m q cut):Set (OutExp d))
 let _:Module.Finite F U:=Module.Finite.of_basis bU
 let _:Module.Finite F V:=Module.Finite.of_basis bV
 let g:LocalPolynomial F d →ₗ[F] (LowContactIndex d m→F):=
  LinearMap.pi fun r=>if rwgt r=q then lcoeff F r.1 else 0
 have hg (p:LocalPolynomial F d) (r:LowContactIndex d m):
   g p r=if rwgt r=q then p.coeff r.1 else 0:=by
  by_cases hr:rwgt r=q<;>simp[g,hr]
 let f:=g.comp (localConstraintAt m 0 0)
 have dimU:Module.finrank F U≤ inPrice d W q cut:=by
  refine le_trans ?_ (in_part_card cut)
  rw[←Fintype.card_coe]
  exact(Module.finrank_eq_card_basis bU).le
 have dimV:Module.finrank F V≤outPrice d W m q cut:=by
  refine le_trans ?_ (out_part_card cut)
  rw[←Fintype.card_coe]
  exact(Module.finrank_eq_card_basis bV).le
 have hspan:Submodule.span F (Set.range M.col)≤U.map f⊔V.map g:=by
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  have hc:M.col j=f (globalPointTranslation a y (P j)):=by
   rw[show f (globalPointTranslation a y (P j)) =
     g (localConstraintAt m a y (P j)) from
    congrArg g (localConstraintAt_eq_zero_globalPointTranslation a y (P j)).symm]
   ext r
   rw[hg]
   change (if rwgt r=q then (unscaledLocalSubstitution d a y (P j)).coeff r.1 else 0) =
    if rwgt r=q then (projectLowContact m (unscaledLocalSubstitution d a y (P j))).coeff r.1 else 0
   simp[coeff_projectLowContact,r.2]
  rw[hc,as_sum (globalPointTranslation a y (P j)),map_sum]
  apply Submodule.sum_mem
  intro u hu
  by_cases he:totalJetDegree u=q
  case neg=>
   suffices f (monomial u ((globalPointTranslation a y (P j)).coeff u))=0 by
    rw[this]
    exact Submodule.zero_mem _
   ext r
   rw[LinearMap.comp_apply,hg]
   split
   next hr=>
    exact coeff_localConstraintAt_eq_zero_of_weight_ne 0
     (isWeightedHomogeneous_monomial jetDegreeWeight u _ rfl) r.1
     (fun hh=>he (hh.symm.trans hr))
   next=>rfl
  by_cases hu':u∈early d W B cut
  · apply Submodule.mem_sup_left
    exact⟨_,(monomial_mem_restrictSupport F).mpr (.inl (in_of_early hu' he)),rfl⟩
  · have hb':=totalJetDegree_le_of_mem_globalPointTranslation_support a y (hb j) hu
    have hw':fullDerivativeJetWeight u≤W:=mem_restrictWeightAtMost.mp
     (globalPointTranslation_mem_restrictWeightAtMost (w:=jetDerivativeWeight)
      (by simp) (by simp) a y (mem_restrictWeightAtMost.mpr (hw j))) u hu
    apply Submodule.mem_sup_right
    refine⟨localConstraintAt m 0 0 (monomial u ((globalPointTranslation a y (P j)).coeff u)),?_,rfl⟩
    change localConstraintAt m 0 0 (monomial u ((globalPointTranslation a y (P j)).coeff u)) ∈
     restrictSupport F (↑(outPart d W m q cut):Set (OutExp d))
    rw[mem_restrictSupport_iff]
    intro e he'
    exact out_of_late (row_support _ cut hb' hw' hu' e he') ((local_part_degree _ _ _ he').trans he)
 change M.rank≤_
 rw[Matrix.rank_eq_finrank_span_cols]
 refine(Submodule.finrank_mono hspan).trans ?_
 have h1:=Submodule.finrank_sup_add_finrank_inf_eq (U.map f) (V.map g)
 have h2:=Submodule.finrank_map_le f U
 have h3:=Submodule.finrank_map_le g V
 exact(Nat.le_add_right _ _).trans (h1.le.trans
  (Nat.add_le_add (h2.trans dimU) (h3.trans dimV)))
open Polynomial
theorem all_layer_bound(q:ℕ){K:Type*} [Field K](φ:(Polynomial F) →+* K)
  (cut:ℕ→ℕ)(centers:ι→F)(w:ι→(Polynomial F))(cols:κ→ SourceColumn d)
  (hb:∀j,totalJetDegree (cols j).exponent≤B)
  (hw:∀j,fullDerivativeJetWeight (cols j).exponent≤W):
  ((part (supportedLocalConstraintMatrix m (fun i=>Polynomial.C (centers i)) w cols)
   (fun r=>pwgt r.val) q).map φ).rank≤Fintype.card ι*price d W m cut q:=by
 let A:=localConstraintMatrix m (fun i=>Polynomial.C (centers i)) w cols
 have hm:(part A pwgt q).map φ=part (A.map φ) pwgt q:=by
  ext i j
  simp[part,apply_ite φ]
 refine le_trans (Matrix.rank_submatrix_le ((part A pwgt q).map φ)
  (Subtype.val:localConstraintSupportedRows m (fun i=>Polynomial.C (centers i)) w cols→_)
  id) ?_
 rw[hm]
 unfold A
 have he:(localConstraintMatrix m (fun i=>Polynomial.C (centers i)) w cols).map φ =
   localConstraintMatrix m (fun i=>φ (Polynomial.C (centers i))) (fun i=>φ (w i)) cols:=by
  ext r j
  simp only[Matrix.map_apply,localConstraintMatrix_apply]
  rw[←MvPolynomial.coeff_map,map_unscaledLocalSubstitution]
  simp[SourceColumn.polynomial]
 rw[he]
 refine(Matrix.rank_prod_rows_le_sum _).trans ?_
 rw[←Finset.card_univ, ←smul_eq_mul, ←Finset.sum_const]
 apply sum_le_sum
 intro i _
 have hi:∀j u,u∈((cols j).polynomial (R:=K)).support→u=(cols j).exponent:=by
  intro j u hu
  simpa using MvPolynomial.support_monomial_subset hu
 exact local_layer_bound (m:=m) (d:=d) q cut (φ (Polynomial.C (centers i))) (φ (w i))
  (fun j=>(cols j).polynomial)
  (fun j u hu=>(hi j u hu).symm ▸ hb j) (fun j u hu=>(hi j u hu).symm ▸ hw j)
end Koala73
end
end

section
set_option maxHeartbeats 650000
noncomputable section
namespace Koala73
open Polynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open Polynomial.Bivariate
variable{F:Type*} [Field F]{g D E d:ℕ}
end Koala73
end
end

section
set_option maxHeartbeats 800000
noncomputable section
namespace Koala73
open Polynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open Polynomial.Bivariate
universe u v
variable{F:Type u} [Field F]{ι:Type v}{g D E d m t W B A:ℕ}
theorem zero_by_contacts{P:F[X]}(x:ι ↪ F)(s:Finset ι)
  (hc:∀i∈s,(X-C (x i))^m∣P)(hd:P.natDegree< m*s.card):P=0:=by
 have hh:(∏i∈s,(X-C (x i))^m)∣P:=by
  apply Finset.prod_dvd_of_coprime _ hc
  intro i _ j _ hn
  exact(pairwise_coprime_X_sub_C x.injective hn).pow
 rw[prod_pow] at hh
 by_contra hne
 have he:=natDegree_le_of_dvd hh hne
 rw[natDegree_pow,natDegree_prod_of_monic s (fun i=>X-C (x i)) (fun i _=>monic_X_sub_C (x i))] at he
 simp only[natDegree_X_sub_C,sum_const,smul_eq_mul,mul_one] at he
 exact(not_le.mpr hd) he
structure Raw(d W B D m E H:ℕ) (x:ι ↪ F) (w:ι→F[X]) where
 Q:DifferentialPolynomial F[X] d
 height:∀u,(Q.coeff u).natDegree≤H
 unit:∀z:F,MvPolynomial.map (evalRingHom z) Q≠0
 support:∀u∈Q.support,u∈source d W B E D
 localEq:∀i,SatisfiesLocalConstraints m (C (x i)) (w i) Q
end Koala73
end
end

section
set_option maxHeartbeats 900000
noncomputable section
namespace Koala73
open Polynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
universe u v
variable{F:Type u} [Field F]{ι:Type v}{D E d m W B H:ℕ}
def Joint{x:ι ↪ F}{w:ι→F[X]}(P:Raw d W B D m E H x w):=
 ∀u∈P.Q.support,(P.Q.coeff u).natDegree+totalJetDegree u≤H
end Koala73
end
end
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73
open Polynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open scoped Matrix

section
universe u v w
variable{F:Type u} [Field F]{ι:Type v}{D E d m W B H:ℕ}
theorem sum_block_ranks{κ:Type*} [Fintype κ][Fintype ι]
  {ρ:ι→Type w} [∀i,Finite (ρ i)](M:Matrix (Σ i,ρ i) κ F):
  M.rank≤ ∑i,(M.submatrix (Sigma.mk i) id).rank:=by
 classical
 let A:=fun i=>M.submatrix (Sigma.mk i) id
 let S:=fun i=>Submodule.span F (Set.range (A i).row)
 have hspan:Submodule.span F (Set.range M.row)≤ ⨆ i,S i:=by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨i,r⟩,rfl⟩
  exact(le_iSup S i) (Submodule.subset_span ⟨r,rfl⟩)
 have sub (J:Finset ι):Module.finrank F ((⨆ i∈J,S i):Submodule F (κ→F))≤ ∑i∈J,Module.finrank F (S i):=by
  induction J using Finset.induction_on with
  | empty=>simp
  | @insert i J hi ih=>
   rw[Finset.iSup_insert,sum_insert hi]
   have hh:=Submodule.finrank_sup_add_finrank_inf_eq (S i) ((⨆ j∈J,S j):Submodule F (κ→F))
   omega
 rw[Matrix.rank_eq_finrank_span_row]
 refine(Submodule.finrank_mono hspan).trans ?_
 have hu:(⨆ i,S i)≤ ⨆ i∈univ,S i:=by
  refine iSup_le fun i=>le_iSup_of_le i ?_
  exact le_iSup (fun _:i∈univ=>S i) (mem_univ _)
 exact(Submodule.finrank_mono hu).trans ((sub univ).trans
  (sum_le_sum fun i _=>(Matrix.rank_eq_finrank_span_row (A i)).ge))
variable[Fintype ι]{κ:Type*} [Fintype κ]{ρ:ι→Type w} [∀i,Finite (ρ i)]
theorem join_layers(M:∀i,Matrix (ρ i) κ F[X])(wr:∀i,ρ i→ℕ)(wc:κ→ℕ)
  (hcol:∀j,wc j≤B)
  (hdegree:∀i r j,wr i r≤wc j→(M i r j).natDegree≤wc j-wr i r)
  (hzero:∀i r j,wc j<wr i r→M i r j=0)
  (φ:F[X] →+* RatFunc F)(hinj:Function.Injective φ)(charge:ι→ℕ→ℕ)
  (hr:∀i q,q≤B→((part (M i) (wr i) q).map φ).rank≤charge i q)
  (hs: ∑i, ∑q∈range (B+1),charge i q*(H+1-q) < ∑j,(H+1-wc j)):
  ∃v:κ→F[X],(∀i,M i *ᵥ v=0) ∧
   (∀j,v j∈degreeLT F (H+1-wc j))∧Ideal.span (Set.range v)= ⊤ := by
 let N:Matrix (Σ i,ρ i) κ F[X]:=fun r j=>M r.1 r.2 j
 let rwt:(Σ i,ρ i)→ℕ:=fun r=>wr r.1 r.2
 let bill:=fun q=> ∑i,charge i q
 have bound (q:ℕ) (hq:q≤B):((part N rwt q).map φ).rank≤bill q:=by
  exact(sum_block_ranks _).trans (sum_le_sum fun i _=>hr i q hq)
 have fee: ∑q∈range (B+1),bill q*(H+1-q) < ∑j,(H+1-wc j):=by
  simp only[bill,sum_mul]
  rw[sum_comm]
  exact hs
 obtain⟨v,_,hv,ha,hg⟩:=layered_kernel N rwt wc B H hcol
  (fun r=>hdegree r.1 r.2) (fun r=>hzero r.1 r.2) φ hinj bill bound fee
 refine⟨v,fun i=> ?_,ha,hg⟩
 exact funext fun r=>congrFun hv ⟨i,r⟩
end

section
universe u v w
variable{F:Type u} [Field F]{ι:Type v}{D E d m W B H:ℕ}
def noPoints(F:Type u):Fin 0 ↪ F:=⟨Fin.elim0,fun i=>i.elim0⟩
abbrev FreeRule(F:Type u) [Field F] (d W B D E H:ℕ):=
 Raw d W B D 0 E H (noPoints F) (fun i=>i.elim0)
theorem nonuniform[Fintype ι](x:ι ↪ F)(w:ι→F[X])
  (hw:∀i,(w i).natDegree≤1)
  (m:ι→ℕ)(cut:ι→ℕ→ℕ)
  (hs: ∑i,billShift d W B (m i) H (cut i)<srcShift d W B E D H):
  ∃R:FreeRule F d W B D E H,Joint R ∧
   ∀i,SatisfiesLocalConstraints (m i) (C (x i)) (w i) R.Q:=by
 classical
 let S:=source d W B E D
 let cols:=SourceColumn.enumerate S
 let a:=fun (i:ι) (_:Unit)=>C (x i)
 let b:=fun (i:ι) (_:Unit)=>w i
 let ρ:=fun i=>localConstraintSupportedRows (m i) (a i) (b i) cols
 let M:=fun i=>supportedLocalConstraintMatrix (m i) (a i) (b i) cols
 let wr:=fun i (r:ρ i)=>pwgt r.val
 let wc:=fun j=>totalJetDegree (cols j).exponent
 have hb:=fun j=>source_bounds (d:=d) (W:=W) (B:=B) (L:=E) (K:=D)
  (SourceColumn.exponent_enumerate_mem S j)
 have hd:∀i r j,wr i r≤wc j→(M i r j).natDegree≤wc j-wr i r:=by
  intro i r j _
  have h:=natDegree_localConstraintMatrix_le_sub (m i) 1 (fun _:Unit=>x i) (b i)
   (fun _=>hw i) cols r.val j
  rw[one_mul,←SourceColumn.totalJetDegree_exponent] at h
  exact h
 have hz:∀i r j,wc j<wr i r→M i r j=0:=by
  intro i r j hj
  apply localConstraintMatrix_eq_zero_of_lt (m i) (a i) (b i) cols r.val j
  rw[←SourceColumn.totalJetDegree_exponent]
  exact hj
 let φ:=algebraMap F[X] (RatFunc F)
 let charge:=fun i q=>price d W (m i) (cut i) q
 have hr:∀i q,q≤B→((part (M i) (wr i) q).map φ).rank≤charge i q:=by
  intro i q _
  have he:=all_layer_bound (m:=m i) q φ (cut i) (fun _:Unit=>x i) (b i)
   cols (fun j=>(hb j).1) (fun j=>(hb j).2.1)
  rw[Fintype.card_unit,one_mul] at he
  exact he
 have hsum: ∑i, ∑q∈range (B+1),charge i q*(H+1-q) < ∑j,(H+1-wc j):=by
  unfold wc cols S charge
  rw[source_shifts]
  exact hs
 obtain⟨v,hv,ha,hprim⟩:=join_layers M wr wc (B:=B) (H:=H)
  (fun j=>(hb j).1) hd hz φ (IsFractionRing.injective _ _) charge hr hsum
 have hvh:∀j,(v j).natDegree≤H:=fun j=>natDegree_le_of_mem_degreeLT_succ
  (degreeLT_mono (Nat.sub_le _ _) (ha j))
 have hc (i:ι):=(localConstraintMatrix_mulVec_eq_zero_iff (m i) (a i) (b i) cols v).mp
  ((supportedLocalConstraintMatrix_mulVec_eq_zero_iff (m i) (a i) (b i) cols v).mp (hv i)) ()
 have mem:∀u∈(SourceColumn.interpolant cols v).support, ∃j,u=(cols j).exponent:=by
  intro u hu
  obtain⟨j,_,hj⟩:=mem_biUnion.mp (MvPolynomial.support_sum hu)
  exact⟨j,by simpa using MvPolynomial.support_monomial_subset hj⟩
 have hsupp:∀u∈(SourceColumn.interpolant cols v).support,u∈S:=by
  intro u hu
  obtain⟨j,rfl⟩:=mem u hu
  exact SourceColumn.exponent_enumerate_mem S j
 have hunit:=fun z:F=>SourceColumn.map_interpolant_ne_zero (SourceColumn.enumerate_injective S)
  (evalRingHom z) (Ideal.comp_ne_zero_of_span_range_eq_top hprim _)
 refine⟨⟨SourceColumn.interpolant cols v,SourceColumn.coeff_interpolant_natDegree_le cols v hvh,
  hunit,hsupp,fun i=>i.elim0⟩,?_,hc⟩
 intro u hu
 obtain⟨j,rfl⟩:=mem u hu
 change ((SourceColumn.interpolant cols v).coeff (cols j).exponent).natDegree+wc j≤H
 have hn:=MvPolynomial.mem_support_iff.mp hu
 change (SourceColumn.interpolant cols v).coeff (cols j).exponent≠0 at hn
 rw[SourceColumn.coeff_interpolant (SourceColumn.enumerate_injective S)] at hn ⊢
 have hlt:=(natDegree_lt_iff_degree_lt hn).mpr (mem_degreeLT.mp (ha j))
 omega
end

section
universe u v w
variable{F:Type u} [Field F]{ι:Type v}{D E d m W B H:ℕ}
theorem zero_by_orders{P:F[X]}(x:ι ↪ F)(s:Finset ι)(m:ι→ℕ)
  (hc:∀i∈s,(X-C (x i))^(m i)∣P)(hd:P.natDegree < ∑i∈s,m i):P=0:=by
 have hh:(∏i∈s,(X-C (x i))^(m i))∣P:=by
  apply Finset.prod_dvd_of_coprime _ hc
  intro i _ j _ hn
  exact(pairwise_coprime_X_sub_C x.injective hn).pow
 by_contra hne
 have he:=natDegree_le_of_dvd hh hne
 rw[natDegree_prod_of_monic s (fun i=>(X-C (x i))^(m i))
  (fun i _=>(monic_X_sub_C (x i)).pow _)] at he
 simp only[natDegree_pow,natDegree_X_sub_C,mul_one] at he
 exact(not_le.mpr hd) he
theorem apply_orders(x:ι ↪ F)(w:ι→F[X])(R:FreeRule F d W B D E H)(m:ι→ℕ)
  (hc:∀i,SatisfiesLocalConstraints (m i) (C (x i)) (w i) R.Q)
  (hl:0<E)(z:F)(p:F[X])(hp:p.natDegree≤D)
  (t:Finset ι)(ht:E≤ ∑i∈t,m i)
  (he:∀i∈t,p.eval (x i)=(w i).eval z):
  differentialSpecialization (MvPolynomial.map (evalRingHom z) R.Q) p=0:=by
 have hw:differentialWeightedDegree D (MvPolynomial.map (evalRingHom z) R.Q)<E:=by
  rw[differentialWeightedDegree,MvPolynomial.weightedTotalDegree,Finset.sup_lt_iff hl]
  intro a ha
  have hm:=MvPolynomial.support_map_subset (evalRingHom z) R.Q ha
  exact(source_bounds (R.support a hm)).2.2
 refine zero_by_orders x t m ?_ ((natDegree_differentialSpecialization_le _ _ hp).trans_lt
  (hw.trans_le ht))
 intro i hi
 apply X_sub_C_pow_dvd_differentialSpecialization_of_contact _ _ _ _ (he i hi)
 have hg:=SatisfiesLocalConstraints.map (evalRingHom z) (m i) (C (x i)) (w i) R.Q (hc i)
 simpa using hg
end
end Koala73
end
end

section
set_option maxHeartbeats 600000
noncomputable section
namespace Koala73.Geometry
open Finset Polynomial
open scoped Classical
variable{σ E:Type*} [Field E][IsAlgClosed E][Fintype σ]
variable{w:σ→ℕ}{b:ℕ}{x y c:σ→E}{T:Finset (σ→E)}
def project(w:σ→ℕ)(c x:σ→E):=fun i=>c i+x i^w i
def fibre(w:σ→ℕ)(c y:σ→E):=
 Fintype.piFinset fun i=>nthRootsFinset (w i) (y i-c i)
theorem mem_fibre(hw:∀i,0<w i):
  x∈fibre w c y↔project w c x=y:=by
 rw[fibre,Fintype.mem_piFinset,funext_iff]
 exact forall_congr' fun i=>(mem_nthRootsFinset (hw i) _).trans
  (by unfold project;rw[eq_sub_iff_add_eq'])
theorem card_fibre(hw:∀i,(w i:E)≠0)(hc:∀i,y i≠c i):
  (fibre w c y).card= ∏i,w i:=by
 rw[fibre,Fintype.card_piFinset]
 apply prod_congr rfl
 intro i _
 have hsep:=separable_X_pow_sub_C (y i-c i) (hw i) (sub_ne_zero.mpr (hc i))
 rw[nthRootsFinset_def,nthRoots,Multiset.toFinset_card_of_nodup (nodup_roots hsep),
  IsAlgClosed.card_roots_eq_natDegree,natDegree_X_pow_sub_C]
theorem full_fibres(hw:∀i,0<w i)(hchar:∀i,(w i:E)≠0)
  (T:Finset (σ→E)):
  ∃(c:σ→E) (U:Finset (σ→E)),
   U.card=T.card * ∏i,w i∧ ∀x∈U,project w c x∈T:=by
 choose c hc using fun i:σ=>exists_notMem (T.image fun y=>y i)
 refine⟨c,T.biUnion (fibre w c),?_,?_⟩
 · have hd:(↑T:Set (σ→E)).PairwiseDisjoint (fibre w c):=by
    intro x _ y _ hne
    apply disjoint_left.mpr
    intro z hx hy
    exact hne (((mem_fibre hw).mp hx).symm.trans ((mem_fibre hw).mp hy))
   rw[card_biUnion hd]
   refine sum_const_nat fun y hy=>card_fibre hchar (fun i he=> ?_)
   exact hc i (mem_image.mpr ⟨y,hy,he⟩)
 · intro x hx
   obtain⟨y,hy,hxy⟩:=mem_biUnion.mp hx
   rwa[(mem_fibre hw).mp hxy]
end Koala73.Geometry
end
end
section
set_option maxHeartbeats 700000

section
noncomputable section
namespace Koala73.Geometry
open MvPolynomial PolynomialDifferential
open scoped Polynomial
variable{F E:Type*} [Field F][Field E]{d:ℕ}
variable{σ:Type*}
def pull(w:σ→ℕ)(c:σ→E):RingN σ E →ₐ[E] RingN σ E:=
 aeval fun i=>C (c i)+X i^w i
theorem eval_pull(w:σ→ℕ)(c x:σ→E)(Q:RingN σ E):
  eval x (pull w c Q)=eval (project w c x) Q:=by
 induction Q using MvPolynomial.induction_on with
 | C a=>simp[pull]
 | add p q hp hq=>simp only[map_add,hp,hq]
 | mul_X p i hp=>
  rw[map_mul,map_mul,hp,map_mul,eval_X]
  simp[pull,project]
theorem pull_injective[IsAlgClosed E](w:σ→ℕ)(hw:∀i,0<w i)(c:σ→E):
  Function.Injective (pull w c):=by
 intro P Q he
 apply MvPolynomial.funext
 intro y
 choose x hx using fun i=>IsAlgClosed.exists_pow_nat_eq (y i-c i) (hw i)
 have hproj:project w c x=y:=by
  funext i
  simp[project,hx]
 rw[←hproj,←eval_pull,←eval_pull,he]
end Koala73.Geometry
end
end

section
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry
open MvPolynomial Finset Filter
open scoped Classical
variable{σ k:Type*} [Field k]
local notation "R" => MvPolynomial σ k
open scoped Polynomial
theorem thick_eq_pow(x:σ→k)(t:ℕ):thick x t=thick x 1^t:=by
 have hb:Function.Bijective (around x):=by
  have hl:Function.LeftInverse (around (-x)) (around x):=fun f=>by
   simpa only[neg_neg] using around_around (-x) f
  exact⟨hl.injective,fun f=>⟨_,around_around x f⟩⟩
 conv_rhs=>rw[←Ideal.comap_map_of_bijective (around x) hb (I:=thick x 1^t),Ideal.map_pow,thick,
  Ideal.map_comap_of_surjective _ hb.2,pow_one]
 rfl
theorem thick_pull(w:σ→ℕ)(c x:σ→k){p:R}{t:ℕ}
  (hp:p∈thick (project w c x) t):pull w c p∈thick x t:=by
 have h1:(thick (project w c x) 1).map (pull w c)≤thick x 1:=by
  rw[Ideal.map_le_iff_le_comap]
  intro g hg
  change pull w c g∈thick x 1
  rw[thick_one,aeval_eq_eval,eval_pull,←aeval_eq_eval]
  exact thick_one.mp hg
 have ht:(thick (project w c x) t).map (pull w c)≤thick x t:=by
  rw[thick_eq_pow,thick_eq_pow x,Ideal.map_pow]
  exact Ideal.pow_right_mono (n:=t) h1
 apply ht
 exact Ideal.mem_map_of_mem _ hp
end Koala73.Geometry
end
end
end
end
end GroupLegacyPart007

section GroupLegacyPart008
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.


section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry
open MvPolynomial Finset Filter
open scoped Classical
variable{σ k:Type*} [Field k]
local notation "R" => MvPolynomial σ k
variable{p q:MvPolynomial σ k}{x c:σ→k}{w:σ→ℕ}{n:ℕ}
theorem partial_around(i:σ)(p:R)(x:σ→k):
  pderiv i (around x p)=around x (pderiv i p):=by
 induction p using MvPolynomial.induction_on with
 | C a=>simp[around]
 | add p q hp hq=>rw[map_add,map_add,hp,hq,map_add,map_add]
 | mul_X p j hp=>
  rw[map_mul,pderiv_mul,hp,pderiv_mul,map_add,map_mul,map_mul]
  by_cases h:j=i
  · subst j;simp[around]
  · simp[around,pderiv_X_of_ne h]
theorem partial_thick(i:σ)(hp:p∈thick x (n+1)):
  pderiv i p∈thick x n:=by
 rw[in_thick]
 intro a ha
 rw[←partial_around,coeff_pderiv,in_thick.mp hp _ (by
  rw[map_add,Finsupp.degree_single];omega),zero_mul]
theorem partial_degree(i:σ)(hp:pderiv i p≠0):
  (pderiv i p).totalDegree+1≤p.totalDegree:=by
 obtain⟨a,ha⟩:=support_nonempty.mpr hp
 have hb (a) (ha:a∈(pderiv i p).support):Finsupp.degree a+1≤p.totalDegree:=by
  have he:a+Finsupp.single i 1∈p.support:=by
   rw[mem_support_iff]
   exact left_ne_zero_of_mul (by rw[←coeff_pderiv];exact mem_support_iff.mp ha)
  have he':Finsupp.degree (a+Finsupp.single i 1)≤p.totalDegree:=le_totalDegree he
  rwa[map_add,Finsupp.degree_single] at he'
 have hh:(pderiv i p).totalDegree≤p.totalDegree-1:=by
  rw[totalDegree,Finset.sup_le_iff]
  intro u hu
  change Finsupp.degree u≤_
  have:=hb u hu
  omega
 have:=hb a ha
 omega
theorem pow_degree(hp:p≠0)(n:ℕ):(p^n).totalDegree=n*p.totalDegree:=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[pow_succ,totalDegree_mul_of_isDomain (pow_ne_zero _ hp) hp,ih,Nat.succ_mul]
end Koala73.Geometry
end
end
end GroupLegacyPart008

section GroupLegacyPart009
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.


section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry
open MvPolynomial Finset Filter
open scoped Classical
variable{σ k:Type*} [Field k]
local notation "R" => MvPolynomial σ k
variable{p q:MvPolynomial σ k}{w:σ→ℕ}{i:σ}{a:σ →₀ ℕ}{l:ℕ}
theorem coord_term{i:σ}(hi:i∈p.vars):∃a∈p.support,0<a i:=by
 by_contra! hh
 exact mem_vars_iff_degreeOf_ne_zero.mp hi
  (Nat.eq_zero_of_le_zero (degreeOf_le_iff.mpr hh))
theorem lower_term{a:σ →₀ ℕ}(hi:0<a i):
  ∃u,a=u+Finsupp.single i 1:=by
 have hm:Finsupp.single i 1≤a:=Finsupp.single_le_iff.mpr hi
 exact⟨_,(tsub_add_cancel_of_le hm).symm⟩
theorem term_step[CharP k l](hp:p.totalDegree<l)
  (ha:a+Finsupp.single i 1∈p.support):
  a∈(pderiv i p).support:=by
 rw[mem_support_iff,coeff_pderiv,←Nat.cast_add_one]
 refine mul_ne_zero (mem_support_iff.mp ha) ?_
 have h:a i+1<l:=by
  simpa using (le_degreeOf_of_mem_support i ha).trans_lt
   ((degreeOf_le_totalDegree p i).trans_lt hp)
 exact fun he=>Nat.not_dvd_of_pos_of_lt (by omega) h ((CharP.cast_eq_zero_iff k l _).mp he)
theorem active_partial[CharP k l](hp:p.totalDegree<l)(hi:i∈p.vars):
  pderiv i p≠0:=by
 obtain⟨e,he,hi⟩:=coord_term hi
 obtain⟨a,rfl⟩:=lower_term hi
 exact support_nonempty.mp ⟨a,term_step hp he⟩
end Koala73.Geometry
end
end
end GroupLegacyPart009

section GroupLegacyPart010
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.


section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry
open MvPolynomial Finset Filter
open scoped Classical
variable{σ k:Type*} [Field k]
local notation "R" => MvPolynomial σ k
open scoped Polynomial nonZeroDivisors
variable{A L E:Type*} [CommRing A][IsDomain A][Field L][Field E]
 [Algebra A L][IsFractionRing A L][Algebra L E]
variable[Fintype σ]
def mix(s:Finset (σ →₀ ℕ))(p:(σ →₀ ℕ)→ A):MvPolynomial σ A:=
 ∑a∈s,monomial a (p a)
omit [Fintype σ] [IsDomain A] in
theorem mix_support(s:Finset (σ →₀ ℕ))(p:(σ →₀ ℕ)→ A){a:σ →₀ ℕ}:
  a∈(mix s p).support↔a∈s∧p a≠0:=by
 rw[mem_support_iff,mix,coeff_sum]
 by_cases h:a∈s<;>simp[coeff_monomial,h]
end Koala73.Geometry
end
end
end GroupLegacyPart010

section GroupLegacyPart011
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.


section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry
open MvPolynomial Finset Filter
open scoped Classical
variable{σ k:Type*} [Field k]
local notation "R" => MvPolynomial σ k
open scoped Polynomial
local notation "Poly" => MvPolynomial σ (Polynomial k)
def dotC(p:Poly):Poly:=mix p.support fun a=>Polynomial.derivative (p.coeff a)
theorem coeff_dotC(p:Poly)(a:σ →₀ ℕ):
  (dotC p).coeff a=Polynomial.derivative (p.coeff a):=by
 rw[dotC,mix,coeff_sum]
 by_cases ha:a∈p.support
 · simp[coeff_monomial,ha]
 · have h:=notMem_support_iff.mp ha
   simp[coeff_monomial,ha,h]
theorem dotC_support(p:Poly):(dotC p).support⊆p.support:=
 fun _ ha=>((mix_support _ _).mp ha).1
theorem dotC_C(u:(Polynomial k)):dotC (C u:Poly)=C (Polynomial.derivative u):=by
 ext1 a
 rw[coeff_dotC,coeff_C,coeff_C]
 split<;>simp
theorem dotC_add(p q:Poly):dotC (p+q)=dotC p+dotC q:=by
 ext1 a
 simp only[coeff_dotC,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,map_add]
theorem dotC_mul_X(p:Poly)(i:σ):dotC (p*X i)=dotC p*X i:=by
 ext1 a
 rw[coeff_dotC,coeff_mul_X',coeff_mul_X',coeff_dotC]
 split<;>simp
variable[Fintype σ]
def along(v:σ→ Poly)(p:Poly):Poly:=dotC p + ∑i,pderiv i p*v i
theorem along_add(v:σ→ Poly)(p q:Poly):along v (p+q)=along v p+along v q:=by
 simp only[along,dotC_add,map_add,add_mul,sum_add_distrib]
 abel
theorem along_mul_X(v:σ→ Poly)(p:Poly)(j:σ):
  along v (p*X j)=along v p*X j+p*v j:=by
 have he: ∑i,p*pderiv i (X j)*v i=p*v j:=by
  rw[sum_eq_single j]
  · simp
  · intro i _ hi;rw[pderiv_X_of_ne hi.symm];simp
  · simp
 rw[along,along,dotC_mul_X]
 simp only[pderiv_mul,add_mul,sum_add_distrib,he,sum_mul]
 rw[←add_assoc]
 exact congrArg (· + p*v j) (congrArg (dotC p*X j + ·)
  (sum_congr rfl fun _ _=>by ring))
theorem along_eval(v:σ→ Poly)(x:σ→(Polynomial k))
  (hv:∀j,eval x (v j)=Polynomial.derivative (x j))(p:Poly):
  eval x (along v p)=Polynomial.derivative (eval x p):=by
 induction p using MvPolynomial.induction_on with
 | C c=>simp[along,dotC_C]
 | add p q hp hq=>rw[along_add,map_add,hp,hq,map_add,map_add]
 | mul_X p i hp=>
  rw[along_mul_X,map_add,map_mul,map_mul,hp,hv,eval_X,map_mul,eval_X,Polynomial.derivative_mul]
end Koala73.Geometry
end
end
end GroupLegacyPart011

section GroupLegacyPart012
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.


section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry
open MvPolynomial Finset Filter
open scoped Classical
variable{σ k:Type*} [Field k]
local notation "R" => MvPolynomial σ k
variable{f g h:MvPolynomial σ k}{i:σ}{l r:ℕ}
end Koala73.Geometry
end
end
end GroupLegacyPart012

section GroupLegacyPart013
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.


section
set_option autoImplicit false
section
set_option maxHeartbeats 800000
noncomputable section
namespace Koala73
open Polynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open Polynomial.Bivariate
variable{F:Type*} [Field F]{ι:Type*}{g D E d m t W B H:ℕ}
end Koala73
end
end

section
set_option maxHeartbeats 480000
noncomputable section
namespace Koala73.Geometry
open MvPolynomial Finset
open scoped Classical
variable{σ E:Type*} [Field E]{w:σ→ℕ}{c:σ→E}
 {P:Ideal (RingN σ E)}
def downstairs(w:σ→ℕ)(c:σ→E)(P:Ideal (RingN σ E)):=
 P.comap (pull w c).toRingHom
theorem prime_down(hp:P.IsPrime):
  (downstairs w c P).IsPrime:=hp.comap _
end Koala73.Geometry
end
end
end
end GroupLegacyPart013

section GroupLegacyPart014
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.


section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry
open MvPolynomial Finset Filter
open scoped Classical
variable{σ k:Type*} [Field k]
local notation "R" => MvPolynomial σ k
variable[Finite σ]{T S:Finset (σ→k)}{I J P:Ideal (MvPolynomial σ k)}{d:ℕ}{b:ℕ→ℚ}
def rate(b:ℕ→ℚ)(I:Ideal R):ℚ:=
 b (dim I)*(affineHilbertPolynomial I).leadingCoeff
def Low(b:ℕ→ℚ)(T:Finset (σ→k))(I:Ideal R):Prop:=
 Cap (volume I T) (dim I) (rate b I)
theorem Low.zero(hz:b 0=1)(h:dim I=0):Low b T I:=by
 rw[Low,rate,Polynomial.leadingCoeff,show(affineHilbertPolynomial I).natDegree=0 from h,
  h,hz,one_mul]
 exact⟨Polynomial.C ((affineHilbertPolynomial I).coeff 0),by simp,by simp,
  Eventually.of_forall fun N=>by rw[Polynomial.eval_C];exact volume_dim_zero _ h _ _⟩
theorem Low.top(hz:b 0=1):Low b T (⊤ : Ideal R):=
 Low.zero hz (by simp[dim])
theorem Low.sub(hl:Low b T I)(hs:S⊆T):Low b S I:=by
 obtain⟨Q,hq,hc,he⟩:=hl
 refine⟨Q,hq,hc,?_⟩
 filter_upwards [he] with n hn
 exact le_trans (by exact_mod_cast (sum_le_sum_of_subset hs:
  volume I S n≤volume I T n)) hn
theorem Low.at_degree(hl:Low b T I)(hd:dim I≤d):
  Cap (volume I T) d (b d*(affineHilbertPolynomial I).coeff d):=by
 rcases hd.eq_or_lt with he|he
 · subst d;exact hl
 rw[Polynomial.coeff_eq_zero_of_natDegree_lt he,mul_zero]
 exact cap_raise hl he le_rfl
theorem Low.combine(hb:∀n,0<b n)(g:R)
  (ha:Low b T (I⊔Ideal.span {g}))(hc:Low b T (I.colon {g})):Low b T I:=by
 have h₁:dim (I⊔Ideal.span {g})≤dim I:=
  natDegree_affineHilbertPolynomial_le_of_le le_sup_left
 have h₂:dim (I.colon {g})≤dim I:=natDegree_affineHilbertPolynomial_le_of_le Ideal.le_colon
 refine Cap.plus (volume_subadd I g T) (ha.at_degree h₁) (hc.at_degree h₂) ?_
 rw[←mul_add]
 exact mul_le_mul_of_nonneg_left (hp_step (dim I) I g le_rfl) (hb _ |>.le)
theorem prime_of_large(hz:b 0=1)(hb:∀n,0<b n)(hi:¬ Low b T I):
  ∃P:Ideal R,P.IsPrime∧ ¬ Low b T P∧dim P≤dim I:=by
 induction I using WellFounded.induction (wellFounded_gt (α:=Ideal R)) with
 | h I ih=>
  by_cases hp:I.IsPrime
  · exact⟨I,hp,hi,le_rfl⟩
  have hn:I≠ ⊤ := fun he=>hi (he.symm ▸ Low.top hz)
  have he:∃f g:R,f*g∈I∧f∉I∧g∉I:=by
   by_contra! h
   exact hp ⟨hn,fun {f g} hm=>or_iff_not_imp_left.mpr (h f g hm)⟩
  obtain⟨f,g,hfg,hf,hg⟩:=he
  have ha:I<I⊔Ideal.span {g}:=lt_of_le_not_ge le_sup_left
   (fun h=>hg (h (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))))
  have hc:I<I.colon {g}:=lt_of_le_not_ge Ideal.le_colon
   (fun h=>hf (h (Submodule.mem_colon_singleton.mpr hfg)))
  by_cases hm:Low b T (I⊔Ideal.span {g})
  · obtain⟨P,hp,he,hd⟩:=ih _ hc (fun h=>hi (Low.combine hb g hm h))
    exact⟨P,hp,he,hd.trans (natDegree_affineHilbertPolynomial_le_of_le hc.le)⟩
  · obtain⟨P,hp,he,hd⟩:=ih _ ha hm
    exact⟨P,hp,he,hd.trans (natDegree_affineHilbertPolynomial_le_of_le ha.le)⟩
structure Selected(b:ℕ→ℚ) (T:Finset (σ→k)) (P:Ideal R):Prop where
 prime:P.IsPrime
 positive:0<dim P
 upper:dim P≤Nat.card σ
 heavy:¬ Low b T P
 below:∀J:Ideal R,dim J<dim P→ Low b T J
structure Concentrated(b:ℚ) (T:Finset (σ→k)) (P:Ideal R) where
 p:ℕ→ℚ
 pos:∀n,0<p n
 gap:p (dim P-1)*b≤p (dim P)
 chosen:Selected p T P
theorem Concentrated.prime{B:ℚ}(h:Concentrated B T P):P.IsPrime:=h.chosen.prime
theorem Concentrated.positive{B:ℚ}(h:Concentrated B T P):0<dim P:=h.chosen.positive
end Koala73.Geometry
end
end
end GroupLegacyPart014

section GroupLegacyPart015
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.


section
set_option autoImplicit false
section
set_option maxHeartbeats 700000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry
open MvPolynomial Finset Filter
open scoped Classical
variable{σ k:Type*} [Field k]
local notation "R" => MvPolynomial σ k
variable[Finite σ]{T S:Finset (σ→k)}{P:Ideal (MvPolynomial σ k)}{b:ℚ}
 {t:ℕ}{g:MvPolynomial σ k}
theorem rate_pos{b:ℕ→ℚ}(hb:∀n,0<b n)(hp:P.IsPrime):0<rate b P:=
 mul_pos (hb _) (leadingCoeff_affineHilbertPolynomial_pos hp.ne_top)
theorem Concentrated.cut_cap(h:Concentrated b T P)(hb:0<b)
  (hs:S⊆T)(hg:g∉P)(ht:0<t)(hv:∀x∈S,g∈thick x t)
  {q:ℚ}(hq:g.totalDegree<q*b*t):
  Cap (volume P S) (dim P) (q*rate h.p P):=by
 let J:=P⊔Ideal.span {g}
 obtain⟨hd,hc⟩:=
  principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime h.prime hg le_rfl
 have hp:=h.positive
 have hj:dim J<dim P:=hd.trans_lt (Nat.sub_lt hp (by decide))
 have hi:=((h.chosen.below J hj).sub hs).at_degree hd
 have hpos:0<q:=by
  by_contra! hq'
  have hm:=mul_nonpos_of_nonpos_of_nonneg
   (mul_nonpos_of_nonpos_of_nonneg hq' hb.le) (Nat.cast_nonneg t)
  exact(Nat.cast_nonneg _).not_gt (hq.trans_le hm)
 refine Cap.accumulate (volume_step P P g S · t Ideal.le_colon hv)
  hi ht hp (mul_pos hpos (rate_pos h.pos h.prime)) ?_
 have hcoef:0<(affineHilbertPolynomial P).leadingCoeff:=
  leadingCoeff_affineHilbertPolynomial_pos h.prime.ne_top
 have hh:0<(dim P:ℚ):=by exact_mod_cast hp
 have hh':=mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hq hh) hcoef
 have hv':0<q*t*(dim P:ℚ)*(affineHilbertPolynomial P).leadingCoeff:=
  mul_pos (mul_pos (mul_pos hpos (by positivity)) hh) hcoef
 calc
  _≤h.p (dim P-1)*(g.totalDegree*(dim P:ℚ) *
    (affineHilbertPolynomial P).leadingCoeff):=mul_le_mul_of_nonneg_left hc (h.pos _).le
  _<_:=mul_lt_mul_of_pos_left hh' (h.pos (dim P-1))
  _=h.p (dim P-1)*b *
    (q*t*(dim P:ℚ)*(affineHilbertPolynomial P).leadingCoeff):=by ring
  _≤_:=mul_le_mul_of_nonneg_right h.gap hv'.le
  _=_:=by rw[rate];ring
theorem Concentrated.impose(h:Concentrated b T P)(hb:0<b)
  (ht:0<t)(hv:∀x∈sites T P,g∈thick x t)
  (hdeg:g.totalDegree<b*(t:ℚ)):g∈P:=by
 by_contra hn
 have he:=h.cut_cap hb (show sites T P⊆T from filter_subset _ _) hn ht hv
  (q:=1) (by rwa[one_mul])
 rw[one_mul,show volume P (sites T P)=volume P T from funext (volume_sites P T)] at he
 exact h.chosen.heavy he
theorem Concentrated.samples(h:Concentrated b T P)(hb:0<b):
  (sites T P).Nonempty:=by
 by_contra hn
 have he:(1:R)∈P:=h.impose hb (t:=1) (by decide) (fun x hx=>(hn ⟨x,hx⟩).elim)
  (by simp[hb])
 exact h.prime.ne_top ((Ideal.eq_top_iff_one _).mpr he)
end Koala73.Geometry
end
end

section
set_option maxHeartbeats 900000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73
open Geometry Polynomial PolynomialDifferential ReedSolomon.HiddenDerivative Finset
open Polynomial.Bivariate
variable{F E:Type*} [Field F][Field E]{ι:Type*}{g D L d m t W B H:ℕ}
theorem centre_eval(φ:F[X] →+* E)(p:F[X]):
  (p.map (φ.comp C)).eval (φ X)=φ p:=by
 have he:(evalRingHom (φ X)).comp (mapRingHom (φ.comp C))=φ:=by
  ext<;>simp
 exact DFunLike.congr_fun he p
end Koala73
end
end
end
end GroupLegacyPart015

section GroupLegacyPart016
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.


section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry
open MvPolynomial Finset Filter
open scoped Classical
variable{σ k:Type*} [Field k]
local notation "R" => MvPolynomial σ k
variable[Finite σ]{b:ℚ}{P:Ideal (MvPolynomial σ k)}{T S:Finset (σ→k)}
 {r t N:ℕ}
end Koala73.Geometry
end
end
end GroupLegacyPart016

section GroupLegacyPart017
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.


section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry
open MvPolynomial Finset Filter
open scoped Classical
variable{σ k:Type*} [Field k]
local notation "R" => MvPolynomial σ k
variable[Finite σ]{w:σ→ℕ}
theorem finite_pull(hw:∀i,0<w i)(c:σ→k):(pull w c).toRingHom.Finite:=by
 let φ:=(pull w c).toRingHom
 have hC (a:k):φ (C a)=C a:=(pull w c).commutes a
 have hX (i:σ):φ (X i)=C (c i)+X i^w i:=by simp[φ,pull]
 have ht:φ.FiniteType:=by
  refine RingHom.FiniteType.of_comp_finiteType (f:=algebraMap k R) ?_
  rw[show φ.comp (algebraMap k R)=(algebraMap k R) from RingHom.ext hC]
  exact RingHom.finiteType_algebraMap.mpr inferInstance
 apply RingHom.Finite.of_isIntegral_of_finiteType _ ht
 intro p
 induction p using MvPolynomial.induction_on with
 | C a=>exact hC a ▸ φ.isIntegralElem_map
 | add a b ha hb=>exact RingHom.IsIntegralElem.add φ ha hb
 | mul_X a i ha=>
  refine RingHom.IsIntegralElem.mul φ ha ?_
  refine⟨_,Polynomial.monic_X_pow_sub_C (X i-C (c i)) (hw i).ne',?_⟩
  change Polynomial.eval₂RingHom φ (X i) _=_
  rw[map_sub,map_pow,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_X,Polynomial.eval₂_C,
   map_sub,hX,hC]
  abel
theorem down_dim(P:Ideal R)(hw:∀i,0<w i)(c:σ→k):
  dim (downstairs w c P)=dim P:=by
 let J:=downstairs w c P
 let g:R ⧸ J →ₐ[k] R ⧸ P:=Ideal.quotientMapₐ P (pull w c) le_rfl
 have hg (p:R):g (Ideal.Quotient.mk J p)=Ideal.Quotient.mk P (pull w c p):=rfl
 apply(natDegree_affineHilbertPolynomial_eq_of_finite_of_injective g _ _).symm
 · change g.toRingHom.Finite
   apply RingHom.Finite.of_comp_finite (f:=Ideal.Quotient.mk J)
   exact(RingHom.Finite.of_surjective _ (Ideal.Quotient.mk_surjective (I:=P))).comp (finite_pull hw c)
 · intro a b hab
   obtain⟨u,rfl⟩:=Ideal.Quotient.mk_surjective a
   obtain⟨v,rfl⟩:=Ideal.Quotient.mk_surjective b
   rw[hg,hg,Ideal.Quotient.eq] at hab
   rw[Ideal.Quotient.eq]
   change (pull w c) (u-v)∈P
   rwa[map_sub]
end Koala73.Geometry
end
end
end GroupLegacyPart017

section GroupLegacyPart018
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.


section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry
open MvPolynomial Finset Filter
open scoped Classical
variable{σ k:Type*} [Field k]
local notation "R" => MvPolynomial σ k
variable{A B:Type*} [CommRing A][CommRing B]{w:σ→ℕ}
 {m n r:ℕ}{p q:MvPolynomial σ A}
def WeightCap(w:σ→ℕ)(m:ℕ)(p:MvPolynomial σ A):Prop:=
 ∀a∈p.support,Finsupp.weight w a≤ m
namespace WeightCap
theorem mono(h:WeightCap w m p)(hm:m≤n):WeightCap w n p:=
 fun a ha=>(h a ha).trans hm
theorem via(h:WeightCap w m p){q:MvPolynomial σ B}(hq:q.support⊆p.support):
  WeightCap w m q:=fun a ha=>h a (hq ha)
theorem mapped(h:WeightCap w m p)(φ:A →+* B):
  WeightCap w m (map φ p):=h.via (support_map_subset _ _)
theorem var [Nontrivial A] (i:σ):WeightCap w (w i) (X i:MvPolynomial σ A):=by
 intro a ha
 rw [support_X,mem_singleton] at ha
 simp [ha,Finsupp.weight_single]
theorem const(c:A):WeightCap w 0 (C c:MvPolynomial σ A):=by
 intro a ha
 by_cases hz:a=0
 · rw[hz,map_zero]
 rw[mem_support_iff,coeff_C] at ha
 simp[Ne.symm hz] at ha
theorem zero:WeightCap w m (0:MvPolynomial σ A):=by
 intro a ha;simp at ha
theorem one:WeightCap w 0 (1:MvPolynomial σ A):=by
 simpa only[map_one] using (const (w:=w) (1:A))
theorem add(h:WeightCap w m p)(hq:WeightCap w m q):WeightCap w m (p+q):=by
 intro a ha
 exact(mem_union.mp (support_add ha)).elim (h a) (hq a)
theorem sub(h:WeightCap w m p)(hq:WeightCap w m q):WeightCap w m (p-q):=by
 intro a ha
 exact(mem_union.mp (support_sub _ _ _ ha)).elim (h a) (hq a)
theorem neg(h:WeightCap w m p):WeightCap w m (-p):=h.via (support_neg σ).le
theorem sum{ι:Type*}{S:Finset ι}{f:ι→MvPolynomial σ A}
  (h:∀i∈S,WeightCap w m (f i)):WeightCap w m (∑i∈S,f i):=by
 intro a ha
 obtain⟨i,hi,he⟩:=mem_biUnion.mp (support_sum ha)
 exact h i hi a he
theorem mul(h:WeightCap w m p)(hq:WeightCap w n q):WeightCap w (m+n) (p*q):=by
 intro a ha
 obtain⟨u,hu,v,hv,rfl⟩:=mem_add.mp (MvPolynomial.support_mul _ _ ha)
 rw[map_add];exact Nat.add_le_add (h _ hu) (hq _ hv)
theorem scal(h:WeightCap w m p)(c:A):WeightCap w m (C c*p):=by
 simpa only[zero_add] using (const c).mul h
theorem pow(h:WeightCap w m p)(j:ℕ):WeightCap w (j*m) (p^j):=by
 induction j with
 | zero=>rw[pow_zero,zero_mul];exact one
 | succ j ih=>rw[pow_succ,Nat.succ_mul j];exact ih.mul h
theorem pd(h:WeightCap w m p)(i:σ):WeightCap w (m-w i) (pderiv i p):=by
 intro a ha
 have hx:a+Finsupp.single i 1∈p.support:=by
  rw[mem_support_iff]
  exact left_ne_zero_of_mul (by rw[←coeff_pderiv];exact mem_support_iff.mp ha)
 have he:=h _ hx
 rw[map_add,Finsupp.weight_single,one_smul] at he
 omega
theorem pd_mul(h:WeightCap w m p)(i:σ)(hq:WeightCap w (w i+n) q):
  WeightCap w (m+n) (pderiv i p*q):=by
 by_cases he:w i≤ m
 · exact((h.pd i).mul hq).mono (by omega)
 have hh:pderiv i p=0:=by
  by_contra! hn
  obtain⟨a,ha⟩:=support_nonempty.mpr hn
  have hx:a+Finsupp.single i 1∈p.support:=by
   rw[mem_support_iff]
   exact left_ne_zero_of_mul (by rw[←coeff_pderiv];exact mem_support_iff.mp ha)
  have hu:=h _ hx
  rw[map_add,Finsupp.weight_single,one_smul] at hu
  omega
 rw[hh,zero_mul]
 exact zero
end WeightCap
end Koala73.Geometry
end
end
end GroupLegacyPart018

section GroupLegacyPart019
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.


section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry
open MvPolynomial Finset Filter
open scoped Classical
variable{σ k:Type*} [Field k]
local notation "R" => MvPolynomial σ k
variable{ι:Type*} [Fintype σ][Fintype ι]{b:σ→ι}{m n:ℕ}
def colour(b:σ→ι)(i:ι):σ→ℕ:=fun j=>if b j=i then 1 else 0
abbrev Block(b:σ→ι) (i:ι):={j:σ // b j=i}
def restrictExp(b:σ→ι)(a:σ →₀ ℕ)(i:ι):Block b i →₀ ℕ:=
 Finsupp.equivFunOnFinite.symm (fun j=>a j.val)
def combineExp(b:σ→ι)(A:∀i,Block b i →₀ ℕ):σ →₀ ℕ:=
 Finsupp.equivFunOnFinite.symm (fun j=>A (b j) ⟨j,rfl⟩)
omit [Fintype ι] in
theorem restrict_combine(A:∀i,Block b i →₀ ℕ)(i:ι):
  restrictExp b (combineExp b A) i=A i:=by
 ext ⟨j,hj⟩
 subst i
 rfl
omit [Fintype ι] in
theorem restrict_weight(a:σ →₀ ℕ)(i:ι):
  Finsupp.weight (colour b i) a=Finsupp.degree (restrictExp b a i):=by
 rw[Finsupp.weight_eq_sum,Finsupp.degree_eq_sum]
 simp only[colour,smul_eq_mul,mul_ite,mul_one,mul_zero,←sum_filter]
 exact sum_subtype _ (fun j=>mem_filter.trans (and_iff_right (mem_univ j))) (fun j=>a j)
def InBox(b:σ→ι)(n:ℕ)(a:σ →₀ ℕ):Prop:=
 ∀i,Finsupp.weight (colour b i) a≤n
theorem exp_card(b:σ→ι)(n:ℕ):
  Finite {a:σ →₀ ℕ // InBox b n a} ∧
  Nat.card {a:σ →₀ ℕ // InBox b n a} ≤
   ∏i,(n+Fintype.card (Block b i)).choose (Fintype.card (Block b i)):=by
 let f:{a:σ →₀ ℕ // InBox b n a} →
   (∀i, ↥(Finsupp.degreeLEFinset (Block b i) n)):=fun a i=>
  ⟨restrictExp b a.val i,Finsupp.mem_degreeLEFinset.mpr
   ((restrict_weight _ i).symm.le.trans (a.property i))⟩
 have hi:Function.Injective f:=by
  intro a c h
  apply Subtype.ext
  ext j
  exact congrArg (fun u=>(u:Block b (b j) →₀ ℕ) ⟨j,rfl⟩)
   (congrArg Subtype.val (congrFun h (b j)))
 refine⟨Finite.of_injective f hi,?_⟩
 have hh:=Nat.card_le_card_of_injective f hi
 rw[Nat.card_eq_fintype_card (α:=(∀i, ↥(Finsupp.degreeLEFinset (Block b i) n))),
  Fintype.card_pi] at hh
 simpa only[Fintype.card_coe,Finsupp.card_degreeLEFinset] using hh
abbrev BoxExps(b:σ→ι) (n:ℕ):={a:σ →₀ ℕ // InBox b n a}
instance finite_box (b:σ→ι) (n:ℕ):Fintype (BoxExps b n):=
 let _:=(exp_card b n).1
 Fintype.ofFinite _
theorem split_exp{τ:Type*}(v:τ →₀ ℕ)(hv:Finsupp.degree v≤n+1):
  ∃x y:τ →₀ ℕ,x+y=v∧Finsupp.degree x≤n∧Finsupp.degree y≤1:=by
 by_cases he:v=0
 · exact⟨0,0,by simp[he],by simp,by simp⟩
 obtain⟨j,hj⟩:=Finsupp.support_nonempty_iff.mpr he
 obtain⟨u,rfl⟩:=lower_term (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj))
 rw[map_add,Finsupp.degree_single] at hv
 exact⟨u,_,rfl,by omega,by simp⟩
theorem InBox.split{a:σ →₀ ℕ}(ha:InBox b (n+1) a):
  ∃x y:σ →₀ ℕ,x+y=a∧InBox b n x∧InBox b 1 y:=by
 have hd (i:ι):Finsupp.degree (restrictExp b a i)≤n+1:=by
  rw[←restrict_weight];exact ha i
 choose x y hx using fun i=>split_exp _ (hd i)
 refine⟨combineExp b x,combineExp b y,?_,?_,?_⟩
 · ext j
   exact congrArg (fun g:Block b (b j) →₀ ℕ=>g ⟨j,rfl⟩) (hx (b j)).1
 · intro i;rw[restrict_weight,restrict_combine];exact(hx i).2.1
 · intro i;rw[restrict_weight,restrict_combine];exact(hx i).2.2
end Koala73.Geometry
end
end
end GroupLegacyPart019

section GroupLegacyPart020
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.


section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry
open MvPolynomial Finset Filter
open scoped Classical
variable{σ k:Type*} [Field k]
local notation "R" => MvPolynomial σ k
variable{ι:Type*} [Fintype σ][Fintype ι]{b:σ→ι}{m n:ℕ}
abbrev Blocks(b:σ→ι):=BoxExps b 1
def unitExp(b:σ→ι)(j:σ):Blocks b:=⟨Finsupp.single j 1,
 fun i=>by rw[Finsupp.weight_single,one_smul];unfold colour;split<;>decide⟩
def seg(b:σ→ι):MvPolynomial (Blocks b) k →ₐ[k] R:=
 aeval (fun a=>monomial a.val 1)
def segPoint(b:σ→ι)(x:σ→k):Blocks b→k:=
 fun i=>eval x (monomial i.val 1)
omit [Fintype σ] [Fintype ι] in
theorem seg_X(i:Blocks b):
  seg b (X i:MvPolynomial (Blocks b) k)=monomial i.val 1:=by simp[seg]
omit [Fintype σ] [Fintype ι] in
theorem seg_unit(j:σ):seg b (X (unitExp b j):MvPolynomial (Blocks b) k)=X j:=by
 rw[seg_X];rfl
omit [Fintype σ] [Fintype ι] in
@[simp] theorem seg_coord (x:σ→k) (j:σ):segPoint b x (unitExp b j)=x j:=
 by change eval x (X j)=_;rw[eval_X]
omit [Fintype σ] [Fintype ι] in
theorem segPoint_inj(b:σ→ι):Function.Injective (segPoint (k:=k) b):=by
 intro x y h
 exact funext fun j=>by simpa using congrFun h (unitExp b j)
omit [Fintype σ] [Fintype ι] in
theorem seg_eval(x:σ→k)(Q:MvPolynomial (Blocks b) k):
  eval (segPoint b x) Q=eval x (seg b Q):=by
 have he:(aeval (segPoint b x):MvPolynomial (Blocks b) k →ₐ[k] k)=(aeval x).comp (seg (k:=k) b):=by
  ext i;rw[aeval_X,AlgHom.comp_apply,seg_X,aeval_eq_eval];rfl
 simpa only[aeval_eq_eval,AlgHom.comp_apply] using DFunLike.congr_fun he Q
omit [Fintype σ] [Fintype ι] in
theorem seg_surj(b:σ→ι):Function.Surjective (seg (k:=k) b):=by
 have he:(seg (k:=k) b).comp (rename (unitExp b))=AlgHom.id k R:=by
  ext i
  rw[AlgHom.comp_apply,rename_X,seg_unit,AlgHom.id_apply]
 exact fun g=>⟨_,DFunLike.congr_fun he g⟩
theorem seg_monomial{a:σ →₀ ℕ}(ha:InBox b n a)(c:k):
  ∃Q:MvPolynomial (Blocks b) k,Q.totalDegree≤n∧seg b Q=monomial a c:=by
 induction n generalizing a with
 | zero=>
  have he:a=0:=by
   ext j
   have h₀:=ha (b j)
   rw[restrict_weight] at h₀
   have hh:=(Finsupp.degree_eq_zero_iff _).mp (Nat.eq_zero_of_le_zero h₀)
   exact congrArg (fun g:Block b (b j) →₀ ℕ=>g ⟨j,rfl⟩) hh
  subst a
  exact⟨C c,by simp,by simp[monomial_zero']⟩
 | succ n ih=>
  obtain⟨u,v,rfl,hu,hv⟩:=ha.split
  obtain⟨Q,hq,he⟩:=ih hu
  refine⟨Q*X ⟨v,hv⟩,(totalDegree_mul _ _).trans
   (Nat.add_le_add hq (totalDegree_X _).le),?_⟩
  rw[map_mul,seg_X,he,monomial_mul_monomial,mul_one]
theorem seg_lift{p:R}(hp:∀i,WeightCap (colour b i) n p):
  ∃Q:MvPolynomial (Blocks b) k,Q.totalDegree≤n∧seg b Q=p:=by
 choose f hf he using fun a: ↥p.support=>seg_monomial (b:=b) (n:=n) (a:=a.val)
  (fun i=>hp i _ a.property) (p.coeff a.val)
 refine⟨∑a,f a,totalDegree_finsetSum_le (fun i _=>hf i),?_⟩
 rw[map_sum]
 simp_rw [he]
 exact(sum_attach p.support (fun a=>monomial a (p.coeff a))).trans (as_sum p).symm
theorem seg_weight{Q:MvPolynomial (Blocks b) k}(hq:Q.totalDegree≤n)(i:ι):
  WeightCap (colour b i) n (seg b Q):=by
 rw[as_sum Q,map_sum]
 refine WeightCap.sum fun a ha=> ?_
 rw[monomial_eq,Finsupp.prod_fintype _ _ (by simp),map_mul,map_prod,show seg b (C (Q.coeff a))=C (Q.coeff a) from (seg b).commutes _]
 apply WeightCap.scal
 have hb:Finsupp.degree a≤n:=(le_totalDegree ha).trans hq
 rw[Finsupp.degree_eq_sum] at hb
 suffices hw:∀S:Finset (Blocks b),
   WeightCap (colour b i) (∑j∈S,a j) (∏j∈S,seg b (X j^a j:MvPolynomial (Blocks b) k)) from
  (hw _).mono hb
 intro S
 induction S using Finset.induction_on with
 | empty=>simp only[prod_empty,sum_empty];exact WeightCap.one
 | @insert j S hj ih=>
  rw[sum_insert hj,prod_insert hj,map_pow,seg_X]
  have hw:WeightCap (colour b i) 1 (monomial j.val (1:k)):=by
   intro e he
   rw[mem_singleton.mp (support_monomial_subset he)]
   exact j.property i
  exact((hw.pow _).mono (by simp)).mul ih
end Koala73.Geometry
end
end
end GroupLegacyPart020

section GroupLegacyPart021
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.


section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry
open MvPolynomial Finset Filter
open scoped Classical
variable{σ k:Type*} [Field k]
local notation "R" => MvPolynomial σ k
variable{ι:Type*} [Fintype σ][Fintype ι]{b:σ→ι}{m n:ℕ}
def graph(b:σ→ι)(k:Type*)[Field k]:=RingHom.ker (seg (k:=k) b)
theorem graph_dim(b:σ→ι):dim (graph b k)=Nat.card σ:=by
 let g:MvPolynomial (Blocks b) k ⧸ graph b k →ₐ[k] R ⧸ (⊥ : Ideal R):=
  Ideal.quotientMapₐ ⊥ (seg b) (by
   intro p hp;exact RingHom.mem_ker.mp hp)
 have he (p):g (Ideal.Quotient.mk (graph b k) p)=Ideal.Quotient.mk ⊥ (seg b p):=rfl
 rw[←natDegree_affineHilbertPolynomial_bot (k:=k)]
 apply(natDegree_affineHilbertPolynomial_eq_of_finite_of_injective g _ _).symm
 · apply RingHom.Finite.of_surjective
   intro a
   obtain⟨x,rfl⟩:=Ideal.Quotient.mk_surjective a
   obtain⟨y,rfl⟩:=seg_surj b x
   exact⟨_,he y⟩
 · intro x y h
   obtain⟨a,rfl⟩:=Ideal.Quotient.mk_surjective x
   obtain⟨p,rfl⟩:=Ideal.Quotient.mk_surjective y
   rw[he,he,Ideal.Quotient.eq] at h
   rw[Ideal.Quotient.eq,graph,RingHom.mem_ker,map_sub]
   exact h
theorem graph_hf(b:σ→ι)(N:ℕ):
  affineHilbertFunction (graph b k) N ≤
   ∏i,(N+Fintype.card (Block b i)).choose (Fintype.card (Block b i)):=by
 let V:=quotientDegreeLE (graph b k) N
 let e:=Ideal.quotientKerAlgEquivOfSurjective (seg_surj (k:=k) b)
 let h:V →ₗ[k] R:=e.toAlgHom.toLinearMap.comp V.subtype
 let f:V →ₗ[k] (BoxExps b N→k):=
  LinearMap.pi fun i=>(lcoeff k i.val).comp h
 have hi:Function.Injective f:=by
  refine(injective_iff_map_eq_zero _).mpr ?_
  intro x hx
  obtain⟨p,hp,he⟩:=mem_quotientDegreeLE.mp x.property
  have hv:h x=seg b p:=by
   change e x.val=seg b p
   rw[←he]
   exact Ideal.quotientKerAlgEquivOfSurjective_mk _ _
  have hz:h x=0:=by
   by_contra! hn
   obtain⟨a,ha⟩:=support_nonempty.mpr hn
   have ht:InBox b N a:=by
    rw[hv] at ha
    exact fun i=>seg_weight hp i a ha
   exact mem_support_iff.mp ha (congrFun hx (⟨a,ht⟩:BoxExps b N))
  apply Subtype.ext
  exact e.injective (hz.trans (map_zero e).symm)
 have hc:=LinearMap.finrank_le_finrank_of_injective hi
 rw[Module.finrank_pi,←Nat.card_eq_fintype_card] at hc
 exact hc.trans (exp_card b N).2
omit [Fintype σ] [Fintype ι] in
theorem graph_thick(x:σ→k)(N:ℕ):
  thick (segPoint b x) N≤(thick x N).comap (seg b):=by
 have hm:(thick (segPoint b x) 1).map (seg b)≤thick x 1:=by
  rw[Ideal.map_le_iff_le_comap]
  intro p hp
  change seg b p∈thick x 1
  rw[thick_one,aeval_eq_eval,←seg_eval,←aeval_eq_eval]
  exact thick_one.mp hp
 rw[←Ideal.map_le_iff_le_comap,thick_eq_pow,thick_eq_pow x,Ideal.map_pow]
 exact Ideal.pow_right_mono hm _
theorem graph_local(b:σ→ι)(x:σ→k)(N:ℕ):
  affineHilbertFunction (⊥ : Ideal R) N≤localSize (graph b k) (segPoint b x) N:=by
 let J:=graph b k⊔thick (segPoint b x) (N+1)
 let g:MvPolynomial (Blocks b) k ⧸ J →ₐ[k] R ⧸ thick x (N+1):=
  Ideal.quotientMapₐ _ (seg b) (sup_le (by
   intro p hp
   rw[Ideal.mem_comap]
   rw[RingHom.mem_ker.mp hp]
   exact Ideal.zero_mem _) (graph_thick _ _))
 have hg:Function.Surjective g:=by
  intro a
  obtain⟨p,rfl⟩:=Ideal.Quotient.mk_surjective a
  obtain⟨q,rfl⟩:=seg_surj b p
  exact⟨Ideal.Quotient.mk J q,rfl⟩
 exact(thick_equiv x N).some.finrank_eq.le.trans
  (LinearMap.finrank_le_finrank_of_surjective (f:=g.toLinearMap) hg)
theorem graph_volume(b:σ→ι)(T:Finset (σ→k))(N:ℕ):
  T.card*affineHilbertFunction (⊥ : Ideal R) N ≤
   volume (graph b k) (T.image (segPoint b)) N:=by
 rw[volume,sum_image (segPoint_inj b).injOn]
 simpa using sum_le_sum (s:=T) fun x _=>graph_local b x N
end Koala73.Geometry
end
end
end GroupLegacyPart021

section GroupLegacyPart022
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.


section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry
open MvPolynomial Finset Filter
open scoped Classical
variable{σ k:Type*} [Field k]
local notation "R" => MvPolynomial σ k
variable{ι:Type*} [Fintype σ][Fintype ι]{b:σ→ι}{m n:ℕ}
variable{p:ℕ→ℚ}
theorem select_under{T:Finset (σ→k)}{A:Ideal R}
  (hz:p 0=1)(hb:∀n,0<p n)(ht:¬ Low p T A):
  ∃P,Selected p T P∧dim P≤dim A:=by
 let F:=fun d=> ∃I:Ideal R, ¬ Low p T I∧dim I=d
 have he:∃d,F d:=⟨_,A,ht,rfl⟩
 obtain⟨I,hi,hd⟩:=Nat.find_spec he
 obtain⟨P,hp,hp',hpi⟩:=prime_of_large hz hb hi
 have hu:dim P≤dim A:=hpi.trans (hd.le.trans (Nat.find_min' he ⟨A,ht,rfl⟩))
 refine⟨P,⟨hp,Nat.pos_of_ne_zero (fun h=>hp' (Low.zero hz h)),?_,hp',?_⟩,hu⟩
 · exact hu.trans ((natDegree_affineHilbertPolynomial_le_of_le bot_le).trans_eq
    natDegree_affineHilbertPolynomial_bot)
 · intro J hJ
   exact of_not_not fun h=>Nat.find_min he ((hJ.trans_le hpi).trans_eq hd) ⟨J,h,rfl⟩
def GraphBill(b:σ→ι)(c:ℕ):Prop:=
 ∀n:ℕ,(∏i,(n+Fintype.card (Block b i)).choose (Fintype.card (Block b i))) ≤
  c*(n+Nat.card σ).choose (Nat.card σ)
theorem GraphBill.leading{c:ℕ}(h:GraphBill b c):
  (affineHilbertPolynomial (graph b k)).leadingCoeff ≤
   c*(affineHilbertPolynomial (⊥ : Ideal (MvPolynomial σ k))).leadingCoeff:=by
 let A:=graph b k
 let H:=affineHilbertPolynomial (⊥ : Ideal R)
 let f:=Polynomial.C (c:ℚ)*H
 have hd:dim A=H.natDegree:=
  (graph_dim b).trans natDegree_affineHilbertPolynomial_bot.symm
 have hf:f.natDegree≤dim A:=(Polynomial.natDegree_C_mul_le _ _).trans_eq hd.symm
 by_contra! hh
 have ht:f.coeff (dim A)<(affineHilbertPolynomial A).coeff (dim A):=by
  rw[Polynomial.coeff_C_mul,congrArg H.coeff hd]
  exact hh
 obtain⟨n,hn,he,hg⟩:=((cap_lower hf le_rfl ht).and
  ((eventually_eval_affineHilbertPolynomial (⊥ : Ideal R)).and
   (eventually_eval_affineHilbertPolynomial A))).exists
 rw[hg,Polynomial.eval_mul,Polynomial.eval_C,show H=_ from rfl,he] at hn
 have hv:=graph_hf (k:=k) b n
 have hc:affineHilbertFunction A n≤c*affineHilbertFunction (⊥ : Ideal R) n:=by
  rw[affineHilbertFunction_bot]
  exact hv.trans (h n)
 exact hn.not_ge (by exact_mod_cast hc)
theorem GraphBill.large{c:ℕ}(h:GraphBill b c){T:Finset (σ→k)}
  (hp:∀n,0<p n)(ht:p (Nat.card σ)*c<(T.card:ℚ)):
  ¬ Low p (T.image (segPoint b)) (graph b k):=by
 rintro ⟨Q,hq,hc,he⟩
 let H:=affineHilbertPolynomial (⊥ : Ideal R)
 let M:=Polynomial.C (T.card:ℚ)*H
 have hd:dim (graph b k)=H.natDegree:=
  (graph_dim b).trans natDegree_affineHilbertPolynomial_bot.symm
 have hm:M.natDegree≤dim (graph b k):=(Polynomial.natDegree_C_mul_le _ _).trans_eq hd.symm
 have hh:Q.coeff (dim (graph b k))<M.coeff (dim (graph b k)):=by
  refine hc.trans_lt ?_
  rw[rate,Polynomial.coeff_C_mul,graph_dim]
  refine(mul_le_mul_of_nonneg_left (h.leading (k:=k)) (hp _).le).trans_lt ?_
  rw[←mul_assoc,←natDegree_affineHilbertPolynomial_bot (σ:=σ) (k:=k)]
  exact mul_lt_mul_of_pos_right (by rwa[natDegree_affineHilbertPolynomial_bot])
   (leadingCoeff_affineHilbertPolynomial_pos bot_ne_top)
 obtain⟨n,h₁,h₂,h₃⟩:=(he.and ((cap_lower hq hm hh).and
  (eventually_eval_affineHilbertPolynomial (⊥ : Ideal R)))).exists
 apply(not_lt_of_ge h₁)
 rw[Polynomial.eval_mul,Polynomial.eval_C,show H=_ from rfl,h₃] at h₂
 exact h₂.trans_le (by exact_mod_cast graph_volume b T n)
theorem GraphBill.choose{c:ℕ}(h:GraphBill b c){T:Finset (σ→k)}
  (hz:p 0=1)(hp:∀n,0<p n)(ht:p (Nat.card σ)*c<(T.card:ℚ)):
  ∃P,Selected p (T.image (segPoint b)) P∧dim P≤Nat.card σ:=by
 simpa only[graph_dim] using select_under hz hp (h.large hp ht)
end Koala73.Geometry
end
end
end GroupLegacyPart022

section GroupLegacyPart023
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.


section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry
open MvPolynomial Finset Filter
open scoped Classical
variable{σ k:Type*} [Field k]
local notation "R" => MvPolynomial σ k
variable[Finite σ]{T S:Finset (σ→k)}{P:Ideal (MvPolynomial σ k)}{b:ℚ}
 {t:ℕ}{g:MvPolynomial σ k}
theorem Concentrated.cut_relative(h:Concentrated b T P)(hb:0<b)
  (hs:S⊆T)(hg:g∉P)(ht:0<t){g':R}(hmod:g-g'∈P)(hv:∀x∈S,g'∈thick x t)
  {q:ℚ}(hq:g.totalDegree<q*b*t):
  Cap (volume P S) (dim P) (q*rate h.p P):=by
 let J:=P⊔Ideal.span {g}
 obtain⟨hd,hc⟩:=
  principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime h.prime hg le_rfl
 have hp:=h.positive
 have hj:dim J<dim P:=hd.trans_lt (Nat.sub_lt hp (by decide))
 have hi:=((h.chosen.below J hj).sub hs).at_degree hd
 have hpos:0<q:=by
  by_contra! hq'
  have hm:=mul_nonpos_of_nonpos_of_nonneg
   (mul_nonpos_of_nonpos_of_nonneg hq' hb.le) (Nat.cast_nonneg t)
  exact(Nat.cast_nonneg _).not_gt (hq.trans_le hm)
 have he:P⊔Ideal.span {g'}=P⊔Ideal.span {g}:=by
  refine le_antisymm (sup_le le_sup_left (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_)))
   (sup_le le_sup_left (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_)))
  · have hu:=(P⊔Ideal.span {g}).sub_mem
     (Ideal.mem_sup_right (Ideal.mem_span_singleton_self g)) (Ideal.mem_sup_left hmod)
    rwa[sub_sub_cancel] at hu
  · have hu:=(P⊔Ideal.span {g'}).add_mem
     (Ideal.mem_sup_left hmod) (Ideal.mem_sup_right (Ideal.mem_span_singleton_self g'))
    rwa[sub_add_cancel] at hu
 have hstep:=fun N=>volume_step P P g' S N t Ideal.le_colon hv
 rw[he] at hstep
 refine Cap.accumulate hstep
  hi ht hp (mul_pos hpos (rate_pos h.pos h.prime)) ?_
 have hcoef:0<(affineHilbertPolynomial P).leadingCoeff:=
  leadingCoeff_affineHilbertPolynomial_pos h.prime.ne_top
 have hh:0<(dim P:ℚ):=by exact_mod_cast hp
 have hh':=mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hq hh) hcoef
 have hv':0<q*t*(dim P:ℚ)*(affineHilbertPolynomial P).leadingCoeff:=
  mul_pos (mul_pos (mul_pos hpos (by positivity)) hh) hcoef
 calc
  _≤h.p (dim P-1)*(g.totalDegree*(dim P:ℚ) *
    (affineHilbertPolynomial P).leadingCoeff):=mul_le_mul_of_nonneg_left hc (h.pos _).le
  _<_:=mul_lt_mul_of_pos_left hh' (h.pos (dim P-1))
  _=h.p (dim P-1)*b *
    (q*t*(dim P:ℚ)*(affineHilbertPolynomial P).leadingCoeff):=by ring
  _≤_:=mul_le_mul_of_nonneg_right h.gap hv'.le
  _=_:=by rw[rate];ring
theorem Concentrated.impose_relative(h:Concentrated b T P)(hb:0<b)
  (ht:0<t){g':R}(hmod:g-g'∈P)(hv:∀x∈sites T P,g'∈thick x t)
  (hdeg:g.totalDegree<b*(t:ℚ)):g∈P:=by
 by_contra hn
 have he:=h.cut_relative hb (show sites T P⊆T from filter_subset _ _) hn ht hmod hv
  (q:=1) (by rwa[one_mul])
 rw[one_mul,show volume P (sites T P)=volume P T from funext (volume_sites P T)] at he
 exact h.chosen.heavy he
end Koala73.Geometry
end
end
end GroupLegacyPart023

section GroupLegacyPart024
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.


section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry
open MvPolynomial Finset Filter
open scoped Classical
variable{σ k:Type*} [Field k]
local notation "R" => MvPolynomial σ k
variable{ι:Type*} [Fintype σ][Fintype ι]{b:σ→ι}{m n:ℕ}
abbrev lineLift(b:σ→ι):R →ₐ[k] MvPolynomial (Blocks b) k:=rename (unitExp b)
theorem InBox.one_degree{a:σ →₀ ℕ}(h:InBox b 1 a):
  Finsupp.degree a≤Fintype.card ι:=by
 calc
  Finsupp.degree a= ∑i,Finsupp.weight (colour b i) a:=by
   simp_rw [Finsupp.weight_eq_sum]
   rw[sum_comm,Finsupp.degree_eq_sum]
   simp[colour]
  _≤ ∑_i:ι,1:=sum_le_sum (fun i _=>h i)
  _=_:=by simp
variable{T:Finset (σ→k)}{P:Ideal (MvPolynomial (Blocks b) k)}
 {B:ℚ}
omit [Fintype σ] [Fintype ι] in
theorem seg_back(x:σ→k)(p:R):
  eval (segPoint b x) (lineLift b p)=eval x p:=by
 rw[lineLift,eval_rename]
 have he:segPoint b x ∘ unitExp b=x:=by ext i;simp
 rw[he]
omit [Fintype σ] [Fintype ι] in
theorem seg_back_thick{x:σ→k}:
  thick x n≤(thick (segPoint b x) n).comap (lineLift b):=by
 have hm:(thick x 1).map (lineLift b)≤thick (segPoint b x) 1:=by
  rw[Ideal.map_le_iff_le_comap]
  intro p hp
  rw[Ideal.mem_comap,thick_one,aeval_eq_eval,seg_back,←aeval_eq_eval]
  exact thick_one.mp hp
 rw[←Ideal.map_le_iff_le_comap,thick_eq_pow x n,thick_eq_pow (segPoint b x) n,Ideal.map_pow]
 exact Ideal.pow_right_mono hm _
theorem Concentrated.graph_axis(h:Concentrated B (T.image (segPoint b)) P)
  (hc:1<B)(hd:(Fintype.card ι:ℚ)<B)(i:Blocks b):
  X i-lineLift b (monomial i.val (1:k))∈P:=by
 refine h.impose (by linarith) (t:=1) (by decide) ?_ ?_
 · intro x hx
   obtain⟨y,_,rfl⟩:=mem_image.mp (mem_filter.mp hx).1
   rw[thick_one,aeval_eq_eval,map_sub,eval_X,seg_back]
   exact sub_self _
 · have he:(lineLift b (monomial i.val (1:k))).totalDegree≤Fintype.card ι:=
    (totalDegree_rename_le _ _).trans ((totalDegree_monomial_le _ _).trans
     (InBox.one_degree i.property))
   rw[Nat.cast_one,mul_one]
   refine lt_of_le_of_lt (Nat.cast_le.mpr (totalDegree_sub _ _)) ?_
   rw[totalDegree_X,Nat.cast_max,Nat.cast_one]
   exact max_lt hc (lt_of_le_of_lt (Nat.cast_le.mpr he) hd)
theorem Concentrated.graph_mod(h:Concentrated B (T.image (segPoint b)) P)
  (hc:1<B)(hd:(Fintype.card ι:ℚ)<B)(Q:MvPolynomial (Blocks b) k):
  Q-lineLift b (seg b Q)∈P:=by
 let π:=Ideal.Quotient.mkₐ k P
 have he:π=π.comp ((lineLift b).comp (seg b)):=by
  ext i
  rw[AlgHom.comp_apply,AlgHom.comp_apply,seg_X]
  exact Ideal.Quotient.eq.mpr (h.graph_axis hc hd i)
 exact Ideal.Quotient.eq.mp (DFunLike.congr_fun he Q)
theorem Concentrated.graph_le(h:Concentrated B (T.image (segPoint b)) P)
  (hc:1<B)(hd:(Fintype.card ι:ℚ)<B):graph b k≤P:=by
 intro Q hQ
 have he:=h.graph_mod hc hd Q
 rwa[RingHom.mem_ker.mp hQ,map_zero,sub_zero] at he
end Koala73.Geometry
end
end
end GroupLegacyPart024

section GroupLegacyPart025
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.


section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry
open MvPolynomial Finset Filter
open scoped Classical
variable{σ k:Type*} [Field k]
local notation "R" => MvPolynomial σ k
variable{A B:Type*} [CommRing A][CommRing B]{τ:Type*}
 {w:σ→ℕ}{v:τ→ℕ}{n m:ℕ}{p:MvPolynomial σ A}
theorem WeightCap.decrease(h:WeightCap w n p)(v:σ→ℕ)(hv:∀i,v i≤w i)
  [Fintype σ]:WeightCap v n p:=by
 intro a ha
 refine le_trans ?_ (h a ha)
 rw[Finsupp.weight_eq_sum,Finsupp.weight_eq_sum]
 exact sum_le_sum fun i _=>Nat.mul_le_mul_left _ (hv i)
theorem WeightCap.scale(h:WeightCap w n p)(c:ℕ)
  [Fintype σ]:WeightCap (fun i=>c*w i) (c*n) p:=by
 intro a ha
 refine le_trans ?_ (Nat.mul_le_mul_left c (h a ha))
 rw[Finsupp.weight_eq_sum,Finsupp.weight_eq_sum,mul_sum]
 exact sum_le_sum fun i _=>by simp only[smul_eq_mul];exact le_of_eq (by ring)
theorem WeightCap.of_total{p:MvPolynomial σ A}(h:p.totalDegree≤n):
  WeightCap (fun _=>1) n p:=by
 intro a ha
 rw[←Finsupp.degree_eq_weight_one]
 exact(le_totalDegree ha).trans h
theorem WeightCap.prod{f:τ→MvPolynomial σ A}{g:τ→ℕ}{S:Finset τ}
  (h:∀i∈S,WeightCap w (g i) (f i)):
  WeightCap w (∑i∈S,g i) (∏i∈S,f i):=by
 induction S using Finset.induction_on with
 | empty=>rw[sum_empty,prod_empty];exact one
 | @insert i s hi ih=>
  rw[sum_insert hi,prod_insert hi]
  exact(h i (mem_insert_self _ _)).mul (ih (fun j hj=>h j (mem_insert_of_mem hj)))
theorem WeightCap.term[Fintype σ]
  (φ:MvPolynomial σ A →+* MvPolynomial τ B){a:σ →₀ ℕ}{c:A}
  (hc:WeightCap v n (φ (C c)))(hvar:∀i,WeightCap v (w i) (φ (X i))):
  WeightCap v (n+Finsupp.weight w a) (φ (monomial a c)):=by
 rw[monomial_eq,Finsupp.prod_fintype _ _ (by simp),map_mul,map_prod,Finsupp.weight_eq_sum]
 refine hc.mul (WeightCap.prod (fun i _=> ?_))
 rw[map_pow]
 exact(hvar i).pow _
theorem WeightCap.substitute[Fintype σ]
  (h:WeightCap w n p)(φ:MvPolynomial σ A →+* MvPolynomial τ B)
  (hc:∀c,WeightCap v 0 (φ (C c)))(hvar:∀i,WeightCap v (w i) (φ (X i))):
  WeightCap v n (φ p):=by
 rw[as_sum p,map_sum]
 refine WeightCap.sum fun i hi=>(WeightCap.term _ (hc _) hvar).mono ?_
 rw[zero_add]
 exact h i hi
theorem WeightCap.power[Fintype σ]{a t:σ→ℕ}{p:R}
  (h:WeightCap (fun i=>t i*a i) n p)(c:σ→k):
  WeightCap a n (pull t c p):=by
 refine h.substitute (pull t c).toRingHom (fun r=> ?_) (fun i=> ?_)
 · change WeightCap a 0 (pull t c (C r))
   rw[show pull t c (C r)=C r from (pull t c).commutes _]
   exact WeightCap.const _
 · change WeightCap a _ (pull t c (X i))
   rw[pull,aeval_X]
   exact((WeightCap.const _).mono (Nat.zero_le _)).add ((WeightCap.var _).pow _)
end Koala73.Geometry
end
end
end GroupLegacyPart025

section GroupLegacyPart026
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.


section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry
open MvPolynomial Finset Filter
open scoped Classical
variable{σ k:Type*} [Field k]
local notation "R" => MvPolynomial σ k
open PolynomialDifferential ReedSolomon.HiddenDerivative
open scoped Polynomial
variable{F:Type*} [Field F]{d g a r H B W:ℕ}
def fee(d g a r:ℕ):JetVariable d→ℕ
 | none=>g
 | some j=>a+r*j.val
theorem fee_eval(u:InExp d):
  Finsupp.weight (fee d 0 a r) u =
   a*totalJetDegree u+r*fullDerivativeJetWeight u:=by
 rw[Finsupp.weight_eq_sum,Fintype.sum_option,←degree_in,←weight_in,deg,wt,
  Finset.mul_sum,Finset.mul_sum,←sum_add_distrib]
 simp only[fee,smul_eq_mul,mul_zero,zero_add]
 apply sum_congr rfl
 intro j _
 simp only[inJet]
 ring
structure Limits{A:Type*} [CommRing A] (H B W:ℕ) (p:MvPolynomial (JetVariable d) A):Prop where
 label:WeightCap (fee d 1 0 0) H p
 jets:WeightCap (fee d 0 1 0) B p
 index:WeightCap (fee d 0 0 1) W p
variable{ι:Type*}{D m L:ℕ}{x:ι ↪ F}{w:ι→(Polynomial F)}
theorem Limits.mapped{A E:Type*} [CommRing A][CommRing E]{p:MvPolynomial (JetVariable d) A}
  (h:Limits H B W p)(φ:A →+* E):Limits H B W (MvPolynomial.map φ p):=
 ⟨h.label.mapped φ,h.jets.mapped φ,h.index.mapped φ⟩
end Koala73.Geometry
end
end
end GroupLegacyPart026

section GroupLegacyPart027
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.


section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry
open MvPolynomial Finset Filter
open scoped Classical
variable{σ k:Type*} [Field k]
local notation "R" => MvPolynomial σ k
open PolynomialDifferential
variable{d H B W H' B' W':ℕ}{A:Type*} [CommRing A]
 {p q:MvPolynomial (JetVariable d) A}
namespace Limits
theorem mono(h:Limits H B W p)(hz:H≤H')(hb:B≤B')(hw:W≤W'):
  Limits H' B' W' p:=⟨h.label.mono hz,h.jets.mono hb,h.index.mono hw⟩
theorem mul(h:Limits H B W p)(g:Limits H' B' W' q):
  Limits (H+H') (B+B') (W+W') (p*q):=
 ⟨h.label.mul g.label,h.jets.mul g.jets,h.index.mul g.index⟩
theorem pow(h:Limits H B W p)(j:ℕ):
  Limits (j*H) (j*B) (j*W) (p^j):=
 ⟨h.label.pow j,h.jets.pow j,h.index.pow j⟩
theorem scal(h:Limits H B W p)(a:A):
  Limits H B W (C a*p):=
 ⟨h.label.scal a,h.jets.scal a,h.index.scal a⟩
theorem sub(h:Limits H B W p)(g:Limits H B W q):
  Limits H B W (p-q):=⟨h.label.sub g.label,h.jets.sub g.jets,h.index.sub g.index⟩
theorem add(h:Limits H B W p)(g:Limits H B W q):
  Limits H B W (p+q):=⟨h.label.add g.label,h.jets.add g.jets,h.index.add g.index⟩
theorem sum{τ:Type*}{S:Finset τ}{g:τ→MvPolynomial (JetVariable d) A}
  (h:∀i∈S,Limits H B W (g i)):Limits H B W (∑i∈S,g i):=
 ⟨WeightCap.sum fun i hi=>(h i hi).label,WeightCap.sum fun i hi=>(h i hi).jets,
  WeightCap.sum fun i hi=>(h i hi).index⟩
theorem pd(h:Limits H B W p)(i:JetVariable d):
  Limits H B W (pderiv i p):=
 ⟨(h.label.pd i).mono (Nat.sub_le ..),(h.jets.pd i).mono (Nat.sub_le ..),
  (h.index.pd i).mono (Nat.sub_le ..)⟩
theorem const(a:A):Limits H B W (C a:MvPolynomial (JetVariable d) A):=
 ⟨(WeightCap.const a).mono (Nat.zero_le _),(WeightCap.const a).mono (Nat.zero_le _),
  (WeightCap.const a).mono (Nat.zero_le _)⟩
theorem label_var[Nontrivial A]:
  Limits 1 0 0 (X none:MvPolynomial (JetVariable d) A):=
 ⟨WeightCap.var _,WeightCap.var _,WeightCap.var _⟩
theorem jet_var[Nontrivial A](i:Fin (d+1)):
  Limits 0 1 i.val (X (some i):MvPolynomial (JetVariable d) A):=by
 constructor<;>refine(WeightCap.var _).mono ?_<;>simp[fee]
theorem total(h:Limits H B W p):p.totalDegree≤H+B:=by
 refine Finset.sup_le fun a ha=> ?_
 have he:Finsupp.degree a =
   Finsupp.weight (fee d 1 0 0) a+Finsupp.weight (fee d 0 1 0) a:=by
  rw[Finsupp.degree_eq_weight_one,Finsupp.weight_eq_sum,Finsupp.weight_eq_sum,
   Finsupp.weight_eq_sum,←sum_add_distrib]
  refine sum_congr rfl ?_
  rintro (_|i) _<;>simp[fee]
 change Finsupp.degree a≤_
 rw[he]
 exact Nat.add_le_add (h.label _ ha) (h.jets _ ha)
end Limits
end Koala73.Geometry
end
end
end GroupLegacyPart027

section GroupLegacyPart028
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.


section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry
open MvPolynomial Finset Filter
open scoped Classical
variable{σ k:Type*} [Field k]
local notation "R" => MvPolynomial σ k
open scoped Polynomial
local notation "Poly" => MvPolynomial σ (Polynomial k)
variable[Fintype σ]{w:σ→ℕ}{n m j:ℕ}
structure Motion(w:σ→ℕ) (n:ℕ) (k:Type*) [Field k] where
 base:MvPolynomial σ (Polynomial k)
 drift:MvPolynomial σ (Polynomial k)
 vector:σ→MvPolynomial σ (Polynomial k)
 low:WeightCap w n base
 low':WeightCap w n drift
 steps:∀i,WeightCap w (w i+n) (vector i)
namespace Motion
variable(V:Motion w n k){x:σ→(Polynomial k)}
structure Path(x:σ→(Polynomial k)):Prop where
 deriv:eval x V.drift=Polynomial.derivative (eval x V.base)
 track:∀i,eval x (V.vector i)=eval x V.base*Polynomial.derivative (x i)
def run(p:Poly):Poly:=dotC p*V.base + ∑i,pderiv i p*V.vector i
theorem run_bound{p:Poly}(hp:WeightCap w m p):
  WeightCap w (m+n) (V.run p):=
 ((hp.via (dotC_support p)).mul V.low).add
  (WeightCap.sum (fun i _=>hp.pd_mul i (V.steps i)))
theorem run_apply(hx:V.Path x)(p:Poly):
  eval x (V.run p)=eval x V.base*Polynomial.derivative (eval x p):=by
 let v:=fun i=>(C (Polynomial.derivative (x i)):Poly)
 have he:=along_eval v x (by simp[v]) p
 rw[←he,run,along,map_add,map_add,map_mul,mul_add,mul_comm _ (eval x (dotC p)),
  map_sum,map_sum,Finset.mul_sum]
 congr 1
 refine sum_congr rfl fun i _=> ?_
 rw[map_mul,map_mul,hx.track]
 simp only[v,eval_C]
 ring
def follow(p:Poly):ℕ→ Poly
 | 0=>p
 | j+1=>V.run (follow p j)-C (j:(Polynomial k))*V.drift*follow p j
theorem follow_bound{p:Poly}(hp:WeightCap w m p)(j:ℕ):
  WeightCap w (m+j*n) (V.follow p j):=by
 induction j with
 | zero=>simpa[follow] using hp
 | succ j ih=>
  rw[follow,Nat.succ_mul j,←add_assoc]
  exact(V.run_bound ih).sub (((V.low'.scal _).mul ih).mono (by omega))
theorem remove_power(b y:(Polynomial k))(j:ℕ):
  b*Polynomial.derivative (b^j*y)-j*Polynomial.derivative b*(b^j*y) =
   b^(j+1)*Polynomial.derivative y:=by
 rw[Polynomial.derivative_mul,Polynomial.derivative_pow]
 cases j with
 | zero=>simp
 | succ j=>
  rw[Nat.succ_sub_one,map_natCast,pow_succ _ (j+1),pow_succ _ j]
  ring
theorem follow_apply(hx:V.Path x)(p:Poly)(j:ℕ):
  eval x (V.follow p j)=eval x V.base^j*Polynomial.derivative^[j] (eval x p):=by
 induction j with
 | zero=>simp[follow]
 | succ j ih=>
  rw[follow,map_sub,map_mul,map_mul,eval_C,hx.deriv,V.run_apply hx,ih,
   Function.iterate_succ_apply',remove_power]
end Motion
end Koala73.Geometry
end
end
end GroupLegacyPart028

section GroupLegacyPart029
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.


section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry
open MvPolynomial Finset Filter
open scoped Classical
variable{σ k:Type*} [Field k]
local notation "R" => MvPolynomial σ k
open scoped Polynomial
local notation "Poly" => MvPolynomial σ (Polynomial k)
variable[Fintype σ]{w:σ→ℕ}{n m j:ℕ}
section
open Polynomial
omit [Fintype σ] in
theorem read_taylor(q:(Polynomial k))(a:k)(D:ℕ)(hd:q.natDegree≤D):
  Polynomial.C (Polynomial.eval a q) =
   ∑j∈range (D+1),hasseDeriv j q*(Polynomial.C a-Polynomial.X)^j:=by
 have hb:(taylor Polynomial.X (q.map Polynomial.C)).natDegree<D+1:=by
  rw[natDegree_taylor]
  exact Nat.lt_succ_of_le (natDegree_map_le.trans hd)
 have hh:=eval_eq_sum_range' hb (Polynomial.C a-Polynomial.X)
 rw[taylor_eval,sub_add_cancel,eval_map_apply] at hh
 refine hh.trans (sum_congr rfl fun i _=> ?_)
 rw[taylor_coeff,hasseDeriv_map,Polynomial.eval_map,eval₂_C_X]
omit [Fintype σ] in
theorem hasse_from_iterate{j:ℕ}(hn:(j.factorial:k)≠0)(q:(Polynomial k)):
  Polynomial.C (j.factorial:k)⁻¹*Polynomial.derivative^[j] q =
   Polynomial.hasseDeriv j q:=by
 rw[←Polynomial.factorial_smul_hasseDeriv]
 change Polynomial.C _*(j.factorial•Polynomial.hasseDeriv j q)=_
 rw[nsmul_eq_mul,←map_natCast (Polynomial.C:k →+* (Polynomial k)),←mul_assoc,
  ←map_mul,inv_mul_cancel₀ hn,map_one,one_mul]
end
end Koala73.Geometry
end
end
end GroupLegacyPart029

section GroupLegacyPart030
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.


section
set_option autoImplicit false
section
set_option maxHeartbeats 700000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry
open MvPolynomial Finset Filter
open scoped Classical
variable{σ k:Type*} [Field k]
local notation "R" => MvPolynomial σ k
open scoped Polynomial
local notation "Poly" => MvPolynomial σ (Polynomial k)
variable[Fintype σ]{w:σ→ℕ}{n m j:ℕ}
namespace Motion
variable{p:MvPolynomial σ (Polynomial k)}{v:σ→MvPolynomial σ (Polynomial k)}
def square(V:Motion w n k):Motion w (2*n) k where
 base:=V.base^2
 drift:=C 2*V.run V.base
 vector:=fun i=>V.vector i*V.base
 low:=V.low.pow _
 low':=((V.run_bound V.low).scal _).mono (by omega)
 steps:=fun i=>((V.steps i).mul V.low).mono (by omega)
theorem on_square(V:Motion w n k){x:σ→(Polynomial k)}
  (ht:∀i,eval x (V.vector i)=eval x V.base*Polynomial.derivative (x i)):
  V.square.Path x:=by
 constructor
 · have ha:eval x (V.run V.base)=eval x V.base*Polynomial.derivative (eval x V.base):=by
    let u:=fun i=>(C (Polynomial.derivative (x i)):Poly)
    have he:=along_eval u x (by simp[u]) V.base
    rw[←he,run,along,map_add,map_add,map_mul,mul_add,mul_comm _ (eval x (dotC V.base)),
     map_sum,map_sum,Finset.mul_sum]
    congr 1
    refine sum_congr rfl fun i _=> ?_
    rw[map_mul,map_mul,ht]
    simp only[u,eval_C]
    ring
   change eval x (C 2*V.run V.base)=Polynomial.derivative (eval x (V.base^2))
   rw[map_mul,eval_C,ha,map_pow,Polynomial.derivative_pow]
   norm_num[map_ofNat];ring
 · intro i
   change eval x (V.vector i*V.base)=eval x (V.base^2)*_
   rw[map_mul,map_pow,ht]
   ring
variable[DecidableEq σ]
def topStep(i:σ)(v:σ→ Poly)(p:Poly)(j:σ):=
 if j=i then -along v p else v j*pderiv i p
def implicitStep(i:σ)(hv:∀j,WeightCap w (w j) (v j))(hp:WeightCap w n p):
  Motion w n k where
 base:=pderiv i p
 drift:=0
 vector:=topStep i v p
 low:=(hp.pd i).mono (Nat.sub_le ..)
 low':=WeightCap.zero
 steps:=by
  intro j
  rw[topStep]
  split
  · have ha:WeightCap w n (along v p):=by
     apply(hp.via (dotC_support p)).add
     refine WeightCap.sum fun q _=> ?_
     exact(hp.pd_mul (n:=0) q ((hv q).mono (Nat.le_add_right ..))).mono (by omega)
    exact ha.neg.mono (Nat.le_add_left ..)
  · exact(hv j).mul ((hp.pd i).mono (Nat.sub_le ..))
theorem implicit_path(i:σ)(hv:∀j,WeightCap w (w j) (v j))(hp:WeightCap w n p)
  (x:σ→(Polynomial k))(hz:eval x p=0)(hi:v i=0)
  (hs:∀j,j≠i→eval x (v j)=Polynomial.derivative (x j)):
  (implicitStep i hv hp).square.Path x:=by
 apply on_square
 intro j
 change eval x (topStep i v p j)=eval x (pderiv i p)*_
 rw[topStep]
 split
 next hu=>
  subst j
  let u:=fun t=>(C (Polynomial.derivative (x t)):Poly)
  have he:=along_eval u x (by simp[u]) p
  rw[hz,map_zero,along,map_add,map_sum] at he
  rw[map_neg,along,map_add,map_sum]
  rw[←Finset.add_sum_erase _ _ (Finset.mem_univ i)] at he ⊢
  have hsum:(∑j∈univ.erase i,eval x (pderiv j p*v j)) =
    ∑j∈univ.erase i,eval x (pderiv j p*u j):=by
   refine sum_congr rfl fun j hj=> ?_
   rw[map_mul,map_mul,hs _ (mem_erase.mp hj).1]
   simp[u]
  rw[hi,mul_zero,map_zero,zero_add,hsum]
  rw[map_mul,show eval x (u i)=Polynomial.derivative (x i) by simp[u]] at he
  linear_combination -he
 next hn=>rw[map_mul,hs _ hn,mul_comm]
end Motion
end Koala73.Geometry
end
end

section
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry
open Polynomial Finset
open scoped Classical
variable{k ι:Type*} [Field k][Fintype ι]{x:ι→k}{a:k}{M D:ℕ}
theorem mixed_zero(hx:Function.Injective x)(ha:∀i,x i≠a)
  (hd:D<M+Fintype.card ι){p:k[X]}(hp:p.natDegree≤D)
  (hs:∀j:Fin M,eval a (hasseDeriv j.val p)=0)
  (ht:∀i,eval (x i) p=0):p=0:=by
 have h:(X-C a)^M∣p:=by
  rw[←X_pow_dvd_taylor_iff_X_sub_C_pow_dvd,X_pow_dvd_iff]
  intro j hj
  rw[taylor_coeff];exact hs ⟨j,hj⟩
 obtain⟨q,rfl⟩:=h
 by_cases hq:q=0
 · simp[hq]
 rw[natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero a)) hq,natDegree_pow,
  natDegree_X_sub_C] at hp
 exfalso
 apply hq
 apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero q hx _ (by omega)
 intro i
 have hi:=ht i
 rw[eval_mul,eval_pow,eval_sub,eval_X,eval_C] at hi
 exact(mul_eq_zero.mp hi).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr (ha i)))
theorem row_repr(φ:(ι→k) →ₗ[k] k):
  ∃c:ι→k, ∀v,φ v= ∑i,c i*v i:=by
 refine⟨fun i=>φ (Pi.single i 1),fun v=> ?_⟩
 have hv:v= ∑i,v i•(Pi.single i 1:ι→k):=by
  funext j
  rw[Finset.sum_apply,Finset.sum_eq_single j]
  · simp
  · intro i _ hi
    simp[Pi.single_eq_of_ne hi.symm]
  · simp
 conv_lhs=>rw[hv,map_sum]
 apply sum_congr rfl
 intro i _
 rw[map_smul,smul_eq_mul,mul_comm]
theorem mixed_read(hx:Function.Injective x)(ha:∀i,x i≠a)
  (hd:D<M+Fintype.card ι)(t:k):
  ∃(A:Fin M→k) (B:ι→k), ∀p:k[X],p.natDegree≤D →
   eval t p=(∑j,A j*eval a (hasseDeriv j.val p)) + ∑i,B i*eval (x i) p:=by
 let U:=degreeLE k D
 let F:U →ₗ[k] (Fin M ⊕ ι→k):=
  LinearMap.pi (fun i=>(Sum.elim
   (fun j:Fin M=>(leval a).comp (hasseDeriv j.val))
   (fun b=>leval (x b)) i).comp U.subtype)
 have hi:F.ker= ⊥ := by
  apply LinearMap.ker_eq_bot'.mpr
  intro v hv
  apply Subtype.ext
  have hq:v.val.natDegree≤D:=natDegree_le_iff_degree_le.mpr (mem_degreeLE.mp v.property)
  exact mixed_zero hx ha hd hq (fun j=>congrFun hv (Sum.inl j))
   (fun i=>congrFun hv (Sum.inr i))
 obtain⟨g,hg⟩:=F.exists_leftInverse_of_injective hi
 obtain⟨c,hc⟩:=row_repr ((leval t).comp (U.subtype.comp g))
 refine⟨c ∘ Sum.inl,c ∘ Sum.inr,fun p hp=> ?_⟩
 let v:U:=⟨p,mem_degreeLE.mpr (natDegree_le_iff_degree_le.mp hp)⟩
 have h:=hc (F v)
 have he:g (F v)=v:=DFunLike.congr_fun hg v
 rw[LinearMap.comp_apply,LinearMap.comp_apply,he,Fintype.sum_sum_type] at h
 exact h
end Koala73.Geometry
end
end

section
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000
namespace Koala73.RectNum73
private def U(d v:ℕ):ℕ:=
 match d with
 | 0=>v
 | 1=>(0x20c120401fc01f411ec31e461dca1d4f1cd51c5c1be41b6d1af71a821a0e199b192918b8184817d9176b16fe1692162715bd155414ec1485141f13ba135612f31291123011d01171111310b6105a0fff0fa50f4c0ef40e9d0e470df20d9e0d4b0cf90ca80c580c090bbb0b6e0b220ad70a8d0a4409fc09b5096f092a08e608a30861082007e007a10763072606ea06af0675063c060405cd05970562052e04fb04c9049804680439040b03de03b20387035d0334030c02e502bf029a027602530231021001f001d101b30196017a015f0145012c011400fd00e700d200be00ab0099008800780069005b004e00420037002d0024001c0015000f000a0006000300010000 >>> (16*v))%65536
 | 2=>(0x2d3612c2e02b2a02a2a0292e02835f2741d2651925653247ca2397e22b6e21d9a21001202a31f57f1e8951dbe41cf6c1c32c1b7241ab5319fb9194551892717e2e1736a168da15e7e1545514a5f1409b1370912da81247811b78112a810a07101950f9510f13b0e9520e1960da060d2a20cb690c45b0bd770b6bd0b02c0a9c40a38409d6c0977b091b108c0d0868f0813607c02076f20720606d3d068970641305fb105b70057500535004f7004baf0480d044890412303dda03aae0379e034aa031d102f1302c6f029e5027740251c022dc020b401ea301ca901ac5018f70173e0159a0140a0128e0112500fcf00e8b00d5900c3800b2800a28009380085700785006c10060b00562004c600436003b200339002cb002670020d001bc0017400134000fc000cb000a10007d0005f000460003200022000160000d00007000030000100000 >>> (20*v))%1048576
 | _=>0
def cut(v:ℕ):ℕ:=(0x10101010101020202020303030304040405050506060607070708080909090a0a0b0b0b0c0c0d0d0e0e0f0f1010111112121313141415151617171818191a1a1b1b1c1d1d1e1f1f20212122232324252626272829292a2b2c2d2e2e2f30313233343536373738393a3b3c3d3e3f404142434445464748494a4b4c4d4e4f505152535455565758595a5b5c5d5e5f606162636437373737373737373737373737373737373737373737373737373737 >>> (8*v))%256
private theorem valid:TableOK U 2 129:=
 tableOK_of_check (by decide+kernel)
theorem shifted:
  262144*billShift 2 55 178 129 3706814 cut<srcShift 2 55 178 22774563 127606 3706814:=by
 have hs:allNat (fun q=>decide (129+55-q-cut q≤129)) (178+1):=by decide+kernel
 rw[←fastShiftBill_eq valid (by decide) hs,←fastShiftSource_eq valid (by decide)]
 decide+kernel
end Koala73.RectNum73
end
end

section
@[instance high] abbrev ringHomAddMonoidHomClassShortcut {α β:Type*} [NonAssocSemiring α]
  [NonAssocSemiring β]:AddMonoidHomClass (α →+* β) α β:=RingHomClass.toAddMonoidHomClass
@[instance high] abbrev ringHomMonoidHomClassShortcut {α β:Type*} [NonAssocSemiring α]
  [NonAssocSemiring β]:MonoidHomClass (α →+* β) α β:=RingHomClass.toMonoidHomClass
@[instance high] abbrev ringEquivAddMonoidHomClassShortcut {α β:Type*} [NonAssocSemiring α]
  [NonAssocSemiring β]:AddMonoidHomClass (α ≃+* β) α β:=RingHomClass.toAddMonoidHomClass
@[instance high] abbrev ringEquivMonoidHomClassShortcut {α β:Type*} [NonAssocSemiring α]
  [NonAssocSemiring β]:MonoidHomClass (α ≃+* β) α β:=RingHomClass.toMonoidHomClass
end
end GroupLegacyPart030
