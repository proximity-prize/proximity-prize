import ProximityPrize.SubmissionLower.SurfaceSection
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.RingTheory.ReesAlgebra
import Mathlib.RingTheory.Ideal.Colon
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import Mathlib.Data.Finsupp.MonomialOrder.DegLex
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finsupp.Basic
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
set_option linter.all false

set_option Elab.async false

private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
section
set_option autoImplicit false
set_option linter.unusedSectionVars false
/- AsterGraphBoard71 -/
section
/-! Two- and three-dimensional prices for the regular graph. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:Rate}{W:Coord→ℕ}{l:ℕ}
variable{D:Ideal (MvPolynomial Coord E)}{G:Graph E}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 {i₀:Coord} [Infinite E]
namespace Graph
open MvPolynomial
def price(r:Rate)(m:ℕ):=((r.c+1:ℚ)/2)*((r.graph:ℚ)/2)^m
theorem price_ge(hr:r.Valid b.d)(m:ℕ):95000/2*(64000/2:ℚ)^m≤price r m:=by
 have hc:(95000:ℚ)≤r.c:=by exact_mod_cast hr.bounds.2.2.2.1
 have hg:(64000:ℚ)≤r.graph:=by exact_mod_cast hr.bounds.2.2.2.2.2.2.1
 exact mul_le_mul (by linarith) (pow_le_pow_left₀ (by norm_num) (by linarith) _)
  (by positivity) (by positivity)
theorem one_le_price(hr:r.Valid b.d)(m:ℕ):1≤price r m:=
 le_trans (one_le_mul_of_one_le_of_one_le (by norm_num)
  (one_le_pow₀ (by norm_num))) (price_ge hr m)
structure Board(k:Type) [Field k] [Algebra (Polynomial k) E]
  {f:Family}(b:f.Basis)(ι:K →+* E)(d:Derivation ℤ E E)
  (j:K→ Coord→E)(T:Finset K)(n:ℕ)(r:Rate)(G:Graph E)
  (B:Box Coord)(s v:ℕ)(R:MvPolynomial Coord E):Prop where
 physical:PhysicalBase k d ι n
 jet:JetData f ι (algebraMap (Polynomial k) E Polynomial.X) d j T 2 n
 rate:r.Valid b.d
 bounds:G.Bounded s v
 deg:s≤19
 index:v≤4
 horiz:B.S=four s
 vert:B.T=three v
 left:2*s≤B.a
 right:2*v≤B.b
 regular:∀z∈T,(G.motion d).Regular d (j z)
 sites:∀z∈T,j z∈zeroLocus E (Ideal.span {R})
 prime:G.Component R
 short:ShortEq k G.law
namespace Board
variable(h:Board k b ι d j₀ T n r G B₀ s v₀ R)
include h
theorem first:(G.motion d).Small B₀.S s:=by rw[h.horiz];exact h.bounds.ordinary d
theorem second:(G.motion d).Small B₀.T v₀:=by rw[h.vert];exact h.bounds.index d
theorem length:2*r.x≤n:=by
 have hn:=h.physical.length
 have hx:=h.rate.bounds.2.2.1
 omega
theorem curve:
  RateCap (B₀.chart E) (Ideal.span {R}) T j₀ (fun _=>1) 1 ((r.c+1:ℚ)/2):=by
 have hJ:=h.jet
 have H:=(G.motion d).onCurve h.regular hJ.init hJ.constant hJ.unit hJ.char hJ.fresh
  hJ.inside hJ.inj (by decide:0<2) h.first h.second h.left h.right
 have hh:=h.rate.bounds
 have ht:=h.physical.length
 have hv:Set.InjOn (fun z=>eval (j₀ z) ((G.motion d).flow d 0)) (T:Set K):=
  by simpa only[Motion.flow,eval_X,motion] using hJ.values
 have hr:=H.all (I:=Ideal.span {R}) h.rate (by omega) (by omega) hv
 refine hr.mono ?_
 push_cast
 linarith
theorem singular{U:Finset K}(hu:U⊆T)
  (hD:Ideal.span {R}≤D)(hp:D.IsPrime)(hd:dim D=m+1)
  (hh:m=1∨m=2)(ht:1<U.card)
  (hs:∀z∈U,j₀ z∈zeroLocus E D)
  (htan:Tangent ((G.motion d).differential d) D)
  (hch:(G.motion d).check d b ι (ν Polynomial.X) n r.x∈D)
  (hcut:∀I:Ideal (MvPolynomial Coord E),I.IsPrime→I≤D →
   G.eqn∈I→(G.motion d).check d b ι (ν Polynomial.X) n r.x∈I→dim I≤ m+1):
  Cap (load D U j₀ (fun _=>1)) (m+1) (price r m*coeff (B₀.chart E) D (m+1)):=by
 have hG:=hD (Ideal.mem_span_singleton.mpr h.prime.factor)
 have hJ:=h.jet.sub hu (le_refl 2)
 have hr (z:K) (hz:z∈U):=h.regular z (hu hz)
 have hv:(G.motion d).differential d (G.motion d).D-
   (G.motion d).D*(G.motion d).R∈D:=by
  rw[G.diff_denom,sub_right_comm,sub_self,zero_sub]
  exact D.neg_mem hG
 obtain⟨F,inst,φ,rfl,⟨g⟩⟩:=hJ.assemble (M:=G.motion d) rfl hr h.rate h.length hp ht hs htan hv hch
 exact graph_load h.physical g hJ hr h.rate h.bounds h.index h.horiz h.vert h.left h.right
  hG h.short hs hcut hd hh (price_ge h.rate m)
theorem surface[CharP E 2130706433]
  (hf:(G.motion d).check d b ι (ν Polynomial.X) n r.x∉Ideal.span {R}):
  RateCap (B₀.chart E) (Ideal.span {R}) T j₀ (fun _=>1) 2 (price r 1):=by
 intro D hD hp hd
 rw[←load_incident]
 let U:=incident D T j₀
 have hu:U⊆T:=incident_sub
 have hs (z:K) (hz:z∈U):j₀ z∈zeroLocus E D:=(mem_incident.mp hz).2
 by_cases ht:U.card≤1
 · exact load_unit hd (le_trans (by exact_mod_cast ht) (one_le_price h.rate 1))
 obtain⟨z,hz⟩:=card_pos.mp (show 0<U.card by omega)
 have hA:G.A∉D:=by
  intro hA
  have he:=hs z hz _ hA
  rw[aeval_eq_eval] at he
  exact(h.regular z (hu hz)).unit he
 have hG:=hD (Ideal.mem_span_singleton.mpr h.prime.factor)
 by_contra hh
 have hb:Heavy B₀ D U j₀ s v₀ 2 ((r.c+1:ℚ)/2) r.graph:=by
  refine⟨hp,hd,hs,by decide,h.left,h.right,by positivity,(h.curve.restrict hD).sub hu,?_⟩
  simpa[price,U] using hh
 obtain⟨htan,hch⟩:=h.bounds.test h.horiz h.vert h.deg (p:=2130706433) (by decide)
  hb h.rate h.length (h.jet.sub hu (le_refl 2)) (fun z hz=>h.regular z (hu hz)) hG hA
  ⟨_,Ideal.isPrime_span_singleton_of_prime h.prime.prime,hD,Ideal.mem_span_singleton.mpr h.prime.factor,hf⟩
 apply hh
 apply h.singular (m:=1) hu hD hp hd (Or.inl rfl) (by omega) hs htan hch
 intro I hi hi' hg hF
 exact prime_second h.prime.prime (h.prime.minimal I hi (fun e=>hA (hi' e)) hg) hf hF
end Board
end Graph
end Aster71
end
end
/- AsterGraphScale71 -/
section
namespace Aster71.Graph
theorem price_max{d:ℕ}{r:Rate}(hr:r.Valid d):
  ((r.c+1:ℚ)/2)*((r.graph:ℚ)/2)^2≤568500000000000/8:=by
 have hh:(r.c+1:ℚ)*r.graph*r.graph≤568500000000000:=by
  exact_mod_cast hr.charges.2.2.2.1
 linarith only[hh]
end Aster71.Graph
end
/- AsterGraphLimit71 -/
section
/-! A global sample bound for a linear regular graph. The remaining
coefficient is the ordinary Hilbert coefficient in the doubled tile. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:Rate}{W:Coord→ℕ}{l:ℕ}
variable{D:Ideal (MvPolynomial Coord E)}{G:Graph E}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 {i₀:Coord} [Infinite E]
namespace Graph
open MvPolynomial
namespace Board
variable(h:Board k b ι d j₀ T n r G B₀ s v₀ R)
include h
theorem dim_eq:dim (Ideal.span {R})=3:=by
 have hd:=natDegree_affineHilbertPolynomial_span_singleton_add_one h.prime.prime.ne_zero
  (Ideal.isPrime_span_singleton_of_prime h.prime.prime).ne_top
 rw[Nat.card_eq_fintype_card,Fintype.card_fin] at hd
 exact Nat.succ.inj hd
theorem volume[CharP E 2130706433]:
  Cap (load (Ideal.span {R}) T j₀ (fun _=>1)) 3
   (price r 2*coeff (B₀.chart E) (Ideal.span {R}) 3):=by
 have hp:=Ideal.isPrime_span_singleton_of_prime h.prime.prime
 by_cases ht:T.card≤1
 · exact load_unit h.dim_eq (le_trans (by exact_mod_cast ht) (one_le_price h.rate 2))
 by_cases hf:(G.motion d).check d b ι (ν Polynomial.X) n r.x∈Ideal.span {R}
 · apply h.singular (m:=2) (Subset.refl T) le_rfl hp h.dim_eq (Or.inr rfl)
    (by omega) h.sites (h.prime.fixed d) hf
   intro I hi _ he _
   have hh:G.eqn≠0:=by
    intro hh
    apply h.prime.unit
    rw[←G.pd_eqn,hh,map_zero];exact Ideal.zero_mem _
   exact prime_first hi hh he
 have hh:=h.surface hf
 obtain⟨hd,hx,_⟩:=h.rate.bounds
 have h':b.d≤r.x:=hd.trans (le_trans (by decide) hx)
 have hfee:Tariff B₀ s v₀ ((G.motion d).check d b ι (ν Polynomial.X) n r.x) (r.wt b.d):=
  ⟨h.first.check _ _ _ _ h' h.length,h.second.check _ _ _ _ h' h.length⟩
 have hw:18817<r.x:=by omega
 have hc:=h.rate.charges.2.1
 generalize hδ:(18817:ℕ)=δ₁ at hw hc
 have hcheck:=h.jet.check h.regular rfl b hδ hw.le h.length
 have hs:price r 1*((r.wt b.d:ℚ)/2)≤ ↑(r.x-δ₁:ℕ)*price r 2:=by
  have h₀:price r 2=price r 1*((r.graph:ℚ)/2):=by unfold price;ring
  rw[h₀,mul_left_comm (↑(r.x-δ₁:ℕ):ℚ)]
  apply mul_le_mul_of_nonneg_left _ (le_trans zero_le_one (one_le_price h.rate 1))
  rw[←mul_div_assoc,←Nat.cast_mul]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (by rw[mul_comm];omega))
   (by norm_num)
 exact hh.uniform (d:=3) (l:=r.x-δ₁) (le_trans zero_le_one (one_le_price h.rate 1)) (by decide)
  le_rfl hp h.dim_eq hf (hfee.allowed (by decide:0<2) h.left h.right)
  (fun z hz=>Ideal.mem_sup_right (hcheck _ hz)) (by omega) hs
theorem count[CharP E 2130706433]:
  (T.card:ℚ)≤568500000000000/8*coeff (B₀.chart E) (Ideal.span {R}) 3*6:=by
 apply le_trans (cap_points (d:=3) (by simp) h.sites h.volume)
 rw[show Nat.factorial 3=6 by decide,Nat.cast_ofNat]
 exact mul_le_mul_of_nonneg_right
  (mul_le_mul_of_nonneg_right (price_max h.rate) (coeff_nonneg h.dim_eq.le)) (by norm_num)
end Board
end Graph
end Aster71
end
end
/- AsterView71 -/
section
/-! Degree boxes before and after passing to the quotient of a
polynomial ring. The two caps may be translated independently. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Filter Module Koala73.Geometry Koala73.Loom
open scoped Classical Pointwise
variable{E σ:Type} [Field E][Fintype σ]{P I:Ideal (MvPolynomial σ E)}
 {a b c d e n m l:ℕ}{F G H:MvPolynomial σ E}
 {u v:MvPolynomial σ E ⧸ P}
 {V:Submodule E (MvPolynomial σ E)}
 {U D:Submodule E (MvPolynomial σ E ⧸ P)}
namespace Box
variable(B:Box σ)
def region(a b:ℕ):Set (σ →₀ ℕ):=
 {x | Finsupp.weight B.S x≤a∧Finsupp.weight B.T x≤b}
def frame(E:Type)[Field E](a b:ℕ):=
 restrictSupport E (B.region a b)
def view(P:Ideal (MvPolynomial σ E))(a b:ℕ):=
 (B.frame E a b).map (Ideal.Quotient.mkₐ E P).toLinearMap
def size(P:Ideal (MvPolynomial σ E))(a b:ℕ):=finrank E (B.view P a b)
theorem mem_frame:F∈B.frame E a b↔WeightCap B.S a F∧WeightCap B.T b F:=by
 rw[frame,mem_restrictSupport_iff]
 exact⟨fun h=>⟨fun _ hx=>(h hx).1,fun _ hx=>(h hx).2⟩,
  fun h x hx=>⟨h.1 _ hx,h.2 _ hx⟩⟩
theorem mem_view:u∈B.view P a b↔ ∃F∈B.frame E a b,Ideal.Quotient.mk P F=u:=Iff.rfl
theorem frame_mono(ha:a≤c)(hb:b≤d):B.frame E a b≤B.frame E c d:=
 restrictSupport_mono E (fun _ h=>⟨h.1.trans ha,h.2.trans hb⟩)
theorem view_mono(ha:a≤c)(hb:b≤d):B.view P a b≤B.view P c d:=
 Submodule.map_mono (B.frame_mono ha hb)
theorem frame_mul(hf:F∈B.frame E a b)(hg:G∈B.frame E c d):
  F*G∈B.frame E (a+c) (b+d):=by
 obtain⟨h₁,h₂⟩:=(B.mem_frame).mp hf
 obtain⟨h₃,h₄⟩:=(B.mem_frame).mp hg
 exact(B.mem_frame).mpr ⟨h₁.mul h₃,h₂.mul h₄⟩
theorem view_mul(hu:u∈B.view P a b)(hv:v∈B.view P c d):
  u*v∈B.view P (a+c) (b+d):=by
 obtain⟨F,hF,rfl⟩:=(B.mem_view).mp hu
 obtain⟨G,hG,rfl⟩:=(B.mem_view).mp hv
 exact B.mem_view.mpr ⟨_,B.frame_mul hF hG,map_mul _ _ _⟩
theorem degree_region{x:σ →₀ ℕ}(h:x∈B.region a b):x.degree≤a:=by
 rw[Finsupp.degree_eq_weight_one]
 refine le_trans ?_ h.1
 rw[Finsupp.weight_eq_sum,Finsupp.weight_eq_sum]
 exact sum_le_sum fun i _=>Nat.mul_le_mul_left _ (B.positive i)
instance finite_region:Fintype (B.region a b):=Set.Finite.fintype
 ((Finsupp.finite_of_degree_le a).subset (fun _ h=>B.degree_region h))
def count(a b:ℕ):=Fintype.card (B.region a b)
instance frame_finite:FiniteDimensional E (B.frame E a b):=
 Module.Finite.of_basis (basisRestrictSupport E _)
instance view_finite:FiniteDimensional E (B.view P a b):=by
 rw[view]
 infer_instance
theorem frame_rank(E:Type)[Field E](a b:ℕ):
  finrank E (B.frame E a b)=B.count a b:=
 finrank_eq_card_basis (basisRestrictSupport E _)
theorem one_frame(E:Type)[Field E](a b:ℕ):(1:MvPolynomial σ E)∈B.frame E a b:=
 B.mem_frame.mpr ⟨WeightCap.one.mono (Nat.zero_le _),WeightCap.one.mono (Nat.zero_le _)⟩
theorem one_view(P:Ideal (MvPolynomial σ E))(a b:ℕ):
  (1:MvPolynomial σ E ⧸ P)∈B.view P a b:=
 B.mem_view.mpr ⟨_,B.one_frame E a b,map_one _⟩
private theorem module_pos(E W:Type)[Field E][AddCommGroup W][Module E W]
  [FiniteDimensional E W][Nontrivial W]:0<Module.finrank E W:=Module.finrank_pos
theorem size_pos(hp:P.IsPrime)(a b:ℕ):0<B.size P a b:=by
 let _:=hp
 let _:Nontrivial (B.view P a b):=⟨⟨⟨1,B.one_view _ _ _⟩,0,
  fun e=>one_ne_zero (congrArg Subtype.val e)⟩⟩
 exact module_pos E _
end Box
end Aster71
end
end
/- AsterCensus71 -/
section
/-! A common nested-sum description for the scalar and graph
boxes. It can also count independent constraints over a point. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Census
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.Halyard71
open scoped Classical
local notation "Coord" => Fin 4
variable{B:Box Coord}{a b c d e i j k m n p q r s t u v w:ℕ}
abbrev chain(p q a b:ℕ):=
 Σ r:Fin (b/q+1),Σ k:Fin ((b-q*r.val)/2+1),
  Σ j:Fin (b-q*r.val-2*k.val+1),Fin (a+1-(p*r.val+k.val+j.val))
def read(hS:B.S=four p)(hT:B.T=three q)(hq:0<q)
  (x:B.region a b):chain p q a b:=by
 have h:=x.property
 change Finsupp.weight B.S x.val≤a∧Finsupp.weight B.T x.val≤b at h
 rw[hS,hT,four_fee,three_fee] at h
 have hr:x.val 3≤b/q:=(Nat.le_div_iff_mul_le hq).mpr (by rw[mul_comm];omega)
 exact⟨⟨x.val 3,by omega⟩,⟨x.val 2,by dsimp only;omega⟩,
  ⟨x.val 1,by dsimp only;omega⟩,⟨x.val 0,by dsimp only;omega⟩⟩
def make(hS:B.S=four p)(hT:B.T=three q)(hq:0<q)
  (y:chain p q a b):B.region a b:=by
 obtain⟨r,k,j,i⟩:=y
 refine⟨vec i.val j.val k.val r.val,?_⟩
 change Finsupp.weight B.S _≤a∧Finsupp.weight B.T _≤b
 rw[hS,hT,four_fee,three_fee]
 change i.val+j.val+k.val+p*r.val≤a∧j.val+2*k.val+q*r.val≤b
 have hr:=(Nat.le_div_iff_mul_le hq).mp (Nat.le_of_lt_succ r.isLt)
 rw[mul_comm] at hr
 clear * - hr; omega
def chainEquiv(hS:B.S=four p)(hT:B.T=three q)(hq:0<q)(a b:ℕ):
  B.region a b ≃ chain p q a b where
 toFun:=read hS hT hq
 invFun:=make hS hT hq
 left_inv:=by
  intro x
  apply Subtype.ext
  ext i
  fin_cases i<;>rfl
 right_inv:=by rintro ⟨r,k,j,i⟩;rfl
def weights{M:Type} [AddCommMonoid M](p q a b:ℕ)(f:Vec→M):=
 ∑r∈range (b/q+1), ∑k∈range ((b-q*r)/2+1),
  ∑j∈range (b-q*r-2*k+1), ∑i∈range (a+1-(p*r+k+j)),f (vec i j k r)
theorem region_sum{M:Type} [AddCommMonoid M]
  (hS:B.S=four p)(hT:B.T=three q)(hq:0<q)
  (a b:ℕ)(f:Vec→M):
  (∑x:B.region a b,f x.val)=weights p q a b f:=by
 rw[←Equiv.sum_comp (chainEquiv hS hT hq a b).symm]
 simp only[chain,Fintype.sum_sigma]
 unfold weights
 rw[←Fin.sum_univ_eq_sum_range]
 refine sum_congr rfl fun r _=> ?_
 rw[←Fin.sum_univ_eq_sum_range]
 refine sum_congr rfl fun k _=> ?_
 rw[←Fin.sum_univ_eq_sum_range]
 refine sum_congr rfl fun j _=> ?_
 rw[←Fin.sum_univ_eq_sum_range]
 rfl
def raw(p q a b:ℕ):=
 ∑r∈range (b/q+1), ∑k∈range ((b-q*r)/2+1),
  ∑j∈range (b-q*r-2*k+1),(a+1-(p*r+k+j))
theorem count_raw(hS:B.S=four p)(hT:B.T=three q)(hq:0<q)
  (a b:ℕ):B.count a b=raw p q a b:=by
 simpa only[weights,raw,sum_const,card_range,card_univ,smul_eq_mul,mul_one,Box.count]
  using region_sum hS hT hq a b (fun _=>(1:ℕ))
end Aster71.Census
end
end
/- AsterCensusStep71 -/
section
/-! Peel off one horizontal layer of a box and one diagonal
layer of a slice. Both reductions also hold at the truncated endpoints. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Census
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.Halyard71
open scoped Classical
local notation "Coord" => Fin 4
variable{B:Box Coord}{a b c d e i j k m n p q r s t u v w:ℕ}
def line(a b:ℕ):= ∑j∈range (b+1),(a+1-j)
def slice(a b:ℕ):= ∑k∈range (b/2+1), ∑j∈range (b-2*k+1),(a+1-(k+j))
theorem raw_start(h:b<q)(p a:ℕ):raw p q a b=slice a b:=by
 simp[raw,slice,Nat.div_eq_of_lt h]
theorem raw_step(hq:0<q)(p a b:ℕ):
  raw p q (a+p) (b+q)=slice (a+p) (b+q)+raw p q a b:=by
 unfold raw
 rw[show(b+q)/q+1=b/q+1+1 by rw[Nat.add_div_right _ hq],sum_range_succ',add_comm]
 simp only[Nat.mul_succ,Nat.add_sub_add_right,mul_zero,Nat.sub_zero,zero_add]
 congr 1
 refine sum_congr rfl fun r _=>sum_congr rfl fun k _=>sum_congr rfl fun j _=> ?_
 clear * -; omega
theorem slice_start(h:b<2)(a:ℕ):slice a b=line a b:=by
 simp[slice,line,Nat.div_eq_of_lt h]
theorem slice_step(a b:ℕ):
  slice (a+1) (b+2)=line (a+1) (b+2)+slice a b:=by
 unfold slice
 rw[show(b+2)/2+1=b/2+1+1 by omega,sum_range_succ',add_comm]
 simp only[Nat.mul_succ,Nat.add_sub_add_right,mul_zero,Nat.sub_zero,zero_add]
 congr 1
 refine sum_congr rfl fun k _=>sum_congr rfl fun j _=> ?_
 omega
theorem line_eq(h:b≤a):
  (line a b:ℚ)=((b:ℚ)+1)*(a+1-(b:ℚ)/2):=by
 have he:line a b + ∑j∈range (b+1),j=(b+1)*(a+1):=by
  unfold line
  rw[←sum_add_distrib]
  conv_rhs=>rw[←card_range (b+1),←smul_eq_mul,←sum_const]
  exact sum_congr rfl (fun j hj=>Nat.sub_add_cancel (by rw[mem_range] at hj;omega))
 have he':(∑j∈range (b+1),j)*2=(b+1)*b:=by rw[sum_range_id_mul_two,Nat.add_sub_cancel]
 have h₀:=congrArg (fun x:ℕ=>(x:ℚ)) he
 have h₁:=congrArg (fun x:ℕ=>(x:ℚ)) he'
 push_cast at h₀ h₁
 linarith only[h₀,h₁]
end Aster71.Census
end
end
/- AsterSliceForm71 -/
section
/-! The three-coordinate slice and the three periodic
coefficients in the four-coordinate count. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Census
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.Halyard71
open scoped Classical
local notation "Coord" => Fin 4
variable{B:Box Coord}{a b c d e i j k m n p q r s t u v w:ℕ}
def tri(a b r:ℚ):=(a+1-b/2)*((b+2)^2-r)/4
theorem slice_eq(h:b≤a):
  (slice a b:ℚ)=tri a b (b%2:ℕ):=by
 induction b using Nat.strong_induction_on generalizing a with
 | ind b ih=>
  by_cases hb:b<2
  · rw[slice_start hb,line_eq h]
    interval_cases b<;>norm_num[tri]<;>ring
  obtain⟨b,rfl⟩:∃t,b=t+2:=⟨b-2,by omega⟩
  obtain⟨a,rfl⟩:∃t,a=t+1:=⟨a-1,by omega⟩
  rw[slice_step,Nat.cast_add,line_eq h,ih b (by omega) (by omega),Nat.add_mod_right]
  unfold tri
  push_cast
  ring
def coefA:ℕ→ℚ
 | 0=>864 | 1=>660 | 2=>672 | 3=>756 | 4=>768 | _=>564
def coefB:ℕ→ℚ
 | 0=>360 | 1=>446 | 2=>424 | 3=>414 | 4=>392 | _=>478
def coefC:ℕ→ℚ
 | 0=>864 | 1=>655 | 2=>608 | 3=>783 | 4=>736 | _=>527
def quartic(a b:ℚ):=
 (a*(24*b^3+252*b^2+792*b)-11*b^4-94*b^3-132*b^2)/864
def portion(a b:ℚ)(r:ℕ):=
 quartic a b+(a*coefA r+b*coefB r+coefC r)/864
theorem coefficients(r:ℕ)(h:r<6):
  coefA ((r+3)%6)-coefA r=108-216*(((r+3)%2:ℕ):ℚ) ∧
  coefB ((r+3)%6)-coefB r= -54+108*(((r+3)%2:ℕ):ℚ) ∧
  coefA ((r+3)%6)+3*coefB ((r+3)%6)+coefC ((r+3)%6)-coefC r =
   2025-108*(((r+3)%2:ℕ):ℚ):=by
 interval_cases r<;>norm_num[coefA,coefB,coefC]
end Aster71.Census
end
end
/- AsterCensusShell71 -/
section
/-! The increase of the three-coordinate count at an adjacent
index. The formula remains valid one step beyond the diagonal. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Census
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.Halyard71
open scoped Classical
local notation "Coord" => Fin 4
variable{B:Box Coord}{a b c d e i j k m n p q r s t u v w:ℕ}
theorem line_edge(a:ℕ):
  (line a (a+1):ℚ)=((a:ℚ)+2)*(a+1-((a:ℚ)+1)/2):=by
 have h:line a (a+1)=line a a:=by
  rw[line,line,sum_range_succ,Nat.sub_self,add_zero]
 rw[h,line_eq (le_refl _)]
 ring
theorem slice_edge(h:b≤a+1):
  (slice a b:ℚ)=tri a b (b%2:ℕ):=by
 rcases (show b≤a∨b=a+1 by omega) with hh|rfl
 · exact slice_eq hh
 cases a with
 | zero=>rw[slice_start (by decide),line_edge];norm_num[tri]
 | succ a=>
  rw[slice_step,Nat.cast_add,line_edge,slice_eq (le_refl _),show(a+1+1)%2=a%2 by omega]
  unfold tri
  push_cast
  ring
theorem slice_shell(h:b≤a):
  ((4*(a:ℚ)*b-3*(b:ℚ)^2)/8) ≤
   (slice a (b+1):ℚ)-slice a b:=by
 rw[slice_edge (Nat.add_le_add_right h 1),slice_eq h,Nat.cast_add,Nat.cast_one]
 have ha:(b:ℚ)≤a:=by exact_mod_cast h
 unfold tri
 rcases (show b%2=0∧(b+1)%2=1∨b%2=1∧(b+1)%2=0 by omega) with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;>
  rw[h₁,h₂,Nat.cast_zero,Nat.cast_one]<;>nlinarith
theorem slice_cap(h:b≤a):(slice a b:ℚ)≤tri a b 0:=by
 rw[slice_eq h]
 unfold tri
 have h₁:(b:ℚ)≤a:=by exact_mod_cast h
 have h₂:0≤(a:ℚ)+1-(b:ℚ)/2:=by linarith
 exact div_le_div_of_nonneg_right
  (mul_le_mul_of_nonneg_left (sub_le_sub_left (Nat.cast_nonneg _) _) h₂) (by norm_num)
end Aster71.Census
end
end
/- AsterViewRank71 -/
section
/-! The two-cap filtration sampled along the tile ray has exactly the
Hilbert function of the tile embedding. This identifies all leading coefficients. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Filter Module Koala73.Geometry Koala73.Loom
open scoped Classical Pointwise
variable{E σ:Type} [Field E][Fintype σ]{P I:Ideal (MvPolynomial σ E)}
 {a b c d e n m l:ℕ}{F G H:MvPolynomial σ E}
 {u v:MvPolynomial σ E ⧸ P}
 {V:Submodule E (MvPolynomial σ E)}
 {U D:Submodule E (MvPolynomial σ E ⧸ P)}
namespace Box
variable(B:Box σ)
theorem tile_weight{w:σ→ℕ}(hw:∀i:B.Exps 1,Finsupp.weight w i.val≤a)
  {f:MvPolynomial (B.Exps 1) E}(h:f.totalDegree≤n):
  WeightCap w (a*n) ((B.chart E).tile f):=by
 have h':=(WeightCap.of_total h).scale a
 refine h'.substitute (B.chart E).tile.toRingHom ?_ ?_
 · intro c
   change WeightCap w 0 ((B.chart E).tile (C c))
   rw[show(B.chart E).tile (C c)=C c from (B.chart E).tile.commutes _]
   exact WeightCap.const _
 intro i
 change WeightCap w (a*1) ((B.chart E).tile (MvPolynomial.X i))
 rw[B.tile_var,mul_one]
 intro j hj
 rw[support_monomial,ite_eq_right one_ne_zero,mem_singleton] at hj
 rw[hj]
 exact hw i
theorem view_chart(P:Ideal (MvPolynomial σ E))(n:ℕ):
  B.view P (B.a*n) (B.b*n) =
   (quotientDegreeLE ((B.chart E).pull P) n).map ((B.chart E).factor P).toLinearMap:=by
 ext u
 rw[B.mem_view]
 constructor
 · rintro ⟨F,hF,rfl⟩
   obtain⟨h₁,h₂⟩:=B.mem_frame.mp hF
   obtain⟨G,hG,rfl⟩:=B.lift h₁ h₂
   exact⟨_,mk_mem_quotientDegreeLE hG,rfl⟩
 rintro ⟨v,hv,rfl⟩
 obtain⟨F,hF,rfl⟩:=mem_quotientDegreeLE.mp hv
 refine⟨_,B.mem_frame.mpr ⟨B.tile_weight (fun i=> ?_) hF,B.tile_weight (fun i=> ?_) hF⟩,rfl⟩
 · simpa using i.property.1
 · simpa using i.property.2
theorem size_chart(P:Ideal (MvPolynomial σ E))(n:ℕ):
  B.size P (B.a*n) (B.b*n)=affineHilbertFunction ((B.chart E).pull P) n:=by
 rw[size,B.view_chart]
 exact(Submodule.equivMapOfInjective ((B.chart E).factor P).toLinearMap
  ((B.chart E).factor_bij P).1 _).finrank_eq.symm
theorem size_eventual(P:Ideal (MvPolynomial σ E)):
  ∀ᶠ n:ℕ in atTop,(affineHilbertPolynomial ((B.chart E).pull P)).eval (n:ℚ) =
   (B.size P (B.a*n) (B.b*n):ℚ):=by
 simp_rw [B.size_chart]
 exact eventually_eval_affineHilbertPolynomial _
end Box
end Aster71
end
end
/- AsterPrincipalView71 -/
section
/-! Exact rank loss modulo a hypersurface. Multiplying by its equation
adds both weighted total degrees, including when one weight is zero. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Filter Module Koala73.Geometry Koala73.Loom
open scoped Classical Pointwise
variable{E σ:Type} [Field E][Fintype σ]{P I:Ideal (MvPolynomial σ E)}
 {a b c d e n m l:ℕ}{F G H:MvPolynomial σ E}
 {u v:MvPolynomial σ E ⧸ P}
 {V:Submodule E (MvPolynomial σ E)}
 {U D:Submodule E (MvPolynomial σ E ⧸ P)}
theorem filtered_rank{E M N:Type} [Field E][AddCommGroup M][AddCommGroup N]
  [Module E M][Module E N](f:M →ₗ[E] N)(V:Submodule E M)
  [FiniteDimensional E V]:
  finrank E (V.map f)+finrank E (V⊓LinearMap.ker f:Submodule E M) =
   finrank E V:=by
 let g:=f.domRestrict V
 have hr:LinearMap.range g=V.map f:=by
  ext y
  exact⟨fun ⟨x,h⟩=>⟨x,x.property,h⟩,fun ⟨x,h,h'⟩=>⟨⟨x,h⟩,h'⟩⟩
 have hk:(LinearMap.ker g).map V.subtype=V⊓LinearMap.ker f:=by
  ext x
  exact⟨fun ⟨p,hp,he⟩=>he ▸ ⟨p.property,hp⟩,fun ⟨h,h'⟩=>⟨⟨x,h⟩,h',rfl⟩⟩
 have hf:=g.finrank_range_add_finrank_ker
 rw[hr] at hf
 rw[←hk,(Submodule.equivMapOfInjective V.subtype V.subtype_injective _).finrank_eq.symm]
 exact hf
namespace Box
variable(B:Box σ)
theorem frame_div(h:F*G∈B.frame E (a+c) (b+d))(hF:F≠0)
  (hS:weightedTotalDegree B.S F=a)(hT:weightedTotalDegree B.T F=b):
  G∈B.frame E c d:=by
 by_cases hG:G=0
 · rw[hG];exact Submodule.zero_mem _
 obtain⟨hs,ht⟩:=B.mem_frame.mp h
 rw[←cap_equiv,weight_mul _ hF hG,hS] at hs
 rw[←cap_equiv,weight_mul _ hF hG,hT] at ht
 exact B.mem_frame.mpr ⟨cap_equiv.mp (by omega),cap_equiv.mp (by omega)⟩
theorem frame_ker(hF:F≠0)(hS:weightedTotalDegree B.S F=a)
  (hT:weightedTotalDegree B.T F=b)(c d:ℕ):
  B.frame E (a+c) (b+d)⊓LinearMap.ker
   (Ideal.Quotient.mkₐ E (Ideal.span {F})).toLinearMap =
   (B.frame E c d).map (LinearMap.mul E _ F):=by
 have h:F∈B.frame E a b:=
  B.mem_frame.mpr ⟨cap_equiv.mp hS.le,cap_equiv.mp hT.le⟩
 ext G
 rw[Submodule.mem_inf,LinearMap.mem_ker]
 change G∈_∧Ideal.Quotient.mk _ G=0↔_
 rw[Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]
 constructor
 · rintro ⟨hg,L,rfl⟩
   exact⟨L,B.frame_div hg hF hS hT,rfl⟩
 rintro ⟨L,hL,rfl⟩
 exact⟨B.frame_mul h hL,L,rfl⟩
theorem size_principal(hF:F≠0)(hS:weightedTotalDegree B.S F=a)
  (hT:weightedTotalDegree B.T F=b)(c d:ℕ):
  B.size (Ideal.span {F}) (a+c) (b+d)+B.count c d=B.count (a+c) (b+d):=by
 have h:=filtered_rank (Ideal.Quotient.mkₐ E (Ideal.span {F})).toLinearMap
  (B.frame E (a+c) (b+d))
 rw[B.frame_ker hF hS hT,
  (Submodule.equivMapOfInjective (LinearMap.mul E _ F)
   (fun _ _ he=>mul_left_cancel₀ hF he) _).finrank_eq.symm,
  B.frame_rank,B.frame_rank] at h
 exact h
theorem size_zero(hF:F≠0)
  (h:a<weightedTotalDegree B.S F∨b<weightedTotalDegree B.T F):
  B.size (Ideal.span {F}) a b=B.count a b:=by
 let L:=(Ideal.Quotient.mkₐ E (Ideal.span {F})).toLinearMap
 have hm:B.frame E a b⊓LinearMap.ker L= ⊥ := by
  refine eq_bot_iff.mpr ?_
  intro G hG
  obtain⟨hg,he⟩:=Submodule.mem_inf.mp hG
  have hh:Ideal.Quotient.mk (Ideal.span {F}) G=0:=LinearMap.mem_ker.mp he
  obtain⟨Q,rfl⟩:=Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hh)
  by_cases hQ:Q=0
  · rw[hQ,mul_zero];exact Submodule.zero_mem _
  obtain⟨hs,ht⟩:=B.mem_frame.mp hg
  rw[←cap_equiv,weight_mul _ hF hQ] at hs ht
  omega
 have h':=filtered_rank L (B.frame E a b)
 rw[hm,finrank_bot,add_zero,B.frame_rank] at h'
 exact h'
end Box
end Aster71
end
end
/- AsterGraphShell71 -/
section
/-! A lower estimate for the extra index column, and the
associated upper estimate for a graph quotient. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Census
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.Halyard71
open scoped Classical
local notation "Coord" => Fin 4
variable{B:Box Coord}{a b c d e i j k m n p q r s t u v w:ℕ}
def shell(s v:ℚ):=(4*s*v-3*v^2)/24
theorem shell_pos(hs:v≤ s):0≤ shell s v:=by
 have he:(v:ℚ)≤ s:=by exact_mod_cast hs
 unfold shell
 nlinarith
theorem raw_shell(hv:1<v)(hs:v≤ s)(n:ℕ):
  shell s v*(n:ℚ)^3≤(raw s v (s*n) (v*n+1):ℚ)-raw s v (s*n) (v*n):=by
 induction n with
 | zero=>
  rw[mul_zero,mul_zero,zero_add,raw_start hv,raw_start (by omega),
   slice_edge (le_refl _),slice_eq (le_refl _)]
  norm_num[tri]
 | succ n ih=>
  have hh:=slice_shell (Nat.mul_le_mul_right (n+1) hs)
  have h₁:=mul_le_mul_of_nonneg_left
   (show((n:ℚ)+1)^3-(n:ℚ)^3≤3*((n:ℚ)+1)^2 by
    linarith only[(show(0:ℚ)≤n by positivity)]) (shell_pos hs)
  rw[Nat.mul_succ,Nat.mul_succ,add_right_comm _ v 1,raw_step (by omega),raw_step (by omega),
   add_right_comm _ 1 v]
  simp only[Nat.cast_succ,Nat.cast_add,Nat.cast_one]
  rw[Nat.mul_succ,Nat.mul_succ,Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_mul] at hh
  unfold shell at *
  linarith only[ih,hh,h₁]
variable{E:Type} [Field E]{F H:MvPolynomial Coord E}
theorem factor_bound(hF:F≠0)(hf:H∣F)(h:F∈B.frame E a b)(c d:ℕ):
  B.size (Ideal.span {H}) (a+c) (b+d)+B.count c d≤B.count (a+c) (b+d):=by
 have hk:(B.frame E c d).map (LinearMap.mul E _ F) ≤
   B.frame E (a+c) (b+d)⊓LinearMap.ker (Ideal.Quotient.mkₐ E (Ideal.span {H})).toLinearMap:=by
  rintro _ ⟨G,hG,rfl⟩
  exact⟨B.frame_mul h hG,Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr
   (dvd_mul_of_dvd_left hf _))⟩
 have hl:=Submodule.finrank_mono hk
 rw[(Submodule.equivMapOfInjective (LinearMap.mul E _ F)
  (fun _ _ he=>mul_left_cancel₀ hF he) _).finrank_eq.symm,B.frame_rank] at hl
 rw[←B.frame_rank E (a+c),←filtered_rank (Ideal.Quotient.mkₐ E (Ideal.span {H})).toLinearMap]
 exact Nat.add_le_add_left hl _
end Aster71.Census
end
end
/- AsterAvoid71 -/
section
/-! Avoiding a finite family of primes suffices for multiplication by a
general section to have kernel annihilated by a power of the base ideal. -/
set_option maxHeartbeats 850000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Finset
open scoped Classical Pointwise
variable{R:Type} [CommRing R]{I J A P:Ideal R}{g x:R}{m n:ℕ}
 {E:Type} [Field E][Algebra E R]{V:Submodule E R}
def Filtered(A I:Ideal R)(g:R):Prop:=
 ∃N:ℕ,∀x:R,g*x∈I→ ∀y∈A^N,y*x∈I
theorem Filtered.join{f:R}(h:Filtered A (I⊔Ideal.span {f}) g)
  (h':Filtered A (I.colon {f}) g):Filtered A I g:=by
 obtain⟨a,ha⟩:=h
 obtain⟨b,hb⟩:=h'
 refine⟨a+b,fun x hx y hy=> ?_⟩
 rw[pow_add] at hy
 have hh:∀z∈A^a,∀w∈A^b,z*w*x∈I:=by
  intro z hz w hw
  obtain⟨i,hi,r,hr,hzr⟩:=Submodule.mem_sup.mp
   (ha x (Ideal.mem_sup_left hx) z hz)
  obtain⟨u,rfl⟩:=Ideal.mem_span_singleton.mp hr
  have hg:g*u∈I.colon {f}:=by
   apply Submodule.mem_colon_singleton.mpr
   rw[smul_eq_mul,mul_assoc,mul_comm u f]
   have hh:=I.sub_mem (Ideal.mul_mem_left _ z hx) (Ideal.mul_mem_left _ g hi)
   rw[mul_left_comm z g,←mul_sub,←hzr,add_sub_cancel_left] at hh
   simpa only[mul_comm u f] using hh
  have hc:=Submodule.mem_colon_singleton.mp (hb u hg w hw)
  rw[smul_eq_mul,mul_assoc,mul_comm u f] at hc
  rw[mul_comm z w,mul_assoc,←hzr,mul_add]
  exact I.add_mem (Ideal.mul_mem_left _ _ hi) hc
 refine Submodule.mul_induction_on (C:=fun t=>t*x∈I) hy hh ?_
 intro p q hp hq
 rw[add_mul]
 exact I.add_mem hp hq
theorem divide_nonprime(hp:¬ I.IsPrime)(ht:I≠ ⊤):
  ∃f,I<I⊔Ideal.span {f}∧I<I.colon {f}:=by
 have hn:∃f g,f*g∈I∧f∉I∧g∉I:=by
  by_contra! h
  exact hp ⟨ht,fun {f g} hm=>or_iff_not_imp_left.mpr (h f g hm)⟩
 obtain⟨f,g,hfg,hf,hg⟩:=hn
 refine⟨g,lt_of_le_not_ge le_sup_left ?_,lt_of_le_not_ge Ideal.le_colon ?_⟩
 · exact fun h=>hg (h (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))
 exact fun h=>hf (h (Submodule.mem_colon_singleton.mpr hfg))
theorem filter_tests[IsNoetherianRing R](A I:Ideal R):
  ∃U:Finset (Ideal R),(∀P∈U,P.IsPrime∧ ¬ A≤P) ∧
   ∀g:R,(∀P∈U,g∉P)→Filtered A I g:=by
 induction I using WellFounded.induction (wellFounded_gt (α:=Ideal R)) with
 | h I ih=>
  by_cases hi:A≤I
  · refine⟨∅,by simp,fun _ _=>⟨1,fun x _ y hy=>Ideal.mul_mem_right _ _
     (hi (by rwa[pow_one] at hy))⟩⟩
  by_cases hp:I.IsPrime
  · refine⟨{I},by simpa using And.intro hp hi,fun g hg=>⟨0,fun x hx y _=> ?_⟩⟩
    exact Ideal.mul_mem_left _ _ ((hp.mem_or_mem hx).resolve_left (hg _ (mem_singleton_self _)))
  have ht:I≠ ⊤ := fun he=>hi (by rw[he];exact le_top)
  obtain⟨f,h₁,h₂⟩:=divide_nonprime hp ht
  obtain⟨U,hu,ha⟩:=ih _ h₁
  obtain⟨V,hv,hb⟩:=ih _ h₂
  refine⟨U∪V,fun P h=>(mem_union.mp h).elim (hu P) (hv P),fun g hg=> ?_⟩
  exact(ha g (fun P h=>hg P (mem_union_left _ h))).join
   (hb g (fun P h=>hg P (mem_union_right _ h)))
theorem exists_section[Infinite E]{F:Type} [AddCommGroup F][Module E F]
  (L:F →ₗ[E] R)(U:Finset (Ideal R))
  (h:∀P∈U, ¬ Ideal.span (Set.range L)≤P):
  ∃x:F, ∀P∈U,L x∉P:=by
 let V (P:U):=Submodule.comap L (P.val.restrictScalars E)
 have hv (P:U):V P≠ ⊤ := by
  intro hh
  apply h P.val P.property
  apply Ideal.span_le.mpr
  rintro _ ⟨x,rfl⟩
  change x∈V P
  rw[hh];trivial
 obtain⟨x,hx⟩:=Submodule.exists_forall_notMem_of_forall_ne_top V hv
 exact⟨x,fun P hp=>hx ⟨P,hp⟩⟩
theorem choose_filter[Infinite E][IsNoetherianRing R]{F:Type}
  [AddCommGroup F][Module E F](L:F →ₗ[E] R)(I:Ideal R):
  ∃x:F,Filtered (Ideal.span (Set.range L)) I (L x):=by
 obtain⟨U,hu,hf⟩:=filter_tests (Ideal.span (Set.range L)) I
 obtain⟨x,hx⟩:=exists_section L U (fun P hp=>(hu P hp).2)
 exact⟨x,hf _ hx⟩
end Aster71
end
end
/- AsterArtin71 -/
section
/-! From annihilation of the kernel by a power to actual injectivity
after restricting the source to sufficiently high powers. -/
set_option maxHeartbeats 850000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Finset
open scoped Classical Pointwise
variable{R:Type} [CommRing R]{I J A P:Ideal R}{g x:R}{m n:ℕ}
 {E:Type} [Field E][Algebra E R]{V:Submodule E R}
theorem artin[IsNoetherianRing R](I A:Ideal R)(n:ℕ):
  ∃k:ℕ,I^k⊓A≤I^n*A:=by
 obtain⟨k,hk⟩:=I.exists_pow_inf_eq_pow_smul A
 refine⟨n+k,?_⟩
 have h:=hk (n+k) (by omega)
 change I^(n+k)*⊤ ⊓ A=I^(n+k-k)*(I^k*⊤ ⊓ A) at h
 rw[Ideal.mul_top,Ideal.mul_top,Nat.add_sub_cancel] at h
 rw[h]
 exact Ideal.mul_mono le_rfl inf_le_right
theorem Filtered.injective[IsNoetherianRing R](h:Filtered A I g):
  ∃k:ℕ,∀x∈A^k,g*x∈I→x∈I:=by
 obtain⟨n,hn⟩:=h
 obtain⟨k,hk⟩:=artin A (I.colon {g}) n
 have hh:A^n*(I.colon {g})≤I:=by
  rw[Ideal.mul_le]
  intro a ha b hb
  have hv:=Submodule.mem_colon_singleton.mp hb
  rw[smul_eq_mul,mul_comm] at hv
  exact hn b hv a ha
 refine⟨k,fun x hx h'=>hh (hk ⟨hx,Submodule.mem_colon_singleton.mpr ?_⟩)⟩
 rwa[smul_eq_mul,mul_comm]
theorem Filtered.tower[IsNoetherianRing R](h:Filtered A I g):
  ∃k:ℕ,∀n:ℕ,∀x∈A^k,g^n*x∈I→x∈I:=by
 obtain⟨k,hk⟩:=h.injective
 refine⟨k,fun n x hx h'=> ?_⟩
 induction n with
 | zero=>simpa using h'
 | succ n ih=>
  apply ih
  rw[pow_succ',mul_assoc] at h'
  exact hk _ (Ideal.mul_mem_left _ _ hx) h'
theorem filtered_powers[IsNoetherianRing R][IsDomain R](I:Ideal R)
  (hg:g≠0)(h:∃k:ℕ,∀n≥k,∀x∈I^n,g*x∈I^(n+2)→x∈I^(n+1)):
  ∃N:ℕ,∀n≥N,∀x:R,g*x∈I^(n+1)→x∈I^n:=by
 obtain⟨k,hk⟩:=h
 obtain⟨m,hm⟩:=artin I (Ideal.span {g}) k
 refine⟨k+m,fun n hn x hx=> ?_⟩
 have hb:g*x∈I^k*Ideal.span {g}:=
  hm ⟨Ideal.pow_le_pow_right (by omega) hx,Ideal.mem_span_singleton.mpr (dvd_mul_right ..)⟩
 have he:x∈I^k:=by
  rw[Ideal.mul_comm,Ideal.mem_span_singleton_mul] at hb
  obtain⟨a,ha,ha'⟩:=hb
  rwa[←mul_left_cancel₀ hg ha']
 suffices ∀d≥k,d≤n→x∈I^d from this n (by omega) le_rfl
 intro d hd
 induction d,hd using Nat.le_induction with
 | base=>exact fun _=>he
 | succ d hd ih=>
  intro h'
  exact hk d hd x (ih (by omega)) (Ideal.pow_le_pow_right (by omega) hx)
end Aster71
end
end
/- AsterSuper71 -/
section
/-! A general element of a linear system gives an eventual injective
map R/I^n → R/I^(n+1). The Rees algebra is the only graded ring
needed for the argument. -/
set_option maxHeartbeats 850000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Finset
open scoped Classical Pointwise
variable{R:Type} [CommRing R]{I J A P:Ideal R}{g x:R}{m n:ℕ}
 {E:Type} [Field E][Algebra E R]{V:Submodule E R}
namespace Rees
open Polynomial
def initial(I:Ideal R):Ideal (reesAlgebra I) where
 carrier:={p | ∀n,p.val.coeff n∈I^(n+1)}
 zero_mem':=by intro n;simp
 add_mem':=by
  intro p q hp hq n
  change (p.val+q.val).coeff n∈_
  rw[coeff_add]
  exact Ideal.add_mem _ (hp n) (hq n)
 smul_mem':=by
  intro p q hq n
  change (p.val*q.val).coeff n∈_
  rw[coeff_mul]
  apply Ideal.sum_mem
  rintro ⟨a,b⟩ hab
  have hh:a+b=n:=mem_antidiagonal.mp hab
  rw[←hh,add_assoc,pow_add]
  exact Ideal.mul_mem_mul (p.property a) (hq b)
def mono(hx:x∈I^n):reesAlgebra I:=
 ⟨monomial n x,reesAlgebra.monomial_mem.mpr hx⟩
theorem initial_mono(hx:x∈I^n):mono hx∈initial I↔x∈I^(n+1):=by
 change (∀i,(monomial n x).coeff i∈I^(i+1))↔_
 constructor
 · intro h;simpa using h n
 intro h i
 rw[coeff_monomial,Finsupp.single_apply]
 split
 · subst i;exact h
 exact Ideal.zero_mem _
def vector(I:Ideal R):I →ₗ[R] reesAlgebra I where
 toFun x:=mono (show x.val∈I^1 by rw[pow_one];exact x.property)
 map_add' x y:=Subtype.ext (by change monomial 1 (x.val+y.val)=_;exact map_add _ _ _)
 map_smul' c x:=Subtype.ext (by
  change monomial 1 (c•x.val)=c•(monomial 1 x.val)
  exact map_smul _ _ _)
def positive(I:Ideal R):=Ideal.span (Set.range (vector I))
theorem positive_pow(hx:x∈I^n):mono hx∈(positive I)^n:=by
 induction n generalizing x with
 | zero=>rw[pow_zero,Ideal.one_eq_top];trivial
 | succ n ih=>
  have hh:x∈I^n*I:=by rwa[←pow_succ]
  have aux:∀y∈I^n*I,∀hy:y∈I^(n+1),mono hy∈positive I^(n+1):=by
   intro y hy
   refine Submodule.mul_induction_on' (C:=fun z _=>
    ∀hz:z∈I^(n+1),mono hz∈positive I^(n+1)) ?_ ?_ hy
   · intro a ha b hb hab
     have he:mono hab=mono ha*vector I ⟨b,hb⟩:=by
      apply Subtype.ext
      exact(monomial_mul_monomial _ _ _ _).symm
     rw[he,pow_succ]
     exact Ideal.mul_mem_mul (ih ha) (Ideal.subset_span (Set.mem_range_self _))
   · intro a ha b hb h₁ h₂ hab
     have ha':a∈I^(n+1):=by rwa[pow_succ]
     have hb':b∈I^(n+1):=by rwa[pow_succ]
     have he:mono hab=mono ha'+mono hb':=Subtype.ext (map_add (monomial (n+1)) _ _)
     rw[he]
     exact Ideal.add_mem _ (h₁ ha') (h₂ hb')
  exact aux x hh hx
theorem eventual[IsNoetherianRing R]{f:I}
  (h:Filtered (positive I) (initial I) (vector I f)):
  ∃k:ℕ,∀n≥k,∀x∈I^n,f.val*x∈I^(n+2)→x∈I^(n+1):=by
 obtain⟨k,hk⟩:=h.injective
 refine⟨k,fun n hn x hx he=> ?_⟩
 apply(initial_mono hx).mp
 apply hk _ (Ideal.pow_le_pow_right hn (positive_pow hx))
 have hm:f.val*x∈I^(n+1):=Ideal.pow_le_pow_right (by omega) he
 have he':vector I f*mono hx=mono hm:=by
  apply Subtype.ext
  change monomial 1 f.val*monomial n x=monomial (n+1) (f.val*x)
  rw[monomial_mul_monomial,add_comm 1]
 rw[he']
 exact(initial_mono hm).mpr he
end Rees
end Aster71
end
end
/- AsterSuperChoice71 -/
section
/-! Choosing a nonzero element of the prescribed linear system. -/
set_option maxHeartbeats 850000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Finset
open scoped Classical Pointwise
variable{R:Type} [CommRing R]{I J A P:Ideal R}{g x:R}{m n:ℕ}
 {E:Type} [Field E][Algebra E R]{V:Submodule E R}
theorem filter_nonzero[Infinite E][IsNoetherianRing R]{F:Type}
  [AddCommGroup F][Module E F](L:F →ₗ[E] R)(I:Ideal R)
  (hL:∃x,L x≠0):
  ∃x:F,L x≠0∧Filtered (Ideal.span (Set.range L)) I (L x):=by
 obtain⟨U,hu,hf⟩:=filter_tests (Ideal.span (Set.range L)) I
 have ht (P:Ideal R) (hp:P∈insert ⊥ U):¬ Ideal.span (Set.range L)≤P:=by
  rcases mem_insert.mp hp with rfl | hp
  · obtain⟨x,hx⟩:=hL
    exact fun he=>hx (he (Ideal.subset_span (Set.mem_range_self x)))
  exact(hu P hp).2
 obtain⟨x,hx⟩:=exists_section L _ ht
 exact⟨x,hx _ (mem_insert_self ..),hf _ (fun P hp=>hx P (mem_insert_of_mem hp))⟩
namespace Rees
variable{F:Type} [AddCommGroup F][Module E F](L:F →ₗ[E] R)
def imageIdeal:=Ideal.span (Set.range L)
def toIdeal:F →ₗ[E] imageIdeal L:=
 L.codRestrict ((imageIdeal L).restrictScalars E)
  (fun x=>Ideal.subset_span (Set.mem_range_self x))
theorem image_vector:
  positive (imageIdeal L) =
   Ideal.span (Set.range (fun x=>vector (imageIdeal L) (toIdeal L x))):=by
 let I:=imageIdeal L
 apply le_antisymm
 · apply Ideal.span_le.mpr
   rintro _ ⟨⟨x,hx⟩,rfl⟩
   let A:=Ideal.span (Set.range (fun x=>vector I (toIdeal L x)))
   suffices ∀y∈Ideal.span (Set.range L),∀hy:y∈I,vector I ⟨y,hy⟩∈A from
    this x hx hx
   intro y hy
   induction hy using Submodule.span_induction with
   | mem y hy=>
    obtain⟨z,rfl⟩:=hy
    intro _
    exact Ideal.subset_span (Set.mem_range_self z)
   | zero=>intro _;exact(map_zero (vector I)).symm ▸ A.zero_mem
   | add a b ha hb h₁ h₂=>
    intro _
    change vector I (⟨a,ha⟩+⟨b,hb⟩)∈A
    rw[map_add]
    exact A.add_mem (h₁ ha) (h₂ hb)
   | smul c a ha h₁=>
    intro _
    change vector I (c•(⟨a,ha⟩:I))∈A
    rw[map_smul,Algebra.smul_def]
    exact Ideal.mul_mem_left _ _ (h₁ ha)
 apply Ideal.span_le.mpr
 rintro _ ⟨x,rfl⟩
 exact Ideal.subset_span (Set.mem_range_self _)
theorem choose[Infinite E][IsNoetherianRing R][IsDomain R]
  (hL:∃x,L x≠0):
  ∃x:F,L x≠0∧ ∃N:ℕ,∀n≥N,∀y:R,L x*y∈imageIdeal L^(n+1) →
   y∈imageIdeal L^n:=by
 let I:=imageIdeal L
 letI:Algebra E (reesAlgebra I):=((algebraMap R (reesAlgebra I)).comp
   (algebraMap E R)).toAlgebra
 letI:IsScalarTower E R (reesAlgebra I):=IsScalarTower.of_algebraMap_eq fun _=>rfl
 let L':=((vector I).restrictScalars E).comp (toIdeal L)
 have hl:∃x,L' x≠0:=by
  obtain⟨x,hx⟩:=hL
  refine⟨x,fun h=>hx ?_⟩
  have hh:=congrArg (fun p:reesAlgebra I=>p.val.coeff 1) h
  change (Polynomial.monomial 1 (L x)).coeff 1=(0:Polynomial R).coeff 1 at hh
  simpa using hh
 obtain⟨x,hx,h⟩:=filter_nonzero L' (initial I) hl
 have hx':L x≠0:=by
  intro h'
  apply hx
  change vector I (toIdeal L x)=0
  rw[show toIdeal L x=0 from Subtype.ext h',map_zero]
 refine⟨x,hx',filtered_powers I hx' ?_⟩
 apply eventual (f:=toIdeal L x)
 rw[image_vector]
 exact h
end Rees
end Aster71
end
end
/- AsterSuperLift71 -/
section
/-! Eventual colon equality for a linear system modulo a prime. -/
set_option maxHeartbeats 850000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Finset
open scoped Classical Pointwise
variable{R:Type} [CommRing R]{I J A P:Ideal R}{g x:R}{m n:ℕ}
 {E:Type} [Field E][Algebra E R]{V:Submodule E R}
variable[IsNoetherianRing R]
theorem choose_colon[Infinite E](hP:P.IsPrime)
  (hV:∃x∈V,x∉P):
  ∃f∈V,f∉P∧ ∃N:ℕ,∀n≥N,
   (P⊔Ideal.span (V:Set R)^(n+1)).colon {f} =
   P⊔Ideal.span (V:Set R)^n:=by
 let _:=hP
 let π:=Ideal.Quotient.mk P
 let L:V →ₗ[E] R ⧸ P:=(Ideal.Quotient.mkₐ E P).toLinearMap.comp V.subtype
 have hz:∃x,L x≠0:=by
  obtain⟨x,hx,hx'⟩:=hV
  exact⟨⟨x,hx⟩,fun h=>hx' (Ideal.Quotient.eq_zero_iff_mem.mp h)⟩
 obtain⟨f,hf,N,hN⟩:=Rees.choose L hz
 have hc:Rees.imageIdeal L=(Ideal.span (V:Set R)).map π:=by
  rw[Rees.imageIdeal,Ideal.map_span]
  congr 1
  ext y
  exact⟨fun ⟨x,hx⟩=>⟨x,x.property,hx⟩,fun ⟨x,hx,he⟩=>⟨⟨x,hx⟩,he⟩⟩
 have he (n:ℕ):
   (Rees.imageIdeal L^n).comap π=P⊔Ideal.span (V:Set R)^n:=by
  rw[hc,←Ideal.map_pow,Ideal.comap_map_of_surjective' π Ideal.Quotient.mk_surjective,
   Ideal.mk_ker,sup_comm]
 refine⟨f,f.property,fun h=>hf (Ideal.Quotient.eq_zero_iff_mem.mpr h),N,fun n hn=> ?_⟩
 ext y
 rw[Submodule.mem_colon_singleton,smul_eq_mul,mul_comm,←he,←he,
  Ideal.mem_comap,map_mul,Ideal.mem_comap]
 constructor
 · exact hN n hn _
 intro h
 rw[pow_succ']
 exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_range_self f)) h
theorem choose_second[Infinite E](V:Submodule E R)(I:Ideal R):
  ∃g∈V,Filtered (Ideal.span (V:Set R)) I g:=by
 obtain⟨g,hg⟩:=choose_filter V.subtype I
 have he:Set.range V.subtype=(V:Set R):=by ext;simp
 rw[he] at hg
 exact⟨g,g.property,hg⟩
end Aster71
end
end
/- AsterFixed71 -/
section
/-! Finite avoidance for top dimensional components, with an application
to sections supported in a smaller fixed scheme. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise
variable{E σ τ J:Type} [Field E][Finite σ][Finite τ]
 {P I:Ideal (MvPolynomial σ E)}{g:MvPolynomial σ E}
 {T:Finset J}{u:J→σ→E}{w v:J→ℕ}
 {d l:ℕ}{c b:ℚ}{B:Embedding E σ τ}
variable{A C K W:Ideal (MvPolynomial σ E)}{f:MvPolynomial σ E}{m n r:ℕ}
 {V:Submodule E (MvPolynomial σ E)}
theorem top_primes(hI:dim I≤d)(hd:0<d):
  ∃S:Finset (Ideal (MvPolynomial σ E)),
   ∀P,P∈S↔I≤P∧P.IsPrime∧dim P=d:=by
 induction I using WellFounded.induction (wellFounded_gt (α:=Ideal (MvPolynomial σ E))) with
 | h I ih=>
  by_cases ht:I= ⊤
  · subst I
    exact⟨∅,fun P=>⟨fun h=>(notMem_empty _ h).elim,fun ⟨h,hp,_⟩=>
     (hp.ne_top (top_le_iff.mp h)).elim⟩⟩
  by_cases hp:I.IsPrime
  · refine⟨({I}:Finset _).filter (fun P=>dim P=d),fun P=> ?_⟩
    rw[mem_filter,mem_singleton]
    refine⟨fun ⟨e,h⟩=>⟨e.ge,e.symm ▸ hp,h⟩,fun ⟨hi,_,h⟩=>⟨?_,h⟩⟩
    apply le_antisymm _ hi
    intro x hx
    by_contra hn
    have h₁:=cut_drop hp hn
    have h₂:=natDegree_affineHilbertPolynomial_le_of_le
     (sup_le hi ((Ideal.span_singleton_le_iff_mem _).mpr hx))
    change dim P≤dim (I⊔Ideal.span {x}) at h₂
    omega
  obtain⟨x,h₁,h₂⟩:=divide_nonprime hp ht
  obtain⟨U,hu⟩:=ih _ h₁ ((natDegree_affineHilbertPolynomial_le_of_le h₁.le).trans hI)
  obtain⟨V,hv⟩:=ih _ h₂ ((natDegree_affineHilbertPolynomial_le_of_le h₂.le).trans hI)
  refine⟨U∪V,fun P=> ?_⟩
  rw[mem_union,hu,hv]
  refine⟨fun h=>h.elim (fun h=>⟨h₁.le.trans h.1,h.2⟩) (fun h=>⟨h₂.le.trans h.1,h.2⟩),
   fun ⟨hi,hp,he⟩=> ?_⟩
  by_cases hx:x∈P
  · exact Or.inl ⟨sup_le hi ((Ideal.span_singleton_le_iff_mem _).mpr hx),hp,he⟩
  exact Or.inr ⟨fun y hy=>
   (hp.mem_or_mem (hi (Submodule.mem_colon_singleton.mp hy))).resolve_right hx,hp,he⟩
theorem RateCap.fixed[Infinite E](h:RateCap B W T u w d b)(hb:0≤b)
  (hd:0<d)(hI:dim I≤d)(hi:I≤W)(hm:K*W≤I)
  (hk:∀P:Ideal (MvPolynomial σ E),I≤P→ P.IsPrime→dim P=d→ ¬ K≤P):
  Cap (load I T u w) d (b*coeff B W d):=by
 obtain⟨S,hs⟩:=top_primes hI hd
 let L:=(K.restrictScalars E).subtype
 have he:Ideal.span (Set.range L)=K:=by
  have hr:Set.range L=(K:Set (MvPolynomial σ E)):=by
   ext x
   exact⟨fun ⟨y,h⟩=>h ▸ y.property,fun h=>⟨⟨x,h⟩,rfl⟩⟩
  rw[hr,Ideal.span_eq]
 obtain⟨x,hx⟩:=exists_section L S (by
  rw[he]
  intro P hp
  obtain⟨hi,hp,hd⟩:=(hs _).mp hp
  exact hk _ hi hp hd)
 have h₁:RateCap B (I⊔Ideal.span {L x}) T u w d 0:=by
  intro P hp hv he
  exact(hx P ((hs P).mpr ⟨le_sup_left.trans hp,hv,he⟩)
   (hp (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))).elim
 have h₂:W≤I.colon {L x}:=by
  intro y hy
  apply Submodule.mem_colon_singleton.mpr
  rw[smul_eq_mul,mul_comm]
  exact hm (Ideal.mul_mem_mul x.property hy)
 have hW:=(natDegree_affineHilbertPolynomial_le_of_le hi).trans hI
 refine Cap.plus (load_subadd (L x))
  (h₁.all le_rfl hd ((natDegree_affineHilbertPolynomial_le_of_le le_sup_left).trans hI))
  (h.bound hb hd h₂ ((natDegree_affineHilbertPolynomial_le_of_le h₂).trans hW) le_rfl) ?_
 rw[zero_mul,zero_add]
 exact mul_le_mul_of_nonneg_left (coeff_mono h₂ hW) hb
end Aster71
end
end
/- AsterStable71 -/
section
/-! An eventual colon has no remaining zero divisor at the chosen section. -/
set_option maxHeartbeats 850000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Finset
open scoped Classical Pointwise
variable{R:Type} [CommRing R]{I J A P:Ideal R}{g x:R}{m n:ℕ}
 {E:Type} [Field E][Algebra E R]{V:Submodule E R}
variable[IsNoetherianRing R]
theorem Filtered.stable(h:Filtered A I g)(h₀:g∈A)(r:ℕ):
  ∃m≥r,((I.colon {g^m}).colon {g})=I.colon {g^m} ∧
   (I.colon {g^m})*(I⊔A^m)≤I∧(I⊔Ideal.span {g^m})≤I⊔A^m:=by
 let series:ℕ →o Ideal R:={
  toFun:=fun n=>I.colon {g^n}
  monotone':=by
   intro m n h x hx
   have hm:=Submodule.mem_colon_singleton.mp hx
   apply Submodule.mem_colon_singleton.mpr
   obtain⟨t,rfl⟩:=Nat.exists_eq_add_of_le h
   rw[smul_eq_mul,pow_add,←mul_assoc]
   exact Ideal.mul_mem_right _ _ hm }
 obtain⟨n,hn⟩:=monotone_stabilizes_iff_noetherian.mpr inferInstance series
 obtain⟨k,hk⟩:=h.tower
 let m:=r+n+k
 refine⟨m,by unfold m;omega,?_,?_,
  sup_le_sup_left ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.pow_mem_pow h₀ _)) _⟩
 · refine le_antisymm ?_ Ideal.le_colon
   have he:=(hn m (by unfold m;omega)).symm.trans (hn (m+1) (by unfold m;omega))
   change I.colon {g^m}=I.colon {g^(m+1)} at he
   refine le_trans ?_ he.ge
   intro x hx
   apply Submodule.mem_colon_singleton.mpr
   rw[smul_eq_mul,pow_succ',←mul_assoc]
   exact Submodule.mem_colon_singleton.mp (Submodule.mem_colon_singleton.mp hx)
 rw[Ideal.mul_le]
 intro x hx y hy
 obtain⟨a,ha,b,hb,rfl⟩:=Submodule.mem_sup.mp hy
 rw[mul_add]
 refine I.add_mem (Ideal.mul_mem_left _ _ ha) (hk m _
  (Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right (by unfold m;omega) hb)) ?_)
 rw[←mul_assoc,mul_comm (g^m)]
 exact Ideal.mul_mem_right _ _ (Submodule.mem_colon_singleton.mp hx)
end Aster71
end
end
/- AsterMoving71 -/
section
/-! A simultaneous pair of sections. The first computes the slope
of the powers of the base ideal and the second separates the moving part. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise
variable{E σ τ J:Type} [Field E][Finite σ][Finite τ]
 {P I:Ideal (MvPolynomial σ E)}{g:MvPolynomial σ E}
 {T:Finset J}{u:J→σ→E}{w v:J→ℕ}
 {d l:ℕ}{c b:ℚ}{B:Embedding E σ τ}
variable{A C K W:Ideal (MvPolynomial σ E)}{f:MvPolynomial σ E}{m n r:ℕ}
 {V:Submodule E (MvPolynomial σ E)}
def generated(V:Submodule E (MvPolynomial σ E)):=Ideal.span (V:Set (MvPolynomial σ E))
structure Moving(P:Ideal (MvPolynomial σ E)) (V:Submodule E (MvPolynomial σ E))
  (d:ℕ) where
 f:MvPolynomial σ E
 g:MvPolynomial σ E
 m:ℕ
 f_mem:f∈V
 g_mem:g∈V
 proper:f∉P
 dim_le:dim (P⊔Ideal.span {f})≤d
 colon:∀n≥m,(P⊔generated V^(n+1)).colon {f}=P⊔generated V^n
 stable:(((P⊔Ideal.span {f}).colon {g^m}).colon {g}) =
  (P⊔Ideal.span {f}).colon {g^m}
 annihilates:((P⊔Ideal.span {f}).colon {g^m}) *
  ((P⊔Ideal.span {f})⊔generated V^m)≤P⊔Ideal.span {f}
 order:((P⊔Ideal.span {f})⊔Ideal.span {g^m})≤((P⊔Ideal.span {f})⊔generated V^m)
namespace Moving
theorem exists_pair[Infinite E](hp:P.IsPrime)(hd:dim P=d+1)
  (hV:∃x∈V,x∉P):Nonempty (Moving P V d):=by
 obtain⟨f,hf,hf',N,hN⟩:=choose_colon hp hV
 obtain⟨g,hg,hh⟩:=choose_second V (P⊔Ideal.span {f})
 obtain⟨m,hm,ha,hb,hc⟩:=hh.stable (Ideal.subset_span hg) N
 exact⟨⟨f,g,m,hf,hg,hf',(cut_drop hp hf').trans_eq (by rw[hd,Nat.add_sub_cancel]),
  fun _ hn=>hN _ (hm.trans hn),ha,hb,hc⟩⟩
variable(p:Moving P V d)
def first:=P⊔Ideal.span {p.f}
def moving:=p.first.colon {p.g^p.m}
def fixed:=p.first⊔generated V^p.m
def support:=p.first⊔Ideal.span {p.g^p.m}
theorem dim_first:dim p.first≤d:=p.dim_le
theorem dim_moving:dim p.moving≤d:=
 (natDegree_affineHilbertPolynomial_le_of_le (show p.first≤p.moving from Ideal.le_colon)).trans
  p.dim_first
theorem dim_support:dim p.support≤d:=
 (natDegree_affineHilbertPolynomial_le_of_le le_sup_left).trans p.dim_first
theorem dim_fixed:dim p.fixed≤d:=
 (natDegree_affineHilbertPolynomial_le_of_le le_sup_left).trans p.dim_first
theorem total:coeff B p.fixed d+coeff B p.moving d≤coeff B p.first d:=
 (add_le_add_left (coeff_mono p.order p.dim_support) _).trans
  (coeff_step p.dim_first (p.g^p.m))
theorem avoids(B:Embedding E σ τ)
  (hi:p.moving≤I)(hp:I.IsPrime)(hd:dim I=d):p.g∉I:=by
 intro hg
 have hh:=coeff_step (B:=B) p.dim_moving p.g
 have he:p.moving.colon {p.g}=p.moving:=p.stable
 rw[he] at hh
 have h₁:=coeff_mono (B:=B) (sup_le hi ((Ideal.span_singleton_le_iff_mem _).mpr hg))
  ((natDegree_affineHilbertPolynomial_le_of_le le_sup_left).trans p.dim_moving)
 have h₂:=coeff_pos (B:=B) hp.ne_top hd
 linarith only[hh,h₁,h₂]
theorem growth(B:Embedding E σ τ)(hp:P.IsPrime)(hd:dim P=d+1)(j:ℕ):
  j*coeff B p.fixed d≤coeff B (P⊔generated V^(p.m+1+j)) d:=by
 have hdim (i:ℕ):dim (P⊔generated V^(i+1))≤d:=by
  have hle:P⊔Ideal.span {p.f^(i+1)}≤P⊔generated V^(i+1):=sup_le_sup_left
   ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.pow_mem_pow (Ideal.subset_span p.f_mem) _)) _
  have hne:p.f^(i+1)∉P:=fun h=>p.proper (hp.mem_of_pow_mem _ h)
  exact(natDegree_affineHilbertPolynomial_le_of_le hle).trans
   ((cut_drop hp hne).trans_eq (by rw[hd,Nat.add_sub_cancel]))
 induction j with
 | zero=>
  rw[Nat.cast_zero,zero_mul,Nat.add_zero]
  exact coeff_nonneg (hdim p.m)
 | succ j ih=>
  let k:=p.m+1+j
  have h:=coeff_step (B:=B) (hdim k) p.f
  rw[p.colon k (by unfold k;omega)] at h
  have hle:P⊔generated V^(k+1)⊔Ideal.span {p.f}≤p.fixed:=
   sup_le (sup_le (le_sup_left.trans le_sup_left)
    ((Ideal.pow_le_pow_right (by unfold k;omega)).trans le_sup_right))
    (le_sup_right.trans le_sup_left)
  have h₁:=coeff_mono (B:=B) hle
   ((natDegree_affineHilbertPolynomial_le_of_le le_sup_left).trans (hdim k))
  rw[Nat.cast_succ,add_mul,one_mul,add_comm]
  exact(add_le_add h₁ ih).trans h
end Moving
end Aster71
end
end
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
section
set_option autoImplicit false
set_option linter.unusedSectionVars false
/- AsterLoss71 -/
section
/-! Rank losses in the two-cap filtration for principal and higher
powers of linear systems on a fixed affine hypersurface. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Filter Module Koala73.Geometry Koala73.Loom
open scoped Classical Pointwise
variable{E σ:Type} [Field E][Fintype σ]{P I:Ideal (MvPolynomial σ E)}
 {a b c d e n m l:ℕ}{F G H:MvPolynomial σ E}
 {u v:MvPolynomial σ E ⧸ P}
 {V:Submodule E (MvPolynomial σ E)}
 {U D:Submodule E (MvPolynomial σ E ⧸ P)}
namespace Box
variable(B:Box σ)
def vacant(hi:P≤I)(a b:ℕ):=
 B.view P a b⊓LinearMap.ker (Ideal.Quotient.factorₐ E hi).toLinearMap
instance vacant_finite (hi:P≤I):
  FiniteDimensional E (B.vacant hi a b):=
 Submodule.finiteDimensional_of_le (show B.vacant hi a b≤B.view P a b from inf_le_left)
theorem size_mono(P:Ideal (MvPolynomial σ E))(ha:a≤c)(hb:b≤d):
  B.size P a b≤B.size P c d:=Submodule.finrank_mono (B.view_mono ha hb)
theorem vacancy(hi:P≤I)(a b:ℕ):
  B.size I a b+finrank E (B.vacant hi a b)=B.size P a b:=by
 let L:=(Ideal.Quotient.factorₐ E hi).toLinearMap
 have hh:(B.view P a b).map L=B.view I a b:=by
  rw[view,view,←Submodule.map_comp]
  rfl
 have h:=filtered_rank L (B.view P a b)
 rw[hh] at h
 exact h
theorem size_principal_cut(hp:P.IsPrime)(hf:F∉P)
  (h:F∈B.frame E c d)(a b:ℕ):
  B.size (P⊔Ideal.span {F}) a b+B.size P a b≤B.size P (a+c) (b+d):=by
 let _:=hp
 let y:=Ideal.Quotient.mk P F
 have hy:y≠0:=fun he=>hf (Ideal.Quotient.eq_zero_iff_mem.mp he)
 let hi:P≤P⊔Ideal.span {F}:=le_sup_left
 let f:=LinearMap.mul E _ y
 have h₀:(B.view P a b).map f≤B.vacant hi (a+c) (b+d):=by
  rintro _ ⟨v,hv,rfl⟩
  obtain⟨G,hG,rfl⟩:=B.mem_view.mp hv
  change y*Ideal.Quotient.mk P G∈_
  rw[mul_comm]
  refine⟨B.view_mul (B.mem_view.mpr ⟨G,hG,rfl⟩) (B.mem_view.mpr ⟨F,h,rfl⟩),?_⟩
  change Ideal.Quotient.factorₐ E hi (Ideal.Quotient.mk P G*y)=0
  rw[map_mul]
  change _*Ideal.Quotient.mk _ F=_
  rw[Ideal.Quotient.eq_zero_iff_mem.mpr
   (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)),mul_zero]
 have hi':Function.Injective f:=fun _ _ h=>mul_left_cancel₀ hy h
 have h₁:=Submodule.finrank_mono h₀
 rw[(Submodule.equivMapOfInjective f hi' _).finrank_eq.symm] at h₁
 exact(Nat.add_le_add (B.size_mono _ (Nat.le_add_right a c) (Nat.le_add_right b d)) h₁).trans_eq
  (B.vacancy hi _ _)
theorem power_representative(P:Ideal (MvPolynomial σ E))
  (h:V≤B.frame E c d)(n:ℕ):
  ∀u∈((V.map (Ideal.Quotient.mkₐ E P).toLinearMap)^n:
    Submodule E (MvPolynomial σ E ⧸ P)),
   ∃F∈B.frame E (n*c) (n*d),F∈generated V^n∧Ideal.Quotient.mk P F=u:=by
 induction n with
 | zero=>
  intro u hu
  rw[pow_zero] at hu
  obtain⟨t,rfl⟩:=Submodule.mem_one.mp hu
  refine⟨C t,B.mem_frame.mpr ⟨(WeightCap.const _).mono (by omega),
   (WeightCap.const _).mono (by omega)⟩,?_,(Ideal.Quotient.mkₐ E P).commutes _⟩
  rw[pow_zero,Ideal.one_eq_top];trivial
 | succ n ih=>
  intro u hu
  rw[pow_succ] at hu
  refine Submodule.mul_induction_on hu (fun x hx y hy=> ?_) (fun x y hx hy=> ?_)
  · obtain⟨F,hF,hF',rfl⟩:=ih x hx
    obtain⟨G,hG,rfl⟩:=hy
    rw[Nat.succ_mul,Nat.succ_mul,pow_succ]
    exact⟨_,B.frame_mul hF (h hG),Ideal.mul_mem_mul hF' (Ideal.subset_span hG),map_mul _ _ _⟩
  · obtain⟨F,hF,hF',rfl⟩:=hx
    obtain⟨G,hG,hG',rfl⟩:=hy
    exact⟨F+G,add_mem hF hG,add_mem hF' hG',map_add _ _ _⟩
end Box
end Aster71
end
end
/- AsterStem71 -/
section
/-! Lowest terms in graded lexicographic order, with the fourth variable
last. They compute the local order and multiply without cancellation. -/
set_option maxHeartbeats 850000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset
open scoped Classical Pointwise
variable{E:Type} [Field E]
 {f g p q H:MvPolynomial (Fin 4) E}
 {x:Fin 4→E}{m n:ℕ}
 {a b c:Fin 4 →₀ ℕ}{t:E}
structure Stem(f:MvPolynomial (Fin 4) E) (a:Fin 4 →₀ ℕ):Prop where
 nonzero:f.coeff a≠0
 least:∀b,f.coeff b≠0→toDegLex a≤toDegLex b
namespace Stem
theorem of_ne(hf:f≠0):∃a,Stem f a:=by
 obtain⟨a,ha,h⟩:=exists_min_image f.support toDegLex (support_nonempty.mpr hf)
 exact⟨a,mem_support_iff.mp ha,fun b hb=>h b (mem_support_iff.mpr hb)⟩
theorem ne(hf:Stem f a):f≠0:=fun h=>hf.nonzero (by rw[h,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply])
theorem unique(hf:Stem f a)(hg:Stem f b):a=b:=
 toDegLex.injective (le_antisymm (hf.least b hg.nonzero) (hg.least a hf.nonzero))
theorem lower(hf:Stem f a)(h:toDegLex b<toDegLex a):f.coeff b=0:=by
 by_contra hh
 exact h.not_ge (hf.least _ hh)
theorem add(hf:Stem f a)(hg:Stem g b)(h:toDegLex a<toDegLex b):Stem (f+g) a:=by
 refine⟨by rw[AddMonoidAlgebra.coeff_add,Finsupp.add_apply,hg.lower h,add_zero];exact hf.nonzero,fun i hi=> ?_⟩
 by_contra! h'
 exact hi (by rw[AddMonoidAlgebra.coeff_add,Finsupp.add_apply,hf.lower h',hg.lower (h'.trans h),add_zero])
theorem sub(hf:Stem f a)(hg:Stem g b)(h:toDegLex a<toDegLex b):Stem (f-g) a:=by
 refine⟨by rw[coeff_sub,hg.lower h,sub_zero];exact hf.nonzero,fun i hi=> ?_⟩
 by_contra! h'
 exact hi (by rw[coeff_sub,hf.lower h',hg.lower (h'.trans h),sub_zero])
theorem mono(a:Fin 4 →₀ ℕ)(ht:t≠0):Stem (monomial a t) a:=by
 refine⟨by simpa using ht,fun i hi=> ?_⟩
 by_contra! h
 exact hi (by rw[coeff_monomial,ite_eq_right (fun e=>h.ne (congrArg _ e.symm))])
theorem mul_val(hf:Stem f a)(hg:Stem g b):
  (f*g).coeff (a+b)=f.coeff a*g.coeff b:=by
 rw[MvPolynomial.coeff_mul,sum_eq_single_of_mem (a,b) (mem_antidiagonal.mpr rfl)]
 intro i hi hi'
 have he:=mem_antidiagonal.mp hi
 by_contra hn
 have h₁:=hf.least _ (left_ne_zero_of_mul hn)
 have h₂:=hg.least _ (right_ne_zero_of_mul hn)
 have h₃:toDegLex i.1+toDegLex i.2=toDegLex a+toDegLex b:=
  congrArg toDegLex he
 have h₄:i.1=a:=by
  by_contra h
  have h₅:toDegLex a<toDegLex i.1:=
   lt_of_le_of_ne h₁ (fun e=>h (toDegLex.injective e.symm))
  exact(add_lt_add_of_lt_of_le h₅ h₂).ne h₃.symm
 exact hi' (Prod.ext h₄ (add_left_cancel (h₄ ▸ he)))
theorem mul(hf:Stem f a)(hg:Stem g b):Stem (f*g) (a+b):=by
 refine⟨by rw[hf.mul_val hg];exact mul_ne_zero hf.nonzero hg.nonzero,fun i hi=> ?_⟩
 rw[MvPolynomial.coeff_mul] at hi
 obtain⟨⟨r,s⟩,hrs,hn⟩:=exists_ne_zero_of_sum_ne_zero hi
 have he:r+s=i:=mem_antidiagonal.mp hrs
 rw[←he,toDegLex_add,toDegLex_add]
 exact add_le_add (hf.least r (left_ne_zero_of_mul hn))
  (hg.least s (right_ne_zero_of_mul hn))
theorem improve(hf:Stem f a)(hg:Stem g a)
  (h:Stem (f-C (f.coeff a/g.coeff a)*g) b):
  toDegLex a<toDegLex b:=by
 by_contra! hh
 apply h.nonzero
 rw[coeff_sub,coeff_C_mul]
 rcases hh.eq_or_lt with e|e
 · cases toDegLex.injective e
   rw[div_mul_cancel₀ _ hg.nonzero,sub_self]
 rw[hf.lower e,hg.lower e,mul_zero,sub_zero]
end Stem
end Aster71
end
end
/- AsterTruncation71 -/
section
/-! A finite order detects every nonzero germ, by an Artin-Rees
argument inside the polynomial ring. Consequently each germ has a
representative of maximal possible lowest term. -/
set_option maxHeartbeats 850000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry
open scoped Classical Pointwise
variable{E:Type} [Field E]
 {P I J:Ideal (MvPolynomial (Fin 4) E)}
 {f g p q H:MvPolynomial (Fin 4) E}
 {x:Fin 4→E}{m n:ℕ}
 {a b c:Fin 4 →₀ ℕ}{t:E}
theorem thick_detect(hP:P.IsPrime)(hx:P≤thick x 1)(hf:f∉P):
  ∃n,f∉P⊔thick x n:=by
 let A:=thick x 1
 obtain⟨k,hk⟩:=artin A (P⊔Ideal.span {f}) 1
 rw[pow_one,Ideal.mul_sup,Ideal.mul_comm A (Ideal.span {f})] at hk
 refine⟨k,fun h=> ?_⟩
 rw[thick_eq_pow] at h
 obtain⟨u,hu,v,hv,he⟩:=Submodule.mem_sup.mp h
 have hv':v∈P⊔Ideal.span {f}:=by
  rw[eq_sub_of_add_eq' he]
  exact Ideal.sub_mem _ (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
   (Ideal.mem_sup_left hu)
 obtain⟨r,hr,s,hs,he'⟩:=Submodule.mem_sup.mp (hk ⟨hv,hv'⟩)
 obtain⟨c,hc,rfl⟩:=Ideal.mem_span_singleton_mul.mp hs
 have ht:f*(1-c)∈P:=by
  have he'':u+r+f*c=f:=by rw[add_assoc,he',he]
  rw[mul_sub,mul_one,←eq_sub_of_add_eq he'']
  exact P.add_mem hu (Ideal.mul_le_right hr)
 have hc':1-c∈thick x 1:=hx ((hP.mem_or_mem ht).resolve_left hf)
 have h':=Ideal.add_mem _ hc' hc
 rw[sub_add_cancel,thick_one,map_one] at h'
 exact one_ne_zero h'
theorem Stem.thick(h:Stem (around x f) a):f∈Koala73.Geometry.thick x a.degree:=by
 apply in_thick.mpr
 intro b hb
 apply h.lower
 exact Finsupp.DegLex.lt_iff.mpr (Or.inl hb)
theorem around_ne(x:Fin 4→E)(hf:f≠0):around x f≠0:=by
 intro h
 have he:=congrArg (around (-x)) h
 have he':around (-x) (around x f)=f:=by simpa using around_around (-x) f
 exact hf (by rwa[he',map_zero] at he)
theorem best_stem(hP:P.IsPrime)(hx:P≤thick x 1)(hf:f∉P):
  ∃p a,f-p∈P∧Stem (around x p) a ∧
   ∀q b,f-q∈P→ Stem (around x q) b→toDegLex b≤toDegLex a:=by
 obtain⟨n,hn⟩:=thick_detect hP hx hf
 let S:=(Finsupp.finite_of_degree_lt (σ:=Fin 4) n).toFinset.filter
  (fun a=> ∃p,f-p∈P∧Stem (around x p) a)
 have hm (q:MvPolynomial (Fin 4) E) (b:Fin 4 →₀ ℕ) (h:f-q∈P)
   (h':Stem (around x q) b):b∈S:=by
  refine mem_filter.mpr ⟨Set.Finite.mem_toFinset _ |>.mpr ?_,q,h,h'⟩
  change b.degree<n
  by_contra! hh
  exact hn (Submodule.mem_sup.mpr ⟨_,h,_,thick_anti _ hh h'.thick,sub_add_cancel _ _⟩)
 have hne:f≠0:=fun h=>hf (by rw[h];exact Ideal.zero_mem _)
 obtain⟨b,hb⟩:=Stem.of_ne (around_ne x hne)
 obtain⟨a,ha,he⟩:=exists_max_image S toDegLex
  ⟨b,hm _ _ (by rw[sub_self];exact Ideal.zero_mem _) hb⟩
 obtain⟨p,hp,hp'⟩:=(mem_filter.mp ha).2
 exact⟨p,a,hp,hp',fun q b h h'=>he _ (hm _ _ h h')⟩
end Aster71
end
end
/- AsterMarked71 -/
section
/-! On a smooth hypersurface chart the first possible fourth exponent
always vanishes. The local leading exponents therefore live in dimension three. -/
set_option maxHeartbeats 850000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry
open scoped Classical Pointwise
variable{E:Type} [Field E]
 {P I J:Ideal (MvPolynomial (Fin 4) E)}
 {f g p q H:MvPolynomial (Fin 4) E}
 {x:Fin 4→E}{m n:ℕ}
 {a b c:Fin 4 →₀ ℕ}{t:E}
def origin3:Fin 4 →₀ ℕ:=Finsupp.single 3 1
structure Marked(P:Ideal (MvPolynomial (Fin 4) E)) (x:Fin 4→E):Prop where
 prime:P.IsPrime
 incident:P≤thick x 1
 equation:∃H,P=Ideal.span {H}∧Stem (around x H) origin3
theorem around_const(x:Fin 4→E)(p:MvPolynomial (Fin 4) E):
  (around x p).coeff 0=eval x p:=by
 have he:(aeval (0:Fin 4→E)).comp (around x)=aeval x:=by ext i;simp[around]
 rw[←constantCoeff_eq,←eval_zero,←aeval_eq_eval,←aeval_eq_eval]
 exact DFunLike.congr_fun he p
theorem marked(hp:Prime H)(hx:eval x H=0)(hd:eval x (pderiv 3 H)≠0):
  Marked (Ideal.span {H}) x:=by
 have hm:H∈thick x 1:=by rw[thick_one,aeval_eq_eval];exact hx
 refine⟨Ideal.isPrime_span_singleton_of_prime hp,(Ideal.span_singleton_le_iff_mem _).mpr hm,
  H,rfl,⟨?_,?_⟩⟩
 · rw[←around_const,←partial_around,coeff_pderiv] at hd
   simpa[origin3] using hd
 intro b hb
 have h:b≠0:=fun h=>hb (by rw[h,around_const,hx])
 obtain⟨i,hi⟩:=Finsupp.support_nonempty_iff.mpr h
 have hle:Finsupp.single i 1≤b:=
  Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
 exact(Finsupp.DegLex.single_antitone (show i≤3 by omega)).trans
  (MonomialOrder.degLex.toSyn_monotone hle)
theorem Marked.inside(h:Marked P x)(hp:p∈P)(hs:Stem (around x p) a):
  a 3≠0:=by
 obtain⟨H,he,hH⟩:=h.equation
 rw[he] at hp
 obtain⟨q,rfl⟩:=Ideal.mem_span_singleton.mp hp
 rw[map_mul] at hs
 obtain⟨b,hb⟩:=Stem.of_ne (right_ne_zero_of_mul hs.ne)
 rw[hs.unique (hH.mul hb)]
 simp[origin3]
theorem Marked.normal(h:Marked P x)(hf:f∉P):
  ∃p a,f-p∈P∧Stem (around x p) a∧a 3=0:=by
 obtain⟨p,a,hp,ha,hbest⟩:=best_stem h.prime h.incident hf
 refine⟨p,a,hp,ha,?_⟩
 by_contra hne
 obtain⟨H,he,hH⟩:=h.equation
 have he':origin3≤a:=Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero hne)
 let v:=monomial (a-origin3) (1:E)
 let q:=H*around (-x) v
 have hq:q∈P:=by
  rw[he]
  exact Ideal.mem_span_singleton.mpr (dvd_mul_right ..)
 have hq':Stem (around x q) a:=by
  rw[show q=H*around (-x) v from rfl,map_mul,around_around]
  have hb:=hH.mul (Stem.mono (a-origin3) (one_ne_zero (α:=E)))
  rwa[add_tsub_cancel_of_le he'] at hb
 let c:=(around x p).coeff a/(around x q).coeff a
 have hr:f-(p-C c*q)∈P:=by
  rw[sub_sub_eq_add_sub,add_sub_right_comm]
  exact P.add_mem hp (Ideal.mul_mem_left _ _ hq)
 have hr':p-C c*q≠0:=fun h=>hf (by rwa[h,sub_zero] at hr)
 obtain⟨b,hb⟩:=Stem.of_ne (around_ne x hr')
 have hle:=hbest _ _ hr hb
 rw[map_sub,map_mul] at hb
 have hc:around x (C c)=C c:=by simp[around]
 rw[hc] at hb
 exact(ha.improve hq' hb).not_ge hle
end Aster71
end
end
/- AsterLeaf71 -/
section
/-! Local exponents of elements of the coordinate ring. They add under
multiplication, and a scalar row operation eliminates a repeated exponent. -/
set_option maxHeartbeats 850000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry
open scoped Classical Pointwise
variable{E:Type} [Field E]
 {P I J:Ideal (MvPolynomial (Fin 4) E)}
 {f g p q H:MvPolynomial (Fin 4) E}
 {x:Fin 4→E}{m n:ℕ}
 {a b c:Fin 4 →₀ ℕ}{t:E}
variable{u v:MvPolynomial (Fin 4) E ⧸ P}
 {U V:Submodule E (MvPolynomial (Fin 4) E ⧸ P)}
def Leaf(P:Ideal (MvPolynomial (Fin 4) E))(x:Fin 4→E)
  (u:MvPolynomial (Fin 4) E ⧸ P)(a:Fin 4 →₀ ℕ):Prop:=
 a 3=0∧ ∃p,Ideal.Quotient.mk P p=u∧Stem (around x p) a
theorem Marked.leaf(h:Marked P x)(hu:u≠0):∃a,Leaf P x u a:=by
 obtain⟨f,rfl⟩:=Ideal.Quotient.mk_surjective u
 obtain⟨p,a,hp,ha,h0⟩:=h.normal (fun hf=>hu (Ideal.Quotient.eq_zero_iff_mem.mpr hf))
 exact⟨a,h0,p,(Ideal.Quotient.eq.mpr hp).symm,ha⟩
namespace Leaf
theorem ne(hl:Leaf P x u a)(h:Marked P x):u≠0:=by
 obtain⟨h₀,p,hp,ha⟩:=hl
 intro hu
 exact h.inside (Ideal.Quotient.eq_zero_iff_mem.mp (hp.trans hu)) ha h₀
theorem bound(hl:Leaf P x u a)(h:Marked P x)
  (hg:Ideal.Quotient.mk P g=u)(hb:Stem (around x g) b):
  toDegLex b≤toDegLex a:=by
 obtain⟨h₀,p,hp,ha⟩:=hl
 by_contra! he
 have ht:=Ideal.Quotient.eq.mp (hp.trans hg.symm)
 apply h.inside ht _ h₀
 rw[map_sub]
 exact ha.sub hb he
theorem unique(hl:Leaf P x u a)(hk:Leaf P x u b)(h:Marked P x):a=b:=by
 obtain⟨p,hp,hp'⟩:=hl.2
 obtain⟨q,hq,hq'⟩:=hk.2
 exact toDegLex.injective (le_antisymm (hk.bound h hp hp') (hl.bound h hq hq'))
theorem mul(hl:Leaf P x u a)(hk:Leaf P x v b):
  Leaf P x (u*v) (a+b):=by
 obtain⟨he,p,rfl,hp⟩:=hl
 obtain⟨he',q,rfl,hq⟩:=hk
 refine⟨by rw[Finsupp.add_apply,he,he',zero_add],p*q,map_mul _ _ _,?_⟩
 rw[map_mul]
 exact hp.mul hq
theorem mono(x:Fin 4→E)(ha:a 3=0):
  Leaf P x (Ideal.Quotient.mk P (around (-x) (monomial a 1))) a:=
 ⟨ha,_,rfl,by rw[around_around];exact Stem.mono a one_ne_zero⟩
theorem one(x:Fin 4→E):Leaf P x 1 0:=by
 refine⟨rfl,1,map_one _,?_⟩
 rw[map_one]
 simpa using (Stem.mono (0:Fin 4 →₀ ℕ) (one_ne_zero (α:=E)))
theorem power(hl:Leaf P x u a)(n:ℕ):Leaf P x (u^n) (n•a):=by
 induction n with
 | zero=>rw[pow_zero,zero_smul];exact one _
 | succ n ih=>rw[pow_succ,add_smul,one_smul];exact ih.mul hl
theorem improve(hl:Leaf P x u a)(hk:Leaf P x v a)(h:Marked P x)
  (hne:∀t:E,u-t•v≠0):
  ∃t:E,∃b,Leaf P x (u-t•v) b∧toDegLex a<toDegLex b:=by
 obtain⟨p,rfl,hp⟩:=hl.2
 obtain⟨q,rfl,hq⟩:=hk.2
 let t:=(around x p).coeff a/(around x q).coeff a
 obtain⟨b,hb⟩:=h.leaf (hne t)
 have he:Ideal.Quotient.mk P (p-C t*q) =
   Ideal.Quotient.mk P p-t•Ideal.Quotient.mk P q:=by
  change Ideal.Quotient.mk P (p-(algebraMap E _ t)*q)=_
  rw[←Algebra.smul_def,map_sub]
  exact congrArg (_ - ·) (map_smul (Ideal.Quotient.mkₐ E P) t q)
 have hq':p-C t*q≠0:=fun h'=>hne t (he.symm.trans (by rw[h',map_zero]))
 obtain⟨c,hc⟩:=Stem.of_ne (around_ne x hq')
 have hle:=hb.bound h he hc
 rw[map_sub,map_mul,show around x (C t)=C t by simp[around]] at hc
 exact⟨t,b,hb,(hp.improve hq hc).trans_le hle⟩
end Leaf
end Aster71
end
end
/- AsterFoot71 -/
section
/-! Counting local exponents equals linear dimension. This uses one
pivot at a time and only finite subsets of attainable exponents. -/
set_option maxHeartbeats 850000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry
open scoped Classical Pointwise
variable{E:Type} [Field E]
 {P I J:Ideal (MvPolynomial (Fin 4) E)}
 {f g p q H:MvPolynomial (Fin 4) E}
 {x:Fin 4→E}{m n:ℕ}
 {a b c:Fin 4 →₀ ℕ}{t:E}
variable{u v:MvPolynomial (Fin 4) E ⧸ P}
 {U V:Submodule E (MvPolynomial (Fin 4) E ⧸ P)}
theorem Marked.independent(h:Marked P x){ι:Type} [Fintype ι]
  {a:ι→Fin 4 →₀ ℕ}{v:ι→MvPolynomial (Fin 4) E ⧸ P}
  (ha:Function.Injective a)(hv:∀i,Leaf P x (v i) (a i)):
  LinearIndependent E v:=by
 choose p hp hs using fun i=>(hv i).2
 rw[Fintype.linearIndependent_iff]
 intro c hc i
 by_contra hn
 let S:=univ.filter (fun i=>c i≠0)
 obtain⟨j,hj,hmin⟩:=exists_min_image S (fun i=>toDegLex (a i))
  ⟨i,mem_filter.mpr ⟨mem_univ _,hn⟩⟩
 let F:= ∑i,c i•p i
 have hm:F∈P:=by
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change Ideal.Quotient.mkₐ E P (∑i,c i•p i)=0
  have hp' (i:ι):Ideal.Quotient.mkₐ E P (p i)=v i:=hp i
  simp only[map_sum,map_smul,hp',hc]
 have he (b:Fin 4 →₀ ℕ):
   (around x F).coeff b= ∑i,c i*(around x (p i)).coeff b:=by
  simp only[F,map_sum,map_smul,coeff_sum,coeff_smul,smul_eq_mul]
 apply h.inside hm _ (hv j).1
 constructor
 · rw[he,sum_eq_single_of_mem j (mem_univ _)]
   · exact mul_ne_zero (mem_filter.mp hj).2 (hs j).nonzero
   intro k _ hk
   by_cases hz:c k=0
   · rw[hz,zero_mul]
   have hl:=hmin k (mem_filter.mpr ⟨mem_univ _,hz⟩)
   have hlt:=lt_of_le_of_ne hl (fun e=>hk (ha (toDegLex.injective e.symm)))
   rw[(hs k).lower hlt,mul_zero]
 intro b hb
 rw[he] at hb
 obtain⟨k,_,hk⟩:=exists_ne_zero_of_sum_ne_zero hb
 exact(hmin k (mem_filter.mpr ⟨mem_univ _,left_ne_zero_of_mul hk⟩)).trans
  ((hs k).least b (right_ne_zero_of_mul hk))
def Foot(x:Fin 4→E)(U:Submodule E (MvPolynomial (Fin 4) E ⧸ P))
  (S:Finset (Fin 4 →₀ ℕ)):Prop:=
 ∀a∈S,∃u∈U,Leaf P x u a
variable{S:Finset (Fin 4 →₀ ℕ)}
theorem Foot.last(hS:Foot x U S)(ha:a∈S):a 3=0:=by
 obtain⟨u,_,h⟩:=hS _ ha
 exact h.1
theorem Foot.upper[FiniteDimensional E U](hS:Foot x U S)(h:Marked P x):
  S.card≤Module.finrank E U:=by
 choose v hv hl using fun a:S=>hS a.val a.property
 have hi:=h.independent Subtype.val_injective hl
 have hu:Submodule.span E (Set.range v)≤U:=
  Submodule.span_le.mpr (by rintro _ ⟨a,rfl⟩;exact hv a)
 have h₀:=(Submodule.finrank_mono hu)
 rw[finrank_span_eq_card hi,Fintype.card_coe] at h₀
 exact h₀
theorem Foot.extend[FiniteDimensional E U](hS:Foot x U S)(h:Marked P x)
  (hcard:S.card<Module.finrank E U):
  ∃a,a∉S∧ ∃u∈U,Leaf P x u a:=by
 choose v hv hl using fun a:S=>hS a.val a.property
 let W:=Submodule.span E (Set.range v)
 have hW:W≤U:=Submodule.span_le.mpr (by rintro _ ⟨a,rfl⟩;exact hv a)
 have hne:¬ U≤W:=by
  intro he
  have hh:Module.finrank E U≤Fintype.card S:=by
   rw[le_antisymm he hW]
   exact finrank_range_le_card v
  rw[Fintype.card_coe] at hh
  exact hcard.not_ge hh
 obtain⟨u,hu,hu'⟩:=Set.not_subset.mp hne
 obtain⟨b,hb⟩:=h.leaf (u:=u) (fun e=>hu' (by rw[e];exact W.zero_mem))
 by_contra! hn
 let D:=S.filter (fun a=> ∃u∈U,u∉W∧Leaf P x u a)
 have hf (u) (hu:u∈U) (hn':u∉W) (a) (ha:Leaf P x u a):a∈D:=by
  by_cases he:a∈S
  · exact mem_filter.mpr ⟨he,u,hu,hn',ha⟩
  exact(hn a he u hu ha).elim
 obtain⟨a,ha,hmax⟩:=exists_max_image D toDegLex ⟨b,hf u hu hu' b hb⟩
 obtain⟨ha',w,hw,hw',hlw⟩:=mem_filter.mp ha
 let i:S:=⟨a,ha'⟩
 have hwv:v i∈W:=Submodule.subset_span (Set.mem_range_self _)
 obtain⟨t,c,hc,hlt⟩:=hlw.improve (hl i) h (fun t he=>
  hw' (by rw[sub_eq_zero.mp he];exact W.smul_mem _ hwv))
 have hc':=hf _ (U.sub_mem hw (U.smul_mem t (hv i))) (fun hm=>
  hw' (by simpa using W.add_mem hm (W.smul_mem t hwv))) _ hc
 exact hlt.not_ge (hmax c hc')
theorem Marked.foot[FiniteDimensional E U](h:Marked P x)
  (n:ℕ)(hn:n≤Module.finrank E U):
  ∃S:Finset (Fin 4 →₀ ℕ),S.card=n∧Foot x U S:=by
 induction n with
 | zero=>exact⟨∅,rfl,fun _ ha=>(notMem_empty _ ha).elim⟩
 | succ n ih=>
  obtain⟨S,hS,hf⟩:=ih (by omega)
  obtain⟨a,ha,he⟩:=hf.extend h (by omega)
  refine⟨insert a S,by rw[card_insert_of_notMem ha,hS],fun b hb=> ?_⟩
  rcases mem_insert.mp hb with rfl|hb
  · exact he
  exact hf b hb
end Aster71
end
end
/- AsterPath71 -/
section
/-! A monotone pairing of finite multisets. A selected collection of pairs
uses at least as many adjacent output indices as the total number of
distinct input indices on the two sides. -/
set_option maxHeartbeats 850000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
namespace BM
open Finset
open scoped Classical
variable{ι X₀ Y₀:Type}{f g:ι→ℕ}{s:Finset ι}
 {a b c A B C:ℚ}{n m:ℕ}
theorem ordered[Fintype ι](f:ι→ℕ):
  ∃p:Fin (Fintype.card ι) ≃ ι,Monotone (f ∘ p):=
 let e:=(Fintype.equivFin ι).symm
 ⟨(Tuple.sort (f ∘ e)).trans e,Tuple.monotone_sort (f ∘ e)⟩
def visits(f g:ι→ℕ)(s:Finset ι):=
 s.image (fun i=>f i+g i) ∪ s.image (fun i=>f i+g i+1)
theorem mem_visits{j:ℕ}:
  j∈visits f g s↔ ∃i∈s,f i+g i=j∨f i+g i+1=j:=by
 simp only[visits,mem_union,mem_image]
 grind
theorem visits_insert[DecidableEq ι](i:ι)(s:Finset ι):
  visits f g (insert i s)=insert (f i+g i+1) (insert (f i+g i) (visits f g s)):=by
 ext j
 simp only[visits,image_insert,mem_union,mem_insert]
 tauto
theorem distinct[LinearOrder ι](hf:Monotone f)(hg:Monotone g)
  (s:Finset ι):
  (s.image f).card+(s.image g).card≤(visits f g s).card:=by
 induction s using Finset.induction_on_max with
 | empty=>simp[visits]
 | insert i s h ih=>
  have h₁ (hn:f i∉s.image f∨g i∉s.image g):
    f i+g i+1∉insert (f i+g i) (visits f g s):=by
   rw[mem_insert,mem_visits]
   rintro (he|⟨j,hj,he⟩)
   · omega
   have h₁:=hf (h j hj).le
   have h₂:=hg (h j hj).le
   rcases hn with hn|hn
   · have h₃:f j≠f i:=fun he=>hn (mem_image.mpr ⟨j,hj,he⟩)
     omega
   have h₃:g j≠g i:=fun he=>hn (mem_image.mpr ⟨j,hj,he⟩)
   omega
  have h₂ (h₃:f i∉s.image f) (h₄:g i∉s.image g):
    f i+g i∉visits f g s:=by
   rw[mem_visits]
   rintro ⟨j,hj,he⟩
   have h₁:=hf (h j hj).le
   have h₂:=hg (h j hj).le
   have hf':f j≠f i:=fun he=>h₃ (mem_image.mpr ⟨j,hj,he⟩)
   have hg':g j≠g i:=fun he=>h₄ (mem_image.mpr ⟨j,hj,he⟩)
   omega
  have h₃ (a:ℕ) (S:Finset ℕ):S.card≤(insert a S).card:=
   card_le_card (subset_insert _ _)
  rw[visits_insert,image_insert,image_insert]
  by_cases h₄:f i∈s.image f
  · rw[insert_eq_of_mem h₄]
    by_cases h₅:g i∈s.image g
    · rw[insert_eq_of_mem h₅]
      exact ih.trans ((h₃ _ _).trans (h₃ _ _))
    rw[card_insert_of_notMem h₅,card_insert_of_notMem (h₁ (Or.inr h₅)),←add_assoc]
    exact Nat.add_le_add_right (ih.trans (h₃ _ _)) _
  rw[card_insert_of_notMem h₄,card_insert_of_notMem (h₁ (Or.inl h₄))]
  by_cases h₅:g i∈s.image g
  · rw[insert_eq_of_mem h₅,add_right_comm]
    exact Nat.add_le_add_right (ih.trans (h₃ _ _)) _
  rw[card_insert_of_notMem h₅,card_insert_of_notMem (h₂ h₄ h₅)]
  omega
end BM
end Aster71
end
end
/- AsterCouple71 -/
section
/-! Thresholding capacities turns the unweighted path inequality into
a weighted sum estimate. Only the counts of the two fibers matter. -/
set_option maxHeartbeats 850000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
namespace BM
open Finset
open scoped Classical
variable{ι X₀ Y₀:Type}{f g:ι→ℕ}{s:Finset ι}
 {a b c A B C:ℚ}{n m:ℕ}
variable[Fintype ι]
def copies(f:ι→ℕ)(i:ι):ℕ:=(univ.filter (fun j=>f j=f i)).card
theorem positive(f:ι→ℕ)(i:ι):0<copies f i:=
 card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
theorem average(f:ι→ℕ)(s:Finset ι):
  (∑i∈s,((copies f i:ℚ)⁻¹))≤(s.image f).card:=by
 have h₀:∀i∈s,f i∈s.image f:=fun _=>mem_image_of_mem _
 rw[←sum_fiberwise_of_maps_to h₀]
 calc
  _≤ ∑_∈s.image f,(1:ℚ):=by
   refine sum_le_sum fun j hj=> ?_
   let r:=(univ.filter (fun i=>f i=j)).card
   have hs:(s.filter (fun i=>f i=j)).card≤r:=
    card_le_card (filter_subset_filter _ (subset_univ s))
   have hr:0<r:=by
    obtain⟨i,_,rfl⟩:=mem_image.mp hj
    exact positive f i
   calc
    _= ∑_∈s.filter (fun i=>f i=j),(r:ℚ)⁻¹:=by
     refine sum_congr rfl fun i hi=> ?_
     rw[copies,(mem_filter.mp hi).2]
    _≤(1:ℚ):=by
     rw[sum_const,nsmul_eq_mul,←div_eq_mul_inv,div_le_iff₀ (by positivity),one_mul]
     exact_mod_cast hs
  _=_:=by simp
theorem layers(s:Finset X₀)(d:X₀→ℕ)(w:X₀→ℚ){M:ℕ}(hM:∀i∈s,d i≤M):
  (∑i∈s,d i*w i)= ∑k∈range M,∑i∈s.filter (fun i=>k<d i),w i:=by
 simp_rw [sum_filter]
 rw[sum_comm]
 refine sum_congr rfl fun i hi=> ?_
 rw[←sum_filter,show(range M).filter (fun k=>k<d i)=range (d i) by
  ext k;simp;have:=hM i hi;omega,sum_const,card_range,nsmul_eq_mul]
theorem threshold[LinearOrder ι](hf:Monotone f)(hg:Monotone g)
  (d:ι→ℕ)(t:Finset ℕ)(r:ℕ→ℕ)
  (ht:∀i,f i+g i∈t∧f i+g i+1∈t)
  (hr:∀i,d i≤r (f i+g i)∧d i≤r (f i+g i+1)):
  (∑i,(d i:ℚ)*((copies f i:ℚ)⁻¹+(copies g i:ℚ)⁻¹))≤ ∑j∈t,(r j:ℚ):=by
 let M:=t.sup r
 have hM:∀j∈t,r j≤M:=fun _ hj=>le_sup hj
 have hD:∀i∈univ,d i≤M:=fun i _=>(hr i).1.trans (hM _ (ht i).1)
 have he:=layers t r (fun _=>1) hM
 simp only[mul_one] at he
 rw[layers _ _ _ hD,he]
 refine sum_le_sum fun k _=> ?_
 let s:=univ.filter (fun i=>k<d i)
 have hh:visits f g s⊆t.filter (fun j=>k<r j):=by
  intro j hj
  obtain⟨i,hi,he⟩:=mem_visits.mp hj
  have hk:=(mem_filter.mp hi).2
  rcases he with rfl|rfl
  · exact mem_filter.mpr ⟨(ht _).1,hk.trans_le (hr _).1⟩
  exact mem_filter.mpr ⟨(ht _).2,hk.trans_le (hr _).2⟩
 rw[sum_add_distrib,sum_const,nsmul_eq_mul,mul_one]
 refine(add_le_add (average f s) (average g s)).trans ?_
 exact_mod_cast (distinct hf hg s).trans (card_le_card hh)
theorem minimum[LinearOrder ι][Nonempty ι](hf:Monotone f)(hg:Monotone g)
  (d:ι→ℕ)(t:Finset ℕ)(r:ℕ→ℕ)
  (ht:∀i,f i+g i∈t∧f i+g i+1∈t)
  (hr:∀i,d i≤r (f i+g i)∧d i≤r (f i+g i+1)):
  ∃i,(d i:ℚ)*((Fintype.card ι:ℚ)/copies f i+(Fintype.card ι:ℚ)/copies g i) ≤
   ∑j∈t,(r j:ℚ):=by
 let w:=fun i=>(d i:ℚ)*((copies f i:ℚ)⁻¹+(copies g i:ℚ)⁻¹)
 obtain⟨i,_,hi⟩:=exists_min_image univ w univ_nonempty
 have he:=sum_le_sum (f:=fun _=>w i) hi
 rw[sum_const,card_univ,nsmul_eq_mul] at he
 refine⟨i,le_trans ?_ (he.trans (threshold hf hg d t r ht hr))⟩
 rw[div_eq_mul_inv,div_eq_mul_inv,←mul_add,mul_left_comm]
end BM
end Aster71
end
end
/- AsterRowPath71 -/
section
/-! A pair of input fibers witnesses the lower bound for the output.
Their multiplicities are supplied by sorting both copies of the product. -/
set_option maxHeartbeats 850000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
namespace BM
open Finset
open scoped Classical
variable{ι X₀ Y₀:Type}{f g:ι→ℕ}{s:Finset ι}
 {a b c A B C:ℚ}{n m:ℕ}
variable{S T U:Finset X₀}{r:X₀→ℕ}
def row(S:Finset X₀)(r:X₀→ℕ)(j:ℕ):=(S.filter (fun i=>r i=j)).card
theorem row_pos{i:ℕ}(h:i∈S.image r):0<row S r i:=by
 obtain⟨x,hx,rfl⟩:=mem_image.mp h
 exact card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
theorem row_eq[Fintype ι](p:ι ≃ S×T)(r:X₀→ℕ)(i:ι):
  copies (fun j=>r (p j).1.val) i=row S r (r (p i).1.val)*T.card:=by
 let a:=r (p i).1.val
 let d:=fun y=>if r y=a then (1:ℕ) else 0
 have h₁:copies (fun j=>r (p j).1.val) i= ∑j,d (p j).1.val:=by
  rw[copies,card_eq_sum_ones,sum_filter]
 have h₂:row S r a= ∑x:S,d x.val:=by
  have he:=sum_attach S d
  rw[row,card_eq_sum_ones,sum_filter]
  exact he.symm
 rw[h₁,p.sum_comp (fun v:S×T=>d v.1.val),Fintype.sum_prod_type]
 rw[show row S r (r (p i).1.val)=_ from h₂,sum_mul]
 simp[mul_comm]
theorem totals(S:Finset X₀)(r:X₀→ℕ):
  (∑i∈S.image r,(row S r i:ℚ))=S.card:=by
 rw[←Nat.cast_sum]
 exact congrArg (Nat.cast (R:=ℚ)) (card_eq_sum_card_fiberwise
  (s:=S) (t:=S.image r) (f:=r) (fun _ h=>mem_image_of_mem _ h)).symm
theorem witness(hS:S.Nonempty)(hT:T.Nonempty)(r:X₀→ℕ)
  (hu:∀i∈S.image r,∀j∈T.image r,i+j∈U.image r∧i+j+1∈U.image r):
  ∃i∈S.image r,∃j∈T.image r,
   ((min (row U r (i+j)) (row U r (i+j+1)):ℕ):ℚ) *
    ((S.card:ℚ)/row S r i+(T.card:ℚ)/row T r j)≤U.card:=by
 let _:Nonempty S:=hS.to_subtype
 let _:Nonempty T:=hT.to_subtype
 let D:=Fin (Fintype.card (S×T))
 have hD:0<Fintype.card (S×T):=Fintype.card_pos
 let _:Nonempty D:=⟨⟨0,hD⟩⟩
 obtain⟨p,hp⟩:=ordered (fun x:S×T=>r x.1.val)
 obtain⟨q,hq⟩:=ordered (fun x:S×T=>r x.2.val)
 let f:D→ℕ:=fun i=>r (p i).1.val
 let g:D→ℕ:=fun i=>r (q i).2.val
 let d:=fun i=>min (row U r (f i+g i)) (row U r (f i+g i+1))
 have hf (i:D):f i∈S.image r:=mem_image_of_mem _ (p i).1.property
 have hg (i:D):g i∈T.image r:=mem_image_of_mem _ (q i).2.property
 obtain⟨i,hi⟩:=minimum (f:=f) (g:=g) hp hq d (U.image r) (row U r)
  (fun i=>hu _ (hf i) _ (hg i)) (fun _=>⟨min_le_left _ _,min_le_right _ _⟩)
 have h₁:copies f i=row S r (f i)*T.card:=row_eq p r i
 have h₂:copies g i=row T r (g i)*S.card:=row_eq (q.trans (Equiv.prodComm S T)) r i
 have h₃:Fintype.card D=S.card*T.card:=by simp[D]
 have h₄:0<(S.card:ℚ):=by exact_mod_cast card_pos.mpr hS
 have h₅:0<(T.card:ℚ):=by exact_mod_cast card_pos.mpr hT
 rw[h₁,h₂,totals,h₃,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,mul_div_mul_right _ _ h₅.ne',
  mul_comm (S.card:ℚ),mul_div_mul_right _ _ h₄.ne'] at hi
 exact⟨_,hf i,_,hg i,hi⟩
end BM
end Aster71
end
end
/- AsterTube71 -/
section
/-! Slicing an integer sumset plus a coordinate cube. Select the
smaller of the two adjacent output fibers and apply the induction there. -/
set_option maxHeartbeats 850000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
namespace BM
open Finset
open scoped Classical
variable{ι X₀ Y₀:Type}{f g:ι→ℕ}{s:Finset ι}
 {a b c A B C:ℚ}{n m:ℕ}
abbrev Grid:=Fin 4 →₀ ℕ
variable{S T U:Finset Grid}
def Cube(n r:ℕ)(a:Grid):Prop:=
 ∀i:Fin 4,if i.val<n then a i<r else a i=0
theorem cube_zero(n:ℕ):Cube n 2 0:=by
 intro i
 split<;>simp
def Tube(n:ℕ)(S T U:Finset Grid):=
 ∀a∈S,∀b∈T,∀z:Grid,Cube n 2 z→a+b+z∈U
theorem Tube.select(h:Tube (n+1) S T U)(hn:n<4)
  (hs:S.Nonempty)(ht:T.Nonempty):
  ∃S' T' U':Finset Grid,S'.Nonempty∧T'.Nonempty∧Tube n S' T' U' ∧
   (U'.card:ℚ)*((S.card:ℚ)/S'.card+(T.card:ℚ)/T'.card)≤U.card:=by
 let k:Fin 4:=⟨n,hn⟩
 let r:=fun z:Grid=>z k
 let R:=fun s:Finset Grid=>fun i=>s.filter (fun z=>r z=i)
 let L:=fun i e=>(R S i).image (fun z=>z+Finsupp.single k e)
 have hl (i e:ℕ):(L i e).card=(R S i).card:=card_image_of_injective _ (add_left_injective _)
 have hh (i j:ℕ) (e:ℕ) (he:e≤1):
   Tube n (L i e) (R T j) (R U (i+j+e)):=by
  intro a ha b hb z hz
  obtain⟨a,ha',rfl⟩:=mem_image.mp ha
  obtain⟨ha,h₁⟩:=mem_filter.mp ha'
  obtain⟨hb,h₂⟩:=mem_filter.mp hb
  have h₃:z k=0:=by simpa[k] using hz k
  let w:=z+Finsupp.single k e
  have hw:Cube (n+1) 2 w:=by
   intro l
   have hl:=hz l
   unfold w
   rw[Finsupp.add_apply,Finsupp.single_apply]
   by_cases hlk:k=l
   · subst l
     simp[h₃,k]
     omega
   rw[ite_eq_right hlk,add_zero]
   have:l.val≠n:=fun e=>hlk (Fin.ext e.symm)
   split_ifs at hl ⊢<;>omega
  have h₄:a+b+w∈R U (i+j+e):=by
   refine mem_filter.mpr ⟨h _ ha _ hb _ hw,?_⟩
   change a k=i at h₁
   change b k=j at h₂
   simp[r,w,h₁,h₂,h₃]
  rw[show a+Finsupp.single k e+b+z=a+b+w by unfold w;ac_rfl]
  exact h₄
 have hu (i) (hi:i∈S.image r) (j) (hj:j∈T.image r):
   i+j∈U.image r∧i+j+1∈U.image r:=by
  obtain⟨a,ha⟩:=card_pos.mp (row_pos hi)
  obtain⟨b,hb⟩:=card_pos.mp (row_pos hj)
  have hv (e:ℕ) (he:e≤1):i+j+e∈U.image r:=by
   have h₀:=hh i j e he _ (mem_image_of_mem _ ha) _ hb 0 (cube_zero _)
   exact mem_image.mpr ⟨_,mem_filter.mp h₀⟩
  exact⟨hv 0 (by decide),hv 1 le_rfl⟩
 obtain⟨i,hi,j,hj,hc⟩:=witness hs ht r hu
 have hs':(R S i).Nonempty:=card_pos.mp (row_pos hi)
 have ht':(R T j).Nonempty:=card_pos.mp (row_pos hj)
 have hs'' (e):(L i e).Nonempty:=hs'.image _
 rcases min_choice (row U r (i+j)) (row U r (i+j+1)) with h₀|h₀
 · rw[h₀] at hc
   refine⟨_,_,_,hs'' 0,ht',hh i j 0 (by decide),?_⟩
   rw[hl]
   exact hc
 rw[h₀] at hc
 refine⟨_,_,_,hs'' 1,ht',hh i j 1 le_rfl,?_⟩
 rw[hl]
 exact hc
end BM
end Aster71
end
end
/- AsterMeans71 -/
section
/-! The mixed term in the cubed Brunn-Minkowski bound. The two
arithmetic-geometric mean inequalities are polynomial identities. -/
set_option maxHeartbeats 850000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
namespace BM
open Finset
open scoped Classical
variable{ι X₀ Y₀:Type}{f g:ι→ℕ}{s:Finset ι}
 {a b c A B C:ℚ}{n m:ℕ}
theorem line(ha:0<a)(hb:0<b)(hA:0<A)(hB:0<B)
  (h:c*(A/a+B/b)≤C)(h₁:a≤c)(h₂:b≤c):
  A+B≤C:=by
 rw[mul_add] at h
 have hx:a*(A/a)=A:=mul_div_cancel₀ _ ha.ne'
 have hy:b*(B/b)=B:=mul_div_cancel₀ _ hb.ne'
 exact(hx ▸ hy ▸ add_le_add
  (mul_le_mul_of_nonneg_right h₁ (by positivity:0≤A/a))
  (mul_le_mul_of_nonneg_right h₂ (by positivity:0≤B/b))).trans h
theorem mix_aux(ha:0<a)(hb:0<b)(hA:0<A)(hB:0<B)
  (h:c*(A/a+B/b)≤C)(h₁:a≤c):
  (c-a)*(A/a)+a*(B/b)≤C-A:=by
 have hx:a*(A/a)=A:=mul_div_cancel₀ _ ha.ne'
 have hy:=mul_le_mul_of_nonneg_right h₁ (by positivity:0≤B/b)
 rw[mul_add] at h
 linarith only[h,hx,hy]
theorem plane (ha : 0 < a) (hb : 0 < b) (hA : 0 < A) (hB : 0 < B)
    (h : c*(A/a+B/b) ≤ C) (h₁ : a+b ≤ c) :
    A ≤ C ∧ 4*A*B ≤ (C-A)^2 := by
  have hm := mix_aux ha hb hA hB h (by linarith)
  let u := b*(A/a)
  let v := a*(B/b)
  have hu : 0 ≤ u := by unfold u;positivity
  have hv : 0 ≤ v := by unfold v;positivity
  have hx : u+v ≤ C-A := (add_le_add_left
    (mul_le_mul_of_nonneg_right (show b ≤ c-a by linarith) (by positivity : 0 ≤ A/a)) v).trans hm
  have he : u*v=A*B := by unfold u v;field_simp
  refine ⟨by linarith only [hu,hv,hx],le_trans ?_ (pow_le_pow_left₀ (add_nonneg hu hv) hx 2)⟩
  nlinarith only [sq_nonneg (u-v),he]
theorem space(ha:0<a)(hb:0<b)(hA:0<A)(hB:0<B)
  (h:c*(A/a+B/b)≤C)(h₁:a≤c)(h₂:4*a*b≤(c-a)^2):
  A≤C∧27*A^2*B≤(C-A)^3:=by
 have hm:=mix_aux ha hb hA hB h h₁
 let u:=(c-a)*(A/a)
 let v:=a*(B/b)
 have hu:0≤u:=mul_nonneg (sub_nonneg.mpr h₁) (by positivity)
 have hv:0≤v:=by unfold v;positivity
 have he:4*A^2*B≤u^2*v:=by
  calc
   _=(4*a*b)*(A/a)^2*(a*(B/b)):=by field_simp
   _≤(c-a)^2*(A/a)^2*(a*(B/b)):=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ (by positivity)) (by positivity)
   _=_:=by unfold u v;rw[mul_pow]
 refine⟨by exact sub_nonneg.mp ((add_nonneg hu hv).trans hm),
  le_trans ?_ (pow_le_pow_left₀ (add_nonneg hu hv) hm 3)⟩
 have hs:=mul_nonneg (sq_nonneg (u-2*v)) (add_nonneg (mul_nonneg (by positivity:(0:ℚ)≤4) hu) hv)
 linarith only[hs,he]
end BM
end Aster71
end
end
/- AsterBrunn71 -/
section
/-! A discrete Brunn-Minkowski estimate for the thickened sumset.
Only the first mixed term is required for the affine degree estimate. -/
set_option maxHeartbeats 850000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
namespace BM
open Finset
open scoped Classical
variable{ι X₀ Y₀:Type}{f g:ι→ℕ}{s:Finset ι}
 {a b c A B C:ℚ}{n m:ℕ}
variable{S T U:Finset Grid}
theorem pos(h:S.Nonempty):0<(S.card:ℚ):=by exact_mod_cast card_pos.mpr h
theorem Tube.initial(h:Tube n S T U)
  (hs:S.Nonempty)(ht:T.Nonempty):
  (S.card:ℚ)≤U.card∧(T.card:ℚ)≤U.card:=by
 obtain⟨s,hs⟩:=hs
 obtain⟨t,ht⟩:=ht
 constructor
 · have hh:S.image (fun z=>z+t)⊆U:=by
    intro z hz
    obtain⟨u,hu,rfl⟩:=mem_image.mp hz
    simpa using h _ hu _ ht 0 (cube_zero _)
   have hc:=card_le_card hh
   rw[card_image_of_injective _ (add_left_injective _)] at hc
   exact_mod_cast hc
 have hh:T.image (fun z=>s+z)⊆U:=by
  intro z hz
  obtain⟨u,hu,rfl⟩:=mem_image.mp hz
  simpa using h _ hs _ hu 0 (cube_zero _)
 have hc:=card_le_card hh
 rw[card_image_of_injective _ (add_right_injective _)] at hc
 exact_mod_cast hc
theorem Tube.linear(h:Tube 1 S T U)(hs:S.Nonempty)(ht:T.Nonempty):
  (S.card:ℚ)+T.card≤U.card:=by
 obtain⟨s,t,u,hs',ht',h',he⟩:=h.select (by decide) hs ht
 exact line (pos hs') (pos ht') (pos hs) (pos ht) he (h'.initial hs' ht').1 (h'.initial hs' ht').2
theorem Tube.quadratic(h:Tube 2 S T U)(hs:S.Nonempty)(ht:T.Nonempty):
  (S.card:ℚ)≤U.card∧4*(S.card:ℚ)*T.card≤((U.card:ℚ)-S.card)^2:=by
 obtain⟨s,t,u,hs',ht',h',he⟩:=h.select (by decide) hs ht
 exact plane (pos hs') (pos ht') (pos hs) (pos ht) he (h'.linear hs' ht')
theorem Tube.cubic(h:Tube 3 S T U)(hs:S.Nonempty)(ht:T.Nonempty):
  (S.card:ℚ)≤U.card∧27*(S.card:ℚ)^2*T.card≤((U.card:ℚ)-S.card)^3:=by
 obtain⟨s,t,u,hs',ht',h',he⟩:=h.select (by decide) hs ht
 exact space (pos hs') (pos ht') (pos hs) (pos ht) he
  (h'.quadratic hs' ht').1 (h'.quadratic hs' ht').2
end BM
end Aster71
end
end
/- AsterProduct71 -/
section
/-! Products of subspaces in a smooth affine hypersurface. Adding
the local cube of monomials gives a lower bound with the precise first
mixed term of the Brunn-Minkowski expansion. -/
set_option maxHeartbeats 850000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry
open scoped Classical Pointwise
variable{E:Type} [Field E]
 {P I J:Ideal (MvPolynomial (Fin 4) E)}
 {f g p q H:MvPolynomial (Fin 4) E}
 {x:Fin 4→E}{m n:ℕ}
 {a b c:Fin 4 →₀ ℕ}{t:E}
variable{u v:MvPolynomial (Fin 4) E ⧸ P}
 {U V:Submodule E (MvPolynomial (Fin 4) E ⧸ P)}
open BM
variable{S T W:Finset Grid}
 {D:Submodule E (MvPolynomial (Fin 4) E ⧸ P)}
theorem Foot.complete[FiniteDimensional E U](hS:Foot x U S)(h:Marked P x)
  (hc:S.card=Module.finrank E U)(hu:u∈U)(hl:Leaf P x u a):a∈S:=by
 by_contra hn
 have h':Foot x U (insert a S):=by
  intro b hb
  rcases mem_insert.mp hb with rfl|hb
  · exact⟨_,hu,hl⟩
  exact hS _ hb
 have he:=h'.upper h
 rw[card_insert_of_notMem hn] at he
 omega
def boxTerm(P:Ideal (MvPolynomial (Fin 4) E))(x:Fin 4→E)(a:Grid):=
 Ideal.Quotient.mk P (around (-x) (monomial a 1))
theorem Foot.product[FiniteDimensional E D]
  (hS:Foot x U S)(hT:Foot x V T)(h:Marked P x)
  (hs:S.Nonempty)(ht:T.Nonempty)
  (hD:∀u∈U,∀v∈V,∀a:Grid,Cube 3 2 a→u*v*boxTerm P x a∈D):
  (S.card:ℚ)≤Module.finrank E D ∧
    27*(S.card:ℚ)^2*T.card≤((Module.finrank E D:ℚ)-S.card)^3:=by
 obtain⟨W,hW,hf⟩:=h.foot (Module.finrank E D) le_rfl
 have htube:Tube 3 S T W:=by
  intro a ha b hb c hc
  obtain⟨u,hu,hl⟩:=hS _ ha
  obtain⟨v,hv,hl'⟩:=hT _ hb
  have h₀:c 3=0:=by simpa using hc 3
  exact hf.complete h hW (hD _ hu _ hv _ hc) ((hl.mul hl').mul (Leaf.mono x h₀))
 simpa only[hW] using htube.cubic hs ht
theorem Marked.product[FiniteDimensional E D][FiniteDimensional E U][FiniteDimensional E V]
  (h:Marked P x)(hU:0<Module.finrank E U)(hV:0<Module.finrank E V)
  (hD:∀u∈U,∀v∈V,∀a:Grid,Cube 3 2 a→u*v*boxTerm P x a∈D):
  27*(Module.finrank E U:ℚ)^2*Module.finrank E V ≤
   ((Module.finrank E D:ℚ)-Module.finrank E U)^3:=by
 obtain⟨S,hS,hf⟩:=h.foot (Module.finrank E U) le_rfl
 obtain⟨T,hT,hg⟩:=h.foot (Module.finrank E V) le_rfl
 simpa only[hS,hT] using (hf.product hg h (card_pos.mp (hS ▸ hU))
  (card_pos.mp (hT ▸ hV)) hD).2
end Aster71
end
end
/- AsterResidues71 -/
section
/-! A grid of residues separates the powers of distinct local leading
terms. Three zero-one coordinate translations suffice at each multiplication. -/
set_option maxHeartbeats 850000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry
open scoped Classical Pointwise
variable{E:Type} [Field E]
 {P I J:Ideal (MvPolynomial (Fin 4) E)}
 {f g p q H:MvPolynomial (Fin 4) E}
 {x:Fin 4→E}{m n:ℕ}
 {a b c:Fin 4 →₀ ℕ}{t:E}
variable{u v:MvPolynomial (Fin 4) E ⧸ P}
 {U V:Submodule E (MvPolynomial (Fin 4) E ⧸ P)}
open BM
def residue(i:Fin 3→Fin n):Grid:=
 Finsupp.equivFunOnFinite.symm (fun j:Fin 4=>if h:j.val<3 then (i ⟨j.val,h⟩).val else 0)
theorem residue_val(i:Fin 3→Fin n)(j:Fin 4):
  residue i j=if h:j.val<3 then (i ⟨j.val,h⟩).val else 0:=by
 simp[residue]
theorem residue_lt(hn:0<n)(i:Fin 3→Fin n)(j:Fin 4):residue i j<n:=by
 rw[residue_val]
 split
 · exact Fin.isLt _
 exact hn
def packed(n:ℕ)(p:Grid×(Fin 3→Fin n)):Grid:=n•p.1+residue p.2
theorem packed_injective(hn:0<n):Function.Injective (packed n):=by
 rintro ⟨a,i⟩ ⟨b,j⟩ h
 have h₀ (l:Fin 4):n*a l+residue i l=n*b l+residue j l:=by
  simpa[packed,nsmul_eq_mul] using DFunLike.congr_fun h l
 have h₁ (l:Fin 4):residue i l=residue j l:=by
  have he:=congrArg (· % n) (h₀ l)
  simpa only[Nat.mul_add_mod,Nat.mod_eq_of_lt (residue_lt hn _ _)] using he
 refine Prod.ext ?_ ?_
 · ext l
   have he:=h₀ l
   rw[h₁ l] at he
   exact Nat.eq_of_mul_eq_mul_left hn (Nat.add_right_cancel he)
 funext l
 apply Fin.ext
 simpa[residue_val,l.isLt] using h₁ l.castSucc
theorem cube_split(h:Cube 3 (n+2) a):
  ∃b c:Grid,Cube 3 (n+1) b∧Cube 3 2 c∧a=b+c:=by
 let b:Grid:=Finsupp.equivFunOnFinite.symm (fun i=>a i-1)
 have he (i):b i=a i-1:=by simp[b]
 have hb:b≤a:=fun i=>by rw[he];omega
 refine⟨b,a-b,?_,?_,(add_tsub_cancel_of_le hb).symm⟩
 · intro i
   have hi:=h i
   rw[he]
   split_ifs at hi ⊢<;>omega
 intro i
 have hi:=h i
 rw[Finsupp.tsub_apply,he]
 split_ifs at hi ⊢<;>omega
theorem boxTerm_add(P:Ideal (MvPolynomial (Fin 4) E))(x:Fin 4→E)(a b:Grid):
  boxTerm P x (a+b)=boxTerm P x a*boxTerm P x b:=by
 rw[boxTerm,boxTerm,boxTerm,←map_mul,←map_mul,monomial_mul_monomial,one_mul]
theorem cube_power(h:∀a:Grid,Cube 3 2 a→u*boxTerm P x a∈V)
  (ha:Cube 3 (n+1) a):u^n*boxTerm P x a∈(V^n:Submodule E (MvPolynomial (Fin 4) E ⧸ P)):=by
 induction n generalizing a with
 | zero=>
  have he:a=0:=by
   ext i
   have hi:=ha i
   rw[Finsupp.zero_apply]
   split_ifs at hi<;>omega
  rw[pow_zero V]
  simp[he,boxTerm,Submodule.one_le.mp (le_refl (1:Submodule E (MvPolynomial (Fin 4) E ⧸ P)))]
 | succ n ih=>
  obtain⟨b,c,hb,hc,rfl⟩:=cube_split ha
  rw[pow_succ,pow_succ V,boxTerm_add,mul_mul_mul_comm]
  exact Submodule.mul_mem_mul (ih hb) (h _ hc)
end Aster71
end
end
/- AsterProductGain71 -/
section
/-! The first mixed term in the lower bound for the growth of
products, with the precise cubic gain from independent grid residues. -/
set_option maxHeartbeats 850000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry
open scoped Classical Pointwise
variable{E:Type} [Field E]
 {P I J:Ideal (MvPolynomial (Fin 4) E)}
 {f g p q H:MvPolynomial (Fin 4) E}
 {x:Fin 4→E}{m n:ℕ}
 {a b c:Fin 4 →₀ ℕ}{t:E}
variable{u v:MvPolynomial (Fin 4) E ⧸ P}
 {U V:Submodule E (MvPolynomial (Fin 4) E ⧸ P)}
open BM
variable{D R:Submodule E (MvPolynomial (Fin 4) E ⧸ P)}
theorem Marked.packing[FiniteDimensional E U](h:Marked P x)
  (hn:0<n)(hv:∀u∈U,∀a:Grid,Cube 3 2 a→u*boxTerm P x a∈V):
  ∃S:Finset Grid,S.card=Module.finrank E U*n^3∧Foot x (V^n) S:=by
 obtain⟨T,hT,hf⟩:=h.foot (Module.finrank E U) le_rfl
 let S:=T ×ˢ (univ:Finset (Fin 3→Fin n))
 refine⟨S.image (packed n),?_,?_⟩
 · rw[card_image_of_injective _ (packed_injective hn)]
   simp[S,hT,Fintype.card_fun]
 intro a ha
 obtain⟨⟨b,i⟩,hb,rfl⟩:=mem_image.mp ha
 obtain⟨u,hu,hl⟩:=hf _ (mem_product.mp hb).1
 have hc:Cube 3 (n+1) (residue i):=by
  intro j
  rw[residue_val]
  split_ifs
  · omega
  · rfl
 have hi:residue i 3=0:=by rw[residue_val];simp
 exact⟨_,cube_power (hv _ hu) hc,(hl.power n).mul (Leaf.mono _ hi)⟩
theorem Marked.gain[FiniteDimensional E U][FiniteDimensional E R][FiniteDimensional E D]
  (h:Marked P x)(hn:0<n)(hu:0<Module.finrank E U)
  (hr:0<Module.finrank E R)
  (hv:∀u∈U,∀a:Grid,Cube 3 2 a→u*boxTerm P x a∈V)
  (hd:∀r∈R,∀v∈(V^n:Submodule E (MvPolynomial (Fin 4) E ⧸ P)),
   ∀a:Grid,Cube 3 2 a→ r*v*boxTerm P x a∈D):
  27*(Module.finrank E R:ℚ)^2*Module.finrank E U*(n:ℚ)^3 ≤
   ((Module.finrank E D:ℚ)-Module.finrank E R)^3:=by
 obtain⟨S,hS,hf⟩:=h.foot (Module.finrank E R) le_rfl
 obtain⟨T,hT,hg⟩:=h.packing hn hv
 have hs:S.Nonempty:=card_pos.mp (by rwa[hS])
 have ht:T.Nonempty:=card_pos.mp (by rw[hT];positivity)
 have hh:=(hf.product hg h hs ht hd).2
 rw[hS,hT,Nat.cast_mul,Nat.cast_pow,←mul_assoc] at hh
 exact hh
end Aster71
end
end
/- AsterAugment71 -/
section
/-! Adjoin the eight local squarefree monomials without increasing
any loss of contact with the selected samples. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Filter Module Koala73.Geometry Koala73.Loom
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{P I:Ideal (MvPolynomial Coord E)}
 {a b c d e n m l:ℕ}{F G H:MvPolynomial Coord E}
 {u v:MvPolynomial Coord E ⧸ P}
 {V:Submodule E (MvPolynomial Coord E)}
 {U D:Submodule E (MvPolynomial Coord E ⧸ P)}
namespace Box
variable{B:Box Coord}{x:Coord→E}{s t:ℕ}
open BM
structure Standard(B:Box Coord):Prop where
 first:B.S=fun _=>1
 second:B.T=Fin.val
 horizontal:3≤B.a
 vertical:3≤B.b
theorem Standard.cube(h:Standard B)(x:Coord→E){z:Grid}(hz:Cube 3 2 z):
  around (-x) (monomial z 1)∈B.frame E 3 3:=by
 have hw {w:Coord→ℕ} (he:Finsupp.weight w z≤3):
   WeightCap w 3 (around (-x) (monomial z 1)):=by
  have hm:WeightCap w 3 (monomial z (1:E)):=by
   intro i hi
   rw[support_monomial,ite_eq_right one_ne_zero,mem_singleton] at hi
   exact hi.symm ▸ he
  refine hm.substitute (around (-x)).toRingHom ?_ ?_
  · intro c
    change WeightCap w 0 (around (-x) (C c))
    simpa[around] using WeightCap.const (w:=w) (σ:=Coord) c
  intro i
  change WeightCap w (w i) (around (-x) (MvPolynomial.X i))
  simp only[around,aeval_X]
  exact((WeightCap.const _).mono (Nat.zero_le _)).add (WeightCap.var _)
 have h₀:z 0≤1:=by simpa using (Nat.le_of_lt_succ (by simpa using hz 0:z 0<2))
 have h₁:z 1≤1:=by simpa using (Nat.le_of_lt_succ (by simpa using hz 1:z 1<2))
 have h₂:z 2≤1:=by simpa using (Nat.le_of_lt_succ (by simpa using hz 2:z 2<2))
 have h₃:z 3=0:=by simpa using hz 3
 rw[B.mem_frame,h.first,h.second]
 constructor<;>apply hw <;>
  simp[Finsupp.weight_eq_sum,Fin.sum_univ_succ,smul_eq_mul,h₃]<;>omega
def augment(B:Box Coord)(V:Submodule E (MvPolynomial Coord E))(a b:ℕ):=
 B.frame E (a+3) (b+3)⊓(generated V).restrictScalars E
theorem Standard.enlarge(h:Standard B)(hv:V≤B.frame E a b)(x:Coord→E)
  (hu:u∈V.map (Ideal.Quotient.mkₐ E P).toLinearMap)
  (z:Grid)(hz:Cube 3 2 z):
  u*boxTerm P x z∈(B.augment V a b).map (Ideal.Quotient.mkₐ E P).toLinearMap:=by
 obtain⟨F,hF,rfl⟩:=hu
 refine⟨_,⟨B.frame_mul (hv hF) (h.cube x hz),?_⟩,map_mul (Ideal.Quotient.mk P) _ _⟩
 exact Ideal.mul_mem_right _ _ (Ideal.subset_span hF)
theorem Standard.includes(h:Standard B)(hv:V≤B.frame E a b):
  V≤B.augment V a b:=
 le_inf (hv.trans (B.frame_mono (by omega) (by omega))) (fun _ hg=>Ideal.subset_span hg)
theorem Standard.vacant_product(h:Standard B)
  (hr:u∈B.view P (B.a*m) (B.b*m))
  (hv:v∈(((B.augment V a b).map (Ideal.Quotient.mkₐ E P).toLinearMap)^n:
   Submodule E (MvPolynomial Coord E ⧸ P)))
  (x:Coord→E)(z:Grid)(hz:Cube 3 2 z):
  u*v*boxTerm P x z∈B.vacant (le_sup_left:P≤P⊔generated (B.augment V a b)^n)
   (B.a*(m+1)+n*(a+3)) (B.b*(m+1)+n*(b+3)):=by
 obtain⟨G,hG,hG',rfl⟩:=B.power_representative P
  (show B.augment V a b≤B.frame E (a+3) (b+3) from inf_le_left) n _ hv
 rw[mul_right_comm]
 have hw:boxTerm P x z∈B.view P B.a B.b:=
  B.mem_view.mpr ⟨_,B.frame_mono h.horizontal h.vertical (h.cube _ hz),rfl⟩
 constructor
 · rw[Nat.mul_succ,Nat.mul_succ]
   exact B.view_mul (B.view_mul hr hw) (B.mem_view.mpr ⟨G,hG,rfl⟩)
 change Ideal.Quotient.factorₐ E
  (le_sup_left:P≤P⊔generated (B.augment V a b)^n) (u*boxTerm P x z*Ideal.Quotient.mk P G)=0
 rw[map_mul]
 exact mul_eq_zero_of_right _ (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_right hG'))
end Box
end Aster71
end
end
/- AsterPeak71 -/
section
/-! Leading coefficients of eventually polynomial functions, with exact
comparison and ordinary arithmetic in a common scale. -/
set_option maxHeartbeats 850000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial Filter
variable{a b c t:ℚ}{d e m n k:ℕ}{f g h:ℕ→ℚ}
def Peak(f:ℕ→ℚ)(d:ℕ)(a:ℚ):Prop:=
 ∃p:Polynomial ℚ,p.natDegree≤d∧p.coeff d=a ∧
  ∀ᶠ n:ℕ in atTop,p.eval (n:ℚ)=f n
namespace Peak
theorem compare(hf:Peak f d a)(hg:Peak g d b)
  (h:∀ᶠ n in atTop,f n≤g n):a≤b:=by
 obtain⟨p,hp,rfl,he⟩:=hf
 obtain⟨q,hq,rfl,he'⟩:=hg
 refine coeff_le_of_natDegree_le_of_eventually_eval_natCast_le hp hq ?_
 filter_upwards [he,he',h] with n h₁ h₂ h₃
 rwa[h₁,h₂]
theorem replace(hf:Peak f d a)(h:∀ᶠ n in atTop,f n=g n):Peak g d a:=by
 obtain⟨p,hp,ha,he⟩:=hf
 exact⟨p,hp,ha,(he.and h).mono (fun _ h=>h.1.trans h.2)⟩
theorem eq(hf:Peak f d a)(hg:Peak g d b)(h:∀ᶠ n in atTop,f n=g n):
  a=b:=le_antisymm (hf.compare hg (h.mono fun _ h=>h.le))
   (hg.compare hf (h.mono fun _ h=>h.ge))
theorem pad(hf:Peak f d a)(h:d<e):Peak f e 0:=by
 obtain⟨p,hp,_,he⟩:=hf
 exact⟨p,hp.trans h.le,coeff_eq_zero_of_natDegree_lt (hp.trans_lt h),he⟩
theorem sum(hf:Peak f d a)(hg:Peak g d b):
  Peak (fun n=>f n+g n) d (a+b):=by
 obtain⟨p,hp,rfl,he⟩:=hf
 obtain⟨q,hq,rfl,he'⟩:=hg
 refine⟨p+q,natDegree_add_le _ _ |>.trans (max_le hp hq),coeff_add ..,?_⟩
 filter_upwards [he,he'] with n h₁ h₂
 rw[eval_add,h₁,h₂]
theorem sub(hf:Peak f d a)(hg:Peak g d b):
  Peak (fun n=>f n-g n) d (a-b):=by
 obtain⟨p,hp,rfl,he⟩:=hf
 obtain⟨q,hq,rfl,he'⟩:=hg
 refine⟨p-q,natDegree_sub_le _ _ |>.trans (max_le hp hq),coeff_sub ..,?_⟩
 filter_upwards [he,he'] with n h₁ h₂
 rw[eval_sub,h₁,h₂]
theorem mul(hf:Peak f d a)(hg:Peak g e b):
  Peak (fun n=>f n*g n) (d+e) (a*b):=by
 obtain⟨p,hp,rfl,he⟩:=hf
 obtain⟨q,hq,rfl,he'⟩:=hg
 refine⟨p*q,natDegree_mul_le.trans (Nat.add_le_add hp hq),
  coeff_mul_add_eq_of_natDegree_le hp hq,?_⟩
 filter_upwards [he,he'] with n h₁ h₂
 rw[eval_mul,h₁,h₂]
theorem power(hf:Peak f d a)(m:ℕ):
  Peak (fun n=>f n^m) (m*d) (a^m):=by
 obtain⟨p,hp,rfl,he⟩:=hf
 refine⟨p^m,natDegree_pow_le.trans (Nat.mul_le_mul_left m hp),
  coeff_pow_of_natDegree_le hp,?_⟩
 filter_upwards [he] with n h₁
 rw[eval_pow,h₁]
theorem constant(c:ℚ):Peak (fun _=>c) 0 c:=
 ⟨C c,by simp,by simp,Eventually.of_forall (fun _=>eval_C)⟩
theorem linear:Peak (fun n=>(n:ℚ)) 1 1:=
 ⟨Polynomial.X,by simp,by simp,Eventually.of_forall (fun _=>eval_X)⟩
theorem line(a b:ℚ):Peak (fun n=>a*(n:ℚ)+b) 1 a:=by
 simpa only[Nat.zero_add,mul_one,add_zero] using
  ((constant a).mul linear).sum ((constant b).pad (by decide:0<1))
theorem scal(hf:Peak f d a)(c:ℚ):Peak (fun n=>c*f n) d (c*a):=by
 simpa only[Nat.zero_add] using (constant c).mul hf
theorem scale(hf:Peak f d a)(c:ℚ):Peak (fun n=>f n*c) d (a*c):=
 hf.mul (constant c)
theorem shift(hf:Peak f d a)(m:ℕ):Peak (fun n=>f (n+m)) d a:=by
 obtain⟨p,hp,rfl,he⟩:=hf
 refine⟨taylor (m:ℚ) p,by rwa[natDegree_taylor],?_,?_⟩
 · rcases hp.eq_or_lt with rfl|h
   · exact coeff_taylor_natDegree _ _
   rw[coeff_eq_zero_of_natDegree_lt h,coeff_eq_zero_of_natDegree_lt (by rwa[natDegree_taylor])]
 obtain⟨N,hN⟩:=eventually_atTop.mp he
 filter_upwards [eventually_ge_atTop N] with n hn
 rw[taylor_eval,←Nat.cast_add,hN _ (by omega)]
end Peak
end Aster71
end
end
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
section
set_option autoImplicit false
set_option linter.unusedSectionVars false
/- AsterMixed71 -/
section
/-! The mixed section inequality, its finite product counterpart,
and the exact Hilbert coefficient of the quotient along the tile ray. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Filter Module Koala73.Geometry Koala73.Loom
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{P I:Ideal (MvPolynomial Coord E)}
 {a b c d e n m l:ℕ}{F G H:MvPolynomial Coord E}
 {u v:MvPolynomial Coord E ⧸ P}
 {V:Submodule E (MvPolynomial Coord E)}
 {U D:Submodule E (MvPolynomial Coord E ⧸ P)}
namespace Box
variable{B:Box Coord}{x:Coord→E}{s t:ℕ}
open BM
def rise(B:Box Coord)(P:Ideal (MvPolynomial Coord E))(a b m:ℕ):ℚ:=
 (B.size P (B.a*m+a) (B.b*m+b):ℚ)-B.size P (B.a*m) (B.b*m)
def Mixed(B:Box Coord)(P:Ideal (MvPolynomial Coord E))(a b:ℕ)(M:ℚ):=
 ∀n:ℕ,Peak (B.rise P (n*a) (n*b)) 2 (n*M)
def onRay(B:Box Coord)(P:Ideal (MvPolynomial Coord E))(m:ℕ):ℚ:=
 (B.size P (B.a*m) (B.b*m):ℚ)
theorem ray(B:Box Coord)(h:dim P≤d):
  Peak (B.onRay P) d (coeff (B.chart E) P d):=
 ⟨_,((B.chart E).dimension P).trans_le h,rfl,B.size_eventual P⟩
theorem Mixed.price{M:ℚ}(hm:Mixed B P a b M)(hp:P.IsPrime)(hd:dim P=3)
  (hF:F∉P)(hf:F∈B.frame E a b):
  coeff (B.chart E) (P⊔Ideal.span {F}) 2≤M:=by
 have h:=hm 1
 rw[one_mul,one_mul,Nat.cast_one,one_mul] at h
 have hI:dim (P⊔Ideal.span {F})≤2:=(cut_drop hp hF).trans_eq (by rw[hd])
 refine(B.ray hI).compare h (Eventually.of_forall (fun m=> ?_))
 rw[onRay,rise,le_sub_iff_add_le]
 exact_mod_cast B.size_principal_cut hp hF hf _ _
def imageDim(P:Ideal (MvPolynomial Coord E))(V:Submodule E (MvPolynomial Coord E)):=
 finrank E (V.map (Ideal.Quotient.mkₐ E P).toLinearMap)
theorem Standard.growth(h:Standard B)(hx:Marked P x)
  (hV:V≤B.frame E a b)
  (hg:0< imageDim P V)(hn:0<n)(m:ℕ):
  27*(B.onRay P m)^2*imageDim P V*(n:ℚ)^3 ≤
   (B.rise P (n*(a+3)) (n*(b+3)) (m+1) +
    B.rise P B.a B.b m -
    B.onRay (P⊔generated (B.augment V a b)^n) (m+1))^3:=by
 let _:=Submodule.finiteDimensional_of_le hV
 let I:=P⊔generated (B.augment V a b)^n
 let i:=B.a*(m+1)+n*(a+3)
 let j:=B.b*(m+1)+n*(b+3)
 let hi:P≤I:=le_sup_left
 have h₁:=hx.gain hn hg (B.size_pos hx.prime (B.a*m) (B.b*m))
  (fun _ hu=>h.enlarge hV x hu)
  (fun _ hr _ hv=>h.vacant_product hr hv x)
 apply le_trans h₁
 have h₂:B.size I (B.a*(m+1)) (B.b*(m+1)) +
   finrank E (B.vacant hi i j)≤B.size P i j:=
  (Nat.add_le_add_right (B.size_mono _ (Nat.le_add_right _ _) (Nat.le_add_right _ _)) _).trans_eq
   (B.vacancy hi i j)
 let u:ℚ:=B.size P (B.a*m) (B.b*m)
 have h₃:(finrank E (B.vacant hi i j):ℚ)-u ≤
   (B.size P i j:ℚ)-u-B.onRay I (m+1):=by
  have h':B.onRay I (m+1)+(finrank E (B.vacant hi i j):ℚ)≤B.size P i j:=by
   unfold onRay;exact_mod_cast h₂
  linarith only[h']
 have he:B.rise P (n*(a+3)) (n*(b+3)) (m+1)+B.rise P B.a B.b m =
   (B.size P i j:ℚ)-u:=by
  rw[rise,rise]
  unfold i j u
  rw[Nat.mul_succ B.a,Nat.mul_succ B.b,sub_add_sub_cancel]
 rw[he]
 exact(Odd.pow_le_pow (by decide:Odd 3)).mpr h₃
end Box
end Aster71
end
end
/- AsterDoubled71 -/
section
/-! A doubled graph tile loses one or two outer layers.
The second case recovers one index column across all inner layers. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Census
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.Halyard71
open scoped Classical
local notation "Coord" => Fin 4
variable{B:Box Coord}{a b c d e i j k m n p q r s t u v w:ℕ}
variable{E:Type} [Field E]{F H:MvPolynomial Coord E}
def slab(s v t n:ℕ):=tri (↑(s*(2*n+t))) (↑(v*(2*n+t))) 0
theorem slab_peak(s v t:ℕ):Peak (slab s v t) 3 ((2*(s:ℚ)-v)*(v:ℚ)^2):=by
 have hh:=((Peak.line (2*s-v) (s*t+1-(v:ℚ)*t/2)).mul
  ((Peak.line (2*v) (v*t+2:ℚ)).power 2)).scale (1/4)
 rw[show(2*s-v)*(2*(v:ℚ))^2*(1/4)=(2*s-v)*(v:ℚ)^2 by ring] at hh
 refine hh.replace (Eventually.of_forall (fun n=> ?_))
 unfold slab tri
 push_cast
 ring
structure Doubled(B:Box Coord) (s v:ℕ):Prop where
 wide:v≤ s
 pos:0<v
 first:B.S=four s
 second:B.T=three v
 left:B.a=2*s
 right:B.b=2*v
namespace Doubled
variable(h:Doubled B s v)
include h
theorem raw_bound(hF:F≠0)(hf:H∣F)(hcap:F∈B.frame E a b)
  (h₁:a+c=s*(2*n))(h₂:b+d=v*(2*n)):
  B.onRay (Ideal.span {H}) n+raw s v c d≤(raw s v (s*(2*n)) (v*(2*n)):ℚ):=by
 have hh:=factor_bound hF hf hcap c d
 rw[h₁,h₂,count_raw h.first h.second h.pos,count_raw h.first h.second h.pos] at hh
 rw[Box.onRay,h.left,h.right,mul_comm 2 s,mul_comm 2 v,mul_assoc,mul_assoc]
 exact_mod_cast hh
theorem first_bound(hF:F≠0)(hf:H∣F)(hcap:F∈B.frame E s v)(n:ℕ):
  B.onRay (Ideal.span {H}) (n+1)≤ slab s v 2 n:=by
 have hh:=h.raw_bound hF hf hcap (n:=n+1) (c:=s*(2*n+1)) (d:=v*(2*n+1)) (by ring) (by ring)
 have hs:=slice_cap (Nat.mul_le_mul_right (2*n+2) h.wide)
 rw[Nat.mul_succ 2 n,show 2*n+2=2*n+1+1 by omega,Nat.mul_succ s (2*n+1),
  Nat.mul_succ v (2*n+1),raw_step h.pos,Nat.cast_add,←Nat.mul_succ s,←Nat.mul_succ v] at hh
 exact(le_of_add_le_add_right hh).trans hs
theorem second_bound(hv:1<v)(hF:F≠0)(hf:H∣F)
  (hcap:F∈B.frame E (2*s) (2*v-1))(n:ℕ):
  B.onRay (Ideal.span {H}) (n+1)≤ slab s v 2 n+slab s v 1 n -
   (shell s v*8)*(n:ℚ)^3:=by
 have hh:=h.raw_bound hF hf hcap (n:=n+1) (c:=s*(2*n)) (d:=v*(2*n)+1) (by ring)
  (by rw[←add_assoc,add_right_comm,Nat.sub_add_cancel (by omega)];ring)
 rw[Nat.mul_succ,show 2*n+2=2*n+1+1 by omega,Nat.mul_succ s,Nat.mul_succ v,
  raw_step h.pos,Nat.cast_add] at hh
 have hstep:raw s v (s*(2*n+1)) (v*(2*n+1)) =
   slice (s*(2*n+1)) (v*(2*n+1))+raw s v (s*(2*n)) (v*(2*n)):=by
  rw[Nat.mul_succ,Nat.mul_succ,raw_step h.pos]
 rw[hstep,Nat.cast_add (slice _ _),←Nat.mul_succ s,←Nat.mul_succ v] at hh
 have h₁:=slice_cap (Nat.mul_le_mul_right (2*n+1) h.wide)
 have h₂:=slice_cap (Nat.mul_le_mul_right (2*n+1+1) h.wide)
 have hc:=raw_shell hv h.wide (2*n)
 rw[Nat.cast_mul,Nat.cast_ofNat] at hc
 unfold slab
 rw[show 2*n+2=2*n+1+1 by omega]
 linarith only[hh,h₁,h₂,hc]
end Doubled
end Aster71.Census
end
end
/- AsterProjectExt71 -/
section
/-! Coefficientwise projection after scalar extension. Projection takes
any extended ideal back into the original ideal. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Filter Module Koala73.Geometry Koala73.Loom
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{P I:Ideal (MvPolynomial Coord E)}
 {a b c d e n m l:ℕ}{F G H:MvPolynomial Coord E}
 {u v:MvPolynomial Coord E ⧸ P}
 {V:Submodule E (MvPolynomial Coord E)}
 {U D:Submodule E (MvPolynomial Coord E ⧸ P)}
namespace Extension
variable{L:Type} [Field L][Algebra E L]{R S:MvPolynomial Coord L}
 {W:Submodule L (MvPolynomial Coord L)}{Q:Ideal (MvPolynomial Coord L)}
 {ℓ:L →ₗ[E] E}
local notation "ρ" => MvPolynomial.map (σ:=Coord) (algebraMap E L)
def project(ℓ:L →ₗ[E] E):MvPolynomial Coord L →+ MvPolynomial Coord E where
 toFun R:= .ofCoeff <| Finsupp.mapRange ℓ ℓ.map_zero R.coeff
 map_zero':=by ext a;simp
 map_add' R S:=by ext a;simp
theorem project_coeff(ℓ:L →ₗ[E] E)(R:MvPolynomial Coord L)(a:Coord →₀ ℕ):
  (project ℓ R).coeff a=ℓ (R.coeff a):=rfl
theorem project_mul(ℓ:L →ₗ[E] E)(R:MvPolynomial Coord L)(F:MvPolynomial Coord E):
  project ℓ (R*ρ F)=project ℓ R*F:=by
 ext a
 rw[project_coeff,coeff_mul,coeff_mul,map_sum]
 refine sum_congr rfl fun i _=> ?_
 rw[project_coeff,coeff_map,mul_comm,←Algebra.smul_def,map_smul,smul_eq_mul,mul_comm]
theorem project_smul(ℓ:L →ₗ[E] E)(t:L)(F:MvPolynomial Coord E):
  project ℓ (t•ρ F)=ℓ t•F:=by
 ext a
 rw[project_coeff,coeff_smul,coeff_smul,coeff_map,smul_eq_mul,mul_comm,
  ←Algebra.smul_def,map_smul,smul_eq_mul,smul_eq_mul,mul_comm]
theorem project_ideal(ℓ:L →ₗ[E] E)(hR:R∈P.map ρ):
  project ℓ R∈P:=by
 have h:∀T:MvPolynomial Coord L,project ℓ (T*R)∈P:=by
  refine Submodule.span_induction (hx:=hR)
   (p:=fun R _=> ∀T,project ℓ (T*R)∈P) ?_ ?_ ?_ ?_
  · rintro _ ⟨F,hF,rfl⟩ T
    rw[project_mul]
    exact Ideal.mul_mem_left _ _ hF
  · intro T
    rw[mul_zero,map_zero]
    exact P.zero_mem
  · intro R S _ _ hR hS T
    rw[mul_add,map_add]
    exact P.add_mem (hR T) (hS T)
  · intro T R _ hR S
    rw[smul_eq_mul,←mul_assoc]
    exact hR _
 simpa using h 1
end Extension
end Aster71
end
end
/- AsterExtendRank71 -/
section
/-! An independent list of residue classes remains independent over
the larger field. The rank comparison applies to any smaller extended ideal. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Filter Module Koala73.Geometry Koala73.Loom
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{P I:Ideal (MvPolynomial Coord E)}
 {a b c d e n m l:ℕ}{F G H:MvPolynomial Coord E}
 {u v:MvPolynomial Coord E ⧸ P}
 {V:Submodule E (MvPolynomial Coord E)}
 {U D:Submodule E (MvPolynomial Coord E ⧸ P)}
namespace Extension
variable{L:Type} [Field L][Algebra E L]{R S:MvPolynomial Coord L}
 {W:Submodule L (MvPolynomial Coord L)}{Q:Ideal (MvPolynomial Coord L)}
 {ℓ:L →ₗ[E] E}
local notation "ρ" => MvPolynomial.map (σ:=Coord) (algebraMap E L)
variable{ι:Type} [Fintype ι]{p:ι→MvPolynomial Coord E}
theorem independent(hQ:Q≤P.map ρ)
  (hp:LinearIndependent E (fun i=>Ideal.Quotient.mk P (p i))):
  LinearIndependent L (fun i=>Ideal.Quotient.mk Q (ρ (p i))):=by
 rw[Fintype.linearIndependent_iff] at hp ⊢
 intro c hc i
 by_contra hn
 obtain⟨ℓ,hℓ⟩:=Module.Projective.exists_dual_ne_zero E hn
 apply hℓ
 refine hp (fun i=>ℓ (c i)) ?_ i
 have hh:(∑i,c i•ρ (p i))∈Q:=by
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change Ideal.Quotient.mkₐ L Q (∑i,c i•ρ (p i))=_
  rw[map_sum]
  simp_rw [map_smul]
  exact hc
 have he:=project_ideal ℓ (hQ hh)
 rw[map_sum] at he
 simp_rw [project_smul] at he
 have hz:Ideal.Quotient.mkₐ E P (∑i,ℓ (c i)•p i)=0:=
  Ideal.Quotient.eq_zero_iff_mem.mpr he
 rw[map_sum] at hz
 simp_rw [map_smul] at hz
 exact hz
theorem rank[FiniteDimensional E V][FiniteDimensional L W]
  (hQ:Q≤P.map ρ)(hv:∀f∈V,ρ f∈W):
  Box.imageDim P V≤Box.imageDim Q W:=by
 let D:=V.map (Ideal.Quotient.mkₐ E P).toLinearMap
 let b:=Module.finBasis E D
 have hm (i:Fin (finrank E D)):
   ∃p∈V,Ideal.Quotient.mk P p=(b i).val:=(b i).property
 choose p hp he using hm
 have hi:LinearIndependent E (fun i=>Ideal.Quotient.mk P (p i)):=by
  simp_rw [he]
  exact b.linearIndependent.map' D.subtype (LinearMap.ker_eq_bot.mpr D.subtype_injective)
 have hj:=independent hQ hi
 have hs:Submodule.span L (Set.range (fun i=>Ideal.Quotient.mk Q (ρ (p i)))) ≤
   W.map (Ideal.Quotient.mkₐ L Q).toLinearMap:=by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact⟨_,hv _ (hp i),rfl⟩
 have h:=Submodule.finrank_mono hs
 rw[finrank_span_eq_card hj,Fintype.card_fin] at h
 exact h
theorem frame(B:Box Coord)(hF:F∈B.frame E a b):ρ F∈B.frame L a b:=by
 obtain⟨h₁,h₂⟩:=B.mem_frame.mp hF
 exact B.mem_frame.mpr ⟨h₁.mapped _,h₂.mapped _⟩
theorem size_le(B:Box Coord)(hQ:Q≤P.map ρ)(a b:ℕ):
  B.size P a b≤B.size Q a b:=
 rank (V:=B.frame E a b) (W:=B.frame L a b) hQ (fun _ h=>frame _ h)
theorem weight_same(w:Coord→ℕ)(F:MvPolynomial Coord E):
  weightedTotalDegree w (ρ F)=weightedTotalDegree w F:=by
 have hs:(ρ F).support=F.support:=by
  ext i
  rw[MvPolynomial.mem_support_iff,MvPolynomial.mem_support_iff,coeff_map]
  exact(map_ne_zero_iff _ (algebraMap E L).injective)
 rw[weightedTotalDegree,hs]
 rfl
theorem principal_same(B:Box Coord)(hF:F≠0)(a b:ℕ):
  B.size ((Ideal.span {F}).map ρ) a b=B.size (Ideal.span {F}) a b:=by
 rw[Ideal.map_span,Set.image_singleton]
 have h':ρ F≠0:=fun e=>hF (MvPolynomial.map_injective _ (algebraMap E L).injective
  (e.trans (map_zero ρ).symm))
 by_cases h:a<weightedTotalDegree B.S F∨b<weightedTotalDegree B.T F
 · rw[B.size_zero hF h,B.size_zero h' (by rw[weight_same,weight_same];exact h)]
 push Not at h
 obtain⟨c,rfl⟩:=Nat.exists_eq_add_of_le h.1
 obtain⟨d,rfl⟩:=Nat.exists_eq_add_of_le h.2
 exact Nat.add_right_cancel ((B.size_principal h' (weight_same _ _) (weight_same _ _) c d).trans
  (B.size_principal hF rfl rfl c d).symm)
end Extension
end Aster71
end
end
/- AsterSimplePoint71 -/
section
/-! After passing to a separable closure an irreducible equation with
nonzero last partial admits the required chart. Project the bad locus and
then specialize away from its equation. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Filter Module Koala73.Geometry Koala73.Loom
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{P I:Ideal (MvPolynomial Coord E)}
 {a b c d e n m l:ℕ}{F G H:MvPolynomial Coord E}
 {u v:MvPolynomial Coord E ⧸ P}
 {V:Submodule E (MvPolynomial Coord E)}
 {U D:Submodule E (MvPolynomial Coord E ⧸ P)}
theorem partial_out{i:Coord}(hd:pderiv i H≠0):pderiv i H∉Ideal.span {H}:=by
 intro h
 obtain⟨q,hq⟩:=Ideal.mem_span_singleton.mp h
 have hh:H*q≠0:=hq ▸ hd
 have he:=partial_degree i hd
 rw[hq,totalDegree_mul_of_isDomain (left_ne_zero_of_mul hh) (right_ne_zero_of_mul hh)] at he
 omega
theorem hyper_dim(hp:Prime H):dim (Ideal.span {H})=3:=by
 have h:=natDegree_affineHilbertPolynomial_span_singleton_add_one hp.ne_zero
  (Ideal.isPrime_span_singleton_of_prime hp).ne_top
 rw[Nat.card_eq_fintype_card,Fintype.card_fin] at h
 exact Nat.succ.inj h
namespace Projection
variable{x:Coord→E}
theorem projected_bad(hp:Prime H)(hd:pderiv 3 H≠0):
  ∃f:MvPolynomial (Fin 3) E,lower E f≠0 ∧
   lower E f∈Ideal.span {H}⊔Ideal.span {pderiv 3 H}:=by
 let I:=Ideal.span {H}⊔Ideal.span {pderiv 3 H}
 have he:dim I≤2:=
  (cut_drop (Ideal.isPrime_span_singleton_of_prime hp) (partial_out hd)).trans_eq
   (by rw[hyper_dim hp])
 have h:dim (base I)≤2:=(natDegree_affineHilbertPolynomial_le_of_injective _
  (inclusion_inj I)).trans he
 have hn:base I≠ ⊥ := by
  intro h'
  rw[h',dim,natDegree_affineHilbertPolynomial_bot,Nat.card_eq_fintype_card,Fintype.card_fin] at h
  omega
 obtain⟨f,hf,hf'⟩:∃f∈base I,f≠0:=by
  by_contra! hh
  exact hn (eq_bot_iff.mpr (fun f hf=>Ideal.mem_bot.mpr (hh f hf)))
 exact⟨f,(map_ne_zero_iff _ (rename_injective Fin.castSucc (Fin.castSucc_injective 3))).mpr
  hf',hf⟩
theorem vary_lower(x:Coord→E)(f:MvPolynomial (Fin 3) E):
  vary (eval x) (lower E f)=Polynomial.C (eval x (lower E f)):=by
 induction f using MvPolynomial.induction_on with
 | C c=>simp[lower,vary_C]
 | add a b ha hb=>rw[map_add,map_add,map_add,map_add,ha,hb]
 | mul_X f i hf=>
  rw[map_mul,map_mul,map_mul,map_mul,hf]
  congr 1
  have hi:i.castSucc≠3:=by fin_cases i<;>decide
  simp[lower,vary_X,line,hi]
theorem vary_eval(x:Coord→E)(t:E)(H:MvPolynomial Coord E):
  Polynomial.eval t (vary (eval x) H)=eval (Function.update x 3 t) H:=by
 induction H using MvPolynomial.induction_on with
 | C c=>simp[vary_C]
 | add a b ha hb=>rw[map_add,Polynomial.eval_add,map_add,ha,hb]
 | mul_X f i hf=>
  rw[map_mul,Polynomial.eval_mul,map_mul,hf]
  by_cases hi:i=3
  · subst i;simp[vary_X,line]
  simp[vary_X,line,hi]
theorem simple_point[Infinite E][IsSepClosed E](hp:Prime H)(hd:pderiv 3 H≠0):
  ∃x:Coord→E,Marked (Ideal.span {H}) x:=by
 obtain⟨f,hf,hf'⟩:=projected_bad hp hd
 obtain⟨x,hx⟩:∃x:Coord→E,eval x (lower E f*pderiv 3 H)≠0:=by
  by_contra! h
  exact mul_ne_zero hf hd (MvPolynomial.funext (fun x=>(h x).trans (map_zero _).symm))
 rw[map_mul] at hx
 have h₀:=left_ne_zero_of_mul hx
 have h₁:=right_ne_zero_of_mul hx
 obtain⟨a,ha,b,hb,he⟩:=Submodule.mem_sup.mp hf'
 obtain⟨p,rfl⟩:=Ideal.mem_span_singleton.mp ha
 obtain⟨q,rfl⟩:=Ideal.mem_span_singleton.mp hb
 let g:=vary (eval x) H
 have hd':Polynomial.derivative g≠0:=by
  unfold g
  rw[diff]
  intro h
  exact h₁ (by rw[←recover (eval x) (pderiv 3 H),h,Polynomial.eval_zero])
 have hsep:g.Separable:=by
  let v:=Polynomial.C (eval x (lower E f))⁻¹
  refine⟨v*vary (eval x) p,v*vary (eval x) q,?_⟩
  have h:=congrArg (vary (eval x)) he
  rw[map_add,map_mul,map_mul,vary_lower,←diff] at h
  unfold g
  rw[mul_assoc,mul_assoc,←mul_add,mul_comm _ (vary (eval x) H),
   mul_comm _ (Polynomial.derivative _),h]
  unfold v
  rw[←map_mul,inv_mul_cancel₀ h₀,map_one]
 have hdg:g.degree≠0:=by
  intro h
  apply hd'
  have hh:g.natDegree=0:=Nat.eq_zero_of_le_zero
   (Polynomial.natDegree_le_iff_degree_le.mpr (by simp[h]))
  rw[Polynomial.eq_C_of_natDegree_eq_zero hh,Polynomial.derivative_C]
 obtain⟨t,ht⟩:=IsSepClosed.exists_root g hdg hsep
 refine⟨Function.update x 3 t,marked hp ?_ ?_⟩
 · rw[←vary_eval];exact ht
 rw[←vary_eval,←diff]
 exact hsep.eval₂_derivative_ne_zero (RingHom.id E) ht
end Projection
end Aster71
end
end
/- AsterGraphVolume71 -/
section
/-! Graph coefficients at the doubled scale, divided by eight
after multiplying by the threefold factorial. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Census
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.Halyard71
open scoped Classical
local notation "Coord" => Fin 4
variable{B:Box Coord}{a b c d e i j k m n p q r s t u v w:ℕ}
variable{E:Type} [Field E]{F H:MvPolynomial Coord E}{G:Graph E}
def firstCost(s v:ℚ):=(6*s*v^2-3*v^3)/4
def secondCost(s v:ℚ):=(4*s*v^2+(2*v-1)*(4*s*v-3*v^2))/4
namespace Doubled
variable(h:Doubled B s v)
include h
theorem first_cost(hc:G.Component H)(ha:G.a=0):
  coeff (B.chart E) (Ideal.span {H}) 3*6/8≤firstCost s v:=by
 have hf:H∣MvPolynomial.X 3:=by
  have hh:=hc.factor
  rw[Graph.eqn,ha,zero_mul,add_zero] at hh
  exact(hc.prime.dvd_or_dvd hh).resolve_left fun h=>hc.unit (Ideal.mem_span_singleton.mpr h)
 have hx:MvPolynomial.X 3∈B.frame E s v:=by
  rw[B.mem_frame,h.first,h.second]
  exact⟨WeightCap.var _,WeightCap.var _⟩
 have hl:=((B.ray (hyper_dim hc.prime).le).shift 1).compare (slab_peak s v 2)
  (Eventually.of_forall (h.first_bound (MvPolynomial.X_ne_zero _) hf hx))
 unfold firstCost
 linarith only[hl]
theorem eqn_frame(hb:G.Bounded s v)(hv:3≤v):
  G.eqn∈B.frame E (2*s) (2*v-1):=by
 have hs:=h.wide
 have hA:WeightCap (four s) s G.A:=G.lower.reweight (WeightCap.of_total hb.degA)
  (fun i hi=>by fin_cases i<;>first | rfl | contradiction)
 have hQ:WeightCap (four s) (s+1) G.Q:=G.fixed.reweight (WeightCap.of_total hb.degQ)
  (fun i hi=>by fin_cases i<;>first | rfl | contradiction)
 have hA':WeightCap (three v) (v-1) G.A:=G.lower.reweight hb.indA
  (fun i hi=>by fin_cases i<;>first | rfl | contradiction)
 have hQ':WeightCap (three v) (v+2) G.Q:=G.fixed.reweight hb.indQ
  (fun i hi=>by fin_cases i<;>first | rfl | contradiction)
 have hx:WeightCap (four s) s (MvPolynomial.X 3:MvPolynomial Coord E):=WeightCap.var 3
 have hx':WeightCap (three v) v (MvPolynomial.X 3:MvPolynomial Coord E):=WeightCap.var 3
 have ha:WeightCap (four s) (s-1) G.a:=hA.pd 2
 have ha':WeightCap (three v) (v-1-2) G.a:=hA'.pd 2
 rw[B.mem_frame,h.first,h.second]
 exact⟨((hA.mul hx).mono (by omega)).add ((ha.mul hQ).mono (by omega)),
  ((hA'.mul hx').mono (by omega)).add ((ha'.mul hQ').mono (by omega))⟩
theorem second_cost(hc:G.Component H)(hb:G.Bounded s v)(hv:3≤v):
  coeff (B.chart E) (Ideal.span {H}) 3*6/8≤ secondCost s v:=by
 have hn:G.eqn≠0:=by
  intro he
  apply hc.unit
  rw[←G.pd_eqn,he,map_zero];exact Ideal.zero_mem _
 have hh:=((slab_peak s v 2).sum (slab_peak s v 1)).sub
  ((Peak.linear.power 3).scal (shell s v*8))
 have hl:=((B.ray (hyper_dim hc.prime).le).shift 1).compare hh
  (Eventually.of_forall (h.second_bound (by omega) hn hc.factor (h.eqn_frame hb hv)))
 unfold shell at hl
 unfold secondCost
 linarith only[hl]
end Doubled
end Aster71.Census
end
end
/- AsterGraphCount71 -/
section
/-! A regular graph sample bound using the two explicit numerical
degrees in the last coordinate. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:Rate}{W:Coord→ℕ}{l:ℕ}
variable{D:Ideal (MvPolynomial Coord E)}{G:Graph E}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 {i₀:Coord} [Infinite E]
namespace Graph
open MvPolynomial
theorem Bounded.high(h:G.Bounded s v₀)(ha:G.a≠0):3≤v₀:=by
 have h₂:(2:Coord)∈G.A.vars:=by
  by_contra hh
  exact ha (pderiv_eq_zero_of_notMem_vars hh)
 obtain⟨x,hx,hx'⟩:=coord_term h₂
 obtain⟨y,rfl⟩:=lower_term hx'
 have he:=h.indA _ hx
 rw[map_add,Finsupp.weight_single,one_smul] at he
 change _+2≤v₀-1 at he
 omega
open Census
theorem regular_count[CharP E 2130706433]
  (hp:PhysicalBase k d ι n)
  (hj:JetData f ι (ν Polynomial.X) d j₀ T 3 n)
  (hr:r.Valid b.d)(hb:G.Bounded s v₀)(hs:s≤19)(hv:v₀≤4)
  (he:∀z∈T,eval (j₀ z) G.law=0)
  (ha:∀z∈T,eval (j₀ z) G.A≠0)
  (hshort:ShortEq k G.law)
  (h₁:firstCost s v₀≤e)
  (h₂:G.a≠0→3≤v₀→secondCost s v₀≤e):
  (T.card:ℚ)≤568500000000000*e:=by
 rcases T.eq_empty_or_nonempty with ht|⟨z,hz⟩
 · have h₀:(v₀:ℚ)≤ s:=by exact_mod_cast hb.wide
   have hn:0≤e:=le_trans (by
    unfold firstCost
    linarith only[mul_le_mul_of_nonneg_right h₀ (sq_nonneg (v₀:ℚ)),
     (show(0:ℚ)≤(v₀:ℚ)^3 by positivity)]) h₁
   rw[ht,card_empty,Nat.cast_zero]
   positivity
 have hd:∀y∈T,eval (G.point (j₀ y)) G.A≠0:=by
  intro y hy
  rw[G.keep G.lower];exact ha y hy
 obtain⟨R,hR⟩:=component (G.eval_eqn (he _ hz)) (hd _ hz)
 let B₀:=graphBox s v₀ hb.pos hb.wide
 have hh:Doubled B₀ s v₀:=⟨hb.wide,hb.pos,rfl,rfl,rfl,rfl⟩
 have hc:Board k b ι d (G.point ∘ j₀) T n r G B₀ s v₀ R:=
  ⟨hp,G.jet hj,hr,hb,hs,hv,rfl,rfl,le_rfl,le_rfl,
   fun y hy=>G.regular (hj.aligned _ hy) (he _ hy) (ha _ hy),
   fun y hy=>hR.sites (G.eval_eqn (he _ hy)) (hd _ hy),hR,hshort⟩
 have hl:coeff (B₀.chart E) (Ideal.span {R}) 3*6/8≤e:=by
  by_cases hx:G.a=0
  · exact(hh.first_cost hR hx).trans h₁
  exact(hh.second_cost hR hb (hb.high hx)).trans (h₂ hx (hb.high hx))
 linarith only[hc.count,hl]
end Graph
end Aster71
end
end
/- AsterGraphDecomp71 -/
section
/-! A scalar law of index below six is a linear graph in the last coordinate. -/
set_option maxHeartbeats 1050000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E F:Type} [Field E][Field F]{d:Derivation ℤ E E}
 {φ:MvPolynomial Coord E →+* F}{δ:Derivation ℤ F F}{M:Motion E Coord}
 {n b s v l w p:ℕ}{Q:MvPolynomial Coord E}{x:Coord→E}{i:Coord}
 {f:Family}{ι:K →+* E}{u:E}{j:K→ Coord→E}
 {T S:Finset K}{B:Box Coord}{r:Rate}{basis:f.Basis}
 {P:Ideal (MvPolynomial Coord E)}
theorem active_of_cap(h:WeightCap Fin.val i.val Q):active Q i:=by
 intro j hj
 obtain⟨x,hx,hx'⟩:=coord_term hj
 obtain⟨y,rfl⟩:=lower_term hx'
 have he:=h _ hx
 rw[map_add,Finsupp.weight_single,one_smul] at he
 exact(Nat.le_add_left ..).trans he
theorem lower_of_cap(h:WeightCap Fin.val 5 Q)(hd:pderiv 3 Q=0):active Q 2:=by
 intro i hi
 by_contra hn
 have h₃:i=3:=by fin_cases i<;>first | rfl | contradiction
 subst i
 obtain⟨x,hx,hx'⟩:=coord_term hi
 obtain⟨y,rfl⟩:=lower_term hx'
 have he:=h _ hx
 rw[map_add,Finsupp.weight_single,one_smul] at he
 have hh:Fin.val=three 3:=by
  ext i
  fin_cases i<;>rfl
 rw[hh,three_fee] at he
 change _+3≤5 at he
 have ht:y 3=0:=by omega
 apply mem_support_iff.mp hx
 have hc:=congrArg (fun f:MvPolynomial Coord E=>f.coeff y) hd
 simp[coeff_pderiv,ht] at hc
 exact hc
theorem graph_decomp(h:Law Q 3 b (v+2))(hv:0<v)(hv':v≤3)
  (hs:v≤ s)(hb:b≤ s+1):
  ∃G:Graph E,G.law=Q∧G.Bounded s v:=by
 let A:=pderiv 3 Q
 let C₀:=Q-A*MvPolynomial.X 3
 have hi:WeightCap Fin.val (v-1) A:=by
  have h':=h.index.pd 3
  change WeightCap Fin.val (v+2-3) A at h'
  exact h'.mono (by omega)
 have hA:active A 2:=active_of_cap (hi.mono (show v-1≤2 by omega))
 have hA':active (pderiv 2 A) 0:=active_of_cap ((hi.pd 2).mono (show v-1-2≤0 by omega))
 have he:WeightCap Fin.val (v+2) C₀:=
  h.index.sub ((hi.mul (WeightCap.var 3)).mono (show v-1+3≤v+2 by omega))
 have hd:active C₀ 2:=lower_of_cap (he.mono (by omega)) (by
  rw[show C₀=Q-A*MvPolynomial.X 3 from rfl,map_sub,pderiv_mul,hA.silent Dp]
  simp[A])
 have ho:A.totalDegree≤ s:=
  total_of_cap (((WeightCap.of_total h.ordinary).pd 3).mono (show b-1≤ s by omega))
 have hc:C₀.totalDegree≤ s+1:=
  total_of_cap (((WeightCap.of_total h.ordinary).mono hb).sub
   ((WeightCap.of_total ho).mul (WeightCap.var 3)))
 let G:Graph E:=⟨A,C₀,hA,hd,hA'⟩
 exact⟨G,add_sub_cancel _ _,hv,hs,ho,hc,hi,he⟩
end Aster71
end
end
/- AsterExtensionGain71 -/
section
/-! A rational smooth point after any field extension suffices for
the product bound in the original coordinate ring. No smooth sample is required. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Filter Module Koala73.Geometry Koala73.Loom
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{P I:Ideal (MvPolynomial Coord E)}
 {a b c d e n m l:ℕ}{F G H:MvPolynomial Coord E}
 {u v:MvPolynomial Coord E ⧸ P}
 {V:Submodule E (MvPolynomial Coord E)}
 {U D:Submodule E (MvPolynomial Coord E ⧸ P)}
namespace Extension
variable{L:Type} [Field L][Algebra E L]{R S:MvPolynomial Coord L}
 {W:Submodule L (MvPolynomial Coord L)}{Q:Ideal (MvPolynomial Coord L)}
 {ℓ:L →ₗ[E] E}
local notation "ρ" => MvPolynomial.map (σ:=Coord) (algebraMap E L)
variable{B:Box Coord}{x:Coord→ L}
open Box
theorem growth(h:Standard B)(hF:F≠0)
  (hx:Marked ((Ideal.span {F}).map ρ) x)
  (hV:V≤B.frame E a b)
  (hg:0< imageDim (Ideal.span {F}) V)(hn:0<n)(m:ℕ):
  27*(B.onRay (Ideal.span {F}) m)^2*imageDim (Ideal.span {F}) V*(n:ℚ)^3 ≤
   (B.rise (Ideal.span {F}) (n*(a+3)) (n*(b+3)) (m+1) +
    B.rise (Ideal.span {F}) B.a B.b m -
    B.onRay (Ideal.span {F}⊔generated (B.augment V a b)^n) (m+1))^3:=by
 let W:=B.frame L a b⊓((generated V).map ρ).restrictScalars L
 have hW:W≤B.frame L a b:=inf_le_left
 have _:=Submodule.finiteDimensional_of_le hV
 have _:=Submodule.finiteDimensional_of_le hW
 have hh:=rank (P:=Ideal.span {F}) (Q:=(Ideal.span {F}).map ρ)
  (V:=V) (W:=W) le_rfl (fun _ hv=>
   ⟨frame B (hV hv),Ideal.mem_map_of_mem _ (Ideal.subset_span hv)⟩)
 have hk:generated (B.augment W a b)≤(generated (B.augment V a b)).map ρ:=by
  have h₀:generated V≤generated (B.augment V a b):=
   Ideal.span_mono (h.includes hV)
  have h₁:generated W≤(generated V).map ρ:=
   Ideal.span_le.mpr (fun _ hp=>hp.2)
  have h₂:generated (B.augment W a b)≤generated W:=
   Ideal.span_le.mpr (fun _ hp=>hp.2)
  exact h₂.trans (h₁.trans (Ideal.map_mono h₀))
 have hi:(Ideal.span {F}).map ρ⊔generated (B.augment W a b)^n ≤
   (Ideal.span {F}⊔generated (B.augment V a b)^n).map ρ:=by
  rw[Ideal.map_sup,Ideal.map_pow]
  exact sup_le_sup_left (Ideal.pow_right_mono hk _) _
 have hs:=size_le B hi (B.a*(m+1)) (B.b*(m+1))
 have h₃:=h.growth hx hW (hg.trans_le hh) hn m
 simp only[onRay,rise,principal_same B hF] at h₃
 refine le_trans ?_ (h₃.trans ((Odd.pow_le_pow (by decide:Odd 3)).mpr
  (sub_le_sub_left (Nat.cast_le.mpr hs) _)))
 exact mul_le_mul_of_nonneg_right
  (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hh) (by positivity)) (by positivity)
end Extension
structure Accessible(P:Ideal (MvPolynomial Coord E)):Prop where
 prime:P.IsPrime
 principal:∃F≠0,P=Ideal.span {F}
 point:∃(L:Type) (_:Field L) (_:Algebra E L) (x:Coord→ L),
  Marked (P.map (MvPolynomial.map (algebraMap E L))) x
theorem Accessible.growth{B:Box Coord}
  (hx:Accessible P)(h:B.Standard)(hV:V≤B.frame E a b)
  (hg:0<Box.imageDim P V)(hn:0<n)(m:ℕ):
  27*(B.onRay P m)^2*Box.imageDim P V*(n:ℚ)^3 ≤
   (B.rise P (n*(a+3)) (n*(b+3)) (m+1) +
    B.rise P B.a B.b m -
    B.onRay (P⊔generated (B.augment V a b)^n) (m+1))^3:=by
 obtain⟨F,hF,rfl⟩:=hx.principal
 obtain⟨L,hL,hE,x,hx⟩:=hx.point
 exact Extension.growth h hF hx hV hg hn m
end Aster71
end
end
/- AsterCharges71 -/
section
/-! Separation of uniform fixed charges and variable moving charges.
The two weights are arbitrary positive integral rescalings, so that
we can optimize over all rational thresholds later. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise
variable{E σ τ J:Type} [Field E][Finite σ][Finite τ]
 {P I:Ideal (MvPolynomial σ E)}{g:MvPolynomial σ E}
 {T:Finset J}{u:J→σ→E}{w v:J→ℕ}
 {d l:ℕ}{c b:ℚ}{B:Embedding E σ τ}
variable{A C K W:Ideal (MvPolynomial σ E)}{f:MvPolynomial σ E}{m n r:ℕ}
 {V:Submodule E (MvPolynomial σ E)}
theorem RateCap.scale(h:RateCap B I T u w d b)(r:ℕ):
  RateCap B I T u (fun z=>r*w z) d (r*b):=by
 intro P hi hp hd
 rw[load_scale,mul_assoc]
 exact cap_scale (h P hi hp hd) r
theorem RateCap.weight(h:RateCap B I T u w d b)(hw:∀z∈T,v z≤w z):
  RateCap B I T u v d b:=
 fun P hi hp hd=>cap_mono (h P hi hp hd) (load_mono hw) le_rfl
namespace Moving
variable(p:Moving P V d)
theorem surface(hd:0<d)(h:RateCap B P T u w d c)(hc:0≤c)
  [Infinite E]:
  Cap (load p.support T u w) d (c*coeff B p.fixed d):=by
 refine RateCap.fixed (h.restrict (le_sup_left.trans le_sup_left)) hc hd p.dim_support p.order
  (p.annihilates.trans le_sup_left) ?_
 intro I hi hp he hk
 have hg:p.g^p.m∈I:=hi (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
 exact p.avoids B hk hp he (hp.mem_of_pow_mem _ hg)
theorem residual(hd:1<d)(h:RateCap B P T u (fun _=>1) (d-1) b)
  (hb:0≤b)(hc:Allowed B p.g c)(hv:∀z∈T,p.g∈P⊔thick (u z) (v z)):
  RateCap B p.moving T u v d (b*c):=by
 intro I hi hp he
 have hP:P≤I:=le_sup_left.trans (Ideal.le_colon.trans hi)
 simpa only[one_mul] using h.cut hb hd hP hp he (p.avoids B hi hp he) hc
  (fun z hz=>sup_le_sup_right hP _ (hv z hz))
theorem charge[Infinite E]{a:ℚ}{q r:ℕ}
  (hd:1<d)(hs:RateCap B P T u (fun _=>1) d a)
  (ht:RateCap B P T u (fun _=>1) (d-1) b)
  (ha:0≤a)(hb:0≤b)(hc:0≤c)(hG:Allowed B p.g c)
  (hv:∀z∈T,p.g∈P⊔thick (u z) (v z))
  (hw:∀z∈T,w z≤q)(hw':∀z∈T,w z≤r*v z):
  Cap (load p.first T u w) d (q*a*coeff B p.fixed d+r*(b*c)*coeff B p.moving d):=by
 have h₁:=p.surface (by omega) ((hs.scale q).weight (v:=w) (by simpa using hw)) (by positivity)
 have h₂:=(((p.residual hd ht hb hG hv).scale r).weight hw').all
  (by positivity) (by omega) p.dim_moving
 exact Cap.plus (load_subadd (p.g^p.m)) h₁ h₂ le_rfl
theorem parent[Infinite E]{a:ℚ}{q r:ℕ}
  (hd:1<d)(hs:RateCap B P T u (fun _=>1) d a)
  (ht:RateCap B P T u (fun _=>1) (d-1) b)
  (ha:0≤a)(hb:0≤b)(hc:0≤c)(hG:Allowed B p.g c)
  (hv:∀F∈V,∀z∈T,F∈P⊔thick (u z) (v z))
  (hw:∀z∈T,w z≤q)(hw':∀z∈T,w z≤r*v z):
  Cap (load P T u (fun z=>w z*v z)) (d+1)
   ((q*a*coeff B p.fixed d+r*(b*c)*coeff B p.moving d)/((d+1:ℕ):ℚ)):=by
 refine load_cut (hv _ p.f_mem) (by omega)
  (p.charge hd hs ht ha hb hc hG (hv _ p.g_mem) hw hw') ?_
 rw[mul_div_cancel₀ _ (by positivity)]
end Moving
end Aster71
end
end
/- AsterDeficit71 -/
section
/-! The cubic section deficit. One comparison takes the coefficient
of the tile parameter, the next the coefficient of the power parameter. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Filter Module Koala73.Geometry Koala73.Loom
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{P I:Ideal (MvPolynomial Coord E)}
 {a b c d e n m l:ℕ}{F G H:MvPolynomial Coord E}
 {u v:MvPolynomial Coord E ⧸ P}
 {V:Submodule E (MvPolynomial Coord E)}
 {U D:Submodule E (MvPolynomial Coord E ⧸ P)}
namespace Box
variable{B:Box Coord}{x:Coord→E}{s t:ℕ}
open BM
variable{M R:ℚ}{p:Moving P (B.augment V a b) 2}
theorem Standard.mixed_power(h:Standard B)(hx:Accessible P)
  (hP:dim P=3)(hV:V≤B.frame E a b)
  (hg:0< imageDim P V)
  (hm:Mixed B P (a+3) (b+3) M)(hr:Mixed B P B.a B.b R)
  (hn:0<n)(hi:dim (P⊔generated (B.augment V a b)^n)≤2):
  27*(coeff (B.chart E) P 3)^2*imageDim P V*(n:ℚ)^3 ≤
   ((n:ℚ)*M+R-coeff (B.chart E) (P⊔generated (B.augment V a b)^n) 2)^3:=by
 have h₁:=(((((B.ray hP.le).power 2).scal 27).scale (imageDim P V)).scale ((n:ℚ)^3))
 have h₂:=hr 1
 rw[one_mul,one_mul,Nat.cast_one,one_mul] at h₂
 have h₃:=((((hm n).shift 1).sum h₂).sub ((B.ray hi).shift 1)).power 3
 exact h₁.compare h₃ (Eventually.of_forall (hx.growth h hV hg hn))
theorem Standard.deficit(h:Standard B)(hx:Accessible P)
  (hP:dim P=3)(hV:V≤B.frame E a b)
  (hg:0< imageDim P V)
  (hm:Mixed B P (a+3) (b+3) M)(hr:Mixed B P B.a B.b R)
  (p:Moving P (B.augment V a b) 2):
  27*(coeff (B.chart E) P 3)^2*imageDim P V ≤
   (M-coeff (B.chart E) p.fixed 2)^3:=by
 let N:=p.m+1
 let D:=27*(coeff (B.chart E) P 3)^2*imageDim P V
 let Z₀:=coeff (B.chart E) p.fixed 2
 have h₀ (j:ℕ):D*((j:ℚ)+N)^3≤((M-Z₀)*(j:ℚ)+(M*N+R))^3:=by
  let n:=N+j
  have hn:0<n:=by unfold n N;omega
  have h₁:p.f^n∉P:=fun h'=>p.proper (hx.prime.mem_of_pow_mem _ h')
  have h₂:P⊔Ideal.span {p.f^n}≤P⊔generated (B.augment V a b)^n:=
   sup_le_sup_left ((Ideal.span_singleton_le_iff_mem _).mpr
    (Ideal.pow_mem_pow (Ideal.subset_span p.f_mem) _)) _
  have h₃:=(natDegree_affineHilbertPolynomial_le_of_le h₂).trans
   ((cut_drop hx.prime h₁).trans_eq (show dim P-1=2 by omega))
  have h₄:=p.growth (B.chart E) hx.prime hP j
  have he:(j:ℚ)+N=(n:ℚ):=by rw[←Nat.cast_add,add_comm j N]
  rw[he]
  refine(h.mixed_power hx hP hV hg hm hr hn h₃).trans
   ((Odd.pow_le_pow (by decide:Odd 3)).mpr ?_)
  rw[←he]
  unfold Z₀
  change (j:ℚ)*coeff (B.chart E) p.fixed 2 ≤
   coeff (B.chart E) (P⊔generated (B.augment V a b)^n) 2 at h₄
  linarith only[h₄]
 have h₅:=((Peak.line 1 (N:ℚ)).power 3).scal D
 have h₆:=(Peak.line (M-Z₀) (M*N+R)).power 3
 simpa only[one_mul,one_pow,mul_one] using
  h₅.compare h₆ (Eventually.of_forall (fun j=>by simpa only[one_mul] using h₀ j))
theorem Standard.total(h:Standard B)
  (hp:P.IsPrime)(hd:dim P=3)
  (hm:Mixed B P (a+3) (b+3) M)(p:Moving P (B.augment V a b) 2):
  coeff (B.chart E) p.fixed 2+coeff (B.chart E) p.moving 2≤M:=
 p.total.trans (hm.price hp hd p.proper p.f_mem.1)
end Box
end Aster71
end
end
/- AsterClip71 -/
section
/-! Integral weights truncate each sample's contact order. Optimizing
with a rational threshold incurs the exact square-root allowance. -/
set_option maxHeartbeats 850000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial Filter Finset
variable{a b c t:ℚ}{d e m n k:ℕ}{f g h:ℕ→ℚ}
variable{ι:Type}{S:Finset ι}{u v:ι→ℕ}{A B ε:ℚ}
theorem clipped_cost(q r t l:ℕ):
  4*r*q*((t*l:ℕ):ℚ)≤4*r*((min q (r*t)*t*l:ℕ):ℚ)+(q:ℚ)^2*l:=by
 by_cases h:q≤r*t
 · rw[min_eq_left h]
   push_cast
   nlinarith only[show 0≤(q:ℚ)^2*l by positivity]
 rw[min_eq_right (le_of_not_ge h)]
 push_cast
 nlinarith only[show 0≤((q:ℚ)-2*r*t)^2*l by positivity]
theorem clipped_sum(q r:ℕ):
  4*r*q*((∑i∈S,v i*u i:ℕ):ℚ) ≤
   4*r*((∑i∈S,min q (r*v i)*v i*u i:ℕ):ℚ)+(q:ℚ)^2*((∑i∈S,u i:ℕ):ℚ):=by
 rw[Nat.cast_sum,Nat.cast_sum,Nat.cast_sum,mul_sum,mul_sum,mul_sum,←sum_add_distrib]
 exact sum_le_sum fun i _=>clipped_cost q r _ _
theorem clip_target{N:ℕ}(hN:0<N)(hε:0<ε):
  ∃q r:ℕ,0<q∧0<r∧(q:ℚ)*N=2*r*ε:=by
 have hn:=Rat.num_pos.mpr hε
 have he:(ε.num.natAbs:ℤ)=ε.num:=Int.natAbs_of_nonneg hn.le
 refine⟨2*ε.num.natAbs,ε.den*N,by have hh:=Int.natAbs_pos.mpr hn.ne';omega,
  Nat.mul_pos ε.den_pos hN,?_⟩
 have hc:(ε.num.natAbs:ℚ)=ε*ε.den:=by
  rw[←Int.cast_natCast,he]
  exact((div_eq_iff (by exact_mod_cast ε.den_ne_zero:(ε.den:ℚ)≠0)).mp ε.num_div_den)
 rw[Nat.cast_mul,Nat.cast_mul,hc]
 push_cast
 ring
theorem clip_optimized(hN:0 < ∑i∈S,u i)(hε:0<ε)
  (hB:B*((∑i∈S,u i:ℕ):ℚ)≤ε^2)
  (h:∀q r:ℕ,((∑i∈S,min q (r*v i)*v i*u i:ℕ):ℚ)≤q*A+r*B):
  ((∑i∈S,v i*u i:ℕ):ℚ)≤A+ε:=by
 let N:=(∑i∈S,u i:ℕ)
 obtain⟨q,r,hq,hr,he⟩:=clip_target hN hε
 have h₀:(r:ℚ)*B≤(q:ℚ)*ε/2:=by
  apply le_of_mul_le_mul_right _ (show(0:ℚ)<N by exact_mod_cast hN)
  have hmul:=mul_le_mul_of_nonneg_left hB (show 0≤(r:ℚ) by positivity)
  unfold N
  linarith only[hmul,congrArg (· * ε) he]
 apply le_of_mul_le_mul_left _ (show(0:ℚ)<4*r*q by positivity)
 have h₁:=mul_le_mul_of_nonneg_left ((h q r).trans (add_le_add_right h₀ _))
  (show(0:ℚ)≤4*r by positivity)
 linarith only[clipped_sum (S:=S) (u:=u) (v:=v) q r,h₁,congrArg (· * (q:ℚ)) he]
end Aster71
end
end
/- AsterScene71 -/
section
/-! The two-cap section bound with arbitrary local orders and an
exact rational error term. All degrees and prices use the tile embedding. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Filter Module Koala73.Geometry Koala73.Loom
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{P I:Ideal (MvPolynomial Coord E)}
 {a b c d e n m l:ℕ}{F G H:MvPolynomial Coord E}
 {u v:MvPolynomial Coord E ⧸ P}
 {V:Submodule E (MvPolynomial Coord E)}
 {U D:Submodule E (MvPolynomial Coord E ⧸ P)}
namespace Box
variable{B:Box Coord}{x:Coord→E}{s t:ℕ}
open BM
variable{J:Type}{T:Finset J}{j:J→ Coord→E}{w v:J→ℕ}
 {A C L M R Y₀ ε:ℚ}
theorem frame_allowed(h:F∈B.frame E a b)
  (hc:0≤C)(ha:(a:ℚ)≤C*B.a)(hb:(b:ℚ)≤C*B.b):
  Allowed (B.chart E) F C:=by
 let l:=C.den
 let k:=C.num.natAbs
 have hl:0<l:=C.den_pos
 have he:(k:ℚ)=l*C:=by
  have he':(C.num.natAbs:ℤ)=C.num:=Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hc)
  unfold k l
  rw[mul_comm,←Int.cast_natCast,he']
  exact((div_eq_iff (by exact_mod_cast C.den_ne_zero:(C.den:ℚ)≠0)).mp C.num_div_den)
 have hh {a b:ℕ} (h:(a:ℚ)≤C*b):l*a≤b*k:=by
  have h':=mul_le_mul_of_nonneg_left h (show 0≤(l:ℚ) by positivity)
  rw[←mul_assoc,←he,mul_comm (k:ℚ)] at h'
  exact_mod_cast h'
 obtain⟨h₁,h₂⟩:=B.mem_frame.mp h
 exact⟨l,k,hl,B.lift ((h₁.pow l).mono (hh ha)) ((h₂.pow l).mono (hh hb)),he.le⟩
structure Scene(B:Box Coord) (H:MvPolynomial Coord E) (T:Finset J)
  (j:J→ Coord→E)(w:J→ℕ)(A C:ℚ):Prop where
 prime:Prime H
 standard:B.Standard
 orders:∀z∈T,H∈thick (j z) (w z)
 weight:0 < ∑z∈T,w z
 fixed:RateCap (B.chart E) (Ideal.span {H}) T j (fun _=>1) 2 A
 mobile:RateCap (B.chart E) (Ideal.span {H}) T j (fun _=>1) 1 C
 fixed_nonneg:0≤A
 mobile_nonneg:0≤C
namespace Scene
variable(h:Scene B H T j w A C)
include h
theorem hp:(Ideal.span {H}).IsPrime:=Ideal.isPrime_span_singleton_of_prime h.prime
theorem dimension:dim (Ideal.span {H})=3:=by
 have hh:=natDegree_affineHilbertPolynomial_span_singleton_add_one h.prime.ne_zero h.hp.ne_top
 rw[Nat.card_eq_fintype_card,Fintype.card_fin] at hh
 exact Nat.succ.inj hh
theorem proper(hn:F∉Ideal.span {H})(hF:F∈B.frame E a b)
  (hm:Mixed B (Ideal.span {H}) a b M)
  (hv:∀z∈T,F∈Ideal.span {H}⊔thick (j z) (v z)):
  ((∑z∈T,v z*w z:ℕ):ℚ)≤2*A*M:=by
 have hd:dim (Ideal.span {H}⊔Ideal.span {F})≤2:=
  (cut_drop h.hp hn).trans_eq (by rw[h.dimension])
 have hc:=h.fixed.bound h.fixed_nonneg Dp le_sup_left hd
  (mul_le_mul_of_nonneg_left (hm.price h.hp h.dimension hn hF) h.fixed_nonneg)
 have hl:=load_cut hv (d:=3) (b:=A*M/3) Dp hc
  (by norm_num;linarith)
 have hh:=cap_order (by simp) h.orders hl
 simp only[one_mul] at hh
 norm_num[Nat.factorial] at hh ⊢
 linarith only[hh]
theorem moving[Infinite E](p:Moving (Ideal.span {H}) (B.augment V a b) 2)
  (ht:Mixed B (Ideal.span {H}) (a+3) (b+3) M)
  (hy:M≤Y₀)(hl:0≤L)
  (ha:((a+3:ℕ):ℚ)≤L*B.a)(hb:((b+3:ℕ):ℚ)≤L*B.b)
  (hε:0<ε)(hε':2*(C*L)*Y₀*((∑z∈T,w z:ℕ):ℚ)≤ε^2)
  (hv:∀F∈V,∀z∈T,F∈Ideal.span {H}⊔thick (j z) (v z)):
  ((∑z∈T,v z*w z:ℕ):ℚ)≤2*A*coeff (B.chart E) p.fixed 2+ε:=by
 have ho:∀F∈B.augment V a b,∀z∈T,F∈Ideal.span {H}⊔thick (j z) (v z):=by
  intro F hF z hz
  have hh:generated V≤Ideal.span {H}⊔thick (j z) (v z):=
   Ideal.span_le.mpr (fun G hG=>hv G hG z hz)
  exact hh hF.2
 refine clip_optimized h.weight hε hε' ?_
 intro q r
 let W:=fun z=>min q (r*v z)
 have hl':=p.parent Dp h.fixed h.mobile h.fixed_nonneg h.mobile_nonneg hl
  (frame_allowed p.g_mem.1 hl ha hb) ho (w:=W) (fun _ _=>min_le_left _ _)
  (fun _ _=>min_le_right _ _)
 have hh:=cap_order (by simp) h.orders hl'
 have h₀:=coeff_nonneg (B:=B.chart E) p.dim_fixed
 have h₁:=h.standard.total h.hp h.dimension ht p
 have h₂:coeff (B.chart E) p.moving 2≤Y₀:=(le_add_of_nonneg_left h₀).trans (h₁.trans hy)
 have hc:=h.mobile_nonneg
 have h₃:=mul_le_mul_of_nonneg_left h₂ (show 0≤(r:ℚ)*(C*L) by positivity)
 unfold W at hh
 norm_num[Nat.factorial] at hh ⊢
 linarith only[hh,h₃]
end Scene
end Box
end Aster71
end
end
/- AsterSceneBound71 -/
section
/-! A bound for a space of sections of a smoothable hypersurface,
using the fixed and moving bounds simultaneously. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Filter Module Koala73.Geometry Koala73.Loom
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{P I:Ideal (MvPolynomial Coord E)}
 {a b c d e n m l:ℕ}{F G H:MvPolynomial Coord E}
 {u v:MvPolynomial Coord E ⧸ P}
 {V:Submodule E (MvPolynomial Coord E)}
 {U D:Submodule E (MvPolynomial Coord E ⧸ P)}
namespace Box
variable{B:Box Coord}{x:Coord→E}{s t:ℕ}
open BM
end Box
theorem Accessible.of_map{L:Type} [Field L][Infinite L][Algebra E L][IsSepClosed L]
  (hp:Prime H)(hL:Prime (MvPolynomial.map (algebraMap E L) H))
  (hd:pderiv 3 H≠0):Accessible (Ideal.span {H}):=by
 have hd':pderiv 3 (MvPolynomial.map (algebraMap E L) H)≠0:=by
  rw[pderiv_map]
  exact(map_ne_zero_iff _ (MvPolynomial.map_injective _ (algebraMap E L).injective)).mpr hd
 obtain⟨x,hx⟩:=Projection.simple_point hL hd'
 refine⟨Ideal.isPrime_span_singleton_of_prime hp,⟨H,hp.ne_zero,rfl⟩,L,inferInstance,inferInstance,x,?_⟩
 rw[Ideal.map_span,Set.image_singleton]
 exact hx
namespace Box
variable{B:Box Coord}{J:Type}{T:Finset J}{j:J→ Coord→E}{w v:J→ℕ}
 {A C L M R Y₀ ε:ℚ}
theorem proper_of_image(h:0< imageDim P V):∃F∈V,F∉P:=by
 by_contra! h₀
 have hh:V.map (Ideal.Quotient.mkₐ E P).toLinearMap= ⊥ := by
  apply eq_bot_iff.mpr
  rintro x ⟨F,hF,rfl⟩
  exact(Submodule.mem_bot _).mpr (Ideal.Quotient.eq_zero_iff_mem.mpr (h₀ _ hF))
 rw[imageDim,hh,finrank_bot] at h
 exact lt_irrefl _ h
namespace Scene
variable(h:Scene B H T j w A C)
include h
theorem bound[Infinite E](hx:Accessible (Ideal.span {H}))
  (hV:V≤B.frame E a b)
  (ht:Mixed B (Ideal.span {H}) (a+3) (b+3) M)
  (hr:Mixed B (Ideal.span {H}) B.a B.b R)
  (hy:M≤Y₀)(hl:0≤L)
  (ha:((a+3:ℕ):ℚ)≤L*B.a)(hb:((b+3:ℕ):ℚ)≤L*B.b)
  (hε:0<ε)(hε':2*(C*L)*Y₀*((∑z∈T,w z:ℕ):ℚ)≤ε^2)
  (hv:∀F∈V,∀z∈T,F∈Ideal.span {H}⊔thick (j z) (v z)):
  27*(coeff (B.chart E) (Ideal.span {H}) 3)^2*imageDim (Ideal.span {H}) V*(2*A)^3 ≤
   (max 0 (2*A*M+ε-((∑z∈T,v z*w z:ℕ):ℚ)))^3:=by
 rcases (Nat.eq_zero_or_pos (imageDim (Ideal.span {H}) V)) with hz|hg
 · rw[hz,Nat.cast_zero,mul_zero,zero_mul]
   exact pow_nonneg (le_max_left ..) _
 obtain⟨F,hF,hn⟩:=proper_of_image hg
 obtain⟨p⟩:=Moving.exists_pair (d:=2) (V:=B.augment V a b)
  h.hp h.dimension ⟨F,h.standard.includes hV hF,hn⟩
 have h₀:=h.standard.deficit hx h.dimension hV hg ht hr p
 have h₁:=h.moving p ht hy hl ha hb hε hε' hv
 have h₂:=h.fixed_nonneg
 refine(mul_le_mul_of_nonneg_right h₀ (show 0≤(2*A)^3 by positivity)).trans ?_
 rw[←mul_pow]
 exact(Odd.pow_le_pow (by decide:Odd 3)).mpr (le_max_of_le_right (by linarith only[h₁]))
end Scene
end Box
end Aster71
end
end
/- AsterSceneSingular71 -/
section
/-! Multiplicity beyond the first condition is charged to the
last partial derivative. Its two costs are smaller by one and three. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Filter Module Koala73.Geometry Koala73.Loom
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{P I:Ideal (MvPolynomial Coord E)}
 {a b c d e n m l:ℕ}{F G H:MvPolynomial Coord E}
 {u v:MvPolynomial Coord E ⧸ P}
 {V:Submodule E (MvPolynomial Coord E)}
 {U D:Submodule E (MvPolynomial Coord E ⧸ P)}
namespace Box
variable{B:Box Coord}{x:Coord→E}{s t:ℕ}
open BM
variable{J:Type}{T:Finset J}{j:J→ Coord→E}{w:J→ℕ}
 {A C M:ℚ}
theorem diff_thick(i:Coord)(hh:H∈thick x n):
  pderiv i H∈thick x (n-1):=by
 cases n with
 | zero=>exact in_thick.mpr (fun _ h=>by omega)
 | succ n=>exact partial_thick i hh
theorem sum_extra(w:J→ℕ)(T:Finset J):
  (2:ℚ)*((∑z∈T,w z:ℕ):ℚ)≤2*T.card+((∑z∈T,(w z-1)*w z:ℕ):ℚ):=by
 have h (n:ℕ):2*n≤2+(n-1)*n:=by
  rcases n with _|n
  · decide
  rw[Nat.add_sub_cancel]
  nlinarith only[Nat.le_mul_self n]
 have h':=sum_le_sum (s:=T) (fun z _=>h (w z))
 rw[←mul_sum,sum_add_distrib,sum_const,smul_eq_mul,mul_comm _ 2] at h'
 exact_mod_cast h'
namespace Scene
variable(h:Scene B H T j w A C)
include h
theorem singular(hd:pderiv 3 H≠0)(hf:H∈B.frame E a b)
  (hm:Mixed B (Ideal.span {H}) (a-1) (b-3) M):
  ((∑z∈T,(w z-1)*w z:ℕ):ℚ)≤2*A*M:=by
 apply h.proper (partial_out hd) _ hm (v:=fun z=>w z-1)
  (fun z hz=>Ideal.mem_sup_right (diff_thick 3 (h.orders z hz)))
 obtain⟨h₁,h₂⟩:=B.mem_frame.mp hf
 refine B.mem_frame.mpr ⟨?_,?_⟩
 · simpa[h.standard.first] using h₁.pd 3
 simpa[h.standard.second] using h₂.pd 3
theorem total(hd:pderiv 3 H≠0)(hf:H∈B.frame E a b)
  (hm:Mixed B (Ideal.span {H}) (a-1) (b-3) M):
  ((∑z∈T,w z:ℕ):ℚ)≤T.card+A*M:=by
 linarith only[sum_extra w T,h.singular hd hf hm]
end Scene
end Box
end Aster71
end
end
/- AsterCensusScalar71 -/
section
/-! Exact counting formula for the scalar box. Its terms of degrees
four, three and two are independent of the residue class. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Census
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.Halyard71
open scoped Classical
local notation "Coord" => Fin 4
variable{B:Box Coord}{a b c d e i j k m n p q r s t u v w:ℕ}
theorem portion_step(a b:ℚ)(r:ℕ)(h:r<6):
  portion (a+1) (b+3) ((r+3)%6)=tri (a+1) (b+3) ((r+3)%2:ℕ)+portion a b r:=by
 obtain⟨h₁,h₂,h₃⟩:=coefficients r h
 unfold portion tri quartic
 linear_combination (a/864)*h₁+(b/864)*h₂+(1/864)*h₃
theorem raw_eq(h:b≤a):
  (raw 1 3 a b:ℚ)=portion a b (b%6):=by
 induction b using Nat.strong_induction_on generalizing a with
 | ind b ih=>
  by_cases hb:b<3
  · rw[raw_start hb,slice_eq h]
    interval_cases b<;>norm_num[tri,portion,quartic,coefA,coefB,coefC]<;>ring
  obtain⟨b,rfl⟩:∃t,b=t+3:=⟨b-3,by omega⟩
  obtain⟨a,rfl⟩:∃t,a=t+1:=⟨a-1,by omega⟩
  rw[raw_step Dp,Nat.cast_add,slice_eq h,ih b (by omega) (by omega)]
  rw[show(b+3)%6=(b%6+3)%6 by omega,show(b+3)%2=(b%6+3)%2 by omega]
  push_cast
  exact(portion_step a b (b%6) (by omega)).symm
theorem standard(hv:0<v)(hs:6*v≤ s):(scalarBox s v hv hs).Standard:=by
 refine⟨?_,?_,show 3≤ s by omega,show 3≤6*v by omega⟩<;>ext i<;>fin_cases i<;>rfl
theorem standardS(h:B.Standard):B.S=four 1:=by
 rw[h.first]
 ext i
 fin_cases i<;>rfl
theorem standardT(h:B.Standard):B.T=three 3:=by
 rw[h.second]
 ext i
 fin_cases i<;>rfl
theorem count(hb:B.Standard)(h:b≤a):
  (B.count a b:ℚ)=portion a b (b%6):=by
 rw[count_raw (standardS hb) (standardT hb) Dp,raw_eq h]
end Aster71.Census
end
end
/- AsterRayParts71 -/
section
/-! Coefficients of a translated ray and the leading two
coefficients after quotient by one equation. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Census
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.Halyard71
open scoped Classical
local notation "Coord" => Fin 4
variable{B:Box Coord}{a b c d e i j k m n p q r s t u v w:ℕ}
def volume(s v b u:ℚ):=((6*b-11*u)*v+18*u*s)*v^2/36
def mixed(s v b u a w:ℚ):=((6*u*a+6*w*b-11*u*w)*v+12*u*w*s)*v/36
def part4(s v:ℚ):=(24*s*v^3-11*v^4)/864
def part3(s v a w:ℚ):=(24*a*v^3+72*s*v^2*w+252*s*v^2-44*v^3*w-94*v^3)/864
def part2(s v a w:ℚ):=
 (72*a*v^2*w+252*a*v^2+72*s*v*w^2+504*s*v*w+792*s*v-66*v^2*w^2-282*v^2*w-132*v^2)/864
def part1(s v a w:ℚ)(r:ℕ):=
 (72*a*v*w^2+504*a*v*w+792*a*v+24*s*w^3+252*s*w^2+792*s*w-44*v*w^3-282*v*w^2-264*v*w
  +s*coefA r+v*coefB r)/864
def part(s v b u:ℚ):=part2 s v 0 0-part2 s v (-b) (-u)
theorem expand(s v a w n:ℚ)(r:ℕ):
  portion (s*n+a) (v*n+w) r =
   part4 s v*n^4+part3 s v a w*n^3+part2 s v a w*n^2+
    part1 s v a w r*n+portion a w r:=by
 unfold part4 part3 part2 part1 portion quartic
 ring
theorem third(s v b u a w:ℚ):
  part3 s v a w-part3 s v (a-b) (w-u)=volume s v b u/6:=by
 unfold part3 volume
 ring
theorem second(s v b u a w:ℚ):
  part2 s v a w-part2 s v (a-b) (w-u) =
   mixed s v b u a w/2+part s v b u:=by
 unfold part mixed part2
 ring
theorem expand_diff(s v b u a w n:ℚ)(r t:ℕ):
  portion (s*n+a) (v*n+w) r-portion (s*n+a-b) (v*n+w-u) t =
   (volume s v b u/6)*n^3+(mixed s v b u a w/2+part s v b u)*n^2 +
   ((part1 s v a w r-part1 s v (a-b) (w-u) t)*n+
    (portion a w r-portion (a-b) (w-u) t)):=by
 rw[add_sub_assoc,add_sub_assoc,expand,expand,←third s v b u a w,←second]
 ring
end Aster71.Census
end
end
/- AsterRayCubic71 -/
section
/-! The eventual two leading coefficients of a translated box
and the effect of a displacement on the quadratic term. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Census
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.Halyard71
open scoped Classical
local notation "Coord" => Fin 4
variable{B:Box Coord}{a b c d e i j k m n p q r s t u v w:ℕ}
def Cubic(f:ℕ→ℚ)(a b:ℚ):Prop:=
 ∃c d:ℚ, ∀ᶠ n:ℕ in atTop,
  f n=a*(n:ℚ)^3+b*(n:ℚ)^2+(c*n+d)
theorem Cubic.leading{f:ℕ→ℚ}{a b:ℚ}(h:Cubic f a b):Peak f 3 a:=by
 obtain⟨c,d,h⟩:=h
 have h₂:=((Peak.linear.power 2).scal b).sum ((Peak.line c d).pad (by decide:1<2))
 have h₃:=((Peak.linear.power 3).scal a).sum (h₂.pad (by decide:2<3))
 simp only[one_pow,mul_one,add_zero] at h₃
 refine h₃.replace ?_
 filter_upwards [h] with n hn
 rw[hn,add_assoc]
theorem Cubic.diff{f g:ℕ→ℚ}{a b c:ℚ}(h:Cubic f a b)(h':Cubic g a c):
  Peak (fun n=>f n-g n) 2 (b-c):=by
 obtain⟨p,q,h⟩:=h
 obtain⟨r,s,h'⟩:=h'
 have h₂:=((Peak.linear.power 2).scal (b-c)).sum
  ((Peak.line (p-r) (q-s)).pad (by decide:1<2))
 simp only[one_pow,mul_one,add_zero] at h₂
 refine h₂.replace ?_
 filter_upwards [h,h'] with n hn hn'
 rw[hn,hn']
 ring
theorem sub_mod(hk:6∣k)(hu:u≤k+w):(k+w-u)%6=(w+5*u)%6:=by
 have h₀:k%6=0:=Nat.mod_eq_zero_of_dvd hk
 have h₁:k+w-u+6*u=k+(w+5*u):=by omega
 rw[←Nat.add_mul_mod_self_left (k+w-u) 6 u,h₁,Nat.add_mod,h₀,zero_add,Nat.mod_mod]
structure Room(B:Box Coord):Prop extends B.Standard where
 flat:B.b<B.a
 even:6∣B.b
theorem Room.fit(hr:Room B)(w b u:ℕ):
  ∀ᶠ n:ℕ in atTop,b≤B.a*n∧u≤B.b*n∧B.b*n+w+b≤B.a*n:=by
 filter_upwards [eventually_ge_atTop (w+b+u)] with n hn
 have hv:=Nat.mul_le_mul_right n (show 1≤B.b from le_trans Dp hr.vertical)
 have hs:=Nat.mul_le_mul_right n hr.flat
 rw[one_mul] at hv
 change (B.b+1)*n≤B.a*n at hs
 rw[add_mul,one_mul] at hs
 omega
end Aster71.Census
end
end
end
end
section
set_option linter.all false
set_option Elab.async false
section
-- ListGraph01
-- Scalar list estimates adapted from the Koala 71.00, 71.01 and 71.08 proofs.
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option maxRecDepth 50000
noncomputable section
namespace Aster71
section
open Finset Polynomial ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices
open Koala73.Slices.Orbit
open scoped Classical
structure ListFamily where
 r:I→K
 g:Decoders
 labels:Finset K
 many:1<labels.card
 mass:∀z∈labels,178295≤(marks r (g z)).card
 degree:∀{z},z∈labels→(g z).natDegree≤131075
 inj:Set.InjOn g (labels:Set K)
namespace ListFamily
variable(f:ListFamily){z y:K}{i:I}
theorem distinct(hz:z∈f.labels)(hy:y∈f.labels)(hne:z≠y):
  f.g z≠f.g y:=fun h=>hne (f.inj hz hy h)
def hits(z:K):=marks f.r (f.g z)
def misses(z:K):=(f.hits z)ᶜ
theorem mem_hits:i∈f.hits z↔eval (P1.node i) (f.g z)=f.r i:=by
 simp only[hits,marks,mem_filter,mem_univ,true_and]
theorem mem_misses:i∈f.misses z↔eval (P1.node i) (f.g z)≠f.r i:=by
 rw[misses,mem_compl,mem_hits]
theorem size_misses(hz:z∈f.labels):(f.misses z).card≤83849:=by
 have hh:178295≤(f.hits z).card:=f.mass z hz
 rw[misses,card_compl,IRSProfile.card_index]
 omega
theorem pair_hits(hz:z∈f.labels)(hy:y∈f.labels)(hne:z≠y):
  (f.hits z ∩ f.hits y).card≤131075:=by
 have h:(f.hits z ∩ f.hits y).card≤(f.g z-f.g y).natDegree:=by
  apply Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero
   (sub_ne_zero.mpr (f.distinct hz hy hne)) P1.node.injective.injOn
  intro i hi
  rw[eval_sub,f.mem_hits.mp (mem_inter.mp hi).1,
   f.mem_hits.mp (mem_inter.mp hi).2,sub_self]
 exact h.trans ((natDegree_sub_le ..).trans (max_le (f.degree hz) (f.degree hy)))
theorem pair:∃z∈f.labels, ∃y∈f.labels,z≠y:=by
 exact Finset.one_lt_card.mp f.many
end ListFamily
section SiteProduct
variable{E J:Type} [Field E](x:J→E)(s:Finset J)
end SiteProduct
namespace ListFamily
variable(f:ListFamily){z:K}
def missLoc(z:K):Polynomial K:=locator P1.node (f.misses z)
theorem miss_ne(z:K):f.missLoc z≠0:=locator_ne _ _
theorem miss_eval(z:K)(i:I):
  eval (P1.node i) (f.missLoc z)=0↔i∈f.misses z:=
 locator_eval P1.node _ P1.node.injective i
theorem miss_degree(hz:z∈f.labels):(f.missLoc z).natDegree≤83849:=by
 rw[missLoc,locator_degree]
 exact f.size_misses hz
theorem interpolate(z:K)(i:I):
  eval (P1.node i) (f.g z*f.missLoc z)=f.r i*eval (P1.node i) (f.missLoc z):=by
 rw[eval_mul]
 by_cases h:i∈f.misses z
 · rw[(f.miss_eval z i).mpr h,mul_zero,mul_zero]
 · rw[not_not.mp (mt f.mem_misses.mpr h)]
end ListFamily
end
section
open Finset Polynomial ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical
namespace ListFamily
variable(f:ListFamily){z y:K}
theorem fits(hz:z∈f.labels):
  Fit 131076 214925 (f.g z*f.missLoc z) (f.missLoc z):=by
 have h:=f.miss_degree hz
 refine⟨natDegree_mul_le.trans ?_, .inr (by omega)⟩
 have:=f.degree hz
 omega
theorem fits_matches(z:K):
  Matches P1.node f.r univ (f.g z*f.missLoc z) (f.missLoc z):=
 fun i _=>f.interpolate z i
theorem independent(hz:z∈f.labels)(hy:y∈f.labels)(hne:z≠y):
  f.g z*f.missLoc z*f.missLoc y-f.missLoc z*(f.g y*f.missLoc y)≠0:=by
 rw[show f.g z*f.missLoc z*f.missLoc y-f.missLoc z*(f.g y*f.missLoc y) =
  (f.g z-f.g y)*f.missLoc z*f.missLoc y by ring]
 exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (f.distinct hz hy hne)) (f.miss_ne z))
  (f.miss_ne y)
structure Basis extends Duo P1.node f.r univ 131076 where
 d:ℕ
 leftSize:a+d=196610
 rightSize:b=196610+d
 range:d≤18315
theorem basis:Nonempty f.Basis:=by
 obtain⟨b,hle⟩:=Duo.ordered P1.node f.r univ 131076
 obtain⟨z,hz,y,hy,hne⟩:=f.pair
 have bound:=b.bound P1.node.injective (f.fits_matches z) (f.fits hz)
  (f.fits_matches y) (f.fits hy) (f.independent hz hy hne)
 have ht:=b.sum
 rw[card_univ,IRSProfile.card_index] at ht
 exact⟨⟨b,b.b-196610,by omega,by omega,by omega⟩⟩
theorem one_simple_root{i:I}(hi:i∈f.misses z):
  ¬ (Polynomial.X-C (P1.node i))*(Polynomial.X-C (P1.node i))∣f.missLoc z:=by
 exact locator_simple P1.node _ P1.node.injective hi
theorem simple_defect{i:I}(hi:i∈f.misses z):
  ¬ (Polynomial.X-C (P1.node i))*(Polynomial.X-C (P1.node i)) ∣
   f.g z*f.missLoc z-C (f.r i)*f.missLoc z:=by
 intro hd
 rw[←sub_mul] at hd
 have hpr:=prime_X_sub_C (P1.node i)
 have hn:¬ Polynomial.X-C (P1.node i)∣f.g z-C (f.r i):=by
  rw[dvd_iff_isRoot,IsRoot,eval_sub,eval_C,sub_eq_zero]
  exact f.mem_misses.mp hi
 obtain⟨T,hT⟩:=dvd_iff_isRoot.mpr ((f.miss_eval z i).mpr hi)
 rw[hT,mul_left_comm,mul_dvd_mul_iff_left (X_sub_C_ne_zero _)] at hd
 have hc:=(hpr.dvd_or_dvd hd).resolve_left hn
 apply f.one_simple_root hi
 rw[hT]
 exact mul_dvd_mul_left _ hc
end ListFamily
namespace ListFamily.Basis
variable{f:ListFamily}(b:f.Basis){z:K}
structure Locator(z:K) where
 L:Polynomial K
 M:Polynomial K
 smallL:Small b.a 214925 L
 smallM:Small b.b 214925 M
 numerator:f.g z*f.missLoc z=L*b.P+M*b.R
 denominator:f.missLoc z=L*b.Q+M*b.S
theorem exists_locator(hz:z∈f.labels):Nonempty (b.Locator z):=by
 obtain⟨L,M,hL,hM,hp,hq⟩:=
  b.solve P1.node.injective (f.fits_matches z) (f.fits hz)
 exact⟨⟨L,M,hL,hM,hp,hq⟩⟩
namespace Locator
variable{b}(h:b.Locator z)
theorem at_miss{i:I}(hi:i∈f.misses z):
  eval (P1.node i) h.L≠0∨eval (P1.node i) h.M≠0:=by
 by_contra! hn
 have hl:=dvd_iff_isRoot.mpr (show IsRoot h.L (P1.node i) from hn.1)
 have hm:=dvd_iff_isRoot.mpr (show IsRoot h.M (P1.node i) from hn.2)
 have hb (P Q:Polynomial K) (hv:Matches P1.node f.r univ P Q):
   (Polynomial.X-C (P1.node i))∣P-C (f.r i)*Q:=by
  rw[dvd_iff_isRoot,IsRoot,eval_sub,eval_mul,eval_C,hv i (mem_univ _),sub_self]
 apply f.simple_defect hi
 rw[h.numerator,h.denominator,show h.L*b.P+h.M*b.R -
   C (f.r i)*(h.L*b.Q+h.M*b.S) =
   h.L*(b.P-C (f.r i)*b.Q)+h.M*(b.R-C (f.r i)*b.S) by ring]
 exact dvd_add (mul_dvd_mul hl (hb _ _ b.left)) (mul_dvd_mul hm (hb _ _ b.right))
end Locator
end ListFamily.Basis
end
section
open Polynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical
variable{E:Type} [Field E]{f:ListFamily}{z:K}{b:f.Basis}
variable(ρ:K →+* E)(u:E)(P Q:Polynomial K)
namespace ListFamily
def hitLoc(f:ListFamily)(z:K):=locator P1.node (f.hits z)
theorem cover(f:ListFamily)(z:K):
  f.missLoc z*f.hitLoc z=locator P1.node univ:=by
 unfold missLoc hitLoc locator misses
 rw[mul_comm]
 exact prod_mul_prod_compl _ _
namespace Basis.Locator
variable(l:b.Locator z)
theorem splitL:b.P-f.g z*b.Q=f.hitLoc z*l.M:=by
 apply mul_left_cancel₀ (f.miss_ne z)
 rw[←mul_assoc,f.cover,←b.det]
 linear_combination b.P*l.denominator-b.Q*l.numerator
theorem splitR:b.R-f.g z*b.S=f.hitLoc z*(-l.L):=by
 apply mul_left_cancel₀ (f.miss_ne z)
 rw[←mul_assoc,f.cover,←b.det]
 linear_combination b.R*l.denominator-b.S*l.numerator
theorem heightM:l.M.natDegree+b.d≤18315:=by
 have:=b.rightSize
 rcases l.smallM with h|h
 · rw[h,natDegree_zero,zero_add]
   exact b.range
 omega
theorem heightL:l.L.natDegree≤18315+b.d:=by
 have:=b.leftSize
 rcases l.smallL with h|h
 · rw[h,natDegree_zero]
   omega
 omega
theorem miss_proportional{i:I}(hi:i∈f.misses z):
  ∃c:K,c≠0∧eval (P1.node i) l.M=c*eval (P1.node i) b.Q ∧
   -eval (P1.node i) l.L=c*eval (P1.node i) b.S:=by
 let a:=P1.node i
 have hid:eval a l.L*eval a b.Q+eval a l.M*eval a b.S=0:=by
  have h:=(f.miss_eval z i).mpr hi
  rw[l.denominator,eval_add,eval_mul,eval_mul] at h
  exact h
 have hne:=l.at_miss hi
 rcases b.clean P1.node.injective (mem_univ i) with h|h
 · have hm:eval a l.M≠0:=by
    intro h0
    rw[h0,zero_mul,add_zero] at hid
    exact hne.elim (fun h'=>h' ((mul_eq_zero.mp hid).resolve_right h)) (fun h'=>h' h0)
   refine⟨eval a l.M/eval a b.Q,div_ne_zero hm h,(div_mul_cancel₀ _ h).symm,?_⟩
   rw[div_mul_eq_mul_div,eq_div_iff h]
   rw[neg_mul]
   exact(eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans hid)).symm
 · have hl:eval a l.L≠0:=by
    intro h0
    rw[h0,zero_mul,zero_add] at hid
    exact hne.elim (fun h'=>h' h0) (fun h'=>h' ((mul_eq_zero.mp hid).resolve_right h))
   refine⟨-eval a l.L/eval a b.S,div_ne_zero (neg_ne_zero.mpr hl) h,?_,
    (div_mul_cancel₀ _ h).symm⟩
   rw[div_mul_eq_mul_div,eq_div_iff h,neg_mul]
   exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans hid)
end Basis.Locator
end ListFamily
end
section
open Matrix Polynomial Finset Koala73.Geometry ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical
variable{E F σ:Type} [Field E][Field F]
 {f:ListFamily}{b:f.Basis}{z:K}{ι:K →+* E}{u:E}
 {ρ:E →+* F}{s:Finset I}{g:Duo P1.node f.r s 131076}
 {D:MvPolynomial σ E}{V W:Polynomial (MvPolynomial σ E)}
 {j:σ→E}{A B:Polynomial F}{n t y a k m:ℕ}
namespace ListFamily.Basis
def Sample(b:f.Basis)(ι:K →+* E)(u:E)(D:MvPolynomial σ E)
  (V W:Polynomial (MvPolynomial σ E))(n:ℕ)(z:K)(j:σ→E):Prop:=
 Presents (MvPolynomial.eval j) D V W
  (translate ι u (b.P-f.g z*b.Q)) (translate ι u (b.R-f.g z*b.S)) n
theorem Sample.present(h:b.Sample ι u D V W n z j)(l:b.Locator z):
  Presents (MvPolynomial.eval j) D V W
   (translate ι u (f.hitLoc z)*translate ι u l.M)
   (translate ι u (f.hitLoc z)*translate ι u (-l.L)) n:=by
 rw[←translate_mul,←translate_mul,←l.splitL,←l.splitR]
 exact h
theorem Locator.short(l:b.Locator z)(ι:K →+* E)(u:E)(hy:b.d≤y):
  Short (translate ι u l.M) (translate ι u (-l.L)) (y+b.d) (y-b.d) (y+18315):=by
 constructor
 · rw[translate_degree]
   have:=l.heightM
   omega
 rw[translate_degree,natDegree_neg]
 have:=l.heightL
 omega
theorem Sample.square(h:b.Sample ι u D V W n z j)(hz:z∈f.labels)
  {δ:ℕ}(hδ:18315=δ)(hy:δ≤y)(hn:2*y≤n):
  (Aster71.square V W (y+b.d) (y-b.d)).det∈thick j (y-δ):=by
 let l:b.Locator z:=Classical.choice (b.exists_locator hz)
 have hb:b.d≤δ:=b.range.trans_eq hδ
 have hd:=hb.trans hy
 have hs:=l.short ι u hd
 rw[hδ] at hs
 exact basic_order (Sample.present h l) hn hb hy hs
theorem Locator.matched(l:b.Locator z)
  (r:(b.shift ι u).Residual (g.shift ι u) ρ A B t)
  {i:I}(hi:i∈s)(hm:i∈f.misses z):
  ∃c:E,c≠0 ∧
   eval (ρ (nodeAt ι u i)) ((translate ι u l.M).map ρ*A+(translate ι u (-l.L)).map ρ*B) =
    ρ c*eval (ρ (nodeAt ι u i)) (r.scalar i):=by
 obtain⟨c,hc,hM,hL⟩:=l.miss_proportional hm
 have hne:eval (nodeAt ι u i) (locator (nodeAt ι u) sᶜ)≠0:=by
  intro he
  exact(mem_compl.mp ((locator_eval _ _ (nodeAt_inj ι u) _).mp he)) hi
 refine⟨ι c*eval (nodeAt ι u i) (locator (nodeAt ι u) sᶜ),
  mul_ne_zero ((map_ne_zero_iff ι ι.injective).mpr hc) hne,?_⟩
 rw[map_mul,mul_assoc]
 refine Eq.trans ?_ (congrArg (ρ (ι c) * ·) (r.at_site i))
 change _=ρ (ι c)*eval (ρ (nodeAt ι u i))
  ((translate ι u b.Q).map ρ*A+(translate ι u b.S).map ρ*B)
 simp only[eval_add,eval_mul,eval_map_apply,nodeAt,translate_eval,eval_neg,hM,hL,map_mul]
 ring
end ListFamily.Basis
end
section
open Polynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical
variable{E F σ:Type} [Field E][Field F]{f:ListFamily}{b:f.Basis}
 {ι:K →+* E}{u:E}{ρ:E →+* F}{v:F}
 {D:MvPolynomial σ E}{P Q:Polynomial (MvPolynomial σ E)}
 {φ:MvPolynomial σ E →+* F}{V W:Polynomial F}{n t y x:ℕ}
structure ListGeneric(b:f.Basis) (ι:K →+* E) (u:E)
  (φ:MvPolynomial σ E →+* F)(ρ:E →+* F)
  (D:MvPolynomial σ E)(P Q:Polynomial (MvPolynomial σ E))
  (V W:Polynomial F)(v:F)(n:ℕ):Prop where
 coeff:∀y,φ (MvPolynomial.C y)=ρ y
 fresh:∀i,nodeAt ι u i≠0
 moving:∀c,v≠ρ c
 presents:Presents φ D P Q V W n
 left:eval 0 V=eval 0 ((b.shift ι u).P.map ρ)-v*eval 0 ((b.shift ι u).Q.map ρ)
 right:eval 0 W=eval 0 ((b.shift ι u).R.map ρ)-v*eval 0 ((b.shift ι u).S.map ρ)
namespace ListGeneric
variable(h:ListGeneric b ι u φ ρ D P Q V W v n)
include h in
theorem liveL:¬ Polynomial.X∣V:=by
 refine moving_first h.moving ?_ h.left
 intro hq hp
 have H:=(b.shift ι u).unit_at_zero h.fresh
 apply H
 rw[hp,hq,zero_mul,zero_mul,sub_zero]
include h in
theorem liveR:¬ Polynomial.X∣W:=by
 refine moving_first h.moving ?_ h.right
 intro hs hr
 have H:=(b.shift ι u).unit_at_zero h.fresh
 apply H
 rw[hs,hr,mul_zero,mul_zero,sub_zero]
end ListGeneric
end
section
open Polynomial Finset Koala73.Geometry ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical
section
variable{E F σ:Type} [Field E][Field F]
 {f:ListFamily}{b:f.Basis}{z:K}{ι:K →+* E}{u:E}
 {ρ:E →+* F}{s:Finset I}{g:Duo P1.node f.r s 131076}
 {D:MvPolynomial σ E}{V W:Polynomial (MvPolynomial σ E)}
 {φ:MvPolynomial σ E →+* F}{A B:Polynomial F}{n t y x:ℕ}
namespace ListFamily.Basis
def saving(b:f.Basis)(z:K):ℕ:=
 min (18315-b.d) (min 5000 ((f.hits z).card-178295))
def heightDiscount(b:f.Basis)(z:K):=18315-b.saving z
theorem smallLocator(b:f.Basis)(hz:z∈f.labels)(ι:K →+* E)(u:E)
  (hy:b.d≤y):
  ∃l:b.Locator z,Short (translate ι u l.M) (translate ι u (-l.L))
   (y+b.d) (y-b.d) (y+b.heightDiscount z):=by
 have hmass:178295≤(f.hits z).card:=f.mass z hz
 have hmiss:(f.missLoc z).natDegree+(f.hits z).card=262144:=by
  rw[ListFamily.missLoc,locator_degree,ListFamily.misses,card_compl,IRSProfile.card_index]
  have h:(f.hits z).card≤262144:=by rw[←IRSProfile.card_index];exact card_le_univ _
  omega
 have hfit:Fit 131076 (214925-b.saving z) (f.g z*f.missLoc z) (f.missLoc z):=by
  have hd:=f.degree hz
  unfold saving
  exact⟨natDegree_mul_le.trans (by omega),.inr (by clear * - hmass hmiss; omega)⟩
 obtain⟨L,M,hL,hM,hp,hq⟩:=b.solve P1.node.injective (f.fits_matches z) hfit
 have hL':Small b.a 214925 L:=hL.imp_right (fun h=>h.trans (Nat.sub_le ..))
 have hM':Small b.b 214925 M:=hM.imp_right (fun h=>h.trans (Nat.sub_le ..))
 let l:b.Locator z:=⟨L,M,hL',hM',hp,hq⟩
 refine⟨l,?_,?_⟩
 · rw[translate_degree]
   dsimp only[l,heightDiscount]
   have:=b.rightSize
   have hr:=b.range
   unfold Small at hM
   have hs:b.saving z≤18315-b.d:=min_le_left ..
   generalize b.saving z=k at hs hM ⊢
   rcases hM with e|e
   · rw[e,natDegree_zero];omega
   omega
 · rw[translate_degree,natDegree_neg]
   dsimp only[l,heightDiscount]
   have:=b.leftSize
   unfold Small at hL
   have hs:b.saving z≤18315-b.d:=min_le_left ..
   generalize b.saving z=k at hs hL ⊢
   rcases hL with e|e
   · rw[e,natDegree_zero];omega
   clear * - hy this e; omega
theorem rectangular_witness
  (r:(b.shift ι u).Residual (g.shift ι u) ρ A B t)
  (hnz:∀i,nodeAt ι u i≠0)
  (hx:b.d≤x)(hxy:x<y)(hy:18315≤y)(hn:2*y≤n)
  (e:(Fin (x+y) ⊕ Fin (y-x)) ≃ Col (y+b.d) (y-b.d))
  (h:Common φ ρ e D V W A B){i:I}(hi:i∈s):
  ∃P,φ P≠0∧Cost D V W n (x*x-b.d*b.d+2*x+(y-x)*(t+1)) P ∧
   ∀z∈f.labels, ∀j,b.Sample ι u D V W n z j →
    Near φ j (if i∈f.hits z then x-b.heightDiscount z else y-b.heightDiscount z) P:=by
 obtain⟨L,M,hLM⟩:=r.make hnz i (t+(y-x))
 let v:=nodeAt ι u i
 have hd:b.d≤y:=hx.trans hxy.le
 refine⟨witness e D V W t L M v,h.proper _ _ _ _ (r.scalar_cap i) (r.live hi) hLM,
  ?_,fun z hz j hj=> ?_⟩
 · intro w c hD hB
   have hw:=hB.witness hD e L M v (d:=b.d) (x:=x) (t:=t)
    (by omega) (by omega) (by omega) hx (by omega)
   rw[←add_mul] at hw
   have he:tariff b.d x (y-x) t+(x+y)=x*x-b.d*b.d+2*x+(y-x)*(t+1):=by
    rw[tariff,mul_add (y-x) t 1,mul_one]
    omega
   rwa[he] at hw
 obtain⟨l,ht⟩:=b.smallLocator hz ι u hd
 have hy0:b.heightDiscount z≤y:=(Nat.sub_le ..).trans hy
 have hh:=hj.present l
 generalize hδ:b.heightDiscount z=δ at ht hy0 ⊢
 split_ifs with hm
 · apply Ideal.mem_sup_right
   by_cases hl:δ≤x
   · exact witness_at_hit L M v hh (by omega) ht (by omega)
   rw[show x-δ=0 by omega]
   exact in_thick.mpr fun _ h'=>(Nat.not_lt_zero _ h').elim
 have hm':i∈f.misses z:=mem_compl.mpr hm
 obtain⟨c,hc,hvalue⟩:=l.matched r hi hm'
 exact h.at_miss L M _ _ _ v _ (r.scalar_cap i) hLM hh (by omega) ht (by omega) hc hvalue
end ListFamily.Basis
end
section
variable{E F σ:Type} [Field E][Field F]{f:ListFamily}{b:f.Basis}
 {ι:K →+* E}{u:E}{ρ:E →+* F}
 {D:MvPolynomial σ E}{G:ℕ→MvPolynomial σ E}
 {φ:MvPolynomial σ E →+* F}{n c:ℕ}{w:σ→ℕ}
namespace ListFamily.Basis
def sourceL(b:f.Basis)(ι:K →+* E)(u:E)
  (D:MvPolynomial σ E)(G:ℕ→MvPolynomial σ E)(n:ℕ):=
 defect D G n (translate ι u b.P) (translate ι u b.Q)
def sourceR(b:f.Basis)(ι:K →+* E)(u:E)
  (D:MvPolynomial σ E)(G:ℕ→MvPolynomial σ E)(n:ℕ):=
 defect D G n (translate ι u b.R) (translate ι u b.S)
theorem source_budget(b:f.Basis)(ι:K →+* E)(u:E)
  (hD:WeightCap w c D)(hG:∀i<n,WeightCap w (i*c+c) (G i)):
  Budget w c c n (b.sourceL ι u D G n) (b.sourceR ι u D G n):=
 ⟨defect_cap hD hG _ _,defect_cap hD hG _ _⟩
theorem source_sample(b:f.Basis)(ι:K →+* E)(u:E)(z:K){j:σ→E}
  (hD:MvPolynomial.eval j D≠0)
  (hG:∀i<n,MvPolynomial.eval j (G i) =
   (MvPolynomial.eval j D)^i*(translate ι u (f.g z)).coeff i):
  b.Sample ι u D (b.sourceL ι u D G n) (b.sourceR ι u D G n) n z j:=by
 have H (P Q:Polynomial K) (i:ℕ) (hi:i<n):
   MvPolynomial.eval j ((defect D G n (translate ι u P) (translate ι u Q)).coeff i) =
   (MvPolynomial.eval j D)^i*(translate ι u (P-f.g z*Q)).coeff i:=by
  have hh:=defect_eval (ρ:=RingHom.id E) (φ:=MvPolynomial.eval j) (fun c=>MvPolynomial.eval_C c) hG
   (translate ι u P) (translate ι u Q) i hi
  rw[Polynomial.map_id,Polynomial.map_id,mul_comm (translate ι u Q),
   ←translate_mul,←translate_sub] at hh
  exact hh
 exact⟨hD,H _ _,H _ _⟩
end ListFamily.Basis
end
end
end Aster71
end
end
end
section
set_option linter.all false
set_option Elab.async false
section
-- ListGraph02
-- Scalar list estimates adapted from the Koala 71.00, 71.01 and 71.08 proofs.
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 18000
section
namespace Aster71
structure ListRate where
 lo:ℕ
 hi:ℕ
 x:ℕ
 c:ℕ
 surface:ℕ
 graph:ℕ
 alpha:ℕ
 beta:ℕ
 cross:ℕ
namespace ListRate
def wt(r:ListRate)(d:ℕ):=r.x*r.x+2*r.x-d*d
def Good(r:ListRate):Prop:=
  r.lo≤r.hi∧r.hi≤18315 ∧
  31008≤r.x∧r.x≤36798 ∧
  95000≤r.c∧r.c+2≤116000 ∧
  49584≤r.surface∧64000≤r.graph∧r.c≤r.cross ∧
  18315<r.alpha∧r.alpha<r.beta∧2*r.beta<262144∧r.alpha+10<65534 ∧
  r.alpha+r.beta+2=r.c ∧
  r.alpha*r.alpha+2*r.alpha+10≤r.c*(r.alpha-18315)+r.lo*r.lo ∧
  r.beta*r.beta+2*r.beta+10≤r.c*(r.beta-18315)+r.lo*r.lo ∧
  65532+r.hi≤r.cross∧r.cross≤262144 ∧
  (r.cross=262144∨(r.hi≤13500∧r.cross=178295+(65532+r.hi))) ∧
  (r.alpha+r.hi+2)*r.cross≤r.c*(65532+r.hi) ∧
  r.wt r.lo<r.surface*(r.x-18315) ∧
  r.wt r.lo+1600010≤r.graph*(r.x-18315) ∧
  (r.c+1)*r.surface+116000<7500000000 ∧
  (r.c+1)*r.graph*(max 64000 r.surface)≤522000000000000 ∧
  (r.x+r.hi+2)*1000000+r.wt r.lo≤51000000000 ∧
  r.wt r.lo+21000000≤(r.x-18315)*(r.surface+1190) ∧
  (r.c+1)*(r.surface+1190)≤89000^2∧r.surface≤73264
instance (r:ListRate):Decidable r.Good:=by unfold Good;infer_instance
def chain:ℕ→ List ListRate→Bool
 | l,[]=>decide (18315<l)
 | l,r :: rs=>decide (r.lo=l∧r.Good) && chain (r.hi+1) rs
theorem from_chain{d l:ℕ}{rs:List ListRate}
  (h:chain l rs=true)(h₁:l≤d)(h₂:d≤18315):
  ∃r:ListRate,r.Good∧r.lo≤d∧d≤r.hi:=by
 induction rs generalizing l with
 | nil=>
  simp[chain] at h
  omega
 | cons r rs ih=>
  rw[chain,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with ⟨⟨hl,hr⟩,ht⟩
  by_cases h':d≤r.hi
  · exact⟨r,hr,hl.symm ▸ h₁,h'⟩
  · exact ih ht (by omega)
private def table:List ListRate:=[
 ⟨0,2266,36631,97130,73264,73352,24491,72637,246093⟩,
 ⟨2267,2835,36489,97879,72983,73071,24292,73585,246662⟩,
 ⟨2836,3157,36409,98310,72823,72911,24182,74126,246984⟩,
 ⟨3158,3371,36379,98599,72716,72804,24110,74487,247198⟩,
 ⟨3372,3527,36352,98811,72638,72727,24058,74751,247354⟩,
 ⟨3528,3645,36298,98972,72579,72667,24019,74951,247472⟩,
 ⟨3646,3739,36271,99101,72531,72620,23988,75111,247566⟩,
 ⟨3740,3815,36244,99204,72493,72582,23963,75239,247642⟩,
 ⟨3816,3879,36228,99292,72461,72550,23942,75348,247706⟩,
 ⟨3880,3935,36224,99370,72433,72522,23924,75444,247762⟩,
 ⟨3936,3982,36224,99436,72409,72498,23909,75525,247809⟩,
 ⟨3983,4024,36224,99492,72388,72477,23895,75595,247851⟩,
 ⟨4025,4062,36224,99546,72369,72458,23883,75661,247889⟩,
 ⟨4063,4096,36173,99593,72352,72441,23872,75719,247923⟩,
 ⟨4097,4127,36165,99636,72336,72426,23862,75772,247954⟩,
 ⟨4128,4155,36158,99674,72322,72412,23853,75819,247982⟩,
 ⟨4156,4180,36152,99709,72309,72399,23845,75862,248007⟩,
 ⟨4181,4204,36146,99741,72297,72387,23837,75902,248031⟩,
 ⟨4205,4226,36140,99772,72286,72376,23830,75940,248053⟩,
 ⟨4227,4246,36135,99801,72276,72365,23824,75975,248073⟩,
 ⟨4247,4265,36130,99828,72266,72356,23818,76008,248092⟩,
 ⟨4266,4283,36126,99852,72257,72347,23812,76038,248110⟩,
 ⟨4284,4301,36121,99877,72248,72338,23806,76069,248128⟩,
 ⟨4302,4318,36147,99902,72240,72329,23801,76099,248145⟩,
 ⟨4319,4334,36113,99924,72231,72321,23796,76126,248161⟩,
 ⟨4335,4349,36109,99944,72224,72314,23791,76151,248176⟩,
 ⟨4350,4365,36105,99967,72216,72306,23786,76179,248192⟩,
 ⟨4366,4380,36104,99987,72209,72298,23781,76204,248207⟩,
 ⟨4381,4394,36098,100008,72201,72291,23777,76229,248221⟩,
 ⟨4395,4409,36096,100028,72194,72284,23772,76254,248236⟩,
 ⟨4410,4422,36096,100047,72187,72277,23768,76277,248249⟩,
 ⟨4423,4437,36096,100067,72180,72270,23763,76302,248264⟩,
 ⟨4438,4450,36096,100085,72173,72263,23759,76324,248277⟩,
 ⟨4451,4463,36096,100104,72166,72256,23755,76347,248290⟩,
 ⟨4464,4475,36096,100120,72160,72250,23751,76367,248302⟩,
 ⟨4476,4488,36096,100139,72154,72244,23747,76390,248315⟩,
 ⟨4489,4501,36096,100157,72147,72237,23743,76412,248328⟩,
 ⟨4502,4513,36096,100173,72141,72231,23739,76432,248340⟩,
 ⟨4514,4525,36096,100189,72135,72225,23735,76452,248352⟩,
 ⟨4526,4538,36061,100208,72128,72219,23731,76475,248365⟩,
 ⟨4539,4551,36096,100226,72122,72212,23727,76497,248378⟩,
 ⟨4552,4565,36096,100247,72115,72205,23723,76522,248392⟩,
 ⟨4566,4578,36096,100266,72108,72198,23719,76545,248405⟩,
 ⟨4579,4593,36096,100286,72101,72191,23714,76570,248420⟩,
 ⟨4594,4606,36044,100305,72094,72184,23710,76593,248433⟩,
 ⟨4607,4621,36041,100325,72087,72177,23705,76618,248448⟩,
 ⟨4622,4635,36037,100346,72079,72169,23701,76643,248462⟩,
 ⟨4636,4650,36033,100366,72072,72162,23696,76668,248477⟩,
 ⟨4651,4666,36029,100388,72064,72154,23691,76695,248493⟩,
 ⟨4667,4682,36025,100411,72055,72146,23686,76723,248509⟩,
 ⟨4683,4699,36021,100436,72047,72137,23681,76753,248526⟩,
 ⟨4700,4717,36016,100460,72038,72128,23675,76783,248544⟩,
 ⟨4718,4736,36011,100488,72028,72119,23669,76817,248563⟩,
 ⟨4737,4756,36006,100515,72018,72109,23663,76850,248583⟩,
 ⟨4757,4776,36001,100544,72007,72098,23657,76885,248603⟩,
 ⟨4777,4798,35996,100575,71997,72087,23650,76923,248625⟩,
 ⟨4799,4821,35990,100608,71985,72075,23643,76963,248648⟩,
 ⟨4822,4846,35983,100642,71972,72063,23635,77005,248673⟩,
 ⟨4847,4873,35977,100682,71959,72049,23627,77053,248700⟩,
 ⟨4874,4902,35969,100722,71944,72034,23618,77102,248729⟩,
 ⟨4903,4934,35968,100767,71928,72018,23608,77157,248761⟩,
 ⟨4935,4970,35968,100819,71910,72000,23597,77220,248797⟩,
 ⟨4971,5009,35968,100874,71890,71980,23585,77287,248836⟩,
 ⟨5010,5052,35968,100936,71868,71958,23572,77362,248879⟩,
 ⟨5053,5101,35955,101005,71843,71934,23557,77446,248928⟩,
 ⟨5102,5157,35951,101085,71815,71905,23540,77543,248984⟩,
 ⟨5158,5219,35926,101173,71784,71873,23521,77650,249046⟩,
 ⟨5220,5291,35917,101276,71748,71836,23499,77775,249118⟩,
 ⟨5292,5374,35885,101395,71707,71793,23474,77919,249201⟩,
 ⟨5375,5473,35863,101536,71658,71743,23444,78090,249300⟩,
 ⟨5474,5591,35840,101706,71599,71682,23409,78295,249418⟩,
 ⟨5592,5736,35802,101916,71526,71607,23366,78548,249563⟩,
 ⟨5737,5919,35754,102180,71435,71513,23312,78866,249746⟩,
 ⟨5920,6156,35683,102525,71317,71390,23243,79280,249983⟩,
 ⟨6157,6475,35605,102993,71157,71225,23152,79839,250302⟩,
 ⟨6476,6926,35486,103661,70931,70992,23026,80633,250753⟩,
 ⟨6927,7609,35310,104685,70589,70638,22841,81842,251436⟩,
 ⟨7610,8747,35016,106424,70020,70049,22549,83873,252574⟩,
 ⟨8748,10392,34456,108808,68927,68916,22102,86704,254219⟩,
 ⟨10393,12656,33443,111945,66994,66902,21468,90475,256483⟩,
 ⟨12657,15079,31616,115998,63500,64000,20589,95407,262144⟩,
 ⟨15080,16672,31008,115998,58304,64000,19701,96295,262144⟩,
 ⟨16673,17845,31008,115998,54319,64000,19047,96949,262144⟩,
 ⟨17846,18315,31008,115207,51129,64000,18532,96673,262144⟩]
private theorem table_ok:chain 0 table=true:=by decide+kernel
theorem exists_good{d:ℕ}(hd:d≤18315):
  ∃r:ListRate,r.Good∧r.lo≤d∧d≤r.hi:=
 from_chain table_ok (Nat.zero_le d) hd
structure Valid(r:ListRate) (d:ℕ):Prop where
 good:r.Good
 left:r.lo≤d
 right:d≤r.hi
theorem valid{d:ℕ}(hd:d≤18315):∃r:ListRate,r.Valid d:=by
 obtain⟨r,hr,h₁,h₂⟩:=exists_good hd
 exact⟨r,hr,h₁,h₂⟩
namespace Valid
variable{r:ListRate}{d:ℕ}(h:r.Valid d)
include h in
theorem bounds:
  d≤18315∧31008≤r.x∧r.x≤36798 ∧
  95000≤r.c∧r.c+1≤116000∧49584≤r.surface∧64000≤r.graph ∧
  18315<r.alpha∧r.alpha<r.beta∧2*r.beta<262144∧r.alpha+10<65534 ∧
  r.alpha+r.beta+2=r.c:=by
 obtain⟨_,hd,hx,hx',hc,hc',hs,hg,_,ha,hb,hb',ha',he,_⟩:=h.good
 exact⟨h.right.trans hd,hx,hx',hc,by omega,hs,hg,ha,hb,hb',ha',he⟩
include h in
theorem charges:
  r.wt d<r.surface*(r.x-18315) ∧
  r.wt d+1600010≤r.graph*(r.x-18315) ∧
  (r.c+1)*r.surface+116000<7500000000 ∧
  (r.c+1)*r.graph*(max 64000 r.surface)≤522000000000000 ∧
  (r.x+d+2)*1000000+r.wt d≤51000000000:=by
 obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,h1,h2,h3,h4,h5,_⟩:=h.good
 have hw:r.wt d≤r.wt r.lo:=
  Nat.sub_le_sub_left (Nat.mul_le_mul h.left h.left) _
 have hr:r.x+d+2≤r.x+r.hi+2:=
  Nat.add_le_add_right (Nat.add_le_add_left h.right _) _
 exact⟨lt_of_le_of_lt hw h1,(Nat.add_le_add_right hw _).trans h2,h3,h4,
  (Nat.add_le_add (Nat.mul_le_mul_right 1000000 hr) hw).trans h5⟩
include h in
theorem determinant{y:ℕ}(ha:r.alpha≤y)(hb:y≤r.beta):
  y*y+2*y+10≤r.c*(y-18315)+d*d:=by
 obtain⟨_,_,_,_,_,_,_,_,_,ha',_,_,_,he,h1,_⟩:=h.good
 have h2:=Nat.mul_le_mul h.left h.left
 have h4:r.c*18315+r.c*(y-18315)=r.c*y:=by
  rw[←Nat.mul_add,Nat.add_sub_of_le (by omega)]
 have h5:r.c*18315+r.c*(r.alpha-18315)=r.c*r.alpha:=by
  rw[←Nat.mul_add,Nat.add_sub_of_le (by omega)]
 have h6:y*y+r.alpha*r.beta≤y*r.alpha+y*r.beta:=by
  have hm:=Nat.mul_le_mul_left (r.beta-y) ha
  rw[Nat.sub_mul,Nat.sub_mul] at hm
  have h₁:=Nat.mul_le_mul_right r.alpha hb
  have h₂:=Nat.mul_le_mul_right y hb
  rw[mul_comm r.beta r.alpha] at h₁ hm
  rw[mul_comm r.beta y] at h₂ hm
  clear * - hm h₁ h₂; omega
 have h7:r.c*y=y*r.alpha+y*r.beta+2*y:=by rw[←he];ring
 have h8:r.c*r.alpha=r.alpha*r.alpha+r.alpha*r.beta+2*r.alpha:=by rw[←he];ring
 clear * - he h1 h2 h4 h5 h6 h7 h8; omega
end Valid
end ListRate
end Aster71
end
section
noncomputable section
namespace Aster71.ListRate
private theorem interpolate_price{m c H h u t μ:ℝ}
  (hm:0< m)(hc:0≤c)(hcm:c≤ m)(hh:h≤H)
  (hμ:h≤ m*μ)(hprice:(u+H-t)*m≤c*H):
  u+h-t≤c*μ:=by
 apply le_of_mul_le_mul_right _ hm
 have h1:=mul_le_mul_of_nonneg_left hμ hc
 have h2:=mul_nonneg (sub_nonneg.mpr hcm) (sub_nonneg.mpr hh)
 linarith only[h1,h2,hprice]
namespace Valid
variable{r:ListRate}{d:ℕ}(h:r.Valid d)
include h in
theorem adjusted_cross{n μ u δ:ℝ}
  (hu:u≤65534+d)(hn:n≤262144)(hμ:0≤μ)(hle:μ≤1)
  (hδ:0≤δ)(hfloor:u-2≤n*μ)
  (hbulk:d≤13500→μ≤1/3→n*(1-μ)≤178295+4*δ):
  u-2≤(r.cross:ℝ)*(μ+δ/120000):=by
 obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hcr,_⟩:=h.good
 rcases hcr with hfull | ⟨hsmall,hcross⟩
 · rw[hfull,Nat.cast_ofNat]
   linarith only[hfloor,mul_le_mul_of_nonneg_right hn hμ,hδ]
 have hc:(r.cross:ℝ)=178295+(65532+r.hi:ℝ):=by exact_mod_cast hcross
 have hl:(243438:ℝ)≤r.cross:=by
  linarith only[hc,Nat.cast_nonneg (α:=ℝ) r.hi]
 have ha:u-2≤65532+(r.hi:ℝ):=by
  have hd:(d:ℝ)≤r.hi:=by exact_mod_cast h.right
  linarith only[hu,hd]
 have hx:=mul_le_mul_of_nonneg_right hl hδ
 rcases le_or_gt μ (1/3) with hm|hm
 · have hb:=hbulk (h.right.trans hsmall) hm
   have h₁:=mul_le_mul_of_nonneg_right hfloor (sub_nonneg.mpr hle)
   have h₂:=mul_le_mul_of_nonneg_right hb hμ
   have h₃:=mul_le_mul_of_nonneg_right ha hμ
   have h₄:=mul_le_mul_of_nonneg_right hm hδ
   have h₅:=congrArg (fun v:ℝ=>v*μ) hc
   linarith only[h₁,h₂,h₃,h₄,h₅,hx,hδ]
 · have hh:(r.hi:ℝ)≤13500:=by exact_mod_cast hsmall
   linarith only[ha,hh,hm,hx,hδ,mul_le_mul_of_nonneg_right hl hμ]
include h in
theorem miss{μ h':ℝ}
  (hmax:h'≤65534+d)(hbound:h'-2≤r.cross*μ):
  (r.alpha:ℝ)+h'-65532≤r.c*μ:=by
 obtain⟨_,_,_,_,_,_,_,_,hcm,_,_,_,_,_,_,_,hh,_,hcr,hp,_⟩:=h.good
 have hm:(0:ℝ)<r.cross:=by exact_mod_cast (show 0<r.cross by omega)
 have hm':(65532:ℝ)+r.hi≤r.cross:=by exact_mod_cast hh
 have hh':h'-2≤(65532:ℝ)+r.hi:=by
  have h':(d:ℝ)≤r.hi:=by exact_mod_cast h.right
  linarith only[h',hmax]
 have hp':((r.alpha:ℝ)+r.hi+2)*r.cross≤(r.c:ℝ)*(65532+r.hi):=by
  exact_mod_cast hp
 have hfinal:=interpolate_price (u:=(r.alpha:ℝ)) (t:=65530) (c:=(r.c:ℝ))
  hm (by positivity) (by exact_mod_cast hcm) hh' hbound (by linarith only[hp'])
 linarith only[hfinal]
include h in
theorem impossible{μ u s:ℝ}
  (hs:s≤r.alpha)(hu:u≤65534+d)(hcross:u-2≤(r.cross:ℝ)*μ)
  (hminor:(r.c:ℝ)*(s-18315+(r.beta-s)*μ) ≤
   s*s-(d:ℝ)*d+2*s+(r.beta-s)*(s+u-65533)):False:=by
 obtain⟨_,_,_,_,_,_,_,ha,hb,_,_,he⟩:=h.bounds
 have hA:(r.alpha:ℝ)≤r.beta:=by exact_mod_cast hb.le
 have he':(r.alpha:ℝ)+r.beta+2=r.c:=by exact_mod_cast he
 have hdet:=h.determinant (le_refl _) hb.le
 have hl:(r.alpha:ℝ)*r.alpha+2*r.alpha+10 ≤
   (r.c:ℝ)*((r.alpha-18315:ℕ):ℝ)+(d:ℝ)*d:=by exact_mod_cast hdet
 rw[Nat.cast_sub ha.le,Nat.cast_ofNat] at hl
 have h1:=mul_le_mul_of_nonneg_left (h.miss hu hcross)
  (sub_nonneg.mpr (hs.trans hA))
 have h2:=congrArg (fun x:ℝ=>x*(s-r.alpha)) he'
 linarith only[hminor,hl,h1,h2,hs,hA]
end Valid
end Aster71.ListRate
end
end
noncomputable section
namespace Aster71
open Finset Polynomial ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical
structure ListDistribution(f:ListFamily) where
 support:Finset K
 inside:support⊆f.labels
 weight:K→ℝ
 pos:∀z∈support,0≤weight z
 total: ∑z∈support,weight z=1
 atom:∀z∈support,262144*weight z≤5
namespace ListDistribution
variable{f:ListFamily}(p:ListDistribution f){s:Finset I}
def hit(i:I):= ∑z∈p.support,if i∈f.hits z then p.weight z else 0
theorem hit_nonneg(i:I):0≤p.hit i:=by
 apply sum_nonneg
 intro z hz
 exact ite_nonneg (p.pos z hz) le_rfl
theorem hit_le(i:I):p.hit i≤1:=by
 rw[←p.total]
 apply sum_le_sum
 intro z hz
 split_ifs
 · exact le_rfl
 · exact p.pos z hz
theorem sum_hit(s:Finset I):
  ∑i∈s,p.hit i =
   ∑z∈p.support,p.weight z*((s ∩ f.hits z).card:ℝ):=by
 unfold hit
 rw[sum_comm]
 apply sum_congr rfl
 intro z _
 rw[←sum_filter,show s.filter (fun i=>i∈f.hits z)=s ∩ f.hits z by
  ext i;simp,sum_const,nsmul_eq_mul,mul_comm]
theorem except(v:K→ℕ)(a:ℕ)(z:K)
  (hd:v z≤262144)
  (hs:∀y∈p.support,y≠z→v y≤a):
  ∑y∈p.support,p.weight y*(v y:ℝ)≤a+5:=by
 calc
  _≤ ∑y∈p.support,(p.weight y*(a:ℝ)+if y=z then 5 else 0):=by
   apply sum_le_sum
   intro y hy
   by_cases he:y=z
   · subst y
     rw[ite_eq_left rfl]
     have hd':(v z:ℝ)≤262144:=by exact_mod_cast hd
     have hz:=mul_le_mul_of_nonneg_left hd' (p.pos z hy)
     have hn:=mul_nonneg (p.pos z hy) (Nat.cast_nonneg (α:=ℝ) a)
     linarith only[p.atom z hy,hz,hn]
   · rw[ite_eq_right he,add_zero]
     exact mul_le_mul_of_nonneg_left (by exact_mod_cast hs y hy he) (p.pos y hy)
  _≤_:=by
   rw[sum_add_distrib, ←sum_mul,p.total,one_mul,sum_ite_eq']
   split_ifs<;>linarith
theorem hit_cap(b:f.Basis)(hd:b.d≤13500){i:I}
  (hmin:∀j∈s,p.hit i≤p.hit j)(hi:1-p.hit i≤1/3)
  (z:K)(hz:z∈p.support):
  (s ∩ f.hits z).card≤178295+4*b.saving z:=by
 have hs: ∑j∈s ∩ f.hits z,p.hit j≤131081:=by
  rw[p.sum_hit]
  have hh:=p.except (fun y=>((s ∩ f.hits z) ∩ f.hits y).card) 131076 z
   (by rw[←IRSProfile.card_index];exact card_le_univ _) (by
     intro y hy hne
     have hd:=f.pair_hits (p.inside hz) (p.inside hy) hne.symm
     rw[inter_assoc]
     exact(card_le_card (inter_subset_right (s₁:=s))).trans (hd.trans (by decide)))
  exact hh.trans_eq (by norm_num)
 have hf:∀j∈s ∩ f.hits z,(2:ℝ)/3≤p.hit j:=by
  intro j hj
  exact le_trans (by linarith only[hi]) (hmin j (mem_inter.mp hj).1)
 have hconst:=(sum_le_sum hf).trans hs
 rw[sum_const,nsmul_eq_mul] at hconst
 have hu:(s ∩ f.hits z).card≤196630:=by
  exact_mod_cast (show((s ∩ f.hits z).card:ℝ)≤196630 by linarith only[hconst])
 have ht:(s ∩ f.hits z).card≤(f.hits z).card:=card_le_card inter_subset_right
 unfold ListFamily.Basis.saving
 clear * - hd hu ht; omega
def credit(b:f.Basis):= ∑z∈p.support,p.weight z*(b.saving z:ℝ)
theorem bulk(b:f.Basis)(hd:b.d≤13500){i:I}
  (hmin:∀j∈s,p.hit i≤p.hit j)(hi:1-p.hit i≤1/3):
  (s.card:ℝ)*(1-(1-p.hit i))≤178295+4*p.credit b:=by
 rw[sub_sub_cancel]
 have h:=sum_le_sum hmin
 rw[sum_const,nsmul_eq_mul,p.sum_hit] at h
 refine h.trans ?_
 calc
  _≤ ∑z∈p.support,(p.weight z*178295+4*(p.weight z*(b.saving z:ℝ))):=by
   apply sum_le_sum
   intro z hz
   have hc:((s ∩ f.hits z).card:ℝ)≤178295+4*(b.saving z:ℝ):=by
    exact_mod_cast p.hit_cap b hd hmin hi z hz
   exact(mul_le_mul_of_nonneg_left hc (p.pos z hz)).trans_eq (by ring)
  _=_:=by rw[sum_add_distrib, ←sum_mul, ←mul_sum,p.total,one_mul];rfl
theorem except_restricted(v:K→ℕ)(a:ℕ)(z:K)
  (hd:v z≤a+83849)
  (hs:∀y∈p.support,y≠z→v y≤a):
  ∑y∈p.support,p.weight y*(v y:ℝ)≤a+2:=by
 calc
  _≤ ∑y∈p.support,(p.weight y*(a:ℝ)+if y=z then 2 else 0):=by
   apply sum_le_sum
   intro y hy
   by_cases he:y=z
   · subst y
     rw[ite_eq_left rfl]
     have hd':(v z:ℝ)≤(a:ℝ)+83849:=by exact_mod_cast hd
     have hz:=mul_le_mul_of_nonneg_left hd' (p.pos z hy)
     linarith only[p.atom z hy,hz]
   · rw[ite_eq_right he,add_zero]
     exact mul_le_mul_of_nonneg_left (by exact_mod_cast hs y hy he) (p.pos y hy)
  _≤_:=by
   rw[sum_add_distrib, ←sum_mul,p.total,one_mul,sum_ite_eq']
   split_ifs<;>linarith
theorem reduced(b:Duo P1.node f.r s 131076)(hsz:s.card≤b.a+83849):
  ∑i∈s,p.hit i≤(b.a:ℝ)+2:=by
 let v (y:K):=(s ∩ f.hits y).card
 rw[p.sum_hit]
 have singled:∃z:K, ∀y,y∈p.support→y≠z→ b.P≠f.g y*b.Q:=by
  by_cases he:∃z∈p.support,b.P=f.g z*b.Q
  · obtain⟨z,hz,hp⟩:=he
    refine⟨z,fun y hy hne H=> ?_⟩
    have hq:b.Q≠0:=by
     intro h
     apply b.det_ne
     simp[hp,h]
    exact f.distinct (p.inside hy) (p.inside hz) hne
     (mul_right_cancel₀ hq (H.symm.trans hp))
  · exact⟨0,fun y hy _ hp=>he ⟨y,hy,hp⟩⟩
 obtain⟨z,hz⟩:=singled
 apply p.except_restricted v b.a z
 · exact(card_le_card (inter_subset_left (s₁:=s) (s₂:=f.hits z))).trans hsz
 intro y hy hne
 have ht:v y≤(b.P-f.g y*b.Q).natDegree:=by
  apply Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero
   (sub_ne_zero.mpr (hz y hy hne)) P1.node.injective.injOn
  intro i hi
  obtain⟨hi,hj⟩:=mem_inter.mp hi
  rw[eval_sub,eval_mul,f.mem_hits.mp hj,b.left i hi,sub_self]
 apply ht.trans
 apply(natDegree_sub_le ..).trans
 refine max_le b.fitL.num ?_
 rcases b.fitL.den with hq|hq
 · simp[hq]
 apply natDegree_mul_le.trans
 have:=f.degree (p.inside hy)
 omega
theorem find_site(b:Duo P1.node f.r s 131076)(hs:s.Nonempty)
  (hsz:s.card≤b.a+83849):
  ∃i∈s,0≤1-p.hit i ∧
   (s.card:ℝ)-b.a-2≤ s.card*(1-p.hit i)∧(∀j∈s,p.hit i≤p.hit j):=by
 obtain⟨i,hi,hmin⟩:=exists_min_image s p.hit hs
 refine⟨i,hi,sub_nonneg.mpr (p.hit_le i),?_,hmin⟩
 · have hx:=(sum_le_sum hmin).trans (p.reduced b hsz)
   rw[sum_const,nsmul_eq_mul] at hx
   linarith only[hx]
theorem sum_base(i:I)(x y:ℝ):
  ∑z∈p.support,p.weight z*(if i∈f.hits z then x else y) =
   x+(y-x)*(1-p.hit i):=by
 calc
  _= ∑z∈p.support,(p.weight z*y+(x-y)*
    (if i∈f.hits z then p.weight z else 0)):=by
   apply sum_congr rfl
   intro z _
   split_ifs<;>ring
  _=_:=by
   rw[sum_add_distrib, ←sum_mul, ←mul_sum,p.total]
   unfold hit
   ring
theorem minor_false(b:f.Basis){r:ListRate}(hr:r.Valid b.d)
  (g:Duo P1.node f.r s 131076)(hs:s.Nonempty){x₀ A:ℕ}
  (hx₁:b.d≤x₀)(hx₂:x₀≤r.alpha)
  (ha:A+g.a+65534≤x₀+s.card)
  (hm:∀i∈s,(r.c:ℝ) *
    ∑z∈p.support,p.weight z*(if i∈f.hits z then ((x₀-b.heightDiscount z:ℕ):ℝ)
     else ((r.beta-b.heightDiscount z:ℕ):ℝ)) ≤
    ((x₀*x₀-b.d*b.d+2*x₀+(r.beta-x₀)*(A+1):ℕ):ℝ)):False:=by
 have bound:=b.restrict_bound P1.node.injective g (subset_univ _)
 have hsize:s.card≤65534+b.d+g.a:=by
  have:=b.leftSize
  have:=b.rightSize
  have:=g.sum
  omega
 have hsz:s.card≤g.a+83849:=by have:=b.range;omega
 obtain⟨i,hi,hμ,hfloor,hmin⟩:=p.find_site g hs hsz
 have hu:(s.card:ℝ)-g.a≤65534+b.d:=by
  rw[sub_le_iff_le_add]
  exact_mod_cast hsize
 have hn:(s.card:ℝ)≤262144:=by
  exact_mod_cast (show s.card≤262144 by rw[←IRSProfile.card_index];exact card_le_univ _)
 have hδ:0≤p.credit b:=
  sum_nonneg (fun z hz=>mul_nonneg (p.pos z hz) (Nat.cast_nonneg _))
 have hcross:=hr.adjusted_cross hu hn hμ
  (by linarith only[p.hit_nonneg i]) hδ hfloor (fun hd=>p.bulk b hd hmin)
 apply hr.impossible (s:=(x₀:ℝ)) (by exact_mod_cast hx₂) hu hcross
 obtain⟨_,_,_,_,hwidth,_,_,hα,hβ,_,_,he⟩:=hr.bounds
 have hbx:x₀≤r.beta:=hx₂.trans hβ.le
 have hbx':(x₀:ℝ)≤r.beta:=by exact_mod_cast hbx
 have hA:(A:ℝ)+g.a+65534≤x₀+(s.card:ℝ):=by exact_mod_cast ha
 have hA':=mul_le_mul_of_nonneg_left
  (show(A:ℝ)+1≤x₀+((s.card:ℝ)-g.a)-65533 by linarith only[hA])
  (sub_nonneg.mpr hbx')
 have hc:=hm i hi
 have hupper:(r.beta:ℝ)≤120000:=by
  exact_mod_cast (show r.beta≤120000 by omega)
 have hgap:(r.beta:ℝ)-x₀≤120000:=by
  linarith only[hupper,Nat.cast_nonneg (α:=ℝ) x₀]
 have hgain:(x₀:ℝ)-18315+(r.beta-x₀)*(1-p.hit i+p.credit b/120000) ≤
   ∑z∈p.support,p.weight z*(if i∈f.hits z then ((x₀-b.heightDiscount z:ℕ):ℝ)
     else ((r.beta-b.heightDiscount z:ℕ):ℝ)):=by
  calc
   _≤(x₀:ℝ)-18315+(r.beta-x₀)*(1-p.hit i)+p.credit b:=by
    linarith only[mul_le_mul_of_nonneg_right hgap hδ]
   _=(∑z∈p.support,p.weight z*(if i∈f.hits z then (x₀:ℝ)-18315
     else (r.beta:ℝ)-18315))+p.credit b:=by rw[p.sum_base];ring
   _≤_:=by
    unfold credit
    rw[←sum_add_distrib]
    apply sum_le_sum
    intro z hz
    rw[←mul_add]
    apply mul_le_mul_of_nonneg_left _ (p.pos z hz)
    have hbase (w:ℕ):(w:ℝ)-18315+b.saving z≤((w-b.heightDiscount z:ℕ):ℝ):=by
     have h:w+b.saving z≤w-b.heightDiscount z+18315:=by
      unfold ListFamily.Basis.heightDiscount
      have hh:b.saving z≤18315:=(min_le_left ..).trans (Nat.sub_le ..)
      omega
     have h':=(Nat.cast_le (α:=ℝ)).mpr h
     rw[Nat.cast_add,Nat.cast_add,Nat.cast_ofNat] at h'
     linarith only[h']
    split_ifs<;>exact hbase _
 have hw:=(mul_le_mul_of_nonneg_left hgain (Nat.cast_nonneg (α:=ℝ) r.c)).trans hc
 rw[Nat.cast_add,Nat.cast_add,Nat.cast_sub (Nat.mul_le_mul hx₁ hx₁)] at hw
 push_cast at hw
 rw[Nat.cast_sub hbx] at hw
 linarith only[hw,hA']
end ListDistribution
end Aster71
end
noncomputable section
namespace Aster71
open Polynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical
section
variable{E F σ:Type} [Field E][Field F]{f:ListFamily}{b:f.Basis}
 {ι:K →+* E}{u:E}{ρ:E →+* F}{v:F}
 {D:MvPolynomial σ E}{P Q:Polynomial (MvPolynomial σ E)}
 {φ:MvPolynomial σ E →+* F}{V W:Polynomial F}{n t y x:ℕ}
namespace ListGeneric
variable(h:ListGeneric b ι u φ ρ D P Q V W v n)
include h in
theorem proper_mix(p:Primitive V W b.d x t)(ht:0<t):
  (b.shift ι u).mixQ ρ p.A p.B≠0:=by
 let d:=b.shift ι u
 exact p.mix_nonzero d ρ v h.fresh ht h.left h.right
end ListGeneric
end
section
variable{E F σ:Type} [Field E][Field F]{f:ListFamily}{b:f.Basis}
 {ι:K →+* E}{u:E}{ρ:E →+* F}{v:F}
 {D:MvPolynomial σ E}{P Q:Polynomial (MvPolynomial σ E)}
 {φ:MvPolynomial σ E →+* F}{V W:Polynomial F}{n t y x:ℕ}
theorem size_bound_list{k:ℕ}(hk:k=262144)(hx:x≤65534):
  196610+x<k+131076:=by omega
theorem price_bound_list{s:Finset I}{a t:ℕ}(h:t+a+sᶜ.card=196610+x):
  t+a+65534≤x+s.card:=by
 have hs:=card_add_card_compl s
 rw[IRSProfile.card_index] at hs
 omega
namespace ListGeneric
variable(h:ListGeneric b ι u φ ρ D P Q V W v n)
include h in
theorem residual(p:Primitive V W b.d x t)(ht:0<t)(hx:x≤65534):
  ∃(s:Finset I) (g:Duo P1.node f.r s 131076) (A:ℕ),
   s.Nonempty∧A+g.a+65534≤x+s.card ∧
   Nonempty ((b.shift ι u).Residual (g.shift ι u) ρ p.A p.B A):=by
 let d:=b.shift ι u
 have hq:=h.proper_mix p ht
 have ha:d.a+p.A.natDegree≤196610+x:=by
  change b.a+p.A.natDegree≤_
  have:=b.leftSize
  have:=p.capA
  omega
 have hb:d.b+p.B.natDegree≤196610+x:=by
  change b.b+p.B.natDegree≤_
  have:=b.rightSize
  have:=p.capB
  omega
 have hn:=size_bound_list (k:=Fintype.card I) IRSProfile.card_index hx
 obtain⟨s,g,A,hs,hA,hG⟩:=d.retain (n:=196610+x) ha hb hq hn
 exact⟨s,g,A,hs,price_bound_list hA,hG⟩
end ListGeneric
end
end Aster71
end
end
end
section
set_option linter.all false
set_option Elab.async false
section
-- ListGraph03
-- Scalar list estimates adapted from the Koala 71.00, 71.01 and 71.08 proofs.
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 55000
noncomputable section
namespace Aster71
section
open Polynomial Finset Koala73.Geometry ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical
section
variable{E F σ:Type} [Field E][Field F]{f:ListFamily}{b:f.Basis}
 {ι:K →+* E}{u:E}{ρ:E →+* F}{v:F}{r:ListRate}
 {D:MvPolynomial σ E}{P Q:Polynomial (MvPolynomial σ E)}
 {φ:MvPolynomial σ E →+* F}{V W:Polynomial F}{n t y x:ℕ}
structure ListCurve(b:f.Basis) (ι:K →+* E) (u:E)
  (φ:MvPolynomial σ E →+* F)(D:MvPolynomial σ E)(P Q:Polynomial (MvPolynomial σ E))
  (n:ℕ)(r:ListRate) where
 valid:r.Valid b.d
 enough:2*r.beta≤n
 p:ListDistribution f
 j:K→σ→E
 samples:∀z∈p.support,b.Sample ι u D P Q n z (j z)
 cut:∀(R:MvPolynomial σ E) (height:ℕ) (order:K→ℕ),
  φ R≠0→ Cost D P Q n height R→(∀z∈p.support,order z≤262144) →
  (∀z∈p.support,Near φ (j z) (order z) R) →
  (r.c:ℝ)*(∑z∈p.support,p.weight z*(order z:ℝ))≤(height:ℝ)
namespace ListCurve
variable(C:ListCurve b ι u φ D P Q n r)
 (h:ListGeneric b ι u φ ρ D P Q V W v n)
include C in
theorem singular(h₁:r.alpha≤y)(h₂:y≤r.beta):
  φ (square P Q (y+b.d) (y-b.d)).det=0:=by
 by_contra hne
 obtain⟨hd,_,_,_,_,_,_,ha,_,hbeta,_,_⟩:=C.valid.bounds
 have hy:18315≤y:=ha.le.trans h₁
 have hn:2*y≤n:=(Nat.mul_le_mul_left _ h₂).trans C.enough
 generalize hδ:(18315:ℕ)=δ at hd hy
 have hs (z:K) (hz:z∈C.p.support):=
  ListFamily.Basis.Sample.square (C.samples z hz) (C.p.inside hz) hδ hy hn
 have hk:=C.cut _ _ (fun _=>y-δ) hne (square_cost (hd.trans hy) hn)
  (fun _ _=>by omega) (fun z hz=>Ideal.mem_sup_right (hs z hz))
 rw[←hδ,←sum_mul,C.p.total,one_mul] at hk
 have hx:r.c*(y-18315)≤y*y-b.d*b.d+2*y:=by exact_mod_cast hk
 have hdy:=Nat.mul_le_mul (hd.trans hy) (hd.trans hy)
 have he:=C.valid.determinant h₁ h₂
 omega
include C h in
theorem primitive:∃x,b.d≤x∧x<r.alpha ∧
  Nonempty (Primitive V W b.d x (r.beta+x)):=by
 obtain⟨hd,_,_,_,_,_,_,ha,hb,_,_,_⟩:=C.valid.bounds
 refine jet_of_square_run (hd.trans_lt ha) hb.le h.liveL h.liveR ?_
 intro y h₁ h₂
 have hn:2*y≤n:=(Nat.mul_le_mul_left _ h₂).trans C.enough
 exact(h.presents.square_zero (by omega:y+b.d+(y-b.d)≤n)).mp (C.singular h₁ h₂)
include C h in
theorem impossible : False := by
  obtain ⟨hd,_,_,_,_,_,_,ha,hb,hbeta,halpha,_⟩ := C.valid.bounds
  obtain ⟨x,hx,hx',p⟩ := C.primitive h
  let p' := Classical.choice p
  obtain ⟨s,g,T,hs,hT,H⟩ := h.residual p' (by omega) (by omega)
  let e : (Fin (x+r.beta) ⊕ Fin (r.beta-x)) ≃ Col (r.beta+b.d) (r.beta-b.d) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_sum,Fintype.card_sum]
                              simp only [Fintype.card_fin];clear * - hb hx hx'; omega)
  have hm : x+r.beta ≤ n := (show x+r.beta ≤ 2*r.beta by omega).trans C.enough
  let c := Classical.choice (p'.common h.coeff h.presents h.liveL
    (by omega) (by clear * - hb hx hx'; omega) (by omega) (by omega) hm (by omega) e)
  apply C.p.minor_false b C.valid g hs hx hx'.le hT
  intro i hi
  obtain ⟨R,hne,hw,ho⟩ := ListFamily.Basis.rectangular_witness (Classical.choice H)
    h.fresh hx (hx'.trans hb) (ha.trans hb).le C.enough e c hi
  have hc := C.cut R _ (fun z => if i ∈ f.hits z then x-b.heightDiscount z else r.beta-b.heightDiscount z) hne hw
    (fun z _ => by split_ifs <;> omega) (fun z hz => ho z (C.p.inside hz) _ (C.samples z hz))
  simpa only [Nat.cast_ite] using hc
end ListCurve
end
section
variable{E F σ τ:Type} [Field E][Field F][Finite τ]
 {f:ListFamily}{b:f.Basis}{ι:K →+* E}{u:E}{ρ:E →+* F}{v:F}
 {D:MvPolynomial σ E}{P Q:Polynomial (MvPolynomial σ E)}
 {φ:MvPolynomial σ E →+* F}{V W:Polynomial F}{n t l h c:ℕ}
 {T:Finset K}{S:Ideal (MvPolynomial τ E)}{r:ListRate}{j:K→τ→E}
namespace ListGeneric
variable(H:ListGeneric b ι u φ ρ D P Q V W v n)
include H in
theorem moving_polynomial(hn:0<n):
  ∃G,Cost D P Q n 1 G∧ ∀c,φ G≠ρ c:=by
 have hL:=H.presents.left 0 hn
 have hR:=H.presents.right 0 hn
 rw[pow_zero,one_mul] at hL hR
 let d:=b.shift ι u
 by_cases hq:eval 0 d.Q≠0
 · refine⟨P.coeff 0,fun w c _ hB=> ?_,?_⟩
   · simpa only[zero_mul,zero_add,one_mul] using hB.left 0 hn
   rw[hL]
   exact moving_base H.moving hq H.left
 have hs:eval 0 d.S≠0:=by
  intro hs
  apply d.unit_at_zero H.fresh
  rw[not_not.mp hq,hs,mul_zero,zero_mul,sub_zero]
 refine⟨Q.coeff 0,fun w c _ hB=> ?_,?_⟩
 · simpa only[zero_mul,zero_add,one_mul] using hB.right 0 hn
 rw[hR]
 exact moving_base H.moving hs H.right
include H in
theorem separator(hn:0<n)(x:σ→E):
  ∃G,φ G≠0∧Cost D P Q n 1 G∧Near φ x 1 G:=by
 obtain⟨G,hG,hc⟩:=H.moving_polynomial hn
 refine⟨G-MvPolynomial.C (MvPolynomial.eval x G),?_,fun w c hD hB=> ?_,?_⟩
 · rw[map_sub,H.coeff,sub_ne_zero]
   exact hc _
 · exact(hG w c hD hB).sub ((WeightCap.const _).mono (Nat.zero_le _))
 apply Ideal.mem_sup_right
 rw[thick_one,MvPolynomial.aeval_eq_eval,map_sub,MvPolynomial.eval_C,sub_self]
end ListGeneric
namespace Chart
variable(C:Chart φ S D P Q n l)
 (hl:CurveLevel S T j l r.c 262144 t)
 (H:ListGeneric b ι u φ ρ D P Q V W v n)
include C H hl in
theorem atom_list(hr:r.Valid b.d)(hn:0<n){z:K}(hz:z∈T):
  262144*CurveLevel.weight S T j t z≤5:=by
 let ord:=fun y:K=>if z=y then 1 else (0:ℕ)
 obtain⟨G,hG,hc,he⟩:=H.separator hn (C.point (j z))
 have hh:=C.counted hl (ord:=ord) hG hc
  (fun _ _=>by unfold ord;split_ifs<;>decide) (by
   intro y hy
   unfold ord
   split_ifs with h
   · subst y
     exact he
   apply Ideal.mem_sup_right
   exact in_thick.mpr fun _ h'=>(Nat.not_lt_zero _ h').elim)
 have hh':(r.c:ℝ)*CurveLevel.weight S T j t z≤1:=by
  simpa[ord,mul_ite,hz] using hh
 have hc:(95000:ℝ)≤r.c:=by exact_mod_cast hr.bounds.2.2.2.1
 have hp:0≤CurveLevel.weight S T j t z:=by unfold CurveLevel.weight;positivity
 linarith only[hh',mul_le_mul_of_nonneg_right hc hp,hp]
include C H in
theorem curve_list(hr:r.Valid b.d)(hn:2*r.beta≤n)
  (ht:T⊆f.labels)(hu:Set.InjOn j (T:Set K))(hs:S.IsPrime)(hd:dim S=1)
  (hj:∀z∈T,b.Sample ι u D P Q n z (C.point (j z))):
  Cap (volume S (T.image j)) 1 (curveRate S l r.c):=by
 by_contra heavy
 obtain⟨m,hm⟩:=not_linear_bound heavy (262144*l)
 rw[Nat.cast_mul,Nat.cast_ofNat] at hm
 have h₀:CurveLevel S T j l r.c 262144 m:=⟨hs,hd,hu,C.scale,hm⟩
 have hp:0<n:=by
  obtain⟨_,_,_,_,_,_,_,ha,hb,_⟩:=hr.bounds
  omega
 let p:ListDistribution f:=⟨T,ht,CurveLevel.weight S T j m,
  fun z _=>by unfold CurveLevel.weight;positivity,h₀.total,
  fun z hz=>C.atom_list h₀ H hr hp hz⟩
 let curve:ListCurve b ι u φ D P Q n r:=
  ⟨hr,hn,p,fun z=>C.point (j z),hj,fun R h order hne hc ho hv=>
   C.counted h₀ hne hc ho hv⟩
 exact curve.impossible H
end Chart
end
section
variable{E F σ τ:Type} [Field E][Field F][Finite τ]
 {f:ListFamily}{b:f.Basis}{ι:K →+* E}{u:E}{ρ:E →+* F}
 {D:MvPolynomial σ E}{G:ℕ→MvPolynomial σ E}
 {φ:MvPolynomial σ E →+* F}{n c l:ℕ}{w:σ→ℕ}
namespace ListFamily.Basis
theorem source_generic(b:f.Basis)(ι:K →+* E)(u:E)
  (hf:∀i,nodeAt ι u i≠0)
  (hφ:∀c,φ (MvPolynomial.C c)=ρ c)
  (hD:φ D≠0)(hm:∀c,φ (G 0)≠ρ c)(hn:0<n):
  ListGeneric b ι u φ ρ D (b.sourceL ι u D G n) (b.sourceR ι u D G n)
   ((translate ι u b.P).map ρ-(translate ι u b.Q).map ρ*unwind φ D G n)
   ((translate ι u b.R).map ρ-(translate ι u b.S).map ρ*unwind φ D G n)
   (φ (G 0)) n:=by
 refine⟨hφ,hf,hm,⟨hD,defect_eval hφ (unwind_coeff hD G) _ _,
  defect_eval hφ (unwind_coeff hD G) _ _⟩,?_,?_⟩
 · rw[eval_sub,eval_mul,unwind_value φ D G hn,mul_comm _ (φ (G 0))]
   rfl
 rw[eval_sub,eval_mul,unwind_value φ D G hn,mul_comm _ (φ (G 0))]
 rfl
end ListFamily.Basis
end
end
section
open MvPolynomial Finset Koala73.Geometry ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical
variable{E F σ τ:Type} [Field E][Field F]
 {f:ListFamily}{b:f.Basis}{ι:K →+* E}{u:E}{ρ:E →+* F}
 {D:MvPolynomial σ E}{G:ℕ→MvPolynomial σ E}
 {P Q:Polynomial (MvPolynomial σ E)}
 {φ:MvPolynomial σ E →+* F}{n c l:ℕ}{w:σ→ℕ}
namespace Embedding
variable(B:Embedding E σ τ)
variable[Finite τ]{r:ListRate}{T:Finset K}{j:K→σ→E}
theorem curve_list(hr:r.Valid b.d)(hn:2*r.beta≤n)(hl:0<l)
  (hf:∀i,nodeAt ι u i≠0)(hφ:∀c,φ (MvPolynomial.C c)=ρ c)
  (hD:φ D≠0)(hm:∀c,φ (G 0)≠ρ c)
  (h:B.Realizes D (b.sourceL ι u D G n) (b.sourceR ι u D G n) n l)
  (hd:dim (B.pull (RingHom.ker φ))=1)
  (ht:T⊆f.labels)(hj:Set.InjOn j (T:Set K))
  (hu:∀z∈T,eval (j z) D≠0)
  (hG:∀z∈T, ∀i<n,eval (j z) (G i) =
   (eval (j z) D)^i*(translate ι u (f.g z)).coeff i):
  Cap (volume (B.pull (RingHom.ker φ)) (T.image (B.image ∘ j))) 1
   (curveRate (B.pull (RingHom.ker φ)) l r.c):=by
 have hi:0<n:=by
  obtain⟨_,_,_,_,_,_,_,ha,hb,_⟩:=hr.bounds
  omega
 have H:=b.source_generic ι u hf hφ hD hm hi
 have hp:(B.pull (RingHom.ker φ)).IsPrime:=
  (RingHom.ker_isPrime φ).comap B.tile
 have hji:Set.InjOn (B.image ∘ j) (T:Set K):=
  fun _ hx _ hy he=>hj hx hy (B.image_inj he)
 refine(B.chart φ hl h).curve_list H hr hn ht hji hp hd (fun z hz=> ?_)
 rw[Function.comp_apply,B.chart_point]
 exact b.source_sample ι u z (hu z hz) (hG z hz)
end Embedding
end
section
open MvPolynomial Finset Koala73.Geometry
open scoped Classical
variable{E σ:Type} [Field E][Fintype σ]{n a b c l:ℕ}
namespace Box
variable(p:Box σ)
theorem realizes_list{f:ListFamily}(B:f.Basis)(ι:Koala73.Protocol.K →+* E)
  (u:E){D:MvPolynomial σ E}{G:ℕ→MvPolynomial σ E}
  (ha:l*a≤p.a)(hb:l*b≤p.b)
  (h₁:WeightCap p.S a D)(h₂:WeightCap p.T b D)
  (h₃:∀i<n,WeightCap p.S (i*a+a) (G i))
  (h₄:∀i<n,WeightCap p.T (i*b+b) (G i)):
  (p.chart E).Realizes D (B.sourceL ι u D G n) (B.sourceR ι u D G n) n l:=by
 intro R h hR
 exact p.power (hR _ _ h₁ (B.source_budget ι u h₁ h₃))
  (hR _ _ h₂ (B.source_budget ι u h₂ h₄)) ha hb
end Box
end
section
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical
section
variable{E F σ:Type} [Field E][Field F][Fintype σ]
 {f:ListFamily}{b:f.Basis}{ι:K →+* E}{u:E}{ρ:E →+* F}
 {D:MvPolynomial σ E}{G:ℕ→MvPolynomial σ E}
 {φ:MvPolynomial σ E →+* F}{n a c l:ℕ}{r:ListRate}
 {T:Finset K}{j:K→σ→E}{B:Box σ}
structure ListOnCurve(f:ListFamily) (ι:K →+* E) (u:E) (j:K→σ→E)
  (T:Finset K)(B:Box σ)(l n:ℕ)
  (D:MvPolynomial σ E)(G:ℕ→MvPolynomial σ E):Prop where
 scale:0<l
 fresh:∀i,nodeAt ι u i≠0
 inside:T⊆f.labels
 inj:Set.InjOn j (T:Set K)
 unit:∀z∈T,eval (j z) D≠0
 motion:∀z∈T, ∀i<n,eval (j z) (G i) =
   (eval (j z) D)^i*(translate ι u (f.g z)).coeff i
 first:∃a,l*a≤B.a∧WeightCap B.S a D ∧
  ∀i<n,WeightCap B.S (i*a+a) (G i)
 second:∃c,l*c≤B.b∧WeightCap B.T c D ∧
  ∀i<n,WeightCap B.T (i*c+c) (G i)
attribute [-instance] Fintype.decidablePiFintype in
theorem ListOnCurve.cap(h:ListOnCurve f ι u j T B l n D G)
  (hr:r.Valid b.d)(hn:2*r.beta≤n)
  (hφ:∀c,φ (MvPolynomial.C c)=ρ c)
  (hD:φ D≠0)(hm:∀c,φ (G 0)≠ρ c)
  (hd:dim (RingHom.ker φ)=1):
  Cap (volume (RingHom.ker φ) (T.image j)) 1
   (((r.c:ℚ)*leading B (RingHom.ker φ))/l):=by
 obtain⟨a,ha,h₁,h₃⟩:=h.first
 obtain⟨c,hc,h₂,h₄⟩:=h.second
 have H:(B.chart E).Realizes D (b.sourceL ι u D G n) (b.sourceR ι u D G n) n l:=
  B.realizes_list b ι u ha hc h₁ h₂ h₃ h₄
 have he:=(B.chart E).curve_list hr hn h.scale h.fresh hφ hD hm H
  (((B.chart E).dimension _).trans hd) h.inside h.inj h.unit h.motion
 rw[←Finset.image_image,(B.chart E).volume_eq] at he
 exact he
end
section
variable{E σ:Type} [Field E][Fintype σ]{d:Derivation ℤ E E}
 {w:σ→ℕ}{n c:ℕ}{P:MvPolynomial σ E}
namespace Motion
variable(m:Motion E σ)
variable{f:ListFamily}{ι:K →+* E}{u:E}{j:K→σ→E}
 {T:Finset K}{B:Box σ}{a l:ℕ}
theorem sample_stream_list(h:∀z∈T,m.Regular d (j z))
  (h₀:∀z∈T,j z m.value=(translate ι u (f.g z)).coeff 0)
  (hd:∀c,d (ι c)=0)(hu:d u=1)
  (hc:∀i,i+1<n→(i+1:E)≠0)
  (z:K)(hz:z∈T)(i:ℕ)(hi:i<n):
  eval (j z) (m.flow d i) =
   (eval (j z) m.D)^i*(translate ι u (f.g z)).coeff i:=
 (h z hz).run (fun i=>(translate ι u (f.g z)).coeff i)
  (h₀ z hz) (translated_derivative hd hu (f.g z)) hc i hi
theorem onCurve_list(h:∀z∈T,m.Regular d (j z))
  (h₀:∀z∈T,j z m.value=(translate ι u (f.g z)).coeff 0)
  (hd:∀c,d (ι c)=0)(hu:d u=1)
  (hc:∀i,i+1<n→(i+1:E)≠0)
  (hf:∀i,nodeAt ι u i≠0)(ht:T⊆f.labels)
  (hj:Set.InjOn j (T:Set K))(hl:0<l)
  (h₁:m.Small B.S a)(h₂:m.Small B.T c)
  (ha:l*a≤B.a)(hb:l*c≤B.b):
  ListOnCurve f ι u j T B l n m.D (m.flow d):=
 ⟨hl,hf,ht,hj,fun z hz=>(h z hz).unit,m.sample_stream_list h h₀ hd hu hc,
  ⟨a,ha,h₁.denom,fun i _=>h₁.flow d i⟩,
  ⟨c,hb,h₂.denom,fun i _=>h₂.flow d i⟩⟩
end Motion
end
end
section
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical
variable{E σ τ J:Type} [Field E][Fintype σ]
 {P I:Ideal (MvPolynomial σ E)}{g:MvPolynomial σ E}
 {T:Finset J}{u:J→σ→E}{w v:J→ℕ}
 {d l:ℕ}{c b:ℚ}
open Koala73.Protocol
variable{f:ListFamily}{basis:f.Basis}{ι:K →+* E}{X₀:E}
 {D:MvPolynomial σ E}{G:ℕ→MvPolynomial σ E}{n:ℕ}{r:ListRate}
 {U S:Finset K}{j:K→σ→E}{B:Box σ}
omit [Fintype σ] in
theorem ListOnCurve.sub(h:ListOnCurve f ι X₀ j U B l n D G)(hs:S⊆U):
  ListOnCurve f ι X₀ j S B l n D G:=
 ⟨h.scale,h.fresh,Subset.trans hs h.inside,h.inj.mono hs,
  fun z hz=>h.unit z (hs hz),fun z hz=>h.motion z (hs hz),h.first,h.second⟩
attribute [-instance] Fintype.decidablePiFintype in
theorem ListOnCurve.onPrime (h : ListOnCurve f ι X₀ j U B l n D G)
    (hr : r.Valid basis.d) (hn : 2*r.beta ≤ n) (hl : l ≤ r.c)
    (hv : Set.InjOn (fun z => eval (j z) (G 0)) (U : Set K))
    (hp : P.IsPrime) (hd : dim P = 1) (hs : ∀ z ∈ U, j z ∈ zeroLocus E P) :
    Cap (load P U j (fun _ => 1)) 1 (((r.c:ℚ)/l)*coeff (B.chart E) P 1) := by
  by_cases hu : U.card ≤ 1
  · refine load_unit hd ?_
    rw [le_div_iff₀ (Nat.cast_pos.mpr h.scale)]
    exact_mod_cast (Nat.mul_le_mul_right l hu).trans (by simpa using hl)
  obtain ⟨z,hz,z',hz',hne⟩ := Finset.one_lt_card.mp (lt_of_not_ge hu)
  obtain ⟨F,inst,φ,rfl⟩ := prime_map hp
  let ρ : E →+* F := φ.comp MvPolynomial.C
  have he {p : MvPolynomial σ E} (a : K) (ha : a ∈ U) (h₀ : φ p = 0) :
      eval (j a) p = 0 := by
    rw [←aeval_eq_eval]
    exact hs a ha p h₀
  have hD : φ D ≠ 0 := fun h₀ => h.unit z hz (he z hz h₀)
  have hm (c : E) : φ (G 0) ≠ ρ c := by
    intro h₀
    have h₁ : φ (G 0 - MvPolynomial.C c) = 0 := by rw [map_sub];exact sub_eq_zero.mpr h₀
    have h₂ (a : K) (ha : a ∈ U) : eval (j a) (G 0) = c := by
      have h₃ := he a ha h₁
      rwa [eval_sub,eval_C,sub_eq_zero] at h₃
    exact hne (hv hz hz' ((h₂ z hz).trans (h₂ z' hz').symm))
  have hh := h.cap hr hn (ρ:=ρ) (fun _ => rfl) hD hm hd
  have hq : leading B (RingHom.ker φ) = coeff (B.chart E) (RingHom.ker φ) 1 := by
    rw [leading,Polynomial.leadingCoeff,coeff]
    exact congrArg _ (((B.chart E).dimension _).trans hd)
  rw [load_one h.inj,div_mul_eq_mul_div,←hq]
  exact hh
theorem ListOnCurve.all (h : ListOnCurve f ι X₀ j U B l n D G)
    (hr : r.Valid basis.d) (hn : 2*r.beta ≤ n) (hl : l ≤ r.c)
    (hv : Set.InjOn (fun z => eval (j z) (G 0)) (U : Set K)) :
    RateCap (B.chart E) I U j (fun _ => 1) 1 ((r.c:ℚ)/l) := by
  intro P _ hp hd
  rw [←load_incident]
  exact (h.sub incident_sub).onPrime hr hn hl (hv.mono incident_sub) hp hd
    (fun _ hz => (mem_incident.mp hz).2)
end
section
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical
section
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {n b s v l w p:ℕ}{Q:MvPolynomial Coord E}{x:Coord→E}{i:Coord}
 {f:ListFamily}{ι:K →+* E}{u:E}{j:K→ Coord→E}
 {T S:Finset K}{B:Box Coord}{r:ListRate}{basis:f.Basis}
 {P:Ideal (MvPolynomial Coord E)}
structure ListJetData(f:ListFamily) (ι:K →+* E) (u:E) (d:Derivation ℤ E E)
  (j:K→ Coord→E)(T:Finset K)(i:Coord)(n:ℕ):Prop where
 constant:∀c,d (ι c)=0
 unit:d u=1
 char:∀m,m+1<n→(m+1:E)≠0
 fresh:∀a,nodeAt ι u a≠0
 inside:T⊆f.labels
 values:Set.InjOn (fun z=>j z 0) (T:Set K)
 init:∀z∈T,j z 0=(translate ι u (f.g z)).coeff 0
 aligned:∀z∈T,Aligned d (j z) i
theorem ListJetData.inj(h:ListJetData f ι u d j T i n):Set.InjOn j (T:Set K):=
 fun _ hz _ hy h'=>h.values hz hy (congrFun h' 0)
theorem ListJetData.sub{a:Coord}(h:ListJetData f ι u d j T i n)
  (hs:S⊆T)(ha:a≤ i):ListJetData f ι u d j S a n:=
 ⟨h.constant,h.unit,h.char,h.fresh,Subset.trans hs h.inside,h.values.mono hs,
  fun z hz=>h.init z (hs hz),fun z hz=>(h.aligned z (hs hz)).sub ha⟩
end
section
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {n b s v l w p:ℕ}{Q:MvPolynomial Coord E}{x:Coord→E}{i:Coord}
 {f:ListFamily}{ι:K →+* E}{u:E}{j:K→ Coord→E}
 {T S:Finset K}{B:Box Coord}{r:ListRate}{basis:f.Basis}
 {P:Ideal (MvPolynomial Coord E)}
variable{M:Motion E Coord}{c:ℚ}
def Motion.check_list(M:Motion E Coord)(d:Derivation ℤ E E)
  {f:ListFamily}(basis:f.Basis)(ι:K →+* E)(u:E)(n y:ℕ):=
 (square (basis.sourceL ι u M.D (M.flow d) n) (basis.sourceR ι u M.D (M.flow d) n)
  (y+basis.d) (y-basis.d)).det
theorem Motion.Small.check_list{W:Coord→ℕ}(h:M.Small W s)(d:Derivation ℤ E E)
  (basis:f.Basis)(ι:K →+* E)(u:E){y:ℕ}
  (hy:basis.d≤y)(hn:2*y≤n):
  WeightCap W ((y*y+2*y-basis.d*basis.d)*s) (M.check_list d basis ι u n y):=by
 have hh:=(basis.source_budget (G:=M.flow d) (n:=n) ι u h.denom
  (fun _ _=>h.flow d _)).square hy hn
 have he:y*y+2*y-basis.d*basis.d=y*y-basis.d*basis.d+2*y:=by
  have:=Nat.mul_le_mul hy hy
  omega
 rw[he,add_mul]
 exact hh
theorem ListJetData.check_list(h:ListJetData f ι u d j T i n)
  (hm:∀z∈T,M.Regular d (j z))(h₀:M.value=0)
  (basis:f.Basis){y δ:ℕ}(hδ:18315=δ)(hy:δ≤y)(hn:2*y≤n):
  ∀z∈T,M.check_list d basis ι u n y∈thick (j z) (y-δ):=by
 intro z hz
 have hc:∀a∈T,j a M.value=(translate ι u (f.g a)).coeff 0:=
  by rw[h₀];exact h.init
 have hh:=M.sample_stream_list hm hc h.constant h.unit h.char z hz
 exact(basis.source_sample ι u z (hm _ hz).unit hh).square (h.inside hz) hδ hy hn
theorem Heavy.singular_graph_list(h:Heavy B P T j s v l c r.graph)
  (hr:r.Valid basis.d)(hn:2*r.x≤n)
  (hJ:ListJetData f ι u d j T i n)
  (hm:∀z∈T,M.Regular d (j z))(h₀:M.value=0)
  (hs:M.Small B.S s)(hv:M.Small B.T v):
  Still (M.differential d) P 1600000 (M.check_list d basis ι u n r.x):=by
 obtain⟨hd,hx,_⟩:=hr.bounds
 have h':basis.d≤r.x:=hd.trans (le_trans (by decide) hx)
 have hfee:Tariff B s v (M.check_list d basis ι u n r.x) (r.wt basis.d):=
  ⟨hs.check_list _ _ _ _ h' hn,hv.check_list _ _ _ _ h' hn⟩
 have ht:=hr.charges.2.1
 have hw:18315<r.x:=by omega
 generalize hδ:(18315:ℕ)=δ at hw ht
 exact h.still hfee (t:=r.x-δ) (by omega)
  (by rw[mul_comm _ r.graph];omega)
  (hJ.check_list hm h₀ basis hδ hw.le hn)
  (fun z hz=>Tangent.thickened (hm z hz).velocity _) (Motion.controlled hs hv hm).deriv
end
end
end Aster71
end
end
end
section
-- ListGraph04
-- Scalar list estimates adapted from the Koala 71.00, 71.01 and 71.08 proofs.
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71
section
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical
variable{E F:Type} [Field E][Field F]{d:Derivation ℤ E E}
 {φ:MvPolynomial (Fin 4) E →+* F}{δ:Derivation ℤ F F}{M:Motion E (Fin 4)}
 {n a b k x:ℕ}{u:E}{ι:K →+* E}
variable{f:ListFamily}{b:f.Basis}
abbrev ListProjectivePair(φ:MvPolynomial (Fin 4) E →+* F) (b:f.Basis)
  (ι:K →+* E)(u:E)(G:Polynomial F)(x n:ℕ):=
 Primitive (row φ ι u G b.P b.Q) (row φ ι u G b.R b.S) b.d x n
namespace Orbit
variable(h:Orbit φ M d δ)
include h
theorem pair_list (hc : ∀ a, d (ι a) = 0) (hu : d u = 1)
    (hchar : ∀ i, i+1 < n → (i+1:E) ≠ 0)
    (hf : ∀ i, nodeAt ι u i ≠ 0)
    (hm : ∀ c, φ (MvPolynomial.X M.value) ≠ baseMap φ c)
    (hx : b.d < x) (hn : 2*x ≤ n) (hs : φ (M.check_list d b ι u n x) = 0) :
    ∃ y, b.d ≤ y ∧ y < x ∧
      ∃ q : ListProjectivePair φ b ι u (unwind φ M.D (M.flow d) n) y n,
        sweep δ q.A = 0 ∧ sweep δ q.B = 0 := by
  have hh := b.source_generic ι u hf (φ:=φ) (ρ:=baseMap φ) (G:=M.flow d)
    (fun _ => rfl) h.denom (by rw [Motion.flow];exact hm) (by omega : 0<n)
  have hv := (hh.presents.square_zero (by omega : x+b.d+(x-b.d) ≤ n)).mp hs
  have hc' (i : ℕ) (hi : i+1 < n) : (i+1:F) ≠ 0 := by
    simpa only [map_add,map_natCast,map_one] using
      (map_ne_zero_iff (baseMap φ) (baseMap φ).injective).mpr (hchar i hi)
  have hm₁ := h.horizontal_row hc hu hchar b.P b.Q
  have hm₂ := h.horizontal_row hc hu hchar b.R b.S
  exact continue_n (d:=δ) (E:=F) (k:=b.d) (x:=x) hn hc' hh.liveL hh.liveR hm₁ hm₂ hx hv
end Orbit
end
section
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {n b s v l w p:ℕ}{Q:MvPolynomial Coord E}{x:Coord→E}{i:Coord}
 {f:ListFamily}{ι:K →+* E}{u:E}{j:K→ Coord→E}
 {T S:Finset K}{B:Box Coord}{r:ListRate}{basis:f.Basis}
 {P:Ideal (MvPolynomial Coord E)}
variable{F:Type} [Field F]{φ:MvPolynomial Coord E →+* F}{c:ℚ}{m:ℕ}
structure ListReconstruction(φ:MvPolynomial Coord E →+* F) (basis:f.Basis)
  (ι:K →+* E)(u:E)(M:Motion E Coord)(d:Derivation ℤ E E)
  (n x:ℕ) where
 deriv:Derivation ℤ F F
 orbit:Orbit φ M d deriv
 moving:∀a,φ (MvPolynomial.X M.value)≠baseMap φ a
 clear:Fractions φ
 size:ℕ
 lower:basis.d≤ size
 upper:size<x
 pair_list:ListProjectivePair φ basis ι u (unwind φ M.D (M.flow d) n) size n
 left:sweep deriv pair_list.A=0
 right:sweep deriv pair_list.B=0
end
section
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical
variable{E F:Type} [Field E][Field F]{d:Derivation ℤ E E}
 {φ:MvPolynomial (Fin 4) E →+* F}{δ:Derivation ℤ F F}{M:Motion E (Fin 4)}
 {n a k x s:ℕ}{w:Fin 4→ℕ}{r:ListRate}{u:E}{ι:K →+* E}
variable{f:ListFamily}{b:f.Basis}
theorem ListRate.Valid.block(h:r.Valid a)(hk:k=1000000)
  (hd:a≤x)(hx:x<r.x)(s:ℕ):
  tariff a x k (x+a)*s+(2*x+k)*s≤k*(51000*s):=by
 rw[←add_mul,←mul_assoc]
 apply Nat.mul_le_mul_right
 obtain⟨_,_,_,_,hh⟩:=h.charges
 have h1:=Nat.mul_le_mul hd hd
 have h2:=Nat.mul_le_mul hx.le hx.le
 unfold ListRate.wt at hh
 unfold tariff
 rw[←hk] at hh
 have he:k*51000=51000000000:=by rw[hk]
 rw[he]
 have h3:=Nat.mul_le_mul_right k (Nat.add_le_add_right hx.le a)
 rw[mul_comm k (x+a)]
 rw[show r.x+a+2=(r.x+a)+2 from rfl,add_mul] at hh
 clear * - hk hx hh h1 h2 h3; omega
namespace ListReconstruction
variable(h:ListReconstruction φ b ι u M d n x)
def A:=back (baseMap φ) u h.pair_list.A.leadingCoeff⁻¹ h.pair_list.A
def B:=back (baseMap φ) u h.pair_list.A.leadingCoeff⁻¹ h.pair_list.B
include h in
theorem center(hu:d u=1):h.deriv (baseMap φ u)=1:=by
 have he:h.deriv (baseMap φ u)=baseMap φ (d u):=h.orbit.base _
 rw[he,hu,map_one]
include h in
theorem fixed(hu:d u=1):coeffDer h.deriv h.A=0∧coeffDer h.deriv h.B=0:=
 let hf:=back_scale_fixed (h.center hu) h.left
 ⟨back_fixed (h.center hu) h.left hf,back_fixed (h.center hu) h.right hf⟩
include h in
theorem normalized:h.A.coeff h.pair_list.A.natDegree=1:=
 back_unit _ _ h.pair_list.nonzeroA
end ListReconstruction
end
section
open Polynomial Finset ProximityPrize.Benchmark Koala73.Geometry Koala73.Protocol
open scoped Classical
section
variable{E F:Type} [Field E][Field F]{d:Derivation ℤ E E}
 {φ:MvPolynomial (Fin 4) E →+* F}{δ:Derivation ℤ F F}{M:Motion E (Fin 4)}
 {n a k x s:ℕ}{w:Fin 4→ℕ}{r:ListRate}{u:E}{ι:K →+* E}
variable{f:ListFamily}{b:f.Basis}
variable{χ:K →+* F}{z v:F}{P Q A B:Polynomial F}
theorem mix_unit_list(b:f.Basis)(h:IsCoprime A B)
  (hf:∀i,χ (P1.node i)≠v)
  (hv:eval v (b.mixP χ A B)=z*eval v (b.mixQ χ A B)):
  eval v (b.mixQ χ A B)≠0:=by
 have hh:eval v (b.P.map χ)*eval v (b.S.map χ) -
   eval v (b.Q.map χ)*eval v (b.R.map χ)≠0:=by
  rw[←eval_mul,←eval_mul,←eval_sub,←Polynomial.map_mul,←Polynomial.map_mul,
   ←Polynomial.map_sub,b.det,locator,Polynomial.map_prod,eval_prod]
  exact prod_ne_zero_iff.mpr fun i _=>by
   rw[Polynomial.map_sub,map_X,map_C,eval_sub,eval_X,eval_C]
   exact sub_ne_zero.mpr (hf i).symm
 intro hq
 rw[hq,mul_zero] at hv
 simp only[Duo.mixP,Duo.mixQ,eval_add,eval_mul] at hv hq
 have ha:eval v A=0:=by
  apply mul_left_cancel₀ hh
  rw[mul_zero]
  linear_combination eval v (b.S.map χ)*hv-eval v (b.R.map χ)*hq
 have hb:eval v B=0:=by
  apply mul_left_cancel₀ hh
  rw[mul_zero]
  linear_combination eval v (b.P.map χ)*hq-eval v (b.Q.map χ)*hv
 obtain⟨x,y,he⟩:=h
 have he':=congrArg (eval v) he
 rw[eval_add,eval_mul,eval_mul,ha,hb,mul_zero,mul_zero,zero_add,eval_one] at he'
 exact zero_ne_one he'
end
section
variable{E F:Type} [Field E][Field F]{d:Derivation ℤ E E}
 {φ:MvPolynomial (Fin 4) E →+* F}{δ:Derivation ℤ F F}{M:Motion E (Fin 4)}
 {n a k x s:ℕ}{w:Fin 4→ℕ}{r:ListRate}{u:E}{ι:K →+* E}
variable{f:ListFamily}{b:f.Basis}
variable{χ:K →+* F}{z v:F}{P Q A B:Polynomial F}
namespace ListReconstruction
variable(h:ListReconstruction φ b ι u M d n x)
def num:=b.mixP ((baseMap φ).comp ι) h.A h.B
def den:=b.mixQ ((baseMap φ).comp ι) h.A h.B
theorem normalizer:h.pair_list.A.leadingCoeff⁻¹≠0:=
 inv_ne_zero (leadingCoeff_ne_zero.mpr h.pair_list.nonzeroA)
theorem coprime:IsCoprime h.A h.B:=
 back_coprime h.pair_list.gcd _ _ h.normalizer
theorem neA:h.A≠0:=back_ne _ _ h.normalizer h.pair_list.nonzeroA
theorem neB:h.B≠0:=back_ne _ _ h.normalizer h.pair_list.nonzeroB
theorem value(hf:∀i,nodeAt ι u i≠0)(hn:0<n):
  eval (baseMap φ u) h.num=φ (MvPolynomial.X M.value)*eval (baseMap φ u) h.den:=by
 have hh:=b.source_generic ι u hf (φ:=φ)
  (ρ:=baseMap φ) (G:=M.flow d) (fun _=>rfl) h.orbit.denom
  (by rw[Motion.flow];exact h.moving) hn
 obtain⟨G,hG⟩:=h.pair_list.contact
 have hc:=congrArg (eval (0:F)) hG
 unfold row at hc
 rw[eval_add,eval_mul,eval_mul,eval_mul,eval_pow,eval_X,zero_pow hn.ne',zero_mul,
  hh.left,hh.right] at hc
 change (eval 0 ((translate ι u b.P).map (baseMap φ)) -
  φ (MvPolynomial.X M.value)*eval 0 ((translate ι u b.Q).map (baseMap φ)))*eval 0 h.pair_list.A +
  (eval 0 ((translate ι u b.R).map (baseMap φ)) -
  φ (MvPolynomial.X M.value)*eval 0 ((translate ι u b.S).map (baseMap φ)))*eval 0 h.pair_list.B=0 at hc
 simp only[shifted_value] at hc
 simp only[num,den,Duo.mixP,Duo.mixQ,eval_add,eval_mul,A,B,back_value]
 linear_combination h.pair_list.A.leadingCoeff⁻¹*hc
theorem unit(hf:∀i,nodeAt ι u i≠0)(hn:0<n):
  eval (baseMap φ u) h.den≠0:=by
 apply mix_unit_list _ h.coprime _ (h.value hf hn)
 intro i he
 apply hf i
 exact sub_eq_zero.mpr ((baseMap φ).injective he)
theorem constMap(hc:∀a,d (ι a)=0):
  ∀a,h.deriv (((baseMap φ).comp ι) a)=0:=by
 intro a
 have he:h.deriv (baseMap φ (ι a))=baseMap φ (d (ι a)):=h.orbit.base _
 rw[RingHom.comp_apply,he,hc,map_zero]
theorem constants(hc:∀a,d (ι a)=0)(hu:d u=1):
  coeffDer h.deriv h.num=0∧coeffDer h.deriv h.den=0:=by
 obtain⟨ha,hb⟩:=h.fixed hu
 constructor<;>simp only[num,den,Duo.mixP,Duo.mixQ,map_add,Derivation.leibniz,ha,hb,
  coeffDer_map _ (h.constMap hc),smul_zero,zero_add]
end ListReconstruction
end
section
variable{E F:Type} [Field E][Field F]{d:Derivation ℤ E E}
 {φ:MvPolynomial (Fin 4) E →+* F}{δ:Derivation ℤ F F}{M:Motion E (Fin 4)}
 {n a k x s:ℕ}{w:Fin 4→ℕ}{r:ListRate}{u:E}{ι:K →+* E}
variable{f:ListFamily}{b:f.Basis}
variable{χ:K →+* F}{z v:F}{P Q A B:Polynomial F}
structure ListPhysical(δ:Derivation ℤ F F) (v z:F) (P Q:Polynomial F):Prop where
 deriv:δ v=1
 left:coeffDer δ P=0
 right:coeffDer δ Q=0
 live:eval v Q≠0
 value:eval v P=z*eval v Q
 num:P.natDegree≤233408
 den:Q.natDegree≤102332
namespace ListReconstruction
variable(h:ListReconstruction φ b ι u M d n x)
theorem pair_deg:
  h.A.natDegree=h.pair_list.A.natDegree∧h.B.natDegree=h.pair_list.B.natDegree:=
 ⟨back_degree _ _ h.normalizer _,back_degree _ _ h.normalizer _⟩
theorem fit(hx:x≤36798):Fit 131076 233408 h.num h.den:=by
 let g:=b.lift ((baseMap φ).comp ι)
 apply g.fitL.combine g.fitR h.A h.B
 · change b.a+h.A.natDegree≤_
   rw[h.pair_deg.1]
   have:=b.leftSize
   have:=h.pair_list.capA
   have:=h.upper
   omega
 · change b.b+h.B.natDegree≤_
   rw[h.pair_deg.2]
   have:=b.rightSize
   have:=h.pair_list.capB
   have:=h.upper
   omega
theorem physical(hc:∀a,d (ι a)=0)(hu:d u=1)
  (hf:∀i,nodeAt ι u i≠0)(hn:0<n)(hx:x≤36798):
  ListPhysical h.deriv (baseMap φ u) (φ (MvPolynomial.X M.value)) h.num h.den:=by
 obtain⟨ha,hb⟩:=h.constants hc hu
 have hq:=h.unit hf hn
 have hz:h.den≠0:=fun he=>hq (by rw[he,eval_zero])
 have hh:=(h.fit hx).den.resolve_left hz
 exact⟨h.center hu,ha,hb,hq,h.value hf hn,(h.fit hx).num,by omega⟩
end ListReconstruction
end
section
variable{E F:Type} [Field E][Field F]{d:Derivation ℤ E E}
 {φ:MvPolynomial (Fin 4) E →+* F}{δ:Derivation ℤ F F}{M:Motion E (Fin 4)}
 {n a k x s:ℕ}{w:Fin 4→ℕ}{r:ListRate}{u:E}{ι:K →+* E}
variable{f:ListFamily}{b:f.Basis}
variable{χ:K →+* F}{z v:F}{P Q A B:Polynomial F}
variable{i j:ℕ}
theorem rawJet_degree_list(hp:P.natDegree≤233408)(hq:Q.natDegree≤102332)
  (i:ℕ):(rawJet P Q i).natDegree≤131076+(i+1)*102332:=by
 induction i with
 | zero=>exact hp
 | succ i ih=>
  rw[rawJet,Nat.succ_mul]
  apply(natDegree_sub_le ..).trans
  have hd:=natDegree_derivative_le (rawJet P Q i)
  have he:=natDegree_derivative_le Q
  apply max_le
  · exact(natDegree_mul_le ..).trans (by clear * - hq ih hd; omega)
  · exact(natDegree_mul_le ..).trans ((Nat.add_le_add_right (natDegree_C_mul_le ..) _).trans
     (by omega))
theorem rawJet_value_list(h:ListPhysical δ v z P Q)(i:ℕ):
  eval v (rawJet P Q i)=(δ^[i] z)*(eval v Q)^(i+1):=by
 induction i with
 | zero=>rw[rawJet,pow_one,Function.iterate_zero_apply,h.value]
 | succ i ih=>
  have he:=congrArg δ ih
  rw[const_eval h.deriv (rawJet_fixed h.left h.right i),Derivation.leibniz,
   Derivation.leibniz_pow,const_eval h.deriv h.right,smul_eq_mul,nsmul_eq_mul,
   smul_eq_mul,smul_eq_mul,Nat.succ_sub_one] at he
  rw[rawJet,eval_sub,eval_mul,eval_mul,eval_mul,eval_C,he,ih,Function.iterate_succ_apply']
  push_cast
  ring
end
end
section
open Polynomial Finset
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}{x y:F}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}{a b:H}
 {σ:Type}{φ:MvPolynomial σ E →+* F}{ψ:MvPolynomial σ E →+* H}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
theorem ListPhysical.new_live(h:ListPhysical δ₀ v x P Q):κ Q≠0:=
 (map_ne_zero_iff κ (IsFractionRing.injective ..)).mpr fun he=>
  h.live (by rw[he,eval_zero])
theorem ListPhysical.fresh_trajectory(h:ListPhysical δ₀ v x P Q)(hd:NaturalDeriv F δ):
  ListPhysical δ (κ Polynomial.X) (κ P/κ Q) (P.map (lifted H)) (Q.map (lifted H)):=by
 refine⟨hd.var,coeffDer_map _ hd.constant _,coeffDer_map _ hd.constant _,
  ?_,?_,(natDegree_map_le ..).trans h.num,(natDegree_map_le ..).trans h.den⟩
 · rw[fresh_eval]
   exact h.new_live
 · rw[fresh_eval,fresh_eval,div_mul_cancel₀ _ h.new_live]
theorem ListPhysical.new_value(h:ListPhysical δ₀ v x P Q)(hd:NaturalDeriv F δ)(i:ℕ):
  newJet H P Q i=δ^[i] (κ P/κ Q):=by
 have hh:=rawJet_value_list (h.fresh_trajectory hd) i
 rw[←rawJet_map,fresh_eval,fresh_eval] at hh
 exact(div_eq_iff (pow_ne_zero _ h.new_live)).mpr hh
theorem ListPhysical.same_jet(h:ListPhysical δ₀ v x P Q)(i:ℕ):
  Same v (δ₀^[i] x) (newJet H P Q i):=by
 refine⟨rawJet P Q i,Q^(i+1),?_,?_,?_⟩
 · rw[eval_pow]
   exact pow_ne_zero _ h.live
 · rw[eval_pow]
   exact rawJet_value_list h i
 · rw[newJet,map_pow,div_mul_cancel₀ _ (pow_ne_zero _ h.new_live)]
end
section
open Polynomial Finset Koala73.Geometry
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}{x y:F}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}{a b:H}
 {σ:Type}{φ:MvPolynomial σ E →+* F}{ψ:MvPolynomial σ E →+* H}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
variable{r:σ→ℕ}{N g:ℕ}
theorem ListPhysical.jet_cleared(h:ListPhysical δ₀ v x P Q)(i:ℕ):
  Cleared δ₀ v Q (i+1) 131076 (δ₀^[i] x) (newJet H P Q i):=
 ⟨rawJet P Q i,rawJet_fixed h.left h.right _,rawJet_degree_list h.num h.den _,
  rawJet_value_list h _,(div_mul_cancel₀ _ (pow_ne_zero _ h.new_live)).symm⟩
theorem clear_product_list[Fintype σ]
  (hc:∀j,Cleared δ₀ v Q (r j+1) 131076
   (φ (MvPolynomial.X j)) (ψ (MvPolynomial.X j)))(a:σ →₀ ℕ):
  Cleared δ₀ v Q (a.degree+Finsupp.weight r a) (131076*a.degree)
   (φ (∏j,MvPolynomial.X j^a j)) (ψ (∏j,MvPolynomial.X j^a j)):=by
 rw[map_prod,map_prod]
 simp_rw [map_pow]
 have h:=Cleared.prod (s:=univ) (fun j _=>(hc j).pow (a j))
 have he:a.degree= ∑j,a j:=by
  rw[Finsupp.degree_eq_weight_one,Finsupp.weight_eq_sum]
  simp
 rw[Finsupp.weight_eq_sum,he]
 simp only[mul_add,mul_one,sum_add_distrib,←sum_mul] at h
 rw[add_comm,mul_comm 131076]
 exact h
def ListSheet(r:σ→ℕ)(N g:ℕ)(R:MvPolynomial σ (Polynomial k)):=
 Height 131076 g R∧ ∀a∈R.support,a.degree+Finsupp.weight r a≤N
theorem clear_terms_list[Fintype σ]{R:MvPolynomial σ (Polynomial k)}
  (hc:∀p:Polynomial k,Cleared δ₀ v Q 0 p.natDegree
   (φ (MvPolynomial.C (ν p))) (ψ (MvPolynomial.C (ν p))))
  (hv:∀j,Cleared δ₀ v Q (r j+1) 131076
   (φ (MvPolynomial.X j)) (ψ (MvPolynomial.X j)))
  (hQ:coeffDer δ₀ Q=0)(hd:Q.natDegree≤102332)
  (h:ListSheet r N g R):
  Cleared δ₀ v Q N g (φ (MvPolynomial.map ν R)) (ψ (MvPolynomial.map ν R)):=by
 rw[MvPolynomial.as_sum R,map_sum,map_sum,map_sum]
 refine Cleared.sum fun a ha=> ?_
 rw[MvPolynomial.map_monomial,MvPolynomial.monomial_eq,Finsupp.prod_fintype _ _ (by simp),
  map_mul,map_mul]
 have he:=(hc (R.coeff a)).mul (clear_product_list hv a)
 rw[zero_add] at he
 exact(he.mono (h.1 a ha)).pad (h.2 a ha) hQ hd
end
section
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}{x y:F}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord}{f:ListFamily}{b:f.Basis}{ι:K →+* E}{u:E}{s:ℕ}
structure ListOldPoint(k:Type) [Field k] [Algebra k F] [Algebra (Polynomial k) E]
  (φ:MvPolynomial Coord E →+* F)(δ₀:Derivation ℤ F F)(P Q:Polynomial F):Prop where
 old:ListPhysical δ₀ (baseMap φ (algebraMap (Polynomial k) E Polynomial.X))
  (φ (MvPolynomial.X 0)) P Q
 scale:∀a:k,baseMap φ (lifted E a)=algebraMap k F a
 fixed:∀a:k,δ₀ (algebraMap k F a)=0
 jets:∀i:Coord,φ (MvPolynomial.X i)=δ₀^[i.val] (φ (MvPolynomial.X 0))
variable[Algebra E H][Algebra k F]
variable(h:ListOldPoint k φ δ₀ P Q)(hf:Fresh k F E H)
include h hf in
theorem ListOldPoint.specialize:
  RingHom.ker (newPoint E H P Q).toRingHom≤RingHom.ker φ:=by
 refine same_prime (v:=baseMap φ (ν Polynomial.X)) (fun a=> ?_) (fun i=> ?_)
 · change Same _ _ (newPoint E H P Q (MvPolynomial.C a))
   rw[show newPoint E H P Q (MvPolynomial.C a)=algebraMap E H a from
    (newPoint E H P Q).commutes _]
   exact hf.same (baseMap φ) h.scale a
 · change Same _ _ (newPoint E H P Q (MvPolynomial.X i))
   rw[h.jets i,newPoint_var]
   exact h.old.same_jet i
include h hf in
theorem ListOldPoint.lift(R:MvPolynomial Coord (Polynomial k))
  (hR:ListSheet Fin.val N g R)(hs:φ (MvPolynomial.map ν R)=0)
  (hn:∀i<g+N*102332,(i+1:F)≠0):
  newPoint E H P Q (MvPolynomial.map ν R)=0:=by
 have hq:Q≠0:=fun hh=>h.old.live (by rw[hh,eval_zero])
 refine Cleared.continue_value (clear_terms_list (φ:=φ)
  (ψ:=(newPoint E H P Q).toRingHom) ?_ ?_ h.old.right h.old.den hR)
  h.old.deriv hq hn hs
 · intro p
   refine⟨p.map (algebraMap k F),coeffDer_map _ h.fixed _,?_,?_,?_⟩
   · exact(natDegree_map_le ..).trans (by omega)
   · rw[pow_zero,mul_one,same_map (baseMap φ) h.scale]
     rfl
   · rw[pow_zero,mul_one,←hf]
     exact((newPoint E H P Q).commutes _).symm
 · intro j
   change Cleared _ _ _ _ _ _ (newPoint E H P Q (MvPolynomial.X j))
   rw[h.jets j,newPoint_var]
   exact h.old.jet_cleared _
end
end Aster71
end
end
section
-- Scalar list estimates adapted from the Koala 71.00, 71.01 and 71.08 proofs.
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1050000
set_option maxRecDepth 14000
noncomputable section
namespace Aster71
section
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}{x y:F}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord}{f:ListFamily}{b:f.Basis}{ι:K →+* E}{u:E}{s:ℕ}
variable{R:MvPolynomial Coord E}
variable[Algebra k F][Algebra E H]
theorem ListOldPoint.orbit(h:ListOldPoint k φ δ₀ P Q)
  (hf:Fresh k F E H)(he:NaturalDeriv k d)(hd:NaturalDeriv F δ)
  (hR:newPoint E H P Q R=0)(hs:φ (pderiv 3 R)≠0):
  Orbit (newPoint E H P Q).toRingHom (scalarMotion d R) d δ:=by
 let g:=newPoint E H P Q
 have hp:g (pderiv 3 R)≠0:=fun h'=>hs (h.specialize hf h')
 have hD:g (scalarMotion d R).D≠0:=by
  change g (pderiv 3 R*pderiv 3 R)≠0
  rw[map_mul]
  exact mul_ne_zero hp hp
 refine orbit_last ?_ ?_ hR hp (scalar_fixed ..) hD (scalar_rate ..)
 · intro c
   change δ (g (C c))=g (C (d c))
   have hc (a:E):g (C a)=algebraMap E H a:=g.commutes a
   rw[hc,hc,hf.deriv he hd]
 · intro i hi
   change g ((scalarMotion d R).v i)=g (scalarMotion d R).D*δ (g (MvPolynomial.X i))
   rw[scalar_next _ _ i hi,map_mul]
   congr 1
   unfold g
   rw[newPoint_var,newPoint_var,h.old.new_value hd,h.old.new_value hd]
   exact Function.iterate_succ_apply' _ _ _
end
section
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
section
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord}{f:ListFamily}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
structure ListFixedPair(δ:Derivation ℤ H H) (b:f.Basis) (A B:Polynomial H) (y:ℕ):Prop where
 neA:A≠0
 neB:B≠0
 coprime:IsCoprime A B
 capA:A.natDegree≤y+b.d
 capB:B.natDegree+b.d≤y
 full:A.natDegree=y+b.d∨B.natDegree+b.d=y
 left:coeffDer δ A=0
 right:coeffDer δ B=0
theorem ListReconstruction.mapped_pair(h:ListReconstruction φ b ι u M d n s)
  (hd:NaturalDeriv F δ):
  ListFixedPair δ b (h.A.map (lifted H)) (h.B.map (lifted H)) h.size:=by
 let ρ:Polynomial F →+* Polynomial H:=mapRingHom (lifted H)
 have ha:(h.A.map (lifted H)).natDegree=h.pair_list.A.natDegree:=
  (natDegree_map_eq_of_injective (lifted H (F:=F)).injective h.A).trans h.pair_deg.1
 have hb:(h.B.map (lifted H)).natDegree=h.pair_list.B.natDegree:=
  (natDegree_map_eq_of_injective (lifted H (F:=F)).injective h.B).trans h.pair_deg.2
 exact⟨(Polynomial.map_ne_zero h.neA),(Polynomial.map_ne_zero h.neB),
  h.coprime.map ρ,ha.trans_le h.pair_list.capA,by rw[hb];exact h.pair_list.capB,
  by rw[ha,hb];exact h.pair_list.full,
  coeffDer_map _ hd.constant _,coeffDer_map _ hd.constant _⟩
theorem ListFixedPair.candidate(h:ListFixedPair δ b A B y)
  (r:Orbit ψ M d δ)
  (hc:∀a,d (ι a)=0)(hu:d u=1)
  (hchar:∀i,i+1<n→(i+1:E)≠0)
  (hf:∀i,nodeAt ι u i≠0)
  (hm:∀a,ψ (MvPolynomial.X M.value)≠baseMap ψ a)
  (hn:0<n)
  (he:eval (baseMap ψ u) (b.mixP ((baseMap ψ).comp ι) A B) =
   ψ (MvPolynomial.X M.value)*eval (baseMap ψ u) (b.mixQ ((baseMap ψ).comp ι) A B)):
  ∃p:ListProjectivePair ψ b ι u (unwind ψ M.D (M.flow d) n) y n,
   p.A=taylor (baseMap ψ u) A∧p.B=taylor (baseMap ψ u) B:=by
 let T:=taylorAlgHom (baseMap ψ u)
 have hd:δ (baseMap ψ u)=1:=by
  have h':δ (baseMap ψ u)=baseMap ψ (d u):=r.base _
  rw[h',hu,map_one]
 have hi:Function.Injective T:=(taylorEquiv _).injective
 have hT (P:Polynomial H):(T P).natDegree=P.natDegree:=natDegree_taylor ..
 refine⟨⟨T A,T B,(map_ne_zero_iff _ hi).mpr h.neA,(map_ne_zero_iff _ hi).mpr h.neB,
  h.coprime.map T.toRingHom,(hT _).trans_le h.capA,
  by rw[hT];exact h.capB,by rw[hT,hT];exact h.full,?_⟩,rfl,rfl⟩
 have horizontal (P:Polynomial H) (hP:coeffDer δ P=0):
   Horizontal δ (n-1) (T P):=by
  apply Horizontal.of_zero
  change sweep δ (taylor _ P)=0
  rw[translate_sweep hd,hP,map_zero]
 have hh:=((r.horizontal_row hc hu hchar b.P b.Q).mul (horizontal _ h.left)).add
  ((r.horizontal_row hc hu hchar b.R b.S).mul (horizontal _ h.right))
 have hl:∀i<n-1,(i+1:H)≠0:=by
  intro i hi
  simpa only[map_add,map_natCast,map_one] using
   (map_ne_zero_iff (baseMap ψ) (baseMap ψ).injective).mpr (hchar i (by omega))
 have h₀:=b.source_generic ι u hf (φ:=ψ) (ρ:=baseMap ψ) (G:=M.flow d)
  (fun _=>rfl) r.denom (by rw[Motion.flow];exact hm) hn
 have hc':=hh.extend_order
 rw[Nat.sub_add_cancel hn] at hc'
 refine hc' ?_ hl
 unfold row
 rw[coeff_zero_eq_eval_zero,eval_add,eval_mul,eval_mul,h₀.left,h₀.right]
 have ht (P:Polynomial H):eval 0 (T P)=eval (baseMap ψ u) P:=by
  change eval _ (taylor _ _)=_
  rw[taylor_eval,zero_add]
 have hP:eval 0 ((b.shift ι u).P.map (baseMap ψ)) =
   eval (baseMap ψ u) (b.P.map ((baseMap ψ).comp ι)):=shifted_value (baseMap ψ) ι u b.P
 have hQ:eval 0 ((b.shift ι u).Q.map (baseMap ψ)) =
   eval (baseMap ψ u) (b.Q.map ((baseMap ψ).comp ι)):=shifted_value (baseMap ψ) ι u b.Q
 have hR:eval 0 ((b.shift ι u).R.map (baseMap ψ)) =
   eval (baseMap ψ u) (b.R.map ((baseMap ψ).comp ι)):=shifted_value (baseMap ψ) ι u b.R
 have hS:eval 0 ((b.shift ι u).S.map (baseMap ψ)) =
   eval (baseMap ψ u) (b.S.map ((baseMap ψ).comp ι)):=shifted_value (baseMap ψ) ι u b.S
 simp only[ht,Motion.flow,hP,hQ,hR,hS]
 simp only[Duo.mixP,Duo.mixQ,eval_add,eval_mul] at he
 linear_combination he
end
section
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord}{f:ListFamily}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:ListRate}{W:Coord→ℕ}{l:ℕ}
structure ListContinued(ψ:MvPolynomial Coord E →+* H) (b:f.Basis)
  (ι:K →+* E)(u:E)(M:Motion E Coord)(d:Derivation ℤ E E)
  (A B:Polynomial H)(y n:ℕ):Prop where
 denom:ψ M.D≠0
 moving:∀a,ψ (MvPolynomial.X M.value)≠baseMap ψ a
 fresh:∀i,nodeAt ι u i≠0
 pair:∃p:ListProjectivePair ψ b ι u (unwind ψ M.D (M.flow d) n) y n,
   p.A=taylor (baseMap ψ u) A∧p.B=taylor (baseMap ψ u) B
theorem ListContinued.block [Infinite E] (g : ListContinued ψ b ι u M d A B y n)
    (hr : r.Valid b.d) (hk : l = 1000000)
    (hx : y < r.x) (hn : 2*r.x+l ≤ n) (hs : M.Small W s) :
    ∃ v : H, v ≠ 0 ∧ ∀ (a : Fin l → Bool) (j : Fin l → ℕ),
      Fits ψ W (l*(51000*s)) (v * ∏ i,(if a i then A else B).coeff (j i)) := by
  obtain ⟨p,hA,hB⟩ := g.pair
  have hd : b.d ≤ y := (Nat.le_add_left ..).trans p.capB
  have hk' : 0 < l := by omega
  have hm : 2*y+l ≤ n := by omega
  let e : (Fin (2*y+l) ⊕ Fin l) ≃ Col (y+b.d+l) (y-b.d+l) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_sum,Fintype.card_sum]
                              simp only [Fintype.card_fin];omega)
  have hh := b.source_generic ι u g.fresh (φ:=ψ) (ρ:=baseMap ψ) (G:=M.flow d)
    (fun _ => rfl) g.denom (by rw [Motion.flow];exact g.moving) (by omega : 0<n)
  let J := Classical.choice (p.common hh.coeff hh.presents hh.liveL
    rfl (by omega) rfl hm hm hk' e)
  have hc := b.source_budget (G:=M.flow d) (n:=n) ι u hs.denom (fun _ _ => hs.flow d _)
  obtain ⟨v,hv,he⟩ := J.back hc hs.denom rfl (by omega) rfl hd hm u one_ne_zero
  refine ⟨v,hv,fun a j => ?_⟩
  obtain ⟨Q,hQ,hq⟩ := he a j
  simp only [hA,hB,back,taylor_taylor,neg_add_cancel,taylor_zero,map_one,one_mul] at hq
  exact ⟨Q,hQ.mono (hr.block hk hd hx _),hq⟩
end
section
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord}{f:ListFamily}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:ListRate}{W:Coord→ℕ}{l:ℕ}
theorem ListContinued.singular (g : ListContinued ψ b ι u M d A B y n)
    (hy : y < s) (hn : 2*s ≤ n) :
    ψ (M.check_list d b ι u n s) = 0 := by
  obtain ⟨p,hA,hB⟩ := g.pair
  have hd := p.capB
  have hh := b.source_generic ι u g.fresh (φ:=ψ) (ρ:=baseMap ψ) (G:=M.flow d)
    (fun _ => rfl) g.denom (by rw [Motion.flow];exact g.moving) (by omega : 0<n)
  exact (hh.presents.square_zero (by omega : s+b.d+(s-b.d) ≤ n)).mpr (p.singular hy hn)
end
section
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord}{f:ListFamily}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:ListRate}{W:Coord→ℕ}{l:ℕ}
variable[Algebra E H][Algebra k F]
 {θ:MvPolynomial Coord E →ₐ[E] H}{κ₀:K →+* k}
theorem ListReconstruction.fresh_value
  (g:ListReconstruction φ b ι (ν Polynomial.X) M d n s)
  (h:Fresh k F E H)
  (hc:∀c:k,baseMap φ (lifted E c)=algebraMap k F c)
  (hi:ι=(lifted E).comp κ₀)
  (hQ:κ g.den≠0)
  (hθ:θ (MvPolynomial.X M.value)=κ g.num/κ g.den):
  eval (baseMap θ.toRingHom (ν Polynomial.X))
   (b.mixP ((baseMap θ.toRingHom).comp ι) (g.A.map (lifted H)) (g.B.map (lifted H))) =
  θ.toRingHom (MvPolynomial.X M.value) *
   eval (baseMap θ.toRingHom (ν Polynomial.X))
   (b.mixQ ((baseMap θ.toRingHom).comp ι) (g.A.map (lifted H)) (g.B.map (lifted H))):=by
 rw[base_is,Duo.mixP,Duo.mixQ,h.mix _ (h.const_map hc hi),h.mix _ (h.const_map hc hi)]
 exact(div_mul_cancel₀ _ hQ).symm.trans (congrArg (· * κ g.den) hθ.symm)
theorem ListReconstruction.continued
  (g:ListReconstruction φ b ι (ν Polynomial.X) M d n s)
  (h:Fresh k F E H)
  (hc:∀c:k,baseMap φ (lifted E c)=algebraMap k F c)
  (hi:ι=(lifted E).comp κ₀)
  (he:NaturalDeriv k d)(hd:NaturalDeriv F δ)
  (hf:∀i,nodeAt ι (ν Polynomial.X) i≠0)(hn:0<n)
  (hchar:∀i,i+1<n→(i+1:E)≠0)
  (hor:Orbit θ.toRingHom M d δ)
  (hker:RingHom.ker θ.toRingHom≤RingHom.ker φ)
  (hθ:θ (MvPolynomial.X M.value)=κ g.num/κ g.den):
  ListContinued θ.toRingHom b ι (ν Polynomial.X) M d
   (g.A.map (lifted H)) (g.B.map (lifted H)) g.size n:=by
 have hm (a:E):θ.toRingHom (MvPolynomial.X M.value)≠baseMap θ.toRingHom a:=by
  intro hh
  apply g.moving a
  have hr:MvPolynomial.X M.value-MvPolynomial.C a∈RingHom.ker θ.toRingHom:=by
   rw[RingHom.mem_ker,map_sub]
   exact sub_eq_zero.mpr hh
  have hh':=RingHom.mem_ker.mp (hker hr)
  rw[map_sub] at hh'
  exact sub_eq_zero.mp hh'
 have hQ:κ g.den≠0:=
  (map_ne_zero_iff κ (IsFractionRing.injective ..)).mpr fun h'=>
   g.unit hf hn (by rw[h',eval_zero])
 have hι (a:K):d (ι a)=0:=by rw[hi,RingHom.comp_apply,he.constant]
 exact⟨hor.denom,hm,hf,(g.mapped_pair hd).candidate hor hι he.var hchar hf hm hn
  (g.fresh_value h hc hi hQ hθ)⟩
end
section
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord}{f:ListFamily}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:ListRate}{W:Coord→ℕ}{l:ℕ}
variable[Algebra E H][Algebra k F]
 {θ:MvPolynomial Coord E →ₐ[E] H}{κ₀:K →+* k}
local notation "β₀" => algebraMap E H
theorem ListReconstruction.ratio(g:ListReconstruction φ b ι (ν Polynomial.X) M d n s)
  (h:Fresh k F E H)
  (hc:∀c:k,baseMap φ (lifted E c)=algebraMap k F c)
  (hi:ι=(lifted E).comp κ₀)
  (hQ:κ g.den≠0)
  (hθ:θ (MvPolynomial.X M.value)=κ g.num/κ g.den)
  (hg:ListContinued θ.toRingHom b ι (ν Polynomial.X) M d
   (g.A.map (lifted H)) (g.B.map (lifted H)) g.size n):
  ∃x y:H,Aff E (θ (MvPolynomial.X M.value)) x∧Aff E (θ (MvPolynomial.X M.value)) y ∧
   y*(κ g.A/κ g.B)=x∧y≠0:=by
 have hh:κ g.num=θ (MvPolynomial.X M.value)*κ g.den:=by
  rw[hθ,div_mul_cancel₀ _ hQ]
 have hm:=hg.moving
 rw[base_is] at hm
 unfold num den Duo.mixP Duo.mixQ at hh
 simp only[map_add,map_mul,h.lift_entry _ (h.const_map hc hi)] at hh
 exact aff_ratio _ _ _ _ _ _ _ hm
  ((b.shift ι (ν Polynomial.X)).unit_at_zero hg.fresh)
  ((map_ne_zero_iff κ (IsFractionRing.injective ..)).mpr g.neB) hh
end
section
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord}{f:ListFamily}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:ListRate}{W:Coord→ℕ}{l:ℕ}
variable[Algebra E H][Algebra k F]
 {θ:MvPolynomial Coord E →ₐ[E] H}{κ₀:K →+* k}
variable{e a:ℚ}
theorem ListReconstruction.rank[Infinite E](g:ListReconstruction φ b ι (ν Polynomial.X) M d n r.x)
  (h:Fresh k F E H)
  (hc:∀c:k,baseMap φ (lifted E c)=algebraMap k F c)
  (hi:ι=(lifted E).comp κ₀)
  (hQ:κ g.den≠0)
  (hθ:θ (MvPolynomial.X M.value)=κ g.num/κ g.den)
  (hg:ListContinued θ.toRingHom b ι (ν Polynomial.X) M d
   (g.A.map (lifted H)) (g.B.map (lifted H)) g.size n)
  (hr:r.Valid b.d)(hk:l=1000000)(hn:2*r.x+l≤n)
  (hW:M.Small W s)(hw:∀j,j≠M.value→1≤W j)(hs:0<s)
  (hp:RingHom.ker θ.toRingHom=RingHom.ker φ)
  (hm:dim (RingHom.ker φ)=m+1)
  (he:(MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff<e)
  (ha:e*2^(m+1)*((51000*s:ℕ):ℚ)^m≤((m+1:ℕ):ℚ)*a):
  Cap (coeffRank k g.A g.B) (m+1) a:=by
 obtain⟨x,y,hx,hy,hxy,hy'⟩:=g.ratio h hc hi hQ hθ hg
 have hu:κ g.B*(κ g.A/κ g.B)=κ g.A:=
  mul_div_cancel₀ _ ((map_ne_zero_iff κ (IsFractionRing.injective ..)).mpr g.neB)
 have h1:1∈tableSpace k g.A g.B:=
  Submodule.subset_span (Or.inl ⟨_,g.normalized⟩)
 have hi':=h.upper (φ:=θ) h1 g.coprime g.neA g.neB hu hx hy hxy hy' hw
  (show 0<l by omega) (hg.block hr hk g.upper hn hW)
 rw[hp] at hi'
 have hh:Cap (MvPolynomial.affineHilbertFunction (RingHom.ker φ)) (m+1)
   (MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff:=by
  rw[←hm]
  exact⟨_,le_rfl,le_rfl,(MvPolynomial.eventually_eval_affineHilbertPolynomial _).mono
   fun _ h=>h.ge⟩
 exact cap_from_increment (k:=l) (D:=51000*s) (by positivity) hi' hh he ha
end
section
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord}{f:ListFamily}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:ListRate}{W:Coord→ℕ}{l:ℕ}
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
def ListShortEq(k:Type)[Field k][Algebra (Polynomial k) E]
  (R:MvPolynomial Coord E):Prop:=
 ∃(S:MvPolynomial Coord (Polynomial k)) (N g:ℕ),
  ListSheet Fin.val N g S∧g+N*102332<2130706433 ∧
  R=MvPolynomial.map (algebraMap (Polynomial k) E) S
variable[Algebra k F][Algebra E H]
theorem ListOldPoint.extend(h:ListOldPoint k φ δ₀ P Q)(hf:Fresh k F E H)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hR:R∈RingHom.ker φ)(hr:ListShortEq k R):
  R∈RingHom.ker (newPoint E H P Q).toRingHom:=by
 obtain⟨S,N',g',hs,hn,rfl⟩:=hr
 refine h.lift hf S hs hR ?_
 intro i hi
 have hh:=(map_ne_zero_iff (baseMap φ) (baseMap φ).injective).mpr
  (hchar i (by omega))
 rwa[map_add,map_natCast,map_one] at hh
end
end
end Aster71
end
end
section
-- Scalar list estimates adapted from the Koala 71.00, 71.01 and 71.08 proofs.
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1050000
set_option maxRecDepth 14000
noncomputable section
namespace Aster71
section
open ProximityPrize.Benchmark Koala73.Protocol MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise
variable{E σ:Type} [Field E]
 {P J D A:Ideal (MvPolynomial σ E)}{g:MvPolynomial σ E}
 {x:σ→E}{q t n d:ℕ}{a b:ℚ}
variable{f:ListFamily}{T:Finset K}{u:K→σ→E}
 {V U:Submodule E (MvPolynomial σ E)}{z y:K}{F:I→MvPolynomial σ E}
structure ListSites(f:ListFamily) (P:Ideal (MvPolynomial σ E)) (V:Submodule E (MvPolynomial σ E))
  (T:Finset K)(u:K→σ→E)(F:I→MvPolynomial σ E):Prop where
 labels:T⊆f.labels
 entry:∀i,F i∈V
 generate:∀z∈T,∀c:Finset I,102333≤c.card →
  forms V≤P⊔siteIdeal F c⊔thick (u z) 1*forms V
 dead:∀z∈T,∀i∈f.misses z,F i∈P⊔thick (u z) 1*forms V
 point:∀z∈T,∃l U,U≤V ∧
  LocalGen P (thick (u z) 1) (thick (u z) 1*forms V^(l+1)) (forms U*forms V^l)
theorem ListFamily.many_misses(hz:z∈f.labels)(hy:y∈f.labels)(hn:y≠z)
  (b:Finset I)(hb:b⊆f.hits z)(he:b.card=159810):
  26635≤(b ∩ f.misses y).card:=by
 have hu:b ∩ f.hits y⊆f.hits z ∩ f.hits y:=inter_subset_inter hb (Subset.refl _)
 have hh:=(card_le_card hu).trans (f.pair_hits hz hy hn.symm)
 have ha:=card_inter_add_card_sdiff b (f.hits y)
 rw[ListFamily.misses,←sdiff_eq_inter_compl]
 omega
theorem ListFamily.large_set(f:ListFamily)(z:K)(c:Finset I)(hc:c⊆f.hits z)
  (hs:(f.hits z).card<c.card+159810):102333≤(c ∪ f.misses z).card:=by
 have hd:Disjoint c (f.hits z)ᶜ:=Finset.disjoint_left.mpr fun _ hi hi'=>
  mem_compl.mp hi' (hc hi)
 rw[ListFamily.misses,card_union_of_disjoint hd,card_compl,IRSProfile.card_index]
 omega
theorem ListSites.separate(h:ListSites f P V T u F):
  ∃L:ℕ,∀t n:ℕ,7*t+L≤n→ Separates P (forms V^n) (V^n) T u t:=by
 apply Layered.separate
 intro z hz
 obtain⟨l,U,hu,hg⟩:=h.point z hz
 obtain⟨n,hn⟩:∃n:ℕ,n=159810:=⟨_,rfl⟩
 obtain⟨t,ht⟩:∃t:ℕ,t=26635:=⟨_,rfl⟩
 refine⟨l,U,picks F (f.hits z) n,hu,?_,hg,?_,?_⟩
 · rw[←hn]
   exact picks_sub h.entry (f.hits z) n
 · rw[←hn]
   exact picks_generate (n:=n) (s:=f.hits z) h.entry fun c hc hs=>
    omit_sites (h.generate z hz _ (f.large_set _ _ hc (by rwa[←hn]))) (h.dead z hz)
 · intro y hy h'
   rw[←hn,←ht,lands,thick_eq_pow]
   exact picks_vanish (n:=n) (s:=f.hits z) (t:=t) h.entry (h.dead y hy)
    (fun b hb he=>by
     rw[ht]
     exact ListFamily.many_misses (h.labels hz) (h.labels hy) h' b hb (he.trans hn))
end
section
open ProximityPrize.Benchmark Koala73.Protocol Polynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise
section
variable{E σ:Type} [Field E]
 {P J D A:Ideal (MvPolynomial σ E)}{g:MvPolynomial σ E}
 {x:σ→E}{q t n d:ℕ}{a b:ℚ}
variable{f:ListFamily}{T:Finset K}{u:K→σ→E}
 {V U:Submodule E (MvPolynomial σ E)}{z y:K}{F:I→MvPolynomial σ E}
variable{p q:Polynomial (MvPolynomial σ E)}{w:Polynomial E}
 {i:ℕ}{c:E}{φ:MvPolynomial σ E →+* E}{m:ℕ}
variable{L:MvPolynomial σ E}{H:ℕ→MvPolynomial σ E}
section
variable(h:LocalData P x p q w L H n)
include h
end
variable{ρ:K →+* E}{v:E}
theorem local_dead_list
  (h:LocalData P x p q (translate ρ v (f.g z)) L H n)
  (i:I)(hi:i∈f.misses z)
  (hc:gridValue ρ v p i-gridValue ρ v q i*MvPolynomial.C (ρ (f.r i))∈P):
  gridValue ρ v q i∈P⊔thick x 1*forms (pool p q):=by
 let a:=ρ (f.r i)-ρ (eval (P1.node i) (f.g z))
 have ha:a≠0:=sub_ne_zero.mpr fun h'=>
  f.mem_misses.mp hi (ρ.injective h'.symm)
 have he:=eval_in_ideal h.inside (nodeAt ρ v i)
 rw[wrong,eval_sub,eval_mul,eval_map_apply,nodeAt,translate_eval] at he
 have hh:gridValue ρ v q i*MvPolynomial.C a∈P⊔thick x 1*forms (pool p q):=by
  have ht:=sub_mem he (Ideal.mem_sup_left hc)
  simp only[gridValue,nodeAt] at ht ⊢
  unfold a
  rw[map_sub MvPolynomial.C (ρ (f.r i)),mul_sub]
  rwa[sub_sub_sub_cancel_left] at ht
 have hu:=Ideal.mul_mem_right (MvPolynomial.C (a⁻¹)) _ hh
 rwa[mul_assoc,←map_mul,mul_inv_cancel₀ ha,map_one,mul_one] at hu
theorem local_sites_list(ht:T⊆f.labels)
  (hh:∀z∈T,∃L H,LocalData P (u z) p q (translate ρ v (f.g z)) L H n)
  (hc:∀i,gridValue ρ v p i-gridValue ρ v q i*MvPolynomial.C (ρ (f.r i))∈P):
  ListSites f P (pool p q) T u (gridValue ρ v q):=by
 refine⟨ht,fun i=>eval_in_space (pool_right p q) _,?_,?_,?_⟩
 · intro z hz c hc
   obtain⟨L,H,h⟩:=hh z hz
   have hd:q.natDegree<c.card:=lt_of_le_of_lt h.small hc
   exact pool_residue h.inside (eval_generates (nodeAt_inj ρ v) hd)
 · intro z hz i hi
   obtain⟨L,H,h⟩:=hh z hz
   exact local_dead_list h i hi (hc i)
 · intro z hz
   obtain⟨L,H,h⟩:=hh z hz
   exact h.point
variable[Fintype σ]{G:Type} [Field G]{π:MvPolynomial σ E →+* G}
 {M:Motion E σ}{d:Derivation ℤ E E}
theorem at_regular_list(hM:M.Regular d x)(hd:π M.D≠0)
  (hw:∀i<n,MvPolynomial.eval x (M.flow d i) =
   (MvPolynomial.eval x M.D)^i*w.coeff i)
  (hc:CoveredRows (RingHom.ker π) x M d w n)
  (h:∀i<n,π (p.coeff i)=((q.map π)*unwind π M.D (M.flow d) n).coeff i)
  (hp:p.natDegree≤233408)(hq:q.natDegree≤102332)(hw':w.natDegree≤131075)
  (hn:233408<n):
  LocalData (RingHom.ker π) x p q w (M.D^n) (rawError M d w n) n:=by
 refine⟨hq,?_,by omega,?_,rawError_zero hw,hc.enough,fun i hi=>
  cleared_convolution hd w i hi (h i hi)⟩
 · have h':(w.map (MvPolynomial.C (σ:=σ))).natDegree≤131075:=(natDegree_map_le ..).trans hw'
   exact(natDegree_sub_le ..).trans_lt (max_lt (hp.trans_lt (show 233408<n by omega))
    ((natDegree_mul_le ..).trans_lt (by omega)))
 · rw[map_pow]
   exact pow_ne_zero _ hM.unit
end
section
variable{E:Type} [Field E]
 {P J D A:Ideal (MvPolynomial (Fin 4) E)}{g:MvPolynomial (Fin 4) E}
 {x:Fin 4→E}{q t n d:ℕ}{a b:ℚ}
variable{f:ListFamily}{T:Finset K}{u:K→Fin 4→E}
 {V U:Submodule E (MvPolynomial (Fin 4) E)}{z y:K}{F:I→MvPolynomial (Fin 4) E}
variable{p q:Polynomial (MvPolynomial (Fin 4) E)}{w:Polynomial E}
 {i:ℕ}{c:E}  {m:ℕ}
variable{L:MvPolynomial (Fin 4) E}{H:ℕ→MvPolynomial (Fin 4) E}
variable{G:Type} [Field G]{π:MvPolynomial (Fin 4) E →+* G}
 {M:Motion E (Fin 4)}{d:Derivation ℤ E E}{ρ:K →+* E}{v:E}
variable{A₀ B₀:Polynomial G}{s:ℕ}{b:f.Basis}{c₀:G}
namespace ListReconstruction
variable(r:ListReconstruction π b ρ v M d n s)
def tp:=taylor (baseMap π v) r.num
def tq:=taylor (baseMap π v) r.den
theorem shifted_contact:
  Polynomial.X^n∣r.tp-r.tq*unwind π M.D (M.flow d) n:=by
 let U:=unwind π M.D (M.flow d) n
 have hh:r.tp-r.tq*U=C r.pair_list.A.leadingCoeff⁻¹ *
   (row π ρ v U b.P b.Q*r.pair_list.A+row π ρ v U b.R b.S*r.pair_list.B):=by
  simp only[tp,tq,num,den,Duo.mixP,Duo.mixQ,row,translate,A,B,back,
   map_add,taylor_mul,taylor_C,taylor_taylor,add_neg_cancel,taylor_zero,map_taylor,
   Polynomial.map_map]
  ring
 exact hh.symm ▸ dvd_mul_of_dvd_right r.pair_list.contact _
theorem shifted_grid(i:I):
  eval (baseMap π (nodeAt ρ v i)) r.tp =
   eval (baseMap π (nodeAt ρ v i)) r.tq*baseMap π (ρ (f.r i)):=by
 simp only[tp,tq,taylor_eval,nodeAt,map_sub,sub_add_cancel]
 change eval (((baseMap π).comp ρ) (P1.node i)) _ =
  eval (((baseMap π).comp ρ) (P1.node i)) _*((baseMap π).comp ρ) (f.r i)
 simp only[num,den,Duo.mixP,Duo.mixQ,eval_add,eval_mul,eval_map_apply,
  b.left i (mem_univ _),b.right i (mem_univ _),map_mul]
 ring
theorem lifted_contact(h:LiftsPair π p q r.tp r.tq c₀)(i:ℕ)(hi:i<n):
  π (p.coeff i)=((q.map π)*unwind π M.D (M.flow d) n).coeff i:=by
 have he:=Polynomial.X_pow_dvd_iff.mp r.shifted_contact i hi
 rw[coeff_sub,sub_eq_zero] at he
 rw[←coeff_map,h.left,h.right,mul_assoc,coeff_C_mul,coeff_C_mul,he]
theorem lifted_grid(h:LiftsPair π p q r.tp r.tq c₀)(i:I):
  gridValue ρ v p i-gridValue ρ v q i*MvPolynomial.C (ρ (f.r i))∈RingHom.ker π:=by
 rw[RingHom.mem_ker,map_sub,map_mul,gridValue,gridValue,←eval_map_apply,←eval_map_apply,
  h.left,h.right,eval_mul,eval_mul,eval_C]
 change c₀*eval (baseMap π (nodeAt ρ v i)) r.tp -
  c₀*eval (baseMap π (nodeAt ρ v i)) r.tq*baseMap π (ρ (f.r i))=0
 rw[r.shifted_grid,mul_assoc,sub_self]
theorem sites{a₀:Fin 4}(h:LiftsPair π p q r.tp r.tq c₀)
  (hjet:ListJetData f ρ v d u T a₀ n)(hval:M.value=0)
  (hreg:∀z∈T,M.Regular d (u z))
  (hsee:∀z∈T,Sees π M r.deriv (u z))
  (hx:∀z∈T,u z∈MvPolynomial.zeroLocus E (RingHom.ker π))
  (hs:s≤36798)(hn:233408<n):
  ListSites f (RingHom.ker π) (pool p q) T u (gridValue ρ v q):=by
 have hphy:=r.physical hjet.constant hjet.unit hjet.fresh (by omega:0<n) hs
 have hp:p.natDegree≤233408:=h.psize.trans (by rw[tp,natDegree_taylor];exact hphy.num)
 have hq:q.natDegree≤102332:=h.qsize.trans (by rw[tq,natDegree_taylor];exact hphy.den)
 apply local_sites_list (n:=n) hjet.inside _ (r.lifted_grid h)
 intro z hz
 have hw:=(hreg z hz).run (fun i=>(translate ρ v (f.g z)).coeff i)
  (by rw[hval];exact hjet.init _ hz)
  (translated_derivative hjet.constant hjet.unit (f.g z)) hjet.char
 have ho:=r.orbit.covers hjet.char (by omega:4≤n) (hx _ hz)
  (hreg z hz).unit hw (hsee _ hz)
 have hw':(translate ρ v (f.g z)).natDegree≤131075:=by
  rw[translate,natDegree_taylor]
  exact(natDegree_map_le ..).trans (f.degree (hjet.inside hz))
 exact⟨_,_,at_regular_list (hreg z hz) r.orbit.denom hw ho (r.lifted_contact h) hp hq hw' hn⟩
end ListReconstruction
end
section
variable{E:Type} [Field E]
 {P J D A:Ideal (MvPolynomial (Fin 4) E)}{g:MvPolynomial (Fin 4) E}
 {x:Fin 4→E}{q t n d:ℕ}{a b:ℚ}
variable{f:ListFamily}{T:Finset K}{u:K→Fin 4→E}
 {V U:Submodule E (MvPolynomial (Fin 4) E)}{z y:K}{F:I→MvPolynomial (Fin 4) E}
variable{p q:Polynomial (MvPolynomial (Fin 4) E)}{w:Polynomial E}
 {i:ℕ}{c:E}  {m:ℕ}
variable{L:MvPolynomial (Fin 4) E}{H:ℕ→MvPolynomial (Fin 4) E}
variable{G:Type} [Field G]{π:MvPolynomial (Fin 4) E →+* G}
 {M:Motion E (Fin 4)}{d:Derivation ℤ E E}{ρ:K →+* E}{v:E}
variable{A₀ B₀:Polynomial G}{s:ℕ}{b:f.Basis}{c₀:G}
section
variable{k:Type} [Field k][Algebra k E][Algebra k G][Algebra E G]
 [IsScalarTower k E G]{θ:MvPolynomial (Fin 4) E →ₐ[E] G}
 {a₀:Fin 4}
theorem ListSites.cover(h:ListSites f (RingHom.ker θ.toRingHom) V T u F)
  (h0:∃p∈V,θ p≠0)
  (hc:c₀≠0)(hw:∀p∈V,c₀*θ p∈tableSpace E A₀ B₀):
  Covered (RingHom.ker θ.toRingHom) T u (coeffRank k A₀ B₀):=by
 obtain⟨l,hl⟩:=h.separate
 refine⟨l,fun t n hn=> ?_⟩
 let L:=(LinearMap.mul E G (c₀^n)).comp θ.toLinearMap
 have hk:LinearMap.ker L≤(RingHom.ker θ.toRingHom).restrictScalars E:=by
  intro p hp
  change c₀^n*θ p=0 at hp
  exact(mul_eq_zero.mp hp).resolve_left (pow_ne_zero _ hc)
 have hr:FiniteDimensional E ↥(tableSpace E A₀ B₀^n:Submodule E G):=
  Fresh.table_finite _ _ _ _
 obtain⟨W,hW,hb,hh⟩:=(hl t n hn).smaller hk (powered_image θ c₀ hw n)
 refine⟨_,W,?_,hW,hb.trans (coeff_rank_tower k E _ _ n),hh⟩
 obtain⟨p,hp,he⟩:=h0
 intro h'
 exact he ((RingHom.ker_isPrime θ.toRingHom).mem_of_pow_mem n
  (h' (Ideal.pow_mem_pow (forms_mem hp) _)))
namespace ListReconstruction
variable(r:ListReconstruction θ.toRingHom b ρ v M d n s)
theorem lifted_span(h:LiftsPair θ.toRingHom p q r.tp r.tq c₀):
  ∀g∈pool p q,c₀⁻¹*θ g∈tableSpace E r.A r.B:=by
 let L:=(LinearMap.mul E G c₀⁻¹).comp θ.toLinearMap
 change pool p q≤(tableSpace E r.A r.B).comap L
 apply Submodule.span_le.mpr
 rintro _ (⟨i,rfl⟩|⟨i,rfl⟩)
 · change c₀⁻¹*θ.toRingHom (p.coeff i)∈tableSpace E r.A r.B
   rw[←coeff_map,h.left,coeff_C_mul,←mul_assoc,inv_mul_cancel₀ h.unit,one_mul]
   rw[tp,num,Duo.mixP,base_is]
   exact mix_in_table _ _ _ _ _ _ _
 · change c₀⁻¹*θ.toRingHom (q.coeff i)∈tableSpace E r.A r.B
   rw[←coeff_map,h.right,coeff_C_mul,←mul_assoc,inv_mul_cancel₀ h.unit,one_mul]
   rw[tq,den,Duo.mixQ,base_is]
   exact mix_in_table _ _ _ _ _ _ _
theorem cover_theta(hjet:ListJetData f ρ v d u T a₀ n)(hval:M.value=0)
  (hreg:∀z∈T,M.Regular d (u z))
  (hsee:∀z∈T,Sees θ.toRingHom M r.deriv (u z))
  (hx:∀z∈T,u z∈MvPolynomial.zeroLocus E (RingHom.ker θ.toRingHom))
  (hs:s≤36798)(hn:233408<n):
  Covered (RingHom.ker θ.toRingHom) T u (coeffRank k r.A r.B):=by
 obtain⟨p,q,c,h⟩:=r.clear.lifts_pair r.tp r.tq
 apply(r.sites h hjet hval hreg hsee hx hs hn).cover _ (inv_ne_zero h.unit) (r.lifted_span h)
 refine⟨q.coeff 0,pool_right p q 0,?_⟩
 change θ.toRingHom (q.coeff 0)≠0
 rw[←coeff_map,h.right,coeff_C_mul,tq,taylor_coeff_zero]
 exact mul_ne_zero h.unit (r.unit hjet.fresh (by omega))
end ListReconstruction
end
section
variable{a₀:Fin 4}
variable{k₀:Type} [Field k₀][Algebra k₀ G]
theorem ListReconstruction.covered(r:ListReconstruction π b ρ v M d n s)
  (κ:k₀ →+* E)
  (hκ:∀c:k₀,baseMap π (κ c)=algebraMap k₀ G c)
  (hjet:ListJetData f ρ v d u T a₀ n)(hval:M.value=0)
  (hreg:∀z∈T,M.Regular d (u z))
  (hsee:∀z∈T,Sees π M r.deriv (u z))
  (hx:∀z∈T,u z∈MvPolynomial.zeroLocus E (RingHom.ker π))
  (hs:s≤36798)(hn:233408<n):
  Covered (RingHom.ker π) T u (coeffRank k₀ r.A r.B):=by
 letI:=κ.toAlgebra
 letI:=(baseMap π).toAlgebra
 letI:IsScalarTower k₀ E G:=IsScalarTower.of_algebraMap_eq fun a=>(hκ a).symm
 let θ₀:MvPolynomial (Fin 4) E →ₐ[E] G:={π with commutes':=fun _=>rfl}
 exact ListReconstruction.cover_theta (θ:=θ₀) (k:=k₀) r hjet hval hreg hsee hx hs hn
end
end
end
section
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E F:Type} [Field E][Field F]{d:Derivation ℤ E E}
 {φ:MvPolynomial Coord E →+* F}{δ:Derivation ℤ F F}{M:Motion E Coord}
 {n b s v l w p:ℕ}{Q:MvPolynomial Coord E}{x:Coord→E}{i:Coord}
 {f:ListFamily}{ι:K →+* E}{u:E}{j:K→ Coord→E}
 {T S:Finset K}{B:Box Coord}{r:ListRate}{basis:f.Basis}
 {P:Ideal (MvPolynomial Coord E)}
namespace Graph
variable(G:Graph E)
theorem jet_list(h:ListJetData f ι u d j T 3 n):ListJetData f ι u d (G.point ∘ j) T 2 n:=by
 refine⟨h.constant,h.unit,h.char,h.fresh,h.inside,h.values,h.init,fun z hz i hi=> ?_⟩
 fin_cases i
 · exact h.aligned _ hz 0 (by decide)
 · exact h.aligned _ hz 1 (by decide)
 · contradiction
 · contradiction
end Graph
end
section
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord}{f:ListFamily}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:ListRate}{W:Coord→ℕ}{l:ℕ}
variable{D:Ideal (MvPolynomial Coord E)}{G:Graph E}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable[Algebra k F][Infinite E]
theorem ListReconstruction.graph_old(g:ListReconstruction φ b ι (ν Polynomial.X)
  (G.motion d) d n s)(he:NaturalDeriv k d)
  (hc:∀c:k,baseMap φ (lifted E c)=algebraMap k F c)
  (hc':∀a,d (ι a)=0)(hf:∀i,nodeAt ι (ν Polynomial.X) i≠0)
  (hn:0<n)(hs:s≤36798):
  ListOldPoint k (Graph.jets φ g.deriv) g.deriv g.num g.den:=by
 have hb:baseMap (Graph.jets φ g.deriv)=baseMap φ:=
  RingHom.ext fun c=>Graph.jet_C c
 have hx:Graph.jets φ g.deriv (MvPolynomial.X 0)=φ (MvPolynomial.X 0):=
  Graph.graph_jet g.orbit (by decide)
 refine⟨?_,?_,?_,?_⟩
 · rw[hb,hx]
   exact g.physical hc' he.var hf hn hs
 · rwa[hb]
 · intro c
   have hd:g.deriv (baseMap φ (lifted E c)) =
     baseMap φ (d (lifted E c)):=g.orbit.base _
   rw[←hc,hd,he.constant,map_zero]
 · intro i
   rw[hx,Graph.jet_X]
theorem ListReconstruction.graph_rank
  (g:ListReconstruction φ b ι (ν Polynomial.X) (G.motion d) d n r.x)
  (hc:∀c:k,baseMap φ (lifted E c)=algebraMap k F c)
  (hi:ι=(lifted E).comp κ₀)(hd:NaturalDeriv k d)
  (hf:∀i,nodeAt ι (ν Polynomial.X) i≠0)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hW:(G.motion d).Small W s)(hw:∀j,j≠0→1≤W j)(hs:0<s)
  (hR:G.eqn∈RingHom.ker φ)(hR':ListShortEq k G.law)
  (hcut:∀I:Ideal (MvPolynomial Coord E),I.IsPrime→I≤RingHom.ker φ →
   G.eqn∈I→(G.motion d).check_list d b ι (ν Polynomial.X) n r.x∈I→dim I≤ m+1)
  (hm:dim (RingHom.ker φ)=m+1)
  (he:(MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff<e)
  (ha:e*2^(m+1)*((51000*s:ℕ):ℚ)^m≤((m+1:ℕ):ℚ)*a):
  Cap (coeffRank k g.A g.B) (m+1) a:=by
 let H:=FractionRing (Polynomial F)
 letI:=(freshMap k E F H).toAlgebra
 have h:Fresh k F E H:=fun p=>freshMap_apply p
 obtain⟨δ,hδ⟩:=natural_exists F H
 let θ₀:=newPoint E H g.num g.den
 let θ:=θ₀.comp G.changeLast
 have hp:0<n:=by omega
 have hι (a:K):d (ι a)=0:=by rw[hi,RingHom.comp_apply,hd.constant]
 have ho:=g.graph_old hd hc hι hf hp hr.bounds.2.2.1
 have hker:RingHom.ker θ.toRingHom≤RingHom.ker φ:=by
  intro R h'
  have hh:Graph.jets φ g.deriv (G.changeLast R)=0:=ho.specialize h h'
  have eq:=RingHom.congr_fun (Graph.restore g.orbit hR) R
  exact eq.symm.trans hh
 have hgen:θ₀ G.law=0:=
  ho.extend h hchar (Graph.law_jet g.orbit) hR'
 have hsep:Graph.jets φ g.deriv (MvPolynomial.pderiv 3 G.law)≠0:=by
  rw[G.pd_law,Graph.lowers g.orbit G.lower]
  exact g.orbit.denom
 have hor:Orbit θ.toRingHom (G.motion d) d δ:=
  Graph.from_scalar (ho.orbit h hd hδ hgen hsep) hgen
 have hθ:θ (MvPolynomial.X (G.motion d).value) =
   algebraMap (Polynomial F) H g.num/algebraMap (Polynomial F) H g.den:=by
  change newPoint E H _ _ (G.changeLast (MvPolynomial.X 0))=_
  rw[G.change_X,ite_eq_right (by decide),newPoint_var]
  change newJet H g.num g.den 0=_
  rw[newJet,rawJet,pow_one]
 have hQ:algebraMap (Polynomial F) H g.den≠0:=
  (map_ne_zero_iff _ (IsFractionRing.injective ..)).mpr fun h'=>
   g.unit hf hp (by rw[h',eval_zero])
 have hg:=g.continued h hc hi hd hδ hf hp
  (fun i hi'=>hchar i (by omega)) hor hker hθ
 refine g.rank h hc hi hQ hθ hg hr rfl hn hW hw hs ?_ hm he ha
 apply prime_antichain (RingHom.ker_isPrime _) hker (by omega)
 rw[hm]
 refine hcut _ (RingHom.ker_isPrime _) hker ?_ (hg.singular g.upper (by omega))
 change θ₀ (G.changeLast G.eqn)=0
 rw[G.change_eqn,map_mul,hgen,mul_zero]
end
end Aster71
end
end
section
-- Scalar list estimates adapted from the Koala 71.00, 71.01 and 71.08 proofs.
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1050000
set_option maxRecDepth 14000
noncomputable section
namespace Aster71
section
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E F:Type} [Field E][Field F]{d:Derivation ℤ E E}
 {φ:MvPolynomial Coord E →+* F}{δ:Derivation ℤ F F}{M:Motion E Coord}
 {n b s v l w p:ℕ}{Q:MvPolynomial Coord E}{x:Coord→E}{i:Coord}
 {f:ListFamily}{ι:K →+* E}{u:E}{j:K→ Coord→E}
 {T S:Finset K}{B:Box Coord}{r:ListRate}{basis:f.Basis}
 {P:Ideal (MvPolynomial Coord E)}
namespace Graph
open Projection
variable{G:Graph E}{c:ℚ}
theorem Bounded.test_list[CharP E p][Infinite E](h:G.Bounded s v)
  (hB:B.S=four s)(hv:B.T=three v)(hs:s≤18)
  (h₀:2000000<p)
  (hh:Heavy B P T j s v l c r.graph)
  (hr:r.Valid basis.d)(hn:2*r.x≤n)
  (hJ:ListJetData f ι u d j T i n)
  (hm:∀z∈T,(G.motion d).Regular d (j z))
  (hG:G.eqn∈P)(hu:G.A∉P)
  (hf:∃I:Ideal (MvPolynomial Coord E),
   I.IsPrime∧I≤P∧G.eqn∈I∧(G.motion d).check_list d basis ι u n r.x∉I):
  Tangent ((G.motion d).differential d) P ∧
   (G.motion d).check_list d basis ι u n r.x∈P:=by
 have h₁:(G.motion d).Small B.S s:=by rw[hB];exact h.ordinary d
 have h₂:(G.motion d).Small B.T v:=by rw[hv];exact h.index d
 have ht:=hh.singular_graph_list hr hn hJ hm rfl h₁ h₂
 refine⟨?_,ht 0 (by decide)⟩
 have hq:=base_dim hh.prime hh.dim_eq hG (by rwa[G.pd_eqn])
 let _:=hh.prime
 have hp:(Projection.base P).IsPrime:=Ideal.comap_isPrime _ _
 obtain⟨q,_,he⟩:=prime_surface hp hq
 obtain⟨hd,hx,hx',_,_,_,hg,_⟩:=hr.bounds
 by_cases hdeg:q.totalDegree≤31500
 · apply h.extend hh.prime hG hu he
   have hw:0<s:=(h.pos.trans_le h.wide)
   have hv':=h.pos
   have hcost:Tariff B s v (Projection.lower E q) 63000:=by
    have hb:(Projection.lower E q).totalDegree≤31500:=(totalDegree_rename_le _ _).trans hdeg
    constructor
    · rw[hB]
      exact(weight_ordinary (k:=s) (fun i=>by fin_cases i<;>simp[four]<;>omega) _).mono
       (Nat.mul_le_mul_right _ (by omega))
    · rw[hv]
      apply(weight_ordinary (k:=2*v) (fun i=>by fin_cases i<;>simp[three]<;>omega) _).mono
      rw[←mul_assoc];exact Nat.mul_le_mul_right _ (by omega)
   have hq':Projection.lower E q∈P:=
    show q∈Projection.base P from he.symm ▸ Ideal.mem_span_singleton_self _
   apply hh.contains ((Motion.controlled h₁ h₂ hm).deriv hcost) (t:=1) (by decide) (by omega)
   intro z hz
   exact(Motion.controlled h₁ h₂ hm).samples z hz _ (thick_one.mpr (hh.sites z hz _ hq'))
 have hy:basis.d≤r.x:=by omega
 apply h.transverse hh.prime hG hu he ((h.ordinary d).check_list _ basis ι u hy hn) ht (by omega) _ hf
 have hn':r.x*r.x+2*r.x-basis.d*basis.d≤36798*36798+2*36798:=
  (Nat.sub_le _ _).trans (Nat.add_le_add (Nat.mul_le_mul hx' hx') (Nat.mul_le_mul_left _ hx'))
 have hmax:=Nat.mul_le_mul hn' hs
 clear * - hdeg hmax; omega
end Graph
end
section
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord}{f:ListFamily}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:ListRate}{W:Coord→ℕ}{l:ℕ}
variable{D:Ideal (MvPolynomial Coord E)}{G:Graph E}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 {i₀:Coord} [Infinite E]
theorem ListJetData.assemble
  (h:ListJetData f ι u d j₀ T i₀ n)(hM:M.value=0)
  (hreg:∀z∈T,M.Regular d (j₀ z))
  (hr:r.Valid b.d)(hn:2*r.x≤n)
  (hp:D.IsPrime)(ht:1<T.card)(hs:∀z∈T,j₀ z∈MvPolynomial.zeroLocus E D)
  (htan:Tangent (M.differential d) D)
  (hsep:M.differential d M.D-M.D*M.R∈D)
  (hcheck:M.check_list d b ι u n r.x∈D):
  ∃(F:Type) (_:Field F) (φ:MvPolynomial Coord E →+* F),D=RingHom.ker φ ∧
   Nonempty (ListReconstruction φ b ι u M d n r.x):=by
 obtain⟨F,inst,φ,rfl,hh⟩:=fraction_point D hp
 obtain⟨z,hz,y,hy,he⟩:=Finset.one_lt_card.mp ht
 have hD:φ M.D≠0:=by
  intro h'
  exact(hreg z hz).unit (by rw[←MvPolynomial.aeval_eq_eval];exact hs z hz _ h')
 rw[RingHom.mem_ker,map_sub,map_mul,sub_eq_zero] at hsep
 obtain⟨δ,hδ⟩:=Orbit.exists_orbit hh htan hD hsep
 have hm:∀a,φ (MvPolynomial.X M.value)≠baseMap φ a:=by
  rw[hM]
  intro a ha
  have hx:MvPolynomial.X 0-MvPolynomial.C a∈RingHom.ker φ:=by
   rw[RingHom.mem_ker,map_sub];exact sub_eq_zero.mpr ha
  have h' (x:K) (hx':x∈T):j₀ x 0=a:=by
   have hl:=hs _ hx' _ hx
   rwa[MvPolynomial.aeval_eq_eval,map_sub,MvPolynomial.eval_X,MvPolynomial.eval_C,
    sub_eq_zero] at hl
  exact he (h.values hz hy ((h' z hz).trans (h' y hy).symm))
 obtain⟨hd,hx,_⟩:=hr.bounds
 obtain⟨a,ha,ha',q,hq,hq'⟩:=hδ.pair_list (b:=b) h.constant h.unit
  h.char h.fresh hm (by omega:b.d<r.x) hn (RingHom.mem_ker.mp hcheck)
 exact⟨F,inst,φ,rfl,⟨⟨δ,hδ,hm,hh,a,ha,ha',q,hq,hq'⟩⟩⟩
theorem graph_load_list(hb:PhysicalBase k d ι n)
  (g:ListReconstruction φ b ι (ν Polynomial.X) (G.motion d) d n r.x)
  (h:ListJetData f ι (ν Polynomial.X) d j₀ T 2 n)
  (hreg:∀z∈T,(G.motion d).Regular d (j₀ z))
  (hr:r.Valid b.d)(hx:G.Bounded s v₀)(hv:v₀≤4)
  (hB:B₀.S=four s)(hV:B₀.T=three v₀)(ha:2*s≤B₀.a)(hb':2*v₀≤B₀.b)
  (hG:G.eqn∈RingHom.ker φ)(hG':ListShortEq k G.law)
  (hs:∀z∈T,j₀ z∈MvPolynomial.zeroLocus E (RingHom.ker φ))
  (hcut:∀I:Ideal (MvPolynomial Coord E),I.IsPrime→I≤RingHom.ker φ →
   G.eqn∈I→(G.motion d).check_list d b ι (ν Polynomial.X) n r.x∈I→dim I≤ m+1)
  (hm:dim (RingHom.ker φ)=m+1)(h₂:m=1∨m=2)
  {c:ℚ}(hc:95000/2*(64000/2:ℚ)^m≤c):
  Cap (load (RingHom.ker φ) T j₀ (fun _=>1)) (m+1)
   (c*coeff (B₀.chart E) (RingHom.ker φ) (m+1)):=by
 letI:=((baseMap φ).comp (lifted E:k →+* E)).toAlgebra
 have hbase:∀c:k,baseMap φ (lifted E c)=algebraMap k F c:=fun _=>rfl
 have hseen:∀z∈T,Sees φ (G.motion d) g.deriv (j₀ z):=
  fun z hz=>Graph.sees g.orbit hG (hs z hz) (hreg z hz).unit
 have hn:=hb.length
 have hx':=hr.bounds.2.2.1
 have hg:=g.covered (lifted E) hbase h rfl hreg hseen hs hx' (by omega)
 let L:=(MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff
 have hp:=RingHom.ker_isPrime φ
 have hl:0<L:=MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos hp.ne_top
 obtain⟨κ₀,hι⟩:=hb.inclusion
 have hv':=hx.pos
 have ht:=hx.wide
 have hw (i:Coord) (hi:i≠0):1≤three v₀ i:=by
  fin_cases i
  · contradiction
  · exact le_rfl
  · exact(by decide:1≤2)
  · exact hv'
 have hk:=g.graph_rank hbase hι hb.deriv h.fresh hb.char hr (by omega) hb.upper
  (hx.index d) hw hx.pos hG hG' hcut hm (e:=3/2*L) (by change L<3/2*L;linarith)
  (a:=(3/2*L)*2^(m+1)*((51000*v₀:ℕ):ℚ)^m/((m+1:ℕ):ℚ))
  (by rw[mul_div_cancel₀ _ (by positivity)])
 apply hg.mass hp hm (by omega) _ hk
 · refine graph_load_aux hx.pos hv hl h₂ ?_ hc
   refine Box.grow_coeff (by split<;>decide) ?_ ?_ hm
   · intro i
     apply le_trans _ ha
     rw[hB]
     exact Nat.mul_le_mul (by split<;>decide) (by fin_cases i<;>simp[four]<;>omega)
   · intro i
     apply le_trans _ hb'
     rw[hV]
     fin_cases i<;>simp[three]<;>split_ifs<;>omega
 intro z hz
 have hsep:MvPolynomial.eval (j₀ z) (MvPolynomial.pderiv 3 G.eqn)≠0:=by
  rw[G.pd_eqn];exact(hreg z hz).unit
 rcases h₂ with rfl | rfl
 · exact regular_two hp hm (hs z hz) hG hsep
 exact⟨0,regular_three (hs z hz) hG hsep⟩
end
section
open Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord}{f:ListFamily}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:ListRate}{W:Coord→ℕ}{l:ℕ}
variable{D:Ideal (MvPolynomial Coord E)}{G:Graph E}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 {i₀:Coord} [Infinite E]
namespace Graph
open MvPolynomial
def singlePrice(r:ListRate)(m:ℕ):=
 if m=2 then ((r.c+1:ℚ)/2)*((r.graph:ℚ)/2)*((↑(max 64000 r.surface:ℕ):ℚ)/2)
 else ((r.c+1:ℚ)/2)*((r.graph:ℚ)/2)^m
theorem price_ge_list(hr:r.Valid b.d)(m:ℕ):95000/2*(64000/2:ℚ)^m≤ singlePrice r m:=by
 have hc:(95000:ℚ)≤r.c:=by exact_mod_cast hr.bounds.2.2.2.1
 have hg:(64000:ℚ)≤r.graph:=by exact_mod_cast hr.bounds.2.2.2.2.2.2.1
 unfold singlePrice
 split
 · rename_i he
   rw[he,pow_two,←mul_assoc]
   have hs:(64000:ℚ)≤ ↑(max 64000 r.surface:ℕ):=by exact_mod_cast le_max_left _ _
   gcongr<;>first | assumption | linarith
 exact mul_le_mul (by linarith) (pow_le_pow_left₀ (by norm_num) (by linarith) _)
  (by positivity) (by positivity)
theorem one_le_price_list(hr:r.Valid b.d)(m:ℕ):1≤ singlePrice r m:=
 le_trans (one_le_mul_of_one_le_of_one_le (by norm_num)
  (one_le_pow₀ (by norm_num))) (price_ge_list hr m)
structure ListBoard(k:Type) [Field k] [Algebra (Polynomial k) E]
  {f:ListFamily}(b:f.Basis)(ι:K →+* E)(d:Derivation ℤ E E)
  (j:K→ Coord→E)(T:Finset K)(n:ℕ)(r:ListRate)(G:Graph E)
  (B:Box Coord)(s v:ℕ)(R:MvPolynomial Coord E):Prop where
 physical:PhysicalBase k d ι n
 jet:ListJetData f ι (algebraMap (Polynomial k) E Polynomial.X) d j T 2 n
 rate:r.Valid b.d
 bounds:G.Bounded s v
 deg:s≤18
 index:v≤4
 horiz:B.S=four s
 vert:B.T=three v
 left:2*s≤B.a
 right:2*v≤B.b
 regular:∀z∈T,(G.motion d).Regular d (j z)
 sites:∀z∈T,j z∈zeroLocus E (Ideal.span {R})
 prime:G.Component R
 short:ListShortEq k G.law
namespace ListBoard
variable(h:ListBoard k b ι d j₀ T n r G B₀ s v₀ R)
include h
theorem first:(G.motion d).Small B₀.S s:=by rw[h.horiz];exact h.bounds.ordinary d
theorem second:(G.motion d).Small B₀.T v₀:=by rw[h.vert];exact h.bounds.index d
theorem length:2*r.x≤n:=by
 have hn:=h.physical.length
 have hx:=h.rate.bounds.2.2.1
 omega
theorem curve:
  RateCap (B₀.chart E) (Ideal.span {R}) T j₀ (fun _=>1) 1 ((r.c+1:ℚ)/2):=by
 have hJ:=h.jet
 have H:=(G.motion d).onCurve_list h.regular hJ.init hJ.constant hJ.unit hJ.char hJ.fresh
  hJ.inside hJ.inj (by decide:0<2) h.first h.second h.left h.right
 have hh:=h.rate.bounds
 have ht:=h.physical.length
 have hv:Set.InjOn (fun z=>eval (j₀ z) ((G.motion d).flow d 0)) (T:Set K):=
  by simpa only[Motion.flow,eval_X,motion] using hJ.values
 have hr:=H.all (I:=Ideal.span {R}) h.rate (by omega) (by omega) hv
 refine hr.mono ?_
 push_cast
 linarith
theorem singular{U:Finset K}(hu:U⊆T)
  (hD:Ideal.span {R}≤D)(hp:D.IsPrime)(hd:dim D=m+1)
  (hh:m=1∨m=2)(ht:1<U.card)
  (hs:∀z∈U,j₀ z∈zeroLocus E D)
  (htan:Tangent ((G.motion d).differential d) D)
  (hch:(G.motion d).check_list d b ι (ν Polynomial.X) n r.x∈D)
  (hcut:∀I:Ideal (MvPolynomial Coord E),I.IsPrime→I≤D →
   G.eqn∈I→(G.motion d).check_list d b ι (ν Polynomial.X) n r.x∈I→dim I≤ m+1):
  Cap (load D U j₀ (fun _=>1)) (m+1) (singlePrice r m*coeff (B₀.chart E) D (m+1)):=by
 have hG:=hD (Ideal.mem_span_singleton.mpr h.prime.factor)
 have hJ:=h.jet.sub hu (le_refl 2)
 have hr (z:K) (hz:z∈U):=h.regular z (hu hz)
 have hv:(G.motion d).differential d (G.motion d).D-
   (G.motion d).D*(G.motion d).R∈D:=by
  rw[G.diff_denom,sub_right_comm,sub_self,zero_sub]
  exact D.neg_mem hG
 obtain⟨F,inst,φ,rfl,⟨g⟩⟩:=hJ.assemble (M:=G.motion d) rfl hr h.rate h.length hp ht hs htan hv hch
 exact graph_load_list h.physical g hJ hr h.rate h.bounds h.index h.horiz h.vert h.left h.right
  hG h.short hs hcut hd hh (price_ge_list h.rate m)
theorem surface[CharP E 2130706433]
  (hf:(G.motion d).check_list d b ι (ν Polynomial.X) n r.x∉Ideal.span {R}):
  RateCap (B₀.chart E) (Ideal.span {R}) T j₀ (fun _=>1) 2 (singlePrice r 1):=by
 intro D hD hp hd
 rw[←load_incident]
 let U:=incident D T j₀
 have hu:U⊆T:=incident_sub
 have hs (z:K) (hz:z∈U):j₀ z∈zeroLocus E D:=(mem_incident.mp hz).2
 by_cases ht:U.card≤1
 · exact load_unit hd (le_trans (by exact_mod_cast ht) (one_le_price_list h.rate 1))
 obtain⟨z,hz⟩:=card_pos.mp (show 0<U.card by omega)
 have hA:G.A∉D:=by
  intro hA
  have he:=hs z hz _ hA
  rw[aeval_eq_eval] at he
  exact(h.regular z (hu hz)).unit he
 have hG:=hD (Ideal.mem_span_singleton.mpr h.prime.factor)
 by_contra hh
 have hb:Heavy B₀ D U j₀ s v₀ 2 ((r.c+1:ℚ)/2) r.graph:=by
  refine⟨hp,hd,hs,by decide,h.left,h.right,by positivity,(h.curve.restrict hD).sub hu,?_⟩
  simpa[singlePrice,U] using hh
 obtain⟨htan,hch⟩:=h.bounds.test_list h.horiz h.vert h.deg (p:=2130706433) (by decide)
  hb h.rate h.length (h.jet.sub hu (le_refl 2)) (fun z hz=>h.regular z (hu hz)) hG hA
  ⟨_,Ideal.isPrime_span_singleton_of_prime h.prime.prime,hD,Ideal.mem_span_singleton.mpr h.prime.factor,hf⟩
 apply hh
 apply h.singular (m:=1) hu hD hp hd (Or.inl rfl) (by omega) hs htan hch
 intro I hi hi' hg hF
 exact prime_second h.prime.prime (h.prime.minimal I hi (fun e=>hA (hi' e)) hg) hf hF
end ListBoard
end Graph
end
end Aster71
end
namespace Aster71.Graph
theorem price_max_list{d:ℕ}{r:ListRate}(hr:r.Valid d):
  singlePrice r 2≤522000000000000/8:=by
 have hh:(r.c+1:ℚ)*r.graph*↑(max 64000 r.surface:ℕ)≤522000000000000:=by
  exact_mod_cast hr.charges.2.2.2.1
 simp only[singlePrice,if_true]
 linarith only[hh]
end Aster71.Graph
noncomputable section
namespace Aster71
open Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
section
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord}{f:ListFamily}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:ListRate}{W:Coord→ℕ}{l:ℕ}
variable{D:Ideal (MvPolynomial Coord E)}{G:Graph E}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 {i₀:Coord} [Infinite E]
namespace Graph
open MvPolynomial
namespace ListBoard
variable(h:ListBoard k b ι d j₀ T n r G B₀ s v₀ R)
include h
theorem dim_eq:dim (Ideal.span {R})=3:=by
 have hd:=natDegree_affineHilbertPolynomial_span_singleton_add_one h.prime.prime.ne_zero
  (Ideal.isPrime_span_singleton_of_prime h.prime.prime).ne_top
 rw[Nat.card_eq_fintype_card,Fintype.card_fin] at hd
 exact Nat.succ.inj hd
theorem volume[CharP E 2130706433]:
  Cap (load (Ideal.span {R}) T j₀ (fun _=>1)) 3
   (singlePrice r 2*coeff (B₀.chart E) (Ideal.span {R}) 3):=by
 have hp:=Ideal.isPrime_span_singleton_of_prime h.prime.prime
 by_cases ht:T.card≤1
 · exact load_unit h.dim_eq (le_trans (by exact_mod_cast ht) (one_le_price_list h.rate 2))
 by_cases hf:(G.motion d).check_list d b ι (ν Polynomial.X) n r.x∈Ideal.span {R}
 · apply h.singular (m:=2) (Subset.refl T) le_rfl hp h.dim_eq (Or.inr rfl)
    (by omega) h.sites (h.prime.fixed d) hf
   intro I hi _ he _
   have hh:G.eqn≠0:=by
    intro hh
    apply h.prime.unit
    rw[←G.pd_eqn,hh,map_zero];exact Ideal.zero_mem _
   exact prime_first hi hh he
 have hh:=h.surface hf
 obtain⟨hd,hx,_⟩:=h.rate.bounds
 have h':b.d≤r.x:=hd.trans (le_trans (by decide) hx)
 have hfee:Tariff B₀ s v₀ ((G.motion d).check_list d b ι (ν Polynomial.X) n r.x) (r.wt b.d):=
  ⟨h.first.check_list _ _ _ _ h' h.length,h.second.check_list _ _ _ _ h' h.length⟩
 have hw:18315<r.x:=by omega
 have hc:=h.rate.charges.1.le.trans (Nat.mul_le_mul_right _ (le_max_right 64000 r.surface))
 generalize hδ:(18315:ℕ)=δ₁ at hw hc
 have hcheck:=h.jet.check_list h.regular rfl b hδ hw.le h.length
 have hs:singlePrice r 1*((r.wt b.d:ℚ)/2)≤ ↑(r.x-δ₁:ℕ)*singlePrice r 2:=by
  have h₀:singlePrice r 2=singlePrice r 1*((↑(max 64000 r.surface:ℕ):ℚ)/2):=by norm_num[singlePrice]
  rw[h₀,mul_left_comm (↑(r.x-δ₁:ℕ):ℚ)]
  apply mul_le_mul_of_nonneg_left _ (le_trans zero_le_one (one_le_price_list h.rate 1))
  rw[←mul_div_assoc,←Nat.cast_mul]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (by rw[mul_comm];omega))
   (by norm_num)
 exact hh.uniform (d:=3) (l:=r.x-δ₁) (le_trans zero_le_one (one_le_price_list h.rate 1)) (by decide)
  le_rfl hp h.dim_eq hf (hfee.allowed (by decide:0<2) h.left h.right)
  (fun z hz=>Ideal.mem_sup_right (hcheck _ hz)) (by omega) hs
theorem count[CharP E 2130706433]:
  (T.card:ℚ)≤522000000000000/8*coeff (B₀.chart E) (Ideal.span {R}) 3*6:=by
 apply le_trans (cap_points (d:=3) (by simp) h.sites h.volume)
 rw[show Nat.factorial 3=6 by decide,Nat.cast_ofNat]
 exact mul_le_mul_of_nonneg_right
  (mul_le_mul_of_nonneg_right (price_max_list h.rate) (coeff_nonneg h.dim_eq.le)) (by norm_num)
end ListBoard
end Graph
end
section
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord}{f:ListFamily}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:ListRate}{W:Coord→ℕ}{l:ℕ}
variable{D:Ideal (MvPolynomial Coord E)}{G:Graph E}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 {i₀:Coord} [Infinite E]
namespace Graph
open MvPolynomial
open Census
theorem regular_count_list[CharP E 2130706433]
  (hp:PhysicalBase k d ι n)
  (hj:ListJetData f ι (ν Polynomial.X) d j₀ T 3 n)
  (hr:r.Valid b.d)(hb:G.Bounded s v₀)(hs:s≤18)(hv:v₀≤4)
  (he:∀z∈T,eval (j₀ z) G.law=0)
  (ha:∀z∈T,eval (j₀ z) G.A≠0)
  (hshort:ListShortEq k G.law)
  (h₁:firstCost s v₀≤e)
  (h₂:G.a≠0→3≤v₀→secondCost s v₀≤e):
  (T.card:ℚ)≤522000000000000*e:=by
 rcases T.eq_empty_or_nonempty with ht|⟨z,hz⟩
 · have h₀:(v₀:ℚ)≤ s:=by exact_mod_cast hb.wide
   have hn:0≤e:=le_trans (by
    unfold firstCost
    linarith only[mul_le_mul_of_nonneg_right h₀ (sq_nonneg (v₀:ℚ)),
     (show(0:ℚ)≤(v₀:ℚ)^3 by positivity)]) h₁
   rw[ht,card_empty,Nat.cast_zero]
   positivity
 have hd:∀y∈T,eval (G.point (j₀ y)) G.A≠0:=by
  intro y hy
  rw[G.keep G.lower];exact ha y hy
 obtain⟨R,hR⟩:=component (G.eval_eqn (he _ hz)) (hd _ hz)
 let B₀:=graphBox s v₀ hb.pos hb.wide
 have hh:Doubled B₀ s v₀:=⟨hb.wide,hb.pos,rfl,rfl,rfl,rfl⟩
 have hc:ListBoard k b ι d (G.point ∘ j₀) T n r G B₀ s v₀ R:=
  ⟨hp,G.jet_list hj,hr,hb,hs,hv,rfl,rfl,le_rfl,le_rfl,
   fun y hy=>G.regular (hj.aligned _ hy) (he _ hy) (ha _ hy),
   fun y hy=>hR.sites (G.eval_eqn (he _ hy)) (hd _ hy),hR,hshort⟩
 have hl:coeff (B₀.chart E) (Ideal.span {R}) 3*6/8≤e:=by
  by_cases hx:G.a=0
  · exact(hh.first_cost hR hx).trans h₁
  exact(hh.second_cost hR hb (hb.high hx)).trans (h₂ hx (hb.high hx))
 linarith only[hc.count,hl]
end Graph
end
end Aster71
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
section
set_option autoImplicit false
set_option linter.unusedSectionVars false
/- AsterCensusModel71 -/
section
/-! A prime scalar equation of two known degrees has explicit
volume and mixed costs for every box displacement. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Census
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.Halyard71
open scoped Classical
local notation "Coord" => Fin 4
variable {B : Box Coord} {a b c d e i j k m n p q r s t u v w : ℕ}
variable {E : Type} [Field E] {H : MvPolynomial Coord E}
open Koala73.Loom
structure Model (B : Box Coord) (H : MvPolynomial Coord E) (b u : ℕ) : Prop where
  room : Room B
  prime : Prime H
  degree : weightedTotalDegree B.S H = b
  index : weightedTotalDegree B.T H = u
namespace Model
variable (h : Model B H b u)
include h
theorem frame : H ∈ B.frame E b u :=
  B.mem_frame.mpr ⟨cap_equiv.mp h.degree.le,cap_equiv.mp h.index.le⟩
theorem size (hb : b ≤ a) (hu : u ≤ w) :
    (B.size (Ideal.span {H}) a w:ℚ) =
      (B.count a w:ℚ) - B.count (a-b) (w-u) := by
  have hp := B.size_principal h.prime.ne_zero h.degree h.index (a-b) (w-u)
  rw [Nat.add_sub_of_le hb,Nat.add_sub_of_le hu] at hp
  rw [eq_sub_iff_add_eq]
  exact_mod_cast hp
theorem cubic (a w : ℕ) :
    Cubic (fun n => (B.size (Ideal.span {H}) (B.a*n+a) (B.b*n+w):ℚ))
      (volume B.a B.b b u/6) (mixed B.a B.b b u a w/2 + part B.a B.b b u) := by
  let r := w%6
  let t := (w+5*u)%6
  refine ⟨part1 B.a B.b a w r-part1 B.a B.b ((a:ℚ)-b) ((w:ℚ)-u) t,
    portion a w r - portion ((a:ℚ)-b) ((w:ℚ)-u) t,?_⟩
  filter_upwards [h.room.fit w b u] with n hn
  have hb : b ≤ B.a*n+a := by omega
  have hu : u ≤ B.b*n+w := by omega
  have hk : 6 ∣ B.b*n := dvd_mul_of_dvd_left h.room.even n
  have he : (B.b*n+w)%6=r := by
    rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd hk,zero_add,Nat.mod_mod]
  rw [h.size hb hu,count h.room.toStandard (by clear * - hn hk he; omega),count h.room.toStandard (by omega),
    he,sub_mod hk hu,Nat.cast_sub hb,Nat.cast_sub hu,Nat.cast_add,Nat.cast_add,Nat.cast_mul,
    Nat.cast_mul]
  exact expand_diff B.a B.b b u a w n r t
theorem leading : coeff (B.chart E) (Ideal.span {H}) 3 = volume B.a B.b b u / 6 := by
  apply (B.ray (hyper_dim h.prime).le).eq (h.cubic 0 0).leading
  simp [Box.onRay]
theorem cost (a w : ℕ) :
    Box.Mixed B (Ideal.span {H}) a w (mixed B.a B.b b u a w / 2) := by
  intro n
  have hd := (h.cubic (n*a) (n*w)).diff (h.cubic 0 0)
  have he : mixed B.a B.b b u (↑(n*a)) (↑(n*w))/2 + part B.a B.b b u -
      (mixed B.a B.b b u (↑(0:ℕ)) (↑(0:ℕ))/2 + part B.a B.b b u) =
       n*(mixed B.a B.b b u a w /2) := by
    unfold mixed
    push_cast
    ring
  rw [he] at hd
  exact hd.replace (by simp [Box.rise])
end Model
end Aster71.Census
end
end
/- AsterModelCount71 -/
section
/-! A scalar model gives the count on a proper auxiliary cut,
including the singular part discarded by the linear graph. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Census
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.Halyard71
open scoped Classical
local notation "Coord" => Fin 4
variable {B : Box Coord} {a b c d e i j k m n p q r s t u v w : ℕ}
variable {E J : Type} [Field E] {F H : MvPolynomial Coord E}
  {T : Finset J} {x : J → Coord → E} {A C : ℚ}
namespace Model
variable (h : Model B H b u)
include h
theorem law : Law H 3 b u := by
  obtain ⟨h₁,h₂⟩ := B.mem_frame.mp h.frame
  rw [h.room.first] at h₁
  rw [h.room.second] at h₂
  exact ⟨total_of_cap h₁,h₂,fun i _ => by fin_cases i <;> decide⟩
theorem portion_bound (hs : B.Scene H T x (fun _ => 1) A C)
    (hf : F ∉ Ideal.span {H}) (ht : F ∈ B.frame E a w) :
    ((T.filter (fun z => eval (x z) F = 0)).card:ℚ) ≤
      A * mixed B.a B.b b u a w := by
  let j : J → ℕ := fun z => if eval (x z) F = 0 then 1 else 0
  have h₀ : ∀ z ∈ T,F ∈ Ideal.span {H} ⊔ thick (x z) (j z) := by
    intro z _
    apply Ideal.mem_sup_right
    unfold j
    split
    · rw [thick_one,aeval_eq_eval];assumption
    exact in_thick.mpr (fun _ h₀ => by omega)
  have hh := hs.proper hf ht (h.cost a w) h₀
  have he : (∑ z ∈ T,j z*1:ℕ) = (T.filter (fun z => eval (x z) F = 0)).card := by
    simp [j,sum_boole]
  rw [he] at hh
  linarith only [hh]
theorem derivative_bound (hs : B.Scene H T x (fun _ => 1) A C)
    (hd : pderiv 3 H ≠ 0) :
    ((T.filter (fun z => eval (x z) (pderiv 3 H) = 0)).card:ℚ) ≤
      A * mixed B.a B.b b u b u := by
  have hf := B.mem_frame.mp h.frame
  exact h.portion_bound hs (partial_out hd)
    (B.mem_frame.mpr ⟨(hf.1.pd 3).mono (Nat.sub_le ..),(hf.2.pd 3).mono (Nat.sub_le ..)⟩)
end Model
end Aster71.Census
end
end
/- AsterGraphTotal71 -/
section
/-! Linear scalar laws of index at most five. Graph regular samples
and add back the zeros of the denominator using the scalar surface estimate. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}
variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}
local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}
variable {A B : Polynomial H} {χ : K →+* H} {z w : H}
variable {r : Rate} {W : Coord → ℕ} {l : ℕ}
variable {D : Ideal (MvPolynomial Coord E)} {G : Graph E} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}
variable {T : Finset K} {j₀ : K → Coord → E} {B₀ : Box Coord} {v₀ : ℕ}
  {i₀ : Coord} [Infinite E]
namespace Census.Model
open MvPolynomial
variable {a₀ c₀ : ℚ}
theorem graph_count [CharP E 2130706433]
    (hm : Model B₀ R y (v₀+2))
    (hp : PhysicalBase k d ι n)
    (hj : JetData f ι (ν Polynomial.X) d j₀ T 3 n)
    (hr : r.Valid b.d) (hsc : B₀.Scene R T j₀ (fun _ => 1) a₀ c₀)
    (hs : s ≤ 19) (hv : 0 < v₀) (hv' : v₀ ≤ 3) (hy : y ≤ s+1) (hw : v₀ ≤ s)
    (hd : pderiv 3 R ≠ 0) (hshort : ShortEq k R)
    (h₁ : firstCost s v₀ ≤ e)
    (h₂ : pderiv 2 (pderiv 3 R) ≠ 0 → 3 ≤ v₀ → secondCost s v₀ ≤ e) :
    (T.card:ℚ) ≤ 568500000000000*e + a₀*mixed B₀.a B₀.b y (↑(v₀+2:ℕ)) y (↑(v₀+2:ℕ)) := by
  obtain ⟨G,rfl,hb⟩ := graph_decomp hm.law hv hv' hw hy
  let p := fun z => eval (j₀ z) (pderiv 3 G.law) = 0
  have hh : ∀ z ∈ T.filter (fun z => ¬p z),eval (j₀ z) G.law = 0 := by
    intro z hz
    simpa only [thick_one,aeval_eq_eval] using hsc.orders z (mem_filter.mp hz).1
  have ha : ∀ z ∈ T.filter (fun z => ¬p z),eval (j₀ z) G.A ≠ 0 := by
    intro z hz
    rw [←G.pd_law]
    exact (mem_filter.mp hz).2
  have hh' : G.a ≠ 0 → 3 ≤ v₀ → secondCost s v₀ ≤ e := by
    rw [G.pd_law] at h₂
    exact h₂
  have hg := Graph.regular_count hp (hj.sub (filter_subset _ _) le_rfl)
    hr hb hs (by omega) hh ha hshort h₁ hh'
  have hc := hm.derivative_bound hsc hd
  rw [←card_filter_add_card_filter_not p,Nat.cast_add,add_comm]
  exact add_le_add hg hc
end Census.Model
end Aster71
end
end
/- AsterPoleHigh71 -/
section
/-! Extra two-dimensional rate for a short regular scalar hypersurface
of derivative index six through eight. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}
variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}
local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}
variable {A B : Polynomial H} {χ : K →+* H} {z w : H}
variable {r : Rate} {W : Coord → ℕ} {l : ℕ}
variable {D : Ideal (MvPolynomial Coord E)} {G : Graph E} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}
variable {T : Finset K} {j₀ : K → Coord → E} {B₀ : Box Coord} {v₀ : ℕ}
  {i₀ : Coord} [Infinite E]
open MvPolynomial
variable {b₀ w₀ : ℕ}
theorem Rate.Valid.pole_bound (h : r.Valid b.d) :
    ((r.c+1:ℚ)/l)*((↑(r.surface+1240:ℕ):ℚ)/l) ≤ (89000:ℚ)^2/(l:ℚ)^2 := by
  rw [div_mul_div_comm,pow_two (l:ℚ)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast h.pole_product
theorem Rate.Valid.pole_check (h : r.Valid b.d) :
    r.wt b.d + 21000000 ≤ (r.x-18817)*(r.surface+1240) := by
  exact h.fresh_cost
theorem Rate.Valid.pole_deg (h : r.Valid b.d) (hs : s ≤ 38) :
    r.wt b.d * s ≤ (37236*37236+2*37236)*38 := by
  have hx := h.bounds.2.2.1
  exact Nat.mul_le_mul ((Nat.sub_le _ _).trans
    (Nat.add_le_add (Nat.mul_le_mul hx hx) (Nat.mul_le_mul_left _ hx))) hs
theorem Heavy.weaker {c : ℚ} (h : Heavy B₀ D T j₀ s v₀ l c (r.surface+1240)) :
    Heavy B₀ D T j₀ s v₀ l c r.surface := by
  refine ⟨h.prime,h.dim_eq,h.sites,h.scale,h.left,h.right,h.pos,h.curves,?_⟩
  intro h'
  apply h.excess
  exact cap_mono h' (fun _ => le_rfl) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (Nat.cast_le.mpr
      (Nat.le_add_right _ _)) (by positivity)) h.pos) (coeff_nonneg h.dim_eq.le))
theorem Heavy.pole [CharP E 2130706433]
    (h : Heavy B₀ D T j₀ s v₀ l ((r.c+1:ℚ)/l) (r.surface+1240))
    (hr : r.Valid b.d) (hn : 2*r.x ≤ n)
    (hJ : JetData f ι u d j₀ T 3 n)
    (hm : ∀ z ∈ T,(scalarMotion d R).Regular d (j₀ z))
    (hs : Speeds B₀ l s v₀) (h₁ : (scalarMotion d R).Small B₀.S s)
    (h₂ : (scalarMotion d R).Small B₀.T v₀)
    (hv : 7 ≤ v₀) (hs' : v₀ ≤ s) (hmax : s ≤ 38)
    (hR : R ∈ D) (hq : Prime R) (hdeg : R.totalDegree ≤ 20)
    (hsep : pderiv 3 R ∉ D)
    (hf : (scalarMotion d R).check d b ι u n r.x ∉ Ideal.span {R}) :
    Invariant D T b ι u d j₀ n r B₀ l s v₀ R := by
  let M₀ := scalarMotion d R
  let Q := M₀.check d b ι u n r.x
  obtain ⟨hb,hx,_,_,_,ht,_⟩ := hr.bounds
  have h' : b.d ≤ r.x := by omega
  have hfee : Tariff B₀ s v₀ Q (r.wt b.d) :=
    ⟨h₁.check _ _ _ _ h' hn,h₂.check _ _ _ _ h' hn⟩
  have hw : 18817 < r.x := by omega
  have he := hr.pole_check
  generalize hδ : (18817:ℕ) = δ₁ at hw he
  have hc := Motion.controlled h₁ h₂ hm
  have hQ : Still (M₀.differential d) D 21000000 Q := h.still hfee
    (t:=r.x-δ₁) (by omega) he (hJ.check hm rfl b hδ hw.le hn)
    (fun z hz => Tangent.thickened (hm z hz).velocity _) hc.deriv
  refine ⟨h.weaker,hJ,hR,hsep,hm,h₁,h₂,?_,hQ 0 (by decide)⟩
  have hzero : Tangent (M₀.differential d) (Ideal.span {R}) :=
    Tangent.principal (by unfold M₀;rw [scalar_fixed];exact Ideal.zero_mem _)
  have hT := hzero.inside ((Ideal.span_singleton_le_iff_mem _).mpr hR)
    (Ideal.mem_span_singleton_self R)
  by_cases hl : affineDegree D ≤ 50300
  · refine Tangent.low h.prime h.dim_eq hq hR hsep (hT 100)
      (p:=2130706433) (by decide) (by omega) ?_
    intro F hF hF'
    have hh : F.totalDegree ≤ 50300 := by exact_mod_cast hF'.trans hl
    have ht' : Tariff B₀ s v₀ F 25150 := by
      constructor
      · rw [hs.first]
        exact (WeightCap.of_total hh).mono (by omega)
      rw [hs.second]
      exact (weight_ordinary (k:=3) (fun i => by omega) _).mono (by omega)
    exact h.still ht' (t:=1) (by decide) (by omega)
      (fun z hz => thick_one.mpr (h.sites z hz _ hF)) hc.samples hc.deriv
  apply Tangent.test h.prime h.dim_eq hq hf (hT 21000000) hQ (p:=2130706433) (by decide)
  have hd : Q.totalDegree ≤ (37236*37236+2*37236)*38 := by
    have ht' := hfee.first
    rw [hs.first] at ht'
    exact (total_of_cap ht').trans (hr.pole_deg hmax)
  have hq' : (R.totalDegree:ℚ)*Q.totalDegree ≤ 20*((37236*37236+2*37236)*38) := by
    exact_mod_cast Nat.mul_le_mul hdeg hd
  change (R.totalDegree:ℚ)*Q.totalDegree < _
  norm_num
  linarith only [hq',hl]
end Aster71
end
end
/- AsterPoleAmbient71 -/
section
/-! The shifted determinant does not vanish identically on a small
hypersurface carrying a large regular sample. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}
variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}
local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}
variable {A B : Polynomial H} {χ : K →+* H} {z w : H}
variable {r : Rate} {W : Coord → ℕ} {l : ℕ}
variable {D : Ideal (MvPolynomial Coord E)} {G : Graph E} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}
variable {T : Finset K} {j₀ : K → Coord → E} {B₀ : Box Coord} {v₀ : ℕ}
  {i₀ : Coord} [Infinite E]
open MvPolynomial
variable {b₀ w₀ : ℕ}
theorem JetData.ambient
    (h : JetData f ι (ν Polynomial.X) d j₀ T 3 n) (hb : PhysicalBase k d ι n)
    (hr : r.Valid b.d) (ht : 100000000000000000 ≤ T.card)
    (hq : Prime R) (hdeg : R.totalDegree ≤ 20) (hR : ShortEq k R)
    (hv : ∀ z ∈ T,eval (j₀ z) R = 0)
    (ha : ∀ z ∈ T,eval (j₀ z) (pderiv 3 R) ≠ 0)
    (hW : (scalarMotion d R).Small Fin.val v₀) (hv₀ : 0 < v₀) (hmax : v₀ ≤ 11) :
    (scalarMotion d R).check d b ι (ν Polynomial.X) n r.x ∉ Ideal.span {R} := by
  intro hc
  have hp := Ideal.isPrime_span_singleton_of_prime hq
  have hd : dim (Ideal.span {R}) = 3 := by
    have hh := natDegree_affineHilbertPolynomial_span_singleton_add_one hq.ne_zero hp.ne_top
    rw [Nat.card_eq_fintype_card,Fintype.card_fin] at hh
    exact Nat.succ.inj hh
  have hs (z : K) (hz : z ∈ T) : j₀ z ∈ zeroLocus E (Ideal.span {R}) := by
    intro F hF
    rw [aeval_eq_eval]
    exact (Ideal.span_singleton_le_iff_mem (RingHom.ker (eval (j₀ z)))).mpr (hv z hz) hF
  have hm (z : K) (hz : z ∈ T) : (scalarMotion d R).Regular d (j₀ z) :=
    (h.aligned z hz).full_regular (hv z hz) (ha z hz)
  have ht' : Tangent ((scalarMotion d R).differential d) (Ideal.span {R}) :=
    Tangent.principal (by rw [scalar_fixed];exact Ideal.zero_mem _)
  have hn := hb.length
  have hx := hr.bounds.2.2.1
  obtain ⟨F,inst,φ,he,⟨g⟩⟩ := h.assemble rfl hm hr (by omega) hp (by omega) hs ht'
    (by rw [scalar_rate,sub_self];exact Ideal.zero_mem _) hc
  letI := ((baseMap φ).comp (lifted E : k →+* E)).toAlgebra
  have hbase : ∀ c : k,baseMap φ (lifted E c) = algebraMap k F c := fun _ => rfl
  have hseen : ∀ z ∈ T,Sees φ (scalarMotion d R) g.deriv (j₀ z) := by
    intro z _ A _ _ e
    exact point_le fun i => e i (g.orbit.lower i)
  have hG : R ∈ RingHom.ker φ := he ▸ Ideal.mem_span_singleton_self R
  have hd' : dim (RingHom.ker φ) = 3 := he ▸ hd
  have hg := g.covered (lifted E) hbase h rfl hm hseen (by rwa [←he]) hx (by omega)
  let L := (affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff
  have hl : 0 < L := leadingCoeff_affineHilbertPolynomial_pos (RingHom.ker_isPrime φ).ne_top
  obtain ⟨κ₀,hι⟩ := hb.inclusion
  have hu := g.scalar_rank (m:=2) hbase hι hb.deriv h.fresh hb.char hr (by omega) hb.upper
    hW (fun i hi => by omega) hv₀ hG hR (chart_three hG hR hq.ne_zero) hd'
    (e:=2*L) (by change L<2*L;linarith)
    (a:=15000000000*(v₀:ℚ)^2*L) (by
      push_cast
      norm_num
      linarith only [show 0 < (v₀:ℚ)^2*L by positivity])
  have hu' := hg.mass (RingHom.ker_isPrime φ) hd' (by decide)
    (fun z hz => ⟨0,regular_three (by rw [←he];exact hs z hz) hG (ha z hz)⟩) hu
    (b:=30000000000000*(v₀:ℚ)^2*L) (by
      norm_num [Nat.factorial]
      linarith only [show 0 < (v₀:ℚ)^2*L by positivity])
  rw [←he] at hu'
  have hh := cap_points (by simp) hs hu'
  have he' : (6:ℚ)*L = R.totalDegree := by
    have hh' := affineDegree_span_singleton hq.ne_zero
    rw [he,affineDegree,show (affineHilbertPolynomial (RingHom.ker φ)).natDegree = 3 from hd'] at hh'
    simpa [Nat.factorial,L] using hh'
  have ht'' : (100000000000000000:ℚ) ≤ T.card := by exact_mod_cast ht
  have hm' : (v₀:ℚ)^2*R.totalDegree ≤ 11^2*20 := by
    exact_mod_cast Nat.mul_le_mul (Nat.pow_le_pow_left hmax 2) hdeg
  rw [←he'] at hm'
  norm_num [Nat.factorial] at hh
  linarith only [ht'',hh,hm']
end Aster71
end
end
/- AsterPoleSurface71 -/
section
/-! Regular samples on a sufficiently populated hypersurface enjoy the
smaller square rate without a second physical equation. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}
variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}
local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}
variable {A B : Polynomial H} {χ : K →+* H} {z w : H}
variable {r : Rate} {W : Coord → ℕ} {l : ℕ}
variable {D : Ideal (MvPolynomial Coord E)} {G : Graph E} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}
variable {T : Finset K} {j₀ : K → Coord → E} {B₀ : Box Coord} {v₀ : ℕ}
  {i₀ : Coord} [Infinite E]
open MvPolynomial
variable {b₀ w₀ : ℕ}
theorem JetData.pole_surface [CharP E 2130706433]
    (h : JetData f ι (ν Polynomial.X) d j₀ T 3 n) (hb : PhysicalBase k d ι n)
    (hr : r.Valid b.d) (ht : 100000000000000000 ≤ T.card)
    (hq : Prime R) (hR : ShortEq k R)
    (hv : ∀ z ∈ T,eval (j₀ z) R = 0)
    (ha : ∀ z ∈ T,eval (j₀ z) (pderiv 3 R) ≠ 0)
    (hs : Speeds B₀ l s v₀) (hl : l ≤ 49584) (h3 : 3 ∣ l)
    (hdeg : Law R 3 b₀ w₀) (hi : 3 ∈ R.vars) (hmax : b₀ ≤ 20)
    (hb₀ : 2*(b₀-1) ≤ s) (hw₀ : 2*(w₀-3)+1 ≤ v₀)
    (hv₀ : 7 ≤ v₀) (hv' : v₀ ≤ 11) (hs' : v₀ ≤ s) (hmax' : s ≤ 38) :
    RateCap (B₀.chart E) (Ideal.span {R}) T j₀ (fun _ => 1) 2 (89000^2/(l:ℚ)^2) := by
  obtain ⟨κ₀,hι⟩ := hb.inclusion
  have hf := h.ambient hb hr ht hq (hdeg.ordinary.trans hmax) hR hv ha
    (hdeg.second (d:=d) hw₀) hs.index hv'
  have h₁ : (scalarMotion d R).Small B₀.S s :=
    by rw [hs.first];exact hdeg.first hs.ordinary hb₀
  have h₂ : (scalarMotion d R).Small B₀.T v₀ :=
    by rw [hs.second];exact hdeg.second hw₀
  have hn := hb.length
  have hc := hr.bounds.2.2.2.1
  have hx := hr.bounds.2.2.1
  have ht' := hr.bounds.2.2.2.2.2.2.2.2.2.1
  have hcurve := h.curve hdeg hi (p:=2130706433) (by omega) hs hb₀ hw₀ hr (by omega) (by omega)
  refine RateCap.mono ?_ hr.pole_bound
  intro D hD hp hd
  rw [←load_incident]
  let U := incident D T j₀
  have hu : U ⊆ T := incident_sub
  have hsites (z : K) (hz : z ∈ U) : j₀ z ∈ zeroLocus E D := (mem_incident.mp hz).2
  have hreg (z : K) (hz : z ∈ U) : (scalarMotion d R).Regular d (j₀ z) :=
    (h.aligned z (hu hz)).full_regular (hv z (hu hz)) (ha z (hu hz))
  by_contra hh
  have hH : Heavy B₀ D U j₀ s v₀ l ((r.c+1:ℚ)/l) (r.surface+1240) :=
    ⟨hp,hd,hsites,hs.pos,hs.horizontal,hs.vertical,by positivity,
      (hcurve.restrict hD).sub hu,hh⟩
  have hD' := hD (Ideal.mem_span_singleton_self R)
  have hsep : pderiv 3 R ∉ D := by
    intro h'
    have he : U.card = 0 := card_eq_zero.mpr (eq_empty_of_forall_notMem
      (fun z hz => ha z (hu hz) (by rw [←aeval_eq_eval];exact hsites z hz _ h')))
    exact hh (load_unit hd (by rw [he,Nat.cast_zero];positivity))
  have hI := hH.pole hr (by omega) (h.sub hu (le_refl 3)) hreg hs h₁ h₂ hv₀ hs' hmax'
    hD' hq (hdeg.ordinary.trans hmax) hsep hf
  exact hI.closed hι hb.deriv hb.char hr (by omega) hb.upper hs.index hl h3 hs.second
    (fun i => by rw [hs.first,mul_one];exact (Nat.mul_le_mul_left _ hs').trans hs.horizontal)
    hs.vertical hR (chart_two hD' hR hq hf hI.singular (Or.inr rfl))
end Aster71
end
end
/- AsterBand71 -/
section
/-! The three scalar surface bounds with a common
scale. All are used with the same curve estimate. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}
variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}
local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}
variable {A B : Polynomial H} {χ : K →+* H} {z w : H}
variable {r : Rate} {W : Coord → ℕ} {l : ℕ}
variable {D : Ideal (MvPolynomial Coord E)} {G : Graph E} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}
variable {T : Finset K} {j₀ : K → Coord → E} {B₀ : Box Coord} {v₀ : ℕ}
  {i₀ : Coord} [Infinite E]
namespace Census
open MvPolynomial
variable {b₀ u₀ : ℕ} {w₀ : K → ℕ} {a₀ : ℚ}
  [CharP E 2130706433]
structure Band (B : Box Coord) (R : MvPolynomial Coord E) (b u s v l : ℕ) : Prop extends
    Model B R b u where
  active : 3 ∈ R.vars
  small : b ≤ 251
  speed : Speeds B l s v
  scale : l ≤ 49584
  multiple : 3 ∣ l
  deg : 2*(b-1) ≤ s
  indexSpeed : 2*(u-3)+1 ≤ v
namespace Band
variable (h : Band B₀ R b₀ u₀ s v₀ l)
include h
theorem derivative : pderiv 3 R ≠ 0 :=
  active_partial (h.law.ordinary.trans_lt
    (show b₀ < 2130706433 by have := h.small;omega)) h.active
theorem curve (hr : r.Valid b.d) (hn : 1074472 ≤ n)
    (hj : JetData f ι u d j₀ T 3 n) :
    RateCap (B₀.chart E) (Ideal.span {R}) T j₀ (fun _ => 1) 1 (117673/(l:ℚ)) := by
  have hβ := hr.bounds.2.2.2.2.2.2.2.2.2.1
  have hc := hr.bounds.2.2.2.1
  have hb := h.small
  have hl := h.scale
  refine (hj.curve h.law h.active (p:=2130706433) (by omega) h.speed h.deg
    h.indexSpeed hr (by omega) (by omega)).mono ?_
  exact div_le_div_of_nonneg_right (by exact_mod_cast hr.bounds.2.2.2.2.1) (by positivity)
theorem scene (hr : r.Valid b.d) (hn : 1074472 ≤ n)
    (hj : JetData f ι u d j₀ T 3 n)
    (ho : ∀ z ∈ T,R ∈ thick (j₀ z) (w₀ z)) (hw : 0 < ∑ z ∈ T,w₀ z)
    (ha : 0 ≤ a₀)
    (hh : RateCap (B₀.chart E) (Ideal.span {R}) T j₀ (fun _ => 1) 2 (a₀/(l:ℚ)^2)) :
    B₀.Scene R T j₀ w₀ (a₀/(l:ℚ)^2) (117673/(l:ℚ)) :=
  ⟨h.prime,h.room.toStandard,ho,hw,hh,h.curve hr hn hj,by positivity,by positivity⟩
theorem ordinary (hr : r.Valid b.d) (hn : 1074472 ≤ n)
    (hj : JetData f ι u d j₀ T 3 n) :
    RateCap (B₀.chart E) (Ideal.span {R}) T j₀ (fun _ => 1) 2 (117673^2/(l:ℚ)^2) := by
  have hβ := hr.bounds.2.2.2.2.2.2.2.2.2.1
  have hc := hr.bounds.2.2.2.1
  have hb := h.small
  have hl := h.scale
  exact (hj.surface h.law h.active (p:=2130706433) (by omega) h.speed h.deg h.indexSpeed
    hr (by omega) (by omega)).mono (by rw [div_pow])
end Band
end Census
end Aster71
end
end
/- AsterProjected71 -/
section
/-! Project away the last coordinate by evaluating it at zero.
A linear cut recovers exactly the three-coordinate mixed cost. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}
variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}
local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}
variable {A B : Polynomial H} {χ : K →+* H} {z w : H}
variable {r : Rate} {W : Coord → ℕ} {l : ℕ}
variable {D : Ideal (MvPolynomial Coord E)} {G : Graph E} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}
variable {T : Finset K} {j₀ : K → Coord → E} {B₀ : Box Coord} {v₀ : ℕ}
  {i₀ : Coord} [Infinite E]
namespace Census
open MvPolynomial
variable {b₀ u₀ : ℕ} {w₀ : K → ℕ} {a₀ : ℚ}
  [CharP E 2130706433]
omit [Infinite E] [CharP E 2130706433] in
theorem frozen (hj : JetData f ι u d j₀ T 3 n) (i : Coord) :
    JetData f ι u d (freeze i ∘ j₀) T i n := by
  have h₀ (z : K) : (freeze i ∘ j₀) z 0 = j₀ z 0 := by
    simp [freeze]
  refine ⟨hj.constant,hj.unit,hj.char,hj.fresh,hj.inside,?_,?_,?_⟩
  · simpa only [h₀] using hj.values
  · intro z hz
    rw [h₀,hj.init _ hz]
  intro z hz j hj'
  simp only [Function.comp_apply,freeze,ite_eq_left hj'.le,
    ite_eq_left (show (⟨j.val+1,by omega⟩ : Coord) ≤ i from hj')]
  exact hj.aligned _ hz _ (hj'.trans_le (by fin_cases i <;> decide))
omit [Infinite E] [CharP E 2130706433] in
theorem outside (hp : Prime R) (hr : pderiv 3 R = 0) :
    MvPolynomial.X 3 ∉ Ideal.span {R} := by
  intro h
  obtain ⟨F,he⟩ := Ideal.mem_span_singleton.mp h
  have h₀ := congrArg (pderiv 3) he
  rw [pderiv_X_self,pderiv_mul,hr,zero_mul,zero_add] at h₀
  exact hp.not_unit (isUnit_of_dvd_one ⟨_,h₀⟩)
theorem Model.projected
    (hm : Model B₀ R b₀ u₀)
    (hj : JetData f ι u d j₀ T 3 n)
    (hr : r.Valid b.d) (hn : 1074472 ≤ n)
    (hvar : i₀ ∈ R.vars) (ha : active R i₀) (hi : i₀ < 3)
    (ht : T.Nonempty) (he : ∀ z ∈ T,eval (j₀ z) R = 0)
    (hs : Speeds B₀ 6 s v₀) (hb : 2*(b₀-1) ≤ s) (hw : 2*(u₀-i₀.val)+1 ≤ v₀)
    (hdeg : b₀ ≤ 251) :
    (T.card:ℚ) ≤ (117673/6)^2 * mixed B₀.a B₀.b b₀ u₀ 1 3 := by
  have h₀ := frozen hj i₀
  have hl : Law R i₀ b₀ u₀ := ⟨hm.law.ordinary,hm.law.index,ha⟩
  have hc := hr.bounds.2.2.2.1
  have hβ := hr.bounds.2.2.2.2.2.2.2.2.2.1
  have hchar : b₀ < 2130706433 := by omega
  have hscene : B₀.Scene R T (freeze i₀ ∘ j₀) (fun _ => 1)
      ((117673/6)^2) ((r.c+1:ℚ)/6) := by
    refine ⟨hm.prime,hm.room.toStandard,?_,?_,?_,?_,by norm_num,by positivity⟩
    · intro z hz
      rw [thick_one,aeval_eq_eval,Function.comp_apply,kept_value (kept_iff.mpr ha),he _ hz]
    · simpa using card_pos.mpr ht
    · simpa only [Nat.cast_ofNat] using h₀.surface hl hvar hchar hs hb hw hr (by omega) (by omega)
    simpa only [Nat.cast_ofNat] using h₀.curve hl hvar hchar hs hb hw hr (by omega) (by omega)
  have hf : MvPolynomial.X 3 ∈ B₀.frame E 1 3 := by
    rw [B₀.mem_frame,hs.first,hs.second]
    exact ⟨WeightCap.var _,WeightCap.var _⟩
  have hh := hm.portion_bound hscene (outside hm.prime (ha.silent hi)) hf
  simpa [freeze,hi.not_ge] using hh
end Census
end Aster71
end
end
/- AsterTypeCap71 -/
section
/-! Normalization of a prime scalar law, valid for every
admissible choice of the two caps. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Census
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.Halyard71
open scoped Classical
local notation "Coord" => Fin 4
variable {B : Box Coord} {a b c d e i j k m n p q r s t u v w : ℕ}
variable {E : Type} [Field E] {H : MvPolynomial Coord E}
open Koala73.Loom
def idx (H : MvPolynomial Coord E) := weightedTotalDegree Fin.val H
theorem one_weight (H : MvPolynomial Coord E) :
    weightedTotalDegree (fun _ => 1) H = H.totalDegree :=
  le_antisymm (cap_equiv.mpr (WeightCap.of_total le_rfl))
    (total_of_cap (highest _ _))
theorem idx_le (H : MvPolynomial Coord E) : idx H ≤ 3*H.totalDegree := by
  apply cap_equiv.mpr
  intro z hz
  have he := le_totalDegree hz
  change z.degree ≤ H.totalDegree at he
  rw [Finsupp.degree_eq_weight_one,Finsupp.weight_eq_sum] at he
  rw [Finsupp.weight_eq_sum]
  refine (sum_le_sum (g:=fun j => 3*(z j • (1:ℕ))) (fun j _ => ?_)).trans ?_
  · simp only [smul_eq_mul,mul_one,mul_comm 3]
    exact Nat.mul_le_mul_left _ (show j.val ≤ 3 by omega)
  rw [←mul_sum]
  exact Nat.mul_le_mul_left _ he
structure TypeCap (H : MvPolynomial Coord E) (b u : ℕ) : Prop where
  prime : Prime H
  degree : H.totalDegree = b
  index : idx H = u
namespace TypeCap
variable (h : TypeCap H b u)
include h
theorem active_last : ∃ i ∈ H.vars, active H i := by
  have hn := has_variable (Ideal.isPrime_span_singleton_of_prime h.prime).ne_top
    (Ideal.mem_span_singleton_self H) h.prime.ne_zero
  exact ⟨_,max'_mem _ hn,fun _ hi => le_max' _ _ hi⟩
theorem index_le : u ≤ 3*b := by rw [←h.degree,←h.index];exact idx_le H
theorem degree_pos : 0 < b := by
  obtain ⟨i,hi,_⟩ := h.active_last
  obtain ⟨x,hx,hx'⟩ := coord_term hi
  obtain ⟨y,rfl⟩ := lower_term hx'
  have he := le_totalDegree hx
  change Finsupp.degree (y+Finsupp.single i 1) ≤ H.totalDegree at he
  rw [map_add,Finsupp.degree_single,h.degree] at he
  omega
theorem mem_index {j : Coord} (hj : j ∈ H.vars) : j.val ≤ u := by
  obtain ⟨x,hx,hx'⟩ := coord_term hj
  obtain ⟨y,rfl⟩ := lower_term hx'
  have he := (highest Fin.val H) _ hx
  rw [map_add,Finsupp.weight_single,one_smul,←idx,h.index] at he
  clear * - he; omega
theorem model (hB : Room B) : Model B H b u :=
  ⟨hB,h.prime,by rw [hB.first,one_weight,h.degree],by rw [hB.second];exact h.index⟩
theorem variable_pos (hu : 0 < u) {i : Coord} (hi : active H i) : 0 < i.val := by
  by_contra hh
  have he : WeightCap Fin.val 0 H := by
    intro z hz
    rw [Finsupp.weight_eq_sum]
    exact (sum_eq_zero fun j _ => by
      by_cases h₀ : z j = 0
      · simp [h₀]
      have hj := hi j ((mem_vars_iff_mem_support j).mpr ⟨z,hz,Finsupp.mem_support_iff.mpr h₀⟩)
      rw [show j.val=0 by omega,smul_zero]).le
  exact hu.not_ge (h.index.symm.trans_le (cap_equiv.mpr he))
theorem single {J : Type} {T : Finset J} {x : J → Coord → E}
    (hu : u = 0) (hi : Set.InjOn (fun z => x z 0) (T : Set J))
    (he : ∀ z ∈ T,eval (x z) H = 0) : T.card ≤ b := by
  refine (value_bound (i:=0) (fun j hj => ?_) h.prime.ne_zero hi he).trans_eq h.degree
  have := h.mem_index hj
  exact Fin.ext (show j.val=0 by omega)
end TypeCap
end Aster71.Census
end
end
/- AsterTwist71 -/
section
/-! Coefficient transport, descent of fixed elements and normalized divisors over a Galois extension. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Factors
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical
local notation "Coord" => Fin 4
variable {E L : Type} [Field E] [Field L] [Algebra E L] [IsGalois E L]
  {H D : MvPolynomial Coord E}
  {F G P Q : MvPolynomial Coord L} {x : Coord → E}
  {a : Coord →₀ ℕ} {b u n m : ℕ}
local notation "ρ" => MvPolynomial.map (σ:=Coord) (algebraMap E L)
local notation "Aut" => L ≃ₐ[E] L
def twist (g : Aut) := MvPolynomial.mapEquiv Coord g.toRingEquiv
theorem twist_base (g : Aut) (H : MvPolynomial Coord E) : twist g (ρ H) = ρ H := by
  ext a
  unfold twist
  rw [mapEquiv_apply,coeff_map,coeff_map]
  exact g.commutes _
theorem twist_comp (g h : Aut) (P : MvPolynomial Coord L) :
    twist g (twist h P) = twist (h.trans g) P := by
  ext a
  simp only [twist,mapEquiv_apply,coeff_map]
  rfl
theorem twist_refl (P : MvPolynomial Coord L) : twist (AlgEquiv.refl : Aut) P = P := by
  ext a
  rw [twist,mapEquiv_apply,coeff_map]
  rfl
theorem fixed (h : ∀ g : Aut,twist g P = P) :
    ∃ R : MvPolynomial Coord E,ρ R = P := by
  rw [←Set.mem_range,mem_range_map_iff_coeffs_subset]
  intro c hc
  obtain ⟨i,_,rfl⟩ := mem_coeffs_iff.mp hc
  apply (InfiniteGalois.mem_range_algebraMap_iff_fixed (k:=E) (P.coeff i)).mpr
  intro g
  have ht := congrArg (fun F : MvPolynomial Coord L => F.coeff i) (h g)
  simp only [twist,mapEquiv_apply,coeff_map] at ht
  exact ht
theorem normalize (hn : P ≠ 0) :
    ∃ Q : MvPolynomial Coord L, Associated P Q ∧ ∃ a,Q.coeff a = 1 := by
  obtain ⟨a,ha⟩ := support_nonempty.mpr hn
  have he := mem_support_iff.mp ha
  have hu := (isUnit_iff_ne_zero.mpr (inv_ne_zero he)).map (MvPolynomial.C (σ:=Coord))
  exact ⟨P * MvPolynomial.C (P.coeff a)⁻¹,⟨hu.unit,rfl⟩,a,by
    rw [mul_comm,coeff_C_mul,inv_mul_cancel₀ he]⟩
theorem normalized_eq (hp : P.coeff a = 1) (hq : Q.coeff a = 1)
    (h : Associated P Q) : P = Q := by
  obtain ⟨v,rfl⟩ := h
  obtain ⟨c,_,hc⟩ := isUnit_iff_eq_C_of_isReduced.mp v.isUnit
  rw [hc,mul_comm,coeff_C_mul,hp,mul_one] at hq
  rw [hc,hq,map_one,mul_one]
theorem fixed_divisor (hp : P.coeff a = 1) (h : ∀ g : Aut, Associated P (twist g P)) :
    ∃ R : MvPolynomial Coord E,ρ R = P := by
  apply fixed
  intro g
  refine (normalized_eq hp ?_ (h g)).symm
  rw [twist,mapEquiv_apply,coeff_map,hp,map_one]
end Aster71.Factors
end
end
/- AsterOrbitHull71 -/
section
/-! Descend the least common multiple of the conjugates. Its existence follows by minimizing total degree, without an orbit enumeration. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Factors
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical
local notation "Coord" => Fin 4
variable {E L : Type} [Field E] [Field L] [Algebra E L] [IsGalois E L]
  {H D : MvPolynomial Coord E}
  {F G P Q : MvPolynomial Coord L} {x : Coord → E}
  {a : Coord →₀ ℕ} {b u n m : ℕ}
local notation "ρ" => MvPolynomial.map (σ:=Coord) (algebraMap E L)
local notation "Aut" => L ≃ₐ[E] L
def Covers (E : Type) [Field E] [Algebra E L] (P F : MvPolynomial Coord L) :=
  ∀ g : L ≃ₐ[E] L,twist g P ∣ F
theorem Covers.base (h : P ∣ ρ H) : Covers E P (ρ H) := by
  intro g
  simpa only [twist_base] using map_dvd (twist g) h
theorem Covers.move (h : Covers E P F) (g : Aut) : Covers E P (twist g F) := by
  intro t
  have hh := map_dvd (twist g) (h (t.trans g.symm))
  rw [twist_comp,show (t.trans g.symm).trans g = t by ext x;simp] at hh
  exact hh
theorem Covers.left (h : Covers E P F) : P ∣ F := by
  simpa only [twist_refl] using h (AlgEquiv.refl : Aut)
theorem equal_degree (h : F ∣ G) (hn : G ≠ 0) (he : G.totalDegree ≤ F.totalDegree) :
    Associated F G := by
  obtain ⟨R,rfl⟩ := h
  rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)] at he
  have ht := totalDegree_eq_zero_iff_eq_C.mp (show R.totalDegree=0 by omega)
  have h₀ : R.coeff 0 ≠ 0 := by
    intro hx
    rw [hx,map_zero] at ht
    exact hn (by rw [ht,mul_zero])
  have hu := isUnit_iff_eq_C_of_isReduced.mpr ⟨_,isUnit_iff_ne_zero.mpr h₀,ht⟩
  exact ⟨hu.unit,rfl⟩
theorem Covers.minimal (h : Covers E P F) (hf : F ≠ 0) :
    ∃ Q : MvPolynomial Coord L,Q ≠ 0 ∧ Covers E P Q ∧
      ∀ G,Covers E P G → Q ∣ G := by
  letI : GCDMonoid (MvPolynomial Coord L) := UniqueFactorizationMonoid.toGCDMonoid _
  let W (n : ℕ) := ∃ Q : MvPolynomial Coord L,Q ≠ 0 ∧ Covers E P Q ∧ Q.totalDegree = n
  have hx : ∃ n,W n := ⟨_,F,hf,h,rfl⟩
  obtain ⟨Q,hQ,hc,hd⟩ := Nat.find_spec hx
  refine ⟨Q,hQ,hc,fun G hg => ?_⟩
  have hu := gcd_dvd_left Q G
  have hv := gcd_dvd_right Q G
  have hn := ne_zero_of_dvd_ne_zero hQ hu
  have hw : Covers E P (gcd Q G) := fun g => dvd_gcd (hc g) (hg g)
  have hz : Q.totalDegree ≤ (gcd Q G).totalDegree := hd.le.trans
    (Nat.find_min' hx ⟨_,hn,hw,rfl⟩)
  exact (equal_degree hu hQ hz).dvd'.trans hv
theorem Covers.descend (h : Covers E P F) (hf : F ≠ 0) :
    ∃ R : MvPolynomial Coord E, Covers E P (ρ R) ∧
      ∀ G,Covers E P G → ρ R ∣ G := by
  obtain ⟨Q,hQ,hc,hv⟩ := h.minimal hf
  obtain ⟨M,hm,a,ha⟩ := normalize hQ
  have hm' : Covers E P M := fun g => (hc g).trans hm.dvd
  have hs (G) (hg : Covers E P G) : M ∣ G := hm.dvd'.trans (hv G hg)
  have hh (g : Aut) : Associated M (twist g M) := by
    refine associated_of_dvd_dvd (hs _ (hm'.move g)) ?_
    have hh := map_dvd (twist g) (hs _ (hm'.move g.symm))
    rwa [twist_comp,show g.symm.trans g = (AlgEquiv.refl : Aut) by ext x;simp,twist_refl] at hh
  obtain ⟨R,rfl⟩ := fixed_divisor ha hh
  exact ⟨R,hm',hs⟩
end Aster71.Factors
end
end
/- AsterSingleOrbit71 -/
section
/-! A base prime is the least common multiple of the conjugates of any one of its factors. Every factor lies in that same orbit. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Factors
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical
local notation "Coord" => Fin 4
variable {E L : Type} [Field E] [Field L] [Algebra E L] [IsGalois E L]
  {H D : MvPolynomial Coord E}
  {F G P Q : MvPolynomial Coord L} {x : Coord → E}
  {a : Coord →₀ ℕ} {b u n m : ℕ}
local notation "ρ" => MvPolynomial.map (σ:=Coord) (algebraMap E L)
local notation "Aut" => L ≃ₐ[E] L
theorem reflect_dvd (h : ρ D ∣ ρ H) : D ∣ H := by
  by_cases hd : D = 0
  · rw [hd,map_zero,zero_dvd_iff] at h
    have h₀ := (map_eq_zero_iff _ (MvPolynomial.map_injective _ (algebraMap E L).injective)).mp h
    exact h₀.symm ▸ dvd_zero _
  obtain ⟨Q,hq⟩ := h
  have hn : ρ D ≠ 0 :=
    (map_ne_zero_iff _ (MvPolynomial.map_injective _ (algebraMap E L).injective)).mpr hd
  have ht (g : Aut) : twist g Q = Q := by
    have he := congrArg (twist g) hq
    rw [twist_base,map_mul,twist_base,hq] at he
    exact (mul_left_cancel₀ hn he).symm
  obtain ⟨R,rfl⟩ := fixed ht
  rw [←map_mul] at hq
  exact ⟨R,MvPolynomial.map_injective _ (algebraMap E L).injective hq⟩
theorem all_conjugates (hH : Prime H) (hp : Prime P) (hd : P ∣ ρ H)
    (hf : Covers E P F) : ρ H ∣ F := by
  have hn := (map_ne_zero_iff (ρ) (MvPolynomial.map_injective _ (algebraMap E L).injective)).mpr
    hH.ne_zero
  obtain ⟨R,hc,hm⟩ := (Covers.base hd).descend hn
  have hu : ¬ IsUnit R := fun hh => hp.not_isUnit (isUnit_of_dvd_unit hc.left (hh.map ρ))
  have hd' := reflect_dvd (hm _ (Covers.base hd))
  have he := (hH.irreducible.dvd_iff.mp hd').resolve_left hu
  exact (map_dvd ρ he.dvd).trans (hm _ hf)
theorem transitive (hH : Prime H) (hp : Prime P) (hd : P ∣ ρ H)
    (hq : Prime Q) (hq' : Q ∣ ρ H) : ∃ g : Aut,Associated (twist g P) Q := by
  obtain ⟨R,hr⟩ := hq'
  have hn := (map_ne_zero_iff (ρ) (MvPolynomial.map_injective _ (algebraMap E L).injective)).mpr
    hH.ne_zero
  have hR : R ≠ 0 := right_ne_zero_of_mul (hr ▸ hn)
  by_contra! ht
  have hc : Covers E P R := by
    intro g
    have hg : Prime (twist g P) := (MulEquiv.prime_iff _).mpr hp
    have hh := Covers.base hd g
    rw [hr] at hh
    exact (hg.dvd_or_dvd hh).resolve_left (fun h' => ht g (hg.associated_of_dvd hq h'))
  have hl := all_conjugates hH hp hd hc
  obtain ⟨W,hw⟩ := hl
  rw [hr,mul_comm Q,mul_assoc] at hw
  exact hq.not_isUnit (isUnit_of_dvd_one ⟨W,mul_left_cancel₀ hR ((mul_one R).trans hw)⟩)
theorem moved (hH : Prime H) (hp : Prime P) (hd : P ∣ ρ H) (hn : ¬Prime (ρ H)) :
    ∃ g : Aut,¬ P ∣ twist g P := by
  by_contra! ht
  have hc : Covers E P P := fun g =>
    (hp.associated_of_dvd ((MulEquiv.prime_iff _).mpr hp) (ht g)).dvd'
  exact hn ((associated_of_dvd_dvd hd (all_conjugates hH hp hd hc)).prime hp)
end Aster71.Factors
end
end
/- AsterConjugatePoints71 -/
section
/-! All factors of a base prime contain every base-rational sample of the prime. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Factors
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical
local notation "Coord" => Fin 4
variable {E L : Type} [Field E] [Field L] [Algebra E L] [IsGalois E L]
  {H D : MvPolynomial Coord E}
  {F G P Q : MvPolynomial Coord L} {x : Coord → E}
  {a : Coord →₀ ℕ} {b u n m : ℕ}
local notation "ρ" => MvPolynomial.map (σ:=Coord) (algebraMap E L)
local notation "Aut" => L ≃ₐ[E] L
theorem prime_through {x : Coord → L} (h : F ≠ 0) (he : eval x F = 0) :
    ∃ Q : MvPolynomial Coord L,Prime Q ∧ Q ∣ F ∧ eval x Q = 0 := by
  induction F using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact False.elim (h rfl)
  | h₂ a ha => exact False.elim ((ha.map (eval x)).ne_zero he)
  | h₃ a p ha hp ih =>
    rw [map_mul] at he
    rcases mul_eq_zero.mp he with he|he
    · exact ⟨p,hp,dvd_mul_right ..,he⟩
    obtain ⟨Q,hQ,hd,hx⟩ := ih ha he
    exact ⟨Q,hQ,hd.trans (dvd_mul_left ..),hx⟩
def extPoint (L : Type) [Field L] [Algebra E L] (x : Coord → E) := algebraMap E L ∘ x
theorem eval_base (x : Coord → E) (H : MvPolynomial Coord E) :
    eval (extPoint L x) (ρ H) = algebraMap E L (eval x H) :=
  (map_eval _ _ _).symm
theorem eval_twist (g : Aut) (x : Coord → E) (P : MvPolynomial Coord L) :
    eval (extPoint L x) (twist g P) = g (eval (extPoint L x) P) := by
  have he : g.toRingEquiv.toRingHom ∘ extPoint L x = extPoint L x :=
    funext (fun i => g.commutes _)
  have h := map_eval g.toRingEquiv.toRingHom (extPoint L x) P
  rw [he] at h
  exact h.symm
theorem through (hH : Prime H) (hp : Prime P) (hd : P ∣ ρ H) (hx : eval x H = 0) :
    eval (extPoint L x) P = 0 := by
  have hn := (map_ne_zero_iff (ρ) (MvPolynomial.map_injective _ (algebraMap E L).injective)).mpr
    hH.ne_zero
  obtain ⟨Q,hQ,hq,hx'⟩ := prime_through hn (show eval (extPoint L x) (ρ H) = 0
    by rw [eval_base,hx,map_zero])
  obtain ⟨g,hg⟩ := transitive hH hp hd hQ hq
  have hz := map_dvd (eval (extPoint L x)) hg.dvd'
  rw [hx',zero_dvd_iff,eval_twist] at hz
  exact (map_eq_zero_iff g g.injective).mp hz
end Aster71.Factors
end
end
/- AsterBandRate71 -/
section
/-! The three scalar surface bounds with a common
scale. All are used with the same curve estimate. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}
variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}
local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}
variable {A B : Polynomial H} {χ : K →+* H} {z w : H}
variable {r : Rate} {W : Coord → ℕ} {l : ℕ}
variable {D : Ideal (MvPolynomial Coord E)} {G : Graph E} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}
variable {T : Finset K} {j₀ : K → Coord → E} {B₀ : Box Coord} {v₀ : ℕ}
  {i₀ : Coord} [Infinite E]
namespace Census
open MvPolynomial
variable {b₀ u₀ : ℕ} {w₀ : K → ℕ} {a₀ : ℚ}
  [CharP E 2130706433]
namespace Band
variable (h : Band B₀ R b₀ u₀ s v₀ l)
include h
theorem solid (hr : r.Valid b.d)
    (hp : PhysicalBase k d ι n)
    (hj : JetData f ι (ν Polynomial.X) d j₀ T 3 n)
    (hR : PolyBox k m R) (hm : m ≤ 1100000000)
    (haux : ∃ F, F ∉ Ideal.span {R} ∧ F.totalDegree ≤ 7652 ∧ ShortEq k F ∧
      ∀ z ∈ T, eval (j₀ z) F = 0) :
    RateCap (B₀.chart E) (Ideal.span {R}) T j₀ (fun _ => 1) 2 (7717500000/(l:ℚ)^2) := by
  obtain ⟨κ₀,hι⟩ := hp.inclusion
  have hn := hp.length
  have hx := hr.bounds.2.2.1
  exact hj.solid h.speed hι hp.deriv hp.char hr
    (by omega) hp.upper h.scale h.multiple (h.speed.vertical.trans h.room.flat.le)
    h.law h.deg h.indexSpeed h.active h.small h.prime hR hm haux
theorem pole (hr : r.Valid b.d)
    (hp : PhysicalBase k d ι n)
    (hj : JetData f ι (ν Polynomial.X) d j₀ T 3 n)
    (ht : 100000000000000000 ≤ T.card) (hR : ShortEq k R)
    (hv : ∀ z ∈ T,eval (j₀ z) R = 0)
    (ha : ∀ z ∈ T,eval (j₀ z) (pderiv 3 R) ≠ 0)
    (hb : b₀ ≤ 20) (hv₀ : 7 ≤ v₀) (hv' : v₀ ≤ 11) (hs : v₀ ≤ s) (hs' : s ≤ 38) :
    RateCap (B₀.chart E) (Ideal.span {R}) T j₀ (fun _ => 1) 2 (89000^2/(l:ℚ)^2) := by
  exact hj.pole_surface hp hr ht h.prime hR hv ha h.speed
    h.scale h.multiple h.law h.active hb h.deg h.indexSpeed hv₀ hv' hs hs'
theorem unit (hr : r.Valid b.d) (hn : 1074472 ≤ n)
    (hj : JetData f ι u d j₀ T 3 n)
    (hv : ∀ z ∈ T,eval (j₀ z) R = 0) (ht : T.Nonempty) :
    B₀.Scene R T j₀ (fun _ => 1) (117673^2/(l:ℚ)^2) (117673/(l:ℚ)) := by
  apply h.scene hr hn hj _ _ (by norm_num) (h.ordinary hr hn hj)
  · intro z hz
    rw [thick_one,aeval_eq_eval]
    exact hv z hz
  simpa using card_pos.mpr ht
end Band
end Census
end Aster71
end
end
/- AsterLayerExact71 -/
section
/-! Exact ambient multiplicities and the effect of division
on the order of a section at each sample. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E J : Type} [Field E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {V : Submodule E (MvPolynomial Coord E)}
  {b u i j m n a w q r t z : ℕ}
  {T S : Finset J} {y : J → Coord → E} {e : J → ℕ}
  {A C : ℚ}
def Exact (x : Coord → E) (F : MvPolynomial Coord E) (n : ℕ) :=
  ∃ a, Stem (around x F) a ∧ a.degree = n
namespace Exact
theorem of_ne (x : Coord → E) (hf : F ≠ 0) : ∃ n, Exact x F n := by
  obtain ⟨a,ha⟩ := Stem.of_ne (around_ne x hf)
  exact ⟨_,a,ha,rfl⟩
theorem contact (h : Exact x F n) : F ∈ thick x n := by
  obtain ⟨a,ha,rfl⟩ := h
  exact ha.thick
theorem upper (h : Exact x F n) : n ≤ F.totalDegree := by
  obtain ⟨a,ha,rfl⟩ := h
  exact (le_totalDegree (mem_support_iff.mpr ha.nonzero)).trans (around_degree ..)
theorem order (h : Exact x F n) : F ∈ thick x m ↔ m ≤ n := by
  constructor
  · obtain ⟨a,ha,rfl⟩ := h
    exact fun hh => le_of_not_gt (fun he => ha.nonzero (in_thick.mp hh _ he))
  exact fun he => thick_anti x he h.contact
theorem vanishes (h : Exact x F n) : eval x F = 0 ↔ 0 < n := by
  rw [←aeval_eq_eval,←thick_one,h.order]
  rfl
theorem absent (hx : eval x F ≠ 0) : Exact x F 0 := by
  obtain ⟨n,hn⟩ := of_ne x (show F ≠ 0 by rintro rfl;exact hx (map_zero _))
  exact Nat.eq_zero_of_not_pos (mt hn.vanishes.mpr hx) ▸ hn
theorem regular (hf : eval x F = 0) (hd : eval x (pderiv 3 F) ≠ 0) : Exact x F 1 := by
  obtain ⟨n,hn⟩ := of_ne x (show F ≠ 0 by rintro rfl;exact hd (by rw [map_zero,map_zero]))
  have hpos := hn.vanishes.mp hf
  have hlt : ¬2 ≤ n := by
    intro he
    apply hd
    rw [←aeval_eq_eval,←thick_one]
    exact partial_thick 3 (hn.order.mpr he)
  rwa [show 1=n by omega]
theorem mul (hf : Exact x F m) (hg : Exact x G n) : Exact x (F*G) (m+n) := by
  obtain ⟨a,ha,rfl⟩ := hf
  obtain ⟨b,hb,rfl⟩ := hg
  exact ⟨_,by rw [map_mul];exact ha.mul hb,map_add Finsupp.degree a b⟩
theorem pow (h : Exact x F m) (i : ℕ) : Exact x (F^i) (i*m) := by
  induction i with
  | zero =>
    rw [pow_zero,zero_mul]
    exact absent (by rw [map_one];exact one_ne_zero)
  | succ i ih =>
    rw [pow_succ,Nat.succ_mul]
    exact ih.mul h
theorem divide (h : Exact x F m) (hG : F*G ∈ thick x n) : G ∈ thick x (n-m) := by
  by_cases hg : G=0
  · rw [hg];exact Ideal.zero_mem _
  obtain ⟨a,ha⟩ := of_ne x hg
  have he := (h.mul ha).order.mp hG
  exact ha.order.mpr (by omega)
end Exact
end Aster71.Layers
end
end
/- AsterMandatory71 -/
section
/-! Excess incidence on a selected factor forces a prescribed
power in every layer. This step only uses the ordinary surface bound. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E J : Type} [Field E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {V : Submodule E (MvPolynomial Coord E)}
  {b u i j m n a w q r t z : ℕ}
  {T S : Finset J} {y : J → Coord → E} {e : J → ℕ}
  {A C : ℚ}
theorem frame_factor (hf : F*G ∈ B.frame E a w) (hn : F ≠ 0) (hn' : G ≠ 0) :
    weightedTotalDegree B.S F ≤ a ∧ weightedTotalDegree B.T F ≤ w ∧
    G ∈ B.frame E (a-weightedTotalDegree B.S F) (w-weightedTotalDegree B.T F) := by
  obtain ⟨h₁,h₂⟩ := B.mem_frame.mp hf
  rw [←cap_equiv,weight_mul _ hn hn'] at h₁ h₂
  exact ⟨by omega,by omega,B.mem_frame.mpr ⟨cap_equiv.mp (by omega),cap_equiv.mp (by omega)⟩⟩
theorem factor_small (hf : F*G ∈ B.frame E a w) (hn : F ≠ 0) :
    G ∈ B.frame E a w := by
  by_cases he : G = 0
  · rw [he];exact Submodule.zero_mem _
  exact B.frame_mono (Nat.sub_le _ _) (Nat.sub_le _ _) (frame_factor hf hn he).2.2
def regular (H : MvPolynomial Coord E) (T : Finset J) (y : J → Coord → E) :=
  T.filter fun z => eval (y z) (pderiv 3 H) ≠ 0
theorem regular_mass (hm : Model B H b u) (hh : B.Scene H T y (fun _ => 1) A C)
    (hd : pderiv 3 H ≠ 0) :
    (T.card:ℚ)-A*mixed B.a B.b b u b u ≤ (regular H T y).card := by
  have h₀ := hm.derivative_bound hh hd
  have hx := card_filter_add_card_filter_not (s:=T) (fun z => eval (y z) (pderiv 3 H) = 0)
  change _ + (regular H T y).card = _ at hx
  rw [←hx,Nat.cast_add]
  linarith only [h₀]
theorem regular_force (hm : Model B H b u) (hh : B.Scene H T y (fun _ => 1) A C)
    (hl : A*mixed B.a B.b b u a w < ((z:ℚ)+1)*(regular H T y).card)
    (hf : F ∈ B.frame E a w)
    (ho : ∀ x ∈ regular H T y,F ∈ thick (y x) j) (hz : z < j) :
    H ∣ F := by
  by_contra hn
  let v := fun x => if eval (y x) (pderiv 3 H) ≠ 0 then j else 0
  have hc (x) (hx : x ∈ T) : F ∈ Ideal.span {H} ⊔ thick (y x) (v x) := by
    apply Ideal.mem_sup_right
    unfold v
    split
    · rename_i he
      exact ho _ (mem_filter.mpr ⟨hx,he⟩)
    exact in_thick.mpr (fun _ h => by omega)
  have h₀ := hh.proper (fun h => hn (Ideal.mem_span_singleton.mp h)) hf (hm.cost a w) hc
  have he : (∑ x ∈ T,v x*1:ℕ) = j*(regular H T y).card := by
    simp only [v,mul_one,←sum_filter,sum_const,smul_eq_mul]
    exact mul_comm _ _
  rw [he,Nat.cast_mul] at h₀
  have hi : ((z:ℚ)+1)*(regular H T y).card ≤ j*(regular H T y).card := by
    exact_mod_cast Nat.mul_le_mul_right _ hz
  linarith only [hl,h₀,hi]
theorem mandatory (hm : Model B H b u) (hh : B.Scene H T y (fun _ => 1) A C)
    (hl : A*mixed B.a B.b b u a w < ((z:ℚ)+1)*(regular H T y).card)
    (hf : F ∈ B.frame E a w)
    (ho : ∀ x ∈ regular H T y,F ∈ thick (y x) j) :
    H^(j-z) ∣ F := by
  induction j generalizing F with
  | zero => simp
  | succ j ih =>
    by_cases hz : z < j+1
    · obtain ⟨G,rfl⟩ := regular_force hm hh hl hf ho hz
      rw [show j+1-z=j-z+1 by omega,pow_succ']
      apply mul_dvd_mul_left
      apply ih (factor_small hf hm.prime.ne_zero)
      intro x hx
      obtain ⟨hx₀,hx₁⟩ := mem_filter.mp hx
      have he := hh.orders x hx₀
      rw [thick_one,aeval_eq_eval] at he
      exact (Exact.regular he hx₁).divide (ho x hx)
    rw [Nat.sub_eq_zero_of_le (by omega : j+1 ≤ z),pow_zero]
    exact one_dvd _
end Aster71.Layers
end
end
/- AsterPrior71 -/
section
/-! Requirements on a product removed from every section.
Both the empty product and two prescribed primes are allowed. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E J : Type} [Field E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {V : Submodule E (MvPolynomial Coord E)}
  {b u i j m n a w q r t z : ℕ}
  {T S : Finset J} {y : J → Coord → E} {e : J → ℕ}
  {A C : ℚ}
def flat := scalarBox 6 1 (by decide) (by decide)
theorem flat_standard : flat.Standard := standard _ _
theorem cap_eq (h : B.Standard) (a w : ℕ) : B.frame E a w = flat.frame E a w := by
  ext F
  rw [B.mem_frame,flat.mem_frame,h.first,h.second,flat_standard.first,flat_standard.second]
theorem flat_mem : F ∈ flat.frame E a w ↔ F.totalDegree ≤ a ∧ idx F ≤ w := by
  rw [flat.mem_frame,flat_standard.first,flat_standard.second,←cap_equiv,←cap_equiv,one_weight,idx]
structure Prior (D : MvPolynomial Coord E) (T : Finset J) (y : J → Coord → E)
    (a w r t z : ℕ) : Prop where
  ne : D ≠ 0
  degree : r ≤ D.totalDegree
  index : t ≤ idx D
  divides : ∀ {j F},F ∈ flat.frame E a w → (∀ x ∈ T,F ∈ thick (y x) j) → D^(j-z) ∣ F
namespace Prior
theorem none (T : Finset J) (y : J → Coord → E) (a w z : ℕ) :
    Prior 1 T y a w 0 0 z :=
  ⟨one_ne_zero,by omega,by omega,fun _ _ => by simp⟩
theorem narrow (h : Prior D T y a w r t z) {a' w' r' t' z' : ℕ}
    (ha : a' ≤ a) (hw : w' ≤ w) (hr : r' ≤ r) (ht : t' ≤ t) (hz : z ≤ z') :
    Prior D T y a' w' r' t' z' := by
  refine ⟨h.ne,hr.trans h.degree,ht.trans h.index,fun {j F} hF he => ?_⟩
  exact (pow_dvd_pow _ (Nat.sub_le_sub_left hz j)).trans
    (h.divides (flat.frame_mono ha hw hF) he)
theorem two (h : Prior D T y a w r t z) {r' t' : ℕ}
    (h' : Prior G T y a w r' t' z) (hc : IsRelPrime D G) :
    Prior (D*G) T y a w (r+r') (t+t') z := by
  refine ⟨mul_ne_zero h.ne h'.ne,?_,?_,?_⟩
  · rw [totalDegree_mul_of_isDomain h.ne h'.ne]
    exact Nat.add_le_add h.degree h'.degree
  · rw [idx,weight_mul _ h.ne h'.ne]
    exact Nat.add_le_add h.index h'.index
  intro j F hF he
  rw [mul_pow]
  exact hc.pow.mul_dvd (h.divides hF he) (h'.divides hF he)
theorem of_model (hm : Model B H b u) (hh : B.Scene H S y (fun _ => 1) A C)
    (hd : pderiv 3 H ≠ 0) (hs : S ⊆ T)
    (hl : A*mixed B.a B.b b u a w <
      ((z:ℚ)+1)*((S.card:ℚ)-A*mixed B.a B.b b u b u)) :
    Prior H T y a w b u z := by
  have hb := hm.degree
  have hu := hm.index
  rw [hm.room.first,one_weight] at hb
  rw [hm.room.second] at hu
  refine ⟨hm.prime.ne_zero,hb.ge,hu.ge,fun {j F} hF ho => ?_⟩
  rw [←cap_eq hm.room.toStandard] at hF
  exact mandatory hm hh (hl.trans_le (mul_le_mul_of_nonneg_left
    (regular_mass hm hh hd) (by positivity))) hF (fun x hx => ho x (hs (mem_filter.mp hx).1))
end Prior
end Aster71.Layers
end
end
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
/- AsterPoleHigh71 -/
section
/-! Extra two-dimensional rate for a short regular scalar hypersurface
of derivative index six through ten. The rank bound only needs a
strict upper estimate for the leading coefficient. We take eleven
tenths of that coefficient to keep the ambient bound uniform. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:Rate}{W:Coord→ℕ}{l:ℕ}
variable{D:Ideal (MvPolynomial Coord E)}{G:Graph E}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 {i₀:Coord} [Infinite E]
open MvPolynomial
variable{b₀ w₀:ℕ}
/-- A surface rate is valid if the tangent test fits in the reserve assigned to it. -/
structure ReserveFresh(r:Rate) (d b s price extra steps:ℕ):Prop where
 upper:(r.c+1)*(r.surface+extra)≤price^2
 room:r.wt d+steps≤(r.x-18817)*(r.surface+extra)
 size:steps<2130706433
 positive:0<steps
 tangent:b*((37236*37236+2*37236)*s)≤ steps*83000
def freshRate(b s:ℕ):=if b≤10∧s≤18 then 87968 else if b≤11∧s≤20 then 87995 else if b≤12∧s≤22 then 88024 else if b≤13∧s≤24 then 88055 else if b≤14∧s≤26 then 88090 else if b≤15∧s≤28 then 88127 else if b≤18∧s≤34 then 88253 else if b≤25∧s≤48 then 88676 else if b≤28∧s≤54 then 88915 else if b≤29∧s≤56 then 89009 else if b≤30∧s≤58 then 89114 else if b≤31∧s≤60 then 89223 else if b≤32∧s≤62 then 89335 else if b≤33∧s≤64 then 89450 else if b≤34∧s≤66 then 89569 else if b≤35∧s≤68 then 89691 else if b≤36∧s≤70 then 89817 else if b≤37∧s≤72 then 89947 else if b≤38∧s≤74 then 90079 else 90215
theorem freshRate_floor(b s:ℕ):87968≤freshRate b s:=by
 unfold freshRate
 by_cases h:b≤10∧s≤18
 · rw[if_pos h]<;>decide
 rw[if_neg h]
 by_cases h:b≤11∧s≤20
 · rw[if_pos h]<;>decide
 rw[if_neg h]
 by_cases h:b≤12∧s≤22
 · rw[if_pos h]<;>decide
 rw[if_neg h]
 by_cases h:b≤13∧s≤24
 · rw[if_pos h]<;>decide
 rw[if_neg h]
 by_cases h:b≤14∧s≤26
 · rw[if_pos h]<;>decide
 rw[if_neg h]
 by_cases h:b≤15∧s≤28
 · rw[if_pos h]<;>decide
 rw[if_neg h]
 by_cases h:b≤18∧s≤34
 · rw[if_pos h]<;>decide
 rw[if_neg h]
 by_cases h:b≤25∧s≤48
 · rw[if_pos h]<;>decide
 rw[if_neg h]
 by_cases h:b≤28∧s≤54
 · rw[if_pos h]<;>decide
 rw[if_neg h]
 by_cases h:b≤29∧s≤56
 · rw[if_pos h]<;>decide
 rw[if_neg h]
 by_cases h:b≤30∧s≤58
 · rw[if_pos h]<;>decide
 rw[if_neg h]
 by_cases h:b≤31∧s≤60
 · rw[if_pos h]<;>decide
 rw[if_neg h]
 by_cases h:b≤32∧s≤62
 · rw[if_pos h]<;>decide
 rw[if_neg h]
 by_cases h:b≤33∧s≤64
 · rw[if_pos h]<;>decide
 rw[if_neg h]
 by_cases h:b≤34∧s≤66
 · rw[if_pos h]<;>decide
 rw[if_neg h]
 by_cases h:b≤35∧s≤68
 · rw[if_pos h]<;>decide
 rw[if_neg h]
 by_cases h:b≤36∧s≤70
 · rw[if_pos h]<;>decide
 rw[if_neg h]
 by_cases h:b≤37∧s≤72
 · rw[if_pos h]<;>decide
 rw[if_neg h]
 by_cases h:b≤38∧s≤74
 · rw[if_pos h]<;>decide
 rw[if_neg h]
 decide
theorem reserve_fresh_wide(hr:r.Valid b.d)(hb:b₀≤39)(hs:s≤76):
  ∃extra steps,ReserveFresh r b.d b₀ s (freshRate b₀ s) extra steps:=by
 have hc:=hr.bounds.2.2.2.2.1
 have hp:=hr.charges.2.2.1
 have hc_tight:=hr.tight
  -- Interpolate the zero surcharge and the reserved 21 million steps.
 unfold freshRate
 by_cases h:b₀≤10∧s≤18
 · rw[if_pos h]
   refine⟨178,3007072,?_,?_,by decide,by decide,?_⟩
   · rw[Nat.mul_add]
     omega
   · have h₁:=hr.charges.1
     rw[Nat.mul_comm r.surface] at h₁
     have h₂:=hr.fresh_cost
     rw[Nat.mul_add] at h₂ ⊢
     omega
   · exact(Nat.mul_le_mul h.1 (Nat.mul_le_mul_left _ h.2)).trans Dp
 rw[if_neg h]
 by_cases h:b₀≤11∧s≤20
 · rw[if_pos h]
   refine⟨218,3675310,?_,?_,by decide,by decide,?_⟩
   · rw[Nat.mul_add]
     omega
   · have h₁:=hr.charges.1
     rw[Nat.mul_comm r.surface] at h₁
     have h₂:=hr.fresh_cost
     rw[Nat.mul_add] at h₂ ⊢
     omega
   · exact(Nat.mul_le_mul h.1 (Nat.mul_le_mul_left _ h.2)).trans Dp
 rw[if_neg h]
 by_cases h:b₀≤12∧s≤22
 · rw[if_pos h]
   refine⟨261,4410372,?_,?_,by decide,by decide,?_⟩
   · rw[Nat.mul_add]
     omega
   · have h₁:=hr.charges.1
     rw[Nat.mul_comm r.surface] at h₁
     have h₂:=hr.fresh_cost
     rw[Nat.mul_add] at h₂ ⊢
     omega
   · exact(Nat.mul_le_mul h.1 (Nat.mul_le_mul_left _ h.2)).trans Dp
 rw[if_neg h]
 by_cases h:b₀≤13∧s≤24
 · rw[if_pos h]
   refine⟨308,5212258,?_,?_,by decide,by decide,?_⟩
   · rw[Nat.mul_add]
     omega
   · have h₁:=hr.charges.1
     rw[Nat.mul_comm r.surface] at h₁
     have h₂:=hr.fresh_cost
     rw[Nat.mul_add] at h₂ ⊢
     omega
   · exact(Nat.mul_le_mul h.1 (Nat.mul_le_mul_left _ h.2)).trans Dp
 rw[if_neg h]
 by_cases h:b₀≤14∧s≤26
 · rw[if_pos h]
   refine⟨360,6080968,?_,?_,by decide,by decide,?_⟩
   · rw[Nat.mul_add]
     omega
   · have h₁:=hr.charges.1
     rw[Nat.mul_comm r.surface] at h₁
     have h₂:=hr.fresh_cost
     rw[Nat.mul_add] at h₂ ⊢
     omega
   · exact(Nat.mul_le_mul h.1 (Nat.mul_le_mul_left _ h.2)).trans Dp
 rw[if_neg h]
 by_cases h:b₀≤15∧s≤28
 · rw[if_pos h]
   refine⟨415,7016501,?_,?_,by decide,by decide,?_⟩
   · rw[Nat.mul_add]
     omega
   · have h₁:=hr.charges.1
     rw[Nat.mul_comm r.surface] at h₁
     have h₂:=hr.fresh_cost
     rw[Nat.mul_add] at h₂ ⊢
     omega
   · exact(Nat.mul_le_mul h.1 (Nat.mul_le_mul_left _ h.2)).trans Dp
 rw[if_neg h]
 by_cases h:b₀≤18∧s≤34
 · rw[if_pos h]
   refine⟨604,10224044,?_,?_,by decide,by decide,?_⟩
   · rw[Nat.mul_add]
     omega
   · have h₁:=hr.charges.1
     rw[Nat.mul_comm r.surface] at h₁
     have h₂:=hr.fresh_cost
     rw[Nat.mul_add] at h₂ ⊢
     omega
   · exact(Nat.mul_le_mul h.1 (Nat.mul_le_mul_left _ h.2)).trans Dp
 rw[if_neg h]
 by_cases h:b₀≤25∧s≤48
 · rw[if_pos h]
   refine⟨1240,21000000,?_,hr.fresh_cost,by decide,by decide,?_⟩
   · rw[Nat.mul_add]
     omega
   · exact(Nat.mul_le_mul h.1 (Nat.mul_le_mul_left _ h.2)).trans Dp
 rw[if_neg h]
 by_cases h:b₀≤28∧s≤54
 · rw[if_pos h]
   refine⟨1601,25400000,?_,?_,by decide,by decide,?_⟩
   · rw[Nat.mul_add]
     omega
   · have h₁:=hr.fresh_cost
     have h₂:=hr.bounds.2.1
     rw[Nat.mul_add] at h₁ ⊢
     omega
   · exact(Nat.mul_le_mul h.1 (Nat.mul_le_mul_left _ h.2)).trans Dp
 rw[if_neg h]
 by_cases h:b₀≤29∧s≤56
 · rw[if_pos h]
   refine⟨1743,27130470,?_,?_,by decide,by decide,?_⟩
   · rw[Nat.mul_add]
     omega
   · have h₁:=hr.fresh_cost
     have h₂:=hr.bounds.2.1
     rw[Nat.mul_add] at h₁ ⊢
     omega
   · exact(Nat.mul_le_mul h.1 (Nat.mul_le_mul_left _ h.2)).trans Dp
 rw[if_neg h]
 by_cases h:b₀≤30∧s≤58
 · rw[if_pos h]
   refine⟨1902,29068360,?_,?_,by decide,by decide,?_⟩
   · rw[Nat.mul_add]
     omega
   · have h₁:=hr.fresh_cost
     have h₂:=hr.bounds.2.1
     rw[Nat.mul_add] at h₁ ⊢
     omega
   · exact(Nat.mul_le_mul h.1 (Nat.mul_le_mul_left _ h.2)).trans Dp
 rw[if_neg h]
 by_cases h:b₀≤31∧s≤60
 · rw[if_pos h]
   refine⟨2067,31073075,?_,?_,by decide,by decide,?_⟩
   · rw[Nat.mul_add]
     omega
   · have h₁:=hr.fresh_cost
     have h₂:=hr.bounds.2.1
     rw[Nat.mul_add] at h₁ ⊢
     omega
   · exact(Nat.mul_le_mul h.1 (Nat.mul_le_mul_left _ h.2)).trans Dp
 rw[if_neg h]
 by_cases h:b₀≤32∧s≤62
 · rw[if_pos h]
   refine⟨2237,33144613,?_,?_,by decide,by decide,?_⟩
   · rw[Nat.mul_add]
     omega
   · have h₁:=hr.fresh_cost
     have h₂:=hr.bounds.2.1
     rw[Nat.mul_add] at h₁ ⊢
     omega
   · exact(Nat.mul_le_mul h.1 (Nat.mul_le_mul_left _ h.2)).trans Dp
 rw[if_neg h]
 by_cases h:b₀≤33∧s≤64
 · rw[if_pos h]
   refine⟨2412,35282975,?_,?_,by decide,by decide,?_⟩
   · rw[Nat.mul_add]
     omega
   · have h₁:=hr.fresh_cost
     have h₂:=hr.bounds.2.1
     rw[Nat.mul_add] at h₁ ⊢
     omega
   · exact(Nat.mul_le_mul h.1 (Nat.mul_le_mul_left _ h.2)).trans Dp
 rw[if_neg h]
 by_cases h:b₀≤34∧s≤66
 · rw[if_pos h]
   refine⟨2593,37488161,?_,?_,by decide,by decide,?_⟩
   · rw[Nat.mul_add]
     omega
   · have h₁:=hr.fresh_cost
     have h₂:=hr.bounds.2.1
     rw[Nat.mul_add] at h₁ ⊢
     omega
   · exact(Nat.mul_le_mul h.1 (Nat.mul_le_mul_left _ h.2)).trans Dp
 rw[if_neg h]
 by_cases h:b₀≤35∧s≤68
 · rw[if_pos h]
   refine⟨2779,39760171,?_,?_,by decide,by decide,?_⟩
   · rw[Nat.mul_add]
     omega
   · have h₁:=hr.fresh_cost
     have h₂:=hr.bounds.2.1
     rw[Nat.mul_add] at h₁ ⊢
     omega
   · exact(Nat.mul_le_mul h.1 (Nat.mul_le_mul_left _ h.2)).trans Dp
 rw[if_neg h]
 by_cases h:b₀≤36∧s≤70
 · rw[if_pos h]
   refine⟨2971,42099004,?_,?_,by decide,by decide,?_⟩
   · rw[Nat.mul_add]
     omega
   · have h₁:=hr.fresh_cost
     have h₂:=hr.bounds.2.1
     rw[Nat.mul_add] at h₁ ⊢
     omega
   · exact(Nat.mul_le_mul h.1 (Nat.mul_le_mul_left _ h.2)).trans Dp
 rw[if_neg h]
 by_cases h:b₀≤37∧s≤72
 · rw[if_pos h]
   refine⟨3169,44504662,?_,?_,by decide,by decide,?_⟩
   · rw[Nat.mul_add]
     omega
   · have h₁:=hr.fresh_cost
     have h₂:=hr.bounds.2.1
     rw[Nat.mul_add] at h₁ ⊢
     omega
   · exact(Nat.mul_le_mul h.1 (Nat.mul_le_mul_left _ h.2)).trans Dp
 rw[if_neg h]
 by_cases h:b₀≤38∧s≤74
 · rw[if_pos h]
   refine⟨3371,46977143,?_,?_,by decide,by decide,?_⟩
   · rw[Nat.mul_add]
     omega
   · have h₁:=hr.fresh_cost
     have h₂:=hr.bounds.2.1
     rw[Nat.mul_add] at h₁ ⊢
     omega
   · exact(Nat.mul_le_mul h.1 (Nat.mul_le_mul_left _ h.2)).trans Dp
 rw[if_neg h]
 refine⟨3580,49516448,?_,?_,by decide,by decide,?_⟩
 · rw[Nat.mul_add]
   omega
 · have h₁:=hr.fresh_cost
   have h₂:=hr.bounds.2.1
   rw[Nat.mul_add] at h₁ ⊢
   omega
 · exact(Nat.mul_le_mul hb (Nat.mul_le_mul_left _ hs)).trans Dp
theorem reserve_fresh(hr:r.Valid b.d)(hb:b₀≤28)(hs:s≤54):
  ∃extra steps,ReserveFresh r b.d b₀ s (freshRate b₀ s) extra steps:=
 reserve_fresh_wide hr (hb.trans Dp) (hs.trans Dp)
variable{steps extra price:ℕ}
theorem ReserveFresh.money(h:ReserveFresh r b.d b₀ s price extra steps):
  ((r.c+1:ℚ)/l)*((↑(r.surface+extra:ℕ):ℚ)/l)≤(price:ℚ)^2/(l:ℚ)^2:=by
 rw[div_mul_div_comm,pow_two (l:ℚ)]
 apply div_le_div_of_nonneg_right _ (by positivity)
 exact_mod_cast h.upper
theorem Heavy.weakerFresh{c:ℚ}(h:Heavy B₀ D T j₀ s v₀ l c (r.surface+extra)):
  Heavy B₀ D T j₀ s v₀ l c r.surface:=by
 refine⟨h.prime,h.dim_eq,h.sites,h.scale,h.left,h.right,h.pos,h.curves,?_⟩
 intro h'
 apply h.excess
 exact cap_mono h' (fun _=>le_rfl) (mul_le_mul_of_nonneg_right
  (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (Nat.cast_le.mpr
   (Nat.le_add_right _ _)) (by positivity)) h.pos) (coeff_nonneg h.dim_eq.le))
theorem Heavy.poleFresh[CharP E 2130706433]
  (spec:ReserveFresh r b.d b₀ s price extra steps)
  (h:Heavy B₀ D T j₀ s v₀ l ((r.c+1:ℚ)/l) (r.surface+extra))
  (hr:r.Valid b.d)(hn:2*r.x≤n)
  (hJ:JetData f ι u d j₀ T 3 n)
  (hm:∀z∈T,(scalarMotion d R).Regular d (j₀ z))
  (hs:Speeds B₀ l s v₀)(h₁:(scalarMotion d R).Small B₀.S s)
  (h₂:(scalarMotion d R).Small B₀.T v₀)
  (hv:7≤v₀)(hs':v₀≤ s)
  (hR:R∈D)(hq:Prime R)(hdeg:R.totalDegree≤b₀)(hbnd:b₀≤39)
  (hsep:pderiv 3 R∉D)
  (hf:(scalarMotion d R).check d b ι u n r.x∉Ideal.span {R}):
  Invariant D T b ι u d j₀ n r B₀ l s v₀ R:=by
 let M₀:=scalarMotion d R
 let Q:=M₀.check d b ι u n r.x
 obtain⟨hb,hx,_,_,_,ht,_⟩:=hr.bounds
 have h':b.d≤r.x:=by omega
 have hfee:Tariff B₀ s v₀ Q (r.wt b.d):=
  ⟨h₁.check _ _ _ _ h' hn,h₂.check _ _ _ _ h' hn⟩
 have hw:18817<r.x:=by omega
 have he:=spec.room
 generalize hδ:(18817:ℕ)=δ₁ at hw he
 have hc:=Motion.controlled h₁ h₂ hm
 have hQ:Still (M₀.differential d) D steps Q:=h.still hfee
  (t:=r.x-δ₁) (by omega) he (hJ.check hm rfl b hδ hw.le hn)
  (fun z hz=>Tangent.thickened (hm z hz).velocity _) hc.deriv
 refine⟨h.weakerFresh,hJ,hR,hsep,hm,h₁,h₂,?_,hQ 0 spec.positive⟩
 have hzero:Tangent (M₀.differential d) (Ideal.span {R}):=
  Tangent.principal (by unfold M₀;rw[scalar_fixed];exact Ideal.zero_mem _)
 have hT:=hzero.inside ((Ideal.span_singleton_le_iff_mem _).mpr hR)
  (Ideal.mem_span_singleton_self R)
 by_cases hl:affineDegree D≤83000
 · refine Tangent.low h.prime h.dim_eq hq hR hsep (hT 100)
    (p:=2130706433) Dp (by omega) ?_
   intro F hF hF'
   have hh:F.totalDegree≤83000:=by exact_mod_cast hF'.trans hl
   have ht':Tariff B₀ s v₀ F 41500:=by
    constructor
    · rw[hs.first]
      exact(WeightCap.of_total hh).mono (by omega)
    rw[hs.second]
    exact(weight_ordinary (k:=3) (fun i=>by omega) _).mono (by omega)
   exact h.still ht' (t:=1) Dp (by omega)
    (fun z hz=>thick_one.mpr (h.sites z hz _ hF)) hc.samples hc.deriv
 apply Tangent.test h.prime h.dim_eq hq hf (hT steps) hQ (p:=2130706433) spec.size
 have hd:Q.totalDegree≤(37236*37236+2*37236)*s:=by
  have ht':=hfee.first
  rw[hs.first] at ht'
  have ha:=hr.bounds.2.2.1
  have hw':r.wt b.d≤37236*37236+2*37236:=
   (Nat.sub_le _ _).trans (Nat.add_le_add (Nat.mul_le_mul ha ha) (Nat.mul_le_mul_left _ ha))
  exact(total_of_cap ht').trans (Nat.mul_le_mul_right _ hw')
 have hq':(R.totalDegree:ℚ)*Q.totalDegree≤ steps*83000:=by
  exact_mod_cast (Nat.mul_le_mul hdeg hd).trans spec.tangent
 change (R.totalDegree:ℚ)*Q.totalDegree<_
 exact lt_of_le_of_lt hq' (mul_lt_mul_of_pos_left (lt_of_not_ge hl) (by exact_mod_cast spec.positive))
end Aster71
end
end
/- AsterPoleAmbient71 -/
section
/-! The shifted determinant does not vanish identically on a small
hypersurface carrying a large regular sample. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:Rate}{W:Coord→ℕ}{l:ℕ}
variable{D:Ideal (MvPolynomial Coord E)}{G:Graph E}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 {i₀:Coord} [Infinite E]
open MvPolynomial
variable{b₀ w₀:ℕ}
theorem JetData.ambientFreshWide
  (h:JetData f ι (ν Polynomial.X) d j₀ T 3 n)(hb:PhysicalBase k d ι n)
  (hr:r.Valid b.d)(ht₀:1<T.card)(ht:13700000000000*v₀^2*R.totalDegree<T.card)
  (hq:Prime R)(hR:ShortEq k R)
  (hv:∀z∈T,eval (j₀ z) R=0)
  (ha:∀z∈T,eval (j₀ z) (pderiv 3 R)≠0)
  (hW:(scalarMotion d R).Small Fin.val v₀)(hv₀:0<v₀):
  (scalarMotion d R).check d b ι (ν Polynomial.X) n r.x∉Ideal.span {R}:=by
 intro hc
 have hp:=Ideal.isPrime_span_singleton_of_prime hq
 have hd:dim (Ideal.span {R})=3:=by
  have hh:=natDegree_affineHilbertPolynomial_span_singleton_add_one hq.ne_zero hp.ne_top
  rw[Nat.card_eq_fintype_card,Fintype.card_fin] at hh
  exact Nat.succ.inj hh
 have hs (z:K) (hz:z∈T):j₀ z∈zeroLocus E (Ideal.span {R}):=by
  intro F hF
  rw[aeval_eq_eval]
  exact(Ideal.span_singleton_le_iff_mem (RingHom.ker (eval (j₀ z)))).mpr (hv z hz) hF
 have hm (z:K) (hz:z∈T):(scalarMotion d R).Regular d (j₀ z):=
  (h.aligned z hz).full_regular (hv z hz) (ha z hz)
 have ht':Tangent ((scalarMotion d R).differential d) (Ideal.span {R}):=
  Tangent.principal (by rw[scalar_fixed];exact Ideal.zero_mem _)
 have hn:=hb.length
 have hx:=hr.bounds.2.2.1
 obtain⟨F,inst,φ,he,⟨g⟩⟩:=h.assemble rfl hm hr (by omega) hp ht₀ hs ht'
  (by rw[scalar_rate,sub_self];exact Ideal.zero_mem _) hc
 letI:=((baseMap φ).comp (lifted E:k →+* E)).toAlgebra
 have hbase:∀c:k,baseMap φ (lifted E c)=algebraMap k F c:=fun _=>rfl
 have hseen:∀z∈T,Sees φ (scalarMotion d R) g.deriv (j₀ z):=by
  intro z _ A _ _ e
  exact point_le fun i=>e i (g.orbit.lower i)
 have hG:R∈RingHom.ker φ:=he ▸ Ideal.mem_span_singleton_self R
 have hd':dim (RingHom.ker φ)=3:=he ▸ hd
 have hg:=g.covered (lifted E) hbase h rfl hm hseen (by rwa[←he]) hx (by omega)
 let L:=(affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff
 have hl:0<L:=leadingCoeff_affineHilbertPolynomial_pos (RingHom.ker_isPrime φ).ne_top
 obtain⟨κ₀,hι⟩:=hb.inclusion
 have hu:=g.scalar_rank (m:=2) hbase hι hb.deriv h.fresh hb.char hr (by omega) hb.upper
  hW (fun i hi=>by omega) hv₀ hG hR (chart_three hG hR hq.ne_zero) hd'
  (e:=11*L/10) (by change L<11*L/10;linarith)
  (a:=7700000000*(v₀:ℚ)^2*L) (by
   push_cast
   norm_num
   linarith only[show 0<(v₀:ℚ)^2*L by positivity])
 have hu':=hg.mass (RingHom.ker_isPrime φ) hd' Dp
  (fun z hz=>⟨0,regular_three (by rw[←he];exact hs z hz) hG (ha z hz)⟩) hu
  (b:=13700000000000*(v₀:ℚ)^2*L) (by
   norm_num[Nat.factorial]
   linarith only[show 0<(v₀:ℚ)^2*L by positivity])
 rw[←he] at hu'
 have hh:=cap_points (by simp) hs hu'
 have he':(6:ℚ)*L=R.totalDegree:=by
  have hh':=affineDegree_span_singleton hq.ne_zero
  rw[he,affineDegree,show(affineHilbertPolynomial (RingHom.ker φ)).natDegree=3 from hd'] at hh'
  simpa[Nat.factorial,L] using hh'
 norm_num[Nat.factorial] at hh
 have hh':(T.card:ℚ)≤13700000000000*(v₀:ℚ)^2*R.totalDegree:=by
  rw[←he']
  convert hh using 1<;>ring
 exact(not_lt_of_ge hh') (by exact_mod_cast ht)
theorem JetData.ambientFresh
  (h:JetData f ι (ν Polynomial.X) d j₀ T 3 n)(hb:PhysicalBase k d ι n)
  (hr:r.Valid b.d)(ht:60000000000000000≤T.card∧(v₀≤7∨90000000000000000≤T.card))
  (hq:Prime R)(hdeg:R.totalDegree≤28)(hR:ShortEq k R)
  (hv:∀z∈T,eval (j₀ z) R=0)
  (ha:∀z∈T,eval (j₀ z) (pderiv 3 R)≠0)
  (hW:(scalarMotion d R).Small Fin.val v₀)(hv₀:0<v₀)
  (hmax:v₀≤15∨v₀≤17∧R.totalDegree≤21∨v₀≤19∧R.totalDegree≤15):
  (scalarMotion d R).check d b ι (ν Polynomial.X) n r.x∉Ideal.span {R}:=by
 refine h.ambientFreshWide hb hr (by have:=ht.1;omega) ?_ hq hR hv ha hW hv₀
 rcases ht with ⟨ht,hv₇|ht'⟩
 · rw[Nat.mul_assoc]
   exact(Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left hv₇ 2) hdeg)).trans_lt
    (lt_of_lt_of_le (by decide:13700000000000*(7^2*28)<60000000000000000) ht)
 have hbnd:v₀^2*R.totalDegree≤6300:=by
  rcases hmax with hmax|⟨hv,hb⟩|⟨hv,hb⟩
  · exact(Nat.mul_le_mul (Nat.pow_le_pow_left hmax 2) hdeg).trans Dp
  · exact(Nat.mul_le_mul (Nat.pow_le_pow_left hv 2) hb).trans Dp
  · exact(Nat.mul_le_mul (Nat.pow_le_pow_left hv 2) hb).trans Dp
 rw[Nat.mul_assoc]
 exact(Nat.mul_le_mul_left _ hbnd).trans_lt
  (lt_of_lt_of_le (by decide:13700000000000*6300<90000000000000000) ht')
end Aster71
end
end
/- AsterPoleSurface71 -/
section
/-! Regular samples on a sufficiently populated hypersurface enjoy the
smaller square rate without a second physical equation. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:Rate}{W:Coord→ℕ}{l:ℕ}
variable{D:Ideal (MvPolynomial Coord E)}{G:Graph E}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 {i₀:Coord} [Infinite E]
open MvPolynomial
variable{b₀ w₀:ℕ}
theorem JetData.pole_surfaceFresh[CharP E 2130706433]
  (h:JetData f ι (ν Polynomial.X) d j₀ T 3 n)(hb:PhysicalBase k d ι n)
  (hr:r.Valid b.d)(ht₀:1<T.card)(ht:13700000000000*v₀^2*b₀<T.card)
  (hq:Prime R)(hR:ShortEq k R)
  (hv:∀z∈T,eval (j₀ z) R=0)
  (ha:∀z∈T,eval (j₀ z) (pderiv 3 R)≠0)
  (hs:Speeds B₀ l s v₀)(hl:l≤49584)(h3:3∣l)
  (hdeg:Law R 3 b₀ w₀)(hi:3∈R.vars)(hmax:b₀≤39)
  (hb₀:2*(b₀-1)≤ s)(hw₀:2*(w₀-3)+1≤v₀)
  (hv₀:7≤v₀)(hs':v₀≤ s)(hmax':s≤76):
  RateCap (B₀.chart E) (Ideal.span {R}) T j₀ (fun _=>1) 2 ((freshRate b₀ s:ℚ)^2/(l:ℚ)^2):=by
 obtain⟨κ₀,hι⟩:=hb.inclusion
 have ht':=(Nat.mul_le_mul_left (13700000000000*v₀^2) hdeg.ordinary).trans_lt ht
 have hf:=h.ambientFreshWide hb hr ht₀ ht' hq hR hv ha (hdeg.second (d:=d) hw₀) hs.index
 have h₁:(scalarMotion d R).Small B₀.S s:=
  by rw[hs.first];exact hdeg.first hs.ordinary hb₀
 have h₂:(scalarMotion d R).Small B₀.T v₀:=
  by rw[hs.second];exact hdeg.second hw₀
 have hn:=hb.length
 have hc:=hr.bounds.2.2.2.1
 have hx:=hr.bounds.2.2.1
 have ht':=hr.bounds.2.2.2.2.2.2.2.2.2.1
 have hcurve:=h.curve hdeg hi (p:=2130706433) (by omega) hs hb₀ hw₀ hr (by omega) (by omega)
 obtain⟨extra,steps,spec⟩:=reserve_fresh_wide hr hmax hmax'
 refine RateCap.mono ?_ spec.money
 intro D hD hp hd
 rw[←load_incident]
 let U:=incident D T j₀
 have hu:U⊆T:=incident_sub
 have hsites (z:K) (hz:z∈U):j₀ z∈zeroLocus E D:=(mem_incident.mp hz).2
 have hreg (z:K) (hz:z∈U):(scalarMotion d R).Regular d (j₀ z):=
  (h.aligned z (hu hz)).full_regular (hv z (hu hz)) (ha z (hu hz))
 by_contra hh
 have hH:Heavy B₀ D U j₀ s v₀ l ((r.c+1:ℚ)/l) (r.surface+extra):=
  ⟨hp,hd,hsites,hs.pos,hs.horizontal,hs.vertical,by positivity,
   (hcurve.restrict hD).sub hu,hh⟩
 have hD':=hD (Ideal.mem_span_singleton_self R)
 have hsep:pderiv 3 R∉D:=by
  intro h'
  have he:U.card=0:=card_eq_zero.mpr (eq_empty_of_forall_notMem
   (fun z hz=>ha z (hu hz) (by rw[←aeval_eq_eval];exact hsites z hz _ h')))
  exact hh (load_unit hd (by rw[he,Nat.cast_zero];positivity))
 have hI:=hH.poleFresh spec hr (by omega) (h.sub hu (le_refl 3)) hreg hs h₁ h₂ hv₀ hs'
  hD' hq hdeg.ordinary hmax hsep hf
 exact hI.closed hι hb.deriv hb.char hr (by omega) hb.upper hs.index hl h3 hs.second
  (fun i=>by rw[hs.first,mul_one];exact(Nat.mul_le_mul_left _ hs').trans hs.horizontal)
  hs.vertical hR (chart_two hD' hR hq hf hI.singular (Or.inr rfl))
end Aster71
end
end
/- AsterBandRate71 -/
section
/-! The three scalar surface bounds with a common
scale. All are used with the same curve estimate. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:Rate}{W:Coord→ℕ}{l:ℕ}
variable{D:Ideal (MvPolynomial Coord E)}{G:Graph E}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 {i₀:Coord} [Infinite E]
namespace Census
open MvPolynomial
variable{b₀ u₀:ℕ}{w₀:K→ℕ}{a₀:ℚ}
 [CharP E 2130706433]
namespace Band
variable(h:Band B₀ R b₀ u₀ s v₀ l)
include h
theorem poleFresh(hr:r.Valid b.d)
  (hp:PhysicalBase k d ι n)
  (hj:JetData f ι (ν Polynomial.X) d j₀ T 3 n)
  (ht₀:1<T.card)(ht:13700000000000*v₀^2*b₀<T.card)(hR:ShortEq k R)
  (hv:∀z∈T,eval (j₀ z) R=0)
  (ha:∀z∈T,eval (j₀ z) (pderiv 3 R)≠0)
  (hb:b₀≤39)(hv₀:7≤v₀)(hs:v₀≤ s)(hs':s≤76):
  RateCap (B₀.chart E) (Ideal.span {R}) T j₀ (fun _=>1) 2 ((freshRate b₀ s:ℚ)^2/(l:ℚ)^2):=by
 exact hj.pole_surfaceFresh hp hr ht₀ ht h.prime hR hv ha h.speed
  h.scale h.multiple h.law h.active hb h.deg h.indexSpeed hv₀ hs hs'
end Band
end Census
end Aster71
end
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
section
set_option autoImplicit false
set_option linter.unusedSectionVars false
/- AsterExtract71 -/
section
/-! An exact filtration by successive powers of one factor.
Multiplication identifies each kernel with the next residual space. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E J:Type} [Field E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{V:Submodule E (MvPolynomial Coord E)}
 {b u i j m n a w q r t z:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {A C:ℚ}
def extract(F:MvPolynomial Coord E)(V:Submodule E (MvPolynomial Coord E)):=
 V.comap (LinearMap.mul E _ F)
theorem mem_extract:G∈extract F V↔F*G∈V:=Iff.rfl
theorem extract_mul(F G:MvPolynomial Coord E)(V:Submodule E (MvPolynomial Coord E)):
  extract G (extract F V)=extract (F*G) V:=by
 ext H
 rw[mem_extract,mem_extract,mem_extract,mul_assoc]
theorem extract_le(hF:F≠0)(hV:V≤flat.frame E a w):
  extract F V≤flat.frame E a w:=
 fun _ h=>factor_small (hV (mem_extract.mp h)) hF
theorem extract_eq(hF:F≠0)(hV:∀p∈V,F∣p):
  finrank E (extract F V)=finrank E V:=by
 have hh:(extract F V).map (LinearMap.mul E _ F)=V:=by
  ext p
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact hq
  intro hp
  obtain⟨q,rfl⟩:=hV _ hp
  exact⟨q,hp,rfl⟩
 have he:=(Submodule.equivMapOfInjective (LinearMap.mul E _ F)
  (fun _ _ he=>mul_left_cancel₀ hF he) (extract F V)).finrank_eq
 rwa[hh] at he
theorem extract_step[FiniteDimensional E V](hH:H≠0):
  Box.imageDim (Ideal.span {H}) V+finrank E (extract H V)=finrank E V:=by
 have hh:V⊓LinearMap.ker (Ideal.Quotient.mkₐ E (Ideal.span {H})).toLinearMap =
   (extract H V).map (LinearMap.mul E _ H):=by
  ext p
  rw[Submodule.mem_inf,LinearMap.mem_ker]
  change p∈V∧Ideal.Quotient.mk _ p=0↔_
  rw[Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]
  constructor
  · rintro ⟨hp,q,rfl⟩
    exact⟨q,hp,rfl⟩
  rintro ⟨q,hq,rfl⟩
  exact⟨hq,q,rfl⟩
 have hs:=filtered_rank (Ideal.Quotient.mkₐ E (Ideal.span {H})).toLinearMap V
 rw[hh,(Submodule.equivMapOfInjective (LinearMap.mul E _ H)
  (fun _ _ he=>mul_left_cancel₀ hH he) _).finrank_eq.symm] at hs
 exact hs
theorem extract_sum(hV:V≤flat.frame E a w)(hH:H≠0)(hF:F≠0)
  (hdiv:∀p∈V,F∣p)(j:ℕ):
  (∑i∈range j,Box.imageDim (Ideal.span {H}) (extract (F*H^i) V)) +
   finrank E (extract (F*H^j) V)=finrank E V:=by
 induction j with
 | zero=>rw[range_zero,sum_empty,zero_add,pow_zero,mul_one,extract_eq hF hdiv]
 | succ j ih=>
  have _:=Submodule.finiteDimensional_of_le
   (extract_le (mul_ne_zero hF (pow_ne_zero j hH)) hV)
  rw[sum_range_succ,add_assoc,pow_succ,←mul_assoc,←extract_mul (F*H^j) H,extract_step hH]
  exact ih
end Aster71.Layers
end
end
/- AsterEnvelope71 -/
section
/-! The residual box after removing the prescribed powers
and the tested factor. Empty boxes have zero rank. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E J:Type} [Field E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{V:Submodule E (MvPolynomial Coord E)}
 {b u i j m n a w q r t z:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {A C:ℚ}
def debit(a w c d:ℕ):=
 if c≤a∧d≤w then flat.count (a-c) (w-d) else 0
theorem idx_pow(h:F≠0)(n:ℕ):idx (F^n)=n*idx F:=by
 induction n with
 | zero=>
  rw[pow_zero,zero_mul]
  exact Nat.eq_zero_of_le_zero (cap_equiv.mpr WeightCap.one)
 | succ n ih=>
  rw[pow_succ,Nat.succ_mul,idx,weight_mul _ (pow_ne_zero _ h) h]
  exact congrArg (· + idx F) ih
structure Envelope(V:Submodule E (MvPolynomial Coord E))
  (a w c d:ℕ):Prop where
 frame:V≤flat.frame E (a-c) (w-d)
 fit:V≠ ⊥ → c≤a∧d≤w
namespace Envelope
theorem rank(h:Envelope V a w r t):finrank E V≤debit a w r t:=by
 unfold debit
 split
 · exact(Submodule.finrank_mono h.frame).trans_eq (flat.frame_rank _ _ _)
 rename_i he
 have hh:V= ⊥ := Classical.byContradiction (fun hn=>he (h.fit hn))
 rw[hh,finrank_bot]
theorem of_extraction(hV:V≤flat.frame E a w)(hF:F≠0)
  (hr:r≤F.totalDegree)(ht:t≤ idx F):
  Envelope (extract F V) a w r t:=by
 have h₀ {G:MvPolynomial Coord E} (hg:G∈extract F V) (hG:G≠0):
   r≤a∧t≤w∧G∈flat.frame E (a-r) (w-t):=by
  have hh:=flat_mem.mp (hV (mem_extract.mp hg))
  rw[totalDegree_mul_of_isDomain hF hG,idx,weight_mul _ hF hG] at hh
  rw[flat_mem]
  unfold idx at *
  omega
 refine⟨fun G hg=> ?_,fun hn=> ?_⟩
 · by_cases hG:G=0
   · rw[hG];exact Submodule.zero_mem _
   exact(h₀ hg hG).2.2
 by_contra h
 apply hn
 apply eq_bot_iff.mpr
 intro G hg
 apply(Submodule.mem_bot _).mpr
 by_contra hG
 exact h ⟨(h₀ hg hG).1,(h₀ hg hG).2.1⟩
end Envelope
def residual(D H:MvPolynomial Coord E)(V:Submodule E (MvPolynomial Coord E))
  (j z i:ℕ):=extract (D^(j-z)*H^i) V
theorem envelope(hV:V≤flat.frame E a w)
  (hp:Prior D T y a w r t z)(h:TypeCap H b u)(j i:ℕ):
  Envelope (residual D H V j z i) a w ((j-z)*r+i*b) ((j-z)*t+i*u):=by
 have hd:=pow_ne_zero (j-z) hp.ne
 have hh:=pow_ne_zero i h.prime.ne_zero
 refine Envelope.of_extraction hV (mul_ne_zero hd hh) ?_ ?_
 · rw[totalDegree_mul_of_isDomain hd hh,pow_degree hp.ne,pow_degree h.prime.ne_zero,h.degree]
   exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hp.degree) _
 change _≤weightedTotalDegree Fin.val (D^(j-z)*H^i)
 rw[weight_mul _ hd hh,←idx,←idx,idx_pow hp.ne,idx_pow h.prime.ne_zero,h.index]
 exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hp.index) _
end Aster71.Layers
end
end
/- AsterLayerStage71 -/
section
/-! A physical layer has high ambient contact at the initial
points. Passing to a complementary factor preserves this contact before
we remove its own powers. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E J:Type} [Field E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{V:Submodule E (MvPolynomial Coord E)}
 {b u i j m n a w q r t z:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {A C:ℚ}
structure Stage(T:Finset J) (y:J→ Coord→E) (a w j:ℕ)
  (V:Submodule E (MvPolynomial Coord E)):Prop where
 cap:V≤flat.frame E a w
 contact:∀F∈V,∀x∈T,F∈thick (y x) j
def roomAt(a w b u r t z j:ℕ):=debit a w ((j-z)*r+j*b) ((j-z)*t+j*u)
def partAt(H D:MvPolynomial Coord E)(V:Submodule E (MvPolynomial Coord E))
  (j z i:ℕ):=Box.imageDim (Ideal.span {H}) (residual D H V j z i)
/-- The smallest degree in a window controls the number of factors
    that can be removed, including the prior powers already extracted. -/
def depthBound(a r z L:ℕ):=(a+z*r)/(L+r)+1
namespace Stage
variable(h:Stage T y a w j V)(hp:Prior D T y a w r t z)
 (hH:TypeCap H b u)
include h
theorem small(h₀:j>a)(ht:T.Nonempty):V= ⊥ := by
 apply eq_bot_iff.mpr
 intro F hF
 apply(Submodule.mem_bot _).mpr
 by_contra hn
 obtain⟨x,hx⟩:=ht
 obtain⟨n,he⟩:=Exact.of_ne (y x) hn
 exact h₀.not_ge (((he.order.mp (h.contact _ hF _ hx)).trans he.upper).trans
  (flat_mem.mp (h.cap hF)).1)
include hp hH
theorem rank:
  finrank E V≤roomAt a w b u r t z j + ∑i∈range j,partAt H D V j z i:=by
 have he:=extract_sum h.cap hH.prime.ne_zero (pow_ne_zero (j-z) hp.ne)
  (fun F hF=>hp.divides (h.cap hF) (h.contact F hF)) j
 rw[←he,add_comm]
 exact Nat.add_le_add_right (envelope h.cap hp hH j j).rank _
theorem rank_trim{L:ℕ}(hl:0<L)(hb:L≤b):
  finrank E V≤roomAt a w b u r t z j +
   ∑i∈range (min j (depthBound a r z L)),partAt H D V j z i:=by
 let R:=depthBound a r z L
 by_cases hj:j≤R
 · rw[min_eq_left hj]
   exact h.rank hp hH
 have hs:a+z*r<R*(L+r):=by
  rw[show R=(a+z*r)/(L+r)+1 from rfl]
  exact(Nat.div_lt_iff_lt_mul (show 0<L+r by omega)).mp (by omega)
 have hj':R≤j:=by omega
 have h₁:=Nat.mul_le_mul_right r (show R≤j-z+z by omega)
 rw[Nat.add_mul] at h₁
 rw[Nat.mul_add] at hs
 have h₂:=Nat.mul_le_mul_left R hb
 have hbad:¬ ((j-z)*r+R*b≤a∧(j-z)*t+R*u≤w):=by omega
 have hzero:=(envelope h.cap hp hH j R).rank
 rw[debit,if_neg hbad] at hzero
 have he:=extract_sum h.cap hH.prime.ne_zero (pow_ne_zero (j-z) hp.ne)
  (fun F hF=>hp.divides (h.cap hF) (h.contact F hF)) R
 rw[min_eq_right hj',←he,add_comm]
 exact Nat.add_le_add_right (hzero.trans (Nat.zero_le _)) _
theorem forced(hc:IsRelPrime D H)(hf:∀p∈V,H^j∣p):
  finrank E V≤roomAt a w b u r t z j:=by
 have he:∀p∈V,D^(j-z)*H^j∣p:=
  fun p hp'=>hc.pow.mul_dvd (hp.divides (h.cap hp') (h.contact p hp')) (hf p hp')
 rw[←extract_eq (mul_ne_zero (pow_ne_zero (j-z) hp.ne)
  (pow_ne_zero j hH.prime.ne_zero)) he]
 exact(envelope h.cap hp hH j j).rank
omit hH hp in
theorem residual_contact(hS:S⊆T)
  (hd:∀x∈S,eval (y x) D≠0)
  (he:∀x∈S,Exact (y x) H (e x))
  (hF:F∈residual D H V j z i) (x)(hx:x∈S):
  F∈thick (y x) (j-i*e x):=by
 have hr:=((Exact.absent (hd x hx)).pow (j-z)).mul ((he _ hx).pow i)
 rw[mul_zero,zero_add] at hr
 exact hr.divide (h.contact _ (mem_extract.mp hF) _ (hS hx))
end Stage
end Aster71.Layers
end
end
/- AsterLayerCost71 -/
section
/-! Normalize the leading and mixed coefficients by the tile
scale. A factor of 720 clears the numerical denominators. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E J:Type} [Field E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{V:Submodule E (MvPolynomial Coord E)}
 {b u i j m n a w q r t z:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {A C:ℚ}
variable{l:ℕ}
def strength(B:Box Coord)(l b u:ℕ):ℚ:=
 720*volume B.a B.b b u/(l:ℚ)^3
def charge(B:Box Coord)(l b u a w:ℕ):ℚ:=
 720*mixed B.a B.b b u a w/(l:ℚ)^2
theorem charge_add(B:Box Coord)(l b u a w r t:ℕ):
  charge B l b u (a+r) (w+t)=charge B l b u a w+charge B l b u r t:=by
 unfold charge mixed
 push_cast
 ring
theorem charge_mul(B:Box Coord)(l b u i a w:ℕ):
  charge B l b u (i*a) (i*w)=i*charge B l b u a w:=by
 unfold charge mixed
 push_cast
 ring
theorem charge_nonneg(hB:Room B)(l b u a w:ℕ):0≤charge B l b u a w:=by
 have hh:(B.b:ℚ)≤B.a:=by exact_mod_cast hB.flat.le
 unfold charge mixed
 apply div_nonneg _ (sq_nonneg _)
 apply mul_nonneg (by norm_num)
 apply div_nonneg _ (by norm_num)
 apply mul_nonneg _ (by positivity)
 have h₁:=mul_le_mul_of_nonneg_left hh (show 0≤(u:ℚ)*w by positivity)
 linarith only[h₁,(show 0≤(u:ℚ)*w*B.b by positivity),
  (show 0≤(u:ℚ)*a*B.b by positivity),(show 0≤(w:ℚ)*b*B.b by positivity)]
theorem charge_mono(hB:Room B)(l b u:ℕ)(ha:a≤r)(hw:w≤t):
  charge B l b u a w≤charge B l b u r t:=by
 have he:=charge_add B l b u a w (r-a) (t-w)
 rw[Nat.add_sub_of_le ha,Nat.add_sub_of_le hw] at he
 exact(le_add_of_nonneg_right (charge_nonneg hB _ _ _ _ _)).trans_eq he.symm
theorem charge_balance(hB:Room B)(l:ℕ)
  (ha:(j-z)*r+i*b≤a)(hw:(j-z)*t+i*u≤w):
  charge B l b u (a-((j-z)*r+i*b)+3) (w-((j-z)*t+i*u)+3) ≤
   charge B l b u (a+3) (w+3)+z*charge B l b u r t -
   i*charge B l b u b u-j*charge B l b u r t:=by
 have hh:=charge_add B l b u ((j-z)*r+i*b) ((j-z)*t+i*u)
  (a-((j-z)*r+i*b)+3) (w-((j-z)*t+i*u)+3)
 rw[←add_assoc,←add_assoc,Nat.add_sub_of_le ha,Nat.add_sub_of_le hw,
  charge_add B l b u ((j-z)*r),charge_mul,charge_mul] at hh
 have hz:(j:ℚ)≤((j-z:ℕ):ℚ)+z:=by exact_mod_cast (show j≤j-z+z by omega)
 linarith only[hh,mul_le_mul_of_nonneg_right hz (charge_nonneg hB l b u r t)]
theorem renormalize(hl:0<l)(B:Box Coord)(b u a w:ℕ)(f:ℚ):
  2*(f/(l:ℚ)^2)*(mixed B.a B.b b u a w/2)=(f/720)*charge B l b u a w:=by
 unfold charge
 ring
end Aster71.Layers
end
end
/- AsterGauge71 -/
section
/-! A scalar chart with rational slope s/20. Only the tile scale depends on the denominator. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E J:Type} [Field E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{V:Submodule E (MvPolynomial Coord E)}
 {b u i j m n a w q r t z:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {A C:ℚ}
variable{s:ℚ}{l:ℕ}
def vRate(u:ℕ):=2*u-5
def sRate(b u:ℕ):=max (33*vRate u/20) (2*(b-1))
def originRate(b u:ℕ):=max (33*vRate u) (40*(b-1))
def costH(b u:ℕ)(s:ℚ):ℚ:=
 let v:ℚ:=vRate u
 ((6*b-11*u)*20*v+18*u*s)*v^2
def costM(b u:ℕ)(s:ℚ)(a w:ℕ):ℚ:=
 let v:ℚ:=vRate u
 v*(20*v*(6*u*a+6*w*b-11*u*w)+12*u*w*s)
structure Gauge(B:Box Coord) (b u l:ℕ) (s:ℚ):Prop extends Room B where
 speed:Speeds B l (sRate b u) (vRate u)
 scale:l≤49584
 multiple:3∣l
 hor:(B.a:ℚ)*20=l*s
 vert:B.b=l*vRate u
 low:3≤u
 high:b≤251
namespace Gauge
variable(h:Gauge B b u l s)
include h
theorem band(hH:TypeCap H b u)(hi:3∈H.vars):
  Band B H b u (sRate b u) (vRate u) l:=
 ⟨hH.model h.toRoom,hi,h.high,h.speed,h.scale,h.multiple,le_max_right ..,
  by have:=h.low;unfold vRate;omega⟩
theorem volume_eq:strength B l b u=costH b u s:=by
 have hl:0<(l:ℚ):=Nat.cast_pos.mpr h.speed.pos
 have he:(B.a:ℚ)=l*s/20:=by linarith only[h.hor]
 unfold strength Census.volume costH
 rw[he,h.vert,Nat.cast_mul]
 field_simp
 ring
theorem mixed_eq(a w:ℕ):charge B l b u a w=costM b u s a w:=by
 have hl:0<(l:ℚ):=Nat.cast_pos.mpr h.speed.pos
 have he:(B.a:ℚ)=l*s/20:=by linarith only[h.hor]
 unfold charge mixed costM
 rw[he,h.vert,Nat.cast_mul]
 field_simp
 ring
end Gauge
theorem gauge{j:ℕ}(hu:3≤u)(hb:b≤251)
  (hv:33*(vRate u:ℚ)≤ s)(hs:40*((b-1:ℕ):ℚ)≤ s)
  (hl:1≤l)(hl':l≤251)(he:l*s=j):
  ∃B:Box Coord,∃l,Gauge B b u l s:=by
 have h₁:33*(l*vRate u)≤j:=by
  have hh:=mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg l)
  exact_mod_cast (show 33*((l:ℚ)*vRate u)≤(j:ℚ) by linarith only[hh,he])
 have h₂:40*(l*(b-1))≤j:=by
  have hh:=mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg l)
  exact_mod_cast (show 40*((l:ℚ)*((b-1:ℕ):ℚ))≤(j:ℚ) by linarith only[hh,he])
 have hv':0<vRate u:=by unfold vRate;omega
 have hp:0<l*vRate u:=by positivity
 have hm:120*l*vRate u<6*j:=by rw[mul_assoc];omega
 have hn:6*(20*l*vRate u)=120*l*vRate u:=by ring
 have hd:6*(20*l*vRate u)≤6*j:=hn.le.trans hm.le
 have hq:120*l*sRate b u≤6*j:=by
  unfold sRate
  rw[mul_max_of_nonneg _ _ (show 0≤120*l by omega)]
  refine max_le ?_ ?_
  · have h₃:20*(33*vRate u/20)≤33*vRate u:=by omega
    have h₄:=Nat.mul_le_mul_left l h₃
    rw[show 120*l*(33*vRate u/20)=6*(l*(20*(33*vRate u/20))) by ring]
    rw[show l*(33*vRate u)=33*(l*vRate u) by ring] at h₄
    omega
  rw[show 120*l*(2*(b-1))=240*(l*(b-1)) by ring]
  omega
 have h₀:=standard (show 0<20*l*vRate u by positivity) hd
 refine⟨scalarBox _ _ (by positivity) hd,120*l,
  ⟨h₀,hn.trans_lt hm,dvd_mul_right ..⟩,
  ⟨h₀.first,h₀.second,by positivity,by unfold sRate;clear * - hv'; omega,hv',hq,hn.ge⟩,
  by omega,by omega,?_,hn,hu,hb⟩
 change ((6*j:ℕ):ℚ)*20=((120*l:ℕ):ℚ)*s
 push_cast
 linarith only[he]
end Aster71.Layers
end
end
/- AsterLayerScale71 -/
section
/-! Rescaling the moving-part inequality and the error estimate.
No rounding is needed in the algebraic part of the proof. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E J:Type} [Field E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{V:Submodule E (MvPolynomial Coord E)}
 {b u i j m n a w q r t z:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {A C:ℚ}
variable{f h M g l τ X₀ S₀ Y₀ ε κ:ℚ}
def cube(x:ℚ):=(max 0 x)^3
theorem cube_pos(x:ℚ):0≤cube x:=pow_nonneg (le_max_left ..) _
theorem cube_mono{x y:ℚ}(h:x≤y):cube x≤cube y:=
 pow_le_pow_left₀ (le_max_left ..) (max_le_max le_rfl h) _
theorem cube_smul(hc:0≤C)(x:ℚ):cube (C*x)=C^3*cube x:=by
 unfold cube
 rw[←mul_pow,mul_max_of_nonneg _ _ hc,mul_zero]
theorem cube_bound(hl:0<l)(hf:0<f)
  (hh:27*(h/6)^2*g*(2*(f/l^2))^3≤(max 0 ((f/720)*M+(f/720)*ε-S₀))^3):
  6*720*(720*h/l^3)^2*g≤cube (M+ε-(720/f)*S₀):=by
 apply le_of_mul_le_mul_left _ (show 0<(f/720)^3 by positivity)
 rw[←cube_smul (by positivity)]
 rw[show f/720*(M+ε-720/f*S₀)=f/720*M+f/720*ε-S₀ by field_simp<;>ring]
 apply le_trans _ hh
 exact le_of_eq (by field_simp<;>ring)
theorem cube_error(hl:0<l)(hf:0<f)
  (hτ:0≤τ)(hy:0≤Y₀)
  (hs:S₀≤(f/720)*M)
  (hε:117673*Y₀*τ*M≤ε^2*f):
  2*(117673/l*(τ/l))*(Y₀*l^2/(2*720))*S₀≤((f/720)*ε)^2:=by
 calc
  _≤2*(117673/l*(τ/l))*(Y₀*l^2/(2*720))*((f/720)*M):=
   mul_le_mul_of_nonneg_left hs (by positivity)
  _=f/720^2*(117673*Y₀*τ*M):=by field_simp<;>ring
  _≤f/720^2*(ε^2*f):=mul_le_mul_of_nonneg_left hε (by positivity)
  _=_:=by ring
theorem charge_le{l:ℕ}(hl:0<l)
  (hy:charge B l b u a w≤Y₀):
  mixed B.a B.b b u a w/2≤Y₀*(l:ℚ)^2/(2*720):=by
 unfold charge at hy
 have hh:=(div_le_iff₀ (by positivity:0<(l:ℚ)^2)).mp hy
 linarith only[hh]
end Aster71.Layers
end
end
/- AsterLayerBudget71 -/
section
/-! The multiplicity budget and the maximum error allowed for
the moving part, uniform over all residual layers. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E J:Type} [Field E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{V:Submodule E (MvPolynomial Coord E)}
 {b u i j m n a w q r t z:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {A C:ℚ}
variable{l:ℕ}{f τ Y₀ ε κ:ℚ}
structure Tested(B:Box Coord) (H:MvPolynomial Coord E) (b u l:ℕ)
  (T:Finset J)(y:J→ Coord→E)(e:J→ℕ)(f κ:ℚ):Prop where
 model:Model B H b u
 chart:Accessible (Ideal.span {H})
 sep:pderiv 3 H≠0
 scale:0<l
 price:0<f
 scene:B.Scene H T y e (f/(l:ℚ)^2) (117673/(l:ℚ))
 orders:∀x∈T,Exact (y x) H (e x)
 positive:∀x∈T,0<e x
 top:charge B l b u b u≤κ
structure Margin(B:Box Coord) (b u l a w:ℕ) (N:ℕ) (f κ ε:ℚ):Prop where
 pos:0<ε
 window:∃τ:ℚ,0≤τ∧((a+3:ℕ):ℚ)≤(τ/l)*B.a∧((w+3:ℕ):ℚ)≤(τ/l)*B.b ∧
  117673*charge B l b u (a+3) (w+3)*τ*min ((720/f)*N+κ/2) (2*((720/f)*N)+κ/6)≤ε^2*f
namespace Tested
variable(h:Tested B H b u l T y e f κ)
include h
theorem singular:((∑x∈T,(e x-1)*e x:ℕ):ℚ)≤(f/720)*κ:=by
 have hf:=B.mem_frame.mp h.model.frame
 have hf':pderiv 3 H∈B.frame E b u:=B.mem_frame.mpr
  ⟨(hf.1.pd 3).mono (Nat.sub_le ..),(hf.2.pd 3).mono (Nat.sub_le ..)⟩
 have hh:=h.scene.proper (v:=fun x=>e x-1) (partial_out h.sep) hf' (h.model.cost b u)
  (fun x hx=>Ideal.mem_sup_right (Box.diff_thick 3 (h.scene.orders x hx)))
 rw[renormalize h.scale] at hh
 exact hh.trans (mul_le_mul_of_nonneg_left h.top (div_nonneg h.price.le (by norm_num)))
theorem total:((∑x∈T,e x:ℕ):ℚ)≤T.card+(f/720)*κ/2:=by
 linarith only[Box.sum_extra e T,h.singular]
theorem total_min:((∑x∈T,e x:ℕ):ℚ)≤(f/720) *
  min ((720/f)*T.card+κ/2) (2*((720/f)*T.card)+κ/6):=by
 have hf:=h.price
 have one:f/720*(720/f)=1:=by field_simp
 have hi (n:ℕ):6*n≤(n-1)*n+12:=by
  by_cases he:n≤3
  · interval_cases n<;>decide
  have hn:(n-1)*n+n=n*n:=by
   rw[←Nat.succ_mul,show Nat.succ (n-1)=n by omega]
  nlinarith
 have hn:=Finset.sum_le_sum (s:=T) (fun x _=>hi (e x))
 rw[←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul] at hn
 have hr:6*((∑x∈T,e x:ℕ):ℚ) ≤
   ((∑x∈T,(e x-1)*e x:ℕ):ℚ)+T.card*12:=by exact_mod_cast hn
 rw[mul_min_of_nonneg _ _ (show 0≤f/720 by positivity)]
 refine le_min ?_ ?_
 · rw[mul_add,←mul_assoc,one,one_mul]
   linarith only[h.total]
 rw[mul_add,mul_left_comm (f/720) 2,←mul_assoc (f/720) (720/f),one,one_mul]
 linarith only[hr,h.singular]
theorem error(hm:Margin B b u l a w T.card f κ ε):
  ∃L:ℚ,0≤L∧((a+3:ℕ):ℚ)≤L*B.a∧((w+3:ℕ):ℚ)≤L*B.b ∧
   2*(117673/l*L)*(charge B l b u (a+3) (w+3)*(l:ℚ)^2/(2*720))*((∑x∈T,e x:ℕ):ℚ) ≤
   ((f/720)*ε)^2:=by
 obtain⟨τ,hτ,h₁,h₂,hε⟩:=hm.window
 exact⟨τ/l,div_nonneg hτ (Nat.cast_nonneg _),h₁,h₂,
  cube_error (Nat.cast_pos.mpr h.scale) h.price hτ
   (charge_nonneg h.model.room _ _ _ _ _) h.total_min hε⟩
end Tested
end Aster71.Layers
end
end
/- AsterLayerBound71 -/
section
/-! The normalized positive-part cube bounds the rank surviving
each power of the tested factor. A missing box contributes zero. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E J:Type} [Field E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{V:Submodule E (MvPolynomial Coord E)}
 {b u i j m n a w q r t z:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {A C:ℚ}
variable{l a₀ w₀:ℕ}{f τ Y₀ ε κ:ℚ}{v:J→ℕ}
namespace Tested
variable(h:Tested B H b u l S y e f κ)
include h
theorem bound[Infinite E](hm:Margin B b u l a w S.card f κ ε)
  (ha:a₀≤a)(hw:w₀≤w)(hV:V≤flat.frame E a₀ w₀)
  (hv:∀F∈V,∀x∈S,F∈thick (y x) (v x)):
  6*720*(strength B l b u)^2*Box.imageDim (Ideal.span {H}) V ≤
   cube (charge B l b u (a₀+3) (w₀+3)+ε -
    (720/f)*((∑x∈S,v x*e x:ℕ):ℚ)):=by
 obtain⟨L,hL,h₁,h₂,h₃⟩:=h.error hm
 have ha':=Nat.add_le_add_right ha 3
 have hw':=Nat.add_le_add_right hw 3
 rw[←cap_eq h.model.room.toStandard] at hV
 have he:=h.scene.bound h.chart hV (h.model.cost _ _) (h.model.cost _ _)
  (charge_le h.scale (charge_mono h.model.room _ _ _ ha' hw'))
  hL ((Nat.cast_le.mpr ha').trans h₁) ((Nat.cast_le.mpr hw').trans h₂)
  (mul_pos (div_pos h.price (by norm_num)) hm.pos) h₃
  (v:=v) (fun F hF x hx=>Ideal.mem_sup_right (hv F hF x hx))
 rw[h.model.leading,renormalize h.scale] at he
 exact cube_bound (Nat.cast_pos.mpr h.scale) h.price he
theorem residual_bound[Infinite E](hm:Margin B b u l a w S.card f κ ε)
  (hp:Prior D T y a w r t z)(hV:Stage T y a w j V)
  (hS:S⊆T)(hd:∀x∈S,eval (y x) D≠0)(i:ℕ):
  6*720*(strength B l b u)^2*partAt H D V j z i ≤
   cube (charge B l b u (a+3) (w+3)+ε+z*charge B l b u r t -
    i*charge B l b u b u-j*charge B l b u r t -
    (720/f)*((∑x∈S,(j-i*e x)*e x:ℕ):ℚ)):=by
 have hH:TypeCap H b u:=by
  have h₁:=h.model.degree
  have h₂:=h.model.index
  rw[h.model.room.first,one_weight] at h₁
  rw[h.model.room.second] at h₂
  exact⟨h.model.prime,h₁,h₂⟩
 have hh:=envelope hV.cap hp hH j i
 by_cases h₀:residual D H V j z i= ⊥
 · rw[partAt,h₀,Box.imageDim,Submodule.map_bot,finrank_bot,Nat.cast_zero,mul_zero]
   exact cube_pos _
 have h₁:=h.bound hm (Nat.sub_le ..) (Nat.sub_le ..) hh.frame
  (v:=fun x=>j-i*e x) (fun F hF x hx=>hV.residual_contact hS hd h.orders hF _ hx)
 refine h₁.trans (cube_mono (sub_le_sub ?_ le_rfl))
 obtain⟨ha,hw⟩:=hh.fit h₀
 linarith only[charge_balance h.model.room l ha hw]
end Tested
end Aster71.Layers
end
end
/- AsterLayerConvex71 -/
section
/-! A supporting-plane proof of both convexity estimates.
The second permits the numerical checks on an interval to use only
its two endpoints. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E J:Type} [Field E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{V:Submodule E (MvPolynomial Coord E)}
 {b u i j m n a w q r t z:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {A C:ℚ}
variable{p x₀ x₁ x₂ c d g h s:ℚ}
theorem support_cube(hp:0≤p)(x:ℚ):
  3*p^2*x-2*p^3≤cube x:=by
 unfold cube
 rcases le_total x 0 with hx|hx
 · rw[max_eq_left hx,zero_pow (by decide:3≠0)]
   exact sub_nonpos_of_le ((mul_nonpos_of_nonneg_of_nonpos (by positivity) hx).trans
    (by positivity))
 rw[max_eq_right hx]
 have hh:0≤(x-p)^2*(x+2*p):=by positivity
 linarith only[hh]
theorem contact_cube(x:ℚ):
  3*(max 0 x)^2*x-2*(max 0 x)^3=cube x:=by
 unfold cube
 rcases le_total x 0 with hx|hx
 · rw[max_eq_left hx];ring
 rw[max_eq_right hx];ring
theorem jensen(h:J→ℚ)(T:Finset J)(x:ℚ)(he: ∑z∈T,h z=T.card*x):
  T.card*cube x≤ ∑z∈T,cube (h z):=by
 have hh:=sum_le_sum (s:=T) (fun z _=>support_cube (le_max_left 0 x) (h z))
 rw[sum_sub_distrib,←mul_sum,he,sum_const,nsmul_eq_mul] at hh
 rw[←contact_cube]
 exact(le_of_eq (by ring)).trans hh
def scaled(h x:ℚ):=cube x/(6*720*h^2)
theorem scaled_pos(h x:ℚ):0≤ scaled h x:=
 div_nonneg (cube_pos _) (by positivity)
theorem scaled_lower(hp:0≤p)(hh:0<h)(x:ℚ):
  3*p^2*x-2*p^3*h≤(6*720)*scaled h x:=by
 have he:=support_cube (mul_nonneg hp hh.le) x
 unfold scaled
 field_simp
 linarith only[he]
theorem scaled_exact(hh:0<h)(x:ℚ):
  3*(max 0 x/h)^2*x-2*(max 0 x/h)^3*h=(6*720)*scaled h x:=by
 unfold scaled
 rw[←contact_cube]
 field_simp
theorem scaled_chord(hc:0≤c)(hd:0≤d)
  (hh:0<h)(hg:0<g)(hs:0<s)
  (he:h=c*g+d*s)(hx:x₀=c*x₁+d*x₂):
  scaled h x₀≤c*scaled g x₁+d*scaled s x₂:=by
 let p:=max 0 x₀/h
 have hp:0≤p:=div_nonneg (le_max_left ..) hh.le
 have h₁:=mul_le_mul_of_nonneg_left (scaled_lower hp hg x₁) hc
 have h₂:=mul_le_mul_of_nonneg_left (scaled_lower hp hs x₂) hd
 have h₀:3*p^2*x₀-2*p^3*h=6*720*scaled h x₀:=scaled_exact hh x₀
 have ht:3*p^2*x₀-2*p^3*h=3*p^2*(c*x₁+d*x₂)-2*p^3*(c*g+d*s):=by
  rw[←he,←hx]
 linarith only[ht,h₀,h₁,h₂]
end Aster71.Layers
end
end
/- AsterLayerAverage71 -/
section
/-! Jensen's inequality over the sample multiplicities, before
summing over either of the layer indices. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E J:Type} [Field E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{V:Submodule E (MvPolynomial Coord E)}
 {b u i j m n a w q r t z:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {A C:ℚ}
variable{g h d k c p Z₀:ℚ}{l:ℕ}{f κ ε:ℚ}
def debt(j i e:ℕ):ℚ:=(↑((j-i*e)*e:ℕ):ℚ)
def cell(h k c Z₀ d:ℚ)(e i j:ℕ):=
 scaled h (Z₀-i*k-j*c-d*debt j i e)
theorem cell_pos(h k c Z₀ d:ℚ)(e i j:ℕ):0≤cell h k c Z₀ d e i j:=
 scaled_pos _ _
theorem average(hh:0<h)
  (hg:6*720*h^2*g≤cube (Z₀-i*k-j*c-p*((∑x∈S,(j-i*e x)*e x:ℕ):ℚ))):
  S.card*g≤ ∑x∈S,cell h k c Z₀ (p*S.card) (e x) i j:=by
 have he: ∑x∈S,(Z₀-i*k-j*c-(p*S.card)*debt j i (e x)) =
   S.card*(Z₀-i*k-j*c-p*((∑x∈S,(j-i*e x)*e x:ℕ):ℚ)):=by
  rw[sum_sub_distrib,sum_const,nsmul_eq_mul,←mul_sum]
  simp only[debt,←Nat.cast_sum]
  ring
 have hj:=jensen _ _ _ he
 have h₀:=mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg S.card)
 unfold cell scaled
 rw[←sum_div,le_div_iff₀ (by positivity)]
 linarith only[h₀,hj]
def center(B:Box Coord)(l b u a w r t z:ℕ)(ε:ℚ):=
 charge B l b u (a+3) (w+3)+ε+z*charge B l b u r t
def density(f:ℚ)(n:ℕ):=(720/f)*n
theorem Tested.average_bound[Infinite E]
  (h:Tested B H b u l S y e f κ)
  (hm:Margin B b u l a w S.card f κ ε)
  (hp:Prior D T y a w r t z)(hV:Stage T y a w j V)
  (hS:S⊆T)(hd:∀x∈S,eval (y x) D≠0)
  (h₀:0<strength B l b u)(i:ℕ):
  (S.card:ℚ)*partAt H D V j z i ≤
   ∑x∈S,cell (strength B l b u) (charge B l b u b u) (charge B l b u r t)
    (center B l b u a w r t z ε) (density f S.card) (e x) i j:=
 average h₀ (h.residual_bound hm hp hV hS hd i)
theorem Tested.budget(h:Tested B H b u l S y e f κ):
  density f S.card*(∑x∈S,((e x:ℚ)-1)*e x)≤S.card*κ:=by
 have he:(∑x∈S,((e x:ℚ)-1)*e x)=((∑x∈S,(e x-1)*e x:ℕ):ℚ):=by
  rw[Nat.cast_sum]
  refine sum_congr rfl fun x hx=> ?_
  rw[Nat.cast_mul,Nat.cast_sub (h.positive x hx),Nat.cast_one]
 rw[he,density]
 have hf:=h.price
 refine(mul_le_mul_of_nonneg_left h.singular (by positivity:0≤(720/f)*(S.card:ℚ))).trans ?_
 exact le_of_eq (by field_simp)
end Aster71.Layers
end
end
/- AsterLayerTriangle71 -/
section
/-! Reindex the triangular sum by the power removed and the
positive excess of the layer above this power. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E J:Type} [Field E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{V:Submodule E (MvPolynomial Coord E)}
 {b u i j m n a w q r t z:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {A C:ℚ}
variable{N:ℕ}{h k c Z₀ d:ℚ}
theorem reindex_row(F:ℕ→ℚ)(hi:i≤N):
  (∑j∈range N,if i<j+1 then F (j+1) else 0) =
   ∑x∈range (N-i),F (i+x+1):=by
 conv_lhs=>rw[←Nat.add_sub_of_le hi,sum_range_add]
 rw[sum_eq_zero,zero_add]
 · exact sum_congr rfl fun x _=>if_pos (by omega)
 intro j hj
 rw[mem_range] at hj
 exact if_neg (by omega)
theorem triangle(F:ℕ→ℕ→ℚ)(hF:∀i j,0≤F i j)(N:ℕ):
  (∑j∈range N, ∑i∈range (j+1),F i (j+1)) ≤
   ∑i∈range N, ∑x∈range N,F i (i+x+1):=by
 have hh (j) (hj:j∈range N):
   (∑i∈range (j+1),F i (j+1)) =
   ∑i∈range N,if i<j+1 then F i (j+1) else 0:=by
  rw[←sum_filter]
  have he:(range N).filter (fun i=>i<j+1)=range (j+1):=by
   ext i
   simp only[mem_filter,mem_range]
   rw[mem_range] at hj
   omega
  rw[he]
 rw[sum_congr rfl hh,sum_comm]
 refine sum_le_sum fun i hi=> ?_
 rw[reindex_row _ (le_of_lt (mem_range.mp hi))]
 exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le _ _))
  (fun x _ _=>hF _ _)
theorem triangle_trim(F:ℕ→ℕ→ℚ)(hF:∀i j,0≤F i j)
  (N R:ℕ)(hn:N≤144500):
  (∑j∈range N, ∑i∈range (min (j+1) R),F i (j+1)) ≤
   ∑i∈range R, ∑x∈range 144500,F i (i+x+1):=by
 have hh (j) (_:j∈range N):
   (∑i∈range (min (j+1) R),F i (j+1)) =
   ∑i∈range R,if i<j+1 then F i (j+1) else 0:=by
  rw[←sum_filter]
  have he:(range R).filter (fun i=>i<j+1)=range (min (j+1) R):=by
   ext i
   rw[mem_filter,mem_range,mem_range]
   omega
  rw[he]
 rw[sum_congr rfl hh,sum_comm]
 refine sum_le_sum fun i _=> ?_
 by_cases hi:i≤N
 · rw[reindex_row _ hi]
   exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
    (fun x _ _=>hF _ _)
 rw[sum_eq_zero]
 · exact sum_nonneg fun _ _=>hF _ _
 intro j hj
 rw[mem_range] at hj
 exact if_neg (by omega)
def row(h k c Z₀ d:ℚ)(N e i:ℕ):=
 ∑x∈range N,cell h k c Z₀ d e i (i+x+1)
def bill(h k c Z₀ d:ℚ)(N e:ℕ):=
 ∑i∈range N,row h k c Z₀ d 144500 e i
def occupancy(a w b u r t z N:ℕ):=
 ∑j∈range N,roomAt a w b u r t z (j+1)
end Aster71.Layers
end
end
/- AsterPrimitive71 -/
section
/-! Discrete fourth-power primitives bound both the midpoint
estimate and the estimate at a breakpoint. No improper integral occurs. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Finset
open scoped Classical
variable{i j x n m N e:ℕ}{h k c d p q y r s z a b t:ℚ}
def fourth(y:ℚ):=(max 0 y)^4
def tail(y q:ℚ):=fourth y/(4*q)
theorem fourth_pos(y:ℚ):0≤fourth y:=by
 unfold fourth
 positivity
theorem fourth_le(y:ℚ):fourth y≤y^4:=by
 unfold fourth
 rcases le_total 0 y with h|h
 · rw[max_eq_right h]
 rw[max_eq_left h,zero_pow (by decide:4≠0)]
 positivity
theorem fourth_mono(h:y≤z):fourth y≤fourth z:=
 pow_le_pow_left₀ (le_max_left ..) (max_le_max le_rfl h) _
theorem tail_pos(y:ℚ)(hq:0<q):0≤tail y q:=
 div_nonneg (fourth_pos _) (by positivity)
theorem tail_mono(h:y≤z)(hq:0<q):tail y q≤tail z q:=
 div_le_div_of_nonneg_right (fourth_mono h) (by positivity)
theorem midpoint(y:ℚ)(hq:0<q):
  cube y≤tail (y+q/2) q-tail (y-q/2) q:=by
 rcases le_total y 0 with hy|hy
 · exact le_trans (by rw[cube,max_eq_left hy,zero_pow (by decide:3≠0)])
    (sub_nonneg.mpr (tail_mono (by linarith) hq))
 unfold tail
 rw[cube,max_eq_right hy,←sub_div,le_div_iff₀ (by positivity)]
 have hs:fourth (y+q/2)=(y+q/2)^4:=by
  rw[fourth,max_eq_right (by positivity)]
 rw[hs]
 linarith only[fourth_le (y-q/2),(show 0≤q^3*y by positivity)]
theorem right_end(y:ℚ)(hq:0<q):
  cube y≤tail (y+q) q-tail y q:=by
 have hh:=(cube_mono (show y≤y+q/2 by linarith)).trans (midpoint _ hq)
 rwa[add_sub_cancel_right,add_assoc,add_halves] at hh
theorem telescope{F P:ℕ→ℚ}(hp:∀n,0≤P n)
  (h:∀n,F n≤P n-P (n+1))(N:ℕ):
  ∑n∈range N,F n≤P 0:=by
 refine(sum_le_sum (s:=range N) (fun n _=>h n)).trans ?_
 rw[sum_range_sub']
 exact sub_le_self _ (hp _)
end Aster71.Layers
end
end
/- AsterCentered71 -/
section
/-! A row has one kink, at the multiplicity surplus times
the extracted power. The first estimate uses the ordinary and shifted
midpoint bounds on the two pieces. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Finset
open scoped Classical
variable{i j x n m N e:ℕ}{h k c d p q y r s z a b t:ℚ}
def excess(y c p:ℚ)(m x:ℕ):=
 cube (y-c*((x:ℚ)+1)-p*(↑(x+1-m:ℕ)))
def centered(y q:ℚ)(m x:ℕ):=
 (↑(m-x:ℕ):ℚ)*cube y+tail (y-q*((↑(x-m:ℕ):ℚ)+1/2)) q
theorem centered_step(hc:0≤c)(hq:0<c+p)(y:ℚ)(m x:ℕ):
  excess y c p m x≤centered y (c+p) m x-centered y (c+p) m (x+1):=by
 rcases lt_or_ge x m with hx|hx
 · unfold excess centered
   rw[Nat.sub_eq_zero_of_le hx.le,Nat.sub_eq_zero_of_le (show x+1≤ m from hx),
    Nat.cast_zero,mul_zero,sub_zero,show m-x=m-(x+1)+1 by omega,Nat.cast_add,Nat.cast_one]
   have hh:=cube_mono (sub_le_self y (show 0≤c*((x:ℚ)+1) by positivity))
   linarith only[hh]
 unfold excess centered
 rw[Nat.sub_eq_zero_of_le hx,Nat.sub_eq_zero_of_le (show m≤x+1 by omega),Nat.cast_zero,
  zero_mul,zero_add,zero_add,show x+1-m=x-m+1 by omega,Nat.cast_add,Nat.cast_one]
 let z:=y-(c+p)*((↑(x-m:ℕ):ℚ)+1)
 have h₁:y-c*((x:ℚ)+1)-p*((↑(x-m:ℕ):ℚ)+1)≤z:=by
  unfold z
  rw[Nat.cast_sub hx]
  linarith only[mul_nonneg hc (Nat.cast_nonneg m:(0:ℚ)≤_)]
 have ht:=(cube_mono h₁).trans (midpoint z hq)
 convert ht using 1
 unfold z
 congr 2<;>ring
theorem centered_sum(hc:0≤c)(hq:0<c+p)(y:ℚ)(m N:ℕ):
  (∑x∈range N,excess y c p m x)≤ m*cube y+tail (y-(c+p)/2) (c+p):=by
 have hh:=telescope (P:=centered y (c+p) m)
  (fun n=>add_nonneg (mul_nonneg (Nat.cast_nonneg _) (cube_pos _)) (tail_pos _ hq))
  (centered_step hc hq _ _) N
 simpa[centered,div_eq_mul_inv] using hh
end Aster71.Layers
end
end
/- AsterSplitTail71 -/
section
/-! An alternative row estimate accounts for the decay along
the entire initial interval, even before the multiplicity breakpoint. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Finset
open scoped Classical
variable{i j x n m N e:ℕ}{h k c d p q y r s z a b t:ℚ}
def splitTail(y c q:ℚ)(m x:ℕ):=
 tail (y-c*min x m) c-tail (y-c*m) c+tail (y-c*m-q*(↑(x-m:ℕ))) q
theorem splitTail_nonneg(hc:0<c)(hq:0<q)(y:ℚ)(m x:ℕ):
  0≤ splitTail y c q m x:=by
 have he:(((min x m):ℕ):ℚ)≤ m:=Nat.cast_le.mpr (min_le_right _ _)
 exact add_nonneg (sub_nonneg.mpr (tail_mono
  (sub_le_sub_left (mul_le_mul_of_nonneg_left he hc.le) y) hc)) (tail_pos _ hq)
theorem splitTail_step(hc:0<c)(hq:0<c+p)(y:ℚ)(m x:ℕ):
  excess y c p m x≤ splitTail y c (c+p) m x-splitTail y c (c+p) m (x+1):=by
 rcases lt_or_ge x m with hx|hx
 · unfold excess splitTail
   have hx':x+1≤ m:=hx
   rw[min_eq_left hx.le,min_eq_left hx',Nat.sub_eq_zero_of_le hx.le,Nat.sub_eq_zero_of_le hx',
    Nat.cast_zero,mul_zero,sub_zero,Nat.cast_add,Nat.cast_one]
   have hh:=right_end (y-c*((x:ℚ)+1)) hc
   rw[show y-c*((x:ℚ)+1)+c=y-c*x by ring] at hh
   linarith only[hh]
 unfold excess splitTail
 rw[min_eq_right hx,min_eq_right (show m≤x+1 by omega),sub_self,zero_add,zero_add,
  show x+1-m=x-m+1 by omega,Nat.cast_add,Nat.cast_one,Nat.cast_sub hx]
 have hh:=right_end (y-c*((x:ℚ)+1)-p*((x:ℚ)-m+1)) hq
 exact hh.trans_eq (by congr 2<;>ring)
theorem splitTail_sum(hc:0<c)(hq:0<c+p)(y:ℚ)(m N:ℕ):
  (∑x∈range N,excess y c p m x) ≤
   fourth y/(4*c)-p*fourth (y-c*m)/(4*c*(c+p)):=by
 have hh:=telescope (splitTail_nonneg hc hq y m) (splitTail_step hc hq _ _) N
 apply hh.trans_eq
 simp only[splitTail,tail,Nat.zero_min,Nat.zero_sub,Nat.cast_zero,mul_zero,sub_zero]
 field_simp
 ring
end Aster71.Layers
end
end
/- AsterRowCost71 -/
section
/-! Rewrite one row of the triangular sum in terms of the
two row estimates, with all numerical denominators displayed. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Finset
open scoped Classical
variable{i j x n m N e:ℕ}{h k c d p q y r s z a b t:ℚ}
theorem row_eq(he:1≤e)(h k c z d:ℚ)(N i:ℕ):
  row h k c z d N e i =
   (∑x∈range N,excess (z-i*(k+c)) c (e*d) (i*(e-1)) x)/(6*720*h^2):=by
 rw[row,sum_div]
 refine sum_congr rfl fun x _=> ?_
 unfold cell scaled debt excess
 rw[show i+x+1-i*e=x+1-i*(e-1) by
  have h₀:i*e=i*(e-1)+i:=by rw[←mul_add_one,Nat.sub_add_cancel he]
  omega]
 push_cast
 congr 2
 ring
theorem row_centered(he:1≤e)(hc:0≤c)(hd:0<d)(h k z:ℚ)(N i:ℕ):
  row h k c z d N e i ≤
   ((e:ℚ)-1)*i*cube (z-i*(k+c))/(6*720*h^2) +
   fourth (z-(c+d)/2-i*(k+c))/(24*720*h^2*(c+e*d)):=by
 have he':(1:ℚ)≤e:=by exact_mod_cast he
 have hq:0<c+e*d:=by positivity
 rw[row_eq he]
 refine(div_le_div_of_nonneg_right (centered_sum hc hq _ _ _) (by positivity)).trans ?_
 have h₁:=mul_le_mul_of_nonneg_right he' hd.le
 have h₂:=tail_mono
  (show z-i*(k+c)-(c+e*d)/2≤z-(c+d)/2-i*(k+c) by linarith only[h₁]) hq
 refine(div_le_div_of_nonneg_right (add_le_add le_rfl h₂) (by positivity)).trans_eq ?_
 rw[Nat.cast_mul,Nat.cast_sub he,Nat.cast_one,tail]
 by_cases hh:h=0
 · simp[hh]
 field_simp
 ring
theorem row_split(he:1≤e)(hc:0<c)(hd:0<d)
  (hh:0<h)(k z:ℚ)(N i:ℕ):
  row h k c z d N e i ≤
   fourth (z-i*(k+c))/(24*720*h^2*c) -
   (e*d)*fourth (z-i*(k+e*c))/(24*720*h^2*c*(c+e*d)):=by
 have hq:0<c+e*d:=by positivity
 rw[row_eq he]
 refine(div_le_div_of_nonneg_right (splitTail_sum hc hq _ _ _) (by positivity)).trans_eq ?_
 rw[Nat.cast_mul,Nat.cast_sub he,Nat.cast_one,
  show z-i*(k+c)-c*(i*((e:ℚ)-1))=z-i*(k+e*c) by ring]
 field_simp
 ring
end Aster71.Layers
end
end
/- AsterLayerBill71 -/
section
/-! Closed sums of the two row estimates. The first moment
with respect to row index is recovered from the cubic and quartic sums. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Finset
open scoped Classical
variable{i j x n m N e:ℕ}{h k c d p q y r s z a b t:ℚ}
def powers(z k:ℚ)(N m:ℕ):= ∑i∈range N,(max 0 (z-i*k))^m
def gross(h z k:ℚ)(N:ℕ):=powers z k N 4/(24*720*h^2)
def premium(h z k:ℚ)(N:ℕ):=
 (z*powers z k N 3-powers z k N 4)/(6*720*k*h^2)
def basic(h z k q:ℚ)(N:ℕ):=gross h (z-q/2) k N/q
theorem gross_pos(h z k:ℚ)(N:ℕ):0≤gross h z k N:=
 div_nonneg (sum_nonneg fun _ _=>fourth_pos _) (by positivity)
theorem moment(hk:0<k)(z:ℚ)(N:ℕ):
  ∑i∈range N,(i:ℚ)*cube (z-i*k) =
   (z*powers z k N 3-powers z k N 4)/k:=by
 unfold powers
 rw[eq_div_iff hk.ne',sum_mul,mul_sum,←sum_sub_distrib]
 refine sum_congr rfl fun i _=> ?_
 unfold cube
 rcases le_total 0 (z-i*k) with h|h
 · rw[max_eq_right h];ring
 rw[max_eq_left h];ring
theorem premium_pos(hk:0<k)(z h:ℚ)(N:ℕ):0≤premium h z k N:=by
 have he:=(eq_div_iff hk.ne').mp (moment hk z N)
 rw[premium,←he]
 exact div_nonneg (mul_nonneg (sum_nonneg (fun _ _=>
  mul_nonneg (Nat.cast_nonneg _) (cube_pos _))) hk.le) (by positivity)
theorem bill_centered(he:1≤e)(hc:0≤c)(hd:0<d)
  (hh:0<h)(hk:0<k+c)(z:ℚ)(N:ℕ):
  bill h k c z d N e ≤
   ((e:ℚ)-1)*premium h z (k+c) N+basic h z (k+c) (c+d) N*(c+d)/(c+e*d):=by
 have hq:0<c+e*d:=by positivity
 refine(sum_le_sum (s:=range N) (fun i _=>row_centered he hc hd h k z 144500 i)).trans_eq ?_
 simp only[sum_add_distrib,←sum_div,mul_assoc ((e:ℚ)-1),←mul_sum]
 rw[moment hk]
 unfold basic gross premium
 rw[show(∑i∈range N,fourth (z-(c+d)/2-i*(k+c)))=powers (z-(c+d)/2) (k+c) N 4 from rfl]
 generalize powers z (k+c) N 3=x₁
 generalize powers z (k+c) N 4=x₂
 generalize powers (z-(c+d)/2) (k+c) N 4=x₃
 have hq':0<c+d:=by positivity
 field_simp
theorem bill_split(he:1≤e)(hc:0<c)(hd:0<d)
  (hh:0<h)(k z:ℚ)(N:ℕ):
  bill h k c z d N e ≤
   gross h z (k+c) N/c-e*d*gross h z (k+e*c) N/(c*(c+e*d)):=by
 have hq:0<c+e*d:=by positivity
 refine(sum_le_sum (s:=range N) (fun i _=>row_split he hc hd hh k z 144500 i)).trans_eq ?_
 rw[sum_sub_distrib,←sum_div,←sum_div,←mul_sum]
 unfold gross
 rw[show(∑i∈range N,fourth (z-i*(k+c)))=powers z (k+c) N 4 from rfl,
   show(∑i∈range N,fourth (z-i*(k+e*c)))=powers z (k+e*c) N 4 from rfl]
 generalize powers z (k+c) N 4=x₁
 generalize powers z (k+e*c) N 4=x₂
 field_simp
end Aster71.Layers
end
end
/- AsterLayerPremium71 -/
section
/-! Two uniform ways to pay for the excess at a singular
sample. The second completes a square before averaging. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Finset
open scoped Classical
variable{i j x n m N e:ℕ}{h k c d p q y r s z a b t:ℚ}
def Bound(h k c z d:ℚ)(N m:ℕ)(a t:ℚ):=
 0≤t∧ ∀e:ℕ,1≤e→e≤ m→ bill h k c z d N e≤a+((e:ℚ)-1)*e*t
theorem square_bound{A B q E:ℚ}(ht:0≤t)(hb:0≤B)
  (he:0≤E)(hq:0<q)
  (h:A^2*q≤4*B*t*E):A≤E*t+B/q:=by
 have h₁:=mul_le_mul_of_nonneg_right h hq.le
 have h₂:(A*q)^2≤(E*t*q+B)^2:=by
  linarith only[h₁,sq_nonneg (E*t*q-B)]
 have h₄:A*q≤E*t*q+B:=by
  by_cases hA:A*q<0
  · exact hA.le.trans (by positivity)
  exact(sq_le_sq₀ (le_of_not_gt hA) (by positivity)).mp h₂
 rw[←sub_le_iff_le_add',le_div_iff₀ hq]
 linarith only[h₄]
theorem excess_bound{A B E:ℚ}
  (hc:0≤c)(hd:0<d)(he:1≤E)(ht:0≤t)(hb:0≤B)
  (h:A≤t∨A^2*(c+d)≤4*B*t*d):
  (E-1)*A+B*(c+d)/(c+E*d)≤B+(E-1)*E*t:=by
 have hq:0<c+E*d:=by positivity
 have h₀:A≤E*t+(B*d)/(c+E*d):=by
  rcases h with h|h
  · exact h.trans ((le_mul_of_one_le_left ht he).trans (le_add_of_nonneg_right (by positivity)))
  apply square_bound ht (by positivity) (by positivity) hq
  have h₁:=mul_le_mul_of_nonneg_left h (show 0≤E by positivity)
  have h₂:=mul_le_mul_of_nonneg_left (show c+E*d≤E*(c+d) by
   linarith only[mul_le_mul_of_nonneg_right he hc]) (sq_nonneg A)
  linarith only[h₁,h₂]
 refine(add_le_add (mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr he)) le_rfl).trans_eq ?_
 field_simp
 ring
theorem centered_bound(hc:0≤c)(hd:0<d)(hh:0<h)(hk:0<k+c)
  (ht:0≤t)
  (hp:premium h z (k+c) N≤t ∨
   (premium h z (k+c) N)^2*(c+d)≤4*basic h z (k+c) (c+d) N*t*d)(m:ℕ):
  Bound h k c z d N m (basic h z (k+c) (c+d) N) t:=by
 refine⟨ht,fun e he _=> ?_⟩
 exact(bill_centered he hc hd hh hk z N).trans (excess_bound hc hd
  (by exact_mod_cast he) ht (div_nonneg (gross_pos ..) (by positivity)) hp)
end Aster71.Layers
end
end
/- AsterGrossChord71 -/
section
/-! The marginal saving from increasing the order controls all larger orders. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Finset
open scoped Classical
variable{i j x n m N e:ℕ}{h k c d p q y r s z a b t:ℚ}
theorem support_fourth(hp:0≤p)(x:ℚ):
  4*p^3*x-3*p^4≤fourth x:=by
 unfold fourth
 rcases le_total x 0 with hx|hx
 · rw[max_eq_left hx,zero_pow (by decide:4≠0)]
   exact sub_nonpos_of_le ((mul_nonpos_of_nonneg_of_nonpos (by positivity) hx).trans
    (by positivity))
 rw[max_eq_right hx]
 have hh:0≤(x-p)^2*(x^2+2*p*x+3*p^2):=by positivity
 linarith only[hh]
theorem contact_fourth(x:ℚ):
  4*(max 0 x)^3*x-3*(max 0 x)^4=fourth x:=by
 unfold fourth
 rcases le_total x 0 with hx|hx
 · rw[max_eq_left hx];ring
 rw[max_eq_right hx];ring
theorem fourth_chord(hp:1≤p)(hq:p≤q)(x:ℚ):
  (p-1)*(fourth (x-c)-fourth (x-q*c)) ≤
   (q-1)*(fourth (x-c)-fourth (x-p*c)):=by
 have hh:=mul_le_mul_of_nonneg_left
  (support_fourth (le_max_left 0 (x-p*c)) (x-c)) (sub_nonneg.mpr hq)
 have hg:=mul_le_mul_of_nonneg_left
  (support_fourth (le_max_left 0 (x-p*c)) (x-q*c)) (sub_nonneg.mpr hp)
 have he:=congrArg (fun t:ℚ=>(q-1)*t) (contact_fourth (x-p*c))
 linarith only[hh,hg,he]
theorem gross_chord(hp:1≤p)(hq:p≤q)(h z k c:ℚ)(N:ℕ):
  (p-1)*(gross h z (k+c) N-gross h z (k+q*c) N) ≤
   (q-1)*(gross h z (k+c) N-gross h z (k+p*c) N):=by
 unfold gross powers
 rw[←sub_div,←sub_div,←mul_div_assoc,←mul_div_assoc]
 apply div_le_div_of_nonneg_right _ (by positivity)
 rw[←sum_sub_distrib,←sum_sub_distrib,mul_sum,mul_sum]
 refine sum_le_sum fun j _=> ?_
 have ht:=fourth_chord (c:=(j:ℚ)*c) hp hq (z-j*k)
 rw[show z-j*k-j*c=z-j*(k+c) by ring,
   show z-j*k-q*(j*c)=z-j*(k+q*c) by ring,
   show z-j*k-p*(j*c)=z-j*(k+p*c) by ring] at ht
 exact ht
end Aster71.Layers
end
end
/- AsterGrossSplit71 -/
section
/-! Singular samples of order at least m are paid for by a single quartic comparison. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Finset
open scoped Classical
variable{i j x n m N e:ℕ}{h k c d p q y r s z a b t:ℚ}
theorem gross_tail(hc:0<c)(hd:0<d)(hp:1<p)(hq:p≤q)(ht:0≤t)
  (h₀:d*(gross h z (k+c) N-gross h z (k+p*c) N)≤t*c*(c+d)*p*(p-1)):
  d*(gross h z (k+c) N/(c+d)-q*gross h z (k+q*c) N/(c+q*d))≤t*c*q*(q-1):=by
 have hq':1≤q:=hp.le.trans hq
 have ha:=gross_pos h z (k+q*c) N
 have hb:gross h z (k+q*c) N/(c+d)≤q*gross h z (k+q*c) N/(c+q*d):=by
  rw[div_le_div_iff₀ (by positivity) (by positivity)]
  have hh:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hq' ha) hc.le
  linarith only[hh]
 refine(mul_le_mul_of_nonneg_left (sub_le_sub_left hb _) hd.le).trans ?_
 rw[←sub_div,←mul_div_assoc,div_le_iff₀ (by positivity)]
 apply le_of_mul_le_mul_left _ (sub_pos.mpr hp)
 have h₁:=mul_le_mul_of_nonneg_left (gross_chord hp.le hq h z k c N) hd.le
 have h₂:=mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr hq')
 have h₃:=mul_le_mul_of_nonneg_left hq
  (show 0≤t*c*(c+d)*(q-1)*(p-1) by
   have:=sub_nonneg.mpr hq'
   have:=sub_nonneg.mpr hp.le
   positivity)
 linarith only[h₁,h₂,h₃]
theorem split_price{A B:ℚ}(hc:0<c)(hd:0<d)(hq:1≤q)
  (h₀:d*(A/(c+d)-q*B/(c+q*d))≤t*c*q*(q-1)):
  A/c-q*d*B/(c*(c+q*d))≤A/(c+d)+(q-1)*q*t:=by
 have hp:0<c+q*d:=by positivity
 have hg:0<c+d:=by positivity
 have he:A/c-q*d*B/(c*(c+q*d))=A/(c+d)+d*(A/(c+d)-q*B/(c+q*d))/c:=by
  field_simp
  ring
 rw[he]
 exact add_le_add le_rfl ((div_le_iff₀ hc).mpr (by linarith only[h₀]))
theorem split_bound{l:ℕ}(hc:0<c)(hd:0<d)(hh:0<h)
  (hm:2≤ m)(ht:0≤t)
  (hs:∀e:ℕ,2≤e→e< m →
   d*(gross h z (k+c) N/(c+d)-e*gross h z (k+e*c) N/(c+e*d))≤t*c*e*((e:ℚ)-1))
  (hb:m≤l →
   d*(gross h z (k+c) N-gross h z (k+m*c) N)≤t*c*(c+d)*m*((m:ℚ)-1)):
  Bound h k c z d N l (gross h z (k+c) N/(c+d)) t:=by
 refine⟨ht,fun e he hl=>(bill_split he hc hd hh k z N).trans
  (split_price hc hd (by exact_mod_cast he) ?_)⟩
 rcases lt_or_ge e m with hem|hem
 · by_cases he':2≤e
   · exact hs e he' hem
   have he':e=1:=by omega
   simp[he']
 exact gross_tail hc hd (by exact_mod_cast (show 1< m from hm))
  (by exact_mod_cast hem) ht (hb (hem.trans hl))
end Aster71.Layers
end
end
/- AsterValid71 -/
section
/-! A uniform test over all sample multiplicity distributions. Anchor values can be combined without recomputing an interior optimum. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Finset
open scoped Classical
variable{i j x n m N e:ℕ}{h k c d p q y r s z a b t:ℚ}
variable{A κ σ:ℚ}
def meanDebt{J:Type}(S:Finset J)(w:J→ℕ)(i j:ℕ):=
 (∑x∈S,debt j i (w x))/(S.card:ℚ)
def meanCell{J:Type}(h k c z d:ℚ)(S:Finset J)(w:J→ℕ)(i j:ℕ):=
 scaled h (z-i*k-j*c-d*meanDebt S w i j)
def meanBill{J:Type}(h k c z d:ℚ)(N:ℕ)(S:Finset J)(w:J→ℕ):=
 ∑i∈range N,∑j∈range 144500,meanCell h k c z d S w i (i+j+1)
theorem mean_bill_le{J:Type}(S:Finset J)(w:J→ℕ)(hS:S.Nonempty)
  (h k c z d:ℚ)(N:ℕ):
  (S.card:ℚ)*meanBill h k c z d N S w≤ ∑x∈S,bill h k c z d N (w x):=by
 have hs:(0:ℚ)<S.card:=Nat.cast_pos.mpr (card_pos.mpr hS)
 unfold bill row meanBill
 rw[mul_sum,sum_comm (s:=S)]
 refine sum_le_sum fun i _=> ?_
 rw[mul_sum,sum_comm (s:=S)]
 refine sum_le_sum fun j _=> ?_
 generalize i+j+1=l
 have he: ∑x∈S,(z-i*k-l*c-d*debt l i (w x)) =
   (S.card:ℚ)*(z-i*k-l*c-d*meanDebt S w i l):=by
  rw[sum_sub_distrib,sum_const,nsmul_eq_mul,←mul_sum,meanDebt]
  field_simp
 unfold meanCell cell scaled
 rw[←sum_div,←mul_div_assoc]
 exact div_le_div_of_nonneg_right (jensen _ _ _ he) (by positivity)
def Valid(h k c z d:ℚ)(N m:ℕ)(A κ σ:ℚ):Prop:=
 ∀{J:Type} (S:Finset J) (w:J→ℕ),S.Nonempty →
  (∀x∈S,1≤w x∧w x≤ m) →
  d*(∑x∈S,((w x:ℚ)-1)*w x)≤S.card*κ →
  A+meanBill h k c z d N S w<σ
theorem Bound.valid(hb:Bound h k c z d N m a t)
  (hd:0<d)(ht:A+a+κ*t/d<σ):
  Valid h k c z d N m A κ σ:=by
 intro J S w hS hw hbudget
 have hl:=sum_le_sum (s:=S) (fun x hx=>hb.2 _ (hw x hx).1 (hw x hx).2)
 rw[sum_add_distrib,sum_const,nsmul_eq_mul,←sum_mul] at hl
 have h₀:(0:ℚ)<S.card:=Nat.cast_pos.mpr (card_pos.mpr hS)
 have hu:=mul_le_mul_of_nonneg_right hbudget hb.1
 have h₁:(∑x∈S,((w x:ℚ)-1)*w x)*t≤S.card*(κ*t/d):=by
  rw[←mul_div_assoc,le_div_iff₀ hd]
  linarith only[hu]
 apply lt_of_mul_lt_mul_left _ h₀.le
 linarith only[hl,h₁,mul_lt_mul_of_pos_left ht h₀,mean_bill_le S w hS h k c z d N]
theorem strict_blend(hp:0≤p)(hq:0≤q)(hs:p+q=1)
  (hr:r<z)(ht:t<z):p*r+q*t<z:=by
 have he:=congrArg (fun y=>y*z) hs
 rcases hp.eq_or_lt with hh|hh
 · subst p
   simp only[zero_add] at hs
   simpa[hs] using ht
 linarith only[he,mul_lt_mul_of_pos_left hr hh,mul_le_mul_of_nonneg_left ht.le hq]
variable{h₁ k₁ c₁ z₁ A₁ h₂ k₂ c₂ z₂ A₂:ℚ}
theorem Valid.blend(h₀:Valid h₁ k₁ c₁ z₁ d N m A₁ κ σ)
  (h₃:Valid h₂ k₂ c₂ z₂ d N m A₂ κ σ)
  (hp:0≤p)(hq:0≤q)(hs:p+q=1)
  (hh:0<h)(ha:0<h₁)(hb:0<h₂)
  (eh:h=p*h₁+q*h₂)(ek:k=p*k₁+q*k₂)
  (ec:c=p*c₁+q*c₂)(ez:z=p*z₁+q*z₂)
  (eA:A≤p*A₁+q*A₂):
  Valid h k c z d N m A κ σ:=by
 intro J S w hS hw hbudget
 have h₄:meanBill h k c z d N S w ≤
   p*meanBill h₁ k₁ c₁ z₁ d N S w+q*meanBill h₂ k₂ c₂ z₂ d N S w:=by
  unfold meanBill meanCell
  rw[mul_sum,mul_sum,←sum_add_distrib]
  refine sum_le_sum fun i _=> ?_
  rw[mul_sum,mul_sum,←sum_add_distrib]
  refine sum_le_sum fun j _=>scaled_chord hp hq hh ha hb eh ?_
  rw[ez,ek,ec]
  linarith only[congrArg (fun y=>y*d*meanDebt S w i (i+j+1)) hs]
 have h₅:=strict_blend hp hq hs (h₀ S w hS hw hbudget) (h₃ S w hS hw hbudget)
 linarith only[h₄,h₅,eA]
end Aster71.Layers
end
end
/- AsterSupply71 -/
section
/-! Interface to physical interpolation. At each multiplicity
level retain the span of its physical rows and the sum of these ranks. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E J:Type} [Field E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{V:Submodule E (MvPolynomial Coord E)}
 {b u i j m n a w q r t z:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {A C:ℚ}
variable{P:ℕ→MvPolynomial Coord E→ Prop}{N l:ℕ}{f κ ε σ:ℚ}
structure Supply(T:Finset J) (y:J→ Coord→E) (a w N:ℕ)
  (P:ℕ→MvPolynomial Coord E→ Prop)(σ:ℚ) where
 spaces:ℕ→ Submodule E (MvPolynomial Coord E)
 proper:∀j<N,Stage T y a w (j+1) (spaces j)
 rows:∀j<N,spaces j≤Submodule.span E {F | P (j+1) F}
 lower:σ≤((∑j∈range N,finrank E (spaces j):ℕ):ℚ)
namespace Supply
variable(h:Supply T y a w N P σ)
include h
theorem extra(hp:Prior D T y a w r t z)
  (hH:TypeCap H b u)(hc:IsRelPrime D H)
  (hs:(occupancy a w b u r t z N:ℚ)<σ):
  ∃j<N, ∃F,P (j+1) F∧ ¬H^(j+1)∣F:=by
 by_contra! ht
 have hh (j) (hj:j<N):∀F∈h.spaces j,H^(j+1)∣F:=by
  have hm:Submodule.span E {F | P (j+1) F} ≤
    (Ideal.span {H^(j+1)}).restrictScalars E:=
   Submodule.span_le.mpr (fun F hF=>Ideal.mem_span_singleton.mpr (ht j hj F hF))
  exact fun F hF=>Ideal.mem_span_singleton.mp (hm (h.rows j hj hF))
 apply hs.not_ge
 refine h.lower.trans (Nat.cast_le.mpr (sum_le_sum fun j hj=> ?_))
 exact(h.proper j (mem_range.mp hj)).forced hp hH hc (hh _ (mem_range.mp hj))
theorem layer[Infinite E]{L:ℕ}(hl:0<L)(hb:L≤b)
  (hd:Tested B H b u l S y e f κ)
  (hp:Prior D T y a w r t z)(hS:S⊆T)(hD:∀x∈S,eval (y x) D≠0)
  (hm:Margin B b u l a w S.card f κ ε)
  (hS₀:S.Nonempty)(hh:0<strength B l b u)(hj:j<N):
  finrank E (h.spaces j) ≤
   roomAt a w b u r t z (j+1) +
   ∑i∈range (min (j+1) (depthBound a r z L)),
    meanCell (strength B l b u) (charge B l b u b u) (charge B l b u r t)
     (center B l b u a w r t z ε) (density f S.card) S e i (j+1):=by
 have hH:TypeCap H b u:=by
  have h₁:=hd.model.degree
  have h₂:=hd.model.index
  rw[hd.model.room.first,one_weight] at h₁
  rw[hd.model.room.second] at h₂
  exact⟨hd.model.prime,h₁,h₂⟩
 refine(Nat.cast_le.mpr ((h.proper j hj).rank_trim hp hH hl hb)).trans ?_
 rw[Nat.cast_add,Nat.cast_sum]
 refine add_le_add le_rfl (sum_le_sum fun i _=> ?_)
 have hs:(0:ℚ)<S.card:=Nat.cast_pos.mpr (card_pos.mpr hS₀)
 have hdens:density f S.card*meanDebt S e i (j+1) =
   (720/f)*((∑x∈S,((j+1)-i*e x)*e x:ℕ):ℚ):=by
  unfold density meanDebt debt
  rw[←Nat.cast_sum]
  field_simp
 unfold meanCell scaled center
 rw[hdens,le_div_iff₀ (by positivity),mul_comm]
 exact hd.residual_bound hm hp (h.proper j hj) hS hD i
theorem account[Infinite E]{L:ℕ}(hl:0<L)(hb:L≤b)(hn:N≤144500)
  (hd:Tested B H b u l S y e f κ)
  (hp:Prior D T y a w r t z)(hS:S⊆T)(hD:∀x∈S,eval (y x) D≠0)
  (hm:Margin B b u l a w S.card f κ ε)
  (hS₀:S.Nonempty)(hh:0<strength B l b u):
  σ≤occupancy a w b u r t z N +
   meanBill (strength B l b u) (charge B l b u b u) (charge B l b u r t)
    (center B l b u a w r t z ε) (density f S.card) (depthBound a r z L) S e:=by
 have h₀:=sum_le_sum (s:=range N) fun j hj=>
  h.layer hl hb hd hp hS hD hm hS₀ hh (mem_range.mp hj)
 rw[sum_add_distrib,←Nat.cast_sum,←Nat.cast_sum] at h₀
 have h₁:=triangle_trim
  (meanCell (strength B l b u) (charge B l b u b u) (charge B l b u r t)
   (center B l b u a w r t z ε) (density f S.card) S e)
  (fun i j=>scaled_pos ..) N (depthBound a r z L) hn
 unfold meanBill occupancy
 exact h.lower.trans (h₀.trans (add_le_add le_rfl h₁))
end Supply
end Aster71.Layers
end
end
end
end
