import ProximityPrize.SubmissionLower.Slateord7_6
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
set_option autoImplicit false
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
 obtain⟨htan,hch⟩:=h.bounds.test h.horiz h.vert h.deg (p:=2130706433) Dp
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
  ((r.c+1:ℚ)/2)*((r.graph:ℚ)/2)^2≤567500000000000/8:=by
 have hh:(r.c+1:ℚ)*r.graph*r.graph≤567500000000000:=by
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
 have h':b.d≤r.x:=hd.trans (le_trans Dp hx)
 have hfee:Tariff B₀ s v₀ ((G.motion d).check d b ι (ν Polynomial.X) n r.x) (r.wt b.d):=
  ⟨h.first.check _ _ _ _ h' h.length,h.second.check _ _ _ _ h' h.length⟩
 have hw:18807<r.x:=by omega
 have hc:=h.rate.charges.2.1
 generalize hδ:(18807:ℕ)=δ₁ at hw hc
 have hcheck:=h.jet.check h.regular rfl b hδ hw.le h.length
 have hs:price r 1*((r.wt b.d:ℚ)/2)≤ ↑(r.x-δ₁:ℕ)*price r 2:=by
  have h₀:price r 2=price r 1*((r.graph:ℚ)/2):=by unfold price;ring
  rw[h₀,mul_left_comm (↑(r.x-δ₁:ℕ):ℚ)]
  apply mul_le_mul_of_nonneg_left _ (le_trans zero_le_one (one_le_price h.rate 1))
  rw[←mul_div_assoc,←Nat.cast_mul]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (by rw[mul_comm];omega))
   (by norm_num)
 exact hh.uniform (d:=3) (l:=r.x-δ₁) (le_trans zero_le_one (one_le_price h.rate 1)) Dp
  le_rfl hp h.dim_eq hf (hfee.allowed (by decide:0<2) h.left h.right)
  (fun z hz=>Ideal.mem_sup_right (hcheck _ hz)) (by omega) hs

theorem count[CharP E 2130706433]:
  (T.card:ℚ)≤567500000000000/8*coeff (B₀.chart E) (Ideal.span {R}) 3*6:=by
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
 omega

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
 omega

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
 | zero=>rw[slice_start Dp,line_edge];norm_num[tri]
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
  exact⟨hv 0 Dp,hv 1 le_rfl⟩
 obtain⟨i,hi,j,hj,hc⟩:=witness hs ht r hu
 have hs':(R S i).Nonempty:=card_pos.mp (row_pos hi)
 have ht':(R T j).Nonempty:=card_pos.mp (row_pos hj)
 have hs'' (e):(L i e).Nonempty:=hs'.image _
 rcases min_choice (row U r (i+j)) (row U r (i+j+1)) with h₀|h₀
 · rw[h₀] at hc
   refine⟨_,_,_,hs'' 0,ht',hh i j 0 Dp,?_⟩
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

theorem plane (ha:0<a) (hb:0<b) (hA:0<A) (hB:0<B)
  (h:c*(A/a+B/b)≤C) (h₁:a+b≤c) :
  A≤C∧4*A*B≤(C-A)^2:=by
 have hm:=mix_aux ha hb hA hB h (by linarith)
 let u:=b*(A/a)
 let v:=a*(B/b)
 have hu:0≤u:=by unfold u;positivity
 have hv:0≤v:=by unfold v;positivity
 have hx:u+v≤C-A:=(add_le_add_left
  (mul_le_mul_of_nonneg_right (show b≤c-a by linarith) (by positivity:0≤A/a)) v).trans hm
 have he:u*v=A*B:=by unfold u v;field_simp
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
 obtain⟨s,t,u,hs',ht',h',he⟩:=h.select Dp hs ht
 exact line (pos hs') (pos ht') (pos hs) (pos ht) he (h'.initial hs' ht').1 (h'.initial hs' ht').2

theorem Tube.quadratic(h:Tube 2 S T U)(hs:S.Nonempty)(ht:T.Nonempty):
  (S.card:ℚ)≤U.card∧4*(S.card:ℚ)*T.card≤((U.card:ℚ)-S.card)^2:=by
 obtain⟨s,t,u,hs',ht',h',he⟩:=h.select Dp hs ht
 exact plane (pos hs') (pos ht') (pos hs) (pos ht) he (h'.linear hs' ht')

theorem Tube.cubic(h:Tube 3 S T U)(hs:S.Nonempty)(ht:T.Nonempty):
  (S.card:ℚ)≤U.card∧27*(S.card:ℚ)^2*T.card≤((U.card:ℚ)-S.card)^3:=by
 obtain⟨s,t,u,hs',ht',h',he⟩:=h.select Dp hs ht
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

theorem contract:
  (P.map ρ).comap ρ=P:=by
 refine le_antisymm ?_ Ideal.le_comap_map
 intro F hF
 obtain⟨ℓ,hℓ⟩:=Module.Projective.exists_dual_eq_one E (one_ne_zero (α:=L))
 have hh:=project_ideal ℓ (P:=P) (R:=ρ F) hF
 have he:=project_smul ℓ 1 F
 rw[one_smul,hℓ,one_smul] at he
 rwa[he] at hh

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
  (T.card:ℚ)≤567500000000000*e:=by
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
variable{B:Box Coord}{a b c d e i j k m n p q r s t u v w:ℕ}

variable{E:Type} [Field E]{H:MvPolynomial Coord E}
open Koala73.Loom

structure Model(B:Box Coord) (H:MvPolynomial Coord E) (b u:ℕ):Prop where
 room:Room B
 prime:Prime H
 degree:weightedTotalDegree B.S H=b
 index:weightedTotalDegree B.T H=u

namespace Model
variable(h:Model B H b u)
include h

theorem frame:H∈B.frame E b u:=
 B.mem_frame.mpr ⟨cap_equiv.mp h.degree.le,cap_equiv.mp h.index.le⟩

theorem size(hb:b≤a)(hu:u≤w):
  (B.size (Ideal.span {H}) a w:ℚ) =
   (B.count a w:ℚ)-B.count (a-b) (w-u):=by
 have hp:=B.size_principal h.prime.ne_zero h.degree h.index (a-b) (w-u)
 rw[Nat.add_sub_of_le hb,Nat.add_sub_of_le hu] at hp
 rw[eq_sub_iff_add_eq]
 exact_mod_cast hp

theorem cubic(a w:ℕ):
  Cubic (fun n=>(B.size (Ideal.span {H}) (B.a*n+a) (B.b*n+w):ℚ))
   (volume B.a B.b b u/6) (mixed B.a B.b b u a w/2+part B.a B.b b u):=by
 let r:=w%6
 let t:=(w+5*u)%6
 refine⟨part1 B.a B.b a w r-part1 B.a B.b ((a:ℚ)-b) ((w:ℚ)-u) t,
  portion a w r-portion ((a:ℚ)-b) ((w:ℚ)-u) t,?_⟩
 filter_upwards [h.room.fit w b u] with n hn
 have hb:b≤B.a*n+a:=by omega
 have hu:u≤B.b*n+w:=by omega
 have hk:6∣B.b*n:=dvd_mul_of_dvd_left h.room.even n
 have he:(B.b*n+w)%6=r:=by
  rw[Nat.add_mod,Nat.mod_eq_zero_of_dvd hk,zero_add,Nat.mod_mod]
 rw[h.size hb hu,count h.room.toStandard (by omega),count h.room.toStandard (by omega),
  he,sub_mod hk hu,Nat.cast_sub hb,Nat.cast_sub hu,Nat.cast_add,Nat.cast_add,Nat.cast_mul,
  Nat.cast_mul]
 exact expand_diff B.a B.b b u a w n r t

theorem leading:coeff (B.chart E) (Ideal.span {H}) 3=volume B.a B.b b u/6:=by
 apply(B.ray (hyper_dim h.prime).le).eq (h.cubic 0 0).leading
 simp[Box.onRay]

theorem cost(a w:ℕ):
  Box.Mixed B (Ideal.span {H}) a w (mixed B.a B.b b u a w/2):=by
 intro n
 have hd:=(h.cubic (n*a) (n*w)).diff (h.cubic 0 0)
 have he:mixed B.a B.b b u (↑(n*a)) (↑(n*w))/2+part B.a B.b b u -
   (mixed B.a B.b b u (↑(0:ℕ)) (↑(0:ℕ))/2+part B.a B.b b u) =
    n*(mixed B.a B.b b u a w /2):=by
  unfold mixed
  push_cast
  ring
 rw[he] at hd
 exact hd.replace (by simp[Box.rise])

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
variable{B:Box Coord}{a b c d e i j k m n p q r s t u v w:ℕ}

variable{E J:Type} [Field E]{F H:MvPolynomial Coord E}
 {T:Finset J}{x:J→ Coord→E}{A C:ℚ}

namespace Model
variable(h:Model B H b u)
include h

theorem law:Law H 3 b u:=by
 obtain⟨h₁,h₂⟩:=B.mem_frame.mp h.frame
 rw[h.room.first] at h₁
 rw[h.room.second] at h₂
 exact⟨total_of_cap h₁,h₂,fun i _=>by fin_cases i<;>decide⟩

theorem portion_bound(hs:B.Scene H T x (fun _=>1) A C)
  (hf:F∉Ideal.span {H})(ht:F∈B.frame E a w):
  ((T.filter (fun z=>eval (x z) F=0)).card:ℚ) ≤
   A*mixed B.a B.b b u a w:=by
 let j:J→ℕ:=fun z=>if eval (x z) F=0 then 1 else 0
 have h₀:∀z∈T,F∈Ideal.span {H}⊔thick (x z) (j z):=by
  intro z _
  apply Ideal.mem_sup_right
  unfold j
  split
  · rw[thick_one,aeval_eq_eval];assumption
  exact in_thick.mpr (fun _ h₀=>by omega)
 have hh:=hs.proper hf ht (h.cost a w) h₀
 have he:(∑z∈T,j z*1:ℕ)=(T.filter (fun z=>eval (x z) F=0)).card:=by
  simp[j,sum_boole]
 rw[he] at hh
 linarith only[hh]

theorem derivative_bound(hs:B.Scene H T x (fun _=>1) A C)
  (hd:pderiv 3 H≠0):
  ((T.filter (fun z=>eval (x z) (pderiv 3 H)=0)).card:ℚ) ≤
   A*mixed B.a B.b b u b u:=by
 have hf:=B.mem_frame.mp h.frame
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

namespace Census.Model
open MvPolynomial
variable{a₀ c₀:ℚ}

theorem graph_count[CharP E 2130706433]
  (hm:Model B₀ R y (v₀+2))
  (hp:PhysicalBase k d ι n)
  (hj:JetData f ι (ν Polynomial.X) d j₀ T 3 n)
  (hr:r.Valid b.d)(hsc:B₀.Scene R T j₀ (fun _=>1) a₀ c₀)
  (hs:s≤19)(hv:0<v₀)(hv':v₀≤3)(hy:y≤ s+1)(hw:v₀≤ s)
  (hd:pderiv 3 R≠0)(hshort:ShortEq k R)
  (h₁:firstCost s v₀≤e)
  (h₂:pderiv 2 (pderiv 3 R)≠0→3≤v₀→secondCost s v₀≤e):
  (T.card:ℚ)≤567500000000000*e+a₀*mixed B₀.a B₀.b y (↑(v₀+2:ℕ)) y (↑(v₀+2:ℕ)):=by
 obtain⟨G,rfl,hb⟩:=graph_decomp hm.law hv hv' hw hy
 let p:=fun z=>eval (j₀ z) (pderiv 3 G.law)=0
 have hh:∀z∈T.filter (fun z=> ¬p z),eval (j₀ z) G.law=0:=by
  intro z hz
  simpa only[thick_one,aeval_eq_eval] using hsc.orders z (mem_filter.mp hz).1
 have ha:∀z∈T.filter (fun z=> ¬p z),eval (j₀ z) G.A≠0:=by
  intro z hz
  rw[←G.pd_law]
  exact(mem_filter.mp hz).2
 have hh':G.a≠0→3≤v₀→secondCost s v₀≤e:=by
  rw[G.pd_law] at h₂
  exact h₂
 have hg:=Graph.regular_count hp (hj.sub (filter_subset _ _) le_rfl)
  hr hb hs (by omega) hh ha hshort h₁ hh'
 have hc:=hm.derivative_bound hsc hd
 rw[←card_filter_add_card_filter_not p,Nat.cast_add,add_comm]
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

theorem Rate.Valid.pole_bound(h:r.Valid b.d):
  ((r.c+1:ℚ)/l)*((↑(r.surface+1240:ℕ):ℚ)/l)≤(89000:ℚ)^2/(l:ℚ)^2:=by
 rw[div_mul_div_comm,pow_two (l:ℚ)]
 apply div_le_div_of_nonneg_right _ (by positivity)
 exact_mod_cast h.pole_product

theorem Rate.Valid.pole_check(h:r.Valid b.d):
  r.wt b.d+21000000≤(r.x-18807)*(r.surface+1240):=by
 exact h.fresh_cost

theorem Rate.Valid.pole_deg(h:r.Valid b.d)(hs:s≤38):
  r.wt b.d*s≤(37236*37236+2*37236)*38:=by
 have hx:=h.bounds.2.2.1
 exact Nat.mul_le_mul ((Nat.sub_le _ _).trans
  (Nat.add_le_add (Nat.mul_le_mul hx hx) (Nat.mul_le_mul_left _ hx))) hs

theorem Heavy.weaker{c:ℚ}(h:Heavy B₀ D T j₀ s v₀ l c (r.surface+1240)):
  Heavy B₀ D T j₀ s v₀ l c r.surface:=by
 refine⟨h.prime,h.dim_eq,h.sites,h.scale,h.left,h.right,h.pos,h.curves,?_⟩
 intro h'
 apply h.excess
 exact cap_mono h' (fun _=>le_rfl) (mul_le_mul_of_nonneg_right
  (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (Nat.cast_le.mpr
   (Nat.le_add_right _ _)) (by positivity)) h.pos) (coeff_nonneg h.dim_eq.le))

theorem Heavy.pole[CharP E 2130706433]
  (h:Heavy B₀ D T j₀ s v₀ l ((r.c+1:ℚ)/l) (r.surface+1240))
  (hr:r.Valid b.d)(hn:2*r.x≤n)
  (hJ:JetData f ι u d j₀ T 3 n)
  (hm:∀z∈T,(scalarMotion d R).Regular d (j₀ z))
  (hs:Speeds B₀ l s v₀)(h₁:(scalarMotion d R).Small B₀.S s)
  (h₂:(scalarMotion d R).Small B₀.T v₀)
  (hv:7≤v₀)(hs':v₀≤ s)(hmax:s≤38)
  (hR:R∈D)(hq:Prime R)(hdeg:R.totalDegree≤20)
  (hsep:pderiv 3 R∉D)
  (hf:(scalarMotion d R).check d b ι u n r.x∉Ideal.span {R}):
  Invariant D T b ι u d j₀ n r B₀ l s v₀ R:=by
 let M₀:=scalarMotion d R
 let Q:=M₀.check d b ι u n r.x
 obtain⟨hb,hx,_,_,_,ht,_⟩:=hr.bounds
 have h':b.d≤r.x:=by omega
 have hfee:Tariff B₀ s v₀ Q (r.wt b.d):=
  ⟨h₁.check _ _ _ _ h' hn,h₂.check _ _ _ _ h' hn⟩
 have hw:18807<r.x:=by omega
 have he:=hr.pole_check
 generalize hδ:(18807:ℕ)=δ₁ at hw he
 have hc:=Motion.controlled h₁ h₂ hm
 have hQ:Still (M₀.differential d) D 21000000 Q:=h.still hfee
  (t:=r.x-δ₁) (by omega) he (hJ.check hm rfl b hδ hw.le hn)
  (fun z hz=>Tangent.thickened (hm z hz).velocity _) hc.deriv
 refine⟨h.weaker,hJ,hR,hsep,hm,h₁,h₂,?_,hQ 0 Dp⟩
 have hzero:Tangent (M₀.differential d) (Ideal.span {R}):=
  Tangent.principal (by unfold M₀;rw[scalar_fixed];exact Ideal.zero_mem _)
 have hT:=hzero.inside ((Ideal.span_singleton_le_iff_mem _).mpr hR)
  (Ideal.mem_span_singleton_self R)
 by_cases hl:affineDegree D≤50300
 · refine Tangent.low h.prime h.dim_eq hq hR hsep (hT 100)
    (p:=2130706433) Dp (by omega) ?_
   intro F hF hF'
   have hh:F.totalDegree≤50300:=by exact_mod_cast hF'.trans hl
   have ht':Tariff B₀ s v₀ F 25150:=by
    constructor
    · rw[hs.first]
      exact(WeightCap.of_total hh).mono (by omega)
    rw[hs.second]
    exact(weight_ordinary (k:=3) (fun i=>by omega) _).mono (by omega)
   exact h.still ht' (t:=1) Dp (by omega)
    (fun z hz=>thick_one.mpr (h.sites z hz _ hF)) hc.samples hc.deriv
 apply Tangent.test h.prime h.dim_eq hq hf (hT 21000000) hQ (p:=2130706433) Dp
 have hd:Q.totalDegree≤(37236*37236+2*37236)*38:=by
  have ht':=hfee.first
  rw[hs.first] at ht'
  exact(total_of_cap ht').trans (hr.pole_deg hmax)
 have hq':(R.totalDegree:ℚ)*Q.totalDegree≤20*((37236*37236+2*37236)*38):=by
  exact_mod_cast Nat.mul_le_mul hdeg hd
 change (R.totalDegree:ℚ)*Q.totalDegree<_
 norm_num
 linarith only[hq',hl]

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

theorem JetData.ambient
  (h:JetData f ι (ν Polynomial.X) d j₀ T 3 n)(hb:PhysicalBase k d ι n)
  (hr:r.Valid b.d)(ht:100000000000000000≤T.card)
  (hq:Prime R)(hdeg:R.totalDegree≤20)(hR:ShortEq k R)
  (hv:∀z∈T,eval (j₀ z) R=0)
  (ha:∀z∈T,eval (j₀ z) (pderiv 3 R)≠0)
  (hW:(scalarMotion d R).Small Fin.val v₀)(hv₀:0<v₀)(hmax:v₀≤11):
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
 obtain⟨F,inst,φ,he,⟨g⟩⟩:=h.assemble rfl hm hr (by omega) hp (by omega) hs ht'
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
  (e:=2*L) (by change L<2*L;linarith)
  (a:=15000000000*(v₀:ℚ)^2*L) (by
   push_cast
   norm_num
   linarith only[show 0<(v₀:ℚ)^2*L by positivity])
 have hu':=hg.mass (RingHom.ker_isPrime φ) hd' Dp
  (fun z hz=>⟨0,regular_three (by rw[←he];exact hs z hz) hG (ha z hz)⟩) hu
  (b:=30000000000000*(v₀:ℚ)^2*L) (by
   norm_num[Nat.factorial]
   linarith only[show 0<(v₀:ℚ)^2*L by positivity])
 rw[←he] at hu'
 have hh:=cap_points (by simp) hs hu'
 have he':(6:ℚ)*L=R.totalDegree:=by
  have hh':=affineDegree_span_singleton hq.ne_zero
  rw[he,affineDegree,show(affineHilbertPolynomial (RingHom.ker φ)).natDegree=3 from hd'] at hh'
  simpa[Nat.factorial,L] using hh'
 have ht'':(100000000000000000:ℚ)≤T.card:=by exact_mod_cast ht
 have hm':(v₀:ℚ)^2*R.totalDegree≤11^2*20:=by
  exact_mod_cast Nat.mul_le_mul (Nat.pow_le_pow_left hmax 2) hdeg
 rw[←he'] at hm'
 norm_num[Nat.factorial] at hh
 linarith only[ht'',hh,hm']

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

theorem JetData.pole_surface[CharP E 2130706433]
  (h:JetData f ι (ν Polynomial.X) d j₀ T 3 n)(hb:PhysicalBase k d ι n)
  (hr:r.Valid b.d)(ht:100000000000000000≤T.card)
  (hq:Prime R)(hR:ShortEq k R)
  (hv:∀z∈T,eval (j₀ z) R=0)
  (ha:∀z∈T,eval (j₀ z) (pderiv 3 R)≠0)
  (hs:Speeds B₀ l s v₀)(hl:l≤49584)(h3:3∣l)
  (hdeg:Law R 3 b₀ w₀)(hi:3∈R.vars)(hmax:b₀≤20)
  (hb₀:2*(b₀-1)≤ s)(hw₀:2*(w₀-3)+1≤v₀)
  (hv₀:7≤v₀)(hv':v₀≤11)(hs':v₀≤ s)(hmax':s≤38):
  RateCap (B₀.chart E) (Ideal.span {R}) T j₀ (fun _=>1) 2 (89000^2/(l:ℚ)^2):=by
 obtain⟨κ₀,hι⟩:=hb.inclusion
 have hf:=h.ambient hb hr ht hq (hdeg.ordinary.trans hmax) hR hv ha
  (hdeg.second (d:=d) hw₀) hs.index hv'
 have h₁:(scalarMotion d R).Small B₀.S s:=
  by rw[hs.first];exact hdeg.first hs.ordinary hb₀
 have h₂:(scalarMotion d R).Small B₀.T v₀:=
  by rw[hs.second];exact hdeg.second hw₀
 have hn:=hb.length
 have hc:=hr.bounds.2.2.2.1
 have hx:=hr.bounds.2.2.1
 have ht':=hr.bounds.2.2.2.2.2.2.2.2.2.1
 have hcurve:=h.curve hdeg hi (p:=2130706433) (by omega) hs hb₀ hw₀ hr (by omega) (by omega)
 refine RateCap.mono ?_ hr.pole_bound
 intro D hD hp hd
 rw[←load_incident]
 let U:=incident D T j₀
 have hu:U⊆T:=incident_sub
 have hsites (z:K) (hz:z∈U):j₀ z∈zeroLocus E D:=(mem_incident.mp hz).2
 have hreg (z:K) (hz:z∈U):(scalarMotion d R).Regular d (j₀ z):=
  (h.aligned z (hu hz)).full_regular (hv z (hu hz)) (ha z (hu hz))
 by_contra hh
 have hH:Heavy B₀ D U j₀ s v₀ l ((r.c+1:ℚ)/l) (r.surface+1240):=
  ⟨hp,hd,hsites,hs.pos,hs.horizontal,hs.vertical,by positivity,
   (hcurve.restrict hD).sub hu,hh⟩
 have hD':=hD (Ideal.mem_span_singleton_self R)
 have hsep:pderiv 3 R∉D:=by
  intro h'
  have he:U.card=0:=card_eq_zero.mpr (eq_empty_of_forall_notMem
   (fun z hz=>ha z (hu hz) (by rw[←aeval_eq_eval];exact hsites z hz _ h')))
  exact hh (load_unit hd (by rw[he,Nat.cast_zero];positivity))
 have hI:=hH.pole hr (by omega) (h.sub hu (le_refl 3)) hreg hs h₁ h₂ hv₀ hs' hmax'
  hD' hq (hdeg.ordinary.trans hmax) hsep hf
 exact hI.closed hι hb.deriv hb.char hr (by omega) hb.upper hs.index hl h3 hs.second
  (fun i=>by rw[hs.first,mul_one];exact(Nat.mul_le_mul_left _ hs').trans hs.horizontal)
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

structure Band(B:Box Coord) (R:MvPolynomial Coord E) (b u s v l:ℕ):Prop extends
  Model B R b u where
 active:3∈R.vars
 small:b≤251
 speed:Speeds B l s v
 scale:l≤49584
 multiple:3∣l
 deg:2*(b-1)≤ s
 indexSpeed:2*(u-3)+1≤v

namespace Band
variable(h:Band B₀ R b₀ u₀ s v₀ l)
include h

theorem derivative:pderiv 3 R≠0:=
 active_partial (h.law.ordinary.trans_lt
  (show b₀<2130706433 by have:=h.small;omega)) h.active

theorem curve(hr:r.Valid b.d)(hn:1074472≤n)
  (hj:JetData f ι u d j₀ T 3 n):
  RateCap (B₀.chart E) (Ideal.span {R}) T j₀ (fun _=>1) 1 (117624/(l:ℚ)):=by
 have hβ:=hr.bounds.2.2.2.2.2.2.2.2.2.1
 have hc:=hr.bounds.2.2.2.1
 have hb:=h.small
 have hl:=h.scale
 refine(hj.curve h.law h.active (p:=2130706433) (by omega) h.speed h.deg
  h.indexSpeed hr (by omega) (by omega)).mono ?_
 exact div_le_div_of_nonneg_right (by exact_mod_cast hr.bounds.2.2.2.2.1) (by positivity)

theorem scene(hr:r.Valid b.d)(hn:1074472≤n)
  (hj:JetData f ι u d j₀ T 3 n)
  (ho:∀z∈T,R∈thick (j₀ z) (w₀ z))(hw:0 < ∑z∈T,w₀ z)
  (ha:0≤a₀)
  (hh:RateCap (B₀.chart E) (Ideal.span {R}) T j₀ (fun _=>1) 2 (a₀/(l:ℚ)^2)):
  B₀.Scene R T j₀ w₀ (a₀/(l:ℚ)^2) (117624/(l:ℚ)):=
 ⟨h.prime,h.room.toStandard,ho,hw,hh,h.curve hr hn hj,by positivity,by positivity⟩

theorem ordinary(hr:r.Valid b.d)(hn:1074472≤n)
  (hj:JetData f ι u d j₀ T 3 n):
  RateCap (B₀.chart E) (Ideal.span {R}) T j₀ (fun _=>1) 2 (117624^2/(l:ℚ)^2):=by
 have hβ:=hr.bounds.2.2.2.2.2.2.2.2.2.1
 have hc:=hr.bounds.2.2.2.1
 have hb:=h.small
 have hl:=h.scale
 exact(hj.surface h.law h.active (p:=2130706433) (by omega) h.speed h.deg h.indexSpeed
  hr (by omega) (by omega)).mono (by rw[div_pow])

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

omit [Infinite E] [CharP E 2130706433] in
theorem frozen(hj:JetData f ι u d j₀ T 3 n)(i:Coord):
  JetData f ι u d (freeze i ∘ j₀) T i n:=by
 have h₀ (z:K):(freeze i ∘ j₀) z 0=j₀ z 0:=by
  simp[freeze]
 refine⟨hj.constant,hj.unit,hj.char,hj.fresh,hj.inside,?_,?_,?_⟩
 · simpa only[h₀] using hj.values
 · intro z hz
   rw[h₀,hj.init _ hz]
 intro z hz j hj'
 simp only[Function.comp_apply,freeze,ite_eq_left hj'.le,
  ite_eq_left (show(⟨j.val+1,by omega⟩:Coord)≤ i from hj')]
 exact hj.aligned _ hz _ (hj'.trans_le (by fin_cases i<;>decide))

omit [Infinite E] [CharP E 2130706433] in
theorem outside(hp:Prime R)(hr:pderiv 3 R=0):
  MvPolynomial.X 3∉Ideal.span {R}:=by
 intro h
 obtain⟨F,he⟩:=Ideal.mem_span_singleton.mp h
 have h₀:=congrArg (pderiv 3) he
 rw[pderiv_X_self,pderiv_mul,hr,zero_mul,zero_add] at h₀
 exact hp.not_unit (isUnit_of_dvd_one ⟨_,h₀⟩)

theorem Model.projected
  (hm:Model B₀ R b₀ u₀)
  (hj:JetData f ι u d j₀ T 3 n)
  (hr:r.Valid b.d)(hn:1074472≤n)
  (hvar:i₀∈R.vars)(ha:active R i₀)(hi:i₀<3)
  (ht:T.Nonempty)(he:∀z∈T,eval (j₀ z) R=0)
  (hs:Speeds B₀ 6 s v₀)(hb:2*(b₀-1)≤ s)(hw:2*(u₀-i₀.val)+1≤v₀)
  (hdeg:b₀≤251):
  (T.card:ℚ)≤(117624/6)^2*mixed B₀.a B₀.b b₀ u₀ 1 3:=by
 have h₀:=frozen hj i₀
 have hl:Law R i₀ b₀ u₀:=⟨hm.law.ordinary,hm.law.index,ha⟩
 have hc:=hr.bounds.2.2.2.1
 have hβ:=hr.bounds.2.2.2.2.2.2.2.2.2.1
 have hchar:b₀<2130706433:=by omega
 have hscene:B₀.Scene R T (freeze i₀ ∘ j₀) (fun _=>1)
   ((117624/6)^2) ((r.c+1:ℚ)/6):=by
  refine⟨hm.prime,hm.room.toStandard,?_,?_,?_,?_,by norm_num,by positivity⟩
  · intro z hz
    rw[thick_one,aeval_eq_eval,Function.comp_apply,kept_value (kept_iff.mpr ha),he _ hz]
  · simpa using card_pos.mpr ht
  · simpa only[Nat.cast_ofNat] using h₀.surface hl hvar hchar hs hb hw hr (by omega) (by omega)
  simpa only[Nat.cast_ofNat] using h₀.curve hl hvar hchar hs hb hw hr (by omega) (by omega)
 have hf:MvPolynomial.X 3∈B₀.frame E 1 3:=by
  rw[B₀.mem_frame,hs.first,hs.second]
  exact⟨WeightCap.var _,WeightCap.var _⟩
 have hh:=hm.portion_bound hscene (outside hm.prime (ha.silent hi)) hf
 simpa[freeze,hi.not_ge] using hh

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
variable{B:Box Coord}{a b c d e i j k m n p q r s t u v w:ℕ}

variable{E:Type} [Field E]{H:MvPolynomial Coord E}
open Koala73.Loom

def idx(H:MvPolynomial Coord E):=weightedTotalDegree Fin.val H

theorem one_weight(H:MvPolynomial Coord E):
  weightedTotalDegree (fun _=>1) H=H.totalDegree:=
 le_antisymm (cap_equiv.mpr (WeightCap.of_total le_rfl))
  (total_of_cap (highest _ _))

theorem idx_le(H:MvPolynomial Coord E):idx H≤3*H.totalDegree:=by
 apply cap_equiv.mpr
 intro z hz
 have he:=le_totalDegree hz
 change z.degree≤H.totalDegree at he
 rw[Finsupp.degree_eq_weight_one,Finsupp.weight_eq_sum] at he
 rw[Finsupp.weight_eq_sum]
 refine(sum_le_sum (g:=fun j=>3*(z j•(1:ℕ))) (fun j _=> ?_)).trans ?_
 · simp only[smul_eq_mul,mul_one,mul_comm 3]
   exact Nat.mul_le_mul_left _ (show j.val≤3 by omega)
 rw[←mul_sum]
 exact Nat.mul_le_mul_left _ he

structure TypeCap(H:MvPolynomial Coord E) (b u:ℕ):Prop where
 prime:Prime H
 degree:H.totalDegree=b
 index:idx H=u

namespace TypeCap
variable(h:TypeCap H b u)
include h

theorem active_last:∃i∈H.vars,active H i:=by
 have hn:=has_variable (Ideal.isPrime_span_singleton_of_prime h.prime).ne_top
  (Ideal.mem_span_singleton_self H) h.prime.ne_zero
 exact⟨_,max'_mem _ hn,fun _ hi=>le_max' _ _ hi⟩

theorem index_le:u≤3*b:=by rw[←h.degree,←h.index];exact idx_le H

theorem degree_pos:0<b:=by
 obtain⟨i,hi,_⟩:=h.active_last
 obtain⟨x,hx,hx'⟩:=coord_term hi
 obtain⟨y,rfl⟩:=lower_term hx'
 have he:=le_totalDegree hx
 change Finsupp.degree (y+Finsupp.single i 1)≤H.totalDegree at he
 rw[map_add,Finsupp.degree_single,h.degree] at he
 omega

theorem mem_index{j:Coord}(hj:j∈H.vars):j.val≤u:=by
 obtain⟨x,hx,hx'⟩:=coord_term hj
 obtain⟨y,rfl⟩:=lower_term hx'
 have he:=(highest Fin.val H) _ hx
 rw[map_add,Finsupp.weight_single,one_smul,←idx,h.index] at he
 omega

theorem model(hB:Room B):Model B H b u:=
 ⟨hB,h.prime,by rw[hB.first,one_weight,h.degree],by rw[hB.second];exact h.index⟩

theorem variable_pos(hu:0<u){i:Coord}(hi:active H i):0< i.val:=by
 by_contra hh
 have he:WeightCap Fin.val 0 H:=by
  intro z hz
  rw[Finsupp.weight_eq_sum]
  exact(sum_eq_zero fun j _=>by
   by_cases h₀:z j=0
   · simp[h₀]
   have hj:=hi j ((mem_vars_iff_mem_support j).mpr ⟨z,hz,Finsupp.mem_support_iff.mpr h₀⟩)
   rw[show j.val=0 by omega,smul_zero]).le
 exact hu.not_ge (h.index.symm.trans_le (cap_equiv.mpr he))

theorem single {J:Type} {T:Finset J} {x:J→ Coord→E}
  (hu:u=0) (hi:Set.InjOn (fun z => x z 0) (T:Set J))
  (he : ∀ z∈T,eval (x z) H=0):T.card≤b:=by
 refine (value_bound (i:=0) (fun j hj => ?_) h.prime.ne_zero hi he).trans_eq h.degree
 have:=h.mem_index hj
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

variable{E L:Type} [Field E][Field L][Algebra E L][IsGalois E L]
 {H D:MvPolynomial Coord E}
 {F G P Q:MvPolynomial Coord L}{x:Coord→E}
 {a:Coord →₀ ℕ}{b u n m:ℕ}
local notation "ρ" => MvPolynomial.map (σ:=Coord) (algebraMap E L)
local notation "Aut" => L ≃ₐ[E] L

def twist(g:Aut):=MvPolynomial.mapEquiv Coord g.toRingEquiv

theorem twist_base(g:Aut)(H:MvPolynomial Coord E):twist g (ρ H)=ρ H:=by
 ext a
 unfold twist
 rw[mapEquiv_apply,coeff_map,coeff_map]
 exact g.commutes _

theorem twist_comp(g h:Aut)(P:MvPolynomial Coord L):
  twist g (twist h P)=twist (h.trans g) P:=by
 ext a
 simp only[twist,mapEquiv_apply,coeff_map]
 rfl

theorem twist_refl(P:MvPolynomial Coord L):twist (AlgEquiv.refl:Aut) P=P:=by
 ext a
 rw[twist,mapEquiv_apply,coeff_map]
 rfl

theorem fixed(h:∀g:Aut,twist g P=P):
  ∃R:MvPolynomial Coord E,ρ R=P:=by
 rw[←Set.mem_range,mem_range_map_iff_coeffs_subset]
 intro c hc
 obtain⟨i,_,rfl⟩:=mem_coeffs_iff.mp hc
 apply(InfiniteGalois.mem_range_algebraMap_iff_fixed (k:=E) (P.coeff i)).mpr
 intro g
 have ht:=congrArg (fun F:MvPolynomial Coord L=>F.coeff i) (h g)
 simp only[twist,mapEquiv_apply,coeff_map] at ht
 exact ht

theorem normalize(hn:P≠0):
  ∃Q:MvPolynomial Coord L,Associated P Q∧ ∃a,Q.coeff a=1:=by
 obtain⟨a,ha⟩:=support_nonempty.mpr hn
 have he:=mem_support_iff.mp ha
 have hu:=(isUnit_iff_ne_zero.mpr (inv_ne_zero he)).map (MvPolynomial.C (σ:=Coord))
 exact⟨P*MvPolynomial.C (P.coeff a)⁻¹,⟨hu.unit,rfl⟩,a,by
  rw[mul_comm,coeff_C_mul,inv_mul_cancel₀ he]⟩

theorem normalized_eq(hp:P.coeff a=1)(hq:Q.coeff a=1)
  (h:Associated P Q):P=Q:=by
 obtain⟨v,rfl⟩:=h
 obtain⟨c,_,hc⟩:=isUnit_iff_eq_C_of_isReduced.mp v.isUnit
 rw[hc,mul_comm,coeff_C_mul,hp,mul_one] at hq
 rw[hc,hq,map_one,mul_one]

theorem fixed_divisor(hp:P.coeff a=1)(h:∀g:Aut,Associated P (twist g P)):
  ∃R:MvPolynomial Coord E,ρ R=P:=by
 apply fixed
 intro g
 refine(normalized_eq hp ?_ (h g)).symm
 rw[twist,mapEquiv_apply,coeff_map,hp,map_one]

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

variable{E L:Type} [Field E][Field L][Algebra E L][IsGalois E L]
 {H D:MvPolynomial Coord E}
 {F G P Q:MvPolynomial Coord L}{x:Coord→E}
 {a:Coord →₀ ℕ}{b u n m:ℕ}
local notation "ρ" => MvPolynomial.map (σ:=Coord) (algebraMap E L)
local notation "Aut" => L ≃ₐ[E] L

def Covers(E:Type)[Field E][Algebra E L](P F:MvPolynomial Coord L):=
 ∀g:L ≃ₐ[E] L,twist g P∣F

theorem Covers.base(h:P∣ρ H):Covers E P (ρ H):=by
 intro g
 simpa only[twist_base] using map_dvd (twist g) h

theorem Covers.move(h:Covers E P F)(g:Aut):Covers E P (twist g F):=by
 intro t
 have hh:=map_dvd (twist g) (h (t.trans g.symm))
 rw[twist_comp,show(t.trans g.symm).trans g=t by ext x;simp] at hh
 exact hh

theorem Covers.left(h:Covers E P F):P∣F:=by
 simpa only[twist_refl] using h (AlgEquiv.refl:Aut)

theorem equal_degree(h:F∣G)(hn:G≠0)(he:G.totalDegree≤F.totalDegree):
  Associated F G:=by
 obtain⟨R,rfl⟩:=h
 rw[totalDegree_mul_of_isDomain (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)] at he
 have ht:=totalDegree_eq_zero_iff_eq_C.mp (show R.totalDegree=0 by omega)
 have h₀:R.coeff 0≠0:=by
  intro hx
  rw[hx,map_zero] at ht
  exact hn (by rw[ht,mul_zero])
 have hu:=isUnit_iff_eq_C_of_isReduced.mpr ⟨_,isUnit_iff_ne_zero.mpr h₀,ht⟩
 exact⟨hu.unit,rfl⟩

theorem Covers.minimal(h:Covers E P F)(hf:F≠0):
  ∃Q:MvPolynomial Coord L,Q≠0∧Covers E P Q ∧
   ∀G,Covers E P G→Q∣G:=by
 letI:GCDMonoid (MvPolynomial Coord L):=UniqueFactorizationMonoid.toGCDMonoid _
 let W (n:ℕ):= ∃Q:MvPolynomial Coord L,Q≠0∧Covers E P Q∧Q.totalDegree=n
 have hx:∃n,W n:=⟨_,F,hf,h,rfl⟩
 obtain⟨Q,hQ,hc,hd⟩:=Nat.find_spec hx
 refine⟨Q,hQ,hc,fun G hg=> ?_⟩
 have hu:=gcd_dvd_left Q G
 have hv:=gcd_dvd_right Q G
 have hn:=ne_zero_of_dvd_ne_zero hQ hu
 have hw:Covers E P (gcd Q G):=fun g=>dvd_gcd (hc g) (hg g)
 have hz:Q.totalDegree≤(gcd Q G).totalDegree:=hd.le.trans
  (Nat.find_min' hx ⟨_,hn,hw,rfl⟩)
 exact(equal_degree hu hQ hz).dvd'.trans hv

theorem Covers.descend(h:Covers E P F)(hf:F≠0):
  ∃R:MvPolynomial Coord E,Covers E P (ρ R) ∧
   ∀G,Covers E P G→ρ R∣G:=by
 obtain⟨Q,hQ,hc,hv⟩:=h.minimal hf
 obtain⟨M,hm,a,ha⟩:=normalize hQ
 have hm':Covers E P M:=fun g=>(hc g).trans hm.dvd
 have hs (G) (hg:Covers E P G):M∣G:=hm.dvd'.trans (hv G hg)
 have hh (g:Aut):Associated M (twist g M):=by
  refine associated_of_dvd_dvd (hs _ (hm'.move g)) ?_
  have hh:=map_dvd (twist g) (hs _ (hm'.move g.symm))
  rwa[twist_comp,show g.symm.trans g=(AlgEquiv.refl:Aut) by ext x;simp,twist_refl] at hh
 obtain⟨R,rfl⟩:=fixed_divisor ha hh
 exact⟨R,hm',hs⟩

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

variable{E L:Type} [Field E][Field L][Algebra E L][IsGalois E L]
 {H D:MvPolynomial Coord E}
 {F G P Q:MvPolynomial Coord L}{x:Coord→E}
 {a:Coord →₀ ℕ}{b u n m:ℕ}
local notation "ρ" => MvPolynomial.map (σ:=Coord) (algebraMap E L)
local notation "Aut" => L ≃ₐ[E] L

theorem reflect_dvd(h:ρ D∣ρ H):D∣H:=by
 by_cases hd:D=0
 · rw[hd,map_zero,zero_dvd_iff] at h
   have h₀:=(map_eq_zero_iff _ (MvPolynomial.map_injective _ (algebraMap E L).injective)).mp h
   exact h₀.symm ▸ dvd_zero _
 obtain⟨Q,hq⟩:=h
 have hn:ρ D≠0:=
  (map_ne_zero_iff _ (MvPolynomial.map_injective _ (algebraMap E L).injective)).mpr hd
 have ht (g:Aut):twist g Q=Q:=by
  have he:=congrArg (twist g) hq
  rw[twist_base,map_mul,twist_base,hq] at he
  exact(mul_left_cancel₀ hn he).symm
 obtain⟨R,rfl⟩:=fixed ht
 rw[←map_mul] at hq
 exact⟨R,MvPolynomial.map_injective _ (algebraMap E L).injective hq⟩

theorem all_conjugates(hH:Prime H)(hp:Prime P)(hd:P∣ρ H)
  (hf:Covers E P F):ρ H∣F:=by
 have hn:=(map_ne_zero_iff (ρ) (MvPolynomial.map_injective _ (algebraMap E L).injective)).mpr
  hH.ne_zero
 obtain⟨R,hc,hm⟩:=(Covers.base hd).descend hn
 have hu:¬ IsUnit R:=fun hh=>hp.not_isUnit (isUnit_of_dvd_unit hc.left (hh.map ρ))
 have hd':=reflect_dvd (hm _ (Covers.base hd))
 have he:=(hH.irreducible.dvd_iff.mp hd').resolve_left hu
 exact(map_dvd ρ he.dvd).trans (hm _ hf)

theorem transitive(hH:Prime H)(hp:Prime P)(hd:P∣ρ H)
  (hq:Prime Q)(hq':Q∣ρ H):∃g:Aut,Associated (twist g P) Q:=by
 obtain⟨R,hr⟩:=hq'
 have hn:=(map_ne_zero_iff (ρ) (MvPolynomial.map_injective _ (algebraMap E L).injective)).mpr
  hH.ne_zero
 have hR:R≠0:=right_ne_zero_of_mul (hr ▸ hn)
 by_contra! ht
 have hc:Covers E P R:=by
  intro g
  have hg:Prime (twist g P):=(MulEquiv.prime_iff _).mpr hp
  have hh:=Covers.base hd g
  rw[hr] at hh
  exact(hg.dvd_or_dvd hh).resolve_left (fun h'=>ht g (hg.associated_of_dvd hq h'))
 have hl:=all_conjugates hH hp hd hc
 obtain⟨W,hw⟩:=hl
 rw[hr,mul_comm Q,mul_assoc] at hw
 exact hq.not_isUnit (isUnit_of_dvd_one ⟨W,mul_left_cancel₀ hR ((mul_one R).trans hw)⟩)

theorem moved(hH:Prime H)(hp:Prime P)(hd:P∣ρ H)(hn:¬Prime (ρ H)):
  ∃g:Aut,¬ P∣twist g P:=by
 by_contra! ht
 have hc:Covers E P P:=fun g=>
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

variable{E L:Type} [Field E][Field L][Algebra E L][IsGalois E L]
 {H D:MvPolynomial Coord E}
 {F G P Q:MvPolynomial Coord L}{x:Coord→E}
 {a:Coord →₀ ℕ}{b u n m:ℕ}
local notation "ρ" => MvPolynomial.map (σ:=Coord) (algebraMap E L)
local notation "Aut" => L ≃ₐ[E] L

theorem prime_through{x:Coord→ L}(h:F≠0)(he:eval x F=0):
  ∃Q:MvPolynomial Coord L,Prime Q∧Q∣F∧eval x Q=0:=by
 induction F using UniqueFactorizationMonoid.induction_on_prime with
 | h₁=>exact False.elim (h rfl)
 | h₂ a ha=>exact False.elim ((ha.map (eval x)).ne_zero he)
 | h₃ a p ha hp ih=>
  rw[map_mul] at he
  rcases mul_eq_zero.mp he with he|he
  · exact⟨p,hp,dvd_mul_right ..,he⟩
  obtain⟨Q,hQ,hd,hx⟩:=ih ha he
  exact⟨Q,hQ,hd.trans (dvd_mul_left ..),hx⟩

def extPoint(L:Type)[Field L][Algebra E L](x:Coord→E):=algebraMap E L ∘ x

theorem eval_base(x:Coord→E)(H:MvPolynomial Coord E):
  eval (extPoint L x) (ρ H)=algebraMap E L (eval x H):=
 (map_eval _ _ _).symm

theorem eval_twist(g:Aut)(x:Coord→E)(P:MvPolynomial Coord L):
  eval (extPoint L x) (twist g P)=g (eval (extPoint L x) P):=by
 have he:g.toRingEquiv.toRingHom ∘ extPoint L x=extPoint L x:=
  funext (fun i=>g.commutes _)
 have h:=map_eval g.toRingEquiv.toRingHom (extPoint L x) P
 rw[he] at h
 exact h.symm

theorem through(hH:Prime H)(hp:Prime P)(hd:P∣ρ H)(hx:eval x H=0):
  eval (extPoint L x) P=0:=by
 have hn:=(map_ne_zero_iff (ρ) (MvPolynomial.map_injective _ (algebraMap E L).injective)).mpr
  hH.ne_zero
 obtain⟨Q,hQ,hq,hx'⟩:=prime_through hn (show eval (extPoint L x) (ρ H)=0
  by rw[eval_base,hx,map_zero])
 obtain⟨g,hg⟩:=transitive hH hp hd hQ hq
 have hz:=map_dvd (eval (extPoint L x)) hg.dvd'
 rw[hx',zero_dvd_iff,eval_twist] at hz
 exact(map_eq_zero_iff g g.injective).mp hz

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

theorem solid(hr:r.Valid b.d)
  (hp:PhysicalBase k d ι n)
  (hj:JetData f ι (ν Polynomial.X) d j₀ T 3 n)
  (hR:PolyBox k m R)(hm:m≤1100000000)
  (haux:∃F,F∉Ideal.span {R}∧F.totalDegree≤7652∧ShortEq k F ∧
   ∀z∈T,eval (j₀ z) F=0):
  RateCap (B₀.chart E) (Ideal.span {R}) T j₀ (fun _=>1) 2 (7709500000/(l:ℚ)^2):=by
 obtain⟨κ₀,hι⟩:=hp.inclusion
 have hn:=hp.length
 have hx:=hr.bounds.2.2.1
 exact hj.solid h.speed hι hp.deriv hp.char hr
  (by omega) hp.upper h.scale h.multiple (h.speed.vertical.trans h.room.flat.le)
  h.law h.deg h.indexSpeed h.active h.small h.prime hR hm haux

theorem pole(hr:r.Valid b.d)
  (hp:PhysicalBase k d ι n)
  (hj:JetData f ι (ν Polynomial.X) d j₀ T 3 n)
  (ht:100000000000000000≤T.card)(hR:ShortEq k R)
  (hv:∀z∈T,eval (j₀ z) R=0)
  (ha:∀z∈T,eval (j₀ z) (pderiv 3 R)≠0)
  (hb:b₀≤20)(hv₀:7≤v₀)(hv':v₀≤11)(hs:v₀≤ s)(hs':s≤38):
  RateCap (B₀.chart E) (Ideal.span {R}) T j₀ (fun _=>1) 2 (89000^2/(l:ℚ)^2):=by
 exact hj.pole_surface hp hr ht h.prime hR hv ha h.speed
  h.scale h.multiple h.law h.active hb h.deg h.indexSpeed hv₀ hv' hs hs'

theorem unit(hr:r.Valid b.d)(hn:1074472≤n)
  (hj:JetData f ι u d j₀ T 3 n)
  (hv:∀z∈T,eval (j₀ z) R=0)(ht:T.Nonempty):
  B₀.Scene R T j₀ (fun _=>1) (117624^2/(l:ℚ)^2) (117624/(l:ℚ)):=by
 apply h.scene hr hn hj _ _ (by norm_num) (h.ordinary hr hn hj)
 · intro z hz
   rw[thick_one,aeval_eq_eval]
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
variable{E J:Type} [Field E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{V:Submodule E (MvPolynomial Coord E)}
 {b u i j m n a w q r t z:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {A C:ℚ}

def Exact(x:Coord→E)(F:MvPolynomial Coord E)(n:ℕ):=
 ∃a,Stem (around x F) a∧a.degree=n

namespace Exact

theorem of_ne(x:Coord→E)(hf:F≠0):∃n,Exact x F n:=by
 obtain⟨a,ha⟩:=Stem.of_ne (around_ne x hf)
 exact⟨_,a,ha,rfl⟩

theorem contact(h:Exact x F n):F∈thick x n:=by
 obtain⟨a,ha,rfl⟩:=h
 exact ha.thick

theorem upper(h:Exact x F n):n≤F.totalDegree:=by
 obtain⟨a,ha,rfl⟩:=h
 exact(le_totalDegree (mem_support_iff.mpr ha.nonzero)).trans (around_degree ..)

theorem order(h:Exact x F n):F∈thick x m↔m≤n:=by
 constructor
 · obtain⟨a,ha,rfl⟩:=h
   exact fun hh=>le_of_not_gt (fun he=>ha.nonzero (in_thick.mp hh _ he))
 exact fun he=>thick_anti x he h.contact

theorem vanishes(h:Exact x F n):eval x F=0↔0<n:=by
 rw[←aeval_eq_eval,←thick_one,h.order]
 rfl

theorem absent(hx:eval x F≠0):Exact x F 0:=by
 obtain⟨n,hn⟩:=of_ne x (show F≠0 by rintro rfl;exact hx (map_zero _))
 exact Nat.eq_zero_of_not_pos (mt hn.vanishes.mpr hx) ▸ hn

theorem regular(hf:eval x F=0)(hd:eval x (pderiv 3 F)≠0):Exact x F 1:=by
 obtain⟨n,hn⟩:=of_ne x (show F≠0 by rintro rfl;exact hd (by rw[map_zero,map_zero]))
 have hpos:=hn.vanishes.mp hf
 have hlt:¬2≤n:=by
  intro he
  apply hd
  rw[←aeval_eq_eval,←thick_one]
  exact partial_thick 3 (hn.order.mpr he)
 rwa[show 1=n by omega]

theorem mul(hf:Exact x F m)(hg:Exact x G n):Exact x (F*G) (m+n):=by
 obtain⟨a,ha,rfl⟩:=hf
 obtain⟨b,hb,rfl⟩:=hg
 exact⟨_,by rw[map_mul];exact ha.mul hb,map_add Finsupp.degree a b⟩

theorem pow(h:Exact x F m)(i:ℕ):Exact x (F^i) (i*m):=by
 induction i with
 | zero=>
  rw[pow_zero,zero_mul]
  exact absent (by rw[map_one];exact one_ne_zero)
 | succ i ih=>
  rw[pow_succ,Nat.succ_mul]
  exact ih.mul h

theorem divide(h:Exact x F m)(hG:F*G∈thick x n):G∈thick x (n-m):=by
 by_cases hg:G=0
 · rw[hg];exact Ideal.zero_mem _
 obtain⟨a,ha⟩:=of_ne x hg
 have he:=(h.mul ha).order.mp hG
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
variable{E J:Type} [Field E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{V:Submodule E (MvPolynomial Coord E)}
 {b u i j m n a w q r t z:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {A C:ℚ}

theorem frame_factor(hf:F*G∈B.frame E a w)(hn:F≠0)(hn':G≠0):
  weightedTotalDegree B.S F≤a∧weightedTotalDegree B.T F≤w ∧
  G∈B.frame E (a-weightedTotalDegree B.S F) (w-weightedTotalDegree B.T F):=by
 obtain⟨h₁,h₂⟩:=B.mem_frame.mp hf
 rw[←cap_equiv,weight_mul _ hn hn'] at h₁ h₂
 exact⟨by omega,by omega,B.mem_frame.mpr ⟨cap_equiv.mp (by omega),cap_equiv.mp (by omega)⟩⟩

theorem factor_small(hf:F*G∈B.frame E a w)(hn:F≠0):
  G∈B.frame E a w:=by
 by_cases he:G=0
 · rw[he];exact Submodule.zero_mem _
 exact B.frame_mono (Nat.sub_le _ _) (Nat.sub_le _ _) (frame_factor hf hn he).2.2

def regular(H:MvPolynomial Coord E)(T:Finset J)(y:J→ Coord→E):=
 T.filter fun z=>eval (y z) (pderiv 3 H)≠0

theorem regular_mass(hm:Model B H b u)(hh:B.Scene H T y (fun _=>1) A C)
  (hd:pderiv 3 H≠0):
  (T.card:ℚ)-A*mixed B.a B.b b u b u≤(regular H T y).card:=by
 have h₀:=hm.derivative_bound hh hd
 have hx:=card_filter_add_card_filter_not (s:=T) (fun z=>eval (y z) (pderiv 3 H)=0)
 change _+(regular H T y).card=_ at hx
 rw[←hx,Nat.cast_add]
 linarith only[h₀]

theorem regular_force(hm:Model B H b u)(hh:B.Scene H T y (fun _=>1) A C)
  (hl:A*mixed B.a B.b b u a w<((z:ℚ)+1)*(regular H T y).card)
  (hf:F∈B.frame E a w)
  (ho:∀x∈regular H T y,F∈thick (y x) j)(hz:z<j):
  H∣F:=by
 by_contra hn
 let v:=fun x=>if eval (y x) (pderiv 3 H)≠0 then j else 0
 have hc (x) (hx:x∈T):F∈Ideal.span {H}⊔thick (y x) (v x):=by
  apply Ideal.mem_sup_right
  unfold v
  split
  · rename_i he
    exact ho _ (mem_filter.mpr ⟨hx,he⟩)
  exact in_thick.mpr (fun _ h=>by omega)
 have h₀:=hh.proper (fun h=>hn (Ideal.mem_span_singleton.mp h)) hf (hm.cost a w) hc
 have he:(∑x∈T,v x*1:ℕ)=j*(regular H T y).card:=by
  simp only[v,mul_one,←sum_filter,sum_const,smul_eq_mul]
  exact mul_comm _ _
 rw[he,Nat.cast_mul] at h₀
 have hi:((z:ℚ)+1)*(regular H T y).card≤j*(regular H T y).card:=by
  exact_mod_cast Nat.mul_le_mul_right _ hz
 linarith only[hl,h₀,hi]

theorem mandatory(hm:Model B H b u)(hh:B.Scene H T y (fun _=>1) A C)
  (hl:A*mixed B.a B.b b u a w<((z:ℚ)+1)*(regular H T y).card)
  (hf:F∈B.frame E a w)
  (ho:∀x∈regular H T y,F∈thick (y x) j):
  H^(j-z)∣F:=by
 induction j generalizing F with
 | zero=>simp
 | succ j ih=>
  by_cases hz:z<j+1
  · obtain⟨G,rfl⟩:=regular_force hm hh hl hf ho hz
    rw[show j+1-z=j-z+1 by omega,pow_succ']
    apply mul_dvd_mul_left
    apply ih (factor_small hf hm.prime.ne_zero)
    intro x hx
    obtain⟨hx₀,hx₁⟩:=mem_filter.mp hx
    have he:=hh.orders x hx₀
    rw[thick_one,aeval_eq_eval] at he
    exact(Exact.regular he hx₁).divide (ho x hx)
  rw[Nat.sub_eq_zero_of_le (by omega:j+1≤z),pow_zero]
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
variable{E J:Type} [Field E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{V:Submodule E (MvPolynomial Coord E)}
 {b u i j m n a w q r t z:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {A C:ℚ}

def flat:=scalarBox 6 1 Dp Dp

theorem flat_standard:flat.Standard:=standard _ _

theorem cap_eq(h:B.Standard)(a w:ℕ):B.frame E a w=flat.frame E a w:=by
 ext F
 rw[B.mem_frame,flat.mem_frame,h.first,h.second,flat_standard.first,flat_standard.second]

theorem flat_mem:F∈flat.frame E a w↔F.totalDegree≤a∧idx F≤w:=by
 rw[flat.mem_frame,flat_standard.first,flat_standard.second,←cap_equiv,←cap_equiv,one_weight,idx]

structure Prior(D:MvPolynomial Coord E) (T:Finset J) (y:J→ Coord→E)
  (a w r t z:ℕ):Prop where
 ne:D≠0
 degree:r≤D.totalDegree
 index:t≤ idx D
 divides:∀{j F},F∈flat.frame E a w→(∀x∈T,F∈thick (y x) j)→D^(j-z)∣F

namespace Prior

theorem none(T:Finset J)(y:J→ Coord→E)(a w z:ℕ):
  Prior 1 T y a w 0 0 z:=
 ⟨one_ne_zero,by omega,by omega,fun _ _=>by simp⟩

theorem narrow(h:Prior D T y a w r t z){a' w' r' t' z':ℕ}
  (ha:a'≤a)(hw:w'≤w)(hr:r'≤r)(ht:t'≤t)(hz:z≤z'):
  Prior D T y a' w' r' t' z':=by
 refine⟨h.ne,hr.trans h.degree,ht.trans h.index,fun {j F} hF he=> ?_⟩
 exact(pow_dvd_pow _ (Nat.sub_le_sub_left hz j)).trans
  (h.divides (flat.frame_mono ha hw hF) he)

theorem two(h:Prior D T y a w r t z){r' t':ℕ}
  (h':Prior G T y a w r' t' z)(hc:IsRelPrime D G):
  Prior (D*G) T y a w (r+r') (t+t') z:=by
 refine⟨mul_ne_zero h.ne h'.ne,?_,?_,?_⟩
 · rw[totalDegree_mul_of_isDomain h.ne h'.ne]
   exact Nat.add_le_add h.degree h'.degree
 · rw[idx,weight_mul _ h.ne h'.ne]
   exact Nat.add_le_add h.index h'.index
 intro j F hF he
 rw[mul_pow]
 exact hc.pow.mul_dvd (h.divides hF he) (h'.divides hF he)

theorem of_model(hm:Model B H b u)(hh:B.Scene H S y (fun _=>1) A C)
  (hd:pderiv 3 H≠0)(hs:S⊆T)
  (hl:A*mixed B.a B.b b u a w <
   ((z:ℚ)+1)*((S.card:ℚ)-A*mixed B.a B.b b u b u)):
  Prior H T y a w b u z:=by
 have hb:=hm.degree
 have hu:=hm.index
 rw[hm.room.first,one_weight] at hb
 rw[hm.room.second] at hu
 refine⟨hm.prime.ne_zero,hb.ge,hu.ge,fun {j F} hF ho=> ?_⟩
 rw[←cap_eq hm.room.toStandard] at hF
 exact mandatory hm hh (hl.trans_le (mul_le_mul_of_nonneg_left
  (regular_mass hm hh hd) (by positivity))) hF (fun x hx=>ho x (hs (mem_filter.mp hx).1))

end Prior
end Aster71.Layers
end
end

end
end
noncomputable section
namespace Aster71.Heavy
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Layers
open scoped Classical
local notation "Coord" => Fin 4
variable{E L J:Type} [Field E][Field L][Algebra E L][CharP E 2130706433]
 {P:Ideal (MvPolynomial Coord E)}{G:MvPolynomial Coord E}{x:Coord→ L}
 {B:Box Coord}{s v l j:ℕ}{c:ℚ}{T:Finset J}{y:J→ Coord→E}
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
theorem thick_generic(h:Heavy B P T y s v l c 49000)(hs:Speeds B l s v)
  (hb:291≤ s)(hv:50≤v)
  (hx:RingHom.ker (aeval x:MvPolynomial Coord E →ₐ[E] L).toRingHom=P)
  (hg:G∈flat.frame E 144500 63000)(hj:j≤144500)
  (hT:∀z∈T,G∈thick (y z) j):
  MvPolynomial.map (algebraMap E L) G∈thick x j:=by
 rw[flat.mem_frame,flat_standard.first,flat_standard.second] at hg
 induction j generalizing G with
 | zero=>
  rw[in_thick]
  intro a ha
  omega
 | succ j ih=>
  have hgP:G∈P:=by
   refine h.contains (k:=1300) ?_ (t:=1) Dp Dp
    (fun z hz=>thick_anti _ (by omega) (hT z hz))
   constructor
   · rw[hs.first];exact hg.1.mono (by omega)
   rw[hs.second];exact hg.2.mono (by omega)
  rw[in_thick]
  intro a ha
  by_cases hz:a=0
  · subst a
    have he:MvPolynomial.map (algebraMap E L) G∈thick x 1:=by
     rw[←hx,RingHom.mem_ker] at hgP
     rw[thick_one,aeval_eq_eval,MvPolynomial.eval_map]
     exact hgP
    exact in_thick.mp he 0 (by simp)
  obtain⟨i,hi⟩:=Finsupp.ne_iff.mp hz
  change a i≠0 at hi
  obtain⟨d,hd⟩:=lower_term (Nat.pos_of_ne_zero hi)
  have had:a.degree=d.degree+1:=by rw[hd,map_add,Finsupp.degree_single]
  have hm:MvPolynomial.map (algebraMap E L) (pderiv i G)∈thick x j:=
   ih ⟨(hg.1.pd i).mono (Nat.sub_le ..),(hg.2.pd i).mono (Nat.sub_le ..)⟩
    (by omega) (fun z hz=>partial_thick i (hT z hz))
  have hc:=in_thick.mp hm d (by omega)
  rw[←pderiv_map,←partial_around,coeff_pderiv,←hd] at hc
  have hn:(d i:L)+1≠0:=by
   have hi':=Finsupp.le_degree i d
   have hne:((d i+1:ℕ):E)≠0:=fun hzero=>
    Nat.not_dvd_of_pos_of_lt (by omega) (by omega) ((CharP.cast_eq_zero_iff E 2130706433 _).mp hzero)
   have hh:=(map_ne_zero (algebraMap E L)).mpr hne
   rw[map_natCast,Nat.cast_add_one] at hh
   exact hh
  exact(mul_eq_zero.mp hc).resolve_right hn

end Aster71.Heavy
end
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
 room:r.wt d+steps≤(r.x-18807)*(r.surface+extra)
 size:steps<2130706433
 positive:0<steps
 tangent:b*((37236*37236+2*37236)*s)≤ steps*83000

def freshRate(b s:ℕ):=if b≤10∧s≤18 then 87923 else if b≤11∧s≤20 then 87949 else if b≤12∧s≤22 then 87978 else if b≤13∧s≤24 then 88010 else if b≤14∧s≤26 then 88044 else if b≤15∧s≤28 then 88081 else if b≤18∧s≤34 then 88207 else if b≤25∧s≤48 then 88630 else if b≤28∧s≤54 then 88869 else if b≤29∧s≤56 then 88963 else if b≤30∧s≤58 then 89068 else if b≤31∧s≤60 then 89177 else if b≤32∧s≤62 then 89289 else if b≤33∧s≤64 then 89404 else if b≤34∧s≤66 then 89523 else if b≤35∧s≤68 then 89645 else if b≤36∧s≤70 then 89771 else if b≤37∧s≤72 then 89900 else if b≤38∧s≤74 then 90033 else 90168

theorem freshRate_floor(b s:ℕ):87923≤freshRate b s:=by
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
   refine⟨2066,31073075,?_,?_,by decide,by decide,?_⟩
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
   refine⟨2236,33144613,?_,?_,by decide,by decide,?_⟩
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
   refine⟨2411,35282975,?_,?_,by decide,by decide,?_⟩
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
   refine⟨2592,37488161,?_,?_,by decide,by decide,?_⟩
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
   refine⟨2778,39760171,?_,?_,by decide,by decide,?_⟩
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
   refine⟨2970,42099004,?_,?_,by decide,by decide,?_⟩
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
   refine⟨3167,44504662,?_,?_,by decide,by decide,?_⟩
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
   refine⟨3370,46977143,?_,?_,by decide,by decide,?_⟩
   · rw[Nat.mul_add]
     omega
   · have h₁:=hr.fresh_cost
     have h₂:=hr.bounds.2.1
     rw[Nat.mul_add] at h₁ ⊢
     omega
   · exact(Nat.mul_le_mul h.1 (Nat.mul_le_mul_left _ h.2)).trans Dp
 rw[if_neg h]
 refine⟨3578,49516448,?_,?_,by decide,by decide,?_⟩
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
 have hw:18807<r.x:=by omega
 have he:=spec.room
 generalize hδ:(18807:ℕ)=δ₁ at hw he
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
