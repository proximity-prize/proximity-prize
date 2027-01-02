-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.Slateord7_7
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.RingTheory.ReesAlgebra
import Mathlib.RingTheory.Ideal.Colon
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.Quotient.Noetherian
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
section
section
/-! Two- and three-dimensional prices for the regular graph. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open Finset abk.Geometry abk.Protocol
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
 {M:aeH E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:aeQ}{W:Coord→ℕ}{l:ℕ}
variable{D:Ideal (MvPolynomial Coord E)}{G:Graph E}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 {i₀:Coord} [Infinite E]
namespace Graph
open MvPolynomial
def agx(r:aeQ)(m:ℕ):=((r.c+1:ℚ)/2)*((r.graph:ℚ)/2)^m
theorem az6(hr:r.Valid b.d)(m:ℕ):95000/2*(64000/2:ℚ)^m≤agx r m:=by
 have hc:(95000:ℚ)≤r.c:=by exact_mod_cast hr.aay.2.2.2.1
 have hg:(64000:ℚ)≤r.graph:=by exact_mod_cast hr.aay.2.2.2.2.2.2.1
 exact mul_le_mul (by linarith) (pow_le_pow_left₀ (by norm_num) (by linarith) _)
  (by positivity) (by positivity)
theorem az3(hr:r.Valid b.d)(m:ℕ):1≤agx r m:=
 le_trans (one_le_mul_of_one_le_of_one_le (by norm_num)
  (one_le_pow₀ (by norm_num))) (az6 hr m)
structure azl(k:Type) [Field k] [Algebra (Polynomial k) E]
  {f:Family}(b:f.Basis)(ι:K →+* E)(d:Derivation ℤ E E)
  (j:K→ Coord→E)(T:Finset K)(n:ℕ)(r:aeQ)(G:Graph E)
  (B:Box Coord)(s v:ℕ)(R:MvPolynomial Coord E):Prop where
 awu:afT k d ι n
 jet:afR f ι (algebraMap (Polynomial k) E Polynomial.X) d j T 2 n
 rate:r.Valid b.d
 aay:G.Bounded s v
 deg:s≤19
 index:v≤4
 azV:B.S=four s
 vert:B.T=three v
 left:2*s≤B.a
 right:2*v≤B.b
 regular:∀z∈T,(G.agt d).Regular d (j z)
 agI:∀z∈T,j z∈zeroLocus E (Ideal.span {R})
 prime:G.Component R
 short:aeU k G.law
namespace azl
variable(h:azl k b ι d j₀ T n r G B₀ s v₀ R)
include h
theorem first:(G.agt d).Small B₀.S s:=by rw[h.azV];exact h.aay.agv d
theorem second:(G.agt d).Small B₀.T v₀:=by rw[h.vert];exact h.aay.index d
theorem length:2*r.x≤n:=by
 have hn:=h.awu.length
 have hx:=h.rate.aay.2.2.1
 omega
theorem curve:
  aeR (B₀.aeX E) (Ideal.span {R}) T j₀ (fun _=>1) 1 ((r.c+1:ℚ)/2):=by
 have hJ:=h.jet
 have H:=(G.agt d).afe h.regular hJ.init hJ.constant hJ.unit hJ.char hJ.ae6
  hJ.inside hJ.inj (by decide:0<2) h.first h.second h.left h.right
 have hh:=h.rate.aay
 have ht:=h.awu.length
 have hv:Set.InjOn (fun z=>eval (j₀ z) ((G.agt d).flow d 0)) (T:Set K):=
  by simpa only[aeH.flow,eval_X,agt] using hJ.values
 have hr:=H.all (I:=Ideal.span {R}) h.rate (by omega) (by omega) hv
 refine hr.mono ?_
 push_cast
 linarith
theorem singular{U:Finset K}(hu:U⊆T)
  (hD:Ideal.span {R}≤D)(hp:D.IsPrime)(hd:dim D=m+1)
  (hh:m=1∨m=2)(ht:1<U.card)
  (hs:∀z∈U,j₀ z∈zeroLocus E D)
  (htan:Tangent ((G.agt d).differential d) D)
  (hch:(G.agt d).check d b ι (ν Polynomial.X) n r.x∈D)
  (hcut:∀I:Ideal (MvPolynomial Coord E),I.IsPrime→I≤D →
   G.eqn∈I→(G.agt d).check d b ι (ν Polynomial.X) n r.x∈I→dim I≤ m+1):
  Cap (load D U j₀ (fun _=>1)) (m+1) (agx r m*coeff (B₀.aeX E) D (m+1)):=by
 have hG:=hD (Ideal.mem_span_singleton.mpr h.prime.factor)
 have hJ:=h.jet.sub hu (le_refl 2)
 have hr (z:K) (hz:z∈U):=h.regular z (hu hz)
 have hv:(G.agt d).differential d (G.agt d).D-
   (G.agt d).D*(G.agt d).R∈D:=by
  rw[G.ayT,sub_right_comm,sub_self,zero_sub]
  exact D.neg_mem hG
 obtain⟨F,inst,φ,rfl,⟨g⟩⟩:=hJ.assemble (M:=G.agt d) rfl hr h.rate h.length hp ht hs htan hv hch
 exact ayZ h.awu g hJ hr h.rate h.aay h.index h.azV h.vert h.left h.right
  hG h.short hs hcut hd hh (az6 h.rate m)
theorem agK[CharP E 2130706433]
  (hf:(G.agt d).check d b ι (ν Polynomial.X) n r.x∉Ideal.span {R}):
  aeR (B₀.aeX E) (Ideal.span {R}) T j₀ (fun _=>1) 2 (agx r 1):=by
 intro D hD hp hd
 rw[←agp]
 let U:=agn D T j₀
 have hu:U⊆T:=ago
 have hs (z:K) (hz:z∈U):j₀ z∈zeroLocus E D:=(agr.mp hz).2
 by_cases ht:U.card≤1
 · exact agq hd (le_trans (by exact_mod_cast ht) (az3 h.rate 1))
 obtain⟨z,hz⟩:=card_pos.mp (show 0<U.card by omega)
 have hA:G.A∉D:=by
  intro hA
  have he:=hs z hz _ hA
  rw[aeval_eq_eval] at he
  exact(h.regular z (hu hz)).unit he
 have hG:=hD (Ideal.mem_span_singleton.mpr h.prime.factor)
 by_contra hh
 have hb:afQ B₀ D U j₀ s v₀ 2 ((r.c+1:ℚ)/2) r.graph:=by
  refine⟨hp,hd,hs,by decide,h.left,h.right,by positivity,(h.curve.restrict hD).sub hu,?_⟩
  simpa[agx,U] using hh
 obtain⟨htan,hch⟩:=h.aay.test h.azV h.vert h.deg (p:=2130706433) (by decide)
  hb h.rate h.length (h.jet.sub hu (le_refl 2)) (fun z hz=>h.regular z (hu hz)) hG hA
  ⟨_,Ideal.isPrime_span_singleton_of_prime h.prime.prime,hD,Ideal.mem_span_singleton.mpr h.prime.factor,hf⟩
 apply hh
 apply h.singular (m:=1) hu hD hp hd (Or.inl rfl) (by omega) hs htan hch
 intro I hi hi' hg hF
 exact axv h.prime.prime (h.prime.minimal I hi (fun e=>hA (hi' e)) hg) hf hF
end azl
end Graph
end aaa
end
end
section
namespace aaa.Graph
theorem az7{d:ℕ}{r:aeQ}(hr:r.Valid d):
  ((r.c+1:ℚ)/2)*((r.graph:ℚ)/2)^2≤570000000000000/8:=by
 have hh:(r.c+1:ℚ)*r.graph*r.graph≤570000000000000:=by
  exact_mod_cast hr.af7.2.2.2.1
 linarith only[hh]
end aaa.Graph
end
section
/-! A global sample bound for a linear regular graph. The remaining
coefficient is the ordinary Hilbert coefficient in the doubled tile. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open Finset abk.Geometry abk.Protocol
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
 {M:aeH E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:aeQ}{W:Coord→ℕ}{l:ℕ}
variable{D:Ideal (MvPolynomial Coord E)}{G:Graph E}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 {i₀:Coord} [Infinite E]
namespace Graph
open MvPolynomial
namespace azl
variable(h:azl k b ι d j₀ T n r G B₀ s v₀ R)
include h
theorem dim_eq:dim (Ideal.span {R})=3:=by
 have hd:=natDegree_affineHilbertPolynomial_span_singleton_add_one h.prime.prime.ne_zero
  (Ideal.isPrime_span_singleton_of_prime h.prime.prime).ne_top
 rw[Nat.card_eq_fintype_card,Fintype.card_fin] at hd
 exact Nat.succ.inj hd
theorem volume[CharP E 2130706433]:
  Cap (load (Ideal.span {R}) T j₀ (fun _=>1)) 3
   (agx r 2*coeff (B₀.aeX E) (Ideal.span {R}) 3):=by
 have hp:=Ideal.isPrime_span_singleton_of_prime h.prime.prime
 by_cases ht:T.card≤1
 · exact agq h.dim_eq (le_trans (by exact_mod_cast ht) (az3 h.rate 2))
 by_cases hf:(G.agt d).check d b ι (ν Polynomial.X) n r.x∈Ideal.span {R}
 · apply h.singular (m:=2) (Subset.refl T) le_rfl hp h.dim_eq (Or.inr rfl)
    (by omega) h.agI (h.prime.fixed d) hf
   intro I hi _ he _
   have hh:G.eqn≠0:=by
    intro hh
    apply h.prime.unit
    rw[←G.azb,hh,map_zero];exact Ideal.zero_mem _
   exact axu hi hh he
 have hh:=h.agK hf
 obtain⟨hd,hx,_⟩:=h.rate.aay
 have h':b.d≤r.x:=hd.trans (le_trans (by decide) hx)
 have hfee:af2 B₀ s v₀ ((G.agt d).check d b ι (ν Polynomial.X) n r.x) (r.wt b.d):=
  ⟨h.first.check _ _ _ _ h' h.length,h.second.check _ _ _ _ h' h.length⟩
 have hw:18836<r.x:=by omega
 have hc:=h.rate.af7.2.1
 generalize hδ:(18836:ℕ)=δ₁ at hw hc
 have hcheck:=h.jet.check h.regular rfl b hδ hw.le h.length
 have hs:agx r 1*((r.wt b.d:ℚ)/2)≤ ↑(r.x-δ₁:ℕ)*agx r 2:=by
  have h₀:agx r 2=agx r 1*((r.graph:ℚ)/2):=by unfold agx;ring
  rw[h₀,mul_left_comm (↑(r.x-δ₁:ℕ):ℚ)]
  apply mul_le_mul_of_nonneg_left _ (le_trans zero_le_one (az3 h.rate 1))
  rw[←mul_div_assoc,←Nat.cast_mul]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (by rw[mul_comm];omega))
   (by norm_num)
 exact hh.uniform (d:=3) (l:=r.x-δ₁) (le_trans zero_le_one (az3 h.rate 1)) (by decide)
  le_rfl hp h.dim_eq hf (hfee.allowed (by decide:0<2) h.left h.right)
  (fun z hz=>Ideal.mem_sup_right (hcheck _ hz)) (by omega) hs
theorem count[CharP E 2130706433]:
  (T.card:ℚ)≤570000000000000/8*coeff (B₀.aeX E) (Ideal.span {R}) 3*6:=by
 apply le_trans (apS (d:=3) (by simp) h.agI h.volume)
 rw[show Nat.factorial 3=6 by decide,Nat.cast_ofNat]
 exact mul_le_mul_of_nonneg_right
  (mul_le_mul_of_nonneg_right (az7 h.rate) (amq h.dim_eq.le)) (by norm_num)
end azl
end Graph
end aaa
end
end
section
/-! Degree boxes before and after passing to the quotient of a
polynomial ring. The two caps may be translated independently. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open MvPolynomial Finset Filter Module abk.Geometry abk.agR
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
theorem azZ:F∈B.frame E a b↔abo B.S a F∧abo B.T b F:=by
 rw[frame,mem_restrictSupport_iff]
 exact⟨fun h=>⟨fun _ hx=>(h hx).1,fun _ hx=>(h hx).2⟩,
  fun h x hx=>⟨h.1 _ hx,h.2 _ hx⟩⟩
theorem az0:u∈B.view P a b↔ ∃F∈B.frame E a b,Ideal.Quotient.mk P F=u:=Iff.rfl
theorem azR(ha:a≤c)(hb:b≤d):B.frame E a b≤B.frame E c d:=
 restrictSupport_mono E (fun _ h=>⟨h.1.trans ha,h.2.trans hb⟩)
theorem ah8(ha:a≤c)(hb:b≤d):B.view P a b≤B.view P c d:=
 Submodule.map_mono (B.azR ha hb)
theorem azS(hf:F∈B.frame E a b)(hg:G∈B.frame E c d):
  F*G∈B.frame E (a+c) (b+d):=by
 obtain⟨h₁,h₂⟩:=(B.azZ).mp hf
 obtain⟨h₃,h₄⟩:=(B.azZ).mp hg
 exact(B.azZ).mpr ⟨h₁.mul h₃,h₂.mul h₄⟩
theorem aAs(hu:u∈B.view P a b)(hv:v∈B.view P c d):
  u*v∈B.view P (a+c) (b+d):=by
 obtain⟨F,hF,rfl⟩:=(B.az0).mp hu
 obtain⟨G,hG,rfl⟩:=(B.az0).mp hv
 exact B.az0.mpr ⟨_,B.azS hF hG,map_mul _ _ _⟩
theorem azy{x:σ →₀ ℕ}(h:x∈B.region a b):x.degree≤a:=by
 rw[Finsupp.degree_eq_weight_one]
 refine le_trans ?_ h.1
 rw[Finsupp.weight_eq_sum,Finsupp.weight_eq_sum]
 exact sum_le_sum fun i _=>Nat.mul_le_mul_left _ (B.positive i)
instance azN:Fintype (B.region a b):=Set.Finite.fintype
 ((Finsupp.finite_of_degree_le a).subset (fun _ h=>B.azy h))
def count(a b:ℕ):=Fintype.card (B.region a b)
instance azP:FiniteDimensional E (B.frame E a b):=
 Module.Finite.of_basis (basisRestrictSupport E _)
instance ah6:FiniteDimensional E (B.view P a b):=by
 rw[view]
 infer_instance
theorem azT(E:Type)[Field E](a b:ℕ):
  finrank E (B.frame E a b)=B.count a b:=
 finrank_eq_card_basis (basisRestrictSupport E _)
theorem az2(E:Type)[Field E](a b:ℕ):(1:MvPolynomial σ E)∈B.frame E a b:=
 B.azZ.mpr ⟨abo.one.mono (Nat.zero_le _),abo.one.mono (Nat.zero_le _)⟩
theorem az4(P:Ideal (MvPolynomial σ E))(a b:ℕ):
  (1:MvPolynomial σ E ⧸ P)∈B.view P a b:=
 B.az0.mpr ⟨_,B.az2 E a b,map_one _⟩
private theorem az1(E W:Type)[Field E][AddCommGroup W][Module E W]
  [FiniteDimensional E W][Nontrivial W]:0<Module.finrank E W:=Module.finrank_pos
theorem size_pos(hp:P.IsPrime)(a b:ℕ):0<B.size P a b:=by
 let _:=hp
 let _:Nontrivial (B.view P a b):=⟨⟨⟨1,B.az4 _ _ _⟩,0,
  fun e=>one_ne_zero (congrArg Subtype.val e)⟩⟩
 exact az1 E _
end Box
end aaa
end
end
section
/-! A common nested-sum description for the scalar and graph
boxes. It can also count independent constraints over a point. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aae
open Finset Filter MvPolynomial abk.Geometry abk.Geometry.anM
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
 rw[hS,hT,an7,aoL] at h
 have hr:x.val 3≤b/q:=(Nat.le_div_iff_mul_le hq).mpr (by rw[mul_comm];omega)
 exact⟨⟨x.val 3,by omega⟩,⟨x.val 2,by dsimp only;omega⟩,
  ⟨x.val 1,by dsimp only;omega⟩,⟨x.val 0,by dsimp only;omega⟩⟩
def akM(hS:B.S=four p)(hT:B.T=three q)(hq:0<q)
  (y:chain p q a b):B.region a b:=by
 obtain⟨r,k,j,i⟩:=y
 refine⟨vec i.val j.val k.val r.val,?_⟩
 change Finsupp.weight B.S _≤a∧Finsupp.weight B.T _≤b
 rw[hS,hT,an7,aoL]
 change i.val+j.val+k.val+p*r.val≤a∧j.val+2*k.val+q*r.val≤b
 have hr:=(Nat.le_div_iff_mul_le hq).mp (Nat.le_of_lt_succ r.isLt)
 rw[mul_comm] at hr
 omega
def azq(hS:B.S=four p)(hT:B.T=three q)(hq:0<q)(a b:ℕ):
  B.region a b ≃ chain p q a b where
 toFun:=read hS hT hq
 invFun:=akM hS hT hq
 left_inv:=by
  intro x
  apply Subtype.ext
  ext i
  fin_cases i<;>rfl
 right_inv:=by rintro ⟨r,k,j,i⟩;rfl
def weights{M:Type} [AddCommMonoid M](p q a b:ℕ)(f:Vec→M):=
 ∑r∈range (b/q+1), ∑k∈range ((b-q*r)/2+1),
  ∑j∈range (b-q*r-2*k+1), ∑i∈range (a+1-(p*r+k+j)),f (vec i j k r)
theorem aAc{M:Type} [AddCommMonoid M]
  (hS:B.S=four p)(hT:B.T=three q)(hq:0<q)
  (a b:ℕ)(f:Vec→M):
  (∑x:B.region a b,f x.val)=weights p q a b f:=by
 rw[←Equiv.sum_comp (azq hS hT hq a b).symm]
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
theorem azx(hS:B.S=four p)(hT:B.T=three q)(hq:0<q)
  (a b:ℕ):B.count a b=raw p q a b:=by
 simpa only[weights,raw,sum_const,card_range,card_univ,smul_eq_mul,mul_one,Box.count]
  using aAc hS hT hq a b (fun _=>(1:ℕ))
end aaa.aae
end
end
section
/-! Peel off one horizontal layer of a box and one diagonal
layer of a slice. Both reductions also hold at the truncated endpoints. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aae
open Finset Filter MvPolynomial abk.Geometry abk.Geometry.anM
open scoped Classical
local notation "Coord" => Fin 4
variable{B:Box Coord}{a b c d e i j k m n p q r s t u v w:ℕ}
def line(a b:ℕ):= ∑j∈range (b+1),(a+1-j)
def slice(a b:ℕ):= ∑k∈range (b/2+1), ∑j∈range (b-2*k+1),(a+1-(k+j))
theorem aAa(h:b<q)(p a:ℕ):raw p q a b=slice a b:=by
 simp[raw,slice,Nat.div_eq_of_lt h]
theorem aAb(hq:0<q)(p a b:ℕ):
  raw p q (a+p) (b+q)=slice (a+p) (b+q)+raw p q a b:=by
 unfold raw
 rw[show(b+q)/q+1=b/q+1+1 by rw[Nat.add_div_right _ hq],sum_range_succ',add_comm]
 simp only[Nat.mul_succ,Nat.add_sub_add_right,mul_zero,Nat.sub_zero,zero_add]
 congr 1
 refine sum_congr rfl fun r _=>sum_congr rfl fun k _=>sum_congr rfl fun j _=> ?_
 omega
theorem aAl(h:b<2)(a:ℕ):slice a b=line a b:=by
 simp[slice,line,Nat.div_eq_of_lt h]
theorem aAm(a b:ℕ):
  slice (a+1) (b+2)=line (a+1) (b+2)+slice a b:=by
 unfold slice
 rw[show(b+2)/2+1=b/2+1+1 by omega,sum_range_succ',add_comm]
 simp only[Nat.mul_succ,Nat.add_sub_add_right,mul_zero,Nat.sub_zero,zero_add]
 congr 1
 refine sum_congr rfl fun k _=>sum_congr rfl fun j _=> ?_
 omega
theorem aij(h:b≤a):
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
end aaa.aae
end
end
section
/-! The three-coordinate slice and the three periodic
coefficients in the four-coordinate count. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aae
open Finset Filter MvPolynomial abk.Geometry abk.Geometry.anM
open scoped Classical
local notation "Coord" => Fin 4
variable{B:Box Coord}{a b c d e i j k m n p q r s t u v w:ℕ}
def tri(a b r:ℚ):=(a+1-b/2)*((b+2)^2-r)/4
theorem slice_eq(h:b≤a):
  (slice a b:ℚ)=tri a b (b%2:ℕ):=by
 induction b using Nat.strong_induction_on generalizing a with
 | ind b ih=>
  by_cases hb:b<2
  · rw[aAl hb,aij h]
    interval_cases b<;>norm_num[tri]<;>ring
  obtain⟨b,rfl⟩:∃t,b=t+2:=⟨b-2,by omega⟩
  obtain⟨a,rfl⟩:∃t,a=t+1:=⟨a-1,by omega⟩
  rw[aAm,Nat.cast_add,aij h,ih b (by omega) (by omega),Nat.add_mod_right]
  unfold tri
  push_cast
  ring
def azu:ℕ→ℚ
 | 0=>864 | 1=>660 | 2=>672 | 3=>756 | 4=>768 | _=>564
def azv:ℕ→ℚ
 | 0=>360 | 1=>446 | 2=>424 | 3=>414 | 4=>392 | _=>478
def azw:ℕ→ℚ
 | 0=>864 | 1=>655 | 2=>608 | 3=>783 | 4=>736 | _=>527
def quartic(a b:ℚ):=
 (a*(24*b^3+252*b^2+792*b)-11*b^4-94*b^3-132*b^2)/864
def aos(a b:ℚ)(r:ℕ):=
 quartic a b+(a*azu r+b*azv r+azw r)/864
theorem coefficients(r:ℕ)(h:r<6):
  azu ((r+3)%6)-azu r=108-216*(((r+3)%2:ℕ):ℚ) ∧
  azv ((r+3)%6)-azv r= -54+108*(((r+3)%2:ℕ):ℚ) ∧
  azu ((r+3)%6)+3*azv ((r+3)%6)+azw ((r+3)%6)-azw r =
   2025-108*(((r+3)%2:ℕ):ℚ):=by
 interval_cases r<;>norm_num[azu,azv,azw]
end aaa.aae
end
end
section
/-! The increase of the three-coordinate count at an adjacent
index. The formula remains valid one step beyond the diagonal. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aae
open Finset Filter MvPolynomial abk.Geometry abk.Geometry.anM
open scoped Classical
local notation "Coord" => Fin 4
variable{B:Box Coord}{a b c d e i j k m n p q r s t u v w:ℕ}
theorem azY(a:ℕ):
  (line a (a+1):ℚ)=((a:ℚ)+2)*(a+1-((a:ℚ)+1)/2):=by
 have h:line a (a+1)=line a a:=by
  rw[line,line,sum_range_succ,Nat.sub_self,add_zero]
 rw[h,aij (le_refl _)]
 ring
theorem aAj(h:b≤a+1):
  (slice a b:ℚ)=tri a b (b%2:ℕ):=by
 rcases (show b≤a∨b=a+1 by omega) with hh|rfl
 · exact slice_eq hh
 cases a with
 | zero=>rw[aAl (by decide),azY];norm_num[tri]
 | succ a=>
  rw[aAm,Nat.cast_add,azY,slice_eq (le_refl _),show(a+1+1)%2=a%2 by omega]
  unfold tri
  push_cast
  ring
theorem aAk(h:b≤a):
  ((4*(a:ℚ)*b-3*(b:ℚ)^2)/8) ≤
   (slice a (b+1):ℚ)-slice a b:=by
 rw[aAj (Nat.add_le_add_right h 1),slice_eq h,Nat.cast_add,Nat.cast_one]
 have ha:(b:ℚ)≤a:=by exact_mod_cast h
 unfold tri
 rcases (show b%2=0∧(b+1)%2=1∨b%2=1∧(b+1)%2=0 by omega) with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;>
  rw[h₁,h₂,Nat.cast_zero,Nat.cast_one]<;>nlinarith
theorem aAi(h:b≤a):(slice a b:ℚ)≤tri a b 0:=by
 rw[slice_eq h]
 unfold tri
 have h₁:(b:ℚ)≤a:=by exact_mod_cast h
 have h₂:0≤(a:ℚ)+1-(b:ℚ)/2:=by linarith
 exact div_le_div_of_nonneg_right
  (mul_le_mul_of_nonneg_left (sub_le_sub_left (Nat.cast_nonneg _) _) h₂) (by norm_num)
end aaa.aae
end
end
section
/-! The two-cap filtration sampled along the tile ray has exactly the
Hilbert function of the tile embedding. This identifies all leading coefficients. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open MvPolynomial Finset Filter Module abk.Geometry abk.agR
open scoped Classical Pointwise
variable{E σ:Type} [Field E][Fintype σ]{P I:Ideal (MvPolynomial σ E)}
 {a b c d e n m l:ℕ}{F G H:MvPolynomial σ E}
 {u v:MvPolynomial σ E ⧸ P}
 {V:Submodule E (MvPolynomial σ E)}
 {U D:Submodule E (MvPolynomial σ E ⧸ P)}
namespace Box
variable(B:Box σ)
theorem aAo{w:σ→ℕ}(hw:∀i:B.anL 1,Finsupp.weight w i.val≤a)
  {f:MvPolynomial (B.anL 1) E}(h:f.totalDegree≤n):
  abo w (a*n) ((B.aeX E).afH f):=by
 have h':=(abo.acJ h).scale a
 refine h'.substitute (B.aeX E).afH.toRingHom ?_ ?_
 · intro c
   change abo w 0 ((B.aeX E).afH (C c))
   rw[show(B.aeX E).afH (C c)=C c from (B.aeX E).afH.commutes _]
   exact abo.const _
 intro i
 change abo w (a*1) ((B.aeX E).afH (MvPolynomial.X i))
 rw[B.aoN,mul_one]
 intro j hj
 rw[support_monomial,ite_eq_right one_ne_zero,mem_singleton] at hj
 rw[hj]
 exact hw i
theorem aAr(P:Ideal (MvPolynomial σ E))(n:ℕ):
  B.view P (B.a*n) (B.b*n) =
   (quotientDegreeLE ((B.aeX E).pull P) n).map ((B.aeX E).factor P).toLinearMap:=by
 ext u
 rw[B.az0]
 constructor
 · rintro ⟨F,hF,rfl⟩
   obtain⟨h₁,h₂⟩:=B.azZ.mp hF
   obtain⟨G,hG,rfl⟩:=B.lift h₁ h₂
   exact⟨_,mk_mem_quotientDegreeLE hG,rfl⟩
 rintro ⟨v,hv,rfl⟩
 obtain⟨F,hF,rfl⟩:=mem_quotientDegreeLE.mp hv
 refine⟨_,B.azZ.mpr ⟨B.aAo (fun i=> ?_) hF,B.aAo (fun i=> ?_) hF⟩,rfl⟩
 · simpa using i.property.1
 · simpa using i.property.2
theorem aAf(P:Ideal (MvPolynomial σ E))(n:ℕ):
  B.size P (B.a*n) (B.b*n)=affineHilbertFunction ((B.aeX E).pull P) n:=by
 rw[size,B.aAr]
 exact(Submodule.equivMapOfInjective ((B.aeX E).factor P).toLinearMap
  ((B.aeX E).amF P).1 _).finrank_eq.symm
theorem aAg(P:Ideal (MvPolynomial σ E)):
  ∀ᶠ n:ℕ in atTop,(affineHilbertPolynomial ((B.aeX E).pull P)).eval (n:ℚ) =
   (B.size P (B.a*n) (B.b*n):ℚ):=by
 simp_rw [B.aAf]
 exact eventually_eval_affineHilbertPolynomial _
end Box
end aaa
end
end
section
/-! Exact rank loss modulo a hypersurface. Multiplying by its equation
adds both weighted total degrees, including when one weight is zero. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open MvPolynomial Finset Filter Module abk.Geometry abk.agR
open scoped Classical Pointwise
variable{E σ:Type} [Field E][Fintype σ]{P I:Ideal (MvPolynomial σ E)}
 {a b c d e n m l:ℕ}{F G H:MvPolynomial σ E}
 {u v:MvPolynomial σ E ⧸ P}
 {V:Submodule E (MvPolynomial σ E)}
 {U D:Submodule E (MvPolynomial σ E ⧸ P)}
theorem azM{E M N:Type} [Field E][AddCommGroup M][AddCommGroup N]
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
theorem azO(h:F*G∈B.frame E (a+c) (b+d))(hF:F≠0)
  (hS:weightedTotalDegree B.S F=a)(hT:weightedTotalDegree B.T F=b):
  G∈B.frame E c d:=by
 by_cases hG:G=0
 · rw[hG];exact Submodule.zero_mem _
 obtain⟨hs,ht⟩:=B.azZ.mp h
 rw[←agS,aia _ hF hG,hS] at hs
 rw[←agS,aia _ hF hG,hT] at ht
 exact B.azZ.mpr ⟨agS.mp (by omega),agS.mp (by omega)⟩
theorem azQ(hF:F≠0)(hS:weightedTotalDegree B.S F=a)
  (hT:weightedTotalDegree B.T F=b)(c d:ℕ):
  B.frame E (a+c) (b+d)⊓LinearMap.ker
   (Ideal.Quotient.mkₐ E (Ideal.span {F})).toLinearMap =
   (B.frame E c d).map (LinearMap.mul E _ F):=by
 have h:F∈B.frame E a b:=
  B.azZ.mpr ⟨agS.mp hS.le,agS.mp hT.le⟩
 ext G
 rw[Submodule.mem_inf,LinearMap.mem_ker]
 change G∈_∧Ideal.Quotient.mk _ G=0↔_
 rw[Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]
 constructor
 · rintro ⟨hg,L,rfl⟩
   exact⟨L,B.azO hg hF hS hT,rfl⟩
 rintro ⟨L,hL,rfl⟩
 exact⟨B.azS h hL,L,rfl⟩
theorem aAh(hF:F≠0)(hS:weightedTotalDegree B.S F=a)
  (hT:weightedTotalDegree B.T F=b)(c d:ℕ):
  B.size (Ideal.span {F}) (a+c) (b+d)+B.count c d=B.count (a+c) (b+d):=by
 have h:=azM (Ideal.Quotient.mkₐ E (Ideal.span {F})).toLinearMap
  (B.frame E (a+c) (b+d))
 rw[B.azQ hF hS hT,
  (Submodule.equivMapOfInjective (LinearMap.mul E _ F)
   (fun _ _ he=>mul_left_cancel₀ hF he) _).finrank_eq.symm,
  B.azT,B.azT] at h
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
  obtain⟨hs,ht⟩:=B.azZ.mp hg
  rw[←agS,aia _ hF hQ] at hs ht
  omega
 have h':=azM L (B.frame E a b)
 rw[hm,finrank_bot,add_zero,B.azT] at h'
 exact h'
end Box
end aaa
end
end
section
/-! A lower estimate for the extra index column, and the
associated upper estimate for a graph quotient. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aae
open Finset Filter MvPolynomial abk.Geometry abk.Geometry.anM
open scoped Classical
local notation "Coord" => Fin 4
variable{B:Box Coord}{a b c d e i j k m n p q r s t u v w:ℕ}
def shell(s v:ℚ):=(4*s*v-3*v^2)/24
theorem aAe(hs:v≤ s):0≤ shell s v:=by
 have he:(v:ℚ)≤ s:=by exact_mod_cast hs
 unfold shell
 nlinarith
theorem az9(hv:1<v)(hs:v≤ s)(n:ℕ):
  shell s v*(n:ℚ)^3≤(raw s v (s*n) (v*n+1):ℚ)-raw s v (s*n) (v*n):=by
 induction n with
 | zero=>
  rw[mul_zero,mul_zero,zero_add,aAa hv,aAa (by omega),
   aAj (le_refl _),slice_eq (le_refl _)]
  norm_num[tri]
 | succ n ih=>
  have hh:=aAk (Nat.mul_le_mul_right (n+1) hs)
  have h₁:=mul_le_mul_of_nonneg_left
   (show((n:ℚ)+1)^3-(n:ℚ)^3≤3*((n:ℚ)+1)^2 by
    linarith only[(show(0:ℚ)≤n by positivity)]) (aAe hs)
  rw[Nat.mul_succ,Nat.mul_succ,add_right_comm _ v 1,aAb (by omega),aAb (by omega),
   add_right_comm _ 1 v]
  simp only[Nat.cast_succ,Nat.cast_add,Nat.cast_one]
  rw[Nat.mul_succ,Nat.mul_succ,Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_mul] at hh
  unfold shell at *
  linarith only[ih,hh,h₁]
variable{E:Type} [Field E]{F H:MvPolynomial Coord E}
theorem azI(hF:F≠0)(hf:H∣F)(h:F∈B.frame E a b)(c d:ℕ):
  B.size (Ideal.span {H}) (a+c) (b+d)+B.count c d≤B.count (a+c) (b+d):=by
 have hk:(B.frame E c d).map (LinearMap.mul E _ F) ≤
   B.frame E (a+c) (b+d)⊓LinearMap.ker (Ideal.Quotient.mkₐ E (Ideal.span {H})).toLinearMap:=by
  rintro _ ⟨G,hG,rfl⟩
  exact⟨B.azS h hG,Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr
   (dvd_mul_of_dvd_left hf _))⟩
 have hl:=Submodule.finrank_mono hk
 rw[(Submodule.equivMapOfInjective (LinearMap.mul E _ F)
  (fun _ _ he=>mul_left_cancel₀ hF he) _).finrank_eq.symm,B.azT] at hl
 rw[←B.azT E (a+c),←azM (Ideal.Quotient.mkₐ E (Ideal.span {H})).toLinearMap]
 exact Nat.add_le_add_left hl _
end aaa.aae
end
end
section
/-! Avoiding a finite family of primes suffices for multiplication by a
general section to have kernel annihilated by a power of the base ideal. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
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
theorem azD(hp:¬ I.IsPrime)(ht:I≠ ⊤):
  ∃f,I<I⊔Ideal.span {f}∧I<I.colon {f}:=by
 have hn:∃f g,f*g∈I∧f∉I∧g∉I:=by
  by_contra! h
  exact hp ⟨ht,fun {f g} hm=>or_iff_not_imp_left.mpr (h f g hm)⟩
 obtain⟨f,g,hfg,hf,hg⟩:=hn
 refine⟨g,lt_of_le_not_ge le_sup_left ?_,lt_of_le_not_ge Ideal.le_colon ?_⟩
 · exact fun h=>hg (h (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))
 exact fun h=>hf (h (Submodule.mem_colon_singleton.mpr hfg))
theorem azK[IsNoetherianRing R](A I:Ideal R):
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
  obtain⟨f,h₁,h₂⟩:=azD hp ht
  obtain⟨U,hu,ha⟩:=ih _ h₁
  obtain⟨V,hv,hb⟩:=ih _ h₂
  refine⟨U∪V,fun P h=>(mem_union.mp h).elim (hu P) (hv P),fun g hg=> ?_⟩
  exact(ha g (fun P h=>hg P (mem_union_left _ h))).join
   (hb g (fun P h=>hg P (mem_union_right _ h)))
theorem azG[Infinite E]{F:Type} [AddCommGroup F][Module E F]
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
theorem azs[Infinite E][IsNoetherianRing R]{F:Type}
  [AddCommGroup F][Module E F](L:F →ₗ[E] R)(I:Ideal R):
  ∃x:F,Filtered (Ideal.span (Set.range L)) I (L x):=by
 obtain⟨U,hu,hf⟩:=azK (Ideal.span (Set.range L)) I
 obtain⟨x,hx⟩:=azG L U (fun P hp=>(hu P hp).2)
 exact⟨x,hf _ hx⟩
end aaa
end
end
section
/-! From annihilation of the kernel by a power to actual injectivity
after restricting the source to sufficiently high powers. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open Finset
open scoped Classical Pointwise
variable{R:Type} [CommRing R]{I J A P:Ideal R}{g x:R}{m n:ℕ}
 {E:Type} [Field E][Algebra E R]{V:Submodule E R}
theorem azo[IsNoetherianRing R](I A:Ideal R)(n:ℕ):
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
 obtain⟨k,hk⟩:=azo A (I.colon {g}) n
 have hh:A^n*(I.colon {g})≤I:=by
  rw[Ideal.mul_le]
  intro a ha b hb
  have hv:=Submodule.mem_colon_singleton.mp hb
  rw[smul_eq_mul,mul_comm] at hv
  exact hn b hv a ha
 refine⟨k,fun x hx h'=>hh (hk ⟨hx,Submodule.mem_colon_singleton.mpr ?_⟩)⟩
 rwa[smul_eq_mul,mul_comm]
theorem Filtered.aAq[IsNoetherianRing R](h:Filtered A I g):
  ∃k:ℕ,∀n:ℕ,∀x∈A^k,g^n*x∈I→x∈I:=by
 obtain⟨k,hk⟩:=h.injective
 refine⟨k,fun n x hx h'=> ?_⟩
 induction n with
 | zero=>simpa using h'
 | succ n ih=>
  apply ih
  rw[pow_succ',mul_assoc] at h'
  exact hk _ (Ideal.mul_mem_left _ _ hx) h'
theorem azL[IsNoetherianRing R][IsDomain R](I:Ideal R)
  (hg:g≠0)(h:∃k:ℕ,∀n≥k,∀x∈I^n,g*x∈I^(n+2)→x∈I^(n+1)):
  ∃N:ℕ,∀n≥N,∀x:R,g*x∈I^(n+1)→x∈I^n:=by
 obtain⟨k,hk⟩:=h
 obtain⟨m,hm⟩:=azo I (Ideal.span {g}) k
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
end aaa
end
end
section
/-! A general element of a linear system gives an eventual injective
map R/I^n → R/I^(n+1). The Rees algebra is the only graded ring
needed for the argument. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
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
theorem az5(hx:x∈I^n):mono hx∈(positive I)^n:=by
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
theorem azE[IsNoetherianRing R]{f:I}
  (h:Filtered (positive I) (initial I) (vector I f)):
  ∃k:ℕ,∀n≥k,∀x∈I^n,f.val*x∈I^(n+2)→x∈I^(n+1):=by
 obtain⟨k,hk⟩:=h.injective
 refine⟨k,fun n hn x hx he=> ?_⟩
 apply(initial_mono hx).mp
 apply hk _ (Ideal.pow_le_pow_right hn (az5 hx))
 have hm:f.val*x∈I^(n+1):=Ideal.pow_le_pow_right (by omega) he
 have he':vector I f*mono hx=mono hm:=by
  apply Subtype.ext
  change monomial 1 f.val*monomial n x=monomial (n+1) (f.val*x)
  rw[monomial_mul_monomial,add_comm 1]
 rw[he']
 exact(initial_mono hm).mpr he
end Rees
end aaa
end
end
section
/-! Choosing a nonzero element of the prescribed linear system. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open Finset
open scoped Classical Pointwise
variable{R:Type} [CommRing R]{I J A P:Ideal R}{g x:R}{m n:ℕ}
 {E:Type} [Field E][Algebra E R]{V:Submodule E R}
theorem azJ[Infinite E][IsNoetherianRing R]{F:Type}
  [AddCommGroup F][Module E F](L:F →ₗ[E] R)(I:Ideal R)
  (hL:∃x,L x≠0):
  ∃x:F,L x≠0∧Filtered (Ideal.span (Set.range L)) I (L x):=by
 obtain⟨U,hu,hf⟩:=azK (Ideal.span (Set.range L)) I
 have ht (P:Ideal R) (hp:P∈insert ⊥ U):¬ Ideal.span (Set.range L)≤P:=by
  rcases mem_insert.mp hp with rfl | hp
  · obtain⟨x,hx⟩:=hL
    exact fun he=>hx (he (Ideal.subset_span (Set.mem_range_self x)))
  exact(hu P hp).2
 obtain⟨x,hx⟩:=azG L _ ht
 exact⟨x,hx _ (mem_insert_self ..),hf _ (fun P hp=>hx P (mem_insert_of_mem hp))⟩
namespace Rees
variable{F:Type} [AddCommGroup F][Module E F](L:F →ₗ[E] R)
def azW:=Ideal.span (Set.range L)
def toIdeal:F →ₗ[E] azW L:=
 L.codRestrict ((azW L).restrictScalars E)
  (fun x=>Ideal.subset_span (Set.mem_range_self x))
theorem azX:
  positive (azW L) =
   Ideal.span (Set.range (fun x=>vector (azW L) (toIdeal L x))):=by
 let I:=azW L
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
  ∃x:F,L x≠0∧ ∃N:ℕ,∀n≥N,∀y:R,L x*y∈azW L^(n+1) →
   y∈azW L^n:=by
 let I:=azW L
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
 obtain⟨x,hx,h⟩:=azJ L' (initial I) hl
 have hx':L x≠0:=by
  intro h'
  apply hx
  change vector I (toIdeal L x)=0
  rw[show toIdeal L x=0 from Subtype.ext h',map_zero]
 refine⟨x,hx',azL I hx' ?_⟩
 apply azE (f:=toIdeal L x)
 rw[azX]
 exact h
end Rees
end aaa
end
end
section
/-! Eventual colon equality for a linear system modulo a prime. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open Finset
open scoped Classical Pointwise
variable{R:Type} [CommRing R]{I J A P:Ideal R}{g x:R}{m n:ℕ}
 {E:Type} [Field E][Algebra E R]{V:Submodule E R}
variable[IsNoetherianRing R]
theorem azr[Infinite E](hP:P.IsPrime)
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
 have hc:Rees.azW L=(Ideal.span (V:Set R)).map π:=by
  rw[Rees.azW,Ideal.map_span]
  congr 1
  ext y
  exact⟨fun ⟨x,hx⟩=>⟨x,x.property,hx⟩,fun ⟨x,hx,he⟩=>⟨⟨x,hx⟩,he⟩⟩
 have he (n:ℕ):
   (Rees.azW L^n).comap π=P⊔Ideal.span (V:Set R)^n:=by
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
theorem azt[Infinite E](V:Submodule E R)(I:Ideal R):
  ∃g∈V,Filtered (Ideal.span (V:Set R)) I g:=by
 obtain⟨g,hg⟩:=azs V.subtype I
 have he:Set.range V.subtype=(V:Set R):=by ext;simp
 rw[he] at hg
 exact⟨g,g.property,hg⟩
end aaa
end
end
section
/-! Finite avoidance for top dimensional components, with an application
to sections supported in a smaller fixed scheme. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open MvPolynomial Finset Filter abk.Geometry
open scoped Classical Pointwise
variable{E σ τ J:Type} [Field E][Finite σ][Finite τ]
 {P I:Ideal (MvPolynomial σ E)}{g:MvPolynomial σ E}
 {T:Finset J}{u:J→σ→E}{w v:J→ℕ}
 {d l:ℕ}{c b:ℚ}{B:Embedding E σ τ}
variable{A C K W:Ideal (MvPolynomial σ E)}{f:MvPolynomial σ E}{m n r:ℕ}
 {V:Submodule E (MvPolynomial σ E)}
theorem aAp(hI:dim I≤d)(hd:0<d):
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
    have h₁:=an4 hp hn
    have h₂:=natDegree_affineHilbertPolynomial_le_of_le
     (sup_le hi ((Ideal.span_singleton_le_iff_mem _).mpr hx))
    change dim P≤dim (I⊔Ideal.span {x}) at h₂
    omega
  obtain⟨x,h₁,h₂⟩:=azD hp ht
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
theorem aeR.fixed[Infinite E](h:aeR B W T u w d b)(hb:0≤b)
  (hd:0<d)(hI:dim I≤d)(hi:I≤W)(hm:K*W≤I)
  (hk:∀P:Ideal (MvPolynomial σ E),I≤P→ P.IsPrime→dim P=d→ ¬ K≤P):
  Cap (load I T u w) d (b*coeff B W d):=by
 obtain⟨S,hs⟩:=aAp hI hd
 let L:=(K.restrictScalars E).subtype
 have he:Ideal.span (Set.range L)=K:=by
  have hr:Set.range L=(K:Set (MvPolynomial σ E)):=by
   ext x
   exact⟨fun ⟨y,h⟩=>h ▸ y.property,fun h=>⟨⟨x,h⟩,rfl⟩⟩
  rw[hr,Ideal.span_eq]
 obtain⟨x,hx⟩:=azG L S (by
  rw[he]
  intro P hp
  obtain⟨hi,hp,hd⟩:=(hs _).mp hp
  exact hk _ hi hp hd)
 have h₁:aeR B (I⊔Ideal.span {L x}) T u w d 0:=by
  intro P hp hv he
  exact(hx P ((hs P).mpr ⟨le_sup_left.trans hp,hv,he⟩)
   (hp (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))).elim
 have h₂:W≤I.colon {L x}:=by
  intro y hy
  apply Submodule.mem_colon_singleton.mpr
  rw[smul_eq_mul,mul_comm]
  exact hm (Ideal.mul_mem_mul x.property hy)
 have hW:=(natDegree_affineHilbertPolynomial_le_of_le hi).trans hI
 refine Cap.plus (aol (L x))
  (h₁.all le_rfl hd ((natDegree_affineHilbertPolynomial_le_of_le le_sup_left).trans hI))
  (h.bound hb hd h₂ ((natDegree_affineHilbertPolynomial_le_of_le h₂).trans hW) le_rfl) ?_
 rw[zero_mul,zero_add]
 exact mul_le_mul_of_nonneg_left (aoZ h₂ hW) hb
end aaa
end
end
section
/-! An eventual colon has no remaining zero divisor at the chosen section. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open Finset
open scoped Classical Pointwise
variable{R:Type} [CommRing R]{I J A P:Ideal R}{g x:R}{m n:ℕ}
 {E:Type} [Field E][Algebra E R]{V:Submodule E R}
variable[IsNoetherianRing R]
theorem Filtered.aAn(h:Filtered A I g)(h₀:g∈A)(r:ℕ):
  ∃m≥r,((I.colon {g^m}).colon {g})=I.colon {g^m} ∧
   (I.colon {g^m})*(I⊔A^m)≤I∧(I⊔Ideal.span {g^m})≤I⊔A^m:=by
 let aAd:ℕ →o Ideal R:={
  toFun:=fun n=>I.colon {g^n}
  monotone':=by
   intro m n h x hx
   have hm:=Submodule.mem_colon_singleton.mp hx
   apply Submodule.mem_colon_singleton.mpr
   obtain⟨t,rfl⟩:=Nat.exists_eq_add_of_le h
   rw[smul_eq_mul,pow_add,←mul_assoc]
   exact Ideal.mul_mem_right _ _ hm }
 obtain⟨n,hn⟩:=monotone_stabilizes_iff_noetherian.mpr inferInstance aAd
 obtain⟨k,hk⟩:=h.aAq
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
end aaa
end
end
section
/-! A simultaneous pair of sections. The first computes the slope
of the powers of the base ideal and the second separates the moving part. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open MvPolynomial Finset Filter abk.Geometry
open scoped Classical Pointwise
variable{E σ τ J:Type} [Field E][Finite σ][Finite τ]
 {P I:Ideal (MvPolynomial σ E)}{g:MvPolynomial σ E}
 {T:Finset J}{u:J→σ→E}{w v:J→ℕ}
 {d l:ℕ}{c b:ℚ}{B:Embedding E σ τ}
variable{A C K W:Ideal (MvPolynomial σ E)}{f:MvPolynomial σ E}{m n r:ℕ}
 {V:Submodule E (MvPolynomial σ E)}
def generated(V:Submodule E (MvPolynomial σ E)):=Ideal.span (V:Set (MvPolynomial σ E))
structure azm(P:Ideal (MvPolynomial σ E)) (V:Submodule E (MvPolynomial σ E))
  (d:ℕ) where
 f:MvPolynomial σ E
 g:MvPolynomial σ E
 m:ℕ
 azH:f∈V
 azU:g∈V
 proper:f∉P
 dim_le:dim (P⊔Ideal.span {f})≤d
 colon:∀n≥m,(P⊔generated V^(n+1)).colon {f}=P⊔generated V^n
 aAn:(((P⊔Ideal.span {f}).colon {g^m}).colon {g}) =
  (P⊔Ideal.span {f}).colon {g^m}
 azn:((P⊔Ideal.span {f}).colon {g^m}) *
  ((P⊔Ideal.span {f})⊔generated V^m)≤P⊔Ideal.span {f}
 order:((P⊔Ideal.span {f})⊔Ideal.span {g^m})≤((P⊔Ideal.span {f})⊔generated V^m)
namespace azm
theorem azF[Infinite E](hp:P.IsPrime)(hd:dim P=d+1)
  (hV:∃x∈V,x∉P):Nonempty (azm P V d):=by
 obtain⟨f,hf,hf',N,hN⟩:=azr hp hV
 obtain⟨g,hg,hh⟩:=azt V (P⊔Ideal.span {f})
 obtain⟨m,hm,ha,hb,hc⟩:=hh.aAn (Ideal.subset_span hg) N
 exact⟨⟨f,g,m,hf,hg,hf',(an4 hp hf').trans_eq (by rw[hd,Nat.add_sub_cancel]),
  fun _ hn=>hN _ (hm.trans hn),ha,hb,hc⟩⟩
variable(p:azm P V d)
def first:=P⊔Ideal.span {p.f}
def agu:=p.first.colon {p.g^p.m}
def fixed:=p.first⊔generated V^p.m
def support:=p.first⊔Ideal.span {p.g^p.m}
theorem azz:dim p.first≤d:=p.dim_le
theorem azB:dim p.agu≤d:=
 (natDegree_affineHilbertPolynomial_le_of_le (show p.first≤p.agu from Ideal.le_colon)).trans
  p.azz
theorem azC:dim p.support≤d:=
 (natDegree_affineHilbertPolynomial_le_of_le le_sup_left).trans p.azz
theorem azA:dim p.fixed≤d:=
 (natDegree_affineHilbertPolynomial_le_of_le le_sup_left).trans p.azz
theorem total:coeff B p.fixed d+coeff B p.agu d≤coeff B p.first d:=
 (add_le_add_left (aoZ p.order p.azC) _).trans
  (ams p.azz (p.g^p.m))
theorem azp(B:Embedding E σ τ)
  (hi:p.agu≤I)(hp:I.IsPrime)(hd:dim I=d):p.g∉I:=by
 intro hg
 have hh:=ams (B:=B) p.azB p.g
 have he:p.agu.colon {p.g}=p.agu:=p.aAn
 rw[he] at hh
 have h₁:=aoZ (B:=B) (sup_le hi ((Ideal.span_singleton_le_iff_mem _).mpr hg))
  ((natDegree_affineHilbertPolynomial_le_of_le le_sup_left).trans p.azB)
 have h₂:=amr (B:=B) hp.ne_top hd
 linarith only[hh,h₁,h₂]
theorem ai0(B:Embedding E σ τ)(hp:P.IsPrime)(hd:dim P=d+1)(j:ℕ):
  j*coeff B p.fixed d≤coeff B (P⊔generated V^(p.m+1+j)) d:=by
 have hdim (i:ℕ):dim (P⊔generated V^(i+1))≤d:=by
  have hle:P⊔Ideal.span {p.f^(i+1)}≤P⊔generated V^(i+1):=sup_le_sup_left
   ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.pow_mem_pow (Ideal.subset_span p.azH) _)) _
  have hne:p.f^(i+1)∉P:=fun h=>p.proper (hp.mem_of_pow_mem _ h)
  exact(natDegree_affineHilbertPolynomial_le_of_le hle).trans
   ((an4 hp hne).trans_eq (by rw[hd,Nat.add_sub_cancel]))
 induction j with
 | zero=>
  rw[Nat.cast_zero,zero_mul,Nat.add_zero]
  exact amq (hdim p.m)
 | succ j ih=>
  let k:=p.m+1+j
  have h:=ams (B:=B) (hdim k) p.f
  rw[p.colon k (by unfold k;omega)] at h
  have hle:P⊔generated V^(k+1)⊔Ideal.span {p.f}≤p.fixed:=
   sup_le (sup_le (le_sup_left.trans le_sup_left)
    ((Ideal.pow_le_pow_right (by unfold k;omega)).trans le_sup_right))
    (le_sup_right.trans le_sup_left)
  have h₁:=aoZ (B:=B) hle
   ((natDegree_affineHilbertPolynomial_le_of_le le_sup_left).trans (hdim k))
  rw[Nat.cast_succ,add_mul,one_mul,add_comm]
  exact(add_le_add h₁ ih).trans h
end azm
end aaa
end
end
end
