import ProximityPrize.SubmissionLower.QuadJetAccount
import ProximityPrize.SubmissionLower.QuadLensFirm
import ProximityPrize.SubmissionLower.QuadPadExtend
import ProximityPrize.SubmissionLower.QuadLoomFluxMatch
import ProximityPrize.SubmissionLower.QuadFreezeTwoMinor
import ProximityPrize.SubmissionLower.QuadFreezeBudget
import ProximityPrize.SubmissionLower.QuadFreezeExact
import ProximityPrize.SubmissionLower.QuadJetAltitude
import ProximityPrize.SubmissionLower.QuadFreezeCrossPrimitive
import ProximityPrize.SubmissionLower.QuadBarFirst
import ProximityPrize.SubmissionLower.QuadLoomFiveEarnings
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.MvPolynomial.Nilpotent
import ProximityPrize.SubmissionLower.QuadChannelPure
import ProximityPrize.SubmissionLower.QuadTensorPair
import ProximityPrize.SubmissionLower.QuadLoomFluxRate
import ProximityPrize.SubmissionLower.QuadStrongFocus
import ProximityPrize.SubmissionLower.QuadPoleEarly
import ProximityPrize.SubmissionLower.QuadManyRelation
import Mathlib.Algebra.MvPolynomial.Funext
import ProximityPrize.SubmissionLower.QuadStrongFocus
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Data.Finset.Union
import ProximityPrize.SubmissionLower.TwinJetRelation
import ProximityPrize.SubmissionLower.QuadAngleCertDegree
import ArkLib.ToMathlib.RingTheory.MvPolynomial.AffineHilbertPurity
import ArkLib.ToMathlib.RingTheory.Ideal.Separator
import Mathlib.RingTheory.Ideal.Maximal
import ProximityPrize.SubmissionLower.QuadArrowDPair
import ProximityPrize.SubmissionLower.QuadLoomSmallCenter
import ProximityPrize.SubmissionLower.PlanePrepared
import ProximityPrize.SubmissionLower.ContactOrders
import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import ProximityPrize.SubmissionLower.QuadStrongFocus
set_option linter.all false

set_option Elab.async false

private theorem Dp{p:Prop}(h:p:=by decide):p:=h
set_option Elab.async false
set_option autoImplicit false
section
set_option linter.all false
set_option maxHeartbeats 1450000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
open Polynomial Finset
open Cubic.Grid.Arc
open scoped Classical
variable {k : Type} [Field k] {U V : Polynomial k}

def axis_of_pair (h:BasisPair U V) : Tag.Axis k where
  U := U
  V := if V=0 then (Polynomial.X:Polynomial k)*U else V
  tag := tag U V
  active := h.1
  ratio := by
    intro z hz
    by_cases e:V=0
    · simp [tag,e,mul_comm]
    simp only [tag,if_neg e]
    field_simp
  sparse := by
    intro c he
    by_cases e:V=0
    · rw [if_pos e,←sub_mul] at he
      exact (mul_ne_zero (X_sub_C_ne_zero _) h.1) he
    rw [if_neg e] at he
    obtain ⟨p,q,_,_,hu,hv⟩ := h.2.2.2.resolve_left e
    have hh := congrArg (Polynomial.eval q) he
    simp [hu,hv] at hh

theorem axis_small (h:BasisPair U V) :
    (axis_of_pair h).U.natDegree≤360 ∧ (axis_of_pair h).V.natDegree≤360 := by
  refine ⟨h.2.1.trans Dp,?_⟩
  change (if V=0 then (Polynomial.X:Polynomial k)*U else V).natDegree≤360
  split
  · exact (natDegree_mul_le (p:=(Polynomial.X:Polynomial k)) (q:=U)).trans (by rw [natDegree_X];have := h.2.1;omega)
  exact h.2.2.1.trans Dp

variable {α:Type} {Γ:Finset k} {I:Finset α} {g:k → Polynomial k} {σ:k →+* k}
    {site value:α → k} {A B L:Form k}

end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
end
section
section
set_option linter.all false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency true
noncomputable section
namespace Aster71.Plane.Padded
open Polynomial Finset Matrix
open scoped Classical
variable {k α ι : Type} [Field k] [Fintype ι] [DecidableEq ι]

open QuadTaylor QuadTaylor.Singular.Fine QuadTaylor.Singular.Fine.Arrow
open Euler.Simple (applyTo Four)
open Cramer Cubic.Grid.Arc FreezeTwo
open MvPolynomial (degreeOf)
variable {Γ : Finset k} {g : k → k[X]} {S T : k → k}
    {I : Finset α} {site value : α → k} {A B : Four k} {H : Fin 3 → Four k}
variable [Infinite k] [CharP k 2130706433]

open Jet.Panel

private theorem restrict_eval (s t u v:k) (q:k[X]) (A:Four k) :
    applyTo q u v (clip s t A) = applyTo q s t A := by
  have e : (applyTo q u v).comp ((Tag.slot 2 s).comp (Tag.slot 3 t))=applyTo q s t := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [applyTo,Tag.slot]
    intro i; fin_cases i <;> simp [applyTo,Tag.slot]
  exact DFunLike.congr_fun e A

private theorem corner (h : Firm Γ g S T I site value A B)
    (hh : ∀ b, Cubic.Grid.Arc.Short (H b)) (s t:k)
    (hz : ∀ z∈Γ, assess H (g z) s t (g z).derivative 1=0) (b:Fin 3) :
    clip s t (H b)=0 := by
  let K : Fin 3 → Four k := fun j => clip s t (H j)
  have hy (j:Fin 3) : Cubic.Grid.Arc.Short (K j) := by
    obtain ⟨⟨h₂,h₃⟩,_,hg⟩ := clip_limit (H j) s t
    exact ⟨hg.trans (hh j).1,h₂.le.trans Dp,h₃.le.trans Dp⟩
  have hd := cut h hy (by
    intro z h'
    simpa only [assess,K,restrict_eval] using hz z h')
  have he : degreeOf 2 (conic K)≤0 := by
    apply (MvPolynomial.degreeOf_sum_le ..).trans
    refine Finset.sup_le fun j _ => ?_
    apply (MvPolynomial.degreeOf_mul_le ..).trans
    have hk : degreeOf 2 (embed k (K j))≤0 :=
      (show degreeOf 2 (embed k (K j))≤degreeOf 2 (K j) from degree_embed _ 2).trans
        (clip_limit _ s t).1.1.le
    have hx := MvPolynomial.degreeOf_pow_le (2:Fin 4) (MvPolynomial.X 1 : Aster71.Plane.Cramer.Poly k) j.val
    simp [MvPolynomial.degreeOf_X] at hx
    omega
  have ha := (law_axes h.size (fun z hz => le_trans (by decide : 178304≤178305) (h.hits z hz))
    h.sites h.inj h.degrees S T A B h.num.2 h.den.2 h.num.1 h.den.1 h.equation h.reg h.large).1
  by_contra hn
  have hk := conic_ne (H:=K) ⟨b,hn⟩
  obtain ⟨d,hd⟩ := hd
  rw [hd] at hk he
  rw [MvPolynomial.degreeOf_mul_eq (law_ne h.live) (right_ne_zero_of_mul hk),ha] at he
  omega

def padRow (g:k→k[X]) (z:k×k×k) (i:FreezeTwo.Col) := mon (g z.1) z.2.1 z.2.2 i

def anchors (Γ:Finset k) : Finset (k×k×k) := Γ ×ˢ ({0,1} ×ˢ {0,1})

theorem full (h : Firm Γ g S T I site value A B) {E:Finset (k×k×k)} (hE:anchors Γ ⊆ E) :
    ∃ f : FreezeTwo.Col → k×k×k,(∀i,f i∈E) ∧ (frame f (padRow g)).det≠0 := by
  by_contra! hn
  obtain ⟨Q,hQ,hz⟩ := Freeze.exists_kernel E (padRow g) hn
  obtain ⟨b,hb⟩ := piece_nonzero hQ
  have hc (s t:k) (hs:s∈({0,1}:Finset k)) (ht:t∈({0,1}:Finset k)) :
      clip s t (piece Q b)=0 := by
    apply corner h (piece_short Q) s t _ b
    intro z hm
    rw [assess_sum]
    simp_rw [probe_one]
    exact hz (z,s,t) (hE (mem_product.mpr ⟨hm,mem_product.mpr ⟨hs,ht⟩⟩))
  apply hb
  rw [bilinear (A:=piece Q b) (piece_short Q b).2]
  simp [cs,ct,cu,hc 0 0 (by simp) (by simp),hc 0 1 (by simp) (by simp),
    hc 1 0 (by simp) (by simp),hc 1 1 (by simp) (by simp)]

end Aster71.Plane.Padded
end
end
section
set_option linter.all false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
noncomputable section
namespace Aster71.Plane.Padded
open Polynomial Finset Matrix FreezeTwo
open scoped Classical
variable {k ι : Type} [Field k]

private theorem order_sum (P : k[X]) (I : Finset ι) (s : ι → k) (hs : Set.InjOn s (I : Set ι))
    (ξ : k) (hx : ∀ i ∈ I,s i ≠ ξ) :
    rootMultiplicity ξ P + ∑ i ∈ I, rootMultiplicity (s i) P ≤ P.natDegree := by
  have he : ξ ∉ I.image s := by
    intro h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact hx i hi rfl
  rw [← sum_image (f:=fun z => rootMultiplicity z P) hs, ← sum_insert (f:=fun z => rootMultiplicity z P) he]
  let W := insert ξ (I.image s)
  have hw : ∑ z ∈ W, rootMultiplicity z P = ∑ z ∈ W ∩ P.roots.toFinset, rootMultiplicity z P := by
    symm
    apply sum_subset inter_subset_left
    intro z hz h
    have hv : z ∉ P.roots := fun e => h (mem_inter.mpr ⟨hz,Multiset.mem_toFinset.mpr e⟩)
    rw [← count_roots, Multiset.count_eq_zero_of_notMem hv]
  rw [hw]
  refine (sum_le_sum_of_subset inter_subset_right).trans ?_
  simpa only [← count_roots,Multiset.toFinset_sum_count_eq] using
    (show ∑ z ∈ P.roots.toFinset, Multiset.count z P.roots ≤ P.natDegree by
      rw [Multiset.toFinset_sum_count_eq]; exact card_roots' _)

private theorem erase_site (I : Finset ι) (s : ι → k) (hs : Set.InjOn s (I : Set ι))
    (ξ : k) (P : ι → Prop) :
    (I.filter P).card ≤ ((I.filter fun i => s i ≠ ξ).filter P).card + 1 := by
  let J := (I.filter P).filter fun i => s i = ξ
  have bound : J.card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    obtain ⟨hj,hf⟩ := mem_filter.mp hj
    exact hs (mem_filter.mp hi).1 (mem_filter.mp hj).1 (he.trans hf.symm)
  rw [← card_filter_add_card_filter_not (s:=I.filter P) (fun i => s i = ξ)]
  rw [add_comm]
  apply Nat.add_le_add _ bound
  apply card_le_card
  intro i hi
  obtain ⟨hi,he⟩ := mem_filter.mp hi
  obtain ⟨hi,hp⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hi,he⟩, hp⟩

theorem cost (I : Finset ι) (g : Aster71.Plane.FreezeTwo.Col → k[X]) (s t : Aster71.Plane.FreezeTwo.Col → k)
    (site value : ι → k) (hN : I.card ≤ 262144)
    (hI : Set.InjOn site (I : Set ι))
    (hA : ∀ j,178305 ≤ (I.filter fun i => (g j).eval (site i)=value i).card)
    (hg : ∀ j,(g j).natDegree ≤ 132162) (ξ : k) (hn : (block g s t).det ≠ 0) :
    rootMultiplicity ξ (block g s t).det ≤ 1889551568 := by
  let J := I.filter fun i => site i ≠ ξ
  have hJ : J ⊆ I := filter_subset _ _
  have hJ₁ : J.card ≤ 262144 := (card_le_card hJ).trans hN
  have hJ₂ (j : Aster71.Plane.FreezeTwo.Col) : 178304 ≤ (J.filter fun i => (g j).eval (site i)=value i).card :=
    Nat.le_of_succ_le_succ ((hA j).trans
      (erase_site I site hI ξ (fun i => (g j).eval (site i)=value i)))
  have hs := order_sum (block g s t).det J site (hI.mono hJ) ξ (fun i hi => (mem_filter.mp hi).2)
  have lower : 2064 * (178304*117) ≤
      ∑ i ∈ J, ∑ j : Aster71.Plane.FreezeTwo.Col, if (g j).eval (site i) = value i then 117 else 0 := by
    rw [sum_comm]
    rw [← col_count,← card_univ,← smul_eq_mul,← sum_const]
    refine sum_le_sum fun j _ => ?_
    rw [← sum_filter, sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right _ (hJ₂ j)
  have hb := lower.trans (sum_le_sum (fun i _ => block_order g s t (site i) (value i) hn))
  rw [sum_add_distrib,sum_const,smul_eq_mul] at hb
  have hx := block_bound g s t hg
  omega
end Aster71.Plane.Padded
end
end
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace Aster71.Plane.Padded
open QuadTaylor QuadTaylor.Singular.Fine QuadTaylor.Singular.Fine.Arrow

open Polynomial Finset FreezeTwo
open MvPolynomial (degreeOf)
open scoped Classical
open Euler.Simple (applyTo)

variable {k α : Type} [Field k] [Infinite k]
variable {Γ : Finset k} {I : Finset α} {g : k → k[X]} {site value : α → k}
variable {F F₀ : Fin 3 → Form k} {ξ : k} {U V R W : k[X]} {σ : k →+* k}

private theorem segment (F : Form k) (h : First.Sized 171 1 1 F)
    (e : Fin 3) :
    ∃ p : Aster71.Plane.FreezeTwo.Col → k[X], ∀ (g : k[X]) (s t : k) (v w : k[X]),
      ∑ i, p i * probe g s t v w i = applyTo g s t F * v^e.val*w^(2-e.val) := by
  have atom (m : Fin 4 →₀ ℕ) (hm : m ∈ F.support) :
      ∃ p : Aster71.Plane.FreezeTwo.Col → k[X], ∀ (g : k[X]) (s t : k) (v w : k[X]),
        ∑ i, p i * probe g s t v w i =
          applyTo g s t (MvPolynomial.monomial m (F.coeff m)) * v^e.val*w^(2-e.val) := by
    have h₁ := (MvPolynomial.monomial_le_degreeOf 1 hm).trans h.1
    have h₂ := (MvPolynomial.monomial_le_degreeOf 2 hm).trans h.2.1
    have h₃ := (MvPolynomial.monomial_le_degreeOf 3 hm).trans h.2.2
    let j : Aster71.Plane.FreezeTwo.Col := (⟨m 1,by omega⟩, e, ⟨m 2,by omega⟩, ⟨m 3,by omega⟩)
    let c := C (F.coeff m) * «X»^(m 0)
    refine ⟨fun i => if i=j then c else 0, ?_⟩
    intro g s t v w
    rw [Finset.sum_eq_single j]
    · simp [probe,c,j,applyTo,MvPolynomial.eval₂Hom_monomial,Finsupp.prod_pow,
        Fin.prod_univ_four,mul_pow]
      <;> ring
    · intro i _ hi
      simp [hi]
    · simp
  choose! p hp using atom
  refine ⟨fun i => ∑ m ∈ F.support, p m i, ?_⟩
  intro g s t v w
  conv_rhs => rw [MvPolynomial.as_sum F,map_sum,Finset.sum_mul]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun m hm => hp m hm g s t v w

theorem seed (hF : ∀ b, First.Sized 171 1 1 (F₀ b)) :
    ∃ P : Aster71.Plane.FreezeTwo.Col → k[X], ∀ (q : k[X]) (s t : k) (v w : k[X]),
      ∑ i,P i * probe q s t v w i =
        ∑ b, applyTo q s t (F₀ b) * v^b.val*w^(2-b.val) := by
  choose P hP using fun b => segment (F₀ b) (hF b) b
  refine ⟨fun i => ∑ b,P b i,fun q s t v w => ?_⟩
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => hP b q s t v w


end Aster71.Plane.Padded
end
end
section
set_option linter.all false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency true
noncomputable section
namespace Aster71.Plane.Padded
open Polynomial Finset Matrix
open scoped Classical
variable {k α ι : Type} [Field k] [Fintype ι] [DecidableEq ι]

open QuadTaylor QuadTaylor.Singular.Fine QuadTaylor.Singular.Fine.Arrow
open Euler.Simple (applyTo Four)
open Cramer Cubic.Grid.Arc FreezeTwo
open MvPolynomial (degreeOf)
variable {Γ : Finset k} {g : k → k[X]} {S T : k → k}
    {I : Finset α} {site value : α → k} {A B : Four k} {H : Fin 3 → Four k}
variable [Infinite k] [CharP k 2130706433]

def trueRows (Γ:Finset k) (S T:k→k) : Finset (k×k×k) :=
  Γ.image fun z => (z,S z,T z)

theorem transfer (h : Firm Γ g S T I site value A B)
    (hh : ∀ b, Cubic.Grid.Arc.Short (H b)) {ξ:k}
    (hz : ∀ z∈Γ,Witness ξ (g z) (S z) (T z) (conic H))
    (q:k[X]) (s t:k) :
    ((Polynomial.X:k[X])-C ξ)^241154865 ∣ assess H q s t (applyTo q s t A) (applyTo q s t B) := by
  let D := trueRows Γ S T
  let E := D ∪ anchors Γ
  have hE (p:k×k×k) (hp:p∈E) : p.1∈Γ := by
    rcases mem_union.mp hp with h|h
    · obtain ⟨z,hz,rfl⟩ := mem_image.mp h
      exact hz
    exact (mem_product.mp h).1
  obtain ⟨f,hf,hn,ht⟩ := extend (show D ⊆ E from subset_union_left)
    (full h (E:=E) subset_union_right)
  have hcost : rootMultiplicity ξ (frame f (padRow g)).det ≤ 1889551568 :=
    cost I (fun i => g (f i).1) (fun i => (f i).2.1) (fun i => (f i).2.2) site value
      h.size h.sites (fun i => h.hits _ (hE _ (hf i))) (fun i => h.degrees _ (hE _ (hf i))) ξ hn
  obtain ⟨P,hP⟩ := seed (F₀:=H) hh
  have hp (p:k×k×k) (hm:p∈D) : ((Polynomial.X:k[X])-C ξ)^2130706433 ∣ ∑ i,P i * padRow g p i := by
    obtain ⟨z,hmem,rfl⟩ := mem_image.mp hm
    have hx := hP (g z) (S z) (T z) (g z).derivative 1
    simp only [probe_one,one_pow,mul_one] at hx
    change _ ∣ ∑ i, P i * mon (g z) (S z) (T z) i
    rw [hx]
    simpa only [track,conic,map_sum,map_mul,eval_embed,map_pow,MvPolynomial.eval_X,
      Matrix.cons_val_one,Matrix.cons_val_zero] using (hz z hmem).1
  have hl (Q:FreezeTwo.Col→k[X]) (hQ:∀p∈D,∑i,Q i*padRow g p i=0) :
      ∑ i,Q i*probe q s t (applyTo q s t A) (applyTo q s t B) i=0 := by
    rw [← assess_sum]
    apply annihilate h.live (cut h (piece_short Q) _)
    intro z hm
    rw [assess_sum]
    simp_rw [probe_one]
    exact hQ (z,S z,T z) (mem_image.mpr ⟨z,hm,rfl⟩)
  have hv := evaluate ht hp hl
  rw [hP] at hv
  change ((Polynomial.X:k[X])-C ξ)^2130706433 ∣ (frame f (padRow g)).det *
    assess H q s t (applyTo q s t A) (applyTo q s t B) at hv
  by_cases h₀ : assess H q s t (applyTo q s t A) (applyTo q s t B)=0
  · rw [h₀];exact dvd_zero _
  rw [← le_rootMultiplicity_iff (mul_ne_zero hn h₀),rootMultiplicity_mul (mul_ne_zero hn h₀)] at hv
  rw [← le_rootMultiplicity_iff h₀]
  omega

end Aster71.Plane.Padded
end
end
section
set_option linter.all false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency true
noncomputable section
namespace Aster71.Plane.Padded
open Polynomial Finset Matrix
open scoped Classical
variable {k α ι : Type} [Field k] [Fintype ι] [DecidableEq ι]


variable {R:Type} [CommRing R]

def weight (a b c d e:R) := c*b^2+d*a*b+e*a^2

def pencil (a b c d e f g h i j x y:R) :=
  weight (x*a+y*b) (x*c+y*d) (x*e+y*f) (x*g+y*h) (x*i+y*j)

theorem expand {a b c d e f g h i j:R}
    (h₀ : weight a c e g i=0)
    (h₁ : weight b d f h j=0)
    (h₂ : pencil a b c d e f g h i j 2 (-1)=0)
    (h₃ : pencil a b c d e f g h i j (-1) 2=0) :
    6*(i*d-j*c)*(a*d-b*c)^2=0 ∧
    6*(j*a-i*b+g*d-h*c)*(a*d-b*c)^2=0 := by
  let l := e*(2*c*d)+f*c^2+g*(a*d+b*c)+h*a*c+i*(2*a*b)+j*a^2
  let m := e*d^2+f*(2*c*d)+g*b*d+h*(a*d+b*c)+i*b^2+j*(2*a*b)
  unfold pencil weight at h₂ h₃
  unfold weight at h₀ h₁
  have hl : 6*l=0 := by
    dsimp only [l]
    linear_combination 15*h₀+6*h₁-2*h₂-h₃
  have hm : 6*m=0 := by
    dsimp only [m]
    linear_combination 6*h₀+15*h₁-h₂-2*h₃
  dsimp only [l,m] at hl hm
  constructor
  · linear_combination 6*d^3*h₀-d^2*c*hl+d*c^2*hm-6*c^3*h₁
  · linear_combination -18*b*d^2*h₀+(2*b*c*d+a*d^2)*hl+(-b*c^2-2*a*c*d)*hm+18*a*c^2*h₁

theorem radial {a b c d g h i j:R}
    (hp : i*h-j*g=0)
    (hu : 6*(i*d-j*c)*(a*d-b*c)^2=0)
    (hv : 6*(j*a-i*b+g*d-h*c)*(a*d-b*c)^2=0)
    (x y:R) : 6*(a*d-b*c)^4*(x*i+y*j)^2=0 := by
  let D := a*d-b*c
  let u := i*d-j*c
  let v := j*a-i*b
  have hvv : 6*D^2*v^2=0 := by
    dsimp only [D,v]
    linear_combination (j*a-i*b)*hv-(h*a-g*b)*hu+6*(a*d-b*c)^3*hp
  have ht : D*(x*i+y*j)=(x*a+y*b)*u+(x*c+y*d)*v := by
    dsimp only [D,u,v];ring
  have hw : 6*D^2*u=0 := by
    dsimp only [D,u];linear_combination hu
  change 6*D^4*(x*i+y*j)^2=0
  calc
    _ = 6*D^2*(D*(x*i+y*j))^2 := by ring
    _ = 0 := by
      rw [ht]
      linear_combination ((x*a+y*b)^2*u+2*(x*a+y*b)*(x*c+y*d)*v)*hw+(x*c+y*d)^2*hvv

end Aster71.Plane.Padded
end
end
section
set_option linter.all false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency true
noncomputable section
namespace Aster71.Plane.Padded
open Polynomial Finset Matrix
open scoped Classical
variable {k α ι : Type} [Field k] [Fintype ι] [DecidableEq ι]

open QuadTaylor QuadTaylor.Singular.Fine QuadTaylor.Singular.Fine.Arrow
open Euler.Simple (applyTo Four)
open Cramer Cubic.Grid.Arc FreezeTwo
open MvPolynomial (degreeOf)
variable {Γ : Finset k} {g : k → k[X]} {S T : k → k}
    {I : Finset α} {site value : α → k} {A B : Four k} {H : Fin 3 → Four k}
variable [Infinite k] [CharP k 2130706433]

def flatAt (p:k[X]) (q : k[X]) (t:k) (H:Fin 3→Four k) :=
  p ∣ applyTo q 0 t (H 2)*applyTo q 1 t (H 1) -
    applyTo q 1 t (H 2)*applyTo q 0 t (H 1)

theorem lift_radial {R:Type} [CommRing R] (p:R)
    {a b c d e f g h i j:R}
    (hp : p ∣ i*h-j*g)
    (h₀ : p ∣ weight a c e g i)
    (h₁ : p ∣ weight b d f h j)
    (h₂ : p ∣ pencil a b c d e f g h i j 2 (-1))
    (h₃ : p ∣ pencil a b c d e f g h i j (-1) 2) (x y:R) :
    p ∣ 6*(a*d-b*c)^4*(x*i+y*j)^2 := by
  let π := Ideal.Quotient.mk (Ideal.span ({p} : Set R))
  have lift (s:R) : p ∣ s ↔ π s=0 := Ideal.mem_span_singleton.symm.trans Ideal.Quotient.eq_zero_iff_mem.symm
  rw [lift] at hp h₀ h₁ h₂ h₃ ⊢
  simp only [pencil,weight,map_mul,map_add,map_sub,map_pow,map_ofNat,map_neg,map_one] at hp h₀ h₁ h₂ h₃ ⊢
  obtain ⟨hu,hv⟩ := expand (a:=π a) (b:=π b) (c:=π c) (d:=π d) (e:=π e) (f:=π f)
    (g:=π g) (h:=π h) (i:=π i) (j:=π j) h₀ h₁ h₂ h₃
  exact radial hp hu hv (π x) (π y)

theorem rays (h : Firm Γ g S T I site value A B)
    (hh : ∀ b, Cubic.Grid.Arc.Short (H b)) {ξ:k}
    (hz : ∀ z∈Γ,Witness ξ (g z) (S z) (T z) (conic H))
    (q:k[X]) (s t:k)
    (hp : flatAt ((Polynomial.X-C ξ)^241154865) q t H) :
    (Polynomial.X-C ξ)^241154865 ∣ 6*(Cross.bend false q t A B)^4*(applyTo q s t (H 2))^2 := by
  let L := fun v:k => applyTo q v t
  let p := (Polynomial.X-C ξ)^241154865
  have hw (v:k) : p ∣ weight (L v A) (L v B) (L v (H 0)) (L v (H 1)) (L v (H 2)) := by
    simpa [assess,weight,L,Fin.sum_univ_three,add_assoc] using transfer h hh hz q v t
  have hl {F:Four k} (hf:Euler.Simple.narrow F) (v:k) :
      L v F = (1-C v)*L 0 F + C v*L 1 F := by
    have hx : L v F=L 0 F+C v*(L 1 F-L 0 F) := Cross.line false q v t hf
    rw [hx];ring
  have he (v:k) : p ∣ pencil (L 0 A) (L 1 A) (L 0 B) (L 1 B) (L 0 (H 0)) (L 1 (H 0))
      (L 0 (H 1)) (L 1 (H 1)) (L 0 (H 2)) (L 1 (H 2)) (1-C v) (C v) := by
    unfold pencil
    rw [←hl h.num.2,←hl h.den.2,←hl (hh 0).2,←hl (hh 1).2,←hl (hh 2).2]
    exact hw v
  have ha := he (-1)
  have hb := he 2
  rw [map_neg,map_one,show (1:k[X])- -1=2 by ring] at ha
  rw [map_ofNat,show (1:k[X])-2= -1 by ring] at hb
  change p ∣ 6*(L 0 A*L 1 B-L 1 A*L 0 B)^4*(L s (H 2))^2
  rw [hl (hh 2).2 s]
  exact lift_radial p hp (hw 0) (hw 1) ha hb _ _

end Aster71.Plane.Padded
end
end
section
set_option linter.all false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency true
noncomputable section
namespace Aster71.Plane.Padded
open Polynomial Finset Matrix
open scoped Classical
variable {k α ι : Type} [Field k] [Fintype ι] [DecidableEq ι]

open QuadTaylor QuadTaylor.Singular.Fine QuadTaylor.Singular.Fine.Arrow
open Euler.Simple (applyTo Four)
open Cramer Cubic.Grid.Arc FreezeTwo
open MvPolynomial (degreeOf)
variable {Γ : Finset k} {g : k → k[X]} {S T : k → k}
    {I : Finset α} {site value : α → k} {A B : Four k} {H : Fin 3 → Four k}
variable [Infinite k] [CharP k 2130706433]

open Filter

theorem meet {s:Set k} {P:k→Prop} (hs:s.Infinite) (he:∀ᶠ x in cofinite,P x) :
    ∃ x∈s,P x := by
  by_contra! h
  exact hs ((eventually_cofinite.mp he).subset h)

structure Region (ξ:k) (H:Fin 3→Four k) : Prop where
  short : ∀ b, Cubic.Grid.Arc.Short (H b)
  top : ∃ y s t:k, (applyTo (C y) s t (H 2)).eval ξ ≠ 0
  flat : ∀ y:k, {t:k|flatAt ((Polynomial.X-C ξ)^241154865) (C y) t H}.Infinite

theorem Region.stop (h : Firm Γ g S T I site value A B) {ξ:k}
    (hr : Region ξ H) (hz : ∀ z∈Γ,Witness ξ (g z) (S z) (T z) (conic H)) :
    False := by
  let d:=max (degreeOf 1 A) (degreeOf 1 B+1)
  have hd : d=max (degreeOf 1 A) (degreeOf 1 B+1) := rfl
  obtain ⟨hl,hu⟩ := h.range_seven hd
  have hn : 5≤d := by
    by_contra! he
    exact h.no_four (by omega)
  obtain ⟨v,u,w,ht⟩ := hr.top
  obtain ⟨y,hb,hy⟩ := ((Cross.pick_bend h false).and (Cross.pick_box ht)).exists
  obtain ⟨s,hs⟩ := hy.exists
  obtain ⟨t,hp,hb,ht⟩ := meet (hr.flat y) (hb.and hs)
  have hm := rays h hr.short hz (C y) s t hp
  have hl := Cross.release (show ((applyTo (C y) s t (H 2))^2).eval ξ≠0 by
    rw [eval_pow];exact pow_ne_zero 2 ht) (by rw [mul_comm];exact hm :
      (Polynomial.X-C ξ)^241154865 ∣ (applyTo (C y) s t (H 2))^2*(6*(Cross.bend false (C y) t A B)^4))
  have h₆ : (6:k)≠0 := by exact_mod_cast mt (CharP.cast_eq_zero_iff k 2130706433 6).mp Dp
  have he : IsUnit (6:k[X]) := by simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr h₆).map (C:k→+*k[X])
  have hx := natDegree_le_of_dvd (he.dvd_mul_left.mp hl) (pow_ne_zero _ hb)
  rw [natDegree_pow,natDegree_X_sub_C,natDegree_pow] at hx
  have hh := (Cross.compact h hd hn hu).bounded false y t
  omega

end Aster71.Plane.Padded
end
end
set_option linter.all false
set_option maxHeartbeats 1350000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Plane.Cubic.Grid.Arc
open MvPolynomial Module Finset Cramer QuadTaylor.Euler.Simple
open scoped Classical
variable {k : Type} [Field k] {F G : Cramer.Poly k} {g : k → Polynomial k} {S T : k → k}
  {α : Type} {Γ : Finset k} {I : Finset α} {site value : α → k}
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X


namespace Station
open QuadTaylor.Singular.Fine.Arrow

def Bound (Γ:Finset k) (g:k→Polynomial k) (S T:k→k) (I:Finset α) (site value:α→k) : Prop :=
  ∀ {Δ:Finset k} {A B:Four k}, Δ⊆Γ → Firm Δ g S T I site value A B → False

theorem Bound.trim {Δ:Finset k} (h:Bound Γ g S T I site value) (hΔ:Δ⊆Γ) :
    Bound Δ g S T I site value :=
  fun hs h' => h (hs.trans hΔ) h'

theorem bound [Infinite k] [CharP k 2130706433] {ξ:k} {H:Fin 3 → Four k}
    (hr : Padded.Region ξ H)
    (hw : ∀ z∈Γ,Witness ξ (g z) (S z) (T z) (conic H)) : Bound Γ g S T I site value :=
  fun hs h => Padded.Region.stop h hr (fun z hz => hw z (hs hz))

theorem linear_exclude (hb : Bound Γ g S T I site value) (h : Sample Γ g I site value)
    (hc : 45000000000000000≤Γ.card) (hf : F≠0) (hs : Surface F)
    (hd : degreeOf 1 F=1) (he : Runs Γ g S T F) (hl : Live Γ g S T F) : False := by
  let A := -((velocity k F).coeff 0)
  have ha : Short A := by simp only [A,Short,degreeOf_neg]; exact hs.short 0
  have he' (z) (hz : z∈Γ) : applyTo (g z) (S z) (T z) A=
      applyTo (g z) (S z) (T z) (lead F)*(g z).derivative := by
    have he₁ := he z hz
    rw [linear_is_law hd,law_eq,track,map_sub,map_mul,eval_embed,eval_X,eval_embed] at he₁
    exact (sub_eq_zero.mp he₁).symm
  have hn := lead_ne hf
  obtain ⟨R,U,D,hcop,hR,hU⟩ := UniqueFactorizationMonoid.exists_reduced_factors' A (lead F) hn
  have hne : D*U≠0 := hU.symm ▸ hn
  have hv (z) (hz : z∈Γ) : applyTo (g z) (S z) (T z) D*
      applyTo (g z) (S z) (T z) U≠0 := by
    rw [←map_mul,hU];exact hl z hz
  have hsR : Short (D*R) := hR.symm ▸ ha
  have hsU : Short (D*U) := hU.symm ▸ hs.lead_short
  refine hb (A:=R) (B:=U) (Finset.Subset.refl _) ⟨hc,h.size,h.hits,h.sites,h.inj,h.degrees,right_ne_zero_of_mul hne,hcop,
    (hsR.factor (left_ne_zero_of_mul hne))  , (hsU.factor (left_ne_zero_of_mul hne)), ?_,
    (fun z hz => right_ne_zero_of_mul (hv z hz))⟩
  intro z hz
  apply mul_left_cancel₀ (left_ne_zero_of_mul (hv z hz))
  rw [←mul_assoc,←map_mul,←map_mul,hU,hR]
  exact he' z hz

variable [CharP k 2130706433]

private theorem split_exclude (hb : Bound Γ g S T I site value) (h : Sample Γ g I site value)
    (hc : 45820000000000000 ≤ Γ.card) (hf : F≠0) (hg : G≠0) (hs : Surface (F*G))
    (hd : degreeOf 1 F=1) (hd' : degreeOf 1 G=1)
    (he : Runs Γ g S T (F*G)) (hl : Live Γ g S T (F*G)) : False := by
  let p := fun z => track (g z) (S z) (T z) F=0
  let Δ := Γ.filter p
  let Ω := Γ.filter (fun z => ¬p z)
  have hΔ : Δ⊆Γ := filter_subset ..
  have hΩ : Ω⊆Γ := filter_subset ..
  have hr : Runs Δ g S T F := fun z hz => (mem_filter.mp hz).2
  have ht : Runs Ω g S T G := by
    intro z hz
    have hv := he z (hΩ hz)
    rw [map_mul] at hv
    exact (mul_eq_zero.mp hv).resolve_left (mem_filter.mp hz).2
  obtain ⟨hF,hG⟩ := hs.factors hf hg
  obtain ⟨hL,hR⟩ := hl.factors
  by_cases h₁ : 45000000000000000 ≤ Δ.card
  · exact linear_exclude (hb.trim hΔ) (h.trim hΔ) h₁ hf hF hd hr (hL.trim hΔ)
  by_cases h₂ : 45000000000000000 ≤ Ω.card
  · exact linear_exclude (hb.trim hΩ) (h.trim hΩ) h₂ hg hG hd' ht (hR.trim hΩ)
  have hh : Δ.card+Ω.card=Γ.card := card_filter_add_card_filter_not p
  have h₃ := (full_axes (h.trim hΔ) hf hF hr (hr.regular hd (hL.trim hΔ)) (by omega)).1
  have h₄ := (full_axes (h.trim hΩ) hg hG ht (ht.regular hd' (hR.trim hΩ)) (by omega)).1
  have hs' : degreeOf 2 (F*G)≤1 := hs 2
  rw [degreeOf_mul_eq hf hg,h₃,h₄] at hs'
  omega

theorem reduce_scene (hb : Bound Γ g S T I site value) (h : Sample Γ g I site value)
    (hc : 45820000000000000 ≤ Γ.card) (hf : F≠0) (hs : Surface F)
    (he : Runs Γ g S T F) (hl : Live Γ g S T F) :
    ∃ Δ⊆Γ,∃ P : Cramer.Poly k, P∣F ∧ Scene Δ g S T I site value P := by
  have hr : 0 < degreeOf 1 F := by
    by_contra! hx
    obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0<Γ.card by omega)
    exact hl z hz ((track_zero (Nat.eq_zero_of_le_zero hx) ..).symm.trans (he z hz))
  obtain ⟨P,hP,hv,G,rfl⟩ := positive_prime hf hr
  have hG := right_ne_zero_of_mul hf
  obtain ⟨hsP,hsG⟩ := hs.factors hP.ne_zero hG
  obtain ⟨hlP,hlG⟩ := hl.factors
  have hu : degreeOf 1 (P*G)≤2 := hs 1
  rw [degreeOf_mul_eq hP.ne_zero hG] at hu
  by_cases hx : degreeOf 1 G=0
  · have hpe : Runs Γ g S T P := by
      intro z hz
      have hv := he z hz
      rw [map_mul,track_zero hx] at hv
      exact (mul_eq_zero.mp hv).resolve_right (hlG z hz)
    by_cases h2 : degreeOf 1 P=2
    · obtain ⟨Δ,hΔ,hcΔ,hn⟩ := smooth_set h hP hsP h2 hpe hlP
      obtain ⟨h₁,h₂⟩ := full_axes (h.trim hΔ) hP.ne_zero hsP (hpe.trim hΔ) hn (by omega)
      exact ⟨Δ,hΔ,P,dvd_mul_right ..,h.trim hΔ,by omega,hP,hsP,h2,h₁,h₂,hpe.trim hΔ,hlP.trim hΔ,hn⟩
    exact (linear_exclude hb h (by omega) hP.ne_zero hsP (by omega) hpe hlP).elim
  exact (split_exclude hb h hc hP.ne_zero hG hs (by omega) (by omega) he hl).elim

theorem thin_scene (hb : Bound Γ g S T I site value) (h : Sample Γ g I site value)
    (hc : 46920000000000000 ≤ Γ.card) (hf : F≠0) (hs : Surface F)
    (he : Runs Γ g S T F)
    (ht : ∀ Δ ⊆ Γ,∀ A : Four k,A≠0 → Short A →
      (∀ z∈Δ,applyTo (g z) (S z) (T z) A=0) → Δ.card≤1100000000000000) :
    ∃ Δ⊆Γ,∃ P : Cramer.Poly k, P∣F ∧ Scene Δ g S T I site value P := by
  let p := fun z => applyTo (g z) (S z) (T z) (lead F)≠0
  have hΔ := filter_subset p Γ
  have hl : Live (Γ.filter p) g S T F := fun z hz => (mem_filter.mp hz).2
  have hb' := ht _ (filter_subset (fun z => ¬p z) Γ) _ (lead_ne hf) hs.lead_short
    (fun z hz => not_not.mp (mem_filter.mp hz).2)
  have hcnt := card_filter_add_card_filter_not (s:=Γ) p
  obtain ⟨Ω,hΩ,h'⟩ := reduce_scene (hb.trim hΔ) (h.trim hΔ) (by omega) hf hs (he.trim hΔ) hl
  exact ⟨Ω,hΩ.trans hΔ,h'⟩

theorem obtain_scene [CharP k 2130706433] {H : Fin 3 → Four k} (hb : Bound Γ g S T I site value)
    (h : Sample Γ g I site value) (hc : 46920000000000000 ≤ Γ.card)
    (ht : ∀ Δ ⊆ Γ,∀ A : Four k,A≠0 → Short A →
      (∀ z∈Δ,applyTo (g z) (S z) (T z) A=0) → Δ.card≤1100000000000000)
    (hf : ∃ b,H b≠0) (hs : ∀ b,Short (H b))
    (he : ∀z∈Γ,∑ j : Fin 3,applyTo (g z) (S z) (T z) (H j)*(g z).derivative^j.val=0) :
    ∃ Δ⊆Γ,∃ P : Cramer.Poly k, P∣conic H ∧ Scene Δ g S T I site value P :=
  Station.thin_scene hb h hc (conic_ne hf) (conic_size hs) (conic_runs he) ht

end Station
end Aster71.Plane.Cubic.Grid.Arc
end
end
section
set_option backward.isDefEq.respectTransparency true
set_option linter.all false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
section
noncomputable section
namespace Aster71.Plane.Padded
open Polynomial Finset Matrix
open scoped Classical
variable {k α ι : Type} [Field k] [Fintype ι] [DecidableEq ι]

open QuadTaylor QuadTaylor.Singular.Fine QuadTaylor.Singular.Fine.Arrow
open Euler.Simple (applyTo Four)
open Cramer Cubic.Grid.Arc FreezeTwo
open MvPolynomial (degreeOf)
variable {Γ : Finset k} {g : k → k[X]} {S T : k → k}
    {I : Finset α} {site value : α → k} {A B : Four k} {H : Fin 3 → Four k}
variable [Infinite k] [CharP k 2130706433]
variable {ξ:k} {U V R W:k[X]} {L J D G:Four k}
open Filter
private theorem cross_cancel {d:k[X]} {a b : k} {x y u v p q P Q : k[X]}
    (ha : a ≠ 0) (hb : b ≠ 0) (he : p*Q = q*P)
    (hp : d ∣ p - C a*x) (hq : d ∣ q - C a*y)
    (hP : d ∣ P - C b*u) (hQ : d ∣ Q - C b*v) :
    d ∣ x*v - y*u := by
  let π := Ideal.Quotient.mk (Ideal.span ({d} : Set k[X]))
  have lift (s t : k[X]) : d ∣ s-t ↔ π s = π t :=
    Ideal.mem_span_singleton.symm.trans Ideal.Quotient.eq.symm
  have h := congrArg π he
  rw [map_mul, map_mul, (lift ..).mp hp, (lift ..).mp hQ, (lift ..).mp hq, (lift ..).mp hP,
    map_mul, map_mul, map_mul, map_mul] at h
  apply (lift ..).mpr
  rw [map_mul, map_mul]
  have hu := ((isUnit_iff_ne_zero.mpr ha).map (C : k →+* k[X])).map π
  have hv := ((isUnit_iff_ne_zero.mpr hb).map (C : k →+* k[X])).map π
  apply (hu.mul hv).mul_left_cancel
  calc
    _ = π (C a) * π x * (π (C b) * π v) := by ring
    _ = _ := h.trans (by ring)



def Calibrate (ξ:k) (U V R W:k[X]) (A B L:Four k) (H:Fin 3→Four k) :=
  ∀ (z w:k),U.eval z≠0 → R.eval w≠0 → ∀ (yq:k[X]) (j:Fin 3),
    (Polynomial.X-C ξ)^2130706433 ∣ applyTo yq z w (curveThree A B L j)-
      C (U.eval z * R.eval w)*applyTo yq (tag U V z) (tag R W w) (H j)

private theorem choose_tag (h:BasisPair U V) {P:k→Prop} (he:∀ᶠ s in cofinite,P s) :
    ∃ z:k, U.eval z≠0 ∧ P (tag U V z) := by
  obtain ⟨_,⟨z,hz,rfl⟩,hh⟩ := meet (axis_of_pair h).dense he
  exact ⟨z,hz,hh⟩

theorem many_flat (hU:BasisPair U V) (hR:BasisPair R W)
    (hh:∀j,Cubic.Grid.Arc.Short (H j))
    (hc:Calibrate ξ U V R W A B L H)
    (hB:B=J*D) (hL:L=J*G) (hd:Tag.Fixed D) (hg:Tag.Fixed G) (y:k) :
    {t:k|flatAt ((Polynomial.X-C ξ)^241154865) (C y) t H}.Infinite := by
  apply (axis_of_pair hR).dense.mono
  rintro _ ⟨w,hw,rfl⟩
  change R.eval w≠0 at hw
  obtain ⟨z,hz,_⟩ := choose_tag hU (P:=fun _ => True) (by simp)
  obtain ⟨z',hz',hne⟩ := choose_tag hU (eventually_cofinite_ne (tag U V z))
  let t:=tag R W w
  let s:=tag U V z
  let r:=tag U V z'
  let f := fun a:k => applyTo (C y) a t (H 2)
  let g := fun a:k => applyTo (C y) a t (H 1)
  have he : applyTo (C y) z w L * applyTo (C y) z' w B =
      applyTo (C y) z w B * applyTo (C y) z' w L := by
    rw [hB,hL,map_mul,map_mul,map_mul,map_mul,hg.apply y z w z' w,hd.apply y z w z' w];ring
  have hc' : (Polynomial.X-C ξ)^2130706433 ∣ f s*g r-g s*f r :=
    cross_cancel (mul_ne_zero hz hw) (mul_ne_zero hz' hw) he
      (hc z w hz hw _ 2) (hc z w hz hw _ 1) (hc z' w hz' hw _ 2) (hc z' w hz' hw _ 1)
  have hf (a:k) : f a=f 0+C a*(f 1-f 0) := Cross.line false (C y) a t (hh 2).2
  have hg' (a:k) : g a=g 0+C a*(g 1-g 0) := Cross.line false (C y) a t (hh 1).2
  have hx : f s*g r-g s*f r = C (r-s)*(f 0*g 1-f 1*g 0) := by
    rw [hf s,hf r,hg' s,hg' r,map_sub];ring
  rw [hx] at hc'
  have hu := (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne)).map (C:k→+*k[X])
  exact dvd_trans (pow_dvd_pow _ (by decide : 241154865≤2130706433)) (hu.dvd_mul_left.mp hc')

end Aster71.Plane.Padded
end
end
noncomputable section
namespace Aster71.Plane.Padded
open Polynomial Finset Matrix
open scoped Classical
variable {k α ι : Type} [Field k] [Fintype ι] [DecidableEq ι]

open QuadTaylor QuadTaylor.Singular.Fine QuadTaylor.Singular.Fine.Arrow
open Euler.Simple (applyTo Four)
open Cramer Cubic.Grid.Arc FreezeTwo
open MvPolynomial (degreeOf)
variable {Γ : Finset k} {g : k → k[X]} {S T : k → k}
    {I : Finset α} {site value : α → k} {A B : Four k} {H : Fin 3 → Four k}
variable [Infinite k] [CharP k 2130706433]
variable {ξ:k} {U V R W:k[X]} {L J D G:Four k}
open Filter

theorem pick_head (hn:L≠0) : ∃ y s t:k, applyTo (C y) s t L ≠ 0 := by
  by_contra! h
  apply hn
  apply MvPolynomial.funext
  intro x
  have he : First.sample (x 2) (x 3) (C (x 1)) L=0 := h _ _ _
  have hh := congrArg (Polynomial.eval (x 0)) he
  rw [sample_full,eval_C,eval_zero] at hh
  have hx : ![x 0,x 1,x 2,x 3]=x := by ext i;fin_cases i <;> rfl
  rw [map_zero]; rwa [hx] at hh

theorem pin (hU:BasisPair U V) (hR:BasisPair R W)
    (hc:Calibrate ξ U V R W A B L H) {y s t:k} (ht:(applyTo (C y) s t L).eval ξ ≠ 0) :
    ∃ y s t:k,(applyTo (C y) s t (H 2)).eval ξ ≠ 0 := by
  obtain ⟨a,ha⟩ := (Cross.pick_box ht).exists
  obtain ⟨u,hu,hu'⟩ := meet (axis_of_pair hU).domain ha
  obtain ⟨v,hv,he⟩ := meet (axis_of_pair hR).domain hu'
  refine ⟨a,tag U V u,tag R W v,?_⟩
  have hh : (Polynomial.X-C ξ)^2130706433 ∣ applyTo (C a) u v L-
      C (U.eval u * R.eval v)*applyTo (C a) (tag U V u) (tag R W v) (H 2) :=
    hc u v hu hv (C a) 2
  obtain ⟨d,hd⟩ := hh
  have hx := congrArg (Polynomial.eval ξ) hd
  intro hy
  apply he
  simpa only [eval_sub,eval_mul,eval_pow,eval_C,eval_X,sub_self,
    zero_pow (by decide : (2130706433:ℕ)≠0),hy,mul_zero,zero_mul,sub_zero] using hx

end Aster71.Plane.Padded
end
end
section
set_option linter.all false
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
open Polynomial Finset Freeze
open MvPolynomial (degreeOf)
open scoped Classical
variable {k K : Type} [Field k] [Field K]
variable {A B A₀ B₀ : Form k} {ξ : k} {U V R W : k[X]}
open Euler.Simple (applyTo)

variable {α : Type} {Γ : Finset k} {g : k → k[X]} {σ : k →+* k}
    {I : Finset α} {site value : α → k} {L : Form k}

open Cubic.Grid.Arc

theorem freeze_curve_marked [Infinite k] [CharP k 2130706433]
    (hσ : ∀ z : k, σ z ^ 2130706433 = z)
    (h : Shore.StableTriple A B L) (hlive:L≠0)
    (hl : 46930000000000000 ≤ Γ.card)
    (hN : I.card≤262144)
    (hA : ∀ z∈Γ,178305 ≤ (I.filter fun i => (g z).eval (site i)=value i).card)
    (hs : Set.InjOn site ↑I) (hg : Set.InjOn g ↑Γ)
    (hd : ∀ z∈Γ,(g z).natDegree≤132162)
    (he : ∀ z∈Γ,(∃ b : Fin 3, First.sample z (σ z) (g z) (curveThree A B L b)≠0) ∧
      ∑ b : Fin 3, First.sample z (σ z) (g z) (curveThree A B L b)*(g z).derivative^b.val=0) :
    ∃ Δ ⊆ Γ, 46920000000000000 ≤ Δ.card ∧ ∃ S T : k → k, ThinCurve Δ g S T ∧
      (∃ G, curveLaw Δ g S T G) ∧
      ∃ (U V R W : k[X]) (ξ:k) (H:Fin 3 → Form k),
        BasisPair U V ∧ BasisPair R W ∧
        (∀z∈Δ,U.eval z≠0 ∧ S z=tag U V z) ∧ (∀z∈Δ,R.eval (σ z)≠0 ∧ T z=tag R W (σ z)) ∧
        (∀ j, Cubic.Grid.Arc.Short (H j)) ∧ (∀ i∈I,site i≠ξ) ∧
        (∃ y s t:k, (applyTo (C y) s t (H 2)).eval ξ ≠ 0) ∧
        (∀z∈Δ,Witness ξ (g z) (S z) (T z) (conic H)) ∧
        ∀ (z w:k),U.eval z≠0 → R.eval w≠0 → ∀ (yq:k[X]) (j:Fin 3),
        ((Polynomial.X:Polynomial k)-Polynomial.C ξ)^2130706433 ∣ applyTo yq z w (curveThree A B L j)-
          C (U.eval z * R.eval w)*applyTo yq (tag U V z) (tag R W w) (H j) := by
  let F := curveThree A B L
  obtain ⟨y,s,t,hn⟩ := Padded.pick_head hlive
  let P:=applyTo (C y) s t L
  let J:=I.image site ∪ P.roots.toFinset
  obtain ⟨ξ,ho',hξ⟩ := good_origin J id Γ g (fun z => applyTo (g z) z (σ z) ∘ F) he
  have ho (i) (hi:i∈I) : site i≠ξ :=
    ho' _ (mem_union_left _ (mem_image.mpr ⟨i,hi,rfl⟩))
  have hp : P.eval ξ ≠ 0 := fun e => ho' ξ (mem_union_right _
    (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hn).mpr e))) rfl
  obtain ⟨U,V,R,W,hU,hR,hfull⟩ := h ξ
  have hf (j : Fin 3) := hfull (F j) (by fin_cases j <;> simp [F,curveThree])
  choose F₀ h₀ hstep using hf
  obtain ⟨Λ,hΛ,h₁,hu⟩ := physical_prune Γ Function.injective_id hU.1
  obtain ⟨Δ,hΔ,h₂,hr⟩ := physical_prune Λ σ.injective hR.1
  have ht := hΔ.trans hΛ
  have hc : 46920000000000000 ≤ Δ.card := by
    have := hU.2.1
    have := hR.2.1
    omega
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0<Δ.card by omega)
  have ha (z : k) (hz : z∈Δ) : U.eval z≠0 := hu z (hΔ hz)
  obtain ⟨b,hb⟩ := (hξ z (ht hz)).1
  have hreg : MvPolynomial.eval ![ξ,(g z).eval ξ,z,σ z] (F b)≠0 := by
    rw [←sample_full]
    exact hb
  refine ⟨Δ,ht,hc,tag U V,fun z => tag R W (σ z),?_,?_,?_⟩
  · intro Ω hΩ J hJ hj hv
    have hm := hΩ.trans ht
    exact Cubic.Grid.Vanish.algebraic (S:=tag U V) (T:=fun z => tag R W (σ z)) hN
      (fun z hz => le_trans (by decide : 178304≤178305) (hA z (hm hz))) hs
      (hg.mono (fun _ hz => hm hz)) (fun z hz => hd z (hm hz)) hσ hU hR
      (fun z hz => ha z (hΩ hz)) (fun z hz => hr z (hΩ hz))
      (fun _ _ => rfl) (fun _ _ => rfl) J hJ hj.1 hj.2 hv
  · exact freeze_two_exact (F:=F) (value:=value) (σ:=σ) hN (fun z hz => hA z (ht hz))
      hs (fun z hz => hd z (ht hz)) h₀ hstep (fun z hz => (he z (ht hz)).2)
      ⟨b,(g z).eval ξ,z,σ z,ha z hz,hr z hz,hreg⟩ ha hr

  let H := fun j => gate V W (F₀ j)
  have hwidth (j) : Cubic.Grid.Arc.Short (H j) := by
    have hk := gate_narrow V W (h₀ j)
    exact ⟨hk.1.trans Dp,hk.2⟩
  have hh (u v:k) (hu:U.eval u≠0) (hv:R.eval v≠0) (yq:k[X]) (j:Fin 3) :
      ((Polynomial.X:Polynomial k)-Polynomial.C ξ)^2130706433 ∣ applyTo yq u v (F j) -
        C (U.eval u * R.eval v)*applyTo yq (tag U V u) (tag R W v) (H j) := by
    rw [show H j=gate V W (F₀ j) from rfl,gate_eval]
    exact hstep j u v yq hu hv
  refine ⟨U,V,R,W,ξ,H,hU,hR,(fun z hz=>⟨ha z hz,rfl⟩),(fun z hz=>⟨hr z hz,rfl⟩),hwidth,ho,Padded.pin hU hR (A:=A) (B:=B) (L:=L) (H:=H) (ξ:=ξ) hh hp,?_,hh⟩
  intro u hu
  exact ((hξ u (ht hu)).2).witness hwidth (mul_ne_zero (ha u hu) (hr u hu))
    (hh u (σ u) (ha u hu) (hr u hu) (g u))

end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
end
section
set_option maxHeartbeats 920000
set_option maxRecDepth 9200
noncomputable section
namespace Aster71.Plane.Jet.Twin
open MvPolynomial Finset Cubic.Grid.Arc Cubic.Grid.Arc.Tag
open scoped Classical
variable {k:Type} [Field k] {P Q F G:Poly k} {a b:Axis k} {z:k} {u v:ℕ}
local notation "pc" => Polynomial.C
local notation "cc" => (MvPolynomial.C.comp Polynomial.C:k→+*Poly k)
def stamp (z:k) : Poly k →+* Poly k :=
  eval₂Hom C (fun i => if i=3 then cc z else MvPolynomial.X i)
def banner (p:Polynomial k) : Poly k := p.eval₂ cc (MvPolynomial.X 3)

def bare (a:Axis k) (P:Poly k) :=
  ∑ u∈P.support, C (P.coeff u) * MvPolynomial.X 0^u 0 * MvPolynomial.X 1^u 1 * MvPolynomial.X 2^u 2 *
    (banner a.V)^u 3 * (banner a.U)^(2-u 3)

theorem stamp_banner (z:k) (p:Polynomial k) :
    stamp z (banner p)=cc (p.eval z) := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg =>
    unfold banner at *
    rw [Polynomial.eval₂_add,map_add,hf,hg,Polynomial.eval_add,map_add]
  | monomial n c =>
    simp [stamp,banner,Polynomial.eval₂_monomial,Polynomial.eval_monomial]

theorem stamp_bare (h:degreeOf 3 P≤2) (hz:z∈Domain a) :
    stamp z (bare a P)=(cc (a.U.eval z))^2*stamp (a.tag z) P := by
  unfold bare
  conv_rhs => rhs;rw [P.as_sum]
  rw [map_sum,map_sum,mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hp:i 3≤2:=(monomial_le_degreeOf _ hi).trans h
  simp only [map_mul,map_pow,stamp_banner]
  rw [
    a.ratio z hz,map_mul,mul_pow]
  have hh:(cc (a.U.eval z))^2 = (cc (a.U.eval z))^i 3 * (cc (a.U.eval z))^(2-i 3) := by
    rw [←pow_add,Nat.add_sub_of_le hp]
  rw [hh]
  conv_rhs => rhs; rw [stamp,eval₂Hom_monomial,Finsupp.prod_pow,Fin.prod_univ_four]
  simp [stamp,eval₂Hom_monomial,Finsupp.prod_pow,Fin.prod_univ_four]
  ring

theorem track_stamp (y:Polynomial k) (t z:k) (P:Poly k) :
    track y t z (stamp z P)=track y t z P := by
  suffices (track y t z).comp (stamp z)=track y t z from DFunLike.congr_fun this P
  apply MvPolynomial.ringHom_ext
  · intro c;simp [track,stamp]
  intro i;fin_cases i <;> simp [track,stamp]

theorem bare_track (h:degreeOf 3 P≤2) (hz:z∈Domain a) (y:Polynomial k) :
    track y 0 z (bare a P) = pc (a.U.eval z)^2*track y 0 (a.tag z) P := by
  have hh:(track y 0 z).comp (stamp (a.tag z))=track y 0 (a.tag z) := by
    apply MvPolynomial.ringHom_ext
    · intro c;simp [track,stamp]
    intro i;fin_cases i <;> simp [track,stamp]
  rw [←track_stamp,stamp_bare h hz,map_mul,map_pow,←RingHom.comp_apply _ (stamp (a.tag z)),hh]
  simp [track]

end Aster71.Plane.Jet.Twin
end
end
section
set_option maxHeartbeats 920000
set_option maxRecDepth 9200
noncomputable section
namespace Aster71.Plane.Jet.Twin
open MvPolynomial Finset Cubic.Grid.Arc Cubic.Grid.Arc.Tag
open scoped Classical
variable {k:Type} [Field k] {P Q F G:Poly k} {a b:Axis k} {z:k} {u v:ℕ}
local notation "pc" => Polynomial.C
local notation "cc" => (MvPolynomial.C.comp Polynomial.C:k→+*Poly k)

theorem banner_eq (i:Fin 4) (p:Polynomial k) (hp:p.natDegree≤360) :
    degreeOf i (banner p)≤ if i=3 then 360 else 0 := by
  rw [banner, Polynomial.eval₂_eq_sum_range]
  refine (degreeOf_sum_le ..).trans (Finset.sup_le fun n hn=>?_ )
  simp only [RingHom.comp_apply]
  apply (degreeOf_C_mul_le ..).trans
  apply (degreeOf_pow_le ..).trans
  have hn' := Finset.mem_range.mp hn
  by_cases hi:i=3
  · subst i;simp [degreeOf_X];omega
  simp [degreeOf_X,hi]

theorem bare_size (ha:a.U.natDegree≤360) (hb:a.V.natDegree≤360)
    (hp:Low P u v 2) (i:Fin 4) :
    degreeOf i (bare a P)≤(![u,v,0,720]:Rect) i := by
  unfold bare
  refine (degreeOf_sum_le ..).trans (Finset.sup_le fun n hn=>?_)
  have hv:(degreeOf i (banner a.V ^ n 3))≤ n 3*(if i=3 then 360 else 0):=
    (degreeOf_pow_le ..).trans (Nat.mul_le_mul_left _ (banner_eq _ _ hb))
  have hu:(degreeOf i (banner a.U ^ (2-n 3)))≤ (2-n 3)*(if i=3 then 360 else 0):=
    (degreeOf_pow_le ..).trans (Nat.mul_le_mul_left _ (banner_eq _ _ ha))
  have hd:degreeOf i (C (P.coeff n)*MvPolynomial.X 0^n 0 * MvPolynomial.X 1^n 1 * MvPolynomial.X 2^n 2)≤
      n 0*degreeOf i (MvPolynomial.X 0:Poly k)+n 1*degreeOf i (MvPolynomial.X 1:Poly k)+n 2*degreeOf i (MvPolynomial.X 2:Poly k) :=
    (degreeOf_mul_le ..).trans (Nat.add_le_add ((degreeOf_mul_le ..).trans
      (Nat.add_le_add ((degreeOf_C_mul_le ..).trans (degreeOf_pow_le ..)) (degreeOf_pow_le ..)))
      (degreeOf_pow_le ..))
  apply ((degreeOf_mul_le ..).trans (Nat.add_le_add
    ((degreeOf_mul_le ..).trans (Nat.add_le_add hd hv)) hu)).trans
  have h:=hp n hn
  fin_cases i <;> simp [degreeOf_X] <;> omega

end Aster71.Plane.Jet.Twin
end
end
section
set_option maxHeartbeats 920000
set_option maxRecDepth 9200
noncomputable section
namespace Aster71.Plane.Jet.Twin
open MvPolynomial Finset Cubic.Grid.Arc Cubic.Grid.Arc.Tag
open scoped Classical
variable {k:Type} [Field k] {P Q F G:Poly k} {a b:Axis k} {z:k} {u v:ℕ}
local notation "pc" => Polynomial.C
local notation "cc" => (MvPolynomial.C.comp Polynomial.C:k→+*Poly k)

variable {σ:k→+*k} {α:Type} {Γ:Finset k} {g:k→Polynomial k} {T:k→k}
  {I:Finset α} {site value:α→k}

def Small (P:Poly k) (v:ℕ) := ∀i,degreeOf i P≤(![14,v,0,720]:Rect) i

theorem Small.lift (hp:Small P v) (σ:k→+*k) : Small (changeField σ P) v :=
  fun i => (lift_width ..).trans (hp i)

theorem bare_cycle (hf:Small P 2) (hq:Small Q 0) :
    Cycle (![7,1,1,360]:Rect) P Q := by
  refine ⟨?_,Nat.eq_zero_of_le_zero (hq 1),?_,?_⟩
  · intro i;fin_cases i <;> decide
  · intro i;apply (hq i).trans;fin_cases i <;> decide
  · intro i;apply (hf i).trans;fin_cases i <;> decide

theorem small_cross (hp:Small P 2) (hq:Small Q 0) (hf:Small F 2) (hg:Small G 0) :
    ∀i, degreeOf i (P*G-F*Q)≤(![28,2,0,1440]:Rect) i := by
  intro i
  apply (degreeOf_sub_le ..).trans
  refine max_le (((degreeOf_mul_le ..).trans (Nat.add_le_add (hp i) (hg i))).trans ?_)
    (((degreeOf_mul_le ..).trans (Nat.add_le_add (hf i) (hq i))).trans ?_)
  all_goals fin_cases i <;> decide

variable [CharP k 2130706433]
theorem agree (hs:Sample Γ g I site value) (hcount:10000000000000000≤Γ.card)
    (hp:Small P 2) (hq:Small Q 0) (hf:Small F 2) (hg:Small G 0)
    (he:∀z∈Γ,track (g z) 0 (T z) Q * (g z).derivative.derivative=track (g z) 0 (T z) P)
    (hu:∀z∈Γ,track (g z) 0 (T z) Q≠0)
    (he':∀z∈Γ,track (g z) 0 (T z) G * (g z).derivative.derivative=track (g z) 0 (T z) F) :
    P*G=F*Q := by
  by_contra h
  have hn:=sub_ne_zero.mpr h
  have hx:Prime (MvPolynomial.X 2:Poly k):=prime_X
  have hw:=small_cross hp hq hf hg
  have hr:IsRelPrime (MvPolynomial.X 2) (P*G-F*Q) := by
    apply hx.irreducible.isRelPrime_iff_not_dvd.mpr
    intro hz
    have := (degree_dvd hz hn 2).trans (hw 2)
    simp [degreeOf_X] at this
  have hy:∀i,degreeOf i (MvPolynomial.X 2:Poly k)≤(![0,0,1,0]:Rect) i := by
    intro i;fin_cases i <;> simp [degreeOf_X]
  have hh:∀z∈Γ,track (g z) 0 (T z) (P*G-F*Q)=0 := by
    intro z hz
    rw [map_sub,map_mul,map_mul,←he z hz,←he' z hz]
    ring
  have hb:=cycle_transfer (S:=fun _=>0) hs.size hs.marks hs.sites hs.inj hs.degrees
    (bare_cycle hp hq) hx.ne_zero hn hr hy hw (by intros;simp [track]) he hu hh
  have hu : Γ.card<10000000000000000:=hb.trans_lt Dp
  exact (not_le.mpr hu) hcount

end Aster71.Plane.Jet.Twin
end
end
section
set_option maxHeartbeats 920000
set_option maxRecDepth 9200
noncomputable section
namespace Aster71.Plane.Jet.Twin
open MvPolynomial Finset Cubic.Grid.Arc Cubic.Grid.Arc.Tag
open scoped Classical
variable {k:Type} [Field k] {P Q F G:Poly k} {a b:Axis k} {z:k} {u v:ℕ}
local notation "pc" => Polynomial.C
local notation "cc" => (MvPolynomial.C.comp Polynomial.C:k→+*Poly k)
open Sieve
variable {σ:k→+*k} {α:Type} {Γ:Finset k} {g:k→Polynomial k} {S T:k→k}
  {I:Finset α} {site value:α→k}
local notation "η" => pderiv (2:Fin 4)

structure Covers (Γ:Finset k) (g:k→Polynomial k) (T:k→k) (F:Poly k) : Prop where
  size : limited 14 2 2 F
  linear : degreeOf 2 F=1
  runs : ∀z∈Γ,see g T F z=0
  live : ∀z∈Γ,see g T (η F) z≠0

def thrust (P:Poly k) := η P * MvPolynomial.X 2 - P
theorem Covers.laws (h:Covers Γ g T F) :
    Low (thrust F) 14 2 2 ∧ Low (η F) 14 0 2 ∧
    (∀z∈Γ,track (g z) 0 (T z) (η F) * (g z).derivative.derivative=track (g z) 0 (T z) (thrust F)) ∧
    ∀z∈Γ,track (g z) 0 (T z) (η F)≠0 := by
  obtain ⟨P,Q,hf,hp,hq,hn⟩:=linear_parts h.size h.linear
  have hh:η F=Q := by
    rw [hf,map_add,pderiv_mul,hp.deriv,hq.deriv,pderiv_X_self];ring
  have ht:thrust F= -P := by rw [thrust,hh,hf];ring
  rw [ht,hh]
  refine ⟨hp.neg,hq,?_,?_⟩
  · intro z hz
    have ha := h.runs z hz
    unfold see at ha
    rw [hf,map_add,map_mul,eval_X,Matrix.cons_val_two,hp.equal _ _ 0,hq.equal _ _ 0] at ha
    rw [map_neg]
    exact eq_neg_of_add_eq_zero_right ha
  intro z hz
  have ha:=h.live z hz
  unfold see at ha
  rwa [hh,hq.equal _ _ 0] at ha

def Coupled (Γ:Finset k) (g:k→Polynomial k) (T:k→k) (P Q:Poly k) :=
    Small P 2 ∧ Small Q 0 ∧
    (∀z∈Γ,track (g z) 0 (T z) Q * (g z).derivative.derivative=track (g z) 0 (T z) P) ∧
    ∀z∈Γ,track (g z) 0 (T z) Q≠0

theorem Covers.pull [CharP k 2130706433] (h:Covers Γ g S F) (ha:a.U.natDegree≤360) (hb:a.V.natDegree≤360)
    (hz:∀z∈Γ,T z∈Domain a ∧ S z=a.tag (T z)) :
    Coupled Γ g T (bare a (thrust F)) (bare a (η F)) := by
  obtain ⟨hp,hq,he,hl⟩:=h.laws
  refine ⟨bare_size ha hb hp,bare_size ha hb hq,?_,?_⟩
  · intro z h
    obtain ⟨hz,heq⟩:=hz z h
    rw [bare_track hq.t hz,bare_track hp.t hz,←heq,mul_assoc,he z h]
  intro z h
  obtain ⟨hz,heq⟩:=hz z h
  rw [bare_track hq.t hz,←heq]
  exact mul_ne_zero (pow_ne_zero _ (Polynomial.C_ne_zero.mpr hz)) (hl z h)

theorem Coupled.lift (h:Coupled Γ g T P Q) (hg:∀z∈Γ,(g z).map σ=g z) :
    Coupled Γ g (σ ∘ T) (changeField σ P) (changeField σ Q) := by
  obtain ⟨hp,hq,he,hn⟩:=h
  have hv (z:k) (hh:z∈Γ) (P:Poly k) : track (g z) 0 ((σ ∘ T) z) (changeField σ P)=
      (track (g z) 0 (T z) P).map σ := by
    simpa only [Function.comp_apply,map_zero,hg z hh] using lift_track σ (g z) 0 (T z) P
  refine ⟨hp.lift σ,hq.lift σ,?_,?_⟩
  · intro z hz
    rw [hv z hz,hv z hz,←he z hz,Polynomial.map_mul,←Polynomial.derivative_map,
      ←Polynomial.derivative_map,hg z hz]
  intro z hz
  rw [hv z hz]
  exact (map_ne_zero_iff (Polynomial.mapRingHom σ) (Polynomial.map_injective σ σ.injective)).mpr (hn z hz)

end Aster71.Plane.Jet.Twin
end
end
section
set_option maxHeartbeats 920000
set_option maxRecDepth 9200
noncomputable section
namespace Aster71.Plane.Jet.Twin
open MvPolynomial Finset Cubic.Grid.Arc Cubic.Grid.Arc.Tag
open scoped Classical
variable {k:Type} [Field k] {P Q F G:Poly k} {a b:Axis k} {z:k} {u v:ℕ}
local notation "pc" => Polynomial.C
local notation "cc" => (MvPolynomial.C.comp Polynomial.C:k→+*Poly k)
open Sieve
variable {σ:k→+*k} {α:Type} {Γ:Finset k} {g:k→Polynomial k} {S T:k→k}
  {I:Finset α} {site value:α→k}
local notation "η" => pderiv (2:Fin 4)

theorem stamp_lift (σ:k→+*k) (z:k) (P:Poly k) :
    stamp (σ z) (changeField σ P) = changeField σ (stamp z P) := by
  suffices (stamp (σ z)).comp (changeField σ) = (changeField σ).comp (stamp z) from
    DFunLike.congr_fun this P
  apply MvPolynomial.ringHom_ext
  · intro c;simp [stamp,changeField]
  intro i;fin_cases i <;> simp [stamp,changeField]

variable [CharP k 2130706433]
theorem agrees_bare (hs:Sample Γ g I site value) (hcount:10000000000000000≤Γ.card)
    (hf:Covers Γ g S F) (hg:Covers Γ g T G)
    (ha:a.U.natDegree≤360) (hb:a.V.natDegree≤360)
    (hc:b.U.natDegree≤360) (hd:b.V.natDegree≤360)
    (hfix:∀z∈Γ,(g z).map σ=g z)
    (hz:∀z∈Γ,z∈Domain a ∧ S z=a.tag z)
    (ht:∀z∈Γ,σ z∈Domain b ∧ T z=b.tag (σ z)) :
    changeField σ (bare a (thrust F))* bare b (η G) =
      bare b (thrust G) * changeField σ (bare a (η F)) := by
  obtain ⟨hp,hq,he,hn⟩:=((hf.pull (T:=id) ha hb hz).lift hfix)
  obtain ⟨hp',hq',he',_⟩:=hg.pull hc hd ht
  exact agree (T:=σ) hs hcount hp hq hp' hq' he hn he'

theorem locked (hu:limited 14 2 2 F) (hv:limited 14 2 2 G)
    (hf:degreeOf 2 F=1) (hg:degreeOf 2 G=1) (ha:z∈Domain a) (hb:σ z∈Domain b)
    (he:changeField σ (bare a (thrust F))*bare b (η G)=
      bare b (thrust G)*changeField σ (bare a (η F))) :
    changeField σ (stamp (a.tag z) F) * stamp (b.tag (σ z)) (η G) =
      stamp (b.tag (σ z)) G * changeField σ (stamp (a.tag z) (η F)) := by
  have hi (P:Poly k) (hP:limited 14 2 2 P) (h:degreeOf 2 P=1) :
      degreeOf 3 (thrust P)≤2 ∧ degreeOf 3 (η P)≤2 := by
    have hc:Covers (∅:Finset k) (fun _=>0) (fun _=>0) P:=⟨hP,h,by simp,by simp⟩
    exact ⟨hc.laws.1.t,hc.laws.2.1.t⟩
  obtain ⟨hf',h₁⟩:=hi F hu hf
  obtain ⟨hg',h₂⟩:=hi G hv hg
  have hx:=congrArg (stamp (σ z)) he
  rw [map_mul,map_mul,stamp_lift,stamp_lift,stamp_bare hf' ha,stamp_bare h₁ ha,
    stamp_bare hg' hb,stamp_bare h₂ hb] at hx
  have hy:stamp (b.tag (σ z)) (MvPolynomial.X 2:Poly k)=MvPolynomial.X 2:=by simp [stamp]
  have hz:changeField σ (stamp (a.tag z) (MvPolynomial.X 2:Poly k))=MvPolynomial.X 2:=by simp [stamp,changeField]
  simp only [thrust,map_mul,map_pow,map_sub,hy,hz] at hx
  have hxa:changeField σ (cc (a.U.eval z))≠0:=by simpa [changeField] using (show a.U.eval z ≠ 0 from ha)
  have hxb:cc (b.U.eval (σ z))≠0:=by simpa using (show b.U.eval (σ z) ≠ 0 from hb)
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 hxa) (pow_ne_zero 2 hxb))
  linear_combination -hx

end Aster71.Plane.Jet.Twin
end
end
section
set_option maxHeartbeats 260000
set_option maxRecDepth 5000
noncomputable section
namespace Aster71.Plane.Cubic.Grid.Arc
open Polynomial Koala29.Contact.Syl
variable {K:Type} [Field K] {P Q G J A U:K[X][X]} {R:K[X]} {n d r g j:ℕ}
variable {N H : ℕ} {z : K[X]} {a b : K} {c : ℕ → ℕ}
open Polynomial.Bivariate

def wheel (A B P:K[X][X]) := A*swap (derivative (swap P)) + B*P.derivative

theorem wheel_mul (A B P Q:K[X][X]) :
    wheel A B (P*Q) = wheel A B P * Q + P * wheel A B Q := by
  simp only [wheel,map_mul,derivative_mul,map_add,swap_swap_apply]
  ring

theorem wheel_add (A B P Q:K[X][X]) :
    wheel A B (P+Q) = wheel A B P + wheel A B Q := by
  simp only [wheel,map_add]
  ring

theorem wheel_C (A B:K[X][X]) (R:K[X]) : wheel A B (C R)=A*C (derivative R) := by
  simp [wheel,swap_C,derivative_map,swap_map_C]

theorem wheel_X (A B:K[X][X]) : wheel A B Polynomial.X=B := by
  simp [wheel,swap_Y]

theorem wheel_swap (A B P:K[X][X]) : wheel (swap B) (swap A) (swap P)=swap (wheel A B P) := by
  simp [wheel,swap_swap_apply,add_comm]

theorem wheel_pow (A B P:K[X][X]) (n:ℕ) :
    wheel A B (P^(n+1)) = (n+1:K[X][X])*P^n*wheel A B P := by
  simp only [wheel,map_pow,derivative_pow,map_mul,swap_swap_apply,Nat.add_sub_cancel,
    map_natCast,Nat.cast_add,Nat.cast_one,map_add,map_one]
  ring

def Joint (P Q R:K[X][X]) := ∃ L M, P*L+Q*M=R

theorem Joint.move {A B R:K[X][X]} (h:Joint P Q R)
    (hp:P∣wheel A B P) (hq:Q∣wheel A B Q) :
    Joint P Q (wheel A B R) := by
  obtain ⟨L,M,rfl⟩:=h
  obtain ⟨U,hu⟩:=hp
  obtain ⟨V,hv⟩:=hq
  refine ⟨U*L+wheel A B L,V*M+wheel A B M,?_⟩
  rw [wheel_add,wheel_mul,wheel_mul,hu,hv]
  ring

theorem Joint.zero {R:K[X][X]} (h:Joint P Q R)
    (φ:K[X][X]→+*K) (hp:φ P=0) (hq:φ Q=0) : φ R=0 := by
  obtain ⟨L,M,rfl⟩:=h
  simp [hp,hq]

end Aster71.Plane.Cubic.Grid.Arc
end
end
set_option maxHeartbeats 260000
set_option maxRecDepth 5000
noncomputable section
namespace Aster71.Plane.Cubic.Grid.Arc
open Polynomial Koala29.Contact.Syl
variable {K:Type} [Field K] {P Q G J A U:K[X][X]} {R:K[X]} {n d r g j:ℕ}
variable {B Z₀:K[X][X]}

theorem Joint.descend [CharP K 2130706433] (φ:K[X][X]→+*K)
    (hp:P∣wheel A B P) (hq:Q∣wheel A B Q) (hP:φ P=0) (hQ:φ Q=0)
    (hz:φ Z₀=0) (hz':φ (wheel A B Z₀)≠0)
    (hn:n<2130706433) (hu:φ U≠0) (hj:Joint P Q (Z₀^n*U)) : False := by
  induction n generalizing U with
  | zero =>
    rw [pow_zero,one_mul] at hj
    exact hu (hj.zero φ hP hQ)
  | succ n ih =>
    have hi:=hj.move hp hq
    rw [wheel_mul,wheel_pow] at hi
    have hc:((n:K)+1)≠0:=by
      rw [←Nat.cast_add_one]
      exact fun h=>hn.not_ge (Nat.le_of_dvd (Nat.succ_pos _) ((CharP.cast_eq_zero_iff K 2130706433 _).mp h))
    refine ih (by omega) (U:=((n:K[X][X])+1)*wheel A B Z₀*U+Z₀*wheel A B U) ?_ ?_
    · simp only [map_add,map_mul,map_natCast,map_one,hz,zero_mul,add_zero]
      exact mul_ne_zero (mul_ne_zero hc hz') hu
    convert hi using 1
    ring

theorem Joint.force [CharP K 2130706433] (φ:K[X][X]→+*K)
    (hp:P∣wheel A B P) (hq:Q∣wheel A B Q) (hP:φ P=0) (hQ:φ Q=0)
    {a:K} (he:∀u:K[X],φ (C u)=u.eval a)
    (hr:R≠0) (hd:R.natDegree<2130706433) (hj:Joint P Q (C R)) : φ A=0 := by
  have h:FiniteMultiplicity (Polynomial.X-C a) R := by
    refine ⟨R.natDegree, fun hv=>?_⟩
    have hs:=natDegree_le_of_dvd hv hr
    rw [natDegree_pow,natDegree_X_sub_C,mul_one] at hs
    omega
  obtain ⟨u,hf,hn⟩:=h.exists_eq_pow_mul_and_not_dvd
  have hh:=natDegree_le_of_dvd (show (Polynomial.X-C a)^(multiplicity (Polynomial.X-C a) R)∣R from ⟨u,hf⟩) hr
  rw [natDegree_pow,natDegree_X_sub_C,mul_one] at hh
  rw [hf,map_mul,map_pow] at hj
  by_contra hu
  refine Joint.descend φ hp hq hP hQ ?_ ?_ (hh.trans_lt hd) ?_ hj
  · rw [he,eval_sub,eval_X,eval_C,sub_self]
  · rw [wheel_C];simp [hu]
  rw [he]
  exact mt (dvd_iff_isRoot.mpr) hn

end Aster71.Plane.Cubic.Grid.Arc
end
end
section
set_option linter.all false
section
set_option maxHeartbeats 260000
set_option maxRecDepth 5000
noncomputable section
namespace Aster71.Plane.Cubic.Grid.Arc
open Polynomial Koala29.Contact.Syl
variable {K:Type} [Field K] {P Q G J A U:K[X][X]} {R:K[X]} {n d r g j:ℕ}
variable {N H : ℕ} {z : K[X]} {a b : K} {c : ℕ → ℕ}
open Polynomial.Bivariate

theorem transposed (P:K[X][X]) (i j:ℕ) :
    ((swap P).coeff i).coeff j=(P.coeff j).coeff i := by
  induction P using Polynomial.induction_on' with
  | add P Q h₁ h₂ => simp only [map_add,coeff_add,h₁,h₂]
  | monomial n f =>
    induction f using Polynomial.induction_on' with
    | add f g h₁ h₂ => simp only [map_add,coeff_add,h₁,h₂]
    | monomial m a =>
      rw [swap_monomial_monomial]
      simp only [coeff_monomial,Finsupp.single_apply]
      split_ifs <;> simp_all [coeff_monomial,Finsupp.single_apply]

theorem weighted_transpose (P:K[X][X]) (n:ℕ) :
    weighted P 0 n ↔ (swap P).natDegree≤n := by
  constructor
  · intro h
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    ext j
    rw [transposed,coeff_zero]
    by_cases hz:P.coeff j=0
    · simp [hz]
    have hk:=h j hz
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  intro h j _
  simp only [mul_zero,add_zero]
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [←transposed,coeff_eq_zero_of_natDegree_lt (h.trans_lt hi),coeff_zero]

theorem wheel_locked [CharP K 2130706433] (φ:K[X][X]→+*K)
    {B:K[X][X]} (hp:P∣wheel A B P) (hq:Q∣wheel A B Q) (hP:φ P=0) (hQ:φ Q=0)
    {a:K} (he:∀u:K[X],φ (C u)=u.eval a) (hr:IsRelPrime P Q)
    (hn:P≠0) (h₁:P.natDegree≤d) (h₂:Q.natDegree≤d)
    (h₃:(swap P).natDegree≤g) (h₄:(swap Q).natDegree≤g)
    (hd:g<2130706433) (hj:2*d*g<2130706433) :
    φ A=0 := by
  have hw:=(weighted_transpose P g).mpr h₃
  by_cases hv:P.natDegree=0
  · have ht:=eq_C_of_natDegree_eq_zero hv
    have hn':P.coeff 0≠0:=fun hz=>hn (ht.trans (by rw [hz,map_zero]))
    refine Joint.force φ hp hq hP hQ he hn' (lt_of_le_of_lt ?_ hd) ⟨1,0,by simpa using ht⟩
    simpa using hw 0 hn'
  have hn':=Koala29.Contact.resultant_ne_of_isRelPrime (Nat.pos_of_ne_zero hv) h₂ hr
  obtain ⟨L,M,_,_,hL⟩:=exists_mul_add_mul_eq_C_resultant P Q le_rfl h₂ (.inl hv)
  refine Joint.force φ hp hq hP hQ he hn' ?_ ⟨L,M,hL⟩
  have hk:=degree_resultant (e:=P.natDegree) (q:=d) (k:=0) (x:=g) (H:=g)
    (by simpa using hw) (P:=Q) (R:=P) (by simpa using (weighted_transpose Q g).mpr h₄)
  simp only [mul_zero,zero_add] at hk
  have hh:=Nat.mul_le_mul_right g h₁
  rw [mul_assoc,two_mul] at hj
  omega

end Aster71.Plane.Cubic.Grid.Arc
end
end
section
set_option maxHeartbeats 220000
set_option maxRecDepth 5000
noncomputable section
namespace Aster71.Plane.Cubic.Grid.Arc
open Polynomial Koala29.Contact.Syl
variable {K:Type} [Field K] {P Q G J A U:K[X][X]} {R:K[X]} {n d r g j:ℕ}
variable {N H : ℕ} {z : K[X]} {a b : K} {c : ℕ → ℕ}
open Polynomial.Bivariate

theorem transpose_prime (hr:IsRelPrime P Q) : IsRelPrime (swap P) (swap Q) := by
  intro t ht hc
  have hw:swap t∣P := by simpa only [swap_swap_apply] using map_dvd swap ht
  have hx:swap t∣Q := by simpa only [swap_swap_apply] using map_dvd swap hc
  simpa only [swap_swap_apply] using (hr hw hx).map swap

def spotEval (a b:K) : K[X][X]→+*K := (evalRingHom a).comp (evalRingHom (C b))

theorem spotEval_C (a b:K) (u:K[X]) : spotEval a b (C u)=u.eval a := by
  simp [spotEval]

theorem spotEval_swap (a b:K) (P:K[X][X]) : spotEval b a (swap P)=spotEval a b P := by
  induction P using Polynomial.induction_on' with
  | add P Q h₁ h₂ => simp only [map_add,h₁,h₂]
  | monomial n f =>
    induction f using Polynomial.induction_on' with
    | add f g h₁ h₂ => simp only [map_add,h₁,h₂]
    | monomial m c =>
      rw [swap_monomial_monomial]
      simp [spotEval,eval_monomial]
      ring

theorem wheel_still [CharP K 2130706433]
    {B:K[X][X]} (hp:P∣wheel A B P) (hq:Q∣wheel A B Q)
    (hP:spotEval a b P=0) (hQ:spotEval a b Q=0)
    (hr:IsRelPrime P Q) (hn:P≠0) (h₁:P.natDegree≤d) (h₂:Q.natDegree≤d)
    (h₃:weighted P 0 g) (h₄:weighted Q 0 g)
    (hd:g<2130706433) (hi:d<2130706433) (hj:2*d*g<2130706433) :
    spotEval a b A=0 ∧ spotEval a b B=0 := by
  have h₅:=(weighted_transpose P g).mp h₃
  have h₆:=(weighted_transpose Q g).mp h₄
  refine ⟨wheel_locked _ hp hq hP hQ (spotEval_C a b) hr hn h₁ h₂ h₅ h₆ hd hj,?_⟩

  have hp':swap P∣wheel (swap B) (swap A) (swap P):= by
    rw [wheel_swap A B P]
    obtain ⟨R,hR⟩:=hp
    exact ⟨swap R,by rw [hR,map_mul]⟩
  have hq':swap Q∣wheel (swap B) (swap A) (swap Q):= by
    rw [wheel_swap A B Q]
    obtain ⟨R,hR⟩:=hq
    exact ⟨swap R,by rw [hR,map_mul]⟩
  have hn':swap P≠0:=(map_ne_zero_iff swap swap.injective).mpr hn
  have hh:=wheel_locked (spotEval b a) hp' hq'
    ((spotEval_swap a b P).trans hP) ((spotEval_swap a b Q).trans hQ)
    (spotEval_C b a) (transpose_prime hr) hn' h₅ h₆
    ((congrArg natDegree (swap_swap_apply P)).trans_le h₁)
    ((congrArg natDegree (swap_swap_apply Q)).trans_le h₂)
    hi (by rwa [mul_right_comm])
  exact (spotEval_swap a b B).symm.trans hh

end Aster71.Plane.Cubic.Grid.Arc
end
end
section
set_option maxHeartbeats 820000
set_option maxRecDepth 8000
noncomputable section
namespace Aster71.Plane.Cubic.Grid.Arc.Shift
open Polynomial Polynomial.Bivariate Koala29.Contact.Syl
open scoped Classical
variable {K:Type} [Field K] {P Q A B:K[X][X]} {R S:K[X]} {n d r g j:ℕ} {a b t:K}
local notation "xx" => Polynomial.X

def line (t:K) := evalRingHom (xx+C t:K[X])

theorem line_dot (t:K) (P:K[X][X]) : derivative (line t P)=line t (wheel 1 1 P) := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq=>rw [wheel_add,map_add,map_add,map_add,hp,hq]
  | monomial n u=>
    rw [←C_mul_X_pow_eq_monomial]
    induction n with
    | zero =>rw [pow_zero,mul_one,wheel_C];simp [line]
    | succ n ih =>
      rw [pow_succ,←mul_assoc,wheel_mul,map_add,map_mul (line t),derivative_mul,ih,wheel_X]
      simp [line]

theorem line_spot (a b:K) (P:K[X][X]) : (line (b-a) P).eval a=spotEval a b P := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq=>rw [map_add,map_add,eval_add,hp,hq]
  | monomial n u=>simp [line,spotEval,eval_monomial]

theorem line_degree (t:K) (P:K[X][X]) :
    (line t P).natDegree≤P.natDegree+(swap P).natDegree := by
  have hp:weighted P 0 (swap P).natDegree:=(weighted_transpose ..).mpr le_rfl
  conv_lhs=>rw [P.as_sum_range_C_mul_X_pow]
  rw [map_sum]
  refine natDegree_sum_le_of_forall_le _ _ (fun i hi=>?_)
  have hv:=Finset.mem_range.mp hi
  by_cases hz:P.coeff i=0
  · simp [hz]
  have h:=hp i hz
  rw [map_mul,map_pow]
  refine (natDegree_mul_le ..).trans ?_
  simp only [line,coe_evalRingHom,eval_C,eval_X,natDegree_pow,natDegree_X_add_C]
  omega

theorem derivative_live [CharP K 2130706433] (h:0<R.natDegree) (hd:R.natDegree<2130706433) :
    R.derivative≠0 := by
  have hc:(R.natDegree:K)≠0:=by
    rw [ne_eq,CharP.cast_eq_zero_iff K 2130706433]
    exact fun e=>hd.not_ge (Nat.le_of_dvd h e)
  intro he
  have hh:R.derivative.coeff (R.natDegree-1)=0 := by rw [he];rfl
  rw [coeff_derivative,←Nat.cast_succ,Nat.sub_add_cancel h,show (R.natDegree-1).succ=R.natDegree by omega] at hh
  exact mul_ne_zero (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt h)) hc hh

theorem line_free [CharP K 2130706433] (h:P∣wheel 1 1 P)
    (hd:P.natDegree+(swap P).natDegree<2130706433) (he:spotEval a b P=0) :
    line (b-a) P=0 := by
  have hi:=map_dvd (line (b-a)) h
  rw [←line_dot] at hi
  have hx:= (line_degree (b-a) P).trans_lt hd
  have hz:(line (b-a) P).natDegree=0:=by
    by_contra hh
    have ha:=derivative_live (Nat.pos_of_ne_zero hh) hx
    exact (natDegree_derivative_lt hh).not_ge (natDegree_le_of_dvd hi ha)
  have hw:=(line_spot a b P).trans he
  rw [eq_C_of_natDegree_eq_zero hz,eval_C] at hw
  exact (eq_C_of_natDegree_eq_zero hz).trans (by rw [hw,map_zero])

end Aster71.Plane.Cubic.Grid.Arc.Shift
end
end
section
set_option maxHeartbeats 820000
set_option maxRecDepth 8000
noncomputable section
namespace Aster71.Plane.Cubic.Grid.Arc.Shift
open Polynomial Polynomial.Bivariate Koala29.Contact.Syl
open scoped Classical
variable {K:Type} [Field K] {P Q A B:K[X][X]} {R S:K[X]} {n d r g j:ℕ} {a b t:K}
local notation "xx" => Polynomial.X

def Uniform (P:K[X][X]) : Prop :=
    ∃ Zeta:K[X],Zeta≠0 ∧ ∀ a b:K,Zeta.eval a≠0→spotEval a b P=0→
      spotEval a b (wheel 1 1 P)=0→spotEval a b P.derivative≠0→line (b-a) P=0

theorem Uniform.mul (hp:Uniform P) (hq:Uniform Q) : Uniform (P*Q) := by
  obtain ⟨M,hm,hp⟩:=hp
  obtain ⟨N,hn,hq⟩:=hq
  refine ⟨M*N,mul_ne_zero hm hn,?_⟩
  intro a b h h₀ h₁ h₂
  rw [eval_mul] at h
  rw [map_mul] at h₀ ⊢
  rw [wheel_mul,map_add,map_mul,map_mul] at h₁
  rw [derivative_mul,map_add,map_mul,map_mul] at h₂
  rcases mul_eq_zero.mp h₀ with hh|hh
  · rw [hh,zero_mul,add_zero] at h₁ h₂
    exact mul_eq_zero_of_left (hp a b (left_ne_zero_of_mul h) hh
      ((mul_eq_zero.mp h₁).resolve_right (right_ne_zero_of_mul h₂)) (left_ne_zero_of_mul h₂)) _
  rw [hh,mul_zero,zero_add] at h₁ h₂
  exact mul_eq_zero_of_right _ (hq a b (right_ne_zero_of_mul h) hh
    ((mul_eq_zero.mp h₁).resolve_left (left_ne_zero_of_mul h₂)) (right_ne_zero_of_mul h₂))

theorem Uniform.of_prime [CharP K 2130706433] (hp:Prime P)
    (hd:P.natDegree+(swap P).natDegree<2130706433) : Uniform P := by
  by_cases hm:P∣wheel 1 1 P
  · exact ⟨1,one_ne_zero,fun a b _ he _ _=>line_free hm hd he⟩
  by_cases hh:P.natDegree=0
  · refine ⟨(P.coeff 0),?_,?_⟩
    · intro he
      exact hp.ne_zero ((eq_C_of_natDegree_eq_zero hh).trans (by rw [he,map_zero]))
    intro a b h h₀
    rw [eq_C_of_natDegree_eq_zero hh,spotEval_C] at h₀
    exact (h h₀).elim
  have hr:=hp.irreducible.isRelPrime_iff_not_dvd.mpr hm
  obtain ⟨L,M,_,_,hL⟩:=exists_mul_add_mul_eq_C_resultant P (wheel 1 1 P) le_rfl le_rfl (.inl hh)
  refine ⟨_,Koala29.Contact.resultant_ne_of_isRelPrime (Nat.pos_of_ne_zero hh) le_rfl hr,?_⟩
  intro a b h h₀ h₁
  apply False.elim
  apply h
  rw [←spotEval_C a b,←hL,map_add,map_mul,map_mul,h₀,h₁]
  ring

theorem uniform [CharP K 2130706433] (P:K[X][X])
    (hd:P.natDegree+(swap P).natDegree<2130706433) : Uniform P := by
  induction P using UniqueFactorizationMonoid.induction_on_prime with
  | h₁=> exact ⟨1,one_ne_zero,fun a b _ _ _ hh=>(hh (by simp)).elim⟩
  | h₂ P hu=>exact ⟨1,one_ne_zero,fun a b _ e=>((hu.map (spotEval a b)).ne_zero e).elim⟩
  | h₃ P Q hp hq ih=>
    rw [natDegree_mul hq.ne_zero hp,map_mul,natDegree_mul ((map_ne_zero_iff _ swap.injective).mpr
      hq.ne_zero) ((map_ne_zero_iff _ swap.injective).mpr hp)] at hd
    exact (Uniform.of_prime hq (by omega)).mul (ih (by omega))

end Aster71.Plane.Cubic.Grid.Arc.Shift
end
end
section
set_option maxHeartbeats 820000
set_option maxRecDepth 8000
noncomputable section
namespace Aster71.Plane.Cubic.Grid.Arc.Shift
open Polynomial Polynomial.Bivariate Koala29.Contact.Syl
open scoped Classical
variable {K:Type} [Field K] {P Q A B:K[X][X]} {R S:K[X]} {n d r g j:ℕ} {a b t:K}
local notation "xx" => Polynomial.X

theorem period [CharP K 2130706433] (h:R∣taylor t R)
    (ht:t≠0) (hd:R.natDegree<2130706433) : R.derivative=0 := by
  have he:=eq_of_dvd_of_natDegree_le_of_leadingCoeff h (natDegree_taylor R t).le
    (leadingCoeff_taylor (r:=t) (f:=R)).symm
  clear h
  induction hn:R.natDegree using Nat.strong_induction_on generalizing R with
  | ind n ih=>
    by_cases hh:R.natDegree=0
    · rw [eq_C_of_natDegree_eq_zero hh,derivative_C]
    have hl:=(natDegree_derivative_lt hh).trans_eq hn
    have hi:R.derivative=taylor t R.derivative:=by
      rw [taylor_derivative,←he]
    have hz:=ih R.derivative.natDegree hl (R:=R.derivative) (by omega) hi rfl
    have h₀:R.derivative.natDegree=0:=by
      by_contra hn
      exact derivative_live (Nat.pos_of_ne_zero hn) (by omega) hz
    have hk:=(natDegree_sub_le R (xx*R.derivative)).trans_lt
      (max_lt hd (lt_of_le_of_lt (natDegree_mul_le ..) (by rw [natDegree_X,h₀];decide)))
    have hg:(R-xx*R.derivative).natDegree=0:=by
      by_contra hn
      exact derivative_live (Nat.pos_of_ne_zero hn) hk (by simp [derivative_mul,hz])
    have hp:taylor t (R-xx*R.derivative)=R-xx*R.derivative:=by
      rw [eq_C_of_natDegree_eq_zero hg,taylor_C]
    rw [map_sub,taylor_mul,taylor_X,←he,←hi] at hp
    have hm:C t*R.derivative=0:=by linear_combination -hp
    exact (mul_eq_zero.mp hm).resolve_left (C_ne_zero.mpr ht)

def cross (R S:K[X]) := C R*S.map C-C S*R.map C
def wr (R S:K[X]) := R.derivative*S-R*S.derivative

theorem line_map (t:K) (R:K[X]) : line t (R.map C)=taylor t R := by
  rw [taylor_apply]
  change (R.map C).eval (xx+C t)=_
  rw [eval_map,comp]

theorem period_cross [CharP K 2130706433] (h:line (b-a) (cross R S)=0)
    (hc:IsCoprime R S) (hw:wr R S≠0)
    (hr:R.natDegree<2130706433) (hs:S.natDegree<2130706433) : a=b := by
  have hl (P:K[X]):line (b-a) (C P)=P:=by simp [line]
  rw [cross,map_sub,map_mul,map_mul,line_map,line_map,hl,hl,sub_eq_zero] at h
  by_contra hh
  have ht:=sub_ne_zero.mpr (Ne.symm hh)
  have hp:=hc.dvd_of_dvd_mul_left (show R∣S*taylor (b-a) R by rw [←h];exact dvd_mul_right ..)
  have hq:=hc.symm.dvd_of_dvd_mul_left (show S∣R*taylor (b-a) S by rw [h];exact dvd_mul_right ..)
  exact hw (by simp [wr,period hp ht hr,period hq ht hs])

end Aster71.Plane.Cubic.Grid.Arc.Shift
end
end
section
set_option maxHeartbeats 820000
set_option maxRecDepth 8000
noncomputable section
namespace Aster71.Plane.Cubic.Grid.Arc.Shift
open Polynomial Polynomial.Bivariate Koala29.Contact.Syl
open scoped Classical
variable {K:Type} [Field K] {P Q A B:K[X][X]} {R S:K[X]} {n d r g j:ℕ} {a b t:K}
local notation "xx" => Polynomial.X
variable {w:K}

theorem cross_degree (R S:K[X]) : (cross R S).natDegree≤ max R.natDegree S.natDegree := by
  rw [cross]
  refine (natDegree_sub_le ..).trans ?_
  rw [max_comm]
  exact max_le_max ((natDegree_C_mul_le ..).trans natDegree_map_le)
    ((natDegree_C_mul_le ..).trans natDegree_map_le)

theorem cross_swapped (R S:K[X]) : swap (cross R S) = -cross R S := by
  simp [cross,swap_C,swap_map_C,mul_comm]

theorem cross_pair (ha:R.eval a=t*S.eval a) (hb:R.eval b=t*S.eval b)
    (h₁:R.derivative.eval a-t*S.derivative.eval a=w*S.eval a)
    (h₂:R.derivative.eval b-t*S.derivative.eval b=w*S.eval b)
    (ha':S.eval a≠0) (hb':S.eval b≠0) (hw:w≠0) :
    spotEval a b (cross R S)=0 ∧ spotEval a b (wheel 1 1 (cross R S))=0 ∧
    spotEval a b (cross R S).derivative≠0 := by
  have h₀:spotEval a b (cross R S)=0 := by
    simp [cross,spotEval,ha,hb]
    ring
  have h₃ (a b:K):spotEval a b (cross R S).derivative=
      R.eval a*S.derivative.eval b-S.eval a*R.derivative.eval b := by
    simp [spotEval,cross,derivative_mul,derivative_map]
  have hg:R.derivative.eval a=w*S.eval a+t*S.derivative.eval a:=sub_eq_iff_eq_add.mp h₁
  have hf:R.derivative.eval b=w*S.eval b+t*S.derivative.eval b:=sub_eq_iff_eq_add.mp h₂
  refine ⟨h₀,?_,?_⟩
  · rw [wheel,one_mul,one_mul,map_add,spotEval_swap,cross_swapped,map_neg,map_neg,h₃,h₃,
      ha,hb,hg,hf]
    ring
  rw [h₃,ha,hf]
  convert neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero ha' hw) hb') using 1
  ring

theorem slopes [CharP K 2130706433] (hc:IsCoprime R S) (hw:wr R S≠0)
    (hd:2*max R.natDegree S.natDegree<2130706433) :
    ∃ Zeta:K[X],Zeta≠0 ∧ ∀a b t w:K,Zeta.eval a≠0→S.eval a≠0→S.eval b≠0→w≠0→
      R.eval a=t*S.eval a→R.eval b=t*S.eval b→
      R.derivative.eval a-t*S.derivative.eval a=w*S.eval a→
      R.derivative.eval b-t*S.derivative.eval b=w*S.eval b→a=b := by
  have hl:=cross_degree R S
  obtain ⟨H,hh,hu⟩:=uniform (cross R S) (by rw [cross_swapped,natDegree_neg];omega)
  refine ⟨H,hh,?_⟩
  intro a b t w h ha hb hw' h₀ h₁ h₂ h₃
  obtain ⟨hp,hq,hr⟩:=cross_pair h₀ h₁ h₂ h₃ ha hb hw'
  exact period_cross (hu a b h hp hq hr) hc hw (by omega) (by omega)

end Aster71.Plane.Cubic.Grid.Arc.Shift
end
end
section
set_option maxHeartbeats 820000
set_option maxRecDepth 8000
noncomputable section
namespace Aster71.Plane.Cubic.Grid.Arc.Shift
open Polynomial Polynomial.Bivariate Koala29.Contact.Syl
open scoped Classical
variable {K:Type} [Field K] {P Q A B:K[X][X]} {R S:K[X]} {n d r g j:ℕ} {a b t:K}
local notation "xx" => Polynomial.X

variable [CharP K 2130706433] {Zeta:K[X]}

theorem wr_live (hc:IsCoprime R S) (hs:S≠0)
    (hp:0< max R.natDegree S.natDegree)
    (hd:2*max R.natDegree S.natDegree<2130706433) : wr R S≠0 := by
  intro h
  rw [wr,sub_eq_zero] at h
  by_cases hR:0<R.natDegree
  · have h₁:=hc.dvd_of_dvd_mul_right (show R∣R.derivative*S by rw [h];exact dvd_mul_right ..)
    exact (natDegree_derivative_lt (ne_of_gt hR)).not_ge
      (natDegree_le_of_dvd h₁ (derivative_live hR (by omega)))
  have hS:0<S.natDegree:=by omega
  have h₂:=hc.symm.dvd_of_dvd_mul_left (show S∣R*S.derivative by rw [←h];exact dvd_mul_left ..)
  exact (natDegree_derivative_lt (ne_of_gt hS)).not_ge
    (natDegree_le_of_dvd h₂ (derivative_live hS (by omega)))

theorem avoid_value (hc:IsCoprime R S) (hZ:Zeta≠0)
    (ht:t∉Zeta.roots.toFinset.image (fun a:K=>R.eval a/S.eval a))
    (h:R.eval a=t*S.eval a) : S.eval a≠0 ∧ Zeta.eval a≠0 := by
  have hs:S.eval a≠0:=by
    intro he
    obtain ⟨L,M,heq⟩:=hc
    apply one_ne_zero (α:=K)
    simpa [eval_add,eval_mul,h,he] using (congrArg (eval a) heq).symm
  refine ⟨hs,fun he=>ht ?_⟩
  exact Finset.mem_image.mpr ⟨a,Multiset.mem_toFinset.mpr ((mem_roots hZ).mpr he),(div_eq_iff hs).mpr h⟩

theorem avoid_top
    (ht:t≠R.coeff (max R.natDegree S.natDegree)/S.coeff (max R.natDegree S.natDegree))
    (hp:0< max R.natDegree S.natDegree) :
    (R-C t*S).natDegree=max R.natDegree S.natDegree := by
  refine le_antisymm ((natDegree_sub_le ..).trans (max_le_max le_rfl (natDegree_C_mul_le ..))) ?_
  apply le_natDegree_of_ne_zero
  rw [coeff_sub,coeff_C_mul,sub_ne_zero]
  intro he
  by_cases hs:S.natDegree<R.natDegree
  · rw [max_eq_left hs.le,coeff_eq_zero_of_natDegree_lt hs,mul_zero] at he
    exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (by omega:0<R.natDegree)) he
  rw [max_eq_right (le_of_not_gt hs)] at he ht
  exact ht ((div_eq_iff (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt
    (by omega:0<S.natDegree)))).mpr he).symm

theorem root_count [IsAlgClosed K] (hn:R≠0) (h:∀a:K,R.eval a=0→R.derivative.eval a≠0) :
    R.roots.toFinset.card=R.natDegree := by
  have he:IsCoprime R R.derivative := by
    refine (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed K K _ _).mpr ?_
    intro a
    exact (or_iff_not_imp_left.mpr
      (fun ha=>h a (not_not.mp ha)):R.eval a≠0 ∨ R.derivative.eval a≠0)
  rw [Multiset.toFinset_card_of_nodup (nodup_roots he)]
  exact (IsAlgClosed.splits R).natDegree_eq_card_roots.symm


def speed (R S:K[X]) (a:K):K := (wr R S).eval a/S.eval a^2

theorem regular [IsAlgClosed K] (hc:IsCoprime R S) (hs:S≠0) (hZ:Zeta≠0)
    (hp:0< max R.natDegree S.natDegree) (hd:2*max R.natDegree S.natDegree<2130706433) :
    ∃ E:Finset K,∀t∉E,∃ I:Finset K,I.card=max R.natDegree S.natDegree ∧
      (∀a∈I,Zeta.eval a≠0 ∧ R.eval a=t*S.eval a ∧ S.eval a≠0) ∧ Set.InjOn (speed R S) I := by
  have hw:=wr_live hc hs hp hd
  obtain ⟨L,hl,hr⟩:=slopes hc hw hd
  let D:=Zeta*(wr R S)*L
  let n:=max R.natDegree S.natDegree
  refine ⟨insert (R.coeff n/S.coeff n) (D.roots.toFinset.image (fun a:K=>R.eval a/S.eval a)),?_⟩
  intro t ht
  rw [Finset.mem_insert,not_or] at ht
  let J:=R-C t*S
  have hh:J.natDegree=max R.natDegree S.natDegree:=avoid_top ht.1 hp
  have hn:J≠0:=ne_zero_of_natDegree_gt (hp.trans_eq hh.symm)
  have h₀ (a:K) (h:J.eval a=0):Zeta.eval a≠0 ∧ R.eval a=t*S.eval a ∧
      S.eval a≠0 ∧ L.eval a≠0 ∧ speed R S a≠0 ∧
      R.derivative.eval a-t*S.derivative.eval a=speed R S a*S.eval a:=by
    rw [show J=R-C t*S from rfl,eval_sub,eval_mul,eval_C,sub_eq_zero] at h
    obtain ⟨hv,hg⟩:=avoid_value hc (mul_ne_zero (mul_ne_zero hZ hw) hl) ht.2 h
    rw [eval_mul,eval_mul] at hg
    refine ⟨left_ne_zero_of_mul (left_ne_zero_of_mul hg),h,hv,right_ne_zero_of_mul hg,
      div_ne_zero (right_ne_zero_of_mul (left_ne_zero_of_mul hg)) (pow_ne_zero _ hv),?_⟩
    rw [speed,wr,eval_sub,eval_mul,eval_mul,h]
    field_simp
  have h₁ (a:K) (h:J.eval a=0):J.derivative.eval a≠0:=by
    obtain ⟨_,_,hv,_,hs',h'⟩:=h₀ a h
    simpa [J,derivative_mul,h'] using (mul_ne_zero hs' hv)
  have h₂ (a:K) (ha:a∈J.roots.toFinset):=h₀ a ((mem_roots hn).mp (Multiset.mem_toFinset.mp ha))
  refine ⟨J.roots.toFinset,(root_count hn h₁).trans hh,?_,?_⟩
  · intro a ha
    obtain ⟨hz,hr',hs',_⟩:=h₂ a ha
    exact ⟨hz,hr',hs'⟩
  intro a ha b hb he
  obtain ⟨_,ha',hsa,hla,hw',h₃⟩:=h₂ a ha
  obtain ⟨_,hb',hsb,_,_,h₄⟩:=h₂ b hb
  rw [←he] at h₄
  exact hr a b t (speed R S a) hla hsa hsb hw' ha' hb' h₃ h₄

end Aster71.Plane.Cubic.Grid.Arc.Shift
end
end
set_option maxHeartbeats 820000
set_option maxRecDepth 8000
noncomputable section
namespace Aster71.Plane.Cubic.Grid.Arc.Shift
open Polynomial Polynomial.Bivariate Koala29.Contact.Syl
open scoped Classical
variable {K:Type} [Field K] {P Q A B:K[X][X]} {R S:K[X]} {n d r g j:ℕ} {a b t:K}
local notation "xx" => Polynomial.X

def cut (A B:K[X][X]) (t:K) := A-C (C t)*B
def dy (A B:K[X][X]) := A.derivative*B-A*B.derivative

theorem cut_right (hpp:P∣cut A B a) (hpq:P∣cut A B b) (hab:a≠b) : P∣B := by
  have hl:=dvd_sub hpq hpp
  rw [cut,cut,sub_sub_sub_cancel_left,←sub_mul,←map_sub,←map_sub] at hl
  have hu:IsUnit (C (C (a-b)):K[X][X]):=((isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hab)).map C).map C
  obtain ⟨D,hD⟩:=hu.exists_right_inv
  simpa only [mul_right_comm _ B D,hD,one_mul] using dvd_mul_of_dvd_left hl D

theorem avoid_prime (hc:IsRelPrime A B) (hp:Prime P) :
    ∃ E:Finset K,∀ t∉E,IsRelPrime (cut A B t) P := by
  by_cases hh:∃a:K,P∣cut A B a
  · obtain ⟨a,ha⟩:=hh
    refine ⟨{a},fun t ht=>(hp.irreducible.isRelPrime_iff_not_dvd.mpr ?_).symm⟩
    intro hg
    have hB:=cut_right hg ha (by simpa using ht)
    have hA:P∣A:=by simpa [cut] using dvd_add ha (dvd_mul_of_dvd_right hB (C (C a)))
    exact hp.not_isUnit (hc hA hB)
  exact ⟨∅,fun t _=>(hp.irreducible.isRelPrime_iff_not_dvd.mpr (fun h=>hh ⟨t,h⟩)).symm⟩

theorem avoid (hc:IsRelPrime A B) (hn:P≠0) :
    ∃ E:Finset K,∀t∉E,IsRelPrime (cut A B t) P := by
  induction P using UniqueFactorizationMonoid.induction_on_prime with
  | h₁=> contradiction
  | h₂ P hu=> exact ⟨∅,fun _ _ _ _ hd=>isUnit_of_dvd_one (hd.trans hu.dvd)⟩
  | h₃ P Q hp hq ih=>
    obtain ⟨E,he⟩:=ih hp
    obtain ⟨F,hf⟩:=avoid_prime hc hq
    refine ⟨E∪F,fun t ht=>?_⟩
    rw [Finset.mem_union,not_or] at ht
    exact (hf t ht.2).mul_right (he t ht.1)

theorem cut_degree (h:P∣cut A B a) (hn:¬IsUnit P)
    (hc:IsRelPrime (cut A B a) (dy A B)) : 0<P.natDegree := by
  by_contra! he
  have hv:P.derivative=0:=by rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero he),derivative_C]
  apply hn
  apply hc h
  have hg:P∣derivative (cut A B a):=by
    obtain ⟨D,hD⟩:=h
    rw [hD,derivative_mul,hv,zero_mul,zero_add]
    exact dvd_mul_right ..
  have hd:=dvd_sub (dvd_mul_of_dvd_left hg B) (dvd_mul_of_dvd_left h B.derivative)
  convert hd using 1
  simp [cut,dy,derivative_mul]
  ring

end Aster71.Plane.Cubic.Grid.Arc.Shift
end
end
section
set_option linter.all false
section
set_option maxHeartbeats 820000
set_option maxRecDepth 8000
noncomputable section
namespace Aster71.Plane.Cubic.Grid.Arc.Shift
open Polynomial Polynomial.Bivariate Koala29.Contact.Syl
open scoped Classical
variable {K:Type} [Field K] {P Q A B:K[X][X]} {R S:K[X]} {n d r g j:ℕ} {a b t:K}
local notation "xx" => Polynomial.X
variable {U V M N:K[X][X]} {e h:ℕ}

theorem turn (h:wheel U V A*B=A*wheel U V B) (t:K) (M:K[X][X]) :
    cut A B t∣wheel (B*M*U) (B*M*V) (cut A B t) := by
  have hw:wheel U V (cut A B t)=wheel U V A-C (C t)*wheel U V B:=by
    have hh:wheel U V (cut A B t + C (C t)*B)=wheel U V A:=by rw [cut,sub_add_cancel]
    rw [wheel_add,wheel_mul,wheel_C,derivative_C,map_zero,mul_zero,zero_mul,zero_add] at hh
    exact eq_sub_of_add_eq hh
  refine ⟨M*wheel U V B,?_⟩
  rw [show wheel (B*M*U) (B*M*V) (cut A B t)=B*M*wheel U V (cut A B t) from
    by unfold wheel;ring,hw,cut]
  linear_combination M*h



end Aster71.Plane.Cubic.Grid.Arc.Shift
end
end
section
set_option maxHeartbeats 920000
set_option maxRecDepth 9200
noncomputable section
namespace Aster71.Plane.Jet.Twin
open Polynomial Finset
open scoped Classical
variable {k R:Type} [Field k] [CommRing R] [IsDomain R] {p q:R[X]} {r:R}

theorem skip_prime (ι:k→+*R) (hp:Prime p) (hd:p.natDegree≠0) (hr:Prime r) :
    ∃D:Finset k,∀z∉D,IsRelPrime (p.eval (ι z)) r := by
  let I:Ideal R:=Ideal.span {r}
  letI : I.IsPrime:=(Ideal.span_singleton_prime hr.ne_zero).mpr hr
  let m:=Ideal.Quotient.mk I
  have hm (x:R):m x=0↔ r∣x:=Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  have hn:p.map m≠0 := by
    intro h
    have hv:C r∣p:= by
      rw [C_dvd_iff_dvd_coeff]
      intro n
      exact (hm _).mp (by rw [←coeff_map,h,coeff_zero])
    obtain ⟨W,hW⟩:=hv
    have hw: IsUnit W := (hp.irreducible.isUnit_or_isUnit hW).resolve_left
      (fun hu=>hr.not_isUnit (isUnit_C.mp hu))
    have ha:p∣C r:=by
      rw [hW]
      simpa using mul_dvd_mul_left (C r) (show W∣1 from hw.dvd)
    exact hd (Nat.eq_zero_of_le_zero ((natDegree_le_of_dvd ha (C_ne_zero.mpr hr.ne_zero)).trans_eq
      (natDegree_C _)))
  let he:={z:k | (p.map m).IsRoot (m (ι z))}
  have hfin:he.Finite:=(finite_setOfPred_isRoot hn).preimage (m.comp ι).injective.injOn
  refine ⟨hfin.toFinset,fun z hz=>(hr.irreducible.isRelPrime_iff_not_dvd.mpr ?_).symm⟩
  intro hx
  apply hz
  rw [Set.Finite.mem_toFinset]
  change (p.map m).eval (m (ι z))=0
  rw [eval_map_apply]
  exact (hm _).mpr hx

variable [UniqueFactorizationMonoid R]
theorem skip_static (ι:k→+*R) (hp:Prime p) (hd:p.natDegree≠0) (hr:r≠0) :
    ∃D:Finset k,∀z∉D,IsRelPrime (p.eval (ι z)) r := by
  induction r using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => contradiction
  | h₂ r hu => exact ⟨∅,fun _ _ _ _ h =>isUnit_of_dvd_unit h hu⟩
  | h₃ u v hu hv ih =>
    obtain ⟨D,hD⟩:=ih hu
    obtain ⟨E,hE⟩:=skip_prime ι hp hd hv
    refine ⟨D∪E,fun z hz=>?_⟩
    rw [Finset.mem_union,not_or] at hz
    exact (hE z hz.2).mul_right (hD z hz.1)

theorem skip_eval (ι:k→+*R) (hp:Prime p) (hd:p.natDegree≠0) (hc:IsRelPrime p q) :
    ∃D:Finset k,∀z∉D,IsRelPrime (p.eval (ι z)) (q.eval (ι z)) := by
  have hn:=Koala29.Contact.resultant_ne_of_relPrime hp.ne_zero hc le_rfl
  obtain ⟨A,B,_,_,he⟩:=exists_mul_add_mul_eq_C_resultant p q le_rfl le_rfl (.inl hd)
  obtain ⟨D,hD⟩:=skip_static ι hp hd hn
  refine ⟨D,fun z hz r h₁ h₂=>hD z hz h₁ ?_⟩
  have hv:=congrArg (eval (ι z)) he
  simp only [eval_add,eval_mul,eval_C] at hv
  rw [←hv]
  exact dvd_add (dvd_mul_of_dvd_left h₁ _) (dvd_mul_of_dvd_left h₂ _)

end Aster71.Plane.Jet.Twin
end
end
section
set_option maxHeartbeats 185000
set_option maxRecDepth 9200
noncomputable section
namespace Aster71.Plane.Jet.Twin
open MvPolynomial Finset Cubic.Grid.Arc Cubic.Grid.Arc.Tag
open scoped Classical
variable {k:Type} [Field k] {P Q F G:Poly k} {a b:Axis k} {z:k} {u v:ℕ}
local notation "pc" => Polynomial.C
local notation "cc" => (MvPolynomial.C.comp Polynomial.C:k→+*Poly k)
open Sieve
variable {σ:k→+*k} {α:Type} {Γ:Finset k} {g:k→Polynomial k} {S T:k→k}
  {I:Finset α} {site value:α→k}
local notation "η" => pderiv (2:Fin 4)

abbrev Slate (k:Type) [Field k] := MvPolynomial (Fin 3) (Polynomial k)
def divide (k:Type) [Field k] : Poly k ≃+* Polynomial (Slate k) :=
  ((renameEquiv (Polynomial k) (Equiv.swap 0 3)).trans (finSuccEquiv (Polynomial k) 3)).toRingEquiv

theorem divide_degree (P:Poly k) : (divide k P).natDegree=degreeOf 3 P := by
  change ((renameEquiv (Polynomial k) (Equiv.swap 0 3)).trans (finSuccEquiv (Polynomial k) 3) P).natDegree=_
  rw [AlgEquiv.trans_apply,natDegree_finSuccEquiv,renameEquiv_apply]
  exact degreeOf_rename_of_injective (Equiv.swap 0 3).injective 3

def slate (z:k) : Poly k →+* Slate k :=
  (Polynomial.evalRingHom (MvPolynomial.C (pc z))).comp (divide k).toRingHom

theorem slate_stamp (z:k) (P:Poly k) :
    divide k (stamp z P)=pc (slate z P) := by
  suffices (divide k).toRingHom.comp (stamp z)=Polynomial.C.comp (slate z) from DFunLike.congr_fun this P
  apply MvPolynomial.ringHom_ext
  · intro p;simp [stamp,slate,divide,renameEquiv_apply,finSuccEquiv_apply]
  intro i
  fin_cases i <;> simp [stamp,slate,divide,renameEquiv_apply,finSuccEquiv_apply] 
  · change pc (MvPolynomial.X 2 : Slate k) = pc (Polynomial.eval (C (pc z)) (pc (MvPolynomial.X 2)))
    rw [Polynomial.eval_C]
  · change pc (MvPolynomial.X 0 : Slate k) = pc (Polynomial.eval (C (pc z)) (pc (MvPolynomial.X 0)))
    rw [Polynomial.eval_C]
  · change pc (MvPolynomial.X 1 : Slate k) = pc (Polynomial.eval (C (pc z)) (pc (MvPolynomial.X 1)))
    rw [Polynomial.eval_C]

theorem slate_id (z:k) (P:Poly k) : slate z (stamp z P)=slate z P := by
  change (divide k (stamp z P)).eval _ = _
  rw [slate_stamp,Polynomial.eval_C]

theorem remain_free (hf:Prime F) (hd:degreeOf 3 F=2) (hw:degreeOf 2 F=1)
    (hn:η F≠0) (hy:degreeOf 2 (η F)=0) :
    ∃D:Finset k,∀z∉D,IsRelPrime (slate z F) (slate z (η F)) := by
  have hp:Prime (divide k F):=(MulEquiv.prime_iff (divide k).toMulEquiv).mpr hf
  have hh:(divide k F).natDegree≠0:=by rw [divide_degree,hd];decide
  have hx:IsRelPrime (divide k F) (divide k (η F)) := by
    apply hp.irreducible.isRelPrime_iff_not_dvd.mpr
    intro h
    have hm:=map_dvd (divide k).symm h
    simp only [RingEquiv.symm_apply_apply] at hm
    have :=degree_dvd hm hn 2
    omega
  exact skip_eval (C.comp pc:k→+*Slate k) hp hh hx

end Aster71.Plane.Jet.Twin
end
end
section
set_option maxHeartbeats 220000
set_option maxRecDepth 9200
noncomputable section
namespace Aster71.Plane.Jet.Twin
open MvPolynomial Finset Cubic.Grid.Arc Cubic.Grid.Arc.Tag
open scoped Classical
variable {k:Type} [Field k] {P Q F G:Poly k} {a b:Axis k} {z:k} {u v:ℕ}
local notation "pc" => Polynomial.C
local notation "cc" => (MvPolynomial.C.comp Polynomial.C:k→+*Poly k)
open Sieve
variable {σ:k→+*k} {α:Type} {Γ:Finset k} {g:k→Polynomial k} {S T:k→k}
  {I:Finset α} {site value:α→k}
local notation "η" => pderiv (2:Fin 4)

def back (k:Type) [Field k] : Slate k →+* Poly k :=
  (divide k).symm.toRingHom.comp pc

theorem back_slate (z:k) (P:Poly k) : back k (slate z P)=stamp z P := by
  change (divide k).symm (pc (slate z P))=_
  rw [←slate_stamp,RingEquiv.symm_apply_apply]

theorem slate_dvd (h:IsRelPrime (slate z F) (slate z P)) (e:stamp z F*Q=G*stamp z P)
    (he:stamp z G=G) : stamp z F∣G := by
  have hh:=congrArg (slate z) e
  rw [map_mul,map_mul,slate_id,slate_id] at hh
  have hd:slate z F∣slate z G*slate z P:=by rw [←hh];exact dvd_mul_right ..
  have hv:=map_dvd (back k) (h.dvd_of_dvd_mul_right hd)
  rwa [back_slate,back_slate,he] at hv

theorem stamp_self (z t:k) (P:Poly k) : stamp z (stamp t P)=stamp t P := by
  have h : slate z (stamp t P)=slate t P := by
    change (divide k (stamp t P)).eval _ = _
    rw [slate_stamp,Polynomial.eval_C]
  rw [←back_slate,h,back_slate]

theorem undo {τ:k→+*k} (h:∀z,τ (σ z)=z) (P:Poly k) :
    changeField τ (changeField σ P)=P := by
  have he:(Polynomial.mapRingHom τ).comp (Polynomial.mapRingHom σ) = RingHom.id _ := by
    apply Polynomial.ringHom_ext
    · intro c;simp [h]
    simp
  simp [changeField,MvPolynomial.map_map,he,MvPolynomial.map_id]

theorem pair_dvd {t:k} (h:IsRelPrime (slate z F) (slate z P))
    (e:changeField σ (stamp z F)*stamp t Q=stamp t G*changeField σ (stamp z P))
    {τ:k→+*k} (ht:∀z,τ (σ z)=z) (hb:∀z,σ (τ z)=z) :
    changeField σ (stamp z F)∣stamp t G := by
  have hv:=congrArg (changeField τ) e
  rw [map_mul,map_mul,undo ht,undo ht] at hv
  have hd:stamp z (changeField τ (stamp t G))=changeField τ (stamp t G) := by
    have ha:stamp (σ z) (stamp t G)=stamp t G:=stamp_self ..
    rw [←ht z,stamp_lift,ha]
  have hh:=map_dvd (changeField σ) (slate_dvd h hv hd)
  rwa [undo hb] at hh

end Aster71.Plane.Jet.Twin
end
end
section
set_option maxHeartbeats 920000
set_option maxRecDepth 9200
noncomputable section
namespace Aster71.Plane.Jet.Twin
open MvPolynomial Finset Cubic.Grid.Arc Cubic.Grid.Arc.Tag
open scoped Classical
variable {k:Type} [Field k] {P Q F G:Poly k} {a b:Axis k} {z:k} {u v:ℕ}
local notation "pc" => Polynomial.C
local notation "cc" => (MvPolynomial.C.comp Polynomial.C:k→+*Poly k)
open Sieve
variable {σ:k→+*k} {α:Type} {Γ:Finset k} {g:k→Polynomial k} {S T:k→k}
  {I:Finset α} {site value:α→k}
local notation "η" => pderiv (2:Fin 4)

theorem scalar_unit (h:Associated P Q) : ∃c:k,c≠0 ∧ P * cc c = Q := by
  obtain ⟨w,hw⟩:=h
  obtain ⟨p,hp,hp'⟩:=MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp w.isUnit
  obtain ⟨c,hc,hc'⟩:=Polynomial.isUnit_iff.mp hp
  refine ⟨c,hc.ne_zero,?_⟩
  rwa [RingHom.comp_apply,hc',←hp']

theorem stamp_pair {t:k} (h:IsRelPrime (slate z F) (slate z P))
    (h':IsRelPrime (slate t G) (slate t Q))
    (e:changeField σ (stamp z F)*stamp t Q=stamp t G*changeField σ (stamp z P))
    {τ:k→+*k} (ht:∀z,τ (σ z)=z) (hb:∀z,σ (τ z)=z) :
    ∃c:k,c≠0 ∧ changeField σ (stamp z F)*cc c=stamp t G := by
  refine scalar_unit (associated_of_dvd_dvd (pair_dvd h e ht hb) ?_)
  have hd:stamp t (changeField σ (stamp z F))=changeField σ (stamp z F) := by
    rw [←hb t,stamp_lift,stamp_self]
  exact slate_dvd h' e.symm hd

theorem generic_free (hf:Prime F) (hd:degreeOf 3 F=2) (hw:degreeOf 2 F=1)
    (hl:limited 14 2 2 F) :
    ∃D:Finset k,∀z∉D,IsRelPrime (slate z F) (slate z (η F)) := by
  obtain ⟨P,Q,hf',hp,hq,hn⟩:=linear_parts hl hw
  have hh:η F=Q:=by rw [hf',map_add,pderiv_mul,hp.deriv,hq.deriv,pderiv_X_self];ring
  exact remain_free hf hd hw (hh.symm ▸ hn) (hh.symm ▸ hq.free)

theorem extracted [CharP k 2130706433] (hF:Prime F) (hG:Prime G)
    (hu:limited 14 2 2 F) (hv:limited 14 2 2 G)
    (hd:degreeOf 3 F=2) (he:degreeOf 3 G=2) (hf:degreeOf 2 F=1) (hg:degreeOf 2 G=1)
    (h:changeField σ (bare a (thrust F))*bare b (η G)=
      bare b (thrust G)*changeField σ (bare a (η F)))
    {τ:k→+*k} (ht:∀z,τ (σ z)=z) (hb:∀z,σ (τ z)=z) :
    ∃A B:Finset k,∀z:k,z∈Domain a→σ z∈Domain b→a.tag z∉A→b.tag (σ z)∉B→
      ∃c:k,c≠0 ∧ changeField σ (stamp (a.tag z) F)*cc c=stamp (b.tag (σ z)) G := by
  obtain ⟨A,hA⟩:=generic_free hF hd hf hu
  obtain ⟨B,hB⟩:=generic_free hG he hg hv
  refine ⟨A,B,fun z ha hb' h₁ h₂=>?_⟩
  exact stamp_pair (hA _ h₁) (hB _ h₂) (locked hu hv hf hg ha hb' h) ht hb

end Aster71.Plane.Jet.Twin
end
end
section
set_option maxHeartbeats 920000
set_option maxRecDepth 9200
noncomputable section
namespace Aster71.Plane.Jet.Twin
open MvPolynomial Finset Cubic.Grid.Arc Cubic.Grid.Arc.Tag
open scoped Classical
variable {k:Type} [Field k] {P Q F G:Poly k} {a b:Axis k} {z:k} {u v:ℕ}
local notation "pc" => Polynomial.C
local notation "cc" => (MvPolynomial.C.comp Polynomial.C:k→+*Poly k)
open Sieve
variable {σ:k→+*k} {α:Type} {Γ:Finset k} {g:k→Polynomial k} {S T:k→k}
  {I:Finset α} {site value:α→k}
local notation "η" => pderiv (2:Fin 4)

def Mirror (F G:Poly k) : Prop :=
  ∀D E:Finset k,∃u v c:k,u∉D ∧ v∉E ∧ c≠0 ∧ stamp u F*cc c=stamp v G

theorem Mirror.symm (h:Mirror F G) : Mirror G F := by
  intro D E
  obtain ⟨u,v,c,hu,hv,hc,he⟩:=h E D
  refine ⟨v,u,c⁻¹,hv,hu,inv_ne_zero hc,?_⟩
  rw [←he,mul_assoc,←map_mul,mul_inv_cancel₀ hc,map_one,mul_one]

theorem bad_tags (a:Axis k) (D:Finset k) :
    {z:k | z∉Domain a ∨ a.tag z∈D}.Finite := by
  have hh (c:k) : {z:k | (a.V-pc c*a.U).IsRoot z}.Finite :=
    Polynomial.finite_setOfPred_isRoot (a.sparse c)
  refine ((Polynomial.finite_setOfPred_isRoot a.active).union
    (D.finite_toSet.biUnion (fun c _=>hh c))).subset ?_
  intro z hz
  by_cases hu:z∈Domain a
  · right
    have hv:a.tag z∈D:=hz.resolve_left (not_not.mpr hu)
    refine Set.mem_iUnion.mpr ⟨a.tag z,Set.mem_iUnion.mpr ⟨hv,?_⟩⟩
    change (a.V-pc (a.tag z)*a.U).eval z=0
    rw [Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_C,a.ratio z hu,mul_comm,sub_self]
  left
  exact not_not.mp hu

variable [CharP k 2130706433] [Infinite k]
theorem mirrored (hF:Prime F) (hG:Prime G)
    (hs:Sample Γ g I site value) (hcount:10000000000000000≤Γ.card)
    (hf:Covers Γ g S F) (hg:Covers Γ g T G)
    (ha:a.U.natDegree≤360) (hb:a.V.natDegree≤360)
    (hc:b.U.natDegree≤360) (hd:b.V.natDegree≤360)
    (hfix:∀z∈Γ,(g z).map σ=g z)
    (hz:∀z∈Γ,z∈Domain a ∧ S z=a.tag z)
    (ht:∀z∈Γ,σ z∈Domain b ∧ T z=b.tag (σ z))
    (h₁:degreeOf 3 F=2) (h₂:degreeOf 3 G=2)
    (hσ:∀z,σ z ^ 2130706433 = z) : Mirror (changeField σ F) G := by
  have hbσ:Function.Bijective σ:=⟨σ.injective,fun z=>⟨z^2130706433,by rw [map_pow,hσ]⟩⟩
  let e:=RingEquiv.ofBijective σ hbσ
  let τ:=e.symm.toRingHom
  have hτσ (z:k):τ (σ z)=z:=e.symm_apply_apply z
  have hστ (z:k):σ (τ z)=z:=e.apply_symm_apply z
  have he:=agrees_bare hs hcount hf hg ha hb hc hd hfix hz ht
  obtain ⟨A,B,hAB⟩:=extracted hF hG hf.size hg.size h₁ h₂ hf.linear hg.linear he hτσ hστ
  intro D E
  obtain ⟨z,hz⟩:=Infinite.exists_notMem_finset
    ((bad_tags a (A∪D.image τ)).union ((bad_tags b (B∪E)).preimage σ.injective.injOn)).toFinset
  simp only [Set.Finite.mem_toFinset,Set.mem_union,Set.mem_setOf_eq,Set.mem_preimage,
    Finset.mem_union,not_or,not_not] at hz
  obtain ⟨⟨hza,hza',hzd⟩,hzb,hzb',hze⟩:=hz
  obtain ⟨c,hc,he⟩:=hAB z hza hzb hza' hzb'
  refine ⟨σ (a.tag z),b.tag (σ z),c,fun hd=>hzd ?_,hze,hc,?_⟩
  · exact Finset.mem_image.mpr ⟨_,hd,hτσ _⟩
  rwa [stamp_lift]

end Aster71.Plane.Jet.Twin
end
end
section
set_option maxHeartbeats 920000
set_option maxRecDepth 9200
noncomputable section
namespace Aster71.Plane.Jet.Twin
open MvPolynomial Finset Cubic.Grid.Arc Cubic.Grid.Arc.Tag
open scoped Classical
variable {k:Type} [Field k] {P Q F G:Poly k} {a b:Axis k} {z:k} {u v:ℕ}
local notation "pc" => Polynomial.C
local notation "cc" => (MvPolynomial.C.comp Polynomial.C:k→+*Poly k)
open Sieve
variable {σ:k→+*k} {α:Type} {Γ:Finset k} {g:k→Polynomial k} {S T:k→k}
  {I:Finset α} {site value:α→k}
local notation "η" => pderiv (2:Fin 4)

theorem back_fixed (A:Slate k) (t:k) : stamp t (back k A)=back k A := by
  rw [←back_slate]
  have h:slate t (back k A)=A:=by
    change (divide k ((divide k).symm (pc A))).eval _=A
    rw [RingEquiv.apply_symm_apply,Polynomial.eval_C]
  rw [h]

theorem stamp_static (h:degreeOf 3 P=0) (t:k) : stamp t P=P := by
  have hn:(divide k P).natDegree=0:=(divide_degree _).trans h
  have hi:back k ((divide k P).coeff 0)=P := by
    change (divide k).symm (pc ((divide k P).coeff 0))=P
    rw [←Polynomial.eq_C_of_natDegree_eq_zero hn,RingEquiv.symm_apply_apply]
  simpa only [hi] using back_fixed ((divide k P).coeff 0) t

theorem sliced (hg:degreeOf 3 G≤2) :
    ∃A B D:Poly k,G=A+B*MvPolynomial.X 3+D*MvPolynomial.X 3^2 ∧
      ∀t:k,stamp t G=A+B*cc t+D*(cc t)^2 := by
  have he:=Match.as_quad ((divide_degree G).trans_le hg)
  have hx:(divide k).symm Polynomial.X=(MvPolynomial.X 3:Poly k):=by
    apply (divide k).injective
    rw [RingEquiv.apply_symm_apply]
    simp [divide,renameEquiv_apply,finSuccEquiv_apply]
  apply_fun (divide k).symm at he
  simp only [Match.quad,RingEquiv.symm_apply_apply,map_add,map_mul,map_pow,hx] at he
  let a (n:ℕ):=back k ((divide k G).coeff n)
  have hh:G=a 0+a 1*MvPolynomial.X 3+a 2*MvPolynomial.X 3^2:=by
    change G=a 2*MvPolynomial.X 3^2+a 1*MvPolynomial.X 3+a 0 at he
    linear_combination he
  refine ⟨a 0,a 1,a 2,hh,?_⟩
  intro t
  have hv:stamp t (MvPolynomial.X 3:Poly k)=cc t:=by simp [stamp]
  conv_lhs => rhs; rw [hh]
  simp only [a,map_add,map_mul,map_pow,hv,back_fixed]

theorem pure_quotient {R:Poly k→Prop} (h₂:∀{P},R P→∀c:k,R (P*cc c))
    (h:R (F*cc z)) (hn:z≠0) : R F := by
  have hh:=h₂ h z⁻¹
  rwa [mul_assoc,←map_mul,mul_inv_cancel₀ hn,map_one,mul_one] at hh

theorem bridge (h:Mirror F G) (hg:degreeOf 3 G≤2) (R:Poly k→Prop)
    (h₀:∀z:k,R (stamp z F)) (h₁:∀{P Q},R P→R Q→R (P-Q))
    (h₂:∀{P},R P→∀c:k,R (P*cc c)) :
    ∃A B D:Poly k,G=A+B*MvPolynomial.X 3+D*MvPolynomial.X 3^2 ∧ R A ∧ R B ∧ R D := by
  obtain ⟨A,B,D,hG,hz⟩:=sliced hg
  have hs (L:Finset k) : ∃t∉L,R (A+B*cc t+D*(cc t)^2) := by
    obtain ⟨s,t,c,_,ht,_,he⟩:=h ∅ L
    exact ⟨t,ht,by rw [←hz,←he];exact h₂ (h₀ s) c⟩
  obtain ⟨a,_,ha⟩:=hs ∅
  obtain ⟨b,hb',hb⟩:=hs {a}
  obtain ⟨c,hc',hc⟩:=hs {a,b}
  simp at hb' hc'
  have h₃ (t:k) (ht:t≠a) (hr:R (A+B*cc t+D*(cc t)^2)) : R (B+D*cc (a+t)) := by
    apply pure_quotient h₂ _ (sub_ne_zero.mpr ht)
    convert h₁ hr ha using 1
    rw [map_sub,map_add]
    ring
  have hD:R D:=by
    apply pure_quotient h₂ _ (sub_ne_zero.mpr hc'.2)
    convert h₁ (h₃ c hc'.1 hc) (h₃ b hb' hb) using 1
    rw [map_sub,map_add,map_add]
    ring
  have hB:R B:=by simpa using h₁ (h₃ b hb' hb) (h₂ hD (a+b))
  refine ⟨A,B,D,hG,?_,hB,hD⟩
  have ht:=h₁ (h₁ ha (h₂ hD (a^2))) (h₂ hB a)
  simpa [map_pow] using ht

end Aster71.Plane.Jet.Twin
end
end
set_option maxHeartbeats 920000
set_option maxRecDepth 9200
noncomputable section
namespace Aster71.Plane.Jet.Twin
open MvPolynomial Finset Cubic.Grid.Arc Cubic.Grid.Arc.Tag
open scoped Classical
variable {k:Type} [Field k] {P Q F G:Poly k} {a b:Axis k} {z:k} {u v:ℕ}
local notation "pc" => Polynomial.C
local notation "cc" => (MvPolynomial.C.comp Polynomial.C:k→+*Poly k)
open Sieve
variable {σ:k→+*k} {α:Type} {Γ:Finset k} {g:k→Polynomial k} {S T:k→k}
  {I:Finset α} {site value:α→k}
local notation "η" => pderiv (2:Fin 4)
open Radius
variable {M N:Poly k} {i:Fin 4}

theorem stamp_der (h:i≠3) (z:k) (P:Poly k) :
    pderiv i (stamp z P)=stamp z (pderiv i P) := by
  have hx (m:Fin 4) : pderiv i (stamp z (MvPolynomial.X m))=stamp z (pderiv i (MvPolynomial.X m)) := by
    by_cases ht:m=3
    · subst m;simp [pderiv_X,stamp,h,Ne.symm h]
    by_cases hm:m=i <;> simp [pderiv_X,stamp,ht,Pi.single_apply,hm,h]
  induction P using MvPolynomial.induction_on with
  | C c => simp [stamp]
  | add A B ha hb => simp [ha,hb]
  | mul_X A u ha => rw [map_mul,pderiv_mul,ha,hx,pderiv_mul,map_add,map_mul,map_mul]

theorem Mirror.deriv (h:Mirror F G) (hi:i≠3) : Mirror (pderiv i F) (pderiv i G) := by
  intro D E
  obtain ⟨u,v,c,hu,hv,hc,he⟩:=h D E
  refine ⟨u,v,c,hu,hv,hc,?_⟩
  have ht:=congrArg (pderiv i) he
  rwa [pderiv_mul,stamp_der hi,stamp_der hi,RingHom.comp_apply,pderiv_C,mul_zero,add_zero] at ht

theorem Mirror.divides (h:Mirror F G) (hg:degreeOf 3 G≤2)
    (hm:degreeOf 3 M=0) (hd:M∣F) : M∣G := by
  have hv (u:k):M∣stamp u F:=by
    have hh:=map_dvd (stamp u) hd
    rwa [stamp_static hm] at hh
  obtain ⟨A,B,D,rfl,h₁,h₂,h₃⟩:=bridge h hg (fun P=>M∣P) hv
    (fun h₁ h₂=>dvd_sub h₁ h₂) (fun h _=>dvd_mul_of_dvd_left h _)
  exact dvd_add (dvd_add h₁ (dvd_mul_of_dvd_left h₂ _)) (dvd_mul_of_dvd_left h₃ _)

theorem Mirror.remove (h:Mirror F G) (hf:degreeOf 3 F≤2) (hg:degreeOf 3 G≤2)
    (he:F=M*P) (he':G=N*Q) (hs:Solid M) (ht:Solid N)
    (hm:M≠0) (hn:N≠0) (hp:Aster71.Plane.Jet.Radius.Cleared P) (hq:Aster71.Plane.Jet.Radius.Cleared Q) :
    (∃c:k,c≠0 ∧ M*cc c=N) ∧ Mirror P Q := by
  have h₁:=h.divides hg hs.2.2 (show M∣F from ⟨_,he⟩)
  have h₂:=h.symm.divides hf ht.2.2 (show N∣G from ⟨_,he'⟩)
  rw [he'] at h₁
  rw [he] at h₂
  have hd:M∣N:=(hq _ hs hm).symm.dvd_of_dvd_mul_right h₁
  have hd':N∣M:=(hp _ ht hn).symm.dvd_of_dvd_mul_right h₂
  obtain ⟨c,hc,hc'⟩:=scalar_unit (associated_of_dvd_dvd hd hd')
  refine ⟨⟨_,hc,hc'⟩,?_⟩
  intro D E
  obtain ⟨u,v,z,hu,hv,hz,he₀⟩:=h D E
  rw [he,he',map_mul,map_mul,stamp_static hs.2.2,stamp_static ht.2.2,←hc'] at he₀
  refine ⟨u,v,z/c,hu,hv,div_ne_zero hz hc,?_⟩
  apply mul_left_cancel₀ hn
  have hh:c*(z/c)=z:=by field_simp
  rw [←hc']
  convert he₀ using 1
  rw [mul_mul_mul_comm,←map_mul,hh]

end Aster71.Plane.Jet.Twin
end
end
section
set_option linter.all false
section
set_option maxHeartbeats 920000
set_option maxRecDepth 9200
noncomputable section
namespace Aster71.Plane.Jet.Twin
open MvPolynomial Finset Cubic.Grid.Arc Cubic.Grid.Arc.Tag
open scoped Classical
variable {k:Type} [Field k] {P Q F G:Poly k} {a b:Axis k} {z:k} {u v:ℕ}
local notation "pc" => Polynomial.C
local notation "cc" => (MvPolynomial.C.comp Polynomial.C:k→+*Poly k)
open Sieve
variable {σ:k→+*k} {α:Type} {Γ:Finset k} {g:k→Polynomial k} {S T:k→k}
  {I:Finset α} {site value:α→k}
local notation "η" => pderiv (2:Fin 4)
open Radius
variable {M N:Poly k} {i:Fin 4}

theorem stamp_size (t:k) (P:Poly k) (hi:i≠3) :
    degreeOf i (stamp t P) ≤ degreeOf i P := by
  conv_lhs => rw [P.as_sum,map_sum]
  refine (MvPolynomial.degreeOf_sum_le ..).trans (Finset.sup_le fun e he => ?_)
  rw [stamp,MvPolynomial.eval₂Hom_monomial,Finsupp.prod_pow]
  apply (MvPolynomial.degreeOf_C_mul_le ..).trans
  apply (MvPolynomial.degreeOf_prod_le ..).trans
  refine le_trans (Finset.sum_le_sum (fun l _ => MvPolynomial.degreeOf_pow_le ..)) ?_
  rw [Finset.sum_eq_single i]
  · simpa [MvPolynomial.degreeOf_X,hi] using MvPolynomial.monomial_le_degreeOf i he
  · intro l _ hl
    by_cases h : l=3 <;> simp [h,MvPolynomial.degreeOf_X,Ne.symm hl,hi]
  · simp

theorem Mirror.le (h:Mirror F G) (hg:degreeOf 3 G≤2) (hi:i≠3) : degreeOf i G≤degreeOf i F := by
  obtain ⟨A,B,D,rfl,h₁,h₂,h₃⟩:=bridge h hg (fun P=>degreeOf i P≤degreeOf i F)
    (fun u=>stamp_size u F hi)
    (fun h₁ h₂=>(degreeOf_sub_le ..).trans (max_le h₁ h₂))
    (fun h _=>(degreeOf_mul_le ..).trans (by simpa using h))
  apply (degreeOf_add_le ..).trans
  exact max_le ((degreeOf_add_le ..).trans (max_le h₁
    ((degreeOf_mul_le ..).trans (by simpa [degreeOf_X,hi] using h₂))))
    ((degreeOf_mul_le ..).trans (by rw [degreeOf_pow_eq _ _ _ (X_ne_zero _)];simpa [degreeOf_X,hi] using h₃))

theorem Mirror.degree (h:Mirror F G) (hf:degreeOf 3 F≤2) (hg:degreeOf 3 G≤2) (hi:i≠3) :
    degreeOf i F=degreeOf i G := le_antisymm (h.symm.le hf hi) (h.le hg hi)

theorem lifted_solid (σ:k→+*k) (hm:Solid M) : Solid (changeField σ M) :=
  ⟨Nat.eq_zero_of_le_zero ((lift_width ..).trans hm.1.le),
    Nat.eq_zero_of_le_zero ((lift_width ..).trans hm.2.1.le),
    Nat.eq_zero_of_le_zero ((lift_width ..).trans hm.2.2.le)⟩

theorem lift_nonzero (σ:k→+*k) (hn:M≠0) : changeField σ M≠0 :=
  (map_ne_zero_iff _ (MvPolynomial.map_injective _ (Polynomial.map_injective σ σ.injective))).mpr hn

theorem lifted_cleared {τ:k→+*k} (ht:∀z,τ (σ z)=z) (hb:∀z,σ (τ z)=z)
    (hp:Aster71.Plane.Jet.Radius.Cleared P) : Aster71.Plane.Jet.Radius.Cleared (changeField σ P) := by
  intro M hs hn A hv hw
  have he:=map_dvd (changeField τ) hv
  rw [undo ht] at he
  have hu:=hp _ (lifted_solid τ hs) (lift_nonzero τ hn) he (map_dvd (changeField τ) hw)
  have hx:=hu.map (changeField σ)
  rwa [undo hb] at hx

end Aster71.Plane.Jet.Twin
end
end
section
set_option maxHeartbeats 920000
set_option maxRecDepth 9200
noncomputable section
namespace Aster71.Plane.Jet.Twin
open MvPolynomial Finset Cubic.Grid.Arc Cubic.Grid.Arc.Tag
open scoped Classical
variable {k:Type} [Field k] {P Q F G:Poly k} {a b:Axis k} {z:k} {u v:ℕ}
local notation "pc" => Polynomial.C
local notation "cc" => (MvPolynomial.C.comp Polynomial.C:k→+*Poly k)
open Sieve
variable {σ:k→+*k} {α:Type} {Γ:Finset k} {g:k→Polynomial k} {S T:k→k}
  {I:Finset α} {site value:α→k}
local notation "η" => pderiv (2:Fin 4)
open Radius
variable {M N:Poly k} {i:Fin 4}

theorem lift_degree (σ:k→+*k) (i:Fin 4) (P:Poly k) :
    degreeOf i (changeField σ P)=degreeOf i P := by
  apply le_antisymm (lift_width ..)
  apply degreeOf_le_iff.mpr
  exact fun m hm => monomial_le_degreeOf _ <| mem_support_iff.mpr <| by
    rw [changeField,coeff_map]
    exact (map_ne_zero_iff _ (Polynomial.map_injective σ σ.injective)).mpr (mem_support_iff.mp hm)

theorem Mirror.project (h:Mirror (changeField σ F) G)
    (hf:degreeOf 3 F≤2) (hg:degreeOf 3 G≤2)
    (he:η F=M*P) (he':η G=N*Q) (hs:Solid M) (ht:Solid N)
    (hm:M≠0) (hn:N≠0) (hp:Aster71.Plane.Jet.Radius.Cleared P) (hq:Aster71.Plane.Jet.Radius.Cleared Q)
    (hσ:∀z,σ z ^ 2130706433 = z) :
    (∃c:k,c≠0 ∧ changeField σ M*cc c=N) ∧ Mirror (changeField σ P) Q ∧
    degreeOf 0 M=degreeOf 0 N ∧ degreeOf 0 P=degreeOf 0 Q := by
  have hbσ:Function.Bijective σ:=⟨σ.injective,fun z=>⟨z^2130706433,by rw [map_pow,hσ]⟩⟩
  let e:=RingEquiv.ofBijective σ hbσ
  let τ:=e.symm.toRingHom
  have hτσ (z:k):τ (σ z)=z:=e.symm_apply_apply z
  have hστ (z:k):σ (τ z)=z:=e.apply_symm_apply z
  have hfp:degreeOf 3 (η F)≤2:=by
    have hq':=part_bound F 3 2
    simp at hq';omega
  have hgq:degreeOf 3 (η G)≤2:=by
    have hq':=part_bound G 3 2
    simp at hq';omega
  have hh:Mirror (changeField σ (η F)) (η G):=by
    have hh':=h.deriv (i:=2) Dp
    simpa only [changeField,pderiv_map] using hh'
  obtain ⟨h₁,h₂⟩:=hh.remove ((lift_width ..).trans hfp) hgq
    (show changeField σ (η F)=changeField σ M*changeField σ P by rw [he,map_mul]) he'
    (lifted_solid σ hs) ht (lift_nonzero σ hm) hn (lifted_cleared hτσ hστ hp) hq
  refine ⟨h₁,h₂,?_,?_⟩
  · obtain ⟨c,hc,rfl⟩:=h₁
    have hv:cc c≠0:=by simpa using hc
    rw [degreeOf_mul_eq (lift_nonzero σ hm) hv,lift_degree,RingHom.comp_apply,degreeOf_C,Nat.add_zero]
  by_cases h₀:P=0
  · subst P
    have hz:=h₂.le (i:=0) (by
      by_contra! hu
      have hq₀:Q≠0:=by intro hq';simp [hq'] at hu
      rw [he',degreeOf_mul_eq hn hq₀] at hgq
      omega) Dp
    simp only [map_zero,degreeOf_zero] at hz ⊢
    omega
  have hf₁:degreeOf 3 (changeField σ P)≤2:=by
    rw [he,degreeOf_mul_eq hm h₀] at hfp
    rw [lift_degree];omega
  have hg₁:degreeOf 3 Q≤2:=by
    by_cases hq₀:Q=0
    · simp [hq₀]
    rw [he',degreeOf_mul_eq hn hq₀] at hgq
    omega
  simpa only [lift_degree] using h₂.degree hf₁ hg₁ (i:=0) Dp

end Aster71.Plane.Jet.Twin
end
end
section
set_option maxHeartbeats 920000
set_option maxRecDepth 9200
noncomputable section
namespace Aster71.Plane.Jet.Twin
open MvPolynomial Finset Cubic.Grid.Arc Cubic.Grid.Arc.Tag
open scoped Classical
variable {k:Type} [Field k] {P Q F G:Poly k} {a b:Axis k} {z:k} {u v:ℕ}
local notation "pc" => Polynomial.C
local notation "cc" => (MvPolynomial.C.comp Polynomial.C:k→+*Poly k)
open Sieve
variable {σ:k→+*k} {α:Type} {Γ:Finset k} {g:k→Polynomial k} {S T:k→k}
  {I:Finset α} {site value:α→k}
local notation "η" => pderiv (2:Fin 4)
open QuadTaylor.Euler.Simple
variable {A B K U V J L R:Four k}

abbrev exchange : Equiv.Perm (Fin 4) := Equiv.swap 2 3
variable {W:Type} [CommRing W]
def dual : MvPolynomial (Fin 4) W ≃+* MvPolynomial (Fin 4) W :=
  (renameEquiv W exchange).toRingEquiv

theorem dual_c (x:W) : dual (C x)=C x := rename_C .. 
theorem dual_x (j:Fin 4) : dual (MvPolynomial.X j:MvPolynomial (Fin 4) W)=MvPolynomial.X (exchange j) := rename_X ..

theorem dual_degree (j:Fin 4) (A:MvPolynomial (Fin 4) W) :
    degreeOf (exchange j) (dual A)=degreeOf j A :=
  degreeOf_rename_of_injective exchange.injective _

theorem dual_partial (j:Fin 4) (A:MvPolynomial (Fin 4) W) :
    dual (pderiv j A)=pderiv (exchange j) (dual A) := by
  have hx (i:Fin 4):dual (pderiv j (MvPolynomial.X i:MvPolynomial (Fin 4) W))=
      pderiv (exchange j) (dual (MvPolynomial.X i)):=by
    rw [dual_x,pderiv_X,pderiv_X]
    by_cases h:j=i
    · simp [h]
    simp [Pi.single_apply,h,Ne.symm h]
  induction A using MvPolynomial.induction_on with
  | C c => rw [pderiv_C,map_zero,dual_c,pderiv_C]
  | add P Q hp hq => rw [map_add,map_add,map_add,map_add,hp,hq]
  | mul_X P i hp => rw [pderiv_mul,map_add,map_mul,map_mul,hp,hx,map_mul,pderiv_mul]

theorem dual_track (y:Polynomial k) (s t:k) (P:Poly k) :
    track y t s (dual P)=track y s t P := by
  suffices (track y t s).comp dual.toRingHom =track y s t from DFunLike.congr_fun this P
  apply MvPolynomial.ringHom_ext
  · intro x;change track y t s (dual (C x))=_;rw [dual_c];simp [track]
  intro i; change track y t s (dual (MvPolynomial.X i))=_
  rw [dual_x,track,track,eval_X,eval_X]
  fin_cases i <;> rfl

theorem dual_apply (y:Polynomial k) (s t:k) (P:Four k) :
    applyTo y t s (dual P)=applyTo y s t P := by
  suffices (applyTo y t s).comp dual.toRingHom=applyTo y s t from DFunLike.congr_fun this P
  apply MvPolynomial.ringHom_ext
  · intro x;change applyTo y t s (dual (C x))=_
    rw [dual_c];simp [applyTo]
  intro i; change applyTo y t s (dual (MvPolynomial.X i))=_
  rw [dual_x,applyTo,applyTo,eval₂Hom_X',eval₂Hom_X']
  fin_cases i <;> rfl

end Aster71.Plane.Jet.Twin
end
end
section
set_option maxHeartbeats 240000
set_option maxRecDepth 9200
noncomputable section
namespace Aster71.Plane.Jet.Twin
open MvPolynomial Finset Cubic.Grid.Arc Cubic.Grid.Arc.Tag
open scoped Classical
variable {k:Type} [Field k] {P Q F G:Poly k} {a b:Axis k} {z:k} {u v:ℕ}
local notation "pc" => Polynomial.C
local notation "cc" => (MvPolynomial.C.comp Polynomial.C:k→+*Poly k)
open Sieve
variable {σ:k→+*k} {α:Type} {Γ:Finset k} {g:k→Polynomial k} {S T:k→k}
  {I:Finset α} {site value:α→k}
local notation "η" => pderiv (2:Fin 4)
open QuadTaylor.Euler.Simple
variable {A B K U V J L R:Four k}

theorem dual_velocity (P:Poly k) :
    Cramer.velocity k (dual P)=(Cramer.velocity k P).map dual.toRingHom := by
  have hx : dual.toRingHom.comp (Cramer.base k)=Cramer.base k := by
    apply Polynomial.ringHom_ext
    · intro c;change dual (Cramer.base k (pc c))=_
      simp only [Cramer.base,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,dual_c]
    change dual (Cramer.base k Polynomial.X)=_
    simp only [Cramer.base,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_X,dual_x]
    rfl
  suffices (Cramer.velocity k).toRingHom.comp dual.toRingHom=
      (Polynomial.mapRingHom dual.toRingHom).comp (Cramer.velocity k).toRingHom from DFunLike.congr_fun this P
  apply MvPolynomial.ringHom_ext
  · intro c
    change Cramer.velocity k (dual (C c))=Polynomial.map _ (Cramer.velocity k (C c))
    rw [dual_c,Cramer.velocity_C,Polynomial.map_C,←RingHom.comp_apply dual.toRingHom (Cramer.base k),hx]
  intro i
  change Cramer.velocity k (dual (MvPolynomial.X i))=Polynomial.map _ (Cramer.velocity k (MvPolynomial.X i))
  rw [dual_x,Cramer.velocity_X,Cramer.velocity_X]
  fin_cases i <;> simp [dual,renameEquiv_apply,exchange] <;> rfl

theorem dual_rate (P:Poly k) (n:ℕ) : rate (dual P) n=dual (rate P n) := by
  rw [rate,rate,dual_velocity,Polynomial.coeff_map]
  rfl

theorem dual_scene (h:Scene Γ g S T I site value F) :
    Scene Γ g T S I site value (dual F) := by
  have hw:degreeOf 1 (dual F)=2:=(dual_degree 1 F).trans h.velocity
  refine ⟨h.toSample,h.count,(MulEquiv.prime_iff dual.toMulEquiv).mpr h.prime,?_,hw,
    (dual_degree 3 F).trans h.second,(dual_degree 2 F).trans h.first,?_,?_,?_⟩
  · intro i
    have hx:degreeOf i (dual F)=degreeOf (exchange i) F:=by
      simpa [exchange] using dual_degree (exchange i) F
    rw [hx]
    refine (h.bounds (exchange i)).trans ?_
    fin_cases i <;> decide
  · intro z hz;rw [dual_track];exact h.equation z hz
  · intro z hz
    have ht:Aster71.Plane.Cubic.Grid.Arc.lead (dual F)=dual (Aster71.Plane.Cubic.Grid.Arc.lead F):=by
      rw [Aster71.Plane.Cubic.Grid.Arc.lead,Aster71.Plane.Cubic.Grid.Arc.lead,Polynomial.leadingCoeff,Polynomial.leadingCoeff,veldeg,veldeg,hw,h.velocity]
      exact dual_rate _ _
    rw [ht,dual_apply];exact h.regular z hz
  intro z hz
  have hd:disc (dual F)=dual (disc F):=by
    simp only [disc,map_sub,map_pow,map_mul,map_ofNat,dual_partial,show exchange 1=1 from rfl]

  rw [hd,dual_track];exact h.smooth z hz

end Aster71.Plane.Jet.Twin
end
end
section
set_option maxHeartbeats 220000
set_option maxRecDepth 9200
noncomputable section
namespace Aster71.Plane.Jet.Twin
open MvPolynomial Finset Cubic.Grid.Arc Cubic.Grid.Arc.Tag
open scoped Classical
variable {k:Type} [Field k] {P Q F G:Poly k} {a b:Axis k} {z:k} {u v:ℕ}
local notation "pc" => Polynomial.C
local notation "cc" => (MvPolynomial.C.comp Polynomial.C:k→+*Poly k)
open Sieve
variable {σ:k→+*k} {α:Type} {Γ:Finset k} {g:k→Polynomial k} {S T:k→k}
  {I:Finset α} {site value:α→k}
local notation "η" => pderiv (2:Fin 4)
open QuadTaylor.Euler.Simple
variable {A B K U V J L R:Four k}

theorem dual_fix (ha:Fixed A) : Fixed (dual A) :=
  ⟨(dual_degree 3 A).trans ha.2,(dual_degree 2 A).trans ha.1⟩

theorem dual_pure (ha:Pure A) : Pure (dual A) :=
  ⟨(dual_degree 0 A).trans ha.1,(dual_degree 1 A).trans ha.2⟩

theorem dual_coprime (h:IsRelPrime A B) : IsRelPrime (dual A) (dual B) := by
  intro L h₁ h₂
  have hd₁:=map_dvd dual.symm h₁
  have hd₂:=map_dvd dual.symm h₂
  rw [RingEquiv.symm_apply_apply] at hd₁ hd₂
  simpa using (h hd₁ hd₂).map dual

theorem dual_change (U V P:Four k) :
    Tag.transport (dual U) (dual V) (dual P)=dual (Tag.transport U V P) := by
  rw [Tag.transport,Tag.transport,map_sub,map_mul,map_mul,map_mul,map_ofNat,dual_partial,dual_partial]
  rfl

theorem dual_wr (i:Fin 4) (A B:Four k) :
    wr (exchange i) (dual A) (dual B)=dual (wr i A B):=by
  rw [wr,wr,map_sub,map_mul,map_mul,dual_partial,dual_partial]

theorem dual_shape (h:DoubleShape F) : DoubleShape (dual F) := by
  obtain ⟨K,J,U,L,R,hk,hj,hu,hl,hr,he,hp,h₁,h₂,hc,hv⟩:=h.form
  refine ⟨dual K,dual J,dual U,dual L,dual R,dual_pure hk,dual_fix hj,dual_fix hu,dual_fix hl,
    dual_fix hr,(dual_degree 1 R).trans he,?_,?_,?_,?_,?_⟩
  · rw [←map_mul];exact dual_coprime hp
  · rw [dual_rate,h₁,map_mul,map_mul,map_mul]
  · rw [dual_rate,h₂,map_mul,map_mul,map_mul,map_mul]
  · unfold LastAxis
    rw [dual_rate,←map_mul,←map_mul]
    have ht:=congrArg dual hv
    unfold Central at ht
    rw [map_zero,←dual_wr,←dual_change] at ht
    simpa only [centerPoly,map_sub,map_mul,map_pow,map_ofNat,show exchange 3=2 from rfl,show exchange 2=3 from rfl] using ht
  unfold Central
  rw [dual_rate,←map_mul,←map_mul]
  have ht:=congrArg dual hc
  unfold LastAxis at ht
  rw [map_zero,←dual_wr,←dual_change] at ht
  simpa only [centerPoly,map_sub,map_mul,map_pow,map_ofNat,show exchange 3=2 from rfl,show exchange 2=3 from rfl] using ht

end Aster71.Plane.Jet.Twin
end
end
section
set_option maxHeartbeats 920000
set_option maxRecDepth 9200
noncomputable section
namespace Aster71.Plane.Jet.Twin
open MvPolynomial Finset Cubic.Grid.Arc Cubic.Grid.Arc.Tag
open scoped Classical
variable {k:Type} [Field k] {P Q F G:Poly k} {a b:Axis k} {z:k} {u v:ℕ}
local notation "pc" => Polynomial.C
local notation "cc" => (MvPolynomial.C.comp Polynomial.C:k→+*Poly k)
open Sieve
variable {σ:k→+*k} {α:Type} {Γ:Finset k} {g:k→Polynomial k} {S T:k→k}
  {I:Finset α} {site value:α→k}
local notation "η" => pderiv (2:Fin 4)
variable [Infinite k] [CharP k 2130706433]

structure Marked (σ:k→+*k) (Γ:Finset k) (g:k→Polynomial k) (S T:k→k) : Prop where
  power : ∀z,σ z ^ 2130706433=z
  fixed : ∀z∈Γ,(g z).map σ=g z
  tags : ∃a b:Axis k,a.U.natDegree≤360 ∧ a.V.natDegree≤360 ∧
    b.U.natDegree≤360 ∧ b.V.natDegree≤360 ∧
    (∀z∈Γ,z∈Domain a ∧ S z=a.tag z) ∧ (∀z∈Γ,σ z∈Domain b ∧ T z=b.tag (σ z))

theorem exposed_miss (h:Scene Γ g S T I site value F)
    (p:Projected Γ g S T F P Q G (weightedTotalDegree Cramer.total F) 2) :
    Γ.card≤(Exposed Γ g S T Q).card+1000000000000000 := by
  let m:=weightedTotalDegree Cramer.total F
  have h₁:2≤ m:=h.total_bounds.1
  have h₂:m≤173:=h.total_bounds.2
  let Λ:=Γ.filter fun z => track (g z) (S z) (T z) Q=0
  have hΛ:Λ⊆Γ:=filter_subset ..
  have hc:Λ.card+(Exposed Γ g S T Q).card=Γ.card :=
    card_filter_add_card_filter_not ..
  by_contra ht
  have hx:=h.count
  have hb:bound m m 2 1 < Λ.card := by
    unfold bound
    omega
  have hh:Old F m 2 1 :=
    (Cramer.size_iff ..).mpr ⟨le_rfl,h.velocity.le,h.first.le,h.second.le⟩
  have hQ:Old Q m 2 1 := by
    intro u hu
    have hm:=p.right u hu
    change _≤ m ∧ _ at hm
    omega
  have hu:=h.toSample.trim hΛ
  have hd:=narrow_force hu.size hu.marks hu.sites hu.inj hu.degrees m m 2 1
    (by omega) h.prime (Cramer.Circle.four_bound hh) (Cramer.Circle.four_bound hQ)
    (h.equation.trim hΛ) (fun z hz => h.smooth z (hΛ hz))
    (fun z hz => (mem_filter.mp hz).2) hb
  have :=degree_dvd hd p.live 2
  rw [p.right.free,h.first] at this
  omega


theorem covers_restrict (h:Scene Γ g S T I site value F)
    (p:Projected Γ g S T F P Q G (weightedTotalDegree Cramer.total F) 2)
    (hh:weightedTotalDegree heat G=2)
    (hd:weightedTotalDegree total G≤13) (ht:degreeOf 3 G=2)
    {Λ:Finset k} (hl:Λ⊆Exposed Γ g S T Q) : Covers Λ g T G := by
  refine ⟨(size_iff ..).mpr ⟨hd.trans Dp,hh.le,ht.le⟩,p.linear,
    fun z hz=>p.runs z (hl hz),fun z hz=>p.live_slope h.equation (scene_slope h) z (hl hz)⟩

theorem aligned (h:Scene Γ g S T I site value F)
    (p:Projected Γ g S T F P Q G (weightedTotalDegree Cramer.total F) 2)
    (hh:weightedTotalDegree heat G=2)
    (hd:weightedTotalDegree total G≤13) (ht:degreeOf 3 G=2)
    {P' Q' G':Poly k}
    (p':Projected Γ g T S (dual F) P' Q' G' (weightedTotalDegree Cramer.total (dual F)) 2)
    (hh':weightedTotalDegree heat G'=2)
    (hd':weightedTotalDegree total G'≤13) (ht':degreeOf 3 G'=2)
    (hx:Marked σ Γ g S T) : Mirror (changeField σ G') G := by
  have h':=dual_scene h
  let Ω:=Exposed Γ g T S Q' ∩ Exposed Γ g S T Q
  have hs:Ω⊆Γ:=inter_subset_left.trans (filter_subset ..)
  have hc:10000000000000000≤Ω.card:=by
    have h₁:=exposed_miss h p
    have h₂:=exposed_miss h' p'
    have hu:=Finset.card_le_card (show Exposed Γ g T S Q' ∪ Exposed Γ g S T Q⊆Γ by
      exact Finset.union_subset (filter_subset ..) (filter_subset ..))
    have h₃:=Finset.card_union_add_card_inter (Exposed Γ g T S Q') (Exposed Γ g S T Q)
    have :=h.count
    unfold Ω
    omega
  obtain ⟨a,b,ha,hb,hc',hd'',hz,hv⟩:=hx.tags
  exact mirrored p'.prime p.prime (h.toSample.trim hs) hc
    (covers_restrict h' p' hh' hd' ht' inter_subset_left)
    (covers_restrict h p hh hd ht inter_subset_right) ha hb hc' hd''
    (fun z he=>hx.fixed z (hs he)) (fun z he=>hz z (hs he)) (fun z he=>hv z (hs he))
    ht' ht hx.power

end Aster71.Plane.Jet.Twin
end
end
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency true
noncomputable section
namespace Aster71.Plane.Cubic.Grid.Generic
open MvPolynomial Finset Arc
open scoped Classical
variable {k ι α : Type} [Field k]


namespace Coal
def line : Rect := ![718,0,0,718]
structure Fraction (k : Type) [Field k] where
  num : Polynomial k
  den : Polynomial k
  small : num.natDegree≤359
  short : den.natDegree≤359

namespace Fraction
def atPoint (T : Fraction k) (x : k) := T.num.eval x / T.den.eval x
def raiseTo (T : Fraction k) (i : ℕ) : Polynomial k := T.num^i*T.den^(718-i)
theorem height (T : Fraction k) (i : ℕ) (hi : i≤718) :
    (T.raiseTo i).natDegree ≤ 257762 := by
  unfold raiseTo
  apply Polynomial.natDegree_mul_le.trans
  rw [Polynomial.natDegree_pow,Polynomial.natDegree_pow]
  have := Nat.mul_le_mul_left i T.small
  have := Nat.mul_le_mul_left (718-i) T.short
  omega

theorem push (T : Fraction k) (i : ℕ) (hi : i≤718) (x : k) (hx:T.den.eval x≠0) :
    (T.raiseTo i).eval x = T.den.eval x ^ 718 * T.atPoint x^i := by
  rw [raiseTo,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_pow,atPoint,div_pow]
  conv_rhs => lhs; rw [← Nat.sub_add_cancel hi,pow_add]
  have hn := pow_ne_zero i hx
  field_simp
end Fraction

def join (T Q : Fraction k) (J : Wide k) : Polynomial k :=
  ∑ m ∈ J.support,Polynomial.C (J.coeff m)*(T.raiseTo (m 0)*Q.raiseTo (m 3))

theorem join_height (T Q : Fraction k) {J : Wide k} (hJ : sizes J≤line) :
    (join T Q J).natDegree ≤ 515524 := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro m hm
  have ht : m 0≤718 := (monomial_le_degreeOf 0 hm).trans (hJ 0)
  have hq : m 3≤718 := (monomial_le_degreeOf 3 hm).trans (hJ 3)
  exact (Polynomial.natDegree_C_mul_le ..).trans (Polynomial.natDegree_mul_le.trans
    (Nat.add_le_add (T.height _ ht) (Q.height _ hq)))

theorem read_join {T Q : Fraction k} {J : Wide k} (hJ : sizes J≤line)
    {x : k} (ht:T.den.eval x≠0) (hq:Q.den.eval x≠0) (s v : k) :
    (join T Q J).eval x=T.den.eval x^718 * Q.den.eval x^718 *
      eval ![T.atPoint x,s,v,Q.atPoint x] J := by
  unfold join
  conv_rhs => rw [J.as_sum,map_sum,Finset.mul_sum]
  rw [Polynomial.eval_finsetSum]
  refine sum_congr rfl fun m hm => ?_
  have h₀ : m 1=0 := Nat.eq_zero_of_le_zero ((monomial_le_degreeOf 1 hm).trans (hJ 1))
  have h₂ : m 2=0 := Nat.eq_zero_of_le_zero ((monomial_le_degreeOf 2 hm).trans (hJ 2))
  have h₁ : m 0≤718 := (monomial_le_degreeOf 0 hm).trans (hJ 0)
  have h₃ : m 3≤718 := (monomial_le_degreeOf 3 hm).trans (hJ 3)
  rw [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_mul,T.push _ h₁ _ ht,Q.push _ h₃ _ hq]
  simp [eval_monomial,Finsupp.prod_pow,Fin.prod_univ_four,h₀,h₂]
  ring

end Coal
end Aster71.Plane.Cubic.Grid.Generic
end
end
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency true
noncomputable section
namespace Aster71.Plane.Cubic.Grid.Generic
open MvPolynomial Finset Arc
open scoped Classical
variable {k ι α : Type} [Field k]


namespace Coal
open Module
variable {T Q : Fraction k} {Δ : Finset k}

structure Valid (T Q : Fraction k) (Δ : Finset k) : Prop where
  many : 1031049 ≤ Δ.card
  reg : ∀ x∈Δ,T.den.eval x≠0 ∧ Q.den.eval x≠0

theorem net (h:Valid T Q Δ) :
    ∃ J : Wide k, J≠0 ∧ sizes J≤line ∧ join T Q J=0 := by
  obtain ⟨E,hE,hc⟩ := Finset.exists_subset_card_eq (s:=Δ) (n:=515525) (by
    have := h.many;omega)
  let F : room k line →ₗ[k] (↥E → k) :=
    { toFun := fun P x => eval ![T.atPoint x.val,0,0,Q.atPoint x.val] P.val
      map_add' := by intros;funext; simp
      map_smul' := by intros;funext; simp [Algebra.smul_def] }
  have hn : ¬Function.Injective F := by
    intro hi
    have hh := F.finrank_le_finrank_of_injective hi
    rw [room_size,finrank_pi,Fintype.card_coe,hc] at hh
    exact not_le.mpr (by decide : 515525 < cap line) hh
  rw [Function.Injective] at hn
  push Not at hn
  obtain ⟨P,R,hv,hd⟩ := hn
  let J := P-R
  have he : F J=0 := by rw [show J=P-R from rfl,map_sub,hv,sub_self]
  have hJ := mem_room.mp J.property
  refine ⟨J.val,fun h₀ => hd (sub_eq_zero.mp (Subtype.ext h₀)),hJ,?_⟩
  apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ E
  · intro x hx
    obtain ⟨ht,hq⟩ := h.reg x (hE hx)
    rw [read_join hJ ht hq 0 0]
    have ht' := congrFun he ⟨x,hx⟩
    change eval ![T.atPoint x,0,0,Q.atPoint x] J.val=0 at ht'
    rw [ht',mul_zero]
  exact (join_height _ _ hJ).trans_lt (by omega)

theorem cover_zero (h:Valid T Q Δ) {J : Wide k} (hJ:sizes J≤line) (hz:join T Q J=0)
    (x : k) (ht:T.den.eval x≠0) (hq:Q.den.eval x≠0) (s v : k) :
    eval ![T.atPoint x,s,v,Q.atPoint x] J=0 := by
  have he := read_join hJ ht hq s v
  rw [hz,Polynomial.eval_zero] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (mul_ne_zero (pow_ne_zero _ ht) (pow_ne_zero _ hq))

theorem peel (h:Valid T Q Δ) {J : Wide k} (hn:J≠0) (hs:sizes J≤line)
    (hz:join T Q J=0) : ∃ G : Wide k, Irreducible G ∧ G∣J ∧ join T Q G=0 := by
  induction J using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (hn rfl).elim
  | unit J hu =>
    obtain ⟨x,hx⟩ := card_pos.mp (show 0<Δ.card by have := h.many;omega)
    obtain ⟨ht,hq⟩ := h.reg x hx
    exact ((hu.map (eval ![T.atPoint x,0,0,Q.atPoint x])).ne_zero
      (cover_zero h hs hz x ht hq 0 0)).elim
  | mul a i _ hi ih =>
    have ha : a≠0 := right_ne_zero_of_mul hn
    have hm (j) : degreeOf j i + degreeOf j a ≤ line j := by
      rw [← degreeOf_mul_eq hi.ne_zero ha];exact hs j
    have hi' : sizes i ≤ line := fun j => (Nat.le_add_right ..).trans (hm j)
    have ha' : sizes a ≤ line := fun j => (Nat.le_add_left ..).trans (hm j)
    have hv : join T Q i * join T Q a = 0 := by
      apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ Δ
      · intro x hx
        obtain ⟨ht,hq⟩ := h.reg x hx
        have hh := cover_zero h hs hz x ht hq 0 0
        rw [map_mul] at hh
        rw [Polynomial.eval_mul,read_join hi' ht hq 0 0,read_join ha' ht hq 0 0,
          mul_mul_mul_comm,hh,mul_zero]
      exact Polynomial.natDegree_mul_le.trans_lt ((Nat.add_le_add
        (join_height _ _ hi') (join_height _ _ ha')).trans_lt (by have := h.many;omega))
    rcases mul_eq_zero.mp hv with h₁|h₂
    · exact ⟨i,hi,dvd_mul_right i a,h₁⟩
    obtain ⟨G,hg,hd,hz⟩ := ih ha ha' h₂
    exact ⟨G,hg,dvd_mul_of_dvd_right hd _,hz⟩

end Coal
end Aster71.Plane.Cubic.Grid.Generic
end
end
section
set_option linter.all false
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
open Polynomial Finset Freeze
open MvPolynomial (degreeOf)
open scoped Classical
variable {k K : Type} [Field k] [Field K]
variable {A B A₀ B₀ : Form k} {ξ : k} {U V R W : k[X]}
open Euler.Simple (applyTo)

variable {α : Type} {Γ : Finset k} {g : k → k[X]} {σ : k →+* k}
    {I : Finset α} {site value : α → k} {L : Form k}

open Cubic.Grid.Arc

theorem freeze_curve_bound [Infinite k] [CharP k 2130706433]
    (hσ : ∀ z : k, σ z ^ 2130706433 = z)
    (h : Shore.StableTriple A B L) (hlive:L≠0)
    (hl : 46930000000000000 ≤ Γ.card)
    (hN : I.card≤262144)
    (hA : ∀ z∈Γ,178305 ≤ (I.filter fun i => (g z).eval (site i)=value i).card)
    (hs : Set.InjOn site ↑I) (hg : Set.InjOn g ↑Γ)
    (hd : ∀ z∈Γ,(g z).natDegree≤132162)
    (he : ∀ z∈Γ,(∃ b : Fin 3, First.sample z (σ z) (g z) (curveThree A B L b)≠0) ∧
      ∑ b : Fin 3, First.sample z (σ z) (g z) (curveThree A B L b)*(g z).derivative^b.val=0) :
    ∃ Δ ⊆ Γ, 46920000000000000 ≤ Δ.card ∧ ∃ S T : k → k, ThinCurve Δ g S T ∧
      (∃ G, curveLaw Δ g S T G) ∧
      ∃ (U V R W : k[X]) (ξ:k) (H:Fin 3 → Form k),
        BasisPair U V ∧ BasisPair R W ∧
        (∀ j, Cubic.Grid.Arc.Short (H j)) ∧ (∀ i∈I,site i≠ξ) ∧
        (∃ y s t:k, (applyTo (C y) s t (H 2)).eval ξ ≠ 0) ∧
        (∀z∈Δ,Witness ξ (g z) (S z) (T z) (conic H)) ∧
        ∀ (z w:k),U.eval z≠0 → R.eval w≠0 → ∀ (yq:k[X]) (j:Fin 3),
        ((Polynomial.X:Polynomial k)-Polynomial.C ξ)^2130706433 ∣ applyTo yq z w (curveThree A B L j)-
          C (U.eval z * R.eval w)*applyTo yq (tag U V z) (tag R W w) (H j) := by
  let F := curveThree A B L
  obtain ⟨y,s,t,hn⟩ := Padded.pick_head hlive
  let P:=applyTo (C y) s t L
  let J:=I.image site ∪ P.roots.toFinset
  obtain ⟨ξ,ho',hξ⟩ := good_origin J id Γ g (fun z => applyTo (g z) z (σ z) ∘ F) he
  have ho (i) (hi:i∈I) : site i≠ξ :=
    ho' _ (mem_union_left _ (mem_image.mpr ⟨i,hi,rfl⟩))
  have hp : P.eval ξ ≠ 0 := fun e => ho' ξ (mem_union_right _
    (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hn).mpr e))) rfl
  obtain ⟨U,V,R,W,hU,hR,hfull⟩ := h ξ
  have hf (j : Fin 3) := hfull (F j) (by fin_cases j <;> simp [F,curveThree])
  choose F₀ h₀ hstep using hf
  obtain ⟨Λ,hΛ,h₁,hu⟩ := physical_prune Γ Function.injective_id hU.1
  obtain ⟨Δ,hΔ,h₂,hr⟩ := physical_prune Λ σ.injective hR.1
  have ht := hΔ.trans hΛ
  have hc : 46920000000000000 ≤ Δ.card := by
    have := hU.2.1
    have := hR.2.1
    omega
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0<Δ.card by omega)
  have ha (z : k) (hz : z∈Δ) : U.eval z≠0 := hu z (hΔ hz)
  obtain ⟨b,hb⟩ := (hξ z (ht hz)).1
  have hreg : MvPolynomial.eval ![ξ,(g z).eval ξ,z,σ z] (F b)≠0 := by
    rw [←sample_full]
    exact hb
  refine ⟨Δ,ht,hc,tag U V,fun z => tag R W (σ z),?_,?_,?_⟩
  · intro Ω hΩ J hJ hj hv
    have hm := hΩ.trans ht
    exact Cubic.Grid.Vanish.algebraic (S:=tag U V) (T:=fun z => tag R W (σ z)) hN
      (fun z hz => le_trans (by decide : 178304≤178305) (hA z (hm hz))) hs
      (hg.mono (fun _ hz => hm hz)) (fun z hz => hd z (hm hz)) hσ hU hR
      (fun z hz => ha z (hΩ hz)) (fun z hz => hr z (hΩ hz))
      (fun _ _ => rfl) (fun _ _ => rfl) J hJ hj.1 hj.2 hv
  · exact freeze_two_exact (F:=F) (value:=value) (σ:=σ) hN (fun z hz => hA z (ht hz))
      hs (fun z hz => hd z (ht hz)) h₀ hstep (fun z hz => (he z (ht hz)).2)
      ⟨b,(g z).eval ξ,z,σ z,ha z hz,hr z hz,hreg⟩ ha hr

  let H := fun j => gate V W (F₀ j)
  have hwidth (j) : Cubic.Grid.Arc.Short (H j) := by
    have hk := gate_narrow V W (h₀ j)
    exact ⟨hk.1.trans Dp,hk.2⟩
  have hh (u v:k) (hu:U.eval u≠0) (hv:R.eval v≠0) (yq:k[X]) (j:Fin 3) :
      ((Polynomial.X:Polynomial k)-Polynomial.C ξ)^2130706433 ∣ applyTo yq u v (F j) -
        C (U.eval u * R.eval v)*applyTo yq (tag U V u) (tag R W v) (H j) := by
    rw [show H j=gate V W (F₀ j) from rfl,gate_eval]
    exact hstep j u v yq hu hv
  refine ⟨U,V,R,W,ξ,H,hU,hR,hwidth,ho,Padded.pin hU hR (A:=A) (B:=B) (L:=L) (H:=H) (ξ:=ξ) hh hp,?_,hh⟩
  intro u hu
  exact ((hξ u (ht hu)).2).witness hwidth (mul_ne_zero (ha u hu) (hr u hu))
    (hh u (σ u) (ha u hu) (hr u hu) (g u))

end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
end
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
open Polynomial Finset
open Cubic.Grid.Arc
open scoped Classical
variable {k : Type} [Field k] {U V : Polynomial k}

variable {α:Type} {Γ:Finset k} {I:Finset α} {g:k → Polynomial k} {σ:k →+* k}
    {site value:α → k} {A B L:Form k}
theorem freeze_strict [Infinite k] [CharP k 2130706433]
    (hσ : ∀ z : k, σ z ^ 2130706433 = z) {D G J₀:Form k}
    (hlive:L≠0) (hB:B=J₀*D) (hL:L=J₀*G) (hd:Tag.Fixed D) (hg:Tag.Fixed G)
    (h : Shore.StableTriple A B L) (hl : 46930000000000000 ≤ Γ.card)
    (hs : Sample Γ g I site value)
    (he : ∀ z∈Γ,(∃ b : Fin 3, First.sample z (σ z) (g z) (curveThree A B L b)≠0) ∧
      ∑ b : Fin 3, First.sample z (σ z) (g z) (curveThree A B L b)*(g z).derivative^b.val=0) :
    ∃ (Δ:Finset k) (S T:k → k) (G:Cramer.Poly k) (ξ:k) (a b:Tag.Axis k),
      Δ⊆Γ ∧ Scene Δ g S T I site value G ∧ Tag.MatchUp ξ a b G A B L ∧
      (a.U.natDegree≤360 ∧ a.V.natDegree≤360) ∧ (b.U.natDegree≤360 ∧ b.V.natDegree≤360) := by
  obtain ⟨Λ,hΛ,hc,S,T,hth,⟨J,hJ,hbJ,hsol⟩,U,V,R,W,ξ,H,hU,hR,hh,ho,htop,hp,hcal⟩ :=
    freeze_curve_bound hσ h hlive hl hs.size hs.hits hs.sites hs.inj hs.degrees he
  have hr : Padded.Region ξ H := ⟨hh,htop,Padded.many_flat hU hR hh hcal hB hL hd hg⟩
  obtain ⟨Δ,hΔ,G,_,hG⟩ := Station.obtain_scene (S:=S) (T:=T) (H:=J) (Station.bound hr hp) (hs.trim hΛ) hc hth hJ hbJ hsol
  refine ⟨Δ,S,T,G,ξ,axis_of_pair hU,axis_of_pair hR,hΔ.trans hΛ,hG,?_,axis_small hU,axis_small hR⟩
  exact Tag.calibrate hG hG.near hh ho (fun z hz => hp z (hΔ hz)) hcal

end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
end
set_option maxHeartbeats 2500000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency true
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
open Polynomial Finset Cramer Cramer.Flux
open MvPolynomial (degreeOf)
open scoped Classical
variable {k ι : Type} [Field k] [CharP k 2130706433] [Infinite k]
    {Γ : Finset k} {g : k → k[X]} {S T : k → k} {I : Finset ι} {site value : ι → k}
    {A B : Form k} {e w : ℕ} {W : Fin 4 → Fin 4 → k[X]}
    {H : k[X][X]} {D E : (Flux.R k)[X]} {F : Flux.R k}

theorem Firm.flux_parts (h : Firm Γ g S T I site value A B)
    (he : 4≤e) (he' : e≤5) (hd : e+2=max (degreeOf 1 A) (degreeOf 1 B+1))
    (hB : (polar k B).natDegree=e) (hp : Plucker B W w) (t : Flux.Track A B E w)
    (parts : Parts I site value B w H D F)
    (hf : 2≤(liftPlane H).natDegree → IsRelPrime (liftPlane H) (liftPlane H).derivative)
    (hc : D.natDegree=1 ∨ (liftPlane H).natDegree≤1 →
      IsRelPrime (liftPlane H * D) (liftPlane H * D).derivative ∧ IsRelPrime (liftPlane H * D) E) :
    False := by
  obtain ⟨μ,hμ⟩ := tube_powers site value (law_ne (A:=A) h.live)
  have hl : degreeOf 1 B+2≤e+2 := by rw [←polar_natDegree,hB]
  have ht : Lens.Sieve.River.Chart Γ g S T A B e :=
    ⟨⟨h.num.2,h.den.2,by omega,by omega⟩,h.equation,h.reg⟩
  have hμ' := (radial_budget (μ:=μ) h.reduced h.live hd hB le_rfl h.sites
    (fun i _ => (hμ i).1) 132162).1
  have hh : (e+2)*132162≤altitude 132162 (law A B) := hd ▸ law_altitude A h.live 132162
  rw [mul_comm] at hh
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hh
  obtain ⟨q,_⟩ := h.sieve_data hd hμ
  have hw : Lens.Sieve.Data Γ g S T I site value (law A B) (e+2) 1 132162 μ :=
    ⟨q.ne,Lens.law_slope h.num.2 h.den.2 h.live hd hl,q.velocity,q.fst,q.snd,
     q.lower,q.upper,q.inj,h.degrees,q.zero⟩
  have hi : 178305≤I.card := by
    have := h.large
    obtain ⟨z,hz⟩ := Finset.card_pos.mp (by omega : 0<Γ.card)
    exact (h.hits z hz).trans (Finset.card_filter_le ..)
  have z : Flux.Scene Γ g S T I site value A B μ e r :=
    ⟨ht,hw,Lens.Sieve.River.cuts_of_firm h hd,h.hits,hi,h.size,hμ',hr⟩
  refine z.exclude he he' hB (polar_weights A B 132162) h.reduced ?_ hp t parts hf hc
  intro P u f h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
  exact Lens.Sieve.River.copy_supply (Cramer.Sieve.Gulf.grant h₀ h₁ h₂ h₃ h₄ h₅ h₆
    h₇ h₈ h₉ (slots e) 132162)


end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
end
section
set_option backward.isDefEq.respectTransparency true
set_option linter.all false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
section
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
open Polynomial Finset Cramer Euler.Simple
open MvPolynomial (degreeOf)
open scoped Classical
variable {k K : Type} [Field k] [Field K]
variable {A B P Q β R : Form k}
variable {α : Type} {Γ : Finset k} {g : k → k[X]} {S T : k → k}
    {I : Finset α} {site value : α → k} {δ d e H N : ℕ} {μ : α → ℕ}
local notation "mc" => MvPolynomial.C


namespace Cross
open Cramer.Flux
variable {D : Type} [CommRing D]
variable {a b c l m f u v : k[X]} {ξ : k}

def spreadMap (k : Type) [Field k] : k[X] →+* (Frozen k)[X] := mapRingHom (Aster71.Plane.Cramer.incl k)

def Operates (A B : Form k) (W : Fin 4 → Fin 4 → k[X]) : Prop :=
  ∀ i : ℕ,
    horizontal (send (spreadMap k) W) (atom k 0) (atom k 1) (spreadMap k ∘ Aster71.Plane.Cramer.Flux.panel B i) = 0 ∧
    vertical (send (spreadMap k) W) (atom k 0) (atom k 1) (spreadMap k ∘ Aster71.Plane.Cramer.Flux.panel B i) = 0 ∧
    vertical (send (spreadMap k) W) (atom k 0) (atom k 1) (spreadMap k ∘ Aster71.Plane.Cramer.Flux.panel A i) = 0

theorem Ties.operates [Infinite k] (h : Ties ξ a b c l m f u v A B)
    (hs : Small A B) (i j : ℕ) : Operates A B (blade B i j) := by
  let r := spreadMap k
  let «Z» := («X»-C (Aster71.Plane.Cramer.incl k ξ))^537785567
  let J := Ideal.span ({«Z»}:Set (Frozen k)[X])
  let φ := Ideal.Quotient.mk J
  let ψ : k[X] →+* (Frozen k)[X] ⧸ J := φ.comp r
  have hz : ψ ((«X»-C ξ)^537785567)=0 := by
    have he : r ((«X»-C ξ)^537785567)=«Z» := by
      have hv : r («X»-C ξ) = «X»-C (Aster71.Plane.Cramer.incl k ξ) := by
        change («X»-C ξ).map (Aster71.Plane.Cramer.incl k) = _
        rw [Polynomial.map_sub,map_X,map_C]
      rw [map_pow r («X»-C ξ) 537785567,hv]
    rw [show ψ _ = φ (r ((«X»-C ξ)^537785567)) from rfl,he]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr dvd_rfl)
  obtain ⟨x,y,z,n,ht,ha,hb⟩ := h.center (D:=(Frozen k)[X] ⧸ J) (φ:=ψ) hz
  let W := send r (blade B i j)
  have hw : send φ W = minor (ψ ∘ Aster71.Plane.Cramer.Flux.panel B i) (ψ ∘ Aster71.Plane.Cramer.Flux.panel B j) := by
    funext l m
    exact blade_map (D:=(Frozen k)[X] ⧸ J) ψ B i j l m
  have hd (l m) : (W l m).natDegree ≤ 2114592 :=
    natDegree_map_le.trans (hs.blade_size i j l m)
  let s := atom k 0
  let t := atom k 1
  have short {P : (Frozen k)[X]} (hm : P.natDegree≤5286480) (he : φ P=0) : P=0 :=
    short_zero (x:=Aster71.Plane.Cramer.incl k ξ) (n:=537785567)
      (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp he)) hm Dp
  intro o
  have hB := cost W (r ∘ Aster71.Plane.Cramer.Flux.panel B o) s t hd
    (fun i => natDegree_map_le.trans (panel_size hs.den o i)) (natDegree_C _) (natDegree_C _)
  have hA := cost W (r ∘ Aster71.Plane.Cramer.Flux.panel A o) s t hd
    (fun i => natDegree_map_le.trans (panel_size hs.num o i)) (natDegree_C _) (natDegree_C _)
  refine ⟨short (hB.1.trans Dp) ?_,short hB.2 ?_,short hA.2 ?_⟩
  · rw [send_h (D:=(Frozen k)[X]) («Y»:=(Frozen k)[X] ⧸ J) φ W s t,hw]
    exact ht.horizontal_zero (hb i) (hb j) (hb o) (φ s) (φ t)
  · rw [send_v (D:=(Frozen k)[X]) («Y»:=(Frozen k)[X] ⧸ J) φ W s t,hw]
    exact ht.vertical_zero (hb i) (hb j) (hb o).1 (φ s) (φ t)
  · rw [send_v (D:=(Frozen k)[X]) («Y»:=(Frozen k)[X] ⧸ J) φ W s t,hw]
    exact ht.vertical_zero (hb i) (hb j) (ha o) (φ s) (φ t)

theorem Plucker_operates [Infinite k] (h : Ties ξ a b c l m f u v A B)
    (hs : Small A B) {T : Fin 4 → Fin 4 → k[X]} {w : ℕ} (ht : Plucker B T w) :
    Operates A B T := by
  obtain ⟨i,j,q,hq,he⟩ := ht.source
  have hn : spreadMap k q ≠ 0 := Polynomial.map_ne_zero hq
  have hh (x y) : send (spreadMap k) (blade B i j) x y = spreadMap k q * send (spreadMap k) T x y := by
    simp only [send,he,map_mul]
  intro o
  obtain ⟨hx,hy,hz⟩ := h.operates hs i j o
  have hv := scaled _ _ _ hh (atom k 0) (atom k 1)
  rw [(hv _).1] at hx
  rw [(hv _).2] at hy hz
  exact ⟨(mul_eq_zero.mp hx).resolve_left hn,(mul_eq_zero.mp hy).resolve_left (pow_ne_zero 2 hn),
    (mul_eq_zero.mp hz).resolve_left (pow_ne_zero 2 hn)⟩
end Cross
end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
open Polynomial Finset Cramer Euler.Simple
open MvPolynomial (degreeOf)
open scoped Classical
variable {k K : Type} [Field k] [Field K]
variable {A B P Q β R : Form k}
variable {α : Type} {Γ : Finset k} {g : k → k[X]} {S T : k → k}
    {I : Finset α} {site value : α → k} {δ d e H N : ℕ} {μ : α → ℕ}
local notation "mc" => MvPolynomial.C


namespace Cross
open Cramer.Flux
variable {D : Type} [CommRing D]
variable {a b c l m f u v : k[X]} {ξ : k}

theorem tile_coeff (G : Form k) (l m n p : Flux.R k) (i : ℕ) :
    (tile G l m n p).coeff i = ray (spreadMap k ∘ Aster71.Plane.Cramer.Flux.panel G i) l m n p := by
  simp only [tile,liftPlane,coeff_add,coeff_C_mul,coeff_map,ray,Function.comp_apply,Aster71.Plane.Cramer.Flux.panel,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,spreadMap]
  rfl

def energy (A : Form k) (W : Fin 4 → Fin 4 → k[X]) : (Flux.R k)[X] :=
  let P := send (spreadMap k) W
  Flux.step A (spinL P (atom k 0)) (spinM P (atom k 0)) (spinN P (atom k 1)) (spinF P (atom k 1))

theorem Operates.track {W : Fin 4 → Fin 4 → k[X]} {w : ℕ}
    (h : Operates A B W) (ht : Plucker B W w) :
    Nonempty (Flux.Track A B (energy A W) w) := by
  let P := send (spreadMap k) W
  have hw (i j) : (P i j).natDegree ≤ w := natDegree_map_le.trans (ht.bound i j)
  obtain ⟨hl,hm,hn,hp⟩ := spin_bounds P (atom k 0) (atom k 1) hw (natDegree_C _) (natDegree_C _)
  refine ⟨_,_,_,_,hl,hm,hn,hp,rfl,?_,?_,?_⟩
  · apply Polynomial.ext
    intro i
    rw [Flux.step,coeff_add,tile_coeff,tile_coeff,coeff_zero]
    exact (h i).1
  · apply Polynomial.ext
    intro i
    rw [tile_coeff,coeff_zero]
    exact (h i).2.2
  · apply Polynomial.ext
    intro i
    rw [tile_coeff,coeff_zero]
    exact (h i).2.1

def Ready (A B : Form k) : Prop :=
  Flat B ∨ ∃ (W : Fin 4 → Fin 4 → k[X]) (w : ℕ), Plucker B W w ∧
    Operates A B W ∧ Nonempty (Flux.Track A B (energy A W) w)

theorem ready [Infinite k] [CharP k 2130706433] (h : Firm Γ g S T I site value A B)
    (hc : Crossed ξ A B P Q) (hs : Small A B) (ht : Meet.Deep.Track ξ a b c l P Q) :
    Ready A B := by
  by_cases hn : Flat B
  · exact .inl hn
  obtain ⟨e,f,z,t,hu⟩ := ties h hc hs ht
  obtain ⟨W,w,hw⟩ := (hu.alike hs).plucker hn
  have h₁ := Plucker_operates hu hs hw
  exact .inr ⟨W,w,hw,h₁,h₁.track hw⟩
end Cross
end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
end
section
set_option linter.all false
set_option maxHeartbeats 900000
noncomputable section
namespace Aster71.Plane.QuadTaylor.Rank
open MvPolynomial
variable{k:Type} [Field k]{P Q:Form k}{z β:k}{g:Polynomial k}







end Aster71.Plane.QuadTaylor.Rank
end
end
section
set_option backward.isDefEq.respectTransparency true
set_option linter.all false
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
section
noncomputable section
namespace Aster71.Plane.Cubic.Grid.Generic
open MvPolynomial Finset Arc
open scoped Classical
variable {k ι α : Type} [Field k]


namespace Coal
def straight : Fraction k := ⟨Polynomial.X,1,by simp,by simp⟩
@[simp] theorem along (x:k) : straight.atPoint x=x := by
  simp [straight,Fraction.atPoint]

def liftZ : Polynomial k →+* Wide k := Polynomial.eval₂RingHom C («X» 3)

theorem liftZ_eval (s t v z:k) (P:Polynomial k) :
    eval ![s,t,v,z] (liftZ P)=P.eval z := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq => rw [map_add,map_add,hp,hq,Polynomial.eval_add]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow]
    simp [liftZ]

theorem liftZ_size (P:Polynomial k) (h:P.natDegree≤359) :
    sizes (liftZ P)≤ ![0,0,0,359] := by
  intro i
  unfold sizes
  conv_lhs => rw [P.as_sum_support_C_mul_X_pow,map_sum]
  apply (degreeOf_sum_le ..).trans
  refine Finset.sup_le fun j hj => ?_
  have hj' := (Polynomial.le_natDegree_of_mem_supp j hj).trans h
  rw [map_mul,map_pow]
  simp only [liftZ,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,Polynomial.eval₂_X]
  apply (degreeOf_C_mul_le ..).trans
  apply (degreeOf_pow_le ..).trans
  fin_cases i <;> simp [degreeOf_X] <;> omega

def cover (T : Fraction k) := «X» 0*liftZ T.den - liftZ T.num

theorem cover_eval (T:Fraction k) (s t v z:k) :
    eval ![s,t,v,z] (cover T)=s*T.den.eval z - T.num.eval z := by
  rw [cover,map_sub,map_mul,eval_X,liftZ_eval,liftZ_eval]
  rfl

def spanZ : Rect := ![1,0,0,359]

theorem cover_size (T:Fraction k) : sizes (cover T)≤ spanZ := by
  intro i
  unfold sizes cover
  refine (degreeOf_sub_le ..).trans (max_le ((degreeOf_mul_le ..).trans ?_)
    ((liftZ_size T.num T.small i).trans ?_))
  · refine (Nat.add_le_add_left (liftZ_size T.den T.short i) _).trans ?_
    fin_cases i <;> simp [degreeOf_X,spanZ]
  fin_cases i <;> decide

theorem span_line : spanZ≤line := by
  intro i
  fin_cases i <;> decide

theorem drawing {T:Fraction k} {Δ:Finset k} (h:Valid T straight Δ) :
    ∃ G : Wide k, Irreducible G ∧ sizes G≤ spanZ ∧
      ∀ z:k, T.den.eval z ≠ 0 → ∀ s v:k,eval ![T.atPoint z,s,v,z] G=0 := by
  obtain ⟨a,ha⟩ := card_pos.mp (show 0<Δ.card by have := h.many;omega)
  have hv : cover T ≠ 0 := by
    intro he
    have h₁ := cover_eval T 1 0 0 a
    have h₂ := cover_eval T 0 0 0 a
    rw [he,map_zero,one_mul] at h₁
    rw [he,map_zero,zero_mul] at h₂
    exact (h.reg a ha).1 (by linear_combination h₂-h₁)
  have hl := (cover_size T).trans span_line
  have hz : join T straight (cover T)=0 := by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ Δ
    · intro x hx
      obtain ⟨ht,hq⟩ := h.reg x hx
      rw [read_join hl ht hq 0 0,along,cover_eval,Fraction.atPoint,div_mul_cancel₀ _ ht,sub_self,mul_zero]
    exact (join_height _ _ hl).trans_lt (by have := h.many;omega)
  obtain ⟨G,hg,⟨W,he⟩,hz'⟩ := peel h hv hl hz
  have hs : sizes G≤ spanZ := by
    intro i
    have hh := cover_size T i
    unfold sizes at *
    rw [he,degreeOf_mul_eq hg.ne_zero (right_ne_zero_of_mul (he ▸ hv))] at hh
    exact (Nat.le_add_right ..).trans hh
  refine ⟨G,hg,hs,fun z ht s v=>?_⟩
  simpa only [along] using cover_zero h (hs.trans span_line) hz' z ht
    (by simp [straight]) s v
end Coal
end Aster71.Plane.Cubic.Grid.Generic
end
end
section
noncomputable section
namespace Aster71.Plane.Cubic.Grid.Generic
open MvPolynomial Finset Arc
open scoped Classical
variable {k ι α : Type} [Field k]


namespace Coal

theorem across (s t v z : k) (F : Tri k) :
    eval ![s,t,v,z] (ontoFourth F) = eval ![s,t,v] F := by
  rw [ontoFourth,eval_rename]
  have : (![s,t,v,z] : Fin 4 → k) ∘ Fin.castSucc = ![s,t,v] := by
    funext i
    fin_cases i <;> rfl
  rw [this]

def headroom : Rect := ![6,6,184,359]
private theorem price_limit :
    2*(2*194310)^2*mix ![1,1,7,1] spanZ headroom < 45000000000000000 := by decide

theorem price {Γ:Finset k} {δ : k → Polynomial k} {I: Finset α} {site value:α→k}
    (h : Chart Γ δ I site value) (S T v : k → k) {F:Fraction k}
    (hS : ∀z∈Γ, S z = F.atPoint z) (hr : ∀z∈Γ,F.den.eval z≠0)
    (hΓ : 45000000000000000 ≤ Γ.card)
    (J : Wide k) (hJ : sizes J≤headroom)
    (hz : ∀ z∈Γ, eval ![S z,T z,v z,z] J = 0)
    (hp : ∀ n≤132162, ∃ D : Tri k, ∃ P : ℕ → Tri k,
      Box 7 (2*(n+1)) D ∧ (∀ j≤n, Box 7 (2*(n+1)) (P j)) ∧
      ∀ z∈Γ, eval ![S z,T z,v z] D ≠ 0 ∧ ∀ j≤n,
        eval ![S z,T z,v z] (P j) = eval ![S z,T z,v z] D * (δ z).coeff j) :
    ∀ z:k, F.den.eval z≠0 → ∀ t y:k,eval ![F.atPoint z,t,y,z] J=0 := by
  have hv : Valid F straight Γ :=
    ⟨by omega,fun z h=>⟨hr z h,by simp [straight]⟩⟩
  obtain ⟨G,hg,hsize,hz'⟩ := drawing hv
  intro z hn t y
  by_contra hf
  have hj : J ≠ 0 := fun he => hf (by rw [he,map_zero])
  have hrel : IsRelPrime G J := by
    apply hg.isRelPrime_iff_not_dvd.mpr
    rintro ⟨P,rfl⟩
    exact hf (by rw [map_mul,hz' z hn t y,zero_mul])
  let a : Rect := ![1,1,7,1]
  have ha : ∀i,0<a i := by intro i; fin_cases i <;>simp [a] <;>omega
  let ψ : k → Wide k →ₐ[k] k := fun z =>
    { toRingHom := eval ![S z,T z,v z,z], commutes' := fun r => eval_C _ }
  have hh : Budget.Covers (Budget.fast (levels k a ha)) Γ ψ δ := by
    intro n hn
    obtain ⟨D,P,hD,hP,he⟩ := hp n hn
    refine ⟨ontoFourth D, fun j => ontoFourth (P j), fourth_room hD,
      fun j hj => fourth_room (hP j hj), fun z h₀ => ?_⟩
    have ev (F : Tri k) : ψ z (ontoFourth F)=eval ![S z,T z,v z] F := across ..
    simp only [ev]
    exact he z h₀
  have he (z) (hz : z ∈ Γ) : ψ z G=0 := by
    change eval ![S z,T z,v z,z] G=0
    rw [hS z hz]
    exact hz' _ (hr z hz) _ _
  have he' (z) (hz' : z∈Γ) : ψ z J=0 := hz z hz'
  exact price_limit.not_ge (hΓ.trans (Arc.project a ha _ _ hg.ne_zero hj hrel hsize hJ
    h.hN h.hA h.overlap h.hs h.hz h.hd h.hi hh he he'))

end Coal
end Aster71.Plane.Cubic.Grid.Generic
end
end
section
noncomputable section
namespace Aster71.Plane.Cubic.Grid.Generic
open MvPolynomial Finset Arc
open scoped Classical
variable {k ι α : Type} [Field k]

namespace Coal
open QuadTaylor.Euler.Simple
open QuadTaylor.Singular.Fine.Arrow
variable {Γ:Finset k} {g:k→Polynomial k} {I:Finset α} {site value:α→k}
  {S T:k→k} {A B:Four k} {F:Fraction k}


def Curtain (Γ:Finset k) (g:k→Polynomial k) (S T:k→k) (F:Fraction k) (x:k) : Prop :=
    ∀ J : Wide k,sizes J≤headroom →
      (∀ z∈Γ,eval ![S z,T z,(g z).eval x,z] J = 0) →
      ∀ z:k,F.den.eval z≠0 → ∀ t y:k,eval ![F.atPoint z,t,y,z] J=0

theorem curtain [Infinite k] [CharP k 2130706433] (h:Firm Γ g S T I site value A B)
    (hS : ∀z∈Γ, S z = F.atPoint z) (hr : ∀z∈Γ,F.den.eval z≠0)
    (ha:degreeOf 1 A≤7) (hb:degreeOf 1 B≤7) :
    ∃ E:Finset k, ∀ x:k,x∉E → Curtain Γ g S T F x := by
  let f := fun z => applyTo (g z) (S z) (T z) B
  let p := ∏ z∈Γ, f z
  have hp : p ≠ 0 := Finset.prod_ne_zero_iff.mpr h.reg
  refine ⟨I.image site ∪ p.roots.toFinset,?_⟩
  intro ξ he J hj hz
  have hn : p.eval ξ≠0 := fun e => he (mem_union_right _ (Multiset.mem_toFinset.mpr
    ((Polynomial.mem_roots hp).mpr e)))
  rw [show p=∏ z∈Γ,f z from rfl,Polynomial.eval_prod] at hn
  have hξ (i) (hi:i∈I) : site i≠ξ := fun e => he (mem_union_left _ (mem_image.mpr ⟨i,hi,e⟩))
  have hc := shift_chart h.size (fun z hz=> le_trans (by decide : 178304≤178305) (h.hits z hz))
    h.sites h.inj h.degrees hξ
  refine price hc S T (fun z=>(Polynomial.taylor ξ (g z)).coeff 0) hS hr h.large J hj
    (fun z h => by rw [Polynomial.taylor_coeff_zero];exact hz z h) ?_
  exact packet _ S T (drift ξ 0 B) (drift ξ 0 A) 7 Dp
    (shift_narrow ξ h.den.2) (shift_narrow ξ h.num.2) ((drift_degree ..).trans hb)
    ((drift_degree ..).trans ha) (shift_eq ξ h.equation) (shift_reg (Finset.prod_ne_zero_iff.mp hn))

end Coal
end Aster71.Plane.Cubic.Grid.Generic
end
end
section
noncomputable section
namespace Aster71.Plane.Cubic.Grid.Generic
open MvPolynomial Finset Arc
open scoped Classical
variable {k ι α : Type} [Field k]

namespace Coal
open QuadTaylor.Euler.Simple
open QuadTaylor.Singular.Fine.Arrow
variable {Γ:Finset k} {g:k→Polynomial k} {I:Finset α} {site value:α→k}
  {S T:k→k} {A B:Four k} {F:Fraction k}


theorem wind_order {j:Fin 4} {n:ℕ} (ha:degreeOf j A≤n) (hb:degreeOf j B≤n) :
    degreeOf j (wind A B)≤3*n := by
  have hc (l:Fin 4) : degreeOf j (pderiv l A*B-A*pderiv l B)≤n+n := by
    exact (degreeOf_sub_le ..).trans (max_le
      ((degreeOf_mul_le ..).trans (Nat.add_le_add ((Vanish.grad ..).trans ha) hb))
      ((degreeOf_mul_le ..).trans (Nat.add_le_add ha ((Vanish.grad ..).trans hb))))
  rw [show 3*n=n+n+n by omega]
  exact (degreeOf_add_le ..).trans (max_le
    ((degreeOf_mul_le ..).trans (Nat.add_le_add (hc 0) hb))
    ((degreeOf_mul_le ..).trans (Nat.add_le_add (hc 1) ha)))

theorem wind_trace {p:Polynomial k} {s t:k}
    (he:applyTo p s t A=applyTo p s t B*p.derivative) :
    applyTo p s t (wind A B)=(applyTo p s t B)^3*p.derivative.derivative := by
  have hd := congrArg Polynomial.derivative he
  rw [Vanish.chain,Polynomial.derivative_mul,Vanish.chain] at hd
  simp only [wind,map_add,map_sub,map_mul,he]
  linear_combination (applyTo p s t B)^2 * hd

def page (x:k) : Four k →+* Wide k := ontoFourth.toRingHom.comp (sectionAt x)

theorem page_eval (x s t y z:k) (P:Four k) :
    eval ![s,t,y,z] (page x P)=eval ![x,y,s,t] P := by
  change eval ![s,t,y,z] (ontoFourth (sectionAt x P))=_
  rw [across]
  change ((eval ![s,t,y]).comp (sectionAt x)) P=_
  suffices (eval ![s,t,y]).comp (sectionAt x) = eval ![x,y,s,t] from DFunLike.congr_fun this P
  apply MvPolynomial.ringHom_ext
  · intro a;simp [sectionAt]
  intro i
  fin_cases i <;> simp [sectionAt]

theorem page_bounds (x:k) {d b:ℕ} (hd:degreeOf 1 A≤d) (hs:degreeOf 2 A≤b)
    (ht:degreeOf 3 A≤b) : sizes (page x A) ≤ ![b,b,d,0] :=
  fourth_size _ _ ((section_degree x A 0).trans hs) ((section_degree x A 1).trans ht)
    ((section_degree x A 2).trans hd)

theorem page_trace (x s t z:k) (p:Polynomial k) (P:Four k) :
    eval ![s,t,p.eval x,z] (page x P)=(applyTo p s t P).eval x := by
  change eval ![s,t,p.eval x,z] (ontoFourth (sectionAt x P))=_
  rw [across,section_eval]

theorem sample_trace (x z:k) (p:Polynomial k) (P:Four k) :
    eval ![x,p.eval x,p.derivative.eval x,z] P=(QuadTaylor.sample z p P).eval x := by
  suffices eval ![x,p.eval x,p.derivative.eval x,z] =
      (Polynomial.evalRingHom x).comp (QuadTaylor.sample z p) from DFunLike.congr_fun this P
  apply MvPolynomial.ringHom_ext
  · intro a;simp
  intro i
  fin_cases i <;> simp [QuadTaylor.point]

end Coal
end Aster71.Plane.Cubic.Grid.Generic
end
end
section
noncomputable section
namespace Aster71.Plane.Cubic.Grid.Generic
open MvPolynomial Finset Arc
open scoped Classical
variable {k ι α : Type} [Field k]

namespace Coal
open QuadTaylor.Euler.Simple
open QuadTaylor.Singular.Fine.Arrow
variable {Γ:Finset k} {g:k→Polynomial k} {I:Finset α} {site value:α→k}
  {S T:k→k} {A B:Four k} {F:Fraction k}


def move (x:k) (N D:Wide k) (p:ℕ) (J:Four k) : Wide k :=
  ∑ m ∈ J.support,C (J.coeff m*x^(m 0))*«X» 2^(m 1)*N^(m 2)*D^(p-m 2)*«X» 3^(m 3)

theorem move_eval (x s t y v z:k) (N D:Wide k) (p:ℕ) (J:Four k)
    (hv:eval ![s,t,y,z] N=eval ![s,t,y,z] D*v) (hj : degreeOf 2 J≤p) :
    eval ![s,t,y,z] (move x N D p J)=eval ![s,t,y,z] D^p*eval ![x,y,v,z] J := by
  unfold move
  conv_rhs => rw [J.as_sum,map_sum,Finset.mul_sum]
  rw [map_sum]
  apply sum_congr rfl
  intro m hm
  have he := (monomial_le_degreeOf 2 hm).trans hj
  simp only [map_mul,map_pow,eval_C,eval_X,hv,eval_monomial,Finsupp.prod_pow,Fin.prod_univ_four]
  conv_rhs => lhs; rw [← Nat.add_sub_of_le he,pow_add]
  simp [mul_pow]
  ring

def volume (p a b : ℕ) : Rect := ![p,p,a+p*7,b]
def shape (p:ℕ) : Rect := ![p,p,p*7,0]
theorem move_size (x:k) {N D:Wide k} (hN:sizes N≤ shape 1) (hD:sizes D≤ shape 1)
    {p a b:ℕ} {J:Four k} (hy:degreeOf 1 J≤a) (hj:degreeOf 2 J≤p) (hz:degreeOf 3 J≤b) :
    sizes (move x N D p J)≤volume p a b := by
  intro i
  unfold sizes move
  apply (degreeOf_sum_le ..).trans
  refine Finset.sup_le fun m hm => ?_
  have h₁ := (monomial_le_degreeOf 1 hm).trans hy
  have h₂ := (monomial_le_degreeOf 2 hm).trans hj
  have h₃ := (monomial_le_degreeOf 3 hm).trans hz
  refine (degreeOf_mul_le ..).trans ((Nat.add_le_add
    ((degreeOf_mul_le ..).trans (Nat.add_le_add
      ((degreeOf_mul_le ..).trans (Nat.add_le_add
        ((degreeOf_C_mul_le ..).trans (degreeOf_pow_le ..))
        ((degreeOf_pow_le ..).trans (Nat.mul_le_mul_left _ (hN i)))))
      ((degreeOf_pow_le ..).trans (Nat.mul_le_mul_left _ (hD i)))))
    (degreeOf_pow_le ..)).trans ?_)
  fin_cases i <;> simp [volume,shape,degreeOf_X] <;> omega

def test (x:k) (A B P Q : Four k) :=
  page x (wind A B)*move x (page x A) (page x B) 0 Q -
    move x (page x A) (page x B) 3 P

theorem test_size {P Q:Four k} (x:k) (ha:degreeOf 1 A≤7) (hb:degreeOf 1 B≤7)
    (hA:Aster71.Plane.QuadTaylor.Euler.Simple.narrow A) (hB:Aster71.Plane.QuadTaylor.Euler.Simple.narrow B)
    (hp:degreeOf 1 P≤85) (hp':degreeOf 2 P≤3) (hP:degreeOf 3 P≤359)
    (hq:degreeOf 1 Q≤85) (hq':degreeOf 2 Q=0) (hQ:degreeOf 3 Q≤359) :
    sizes (test x A B P Q) ≤ headroom := by
  have hn : sizes (page x A) ≤ shape 1 := page_bounds x ha hA.1 hA.2
  have hd : sizes (page x B) ≤ shape 1 := page_bounds x hb hB.1 hB.2
  have hw : sizes (page x (wind A B)) ≤ shape 3 :=
    page_bounds x (wind_order ha hb) (wind_order hA.1 hB.1) (wind_order hA.2 hB.2)
  intro i
  refine (degreeOf_sub_le ..).trans (max_le ((degreeOf_mul_le ..).trans
    ((Nat.add_le_add (hw i) (move_size x hn hd hq hq'.le hQ i)).trans ?_))
    ((move_size x hn hd hp hp' hP i).trans ?_)) <;> fin_cases i <;> decide

end Coal
end Aster71.Plane.Cubic.Grid.Generic
end
end
section
noncomputable section
namespace Aster71.Plane.Cubic.Grid.Generic
open MvPolynomial Finset Arc
open scoped Classical
variable {k ι α : Type} [Field k]

namespace Coal
open QuadTaylor.Euler.Simple
open QuadTaylor.Singular.Fine.Arrow
variable {Γ:Finset k} {g:k→Polynomial k} {I:Finset α} {site value:α→k}
  {S T:k→k} {A B:Four k} {F:Fraction k}


structure Backing (Γ:Finset k) (g:k→Polynomial k) (P Q:Four k) : Prop where
  py : degreeOf 1 P≤85
  pv : degreeOf 2 P≤3
  pz : degreeOf 3 P≤359
  qy : degreeOf 1 Q≤85
  qv : degreeOf 2 Q=0
  qz : degreeOf 3 Q≤359
  curve : ∀ z∈Γ, QuadTaylor.sample z (g z) Q * (g z).derivative.derivative =
      QuadTaylor.sample z (g z) P

variable {P Q:Four k}
theorem test_zero {s t z x:k} {p:Polynomial k}
    (h₁:applyTo p s t A=applyTo p s t B*p.derivative)
    (h₂:QuadTaylor.sample z p Q * p.derivative.derivative=QuadTaylor.sample z p P)
    (hp:degreeOf 2 P≤3) (hq:degreeOf 2 Q=0) :
    eval ![s,t,p.eval x,z] (test x A B P Q)=0 := by
  have hv : eval ![s,t,p.eval x,z] (page x A)=
      eval ![s,t,p.eval x,z] (page x B)*p.derivative.eval x := by
    rw [page_trace,page_trace,h₁,Polynomial.eval_mul]
  rw [test,map_sub,map_mul,move_eval _ _ _ _ _ _ _ _ _ _ hv hq.le,
    move_eval _ _ _ _ _ _ _ _ _ _ hv hp,page_trace,page_trace,wind_trace h₁,
    sample_trace,sample_trace,pow_zero,one_mul,←h₂,Polynomial.eval_mul,
    Polynomial.eval_pow,Polynomial.eval_mul]
  ring

theorem section_zero [Infinite k] [CharP k 2130706433] (h:Firm Γ g S T I site value A B)
    (hS : ∀z∈Γ, S z = F.atPoint z) (hr : ∀z∈Γ,F.den.eval z≠0)
    (ha:degreeOf 1 A≤7) (hb:degreeOf 1 B≤7) (hc:Backing Γ g P Q) :
    ∃ E:Finset k, ∀ x:k,x∉E → ∀ z:k,F.den.eval z≠0 → ∀ t y:k,
      eval ![F.atPoint z,t,y,z] (test x A B P Q)=0 := by
  obtain ⟨E,he⟩ := curtain h hS hr ha hb
  exact ⟨E,fun x hx => he x hx _ (test_size x ha hb h.num.2 h.den.2 hc.py hc.pv hc.pz hc.qy hc.qv hc.qz)
    fun z hz=>test_zero (h.equation z hz) (hc.curve z hz) hc.pv hc.qv⟩

end Coal
end Aster71.Plane.Cubic.Grid.Generic
end
end
section
noncomputable section
namespace Aster71.Plane.Cubic.Grid.Generic
open MvPolynomial Finset Arc
open scoped Classical
variable {k ι α : Type} [Field k]

namespace Coal
open QuadTaylor.Euler.Simple
open QuadTaylor.Singular.Fine.Arrow
variable {Γ:Finset k} {g:k→Polynomial k} {I:Finset α} {site value:α→k}
  {S T:k→k} {A B:Four k} {F:Fraction k}


variable {P Q:Four k}
variable {R L:Type} [CommRing R] [CommRing L]

def gauge (ι:k →+* R) (x y a b t:R) (p:ℕ) (J:Four k) :=
  ∑ m ∈ J.support,ι (J.coeff m)*x^(m 0)*y^(m 1)*a^(m 2)*b^(p-m 2)*t^(m 3)

theorem gauge_map (ι:k →+* R) (f:R →+* L) (x y a b t:R) (p:ℕ) (J:Four k) :
    f (gauge ι x y a b t p J) = gauge (f.comp ι) (f x) (f y) (f a) (f b) (f t) p J := by
  simp only [gauge,map_sum,map_mul,map_pow,RingHom.comp_apply]

theorem gauge_scale (ι:k →+* R) (x y a b t d:R) (p:ℕ) (J:Four k) (hj:degreeOf 2 J≤p) :
    gauge ι x y (d*a) (d*b) t p J=d^p*gauge ι x y a b t p J := by
  unfold gauge
  rw [mul_sum]
  apply sum_congr rfl
  intro m hm
  have he := (monomial_le_degreeOf 2 hm).trans hj
  conv_rhs => lhs; rw [← Nat.add_sub_of_le he,pow_add]
  rw [mul_pow,mul_pow]
  ring

theorem gauge_run (ι:k →+* R) (x y a b t v:R) (p:ℕ) (J:Four k)
    (hj:degreeOf 2 J≤p) (hv:a=b*v) :
    gauge ι x y a b t p J=b^p*eval₂Hom ι ![x,y,v,t] J := by
  subst a
  unfold gauge
  conv_rhs => rw [J.as_sum,map_sum,Finset.mul_sum]
  apply sum_congr rfl
  intro m hm
  have he := (monomial_le_degreeOf 2 hm).trans hj
  conv_rhs => lhs; rw [← Nat.add_sub_of_le he,pow_add]
  rw [eval₂Hom_monomial,Finsupp.prod_pow,Fin.prod_univ_four]
  simp [mul_pow]
  ring

theorem move_gauge (x s t y z:k) (N D:Wide k) (p:ℕ) (J:Four k) :
    eval ![s,t,y,z] (move x N D p J) =
      gauge (RingHom.id k) x y (eval ![s,t,y,z] N) (eval ![s,t,y,z] D) z p J := by
  simp [move,gauge]

def gate (F:Fraction k) (A B P Q:Four k) (ι:k →+* R) (x y z t:R) :=
  let G := fun n J=>gauge ι x y (F.num.eval₂ ι z) (F.den.eval₂ ι z) t n J
  G 3 (wind A B)*gauge ι x y (G 1 A) (G 1 B) z 0 Q -
    gauge ι x y (G 1 A) (G 1 B) z 3 P

theorem gate_map (F:Fraction k) (A B P Q:Four k) (ι:k →+* R) (f:R →+* L) (x y z t:R) :
    f (gate F A B P Q ι x y z t) = gate F A B P Q (f.comp ι) (f x) (f y) (f z) (f t) := by
  simp only [gate,map_sub,map_mul,gauge_map,Polynomial.hom_eval₂]

end Coal
end Aster71.Plane.Cubic.Grid.Generic
end
end
noncomputable section
namespace Aster71.Plane.Cubic.Grid.Generic
open MvPolynomial Finset Arc
open scoped Classical
variable {k ι α : Type} [Field k]

namespace Coal
open QuadTaylor.Euler.Simple
open QuadTaylor.Singular.Fine.Arrow
variable {Γ:Finset k} {g:k→Polynomial k} {I:Finset α} {site value:α→k}
  {S T:k→k} {A B:Four k} {F:Fraction k}


variable {P Q:Four k}
variable {R L:Type} [CommRing R] [CommRing L]

theorem gate_point (x y t z:k) (hA:Aster71.Plane.QuadTaylor.Euler.Simple.narrow A) (hB:Aster71.Plane.QuadTaylor.Euler.Simple.narrow B)
    (hp:degreeOf 2 P≤3) (hq:degreeOf 2 Q=0) (hu:F.den.eval z≠0) :
    gate F A B P Q (RingHom.id k) x y z t =
      F.den.eval z^3*eval ![F.atPoint z,t,y,z] (test x A B P Q) := by
  have e : F.num.eval z = F.den.eval z*F.atPoint z :=
    (mul_div_cancel₀ _ hu).symm
  rw [test,map_sub,map_mul,move_gauge,move_gauge,page_eval,page_eval,page_eval]
  simp only [gate,show ∀ D:Polynomial k,D.eval₂ (RingHom.id k) z=D.eval z from fun _ => rfl]
  rw [gauge_run _ _ _ _ _ _ _ _ _ (show degreeOf 2 (wind A B)≤3 from wind_order hA.1 hB.1) e,
    gauge_run _ _ _ _ _ _ _ _ _ hA.1 e,gauge_run _ _ _ _ _ _ _ _ _ hB.1 e,pow_one,
    gauge_scale _ _ _ _ _ _ _ _ _ hq.le,gauge_scale _ _ _ _ _ _ _ _ _ hp]
  simp only [pow_zero,one_mul,mul_sub,mul_assoc]
  rfl

theorem gate_free [Infinite k] [CharP k 2130706433] (h:Firm Γ g S T I site value A B)
    (hS : ∀z∈Γ, S z = F.atPoint z) (hr : ∀z∈Γ,F.den.eval z≠0)
    (ha:degreeOf 1 A≤7) (hb:degreeOf 1 B≤7) (hc:Backing Γ g P Q) :
    gate F A B P Q C («X» 0) («X» 1) («X» 2) («X» 3) = (0:Wide k) := by
  obtain ⟨E,he⟩ := section_zero h hS hr ha hb hc
  obtain ⟨a,ha⟩ := card_pos.mp (show 0<Γ.card by have := h.large;omega)
  have hn : F.den≠0 := fun hv=> hr a ha (by rw [hv,Polynomial.eval_zero])
  let D := F.den.roots.toFinset
  let «Z» : Fin 4 → Set k := fun _ => (↑(E ∪ D):Set k)ᶜ
  have hi : ∀ i,(«Z» i).Infinite := fun _ => (E ∪ D).finite_toSet.infinite_compl
  apply MvPolynomial.funext_set «Z» hi
  intro u hu
  have hne (j:Fin 4) : u j ∉ E ∪ D := hu j (Set.mem_univ j)
  have hv : F.den.eval (u 2)≠0 := fun hh=>hne 2 (mem_union_right _ (Multiset.mem_toFinset.mpr
    ((Polynomial.mem_roots hn).mpr hh)))
  have hf : (eval u).comp C=RingHom.id k := RingHom.ext fun _ => eval_C _
  rw [gate_map,hf,eval_X,eval_X,eval_X,eval_X,gate_point _ _ _ _ h.num.2 h.den.2 hc.pv hc.qv hv,
    he _ (fun hh=>hne 0 (mem_union_left _ hh)) _ hv,mul_zero,map_zero]

theorem gate_all {K:Type} [Field K] (ι:k→+*K) (x y s t z v:K)
    (hA:Aster71.Plane.QuadTaylor.Euler.Simple.narrow A) (hB:Aster71.Plane.QuadTaylor.Euler.Simple.narrow B) (hp:degreeOf 2 P≤3) (hq:degreeOf 2 Q=0)
    (hg:gate F A B P Q C («X» 0) («X» 1) («X» 2) («X» 3)=(0:Wide k))
    (hu:F.den.eval₂ ι z≠0) (hs:F.num.eval₂ ι z=F.den.eval₂ ι z*s)
    (hv:eval₂Hom ι ![x,y,s,t] A=eval₂Hom ι ![x,y,s,t] B*v) :
    eval₂Hom ι ![x,y,s,t] (wind A B)*eval₂Hom ι ![x,y,v,z] Q =
      eval₂Hom ι ![x,y,s,t] B^3*eval₂Hom ι ![x,y,v,z] P := by
  let e := eval₂Hom ι ![x,y,s,t]
  let f := eval₂Hom ι ![x,y,v,z]
  let m := eval₂Hom ι ![x,y,z,t]
  have hh := congrArg m hg
  have hm : m.comp C=ι := RingHom.ext fun _ => eval₂Hom_C ..
  rw [gate_map,hm,map_zero] at hh
  have hx (i : Fin 4) : m («X» i)=![x,y,z,t] i := eval₂Hom_X' ..
  rw [hx,hx,hx,hx] at hh
  change gate F A B P Q ι x y z t=0 at hh
  simp only [gate] at hh
  rw [gauge_run _ _ _ _ _ _ _ _ _ (show degreeOf 2 (wind A B)≤3 from wind_order hA.1 hB.1) hs,
    gauge_run _ _ _ _ _ _ _ _ _ hA.1 hs,gauge_run _ _ _ _ _ _ _ _ _ hB.1 hs,pow_one,
    gauge_scale _ _ _ _ _ _ _ _ _ hq.le,gauge_scale _ _ _ _ _ _ _ _ _ hp,
    gauge_run _ _ _ _ _ _ _ _ _ hq.le hv,gauge_run _ _ _ _ _ _ _ _ _ hp hv,
    pow_zero,one_mul,pow_zero,one_mul,mul_assoc,←mul_sub] at hh
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (pow_ne_zero _ hu))

end Coal
end Aster71.Plane.Cubic.Grid.Generic
end
end
section
set_option backward.isDefEq.respectTransparency true
set_option linter.all false
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
section
noncomputable section
namespace Aster71.Plane.Cubic.Grid.Generic
open MvPolynomial Finset Arc
open scoped Classical
variable {k ι α : Type} [Field k]

namespace Coal
open QuadTaylor.Euler.Simple
open QuadTaylor.Singular.Fine.Arrow
variable {Γ:Finset k} {g:k→Polynomial k} {I:Finset α} {site value:α→k}
  {S T:k→k} {A B:Four k} {F:Fraction k}


open Aster71.Plane.Quad
variable {K L:Type} [Field K] [Field L]
variable {P Q:Four k} {x y v z w : K}

theorem lower_back (p : Four k) : lower (restore p)=p := by
  suffices lower.comp (restore (k:=k))=RingHom.id _ from DFunLike.congr_fun this p
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [restore,lower_C,insert_C]
  intro i
  cases i using Fin.cases with
  | zero => simp [restore,lower_C,insert_X]
  | succ i =>
    rw [RingHom.comp_apply,restore,eval₂Hom_X',Fin.cons_succ,lower_X,RingHom.id_apply]

theorem bring (ι:k→+*K) (x y v z:K) (D:Aux k) :
    eval₂Hom (Polynomial.eval₂RingHom ι x) ![y,v,z] D =
      eval₂Hom ι ![x,y,v,z] (lower D) := by
  suffices eval₂Hom (Polynomial.eval₂RingHom ι x) ![y,v,z] =
      (eval₂Hom ι ![x,y,v,z]).comp lower from DFunLike.congr_fun this D
  apply MvPolynomial.ringHom_ext
  · suffices Polynomial.eval₂RingHom ι x =
        (eval₂Hom ι ![x,y,v,z]).comp insertTime by
      intro r
      rw [RingHom.comp_apply,lower_C,eval₂Hom_C]
      exact DFunLike.congr_fun this r
    apply Polynomial.ringHom_ext
    · intro r; simp [insert_C]
    simp [insert_X]
  intro i
  fin_cases i <;> simp [lower_X]

def shellP (P Q:Aux k) (J:Aux k) (d:ℕ) : Aux k :=
  ∑ i∈J.support,C (J.coeff i)*(«X» 0^i 0*«X» 1^i 1)*(P^i 2*Q^(d-i 2))

theorem shellP_run (ν:Polynomial k→+*K) (y v z w:K) (P Q J:Aux k) (d:ℕ)
    (h:degreeOf 2 J≤d)
    (hw:eval₂Hom ν ![y,v,z] P=w*eval₂Hom ν ![y,v,z] Q) :
    eval₂Hom ν ![y,v,z] (shellP P Q J d)=
      eval₂Hom ν ![y,v,z] Q^d*eval₂Hom ν ![y,v,w] J := by
  conv_rhs => rw [J.as_sum,map_sum,mul_sum]
  unfold shellP
  rw [map_sum]
  refine sum_congr rfl fun i hi => ?_
  have ht := (monomial_le_degreeOf 2 hi).trans h
  conv_rhs => lhs; rw [← Nat.add_sub_of_le ht,pow_add]
  rw [map_mul,map_mul,map_mul,map_mul,map_pow,map_pow,map_pow,map_pow,hw]
  simp [eval₂Hom_monomial,Finsupp.prod_pow,Fin.prod_univ_three,mul_pow]
  ring

theorem active_inj (ι:k→+*K)
    (hi:Function.Injective (eval₂Hom ι ![x,y,v,z]))
    (hp:Dense.Prepared P Q)
    (hw:eval₂Hom ι ![x,y,v,z] P=w*eval₂Hom ι ![x,y,v,z] Q) :
    Function.Injective (eval₂Hom (Polynomial.eval₂RingHom ι x) ![y,v,w]) := by
  let ν := Polynomial.eval₂RingHom ι x
  have he : eval₂Hom ν ![y,v,z] (restore P)=w*eval₂Hom ν ![y,v,z] (restore Q) := by
    rw [bring,bring,lower_back,lower_back]
    exact hw
  suffices ∀ J:Aux k,eval₂Hom ν ![y,v,w] J=0 → J=0 by
    intro a b hab
    exact sub_eq_zero.mp (this (a-b) (by rw [map_sub,hab,sub_self]))
  intro J hj
  have hz := shellP_run ν y v z w (restore P) (restore Q) J _ le_rfl he
  rw [hj,mul_zero,bring] at hz
  have h₀ := hi (hz.trans (map_zero _).symm)
  have h₁ := congrArg restore h₀
  rw [restore_lower,map_zero] at h₁
  obtain ⟨Φ,hΦ,μ,_,_,_,_,_,_,_,_,⟨a,b,c,hc,L,hL,ρ,s,hq,ha⟩,_⟩ := hp 0
  have hu := shellP_run (ρ.comp μ) (ρ a) (ρ b) s (ρ c) (restore P) (restore Q) J _ le_rfl ha
  rw [h₁,map_zero] at hu
  have hr := (mul_eq_zero.mp hu.symm).resolve_left (pow_ne_zero _ hq)
  have hf : eval₂Hom (ρ.comp μ) ![ρ a,ρ b,ρ c] =
      ρ.comp (eval₂Hom μ ![a,b,c]) := by
    apply MvPolynomial.ringHom_ext
    · intro r;simp
    intro i
    fin_cases i <;> simp
  rw [hf,RingHom.comp_apply] at hr
  exact hc ((ρ.injective (hr.trans (map_zero _).symm)).trans (map_zero _).symm)

end Coal
end Aster71.Plane.Cubic.Grid.Generic
end
end
section
noncomputable section
namespace Aster71.Plane.Cubic.Grid.Generic
open MvPolynomial Finset Arc
open scoped Classical
variable {k ι α : Type} [Field k]

namespace Coal
open QuadTaylor.Euler.Simple
open QuadTaylor.Singular.Fine.Arrow
variable {Γ:Finset k} {g:k→Polynomial k} {I:Finset α} {site value:α→k}
  {S T:k→k} {A B:Four k} {F:Fraction k}


open Aster71.Plane.Quad
variable {K L:Type} [Field K] [Field L]
variable {P Q:Four k} {x y v z w : K}

theorem fraction_good [Infinite k] (hF:BasisPair F.den F.num) (hn:F.num≠0)
    {p:Polynomial k} (hp:p≠0) : ∃ z:k,F.den.eval z ≠0 ∧ p.eval (F.atPoint z)≠0 := by
  obtain ⟨c,d,_,_,hd,hv⟩ := hF.2.2.2.resolve_left hn
  let J := fun s:k=>F.num-Polynomial.C s*F.den
  have hJ (s:k) : J s ≠0 := by
    intro h
    have he := congrArg (Polynomial.eval d) h
    simp [J,hd,hv] at he
  obtain ⟨u,hu⟩ := (F.den.roots.toFinset ∪
    p.roots.toFinset.biUnion (fun s => (J s).roots.toFinset)).exists_notMem
  have hD : F.den.eval u ≠0 := fun h=>hu <| mem_union_left _ <| Multiset.mem_toFinset.mpr
    ((Polynomial.mem_roots hF.1).mpr h)
  refine ⟨u,hD,fun hh=>hu <| mem_union_right _ <| mem_biUnion.mpr
    ⟨F.atPoint u,Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr hh),
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (hJ _)).mpr ?_)⟩⟩
  unfold Polynomial.IsRoot J
  rw [Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_C,Fraction.atPoint,
    div_mul_cancel₀ _ hD,sub_self]

theorem free_at [Infinite k] [CharP k 2130706433] (h:Firm Γ g S T I site value A B)
    (hF:BasisPair F.den F.num) (hn:F.num≠0) :
    ∃ x y z:k,F.den.eval z≠0 ∧
      eval ![x,y,F.atPoint z,0] A*eval ![x,y,F.atPoint z,1] B -
      eval ![x,y,F.atPoint z,1] A*eval ![x,y,F.atPoint z,0] B ≠ 0 := by
  obtain ⟨D,s,hs⟩ := Cross.free h true
  obtain ⟨x,hx⟩ : ∃ x:k,(Cross.bend true D s A B).eval x ≠0 := by
    by_contra! he
    exact hs (Polynomial.funext fun a=>by rw [he,Polynomial.eval_zero])
  let r := fun (t:k)=>Cross.sample x (Polynomial.C (D.eval x)) Polynomial.X (Polynomial.C t)
  let p := r 0 A*r 1 B-r 1 A*r 0 B
  have hr (a t:k) (J:Four k) : (r t J).eval a=(applyTo D a t J).eval x := by
    unfold r
    rw [Cross.sample_at,Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_C,Cross.restrict_at]
  have hp : p ≠0 := by
    intro he
    apply hx
    have ht := congrArg (Polynomial.eval s) he
    simp only [p,Polynomial.eval_sub,Polynomial.eval_mul,hr,Polynomial.eval_zero] at ht
    simpa only [Cross.bend,Cross.spot,if_true,Polynomial.eval_sub,Polynomial.eval_mul] using ht
  obtain ⟨z,hz,he⟩ := fraction_good hF hn hp
  refine ⟨x,D.eval x,z,hz,?_⟩
  have he' (t:k) (J:Four k) : (r t J).eval (F.atPoint z) =
      eval ![x,D.eval x,F.atPoint z,t] J := by
    rw [hr,← page_trace _ _ _ 0,page_eval]
  simpa only [p,Polynomial.eval_sub,Polynomial.eval_mul,he'] using he

end Coal
end Aster71.Plane.Cubic.Grid.Generic
end
end
section
noncomputable section
namespace Aster71.Plane.Cubic.Grid.Generic
open MvPolynomial Finset Arc
open scoped Classical
variable {k ι α : Type} [Field k]

namespace Coal
open QuadTaylor.Euler.Simple
open QuadTaylor.Singular.Fine.Arrow
variable {Γ:Finset k} {g:k→Polynomial k} {I:Finset α} {site value:α→k}
  {S T:k→k} {A B:Four k} {F:Fraction k}


open Aster71.Plane.Quad
variable {K L:Type} [Field K] [Field L]
variable {P Q:Four k} {x y v z w : K}

variable {R M:Type} [CommRing R] [CommRing M]

def wheel (F:Fraction k) (A B:Four k) (ι:k→+*R) (x y v z:R) : R :=
  let a:=F.num.eval₂ ι z
  let b:=F.den.eval₂ ι z
  let G:=fun t J=>gauge ι x y a b t 1 J
  b*(G 0 A*G 1 B-G 1 A*G 0 B)*((G 1 A-G 0 A)-v*(G 1 B-G 0 B))

theorem wheel_map (ι:k→+*R) (f:R→+*M) (x y v z:R) :
    f (wheel F A B ι x y v z) = wheel F A B (f.comp ι) (f x) (f y) (f v) (f z) := by
  simp only [wheel,map_sub,map_mul,map_zero,map_one,gauge_map,Polynomial.hom_eval₂]

theorem wheel_ne {a b c d u:k} (hu:u≠0) (hn:a*d-b*c≠0) :
    ∃ v:k,u*(u*a*(u*d)-u*b*(u*c))*(u*b-u*a-v*(u*d-u*c)) ≠ 0 := by
  have h1 : u*a*(u*d)-u*b*(u*c) ≠0 := by
    rw [show u*a*(u*d)-u*b*(u*c)=u^2*(a*d-b*c) by ring]
    exact mul_ne_zero (pow_ne_zero _ hu) hn
  have h2 : ∃ v:k,b-a-v*(d-c)≠0 := by
    by_contra! he
    have eb := he 0
    rw [zero_mul,sub_zero,sub_eq_zero] at eb
    subst b
    have ed := he 1
    rw [sub_self,one_mul,zero_sub,neg_eq_zero,sub_eq_zero] at ed
    exact hn (by rw [ed,sub_self])
  obtain ⟨v,hv⟩ := h2
  refine ⟨v,mul_ne_zero (mul_ne_zero hu h1) ?_⟩
  rw [show u*b-u*a-v*(u*d-u*c)=u*(b-a-v*(d-c)) by ring]
  exact mul_ne_zero hu hv

theorem wheels [Infinite k] [CharP k 2130706433] (h:Firm Γ g S T I site value A B)
    (hF:BasisPair F.den F.num) (hn:F.num≠0) :
    wheel F A B C («X» 0) («X» 1) («X» 2) («X» 3) ≠ (0:Wide k) := by
  obtain ⟨x,y,z,hz,hd⟩ := free_at h hF hn
  obtain ⟨v,hv⟩ := wheel_ne hz hd
  intro he
  let m := eval ![x,y,v,z]
  have ht := congrArg m he
  have hf : m.comp C=RingHom.id k := RingHom.ext fun _=>eval_C _
  have hx (i:Fin 4) : m («X» i)=![x,y,v,z] i := eval_X _
  rw [wheel_map,hf,hx,hx,hx,hx,map_zero] at ht
  change wheel F A B (RingHom.id k) x y v z=0 at ht
  have hd' : F.num.eval₂ (RingHom.id k) z=F.den.eval₂ (RingHom.id k) z*F.atPoint z :=
    (mul_div_cancel₀ _ hz).symm
  simp only [wheel,gauge_run _ _ _ _ _ _ _ _ _ h.num.2.1 hd',
    gauge_run _ _ _ _ _ _ _ _ _ h.den.2.1 hd',pow_one] at ht
  exact hv ht

theorem affine_t (ι:k→+*R) (x y s t:R) (h:Aster71.Plane.QuadTaylor.Euler.Simple.narrow A) :
    eval₂Hom ι ![x,y,s,t] A = eval₂Hom ι ![x,y,s,0] A +
      t*(eval₂Hom ι ![x,y,s,1] A-eval₂Hom ι ![x,y,s,0] A) := by
  rw [MvPolynomial.as_sum A,map_sum,map_sum,map_sum,←sum_sub_distrib,mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun m hm => ?_
  have hk := (monomial_le_degreeOf 3 hm).trans h.2
  rcases (by omega : m 3=0 ∨ m 3=1) with hh|hh <;>
    simp [eval₂Hom_monomial,Finsupp.prod_pow,Fin.prod_univ_four,hh] <;> ring

end Coal
end Aster71.Plane.Cubic.Grid.Generic
end
end
section
noncomputable section
namespace Aster71.Plane.Cubic.Grid.Generic
open MvPolynomial Finset Arc
open scoped Classical
variable {k ι α : Type} [Field k]

namespace Coal
open QuadTaylor.Euler.Simple
open QuadTaylor.Singular.Fine.Arrow
variable {Γ:Finset k} {g:k→Polynomial k} {I:Finset α} {site value:α→k}
  {S T:k→k} {A B:Four k} {F:Fraction k}


open Aster71.Plane.Quad
variable {K L:Type} [Field K] [Field L]
variable {P Q:Four k} {x y v z w : K}

theorem solve {a b c d u v:K}
    (hh:u*(u*a*(u*d)-u*b*(u*c))*(u*b-u*a-v*(u*d-u*c)) ≠0) :
    ∃ t:K,c+t*(d-c)≠0 ∧ a+t*(b-a)=(c+t*(d-c))*v := by
  let D := b-a-v*(d-c)
  have hd : D ≠0 := by
    intro he
    have he' : u*b-u*a-v*(u*d-u*c)=u*D := by unfold D;ring
    exact hh (by rw [he',he,mul_zero,mul_zero])
  let t:K := (v*c-a)/D
  have he : t*D=v*c-a := div_mul_cancel₀ _ hd
  refine ⟨t,fun h=>hh ?_,?_⟩
  · have hx : u*a*(u*d)-u*b*(u*c)=0 := by
      unfold D at he
      linear_combination u^2*((d-c)*he-(b-a-v*(d-c))*h)
    rw [hx,mul_zero,zero_mul]
  · unfold D at he
    linear_combination he

theorem pivot_at [Infinite k] [CharP k 2130706433] (ι:k→+*K)
    (hi:Function.Injective (eval₂Hom ι ![x,y,v,z]))
    (h:Firm Γ g S T I site value A B)
    (hF:BasisPair F.den F.num) (hn:F.num≠0) :
    ∃ s t:K, F.den.eval₂ ι z≠0 ∧ F.num.eval₂ ι z=F.den.eval₂ ι z*s ∧
      eval₂Hom ι ![x,y,s,t] B ≠0 ∧ eval₂Hom ι ![x,y,s,t] A=eval₂Hom ι ![x,y,s,t] B*v := by
  let m := eval₂Hom ι ![x,y,v,z]
  have hh := hi.ne (wheels h hF hn)
  have hf : m.comp C=ι := RingHom.ext fun _=>eval₂Hom_C ..
  have hx (i:Fin 4) : m («X» i)=![x,y,v,z] i := eval₂Hom_X' ..
  change m _ ≠ m 0 at hh
  rw [wheel_map,hf,hx,hx,hx,hx,map_zero] at hh
  change wheel F A B ι x y v z ≠0 at hh
  unfold wheel at hh
  dsimp only at hh
  have hu : F.den.eval₂ ι z ≠0 := by intro he; apply hh; rw [he,zero_mul,zero_mul]
  let s := F.num.eval₂ ι z / F.den.eval₂ ι z
  have hs : F.num.eval₂ ι z=F.den.eval₂ ι z*s := (mul_div_cancel₀ _ hu).symm
  simp only [gauge_run _ _ _ _ _ _ _ _ _ h.num.2.1 hs,
    gauge_run _ _ _ _ _ _ _ _ _ h.den.2.1 hs,pow_one] at hh
  obtain ⟨t,ht,he⟩ := solve hh
  refine ⟨s,t,hu,hs,?_,?_⟩
  · rwa [affine_t _ _ _ _ _ h.den.2]
  · rw [affine_t _ _ _ _ _ h.num.2,affine_t _ _ _ _ _ h.den.2]
    exact he

end Coal
end Aster71.Plane.Cubic.Grid.Generic
end
end
section
noncomputable section
namespace Aster71.Plane.Cubic.Grid.Generic
open MvPolynomial Finset Arc
open scoped Classical
variable {k ι α : Type} [Field k]

namespace Coal
open QuadTaylor.Euler.Simple
open QuadTaylor.Singular.Fine.Arrow
variable {Γ:Finset k} {g:k→Polynomial k} {I:Finset α} {site value:α→k}
  {S T:k→k} {A B:Four k} {F:Fraction k}


open Aster71.Plane.Quad
variable {K L:Type} [Field K] [Field L]
variable {P Q:Four k} {x y v z w : K}

def brisk (A B P:Four k) := B*pderiv 0 P+A*pderiv 1 P
def storm (A B:Four k) :=
  brisk A B (wind A B)*B-3*wind A B*brisk A B B

theorem brisk_trace {p:Polynomial k} {s t:k}
    (he:applyTo p s t A=applyTo p s t B*p.derivative) (P:Four k) :
    applyTo p s t (brisk A B P)=applyTo p s t B * (applyTo p s t P).derivative := by
  rw [Vanish.chain]
  simp only [brisk,map_add,map_mul,he]
  ring

theorem storm_trace {p:Polynomial k} {s t:k}
    (he:applyTo p s t A=applyTo p s t B*p.derivative) :
    applyTo p s t (storm A B)=(applyTo p s t B)^5*p.derivative.derivative.derivative := by
  rw [storm,map_sub,map_mul,map_mul,map_mul,map_ofNat,brisk_trace he,brisk_trace he,
    wind_trace he,Polynomial.derivative_mul,Polynomial.derivative_pow]
  norm_num only [Nat.cast_ofNat, map_ofNat]
  ring

theorem storm_order {j:Fin 4} {n:ℕ} (ha:degreeOf j A≤n) (hb:degreeOf j B≤n) :
    degreeOf j (storm A B)≤5*n := by
  have hc {J:Four k} {d:ℕ} (h:degreeOf j J≤d) : degreeOf j (brisk A B J)≤n+d :=
    (degreeOf_add_le ..).trans (max_le
      ((degreeOf_mul_le ..).trans (Nat.add_le_add hb ((Vanish.grad ..).trans h)))
      ((degreeOf_mul_le ..).trans (Nat.add_le_add ha ((Vanish.grad ..).trans h))))
  have hw := wind_order ha hb
  have h3 : degreeOf j (3:Four k)=0 := by
    rw [show (3:Four k)=C 3 by rw [map_ofNat],degreeOf_C]
  refine (degreeOf_sub_le ..).trans (max_le
    ((degreeOf_mul_le ..).trans ((Nat.add_le_add (hc hw) hb).trans (by omega)))
    ((degreeOf_mul_le ..).trans ((Nat.add_le_add
      ((degreeOf_mul_le ..).trans (Nat.add_le_add h3.le hw)) (hc hb)).trans (by omega))))

theorem full_inj [Infinite k] [CharP k 2130706433] (ι:k→+*K)
    (hi:Function.Injective (eval₂Hom ι ![x,y,v,z]))
    (h:Firm Γ g S T I site value A B)
    (hF:BasisPair F.den F.num) (hn:F.num≠0)
    (hS : ∀z∈Γ, S z = F.atPoint z) (hr : ∀z∈Γ,F.den.eval z≠0)
    (ha:degreeOf 1 A≤7) (hb:degreeOf 1 B≤7) (hc:Backing Γ g P Q) (hp:Dense.Prepared P Q) :
    ∃ s t w:K, let e := eval₂Hom ι ![x,y,s,t]
               e B≠0 ∧ e A=e B*v ∧ e (wind A B)=e B^3*w ∧
               Function.Injective (eval₂Hom (Polynomial.eval₂RingHom ι x) ![y,v,w]) := by
  obtain ⟨s,t,hu,hs,hl,hv⟩ := pivot_at ι hi h hF hn
  let e := eval₂Hom ι ![x,y,s,t]
  let w := e (wind A B) / e B^3
  have hw : e (wind A B)=e B^3*w := (mul_div_cancel₀ _ (pow_ne_zero _ hl)).symm
  refine ⟨s,t,w,hl,hv,hw,active_inj ι hi hp ?_⟩
  have hg := gate_all ι x y s t z v h.num.2 h.den.2 hc.pv hc.qv
    (gate_free h hS hr ha hb hc) hu hs hv
  rw [hw,mul_assoc] at hg
  exact mul_left_cancel₀ (pow_ne_zero _ hl) hg.symm

end Coal
end Aster71.Plane.Cubic.Grid.Generic
end
end
section
noncomputable section
namespace Aster71.Plane.Cubic.Grid.Generic
open MvPolynomial Finset Arc
open scoped Classical
variable {k ι α : Type} [Field k]

namespace Coal
open QuadTaylor.Euler.Simple
open QuadTaylor.Singular.Fine.Arrow
variable {Γ:Finset k} {g:k→Polynomial k} {I:Finset α} {site value:α→k}
  {S T:k→k} {A B:Four k} {F:Fraction k}


open Aster71.Plane.Quad
variable {K L:Type} [Field K] [Field L]
variable {P Q:Four k} {x y v z w : K}

variable {H: MvPolynomial (Fin 4) (Polynomial k)}
variable {R:Type} [CommRing R]

def glass (A B:Four k) (H:MvPolynomial (Fin 4) (Polynomial k)) : Four k :=
  ∑ m∈H.support,insertTime (H.coeff m)*(«X» 1)^(m 0)*A^(m 1)*(wind A B)^(m 2)*
    (storm A B)^(m 3)*B^(162-(m 1+3*m 2+5*m 3))

theorem each (hh:H.totalDegree≤18) {m:Fin 4→₀ℕ} (hm:m∈H.support)
    (i:Fin 4) : m i≤18 :=
  (monomial_le_degreeOf i hm).trans ((degreeOf_le_totalDegree ..).trans hh)

theorem glass_run (e:Four k→+*R) (ν:Polynomial k→+*R) (hν:∀p:Polynomial k,e (insertTime p)=ν p)
    (y v w u:R) (hy:e («X» 1)=y)
    (hv:e A=e B*v) (hw:e (wind A B)=e B^3*w) (hu:e (storm A B)=e B^5*u)
    (hh:H.totalDegree≤18) : e (glass A B H) = e B^162*eval₂Hom ν ![y,v,w,u] H := by
  unfold glass
  rw [map_sum]
  conv_rhs => rw [H.as_sum,map_sum,mul_sum]
  refine sum_congr rfl fun m hm=>?_
  have h1 := each hh hm 1
  have h2 := each hh hm 2
  have h3 := each hh hm 3
  have he : m 1+3*m 2+5*m 3≤162 := by omega
  simp only [map_mul,map_pow,hν,hy,hv,hw,hu,eval₂Hom_monomial,Finsupp.prod_pow,
    Fin.prod_univ_four,show ![y,v,w,u] 0=y from rfl,show ![y,v,w,u] 1=v from rfl,
    show ![y,v,w,u] 2=w from rfl,show ![y,v,w,u] 3=u from rfl]
  conv_rhs => lhs;rw [← Nat.add_sub_of_le he,pow_add,pow_add,pow_add,pow_mul,pow_mul]
  simp only [mul_pow,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.vecHead,Matrix.vecTail]
  ring

theorem glass_bound (hh:H.totalDegree≤18) {j:Fin 4} {n:ℕ} (hj:j≠0)
    (ha:degreeOf j A≤n) (hb:degreeOf j B≤n) : degreeOf j (glass A B H)≤18+324*n := by
  refine (degreeOf_sum_le ..).trans (Finset.sup_le fun m hm=>?_ )
  have hp {P:Four k} {a d c:ℕ} (hd:degreeOf j P≤d) (hc:a≤c) :
      degreeOf j (P^a)≤c*d := (degreeOf_pow_le ..).trans (Nat.mul_le_mul hc hd)
  have hc (p:Polynomial k) : degreeOf j (insertTime p)≤0 := by
    fin_cases j
    · exact (hj rfl).elim
    · exact deg_time 0 p
    · exact deg_time 1 p
    · exact deg_time 2 p
  have hx : degreeOf j («X» 1 : Four k)≤1 := by
    rw [degreeOf_X]; split <;> decide
  have mul {P Q:Four k} {a b:ℕ} (h:degreeOf j P≤a) (g:degreeOf j Q≤b) :
      degreeOf j (P*Q)≤a+b := (degreeOf_mul_le ..).trans (Nat.add_le_add h g)
  exact (mul (mul (mul (mul (mul (hc _) (hp hx (each hh hm 0))) (hp ha (each hh hm 1)))
    (hp (wind_order ha hb) (each hh hm 2))) (hp (storm_order ha hb) (each hh hm 3)))
    (hp hb (Nat.sub_le 162 _))).trans (by omega)

end Coal
end Aster71.Plane.Cubic.Grid.Generic
end
end
section
noncomputable section
namespace Aster71.Plane.Cubic.Grid.Generic
open MvPolynomial Finset Arc
open scoped Classical
variable {k ι α : Type} [Field k]

namespace Coal
open QuadTaylor.Euler.Simple
open QuadTaylor.Singular.Fine.Arrow
variable {Γ:Finset k} {g:k→Polynomial k} {I:Finset α} {site value:α→k}
  {S T:k→k} {A B:Four k} {F:Fraction k}


open Aster71.Plane.Quad
variable {K L:Type} [Field K] [Field L]
variable {P Q:Four k} {x y v z w : K}

variable {H: MvPolynomial (Fin 4) (Polynomial k)}
variable {R:Type} [CommRing R]

def Witness (Γ:Finset k) (g:k→Polynomial k) (H:MvPolynomial (Fin 4) (Polynomial k)) :=
  ∀ z∈Γ,eval ![g z,(g z).derivative,(g z).derivative.derivative,
      (g z).derivative.derivative.derivative] H=0

theorem glass_zero [Infinite k] [CharP k 2130706433] (h:Firm Γ g S T I site value A B)
    (ha:degreeOf 1 A≤7) (hb:degreeOf 1 B≤7)
    (hh:H.totalDegree≤18) (hw:Witness Γ g H) : glass A B H=0 := by
  by_contra he
  have hbad := mixed_transfer (value:=value) h.size
    (fun z hz => le_trans (by decide : 178304≤178305) (h.hits z hz)) h.sites h.inj
    h.degrees S T A B 7 Dp h.num.2 h.den.2 ha hb h.equation
    h.reg 342 2286 _ he (glass_bound hh Dp ha hb)
    (glass_bound hh Dp h.num.2.1 h.den.2.1)
    (glass_bound hh Dp h.num.2.2 h.den.2.2)
  suffices ∀ z∈Γ,applyTo (g z) (S z) (T z) (glass A B H)=0 by
    have := hbad this
    have := h.large
    omega
  intro z hz
  have hν : (applyTo (g z) (S z) (T z)).comp insertTime=RingHom.id (Polynomial k) := by
    apply Polynomial.ringHom_ext
    · intro a; simp [insert_C,applyTo]
    simp [insert_X,applyTo]
  have ht := h.equation z hz
  rw [glass_run _ (RingHom.id _) (fun p=>DFunLike.congr_fun hν p)
      (g z) _ _ _ (by simp [applyTo]) ht (wind_trace ht) (storm_trace ht) hh]
  exact (congrArg (fun r=>(applyTo (g z) (S z) (T z) B)^162*r) (hw z hz)).trans (mul_zero _)

theorem reflect (ι:k→+*R) (x y s t v w u:R)
    (hb:eval₂Hom ι ![x,y,s,t] B≠0)
    (hv:eval₂Hom ι ![x,y,s,t] A=eval₂Hom ι ![x,y,s,t] B*v)
    (hw:eval₂Hom ι ![x,y,s,t] (wind A B)=eval₂Hom ι ![x,y,s,t] B^3*w)
    (hu:eval₂Hom ι ![x,y,s,t] (storm A B)=eval₂Hom ι ![x,y,s,t] B^5*u)
    (hh:H.totalDegree≤18) (hg:glass A B H=0) [IsDomain R] :
    eval₂Hom (Polynomial.eval₂RingHom ι x) ![y,v,w,u] H=0 := by
  have hν : (eval₂Hom ι ![x,y,s,t]).comp insertTime=Polynomial.eval₂RingHom ι x := by
    apply Polynomial.ringHom_ext
    · intro a; simp [insert_C]
    simp [insert_X]
  have he := congrArg (eval₂Hom ι ![x,y,s,t]) hg
  rw [glass_run _ _ (fun p=>DFunLike.congr_fun hν p) y v w u (by simp) hv hw hu hh,map_zero] at he
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hb)

end Coal
end Aster71.Plane.Cubic.Grid.Generic
end
end
noncomputable section
namespace Aster71.Plane.Cubic.Grid.Generic
open MvPolynomial Finset Arc
open scoped Classical
variable {k ι α : Type} [Field k]

namespace Coal
open QuadTaylor.Euler.Simple
open QuadTaylor.Singular.Fine.Arrow
variable {Γ:Finset k} {g:k→Polynomial k} {I:Finset α} {site value:α→k}
  {S T:k→k} {A B:Four k} {F:Fraction k}


open Aster71.Plane.Quad
variable {K L:Type} [Field K] [Field L]
variable {P Q:Four k} {x y v z w : K}

variable {H: MvPolynomial (Fin 4) (Polynomial k)}
variable {R:Type} [CommRing R]

abbrev Terrain (R:Type) [CommRing R] := MvPolynomial (Fin 4) R
abbrev Lower (R:Type) [CommRing R] := MvPolynomial (Fin 3) R

def endAxis : Terrain R ≃ₐ[R] Polynomial (Lower R) :=
  (MvPolynomial.renameEquiv R (finRotate 4)).trans (MvPolynomial.finSuccEquiv R 3)

private lemma rot_end : finRotate 4 (3 : Fin 4) = 0 := finRotate_last
private lemma rot_prev (i : Fin 3) : finRotate 4 i.castSucc = i.succ := finRotate_of_lt i.isLt

@[simp] theorem endAxis_C (a : R) :
    endAxis (C a) = Polynomial.C (C a) := by
  simp [endAxis,MvPolynomial.finSuccEquiv_apply]
@[simp] theorem endAxis_top : endAxis («X» (R:=R) (3 : Fin 4)) = Polynomial.X := by
  simp [endAxis,rot_end,MvPolynomial.finSuccEquiv_X_zero]
@[simp] theorem endAxis_low (i : Fin 3) :
    endAxis («X» (R:=R) i.castSucc) = Polynomial.C («X» i) := by
  simp [endAxis,rot_prev,MvPolynomial.finSuccEquiv_X_succ]

theorem endAxis_degree (F : Terrain R) :
    (endAxis F).natDegree = F.degreeOf 3 := by
  rw [endAxis,AlgEquiv.trans_apply,MvPolynomial.natDegree_finSuccEquiv,
    MvPolynomial.renameEquiv_apply,←rot_end,MvPolynomial.degreeOf_rename_of_injective]
  exact (finRotate 4).injective

theorem endAxis_run (ν:R→+*K) (y v w u:K) (F:Terrain R) :
    (endAxis F).eval₂ (eval₂Hom ν ![y,v,w]) u = eval₂Hom ν ![y,v,w,u] F := by
  let e := Polynomial.eval₂RingHom (eval₂Hom ν ![y,v,w]) u
  suffices e.comp endAxis.toRingEquiv.toRingHom=eval₂Hom ν ![y,v,w,u] from
    DFunLike.congr_fun this F
  apply MvPolynomial.ringHom_ext
  · intro a; simp [e]
  intro i
  have hf (j:Fin 3) : (e.comp endAxis.toRingEquiv.toRingHom) («X» j.castSucc) = ![y,v,w] j := by
    simp [e]
  rw [eval₂Hom_X']
  fin_cases i
  · exact hf 0
  · exact hf 1
  · exact hf 2
  · simp [e]

theorem forced {D:Type} [CommRing D] [IsDomain D] [DecompositionMonoid (Polynomial D)]
    {ρ:D→+*K} (hi:Function.Injective ρ) {f g:Polynomial D} (hf:Prime f)
    (hd:0<f.natDegree) {u:K} (he:f.eval₂ ρ u=0) (hg:g.eval₂ ρ u=0) : f ∣ g := by
  by_contra hn
  have hN := Koala29.Contact.resultant_ne_of_relPrime hf.ne_zero
    (hf.irreducible.isRelPrime_iff_not_dvd.mpr hn) le_rfl
  obtain ⟨U,V,_,_,h⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant f g le_rfl le_rfl
    (.inl hd.ne')
  apply hN
  apply hi
  have he' := congrArg (Polynomial.eval₂ ρ u) h
  simpa only [Polynomial.eval₂_add,Polynomial.eval₂_mul,he,hg,
    mul_zero,zero_mul,add_zero,Polynomial.eval₂_C,map_zero] using he'.symm

theorem prime_forces {J:Terrain (Polynomial k)} {ν:Polynomial k→+*K} {u:K}
    (hi:Function.Injective (eval₂Hom ν ![y,v,w])) (hf:Prime H) (hd:degreeOf 3 H=2)
    (he:eval₂Hom ν ![y,v,w,u] H=0) (hg:eval₂Hom ν ![y,v,w,u] J=0) : H ∣ J := by
  apply (map_dvd_iff endAxis).mp
  exact forced (D:=Lower (Polynomial k)) (f:=endAxis H) (g:=endAxis J) (u:=u) hi ((MulEquiv.prime_iff endAxis).mpr hf)
    (by rw [endAxis_degree,hd];decide)
    ((endAxis_run ν y v w u H).trans he) ((endAxis_run ν y v w u J).trans hg)

end Coal
end Aster71.Plane.Cubic.Grid.Generic
end
end
section
set_option backward.isDefEq.respectTransparency true
set_option linter.all false
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
section
noncomputable section
namespace Aster71.Plane.Cubic.Grid.Generic
open MvPolynomial Finset Arc
open scoped Classical
variable {k ι α : Type} [Field k]

namespace Coal
open QuadTaylor.Euler.Simple
open QuadTaylor.Singular.Fine.Arrow
variable {Γ:Finset k} {g:k→Polynomial k} {I:Finset α} {site value:α→k}
  {S T:k→k} {A B:Four k} {F:Fraction k}


open Aster71.Plane.Quad
variable {K L:Type} [Field K] [Field L]
variable {P Q:Four k} {x y v z w : K}

variable {H: MvPolynomial (Fin 4) (Polynomial k)}
variable {R:Type} [CommRing R]

local notation "Fk" => RatFunc k
local notation "ν₀" => (algebraMap (Polynomial k) (RatFunc k))

section
attribute [local instance] MvPolynomial.algebraMvPolynomial
open scoped nonZeroDivisors

theorem denominator (J:Terrain Fk) :
    ∃ (J₀:Terrain (Polynomial k)) (a:Polynomial k), a≠0 ∧
      J*C (ν₀ a)=MvPolynomial.map ν₀ J₀ := by
  obtain ⟨⟨p,m,hm⟩,he⟩ := IsLocalization.surj
    ((nonZeroDivisors (Polynomial k)).map (C (σ:=Fin 4))) J
  obtain ⟨a,ha,h⟩ := hm
  subst m
  refine ⟨p,a,nonZeroDivisors.ne_zero ha,?_⟩
  change J * MvPolynomial.map ν₀ (C a) = MvPolynomial.map ν₀ p at he
  rwa [map_C] at he
end

theorem field_forces {ν:Polynomial k→+*K} {u:K} (ψ:Fk→+*K) (hψ:ψ.comp ν₀=ν)
    (hi:Function.Injective (eval₂Hom ν ![y,v,w])) (hf:Prime H) (hd:degreeOf 3 H=2)
    (he:eval₂Hom ν ![y,v,w,u] H=0)
    (J:Terrain Fk) (hg:eval₂Hom ψ ![y,v,w,u] J=0) :
    MvPolynomial.map ν₀ H ∣ J := by
  obtain ⟨p,a,ha,hp⟩ := denominator J
  have hp' : eval₂Hom ν ![y,v,w,u] p=0 := by
    rw [←hψ,←eval₂Hom_map_hom,←hp,map_mul,hg,zero_mul]
  have hv := map_dvd (MvPolynomial.map ν₀) (prime_forces hi hf hd he hp')
  rw [←hp] at hv
  have hn : ν₀ a≠0 := fun e=>ha (RatFunc.algebraMap_injective k (e.trans (map_zero ν₀).symm))
  have hu : IsUnit (C (σ:=Fin 4) (ν₀ a)) := (isUnit_iff_ne_zero.mpr hn).map C
  exact (hu.dvd_mul_right).mp hv

theorem lift_point (ι:k→+*K) (hi:Function.Injective (eval₂Hom ι ![x,y,v,z])) :
    ∃ ψ:Fk→+*K, ψ.comp ν₀=Polynomial.eval₂RingHom ι x := by
  let ν:=Polynomial.eval₂RingHom ι x
  have hn:Function.Injective ν := by
    have he : ν=(eval₂Hom ι ![x,y,v,z]).comp insertTime := by
      apply Polynomial.ringHom_ext
      · intro a; simp [ν,insert_C]
      simp [ν,insert_X]
    intro p q hp
    rw [he,RingHom.comp_apply,RingHom.comp_apply] at hp
    exact C_injective (Fin 3) (Polynomial k) (by rw [←restore_time,←restore_time,hi hp])
  refine ⟨IsFractionRing.lift hn,RingHom.ext fun a=>?_⟩
  rw [RingHom.comp_apply,IsFractionRing.lift_algebraMap]
end Coal
end Aster71.Plane.Cubic.Grid.Generic
end
end
section
noncomputable section
namespace Aster71.Plane.Cubic.Grid.Generic
open MvPolynomial Finset Arc
open scoped Classical
variable {k ι α : Type} [Field k]

namespace Coal
open QuadTaylor.Euler.Simple
open QuadTaylor.Singular.Fine.Arrow
variable {Γ:Finset k} {g:k→Polynomial k} {I:Finset α} {site value:α→k}
  {S T:k→k} {A B:Four k} {F:Fraction k}


open Aster71.Plane.Quad
variable {K L:Type} [Field K] [Field L]
variable {P Q:Four k} {x y v z w : K}

variable {H: MvPolynomial (Fin 4) (Polynomial k)}
variable {R:Type} [CommRing R]

local notation "Fk" => RatFunc k
local notation "ν₀" => (algebraMap (Polynomial k) (RatFunc k))

structure Size (H:Terrain R) : Prop where
  weight : weightedTotalDegree Fin.val H≤7
  degree : totalDegree H≤18
  top : degreeOf 3 H=2

theorem Size.promote (hh:Size H) : Size (MvPolynomial.map ν₀ H) := by
  have hf := RatFunc.algebraMap_injective k
  constructor
  · simpa only [weightedTotalDegree,support_map_of_injective _ hf] using hh.weight
  · simpa only [totalDegree,support_map_of_injective _ hf] using hh.degree
  · simpa only [degreeOf,degrees_map_of_injective _ hf] using hh.top

def Orbit (ι:k→+*K) (x y s t v w u:K) (A B:Four k) : Prop :=
  let e := eval₂Hom ι ![x,y,s,t]
  e B≠0 ∧ e A=e B*v ∧ e (wind A B)=e B^3*w ∧ e (storm A B)=e B^5*u

def Seal (A B:Four k) : Prop :=
  ∃ (D:Terrain Fk) (_:Size D) (K:Type) (_:Field K) (ι:k→+*K) (ψ:Fk→+*K)
    (x y s t v w u:K), ψ.comp ν₀=Polynomial.eval₂RingHom ι x ∧
    Orbit ι x y s t v w u A B ∧
    (∀ J:Terrain Fk,eval₂Hom ψ ![y,v,w,u] J=0 → D∣J) ∧
    ∀ y' v' w' u':K,Orbit ι x y' s t v' w' u' A B → eval₂Hom ψ ![y',v',w',u'] D=0

theorem make_seal [Infinite k] [CharP k 2130706433]
    (h:Firm Γ g S T I site value A B)
    (hF:BasisPair F.den F.num) (hn:F.num≠0)
    (hS : ∀z∈Γ, S z = F.atPoint z) (hr : ∀z∈Γ,F.den.eval z≠0)
    (ha:degreeOf 1 A≤7) (hb:degreeOf 1 B≤7) (hc:Backing Γ g P Q) (hp:Dense.Prepared P Q)
    (hs:Size H) (hf:Prime H) (hw:Witness Γ g H) (flow:QuadTaylor.FormalFlow P Q H) : Seal A B := by
  obtain ⟨K,_,ι,x,y,v,z,hi,_⟩:=flow
  obtain ⟨ψ,hψ⟩:=lift_point ι hi
  obtain ⟨s,t,w,hl,hv,hg,hinj⟩:=full_inj ι hi h hF hn hS hr ha hb hc hp
  let e := eval₂Hom ι ![x,y,s,t]
  let u := e (storm A B)/e B^5
  have hu : e (storm A B)=e B^5*u := (mul_div_cancel₀ _ (pow_ne_zero _ hl)).symm
  have hzero := glass_zero h ha hb hs.degree hw
  have he := reflect ι x y s t v w u hl hv hg hu hs.degree hzero
  refine ⟨_,hs.promote,K,_,ι,ψ,x,y,s,t,v,w,u,hψ,⟨hl,hv,hg,hu⟩,
    field_forces ψ hψ hinj hf hs.top he,?_⟩
  intro a b c d h'
  rw [eval₂Hom_map_hom,hψ]
  exact reflect ι x a s t b c d h'.1 h'.2.1 h'.2.2.1 h'.2.2.2 hs.degree hzero

end Coal
end Aster71.Plane.Cubic.Grid.Generic
end
end
noncomputable section
namespace Aster71.Plane.Cubic.Grid.Generic
open MvPolynomial Finset Arc
open scoped Classical
variable {k ι α : Type} [Field k]

namespace Coal
open QuadTaylor.Euler.Simple
open QuadTaylor.Singular.Fine.Arrow
variable {Γ:Finset k} {g:k→Polynomial k} {I:Finset α} {site value:α→k}
  {S T:k→k} {A B:Four k} {F:Fraction k}


open Aster71.Plane.Quad
variable {K L:Type} [Field K] [Field L]
variable {P Q:Four k} {x y v z w : K}

def Glass (A B:Four k) : Prop :=
  ∃ H:Terrain (Polynomial k), Size H ∧ Prime H ∧ glass A B H=0

end Coal
end Aster71.Plane.Cubic.Grid.Generic
end
end
set_option linter.all false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency true
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
open Polynomial Finset Freeze
open MvPolynomial (degreeOf)
open scoped Classical
variable {k K : Type} [Field k] [Field K]
variable {A B A₀ B₀ : Form k} {ξ : k} {U V R W : k[X]}
open Euler.Simple (applyTo)



open Filter

def Source (A B:Form k) : Prop :=
  ∀ᶠ ξ:k in cofinite, ∃ U V R W:k[X], ∃ A₀ B₀:Form k,
    BasisPair U V ∧ BasisPair R W ∧
    (First.Sized 170 1 1 A₀ ∧ BilinearFull ξ U V R W A A₀) ∧
    (First.Sized 170 1 1 B₀ ∧ BilinearFull ξ U V R W B B₀) ∧
    (Separated B ∨ (V ≠ 0 → W ≠ 0 → Cross.Lit ξ A₀ B₀ ∧ ∃ a b c d : k[X],
        Meet.Deep.Track ξ a b c d A₀ B₀))

theorem StablePair.source (h:StablePair A B) (he:Separated B) : Source A B := by
  refine Eventually.of_forall fun ξ => ?_
  obtain ⟨U,V,R,W,hU,hR,⟨P,hP⟩,⟨Q,hQ⟩⟩ := h ξ
  exact ⟨U,V,R,W,P,Q,hU,hR,hP,hQ,.inl he⟩

theorem StrongPair.source {P:Form k} (h:StrongPair P A B)
    (he:(pack 2 P).coeff 3=0 → Separated B) : Source A B := by
  filter_upwards [h] with ξ hξ
  obtain ⟨U,V,R,W,F,G,hU,hR,hF,hG,ht⟩ := hξ
  refine ⟨U,V,R,W,F,G,hU,hR,hF,hG,?_⟩
  by_cases hp : (pack 2 P).coeff 3=0
  · exact .inl (he hp)
  exact .inr (ht hp)

namespace Cross

def Sorted (A B:Form k) : Prop :=
  Flat B ∨ (∃ (W : Fin 4 → Fin 4 → k[X]) (w : ℕ), Cramer.Flux.Plucker B W w ∧
    Operates A B W ∧ Nonempty (Cramer.Flux.Track A B (energy A W) w) ∧
    ∃ (ξ:k) (P Q:Form k), Crossed ξ A B P Q ∧ Lit ξ P Q ∧ Small A B)

def Window (k : Type) [Field k] : Prop :=
  ∀ {α : Type} {Γ : Finset k} {g : k → k[X]} {S T : k → k}
    {I : Finset α} {site value : α → k} {A B : Form k} {δ : ℕ},
    Firm Γ g S T I site value A B → Sorted A B → Cubic.Grid.Generic.Coal.Seal A B →
    Cubic.Grid.Generic.Coal.Glass A B → δ=max (degreeOf 1 A) (degreeOf 1 B+1) →
    5≤δ → δ≤7 →
    (δ=degreeOf 1 B+1 ∨
       ((degreeOf 1 A=6 ∧ degreeOf 1 B=4) ∨ (degreeOf 1 A=7 ∧ degreeOf 1 B=5))) → False


end Cross

end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
