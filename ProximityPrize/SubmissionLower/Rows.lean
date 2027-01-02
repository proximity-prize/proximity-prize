import ProximityPrize.SubmissionLower.CramerRank
import Mathlib.Tactic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1400000
noncomputable section
namespace a6D.fsz
open Finset
open scoped Classical
/-- Rank of the original affine equations together with the selected hit rows. -/
def rowRank(F:Type*)[Field F]{α κ ι V:Type*} [AddCommGroup V][Module F V]
  (original:α→κ→V)(fsE:ι→V)(S:Finset ι)(z:α):ℕ:=
 Module.finrank F (Submodule.span F (Set.range (original z) ∪ fsE '' (S:Set ι)))
section
variable{F α κ ι V W:Type*} [Field F][AddCommGroup V][Module F V]
 [FiniteDimensional F V][AddCommGroup W][Module F W]{I:Finset ι}{U:Finset α}
 {e:ℕ}{hit:α→ι→ Prop}
variable(original:α→κ→V)(fsE:ι→V)
private def tJq(F:Type*)[Field F][Module F V](original:α→κ→V)
  (fsE:ι→V)(S:Finset ι)(z:α):Submodule F V:=
 Submodule.span F (Set.range (original z) ∪ fsE '' (S:Set ι))
theorem fs0(F:Type*)[Field F][Module F V](z:α):
  rowRank F original fsE ∅ z =
  Module.finrank F (Submodule.span F (Set.range (original z))):=by
 have he:((∅ : Finset ι):Set ι)= ∅ := by ext;simp
 rw[rowRank,he,Set.image_empty,Set.union_empty]
private theorem tJp(F:Type*)[Field F][Module F V][FiniteDimensional F V]
  (S:Finset ι)(i:ι)(z:α):
  rowRank F original fsE (insert i S) z =
   if fsE i∈tJq F original fsE S z then rowRank F original fsE S z
   else rowRank F original fsE S z+1:=by
 change Module.finrank F (tJq F original fsE (insert i S) z)=_
 have he:tJq F original fsE (insert i S) z =
   tJq F original fsE S z⊔Submodule.span F {fsE i}:=by
  unfold tJq
  rw[coe_insert,Set.image_insert_eq,Set.union_insert,Submodule.span_insert,sup_comm]
 rw[he]
 split
 · next h=>rw[sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr h)];rfl
 · next h=>exact Submodule.finrank_sup_span_singleton h
private theorem tJo(F:Type*)[Field F][Module F V][FiniteDimensional F V]
  (S:Finset ι)(i:ι)(z:α):
  rowRank F original fsE (insert i S) z=rowRank F original fsE S z↔
   fsE i∈tJq F original fsE S z:=by
 rw[tJp]
 split<;>simp_all
/-- A nonzero solution functional annihilates every selected row. -/
theorem fsJ(test:α→V →ₗ[F] W)(hne:∀z∈U,test z≠0)
  (horig:∀z∈U, ∀r,test z (original z r)=0)
  (hiff:∀z∈U, ∀i∈I,hit z i↔test z (fsE i)=0)
  (hu:∀S⊆I, ∀G⊆U,(∀z∈G, ∀i∈S,hit z i) →
   1<G.card→ S.card≤132407)
  (hm:∀S⊆I,S.card≤132408→ ∀z∈U, ∀B⊆U,
   (∀x∈B,rowRank F original fsE S x<rowRank F original fsE S z) →
   B.card≤(132409-S.card)*e):
  Rule hit I e (Module.finrank F V) (rowRank F original fsE) U:=by
 have hker:∀S⊆I, ∀z∈U,(∀i∈S,hit z i) →
   tJq F original fsE S z≤LinearMap.ker (test z):=by
  intro S hS z hz hh
  apply Submodule.span_le.mpr
  rintro _ (⟨r,rfl⟩ | ⟨i,hi,rfl⟩)
  · exact horig z hz r
  · exact(hiff z hz i (hS hi)).mp (hh i hi)
 refine⟨?_,?_,?_,?_,hu,hm⟩
 · intro S i z
   rw[tJp]
   split<;>omega
 · intro S T i z hST heq
   apply(tJo ..).mpr
   have hle:tJq F original fsE S z≤tJq F original fsE T z:=
    Submodule.span_mono (Set.union_subset_union_right _ (Set.image_mono hST))
   exact hle ((tJo ..).mp heq)
 · intro S hS z hz hh
   apply Submodule.finrank_lt
   intro he
   apply hne z hz
   apply LinearMap.ker_eq_top.mp
   exact top_unique (he ▸ hker S hS z hz hh)
 · intro S hS z hz hh i hi heq
   apply(hiff z hz i hi).mpr
   exact hker S hS z hz hh ((tJo ..).mp heq)
end
end a6D.fsz
end
