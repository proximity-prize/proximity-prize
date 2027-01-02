import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uoH
open scoped BigOperators
lemma co5 {K U E Z C:Type*} [Field K]
  [AddCommGroup U] [Module K U] [FiniteDimensional K U]
  [AddCommGroup E] [Module K E] [FiniteDimensional K E]
  [AddCommGroup Z] [Module K Z]
  [AddCommGroup C] [Module K C] [FiniteDimensional K C]
  (rows:U →ₗ[K] E) (b:U →ₗ[K] Z) (a:C →ₗ[K] Z)
  (e:∀ u,rows u=0->b u=0->u=0)
  (g:Module.finrank K E+Module.finrank K C<Module.finrank K U):
  ∃ u:U,rows u=0/\b u ∉ LinearMap.range a:=by
 classical
 by_contra! d
 let c:LinearMap.ker rows →ₗ[K] LinearMap.range a:=
  (b.comp (LinearMap.ker rows).subtype).codRestrict _ (fun x=> d x.1 x.2)
 have f:Function.Injective c:=by
  apply LinearMap.ker_eq_bot.mp
  rw[Submodule.eq_bot_iff]
  intro x l
  have k:c x=0:=l
  have m:b x.1=0:=congrArg Subtype.val k
  exact Subtype.ext (e x.1 x.2 m)
 have j:=LinearMap.finrank_le_finrank_of_injective f
 have h:=LinearMap.finrank_range_add_finrank_ker rows
 have n:=LinearMap.finrank_range_le a
 have o:=Submodule.finrank_le (LinearMap.range rows)
 omega
lemma hQY (J s m b:ℕ) (e:2*m≤ J+s) (d:b≤ m):
  (∑ i∈Finset.range b,(J+4*s-(2*m+3*s-2*i)+1))=
   b*(J+s-2*m+1)+b*(b-1):=by
 induction b with
 | zero=> simp
 | succ b ih=>
  rw[Finset.sum_range_succ,ih (by omega)]
  have f:b+1≤ m:=d
  have a:2*b≤2*m+3*s:=by omega
  have c:2*m+3*s-2*b≤ J+4*s:=by omega
  cases b with
  | zero=> simp;omega
  | succ b=>
   simp only[Nat.add_sub_cancel]
   zify [e,a,c];ring
end ProximityPrize.SubmissionBinaryLower.uoH
namespace ProximityPrize.SubmissionBinaryLower.sY
lemma caF {K U E Z C:Type*} [Field K]
  [AddCommGroup U] [Module K U] [FiniteDimensional K U]
  [AddCommGroup E] [Module K E] [FiniteDimensional K E]
  [AddCommGroup Z] [Module K Z] [FiniteDimensional K Z]
  [AddCommGroup C] [Module K C] [FiniteDimensional K C]
  (rows:U →ₗ[K] E) (source:U →ₗ[K] Z) (f:Submodule K Z)
  (a:f →ₗ[K] C) (g:Function.Injective a)
  (e: ∀ u,rows u=0->source u=0->u=0)
  (d:Module.finrank K E+Module.finrank K C<Module.finrank K U):
  ∃ u:U,rows u=0/\source u∉f:=by
 have h:=LinearMap.finrank_le_finrank_of_injective g
 obtain⟨u,c,b⟩:=uoH.co5 rows source
  f.subtype e ((Nat.add_le_add_left h _).trans_lt d)
 refine⟨u,c,?_⟩
 intro j
 exact b ⟨⟨source u,j⟩,rfl⟩
