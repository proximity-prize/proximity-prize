import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic
set_option linter.all false


set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6402QuotientDimension
open scoped BigOperators
theorem exists_outside_multiples {K U E Z C:Type*} [Field K]
  [AddCommGroup U] [Module K U] [FiniteDimensional K U]
  [AddCommGroup E] [Module K E] [FiniteDimensional K E]
  [AddCommGroup Z] [Module K Z]
  [AddCommGroup C] [Module K C] [FiniteDimensional K C]
  (rows : U →ₗ[K] E) (output : U →ₗ[K] Z) (multiples : C →ₗ[K] Z)
  (unique:∀ u,rows u=0 → output u=0 → u=0)
  (surplus:Module.finrank K E+Module.finrank K C<Module.finrank K U) :
  ∃ u:U,rows u=0∧output u ∉ LinearMap.range multiples:=by
 classical
 by_contra! closed
 let embed : LinearMap.ker rows →ₗ[K] LinearMap.range multiples :=
  (output.comp (LinearMap.ker rows).subtype).codRestrict _ (fun x => closed x.1 x.2)
 have hinj:Function.Injective embed:=by
  apply LinearMap.ker_eq_bot.mp
  rw[Submodule.eq_bot_iff]
  intro x hx
  have h0:embed x=0:=hx
  have hz:output x.1=0:=congrArg Subtype.val h0
  exact Subtype.ext (unique x.1 x.2 hz)
 have hsize:=LinearMap.finrank_le_finrank_of_injective hinj
 have hnull:=LinearMap.finrank_range_add_finrank_ker rows
 have h1:=LinearMap.finrank_range_le multiples
 have h2:=Submodule.finrank_le (LinearMap.range rows)
 omega
theorem regular_layers (J s m b:ℕ) (hm:2*m≤ J+s) (hb:b≤ m) :
  (∑ i∈Finset.range b,(J+4*s-(2*m+3*s-2*i)+1)) =
   b*(J+s-2*m+1)+b*(b-1):=by
 induction b with
 | zero => simp
 | succ b ih =>
  rw[Finset.sum_range_succ,ih (by omega)]
  have h0:b+1≤ m:=hb
  have h1:2*b≤2*m+3*s:=by omega
  have h2:2*m+3*s-2*b≤ J+4*s:=by omega
  cases b with
  | zero => simp; omega
  | succ b =>
   simp only[Nat.add_sub_cancel]
   zify [hm,h1,h2]; ring
end ProximityPrize.SubmissionBinaryLower.B6402QuotientDimension
namespace ProximityPrize.SubmissionBinaryLower.B6407ScaledShearPullback
theorem exists_outside_bad {K U E Z C:Type*} [Field K]
  [AddCommGroup U] [Module K U] [FiniteDimensional K U]
  [AddCommGroup E] [Module K E] [FiniteDimensional K E]
  [AddCommGroup Z] [Module K Z] [FiniteDimensional K Z]
  [AddCommGroup C] [Module K C] [FiniteDimensional K C]
  (rows:U →ₗ[K] E) (source:U →ₗ[K] Z) (bad:Submodule K Z)
  (cofactors:bad →ₗ[K] C) (hinj:Function.Injective cofactors)
  (unique: ∀ u,rows u=0→source u=0→u=0)
  (surplus:Module.finrank K E+Module.finrank K C<Module.finrank K U):
  ∃ u:U,rows u=0∧source u∉bad:=by
 have dim:=LinearMap.finrank_le_finrank_of_injective hinj
 obtain ⟨u,rowsZero,notRange⟩:=B6402QuotientDimension.exists_outside_multiples rows source
  bad.subtype unique ((Nat.add_le_add_left dim _).trans_lt surplus)
 refine ⟨u,rowsZero,?_⟩
 intro hu
 exact notRange ⟨⟨source u,hu⟩,rfl⟩
