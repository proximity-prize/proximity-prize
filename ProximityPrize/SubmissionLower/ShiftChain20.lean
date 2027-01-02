import ProximityPrize.SubmissionLower.ShiftRect20
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.Algebra.Polynomial.Basis
/-! A tower of finite windows, with a transcendental shift between consecutive windows. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Shift
open Module Submodule LinearMap
variable{K L E:Type*} [Field K][Field L][Field E][Algebra K L][Algebra K E]
  [Algebra L E][IsScalarTower K L E]
  {ι ξ:Type*} [Fintype ι][Fintype ξ]
theorem t7a{v:ι→E}{u:ξ→ L}
  (hv:LinearIndependent L v)(hu:LinearIndependent K u):
  LinearIndependent K (fun pair:ι×ξ=>u pair.2•v pair.1):=by
 rw[Fintype.linearIndependent_iff] at *
 intro c hc p
 have hs: ∑i,(∑j,c (i,j)•u j)•v i=0:=by
  rw[Fintype.sum_prod_type] at hc
  simpa only[Finset.sum_smul,smul_assoc] using hc
 exact hu (fun j=>c (p.1,j)) (hv _ hs p.1) p.2
theorem t67{z:L}(hz:Transcendental K z)(n:ℕ):
  LinearIndependent K (fun i:Fin n=>z^i.val):=by
 have h:=(Polynomial.basisMonomials K).linearIndependent.comp (Fin.val:Fin n→ℕ)
  Fin.val_injective
 have h₀:LinearIndependent K (fun i:Fin n=>(Polynomial.X:Polynomial K)^i.val):=by
  simpa[Polynomial.coe_basisMonomials,Function.comp_def,←Polynomial.C_mul_X_pow_eq_monomial] using h
 have hi:=h₀.map' (Polynomial.aeval z).toLinearMap (LinearMap.ker_eq_bot.mpr
  (transcendental_iff_injective.mp hz))
 simpa[Function.comp_def] using hi
/-- An injection lets us charge all dependencies to the larger family. -/
theorem t68(v:ξ→E)(e:ι→ξ)(he:Function.Injective e):
  Fintype.card ι+finrank K (span K (Set.range v)) ≤
   Fintype.card ξ+finrank K (span K (Set.range (v ∘ e))):=by
 classical
 let A:=Set.range e
 let W:=span K (Set.range (v ∘ e))
 let w:{i // i∉A}→E:=fun i=>v i
 let V:=span K (Set.range w)
 haveI:Module.Finite K V:=Module.Finite.span_of_finite _ (Set.finite_range w)
 haveI:Module.Finite K W:=Module.Finite.span_of_finite _ (Set.finite_range (v ∘ e))
 have hs:span K (Set.range v)≤W⊔V:=by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  by_cases hi:i∈A
  · obtain⟨j,rfl⟩:=hi
    exact mem_sup_left (Submodule.subset_span ⟨j,rfl⟩)
  exact mem_sup_right (Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩)
 have h₁:=Submodule.finrank_mono hs
 have h₂:=Submodule.finrank_sup_add_finrank_inf_eq W V
 have ha:Fintype.card {i // i∈A}=Fintype.card ι:=
  (Fintype.card_congr (Equiv.ofInjective e he)).symm
 have hb:finrank K V≤Fintype.card ξ-Fintype.card ι:=by
  rw[←ha,←Fintype.card_subtype_compl]
  exact t69 w
 have hι:=Fintype.card_le_of_injective e he
 change Fintype.card ι+_≤_+finrank K W
 omega
/-- Multiplication by a fixed nonzero scalar does not increase rank. -/
theorem rescale(v w:ι→E)(r:E)(hs:∀i, ∃c:L,w i=c•(r*v i)):
  finrank L (span L (Set.range w))≤finrank L (span L (Set.range v)):=by
 haveI:Module.Finite L (span L (Set.range v)):=Module.Finite.span_of_finite _ (Set.finite_range v)
 let f:=LinearMap.mulLeft L r
 refine(Submodule.finrank_mono ?_).trans (Submodule.finrank_map_le f (span L (Set.range v)))
 apply Submodule.span_le.mpr
 rintro _ ⟨i,rfl⟩
 obtain⟨c,hc⟩:=hs i
 rw[hc]
 exact Submodule.smul_mem _ _ (Submodule.mem_map.mpr ⟨v i,Submodule.subset_span ⟨i,rfl⟩,rfl⟩)
theorem lML{W V:Submodule K E} [Module.Finite K V][Module.Finite K W]
  {z:L}(hz:Transcendental K z)
  (hle:W≤V)(hstep:∀w∈W,(algebraMap L E z)*w∈V)
  (v:ι→E)(hv:∀i,v i∈V):
  finrank K W+finrank L (span L (Set.range v))≤finrank K V:=by
 classical
 obtain⟨κ,e,he,hs,hi⟩:=exists_linearIndependent' L v
 letI:Fintype κ:=Fintype.ofInjective e he
 let p:=(Fintype.equivFin κ).symm
 let t:=algebraMap L E z
 have h₀:=hi.comp p p.injective
 have hm:∀n,LinearIndependent K
   (fun i:Fin (Fintype.card κ)×Fin n=>t^i.2.val*((v ∘ e) ∘ p) i.1):=by
  intro n
  simpa only[Algebra.smul_def,map_pow,t] using t7a h₀ (t67 hz n)
 have hx:=ai0 _ (fun i=>hv (e (p i))) hm
 have ht:t≠0:=by
  have h:z≠0:=fun he=>hz (he.symm ▸ isAlgebraic_zero)
  exact(map_ne_zero_iff (algebraMap L E) (algebraMap L E).injective).mpr h
 let f:=LinearMap.mulLeft K t
 have hw:W.map f≤V⊓V.map f:=by
  rintro _ ⟨w,hw,rfl⟩
  exact⟨hstep w hw,⟨w,hle hw,rfl⟩⟩
 have h₁:=Submodule.finrank_mono hw
 have h₂:=Submodule.finrank_sup_add_finrank_inf_eq V (V.map f)
 have h₃:=(Submodule.equivMapOfInjective f (mul_right_injective₀ ht) W).finrank_eq
 have h₄:=Submodule.finrank_map_le f V
 change _≤finrank K (V⊔V.map f:Submodule K E) at hx
 rw[←hs,finrank_span_eq_card hi]
 omega
end ahk.Shift
