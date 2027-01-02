import ProximityPrize.SubmissionLower.ShiftPhysical20
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
/-! Equations and fields of one-dimensional coordinate projections. -/
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Shift
open Module Submodule MvPolynomial Geo Geo.Flow
open baw baw.baA abk.Geometry
open scoped Classical Pointwise
variable{J:Ideal R}{H G:R}{E:Type} [Field E][Algebra Ω E]{f:R →ₐ[Ω] E}
def fCz(f:R →ₐ[Ω] E)(i:Fin 5):=f (MvPolynomial.X i)
theorem t7q(f:R →ₐ[Ω] E):
  (aeval (fCz f):R →ₐ[Ω] E)=f:=by
 ext i
 rw[aeval_X]
 rfl
theorem t7r(hf:∀p,p∈J↔f p=0)
  {ι:Type}(d:ι→Fin 5)(hi:AlgebraicIndependent Ω (fun i=>f (MvPolynomial.X (d i)))):
  J.comap (rename d:MvPolynomial ι Ω →ₐ[Ω] R)= ⊥ := by
 have he:f.comp (rename d)=aeval (fun i=>f (MvPolynomial.X (d i))):=by
  ext i
  rw[AlgHom.comp_apply,rename_X,aeval_X]
 exact bot_unique fun p hp=>Ideal.mem_bot.mpr
  (algebraicIndependent_iff.mp hi p ((DFunLike.congr_fun he p).symm.trans ((hf _).mp hp)))
theorem t7t(hp:J.IsPrime)(hd:dim J≤1)
  (hf:∀p,p∈J↔f p=0)(hx:gdy J 0):
  IsAlgebraic (IntermediateField.adjoin Ω ({f (MvPolynomial.X 0),f (MvPolynomial.X 1)}:Set E)) (f (MvPolynomial.X 3)):=by
 rw[IntermediateField.isAlgebraic_adjoin_iff]
 let x:Fin 1→E:=fun _=>f (MvPolynomial.X 0)
 have hX:AlgebraicIndependent Ω x:=(algebraicIndependent_singleton_iff 0).mpr
  (gdC hf hx)
 have h:Algebra.adjoin Ω (Set.range x)≤Algebra.adjoin Ω ({f (MvPolynomial.X 0),f (MvPolynomial.X 1)}:Set E):=by
  apply Algebra.adjoin_le
  rintro _ ⟨i,rfl⟩
  exact Algebra.subset_adjoin (by simp[x])
 by_contra h₀
 have hs:Transcendental (Algebra.adjoin Ω (Set.range x)) (f (MvPolynomial.X 3)):=
  fun he=>h₀ (IsAlgebraic.tower_top_of_subalgebra_le h he)
 let d:Option (Fin 1)→Fin 5:=fun o=>o.elim 3 (fun _=>0)
 have hi:AlgebraicIndependent Ω (fun i=>f (MvPolynomial.X (d i))):=by
  rw[show(fun i=>f (MvPolynomial.X (d i)))=(fun o:Option (Fin 1)=>o.elim (f (MvPolynomial.X 3)) x)
   by funext i;cases i<;>rfl]
  exact(hX.option_iff_transcendental _).mpr hs
 have hh:=(ie7 (rename d:MvPolynomial _ Ω →ₐ[Ω] R) hp).trans hd
 rw[t7r hf d hi,pwB,Fintype.card_option,Fintype.card_fin] at hh
 omega
theorem t7p(h₂:degreeOf 2 G=0)(h₃:degreeOf 3 G=0)
  (h₄:degreeOf 4 G=0)(hG:G≠0)(he:f G=0):0<dQP G:=by
 by_contra! hb
 have hw:width G=0:=by unfold dQP at hb;omega
 have h:G.vars=∅ := by
  by_contra h
  obtain⟨i,hi⟩:=Finset.nonempty_iff_ne_empty.mpr h
  have h₀:=mem_vars_iff_degreeOf_ne_zero.mp hi
  have h0:degreeOf 0 G=0:=Nat.eq_zero_of_le_zero (degreeOf_le_iff.mpr fun m hm=>
   (Nat.le_add_right _ _).trans ((m9c G m hm).trans hw.le))
  have h1:degreeOf 1 G=0:=Nat.eq_zero_of_le_zero ((t7u G).trans hw.le)
  fin_cases i<;>simp only[Fin.reduceFinMk] at h₀<;>contradiction
 have eq:=vars_eq_empty_iff_eq_C.mp h
 rw[eq,show MvPolynomial.C (G.coeff 0)=algebraMap Ω R (G.coeff 0) from rfl,
  f.commutes] at he
 have ha:=(map_eq_zero_iff _ (algebraMap Ω E).injective).mp he
 exact hG (eq.trans (by rw[ha,map_zero]))
theorem t7s(hp:J.IsPrime)(hd:dim J≤1)
  (hf:∀p,p∈J↔f p=0)(hx:gdy J 0):
  ∃G:R,G≠0∧degreeOf 2 G=0∧degreeOf 3 G=0∧degreeOf 4 G=0 ∧
   f G=0∧plane G (fCz f)∧0<dQP G:=by
 let π:=(rename svR:MvPolynomial (Fin 2) Ω →ₐ[Ω] R)
 let ρ:=(rename (fun _:Fin 1=>(0:Fin 2)):
  MvPolynomial (Fin 1) Ω →ₐ[Ω] MvPolynomial (Fin 2) Ω)
 have he:π.comp ρ=rename (fun _:Fin 1=>(0:Fin 5)):=by
  ext i
  simp[π,ρ,svR]
 have hi:AlgebraicIndependent Ω (fun _:Fin 1=>f (MvPolynomial.X 0)):=
  (algebraicIndependent_singleton_iff 0).mpr (gdC hf hx)
 have hr:(J.comap π).comap ρ= ⊥ := by
  change J.comap (π.comp ρ)= ⊥
  rw[he]
  exact t7r hf (fun _=>0) hi
 have h₀:=ie7 ρ (hp.comap π)
 rw[hr,pwB,Fintype.card_fin] at h₀
 have h₁:=(ie7 π hp).trans hd
 have hπ:Function.Injective svR:=by intro i j;fin_cases i<;>fin_cases j<;>decide
 obtain⟨g,hg,hj⟩:=sjW hp hπ (show dim (J.comap π)+1=Fintype.card (Fin 2)
  by rw[Fintype.card_fin];omega)
 have hn (i:Fin 5) (hi:2≤ i):degreeOf i (π g)=0:=by
  by_contra he
  obtain⟨j,_,hh⟩:=mem_vars_rename _ _ (mem_vars_iff_degreeOf_ne_zero.mpr he)
  fin_cases j<;>simp[svR] at hh<;>omega
 have hv:f (π g)=0:=by
  rw[←hf]
  change g∈J.comap π
  rw[show J.comap π=_ from hj]
  exact Ideal.mem_span_singleton_self _
 refine⟨π g,hg.ne_zero,hn 2 (by decide),hn 3 (by decide),hn 4 (by decide),hv,?_,
  t7p (hn 2 (by decide)) (hn 3 (by decide)) (hn 4 (by decide)) hg.ne_zero hv⟩
 intro Q h₂ h₄ h₃ hQ
 rw[t7q,←hf] at hQ
 have hsub: ↑Q.vars⊆Set.range svR:=by
  intro i hi
  have h:=mem_vars_iff_degreeOf_ne_zero.mp hi
  fin_cases i
  · exact⟨0,rfl⟩
  · exact⟨1,rfl⟩
  · exact(h h₂).elim
  · exact(h h₃).elim
  exact(h h₄).elim
 obtain⟨q,rfl⟩:=exists_rename_eq_of_vars_subset_range _ _ hπ hsub
 change q∈J.comap π at hQ
 rw[show J.comap π=_ from hj,←ani hπ g,Ideal.mem_comap,Ideal.mem_span_singleton] at hQ
 exact hQ
end ahk.Shift
