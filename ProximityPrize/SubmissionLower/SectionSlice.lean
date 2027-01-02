import ProximityPrize.SubmissionLower.JoinBound20
import Mathlib.Data.Fintype.EquivFin
import Mathlib.RingTheory.Localization.FractionRing
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace a6D.Sections
open Module Finset MvPolynomial baw baw.baA
open scoped Classical
universe u
section
variable{σ τ K:Type u} [Field K]
variable{j:σ}(e:{x:σ // x≠j} ≃ τ)(c:K)
def keep:τ ↪ σ:=e.symm.toEmbedding.trans (Function.Embedding.subtype _)
def cut:MvPolynomial σ K →ₐ[K] MvPolynomial τ K:=
 aeval fun x => if h : x ≠ j then «X» (e ⟨x,h⟩) else C c
theorem tTR (x : τ) : cut e c («X» (keep e x)) = «X» x := by
 change cut e c («X» (e.symm x).val) = _
 rw[cut,aeval_X,dif_pos (e.symm x).property]
 simp
theorem tTQ:cut e c (factor j c)=0:=by
 simp[factor,cut]
theorem tTP:(rename (keep e)).comp (cut e c)=axis j c:=by
 apply MvPolynomial.algHom_ext
 intro x
 by_cases h:x=j
 · subst x
   simp[cut]
 simp only[AlgHom.comp_apply,tSO,if_neg h,cut,aeval_X,dif_pos h,rename_X]
 change («X» (e.symm (e ⟨x,h⟩)).val : MvPolynomial σ K) = «X» x
 simp
theorem kuw(V:Submodule K (MvPolynomial σ K)):
  finrank K (V.map (axis j c).toLinearMap)=finrank K (V.map (cut e c).toLinearMap):=by
 let r:=(rename (keep e):MvPolynomial τ K →ₐ[K] MvPolynomial σ K).toLinearMap
 have hr:Function.Injective r:=rename_injective _ (keep e).injective
 rw[←tTP e c]
 change finrank K (V.map (r.comp (cut e c).toLinearMap))=_
 rw[Submodule.map_comp]
 exact((V.map (cut e c).toLinearMap).equivMapOfInjective r hr).symm.finrank_eq
end
variable{σ K:Type u}{ι:Type*} [Field K][Fintype σ]
variable{n a b:ℕ}{d:ℕ→ℕ}
variable{D V:Submodule K (MvPolynomial σ K)}
theorem tTd[Module.Finite K V](s:Finset ι)(j:ι→σ)(c:ι→K)
  (hn:Fintype.card σ=n)(hp:0<n)
  (hstage:aCN D (enlarge V) ⊥ n d)
  (hab:(∏i∈s,two K (factor (j i) (c i)))^a≤D^b):
  (n-1).factorial*(a * ∑i∈s,finrank K (V.map (axis (j i) (c i)).toLinearMap)) ≤
   b*d (n-1):=by
 let τ:=ULift.{u} (Fin (n-1))
 have ht:Fintype.card τ=n-1:=by simp[τ]
 have hsize (i:ι):Fintype.card {x:σ // x≠j i}=n-1:=by
  rw[Fintype.card_subtype_compl (fun x=>x=j i),Fintype.card_subtype_eq,hn]
 let e (i:ι):{x:σ // x≠j i} ≃ τ:=
  (Fintype.equivFinOfCardEq (hsize i)).trans Equiv.ulift.symm
 letI:=hstage.good.2
 letI:=hstage.finite
 have hm:aeH D (enlarge V) ⊥ (Fintype.card τ+1) d:=by
  rw[ht,Nat.sub_add_cancel hp]
  exact hstage.agt
 have h:=tTT (s:=s) (V:=V) MonomialOrder.lex _ (tTS K τ).injective
  (fun i=>keep (e i)) (fun i=>cut (e i) (c i)) (fun i _=>tTR _ _)
  (le_refl (enlarge V)) (fun i=>factor (j i) (c i)) (fun i _=>lMU _ _)
  (fun i _=>tTQ _ _) hstage.good.1 hab hm
 rw[ht] at h
 have he (i:ι):finrank K (V.map (axis (j i) (c i)).toLinearMap) =
   finrank K (V.map (cut (e i) (c i)).toLinearMap):=kuw (e i) (c i) V
 simpa only[he] using h
end a6D.Sections
end
