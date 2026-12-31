import ProximityPrize.SubmissionLower.Sky021
import ProximityPrize.SubmissionLower.SectionAxis
import Mathlib.Data.Fintype.EquivFin
import Mathlib.RingTheory.Localization.FractionRing
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace Atlas71.Multi
open Finset MvPolynomial Module Koala29.Sections
open scoped Classical
variable{σ τ ι κ ν K:Type} [Field K]
variable{E:(Fin 3 ⊕ ι) ≃ σ}{F:(Fin 3 ⊕ κ) ≃ τ}{e:(τ ⊕ ν) ≃ σ}
variable{j:(κ ⊕ ν) ≃ ι}{A:ι→ℕ}{D w:ℕ}
variable{V:Submodule K (MvPolynomial σ K)}
set_option maxHeartbeats 1600000
set_option maxRecDepth 14000
theorem axis_monomial(j:σ)(c r:K)(d:σ →₀ ℕ):
  axis j c (monomial d r)=c^(d j)•monomial (d.erase j) r:=by
 have he:d=d.erase j+Finsupp.single j (d j):=by
  ext k
  by_cases hk:k=j
  · subst k;simp
  simp[Finsupp.erase_ne hk,hk]
 have hf:axis j c (monomial (d.erase j) r)=monomial (d.erase j) r:=by
  rw[axis,aeval_monomial,monomial_eq,algebraMap_eq]
  congr 1
  refine Finsupp.prod_congr (fun k hk=> ?_)
  have hn:k≠j:=by
   rintro rfl
   exact Finsupp.mem_support_iff.mp hk Finsupp.erase_same
  rw[if_neg hn]
 conv_lhs=>rw[he,monomial_add_single,map_mul,hf,map_pow,axis,aeval_X,if_pos rfl]
 rw[mul_comm,←map_pow,C_mul']

theorem axis_box_le(hv:V≤boxSpace E K D w A)(x:σ)(c:K):
  V.map (axis x c).toLinearMap≤boxSpace E K D w A:=by
 rintro _ ⟨p,hp,rfl⟩
 have h:=(mem_restrictSupport_iff K).mp (hv hp)
 change axis x c p∈_
 rw[as_sum p,map_sum]
 apply Submodule.sum_mem
 intro d hd
 rw[axis_monomial]
 apply Submodule.smul_mem
 apply(monomial_mem_restrictSupport _).mpr
 left
 obtain⟨h₁,h₂,h₃⟩:=h hd
 have ht (i:σ):(d.erase x) i≤d i:=by
  by_cases he:i=x
  · subst i;simp
  exact le_of_eq (Finsupp.erase_ne he)
 exact⟨(Nat.add_le_add (Nat.add_le_add (ht _) (ht _)) (ht _)).trans h₁,
  (Nat.add_le_add (ht _) (Nat.mul_le_mul_left _ (ht _))).trans h₂,
  fun i=>(ht _).trans (h₃ i)⟩

theorem generic_axis(e:(τ ⊕ ν) ≃ σ)(x:τ)(c:K)(p:MvPolynomial σ K):
  generic e K (axis (e (.inl x)) c p) =
   axis x (algebraMap K (Param K ν) c) (generic e K p):=by
 induction p using MvPolynomial.induction_on with
 | C r=>
  have he:generic e K (C r)=C (algebraMap K (Param K ν) r):=
   (generic e K).commutes r
  rw[axis,aeval_C,algebraMap_eq,he,axis,aeval_C,algebraMap_eq]
 | add p q hp hq=>rw[map_add,map_add,hp,hq,map_add,map_add]
 | mul_X p i hp=>
  rw[map_mul,map_mul,hp,map_mul,map_mul]
  congr 1
  obtain⟨v,rfl⟩:=e.surjective i
  cases v with
  | inl k=>
   by_cases hk:k=x
   · subst k
     rw[axis,aeval_X,if_pos rfl,generic_left,axis,aeval_X,if_pos rfl]
     exact(generic e K).commutes c
   · simp[axis,generic_left,hk]
  | inr k=>
   change generic e K (axis _ _ (seedPoly e K k)) =
    axis _ _ (generic e K (seedPoly e K k))
   rw[generic_right,AlgHom.commutes]
   have he:axis (e (.inl x)) c (seedPoly e K k)=seedPoly e K k:=by
    simp[axis,seedPoly]
   rw[he,generic_right]

theorem lift_axis_le(e:(τ ⊕ ν) ≃ σ)(V:Submodule K (MvPolynomial σ K))
  (x:τ)(c:K):
  liftSystem (Param K ν) (generic e K) (V.map (axis (e (.inl x)) c).toLinearMap) ≤
   (liftSystem (Param K ν) (generic e K) V).map
    (axis x (algebraMap K (Param K ν) c)).toLinearMap:=by
 apply Submodule.span_le.mpr
 rintro _ ⟨_,⟨p,hp,rfl⟩,rfl⟩
 exact⟨_,change_mem (Param K ν) (generic e K) hp,(generic_axis e x c p).symm⟩

variable[Fintype τ][Fintype κ][Fintype ν][Fintype ι]

theorem Aligned.axis_rank(h:Aligned E F e j)(ord:MonomialOrder τ)
  [Module.Finite K V](hv:V≤boxSpace E K D w A)(x:τ)(c:K):
  finrank K (V.map (axis (e (.inl x)) c).toLinearMap) ≤
   (∏i,(gone j A i+1))*finrank (Param K ν)
    ((liftSystem (Param K ν) (generic e K) V).map
     (axis x (algebraMap K (Param K ν) c)).toLinearMap):=by
 exact(h.rank ord (axis_box_le hv _ _)).trans
  (Nat.mul_le_mul_left _ (Submodule.finrank_mono (lift_axis_le e V x c)))
end Atlas71.Multi
end
noncomputable section
namespace Koala29.Sections
open Module Finset MvPolynomial Atlas71 Atlas71.Multi
open scoped Classical
set_option maxHeartbeats 1600000
universe u
section
variable{σ τ K:Type u} [Field K]
variable{j:σ}(e:{x:σ // x≠j} ≃ τ)(c:K)

def keep:τ ↪ σ:=e.symm.toEmbedding.trans (Function.Embedding.subtype _)

def cut:MvPolynomial σ K →ₐ[K] MvPolynomial τ K:=
 aeval fun x => if h : x ≠ j then «X» (e ⟨x,h⟩) else C c

theorem cut_keep (x : τ) : cut e c («X» (keep e x)) = «X» x := by
 change cut e c («X» (e.symm x).val) = _
 rw[cut,aeval_X,dif_pos (e.symm x).property]
 simp

theorem cut_factor:cut e c (factor j c)=0:=by
 simp[factor,cut]

theorem cut_axis:(rename (keep e)).comp (cut e c)=axis j c:=by
 apply MvPolynomial.algHom_ext
 intro x
 by_cases h:x=j
 · subst x
   simp[cut]
 simp only[AlgHom.comp_apply,axis_X,if_neg h,cut,aeval_X,dif_pos h,rename_X]
 change («X» (e.symm (e ⟨x,h⟩)).val : MvPolynomial σ K) = «X» x
 simp

theorem cut_rank(V:Submodule K (MvPolynomial σ K)):
  finrank K (V.map (axis j c).toLinearMap)=finrank K (V.map (cut e c).toLinearMap):=by
 let r:=(rename (keep e):MvPolynomial τ K →ₐ[K] MvPolynomial σ K).toLinearMap
 have hr:Function.Injective r:=rename_injective _ (keep e).injective
 rw[←cut_axis e c]
 change finrank K (V.map (r.comp (cut e c).toLinearMap))=_
 rw[Submodule.map_comp]
 exact((V.map (cut e c).toLinearMap).equivMapOfInjective r hr).symm.finrank_eq
end

variable{σ K:Type u}{ι:Type*} [Field K][Fintype σ]
variable{n a b:ℕ}{d:ℕ→ℕ}
variable{D V:Submodule K (MvPolynomial σ K)}

theorem axis_rank_bound[Module.Finite K V](s:Finset ι)(j:ι→σ)(c:ι→K)
  (hn:Fintype.card σ=n)(hp:0<n)
  (hstage:Stage D (enlarge V) ⊥ n d)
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
 have hm:Motion D (enlarge V) ⊥ (Fintype.card τ+1) d:=by
  rw[ht,Nat.sub_add_cancel hp]
  exact hstage.motion
 have h:=motion_sections (s:=s) (V:=V) MonomialOrder.lex _ (fraction_model K τ).injective
  (fun i=>keep (e i)) (fun i=>cut (e i) (c i)) (fun i _=>cut_keep _ _)
  (le_refl (enlarge V)) (fun i=>factor (j i) (c i)) (fun i _=>factor_ne _ _)
  (fun i _=>cut_factor _ _) hstage.good.1 hab hm
 rw[ht] at h
 have he (i:ι):finrank K (V.map (axis (j i) (c i)).toLinearMap) =
   finrank K (V.map (cut (e i) (c i)).toLinearMap):=cut_rank (e i) (c i) V
 simpa only[he] using h

theorem slice_rank[Module.Finite K V](s:Finset ι)(j:ι→σ)(c:ι→K)
  (hn:Fintype.card σ=n)(hp:0<n)
  (hstage:Stage D (enlarge V) ⊥ n d)
  (hpair:Set.InjOn (fun i=>(j i,c i)) ↑s)
  (hab:(∏i∈s,two K (factor (j i) (c i)))^a≤D^b):
  a*(n-1).factorial*finrank K V ≤
   a*(n-1).factorial*finrank K (slice V (∏i∈s,factor (j i) (c i))) +
   b*d (n-1):=by
 have h:=Nat.mul_le_mul_left (a*(n-1).factorial) (slice_rank_sum V s j c hpair)
 rw[Nat.mul_add] at h
 apply h.trans
 apply Nat.add_le_add_left
 rw[Nat.mul_comm a,Nat.mul_assoc]
 exact axis_rank_bound s j c hn hp hstage hab

end Koala29.Sections
end
set_option maxHeartbeats 1400000
set_option maxRecDepth 14000
noncomputable section
namespace Atlas71.Multi
open Finset MvPolynomial Module Koala29.Sections
open scoped Classical
variable{σ τ ι κ ν K:Type} [Field K]
variable{E:(Fin 3 ⊕ ι) ≃ σ}{F:(Fin 3 ⊕ κ) ≃ τ}{e:(τ ⊕ ν) ≃ σ}
variable{j:(κ ⊕ ν) ≃ ι}{A:ι→ℕ}{D w:ℕ}
variable{V:Submodule K (MvPolynomial σ K)}{ρ:Type*}
private theorem sum_bound{s:Finset ρ}{u v:ρ→ℕ}{r r' a b m n z:ℕ}
  (hr:r≤r' + ∑i∈s,u i)(hv:∀i∈s,u i≤ m*v i)
  (h:n.factorial*(a * ∑i∈s,v i)≤b*z):
  a*n.factorial*r≤a*n.factorial*r'+b*m*z:=by
 apply(Nat.mul_le_mul_left (a*n.factorial) hr).trans
 rw[mul_add]
 apply Nat.add_le_add_left
 have hx:=Finset.sum_le_sum hv
 rw[←Finset.mul_sum] at hx
 apply(Nat.mul_le_mul_left (a*n.factorial) hx).trans
 simpa only[mul_assoc,mul_left_comm,mul_comm] using Nat.mul_le_mul_left m h

variable[Fintype τ][Fintype κ][Fintype ν][Fintype ι]
variable{H:Submodule (Param K ν) (MvPolynomial τ (Param K ν))}
variable{n a b:ℕ}{d:ℕ→ℕ}

theorem Aligned.discount_rank(h:Aligned E F e j)(ord:MonomialOrder τ)
  [Module.Finite K V](hv:V≤boxSpace E K D w A)
  (s:Finset ρ)(j₀:ρ→τ)(c:ρ→K)(hd:Fintype.card τ=n+1)
  (hstage:Stage H (enlarge (liftSystem (Param K ν) (generic e K) V)) ⊥ (n+1) d)
  (hpair:Set.InjOn (fun i=>(j₀ i,c i)) ↑s)
  (hab:(∏i∈s,two (Param K ν) (factor (j₀ i)
   (algebraMap K (Param K ν) (c i))))^a≤H^b):
  a*n.factorial*finrank K V ≤
   a*n.factorial*finrank K (discount V
    (∏i∈s,factor (e (.inl (j₀ i))) (c i))) +
   b*(∏i,(gone j A i+1))*d n:=by
 have hp:Set.InjOn (fun i=>(e (.inl (j₀ i)),c i)) ↑s:=by
  intro i hi l hl he
  apply hpair hi hl
  simpa only[Prod.mk.injEq,Equiv.apply_eq_iff_eq,Sum.inl.injEq] using he
 have hs:=slice_rank_sum V s (fun i=>e (.inl (j₀ i))) c hp
 have hb:=axis_rank_bound s j₀ (fun i=>algebraMap K (Param K ν) (c i))
  hd (Nat.zero_lt_succ _) hstage hab
 exact sum_bound (m:= ∏i,(gone j A i+1)) hs
  (fun i _=>h.axis_rank ord hv (j₀ i) (c i)) hb
end Atlas71.Multi
end
