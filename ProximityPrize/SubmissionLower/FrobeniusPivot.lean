import Mathlib.RingTheory.MvPolynomial.MonomialOrder
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Finsupp.Fintype
set_option Elab.async false

set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1300000
set_option maxRecDepth 18000
noncomputable section
namespace Aster71.Layers.Frob
open MvPolynomial Finset Module
open scoped Classical
local notation "Pol" => MvPolynomial (Fin 4)
def lex4:MonomialOrder (Fin 4):=MonomialOrder.lex
variable{E:Type} [Field E]{m:ℕ}

def pivots(W:Submodule E (Pol E))(S:Finset (Fin 4 →₀ ℕ)):=
 S.filter (fun e=> ∃F∈W,F≠0∧lex4.degree F=e)

theorem pivot_lower(W:Submodule E (Pol E))(S:Finset (Fin 4 →₀ ℕ))
  (hs:∀F∈W,F.support⊆S):finrank E W≤(pivots W S).card:=by
 let f:W →ₗ[E] (↥(pivots W S)→E):=
  LinearMap.pi fun e=>(lcoeff (R:=E) e.val).domRestrict W
 have hf:Function.Injective f:=by
  apply(injective_iff_map_eq_zero f).mpr
  intro F hf
  by_contra hne
  have hF:F.val≠0:=fun h=>hne (Subtype.ext h)
  have he:lex4.degree F.val∈pivots W S:=
   mem_filter.mpr ⟨hs _ F.property (lex4.degree_mem_support hF),F.val,F.property,hF,rfl⟩
  exact(lex4.coeff_degree_ne_zero_iff.mpr hF) (congrFun hf ⟨_,he⟩)
 have h:=LinearMap.finrank_le_finrank_of_injective hf
 rwa[Module.finrank_pi,Fintype.card_coe] at h

def pack(e:Fin 4 →₀ ℕ)(r:Fin 4→Fin m):Fin 4 →₀ ℕ:=
 m•e+Finsupp.equivFunOnFinite.symm (fun i=>(r i).val)

theorem pack_apply(e:Fin 4 →₀ ℕ)(r:Fin 4→Fin m)(i:Fin 4):
  pack e r i=m*e i+(r i).val:=by
 simp[pack,Finsupp.smul_apply,smul_eq_mul]

theorem pack_inj(hm:0< m){a b:Fin 4 →₀ ℕ}{r s:Fin 4→Fin m}
  (h:pack a r=pack b s):a=b∧r=s:=by
 have hj (i:Fin 4):m*a i+(r i).val=m*b i+(s i).val:=by
  simpa only[pack_apply] using DFunLike.congr_fun h i
 have hs (i:Fin 4):(r i).val=(s i).val:=by
  have h':=congrArg (fun x=>x%m) (hj i)
  simpa only[Nat.add_mod,Nat.mul_mod_right,zero_add,
   Nat.mod_eq_of_lt (r i).isLt,Nat.mod_eq_of_lt (s i).isLt] using h'
 refine⟨Finsupp.ext (fun i=> ?_),funext (fun i=>Fin.ext (hs i))⟩
 have h':=hj i
 rw[hs i] at h'
 exact Nat.eq_of_mul_eq_mul_left hm (Nat.add_right_cancel h')

theorem separate{ι:Type} [Fintype ι](F:ι→ Pol E)
  (hn:∀i,F i≠0)(hd:Function.Injective (fun i=>lex4.degree (F i)))
  (c:ι→E)(hc: ∑i,c i•F i=0):c=0:=by
 funext j
 by_contra hj
 let S:=univ.filter (fun i=>c i≠0)
 obtain⟨i,hi,he⟩:=exists_max_image S (fun i=>lex4.toSyn (lex4.degree (F i)))
  ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
 have hx:(∑i,c i•F i).coeff (lex4.degree (F i))=0:=by simp[hc]
 rw[coeff_sum,sum_eq_single i] at hx
 · rw[coeff_smul,smul_eq_mul] at hx
   exact(mul_ne_zero (mem_filter.mp hi).2 (lex4.coeff_degree_ne_zero_iff.mpr (hn i))) hx
 · intro k _ hk
   rw[coeff_smul,smul_eq_mul]
   by_cases hck:c k=0
   · rw[hck,zero_mul]
   rw[mul_eq_zero]
   right
   by_contra hki
   have he':=he k (mem_filter.mpr ⟨mem_univ _,hck⟩)
   have hle:=lex4.degree_le_iff.mp (le_refl (lex4.toSyn (lex4.degree (F k))))
    _ (MvPolynomial.mem_support_iff.mpr hki)
   exact hk (hd (lex4.toSyn.injective (le_antisymm he' hle)))
 exact fun h'=>False.elim (h' (mem_univ _))


theorem pivot_transfer(hm:0< m)(W:Submodule E (Pol E))(S J:Finset (Fin 4 →₀ ℕ))
  (hs:∀F∈W,F.support⊆S)
  (L:Submodule E (Pol E))
  (hmul:∀F∈W, ∀r:Fin 4→Fin m,
   F^m*monomial (Finsupp.equivFunOnFinite.symm (fun i=>(r i).val)) (1:E)∈L)
  (hj:∀F∈L,F≠0→ ∃e∈J,F.coeff e≠0):
  finrank E W*m^4≤J.card:=by
 let I:=pivots W S
 have hu (i: ↥I):∃F∈W,F≠0∧lex4.degree F=i.val:=(mem_filter.mp i.property).2
 choose F hF hn hd using hu
 let jset:= ↥I×(Fin 4→Fin m)
 let U:jset→ Pol E:=fun p=>
  F p.1^m*monomial (Finsupp.equivFunOnFinite.symm (fun i=>(p.2 i).val)) (1:E)
 have hn' (p:jset):U p≠0:=
  mul_ne_zero (pow_ne_zero _ (hn _)) (monomial_eq_zero.not.mpr one_ne_zero)
 have hp (p:jset):lex4.degree (U p)=pack p.1.val p.2:=by
  unfold U pack
  rw[lex4.degree_mul (pow_ne_zero _ (hn p.1)) (monomial_eq_zero.not.mpr one_ne_zero),
   lex4.degree_pow,hd,lex4.degree_monomial,if_neg one_ne_zero]
 have hi:Function.Injective (fun i=>lex4.degree (U i)):=by
  intro i j h
  obtain⟨he,hr⟩:=pack_inj hm ((hp i).symm.trans (h.trans (hp j)))
  exact Prod.ext (Subtype.ext he) hr
 let f:(jset→E) →ₗ[E] Pol E:= ∑i,(LinearMap.proj i).smulRight (U i)
 have he (c:jset→E):f c= ∑i,c i•U i:=by
  simp[f,LinearMap.sum_apply]
 let g:(jset→E) →ₗ[E] (↥J→E):=
  LinearMap.pi fun e=>(lcoeff (R:=E) e.val).comp f
 have hg:Function.Injective g:=by
  apply(injective_iff_map_eq_zero g).mpr
  intro c hc
  apply separate U hn' hi
  rw[←he]
  have hmem:f c∈L:=by
   rw[he]
   exact Submodule.sum_mem L fun i _=>L.smul_mem _ (hmul _ (hF i.1) i.2)
  by_contra hne
  obtain⟨e,he',hen⟩:=hj _ hmem hne
  exact hen (congrFun hc ⟨e,he'⟩)
 have h:=LinearMap.finrank_le_finrank_of_injective hg
 rw[Module.finrank_pi,Module.finrank_pi,Fintype.card_coe] at h
 simp only[jset,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] at h
 exact(Nat.mul_le_mul_right _ (pivot_lower W S hs)).trans h

end Aster71.Layers.Frob
end
