import ProximityPrize.SubmissionLower.LegacyPart030
import ProximityPrize.SubmissionLower.FrobeniusTerms
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
noncomputable section
namespace Aster71.Layers.Frob
open MvPolynomial Finset Koala73.Geometry
open scoped Classical
variable{E K:Type} [Field E][Field K][Algebra E K]
variable{q:ℕ}{x:Fin 4→K}
private abbrev Index:=Fin 4 →₀ ℕ

private theorem euler_single(i:Fin 4)(e:Index)(w:K):
  X i*pderiv i (monomial e w)=monomial e ((e i:K)*w):=by
 rw[pderiv_monomial]
 by_cases h:e i=0
 · simp[h]
 have hh:Finsupp.single i 1≤e:=Finsupp.single_le_iff.mpr (by omega)
 rw[ X,monomial_mul,add_tsub_cancel_of_le hh,one_mul,mul_comm]

private theorem euler_pow(S:Finset Index)(w:Index→K)(i:Fin 4)(r:ℕ)
  {n d:ℕ}(h:(∑e∈S,monomial e (w e))∈thick x (n+d)):
  (∑e∈S,monomial e ((((e i:K)-r)^n)*w e))∈thick x d:=by
 induction n generalizing d with
 | zero=>simpa using h
 | succ n ih=>
  rw[show n+1+d=n+(d+1) by omega] at h
  have hp:=ih h
  have he:=(thick x d).sub_mem ((thick x d).mul_mem_left (X i) (partial_thick i hp))
   ((thick x d).mul_mem_left (C (r:K)) (thick_anti x (Nat.le_succ d) hp))
  rw[map_sum,mul_sum,mul_sum,←sum_sub_distrib] at he
  convert he using 1
  refine sum_congr rfl fun e _=> ?_
  rw[euler_single,C_mul_monomial,←map_sub]
  congr 1
  ring


variable[Fact q.Prime][CharP K q]

private theorem residue_power(t r:ℕ)(hr:r<q):
  ((t:K)-r)^(q-1)=if t%q=r then 0 else 1:=by
 have hm:(t:K)=(r:K)↔t%q=r:=by
  rw[CharP.natCast_eq_natCast K q,Nat.ModEq,Nat.mod_eq_of_lt hr]
 have hp:q.Prime:=Fact.out
 split
 · rename_i he
   rw[hm.mpr he,sub_self,zero_pow (by have:=hp.two_le;omega:q-1≠0)]
 · rename_i he
   have hn:=sub_ne_zero.mpr (mt hm.mp he)
   have hf:((t:K)-r)^q=(t:K)-r:=by
    rw[←frobenius_def,map_sub,map_natCast,map_natCast]
   apply mul_right_cancel₀ hn
   rw[←pow_succ,Nat.sub_add_cancel hp.pos,hf,one_mul]

private theorem restrict_one(S:Finset Index)(w:Index→K)(i:Fin 4)
  {r d:ℕ}(hr:r<q)
  (h:(∑e∈S,monomial e (w e))∈thick x (q-1+d)):
  (∑e∈S.filter (fun e=>e i%q=r),monomial e (w e))∈thick x d:=by
 have hp:=euler_pow S w i r h
 have he:=(thick x d).sub_mem (thick_anti x (Nat.le_add_left d (q-1)) h) hp
 rw[←sum_sub_distrib] at he
 rw[sum_filter]
 convert he using 1
 refine sum_congr rfl fun e _=> ?_
 rw[residue_power _ _ hr]
 split<;>simp


private def rest(i j:Fin 4):Finset (Fin 4):=(univ.erase i).erase j

private theorem two_left(i j:Fin 4)(hij:i≠j):
  ∃u v:Fin 4, ∀a:Fin 4,a∈rest i j↔a=u∨a=v:=by
 revert hij j i
 decide+kernel

private theorem outside(x:Fin 4→K)(i j:Fin 4)(hij:i≠j)
  {H:MvPolynomial (Fin 4) E}
  (hh:MvPolynomial.map (algebraMap E K) H∈thick x (2*q-1))
  (r:Fin 4→ℕ)(hr:∀i,r i<q):
  (∑e∈H.support.filter (fun e=> ∀a∈rest i j,e a%q=r a),
   aeval x (monomial e (H.coeff e)))=0:=by
 obtain⟨u,v,huv⟩:=two_left i j hij
 let w:=fun e=>algebraMap E K (H.coeff e)
 have h₀:(∑e∈H.support,monomial e (w e))∈thick x (q-1+(q-1+1)):=by
  have eq:MvPolynomial.map (algebraMap E K) H= ∑e∈H.support,monomial e (w e):=by
   conv_lhs=>rw[H.as_sum,map_sum]
   simp only[map_monomial,w]
  rwa[←eq,show q-1+(q-1+1)=2*q-1 by have:0<q:=(Fact.out:q.Prime).pos;omega]
 have h₁:=restrict_one H.support w u (hr u) h₀
 have h₂:=thick_one.mp (restrict_one _ w v (hr v) h₁)
 have hs:
   (H.support.filter (fun e=>e u%q=r u)).filter (fun e=>e v%q=r v) =
   H.support.filter (fun e=> ∀a∈rest i j,e a%q=r a):=by
  ext e
  simp only[mem_filter,huv]
  constructor
  · rintro ⟨⟨hm,he⟩,he'⟩
    refine⟨hm,fun a ha=> ?_⟩
    rcases ha with rfl|rfl<;>assumption
  · exact fun h=>⟨⟨h.1,h.2 u (Or.inl rfl)⟩,h.2 v (Or.inr rfl)⟩
 rw[hs,map_sum] at h₂
 simpa only[aeval_monomial,show algebraMap K K=RingHom.id K from rfl,RingHom.id_apply,w] using h₂

private theorem fibers{I:Type} [Fintype I][DecidableEq I](B:IntermediateField E K)
  {A:I→K}(hi:LinearIndependent B A)
  (S:Finset Index)(p:Index→I)(f:Index→K)(c:K)
  (hf:∀e∈S, ∃b:B,f e=c*(b•A (p e)))
  (hs:(∑e∈S,f e)=0)(a:I):
  (∑e∈S.filter (fun e=>p e=a),f e)=0:=by
 classical
 have he (j:I):∃b:B,(∑e∈S.filter (fun e=>p e=j),f e)=c*(b•A j):=by
  let T:=S.filter fun e=>p e=j
  have hb:∀e∈T, ∃b:B,f e=c*(b•A j):=by
   intro e hem
   obtain⟨h₁,h₂⟩:=mem_filter.mp hem
   rw[←h₂]
   exact hf e h₁
  choose! b hb' using hb
  refine⟨∑e∈T,b e,?_⟩
  rw[sum_smul,mul_sum]
  exact sum_congr rfl hb'
 choose b hb using he
 rw[hb]
 by_cases hc:c=0
 · rw[hc,zero_mul]
 have hz:(∑j,b j•A j)=0:=by
  apply(mul_eq_zero.mp _).resolve_left hc
  rw[mul_sum]
  simp_rw [←hb]
  exact(sum_fiberwise S p f).trans hs
 rw[Fintype.linearIndependent_iff.mp hi b hz a,zero_smul,mul_zero]


private theorem term_factor(x:Fin 4→K)(B:IntermediateField E K)
  (hp:∀a:K,a^q∈B)(i j:Fin 4)(hij:i≠j)
  (r:Fin 4→ℕ)(e:Index)(c:E)(he:∀a∈rest i j,e a%q=r a):
  ∃b:B,aeval x (monomial e c) =
   (∏a∈rest i j,x a^r a)*(b•(x i^(e i%q)*x j^(e j%q))):=by
 let b:=algebraMap E K c * ∏a,(x a^q)^(e a/q)
 have hb:b∈B:=B.mul_mem (B.algebraMap_mem c)
  (B.prod_mem fun a _=>pow_mem (hp (x a)) (e a/q))
 refine⟨⟨b,hb⟩,?_⟩
 have hprod:(∏a,x a^e a) =
   (∏a,(x a^q)^(e a/q))*(∏a,x a^(e a%q)):=by
  rw[←prod_mul_distrib]
  refine prod_congr rfl fun a _=> ?_
  rw[←pow_mul,←pow_add,Nat.div_add_mod]
 have hrest:(∏a∈rest i j,x a^(e a%q))= ∏a∈rest i j,x a^r a:=
  prod_congr rfl fun a ha=>by rw[he a ha]
 have hrest':(∏a,x a^(e a%q))=x i^(e i%q)*(x j^(e j%q) *
   (∏a∈rest i j,x a^(e a%q))):=by
  rw[rest,mul_prod_erase _ (fun a=>x a^(e a%q)) (by simp[hij.symm]:j∈univ.erase i),
   mul_prod_erase _ (fun a=>x a^(e a%q)) (mem_univ i)]
 rw[aeval_monomial,Finsupp.prod_pow,hprod,hrest',hrest,IntermediateField.smul_def,smul_eq_mul]
 change _=_*(b*_)
 unfold b
 ac_rfl

theorem block_vanish(x:Fin 4→K)(B:IntermediateField E K)(hp:∀a:K,a^q∈B)
  (i j:Fin 4)(hij:i≠j)
  (hlin:LinearIndependent B (fun ab:Fin q×Fin q=>x i^ab.1.val*x j^ab.2.val))
  {H:MvPolynomial (Fin 4) E}
  (hh:MvPolynomial.map (algebraMap E K) H∈thick x (2*q-1))
  (r:Fin 4→ℕ):aeval x (block q r H)=0:=by
 have hpos:0<q:=(Fact.out:q.Prime).pos
 unfold block
 rw[map_sum]
 by_cases hr:∀a,r a<q
 · let S:=H.support.filter (fun e=> ∀a∈rest i j,e a%q=r a)
   let p:Index→Fin q×Fin q:=fun e=>
    (⟨e i%q,Nat.mod_lt _ hpos⟩,⟨e j%q,Nat.mod_lt _ hpos⟩)
   let ab:Fin q×Fin q:=(⟨r i,hr i⟩,⟨r j,hr j⟩)
   have hs:H.support.filter (fun e=> ∀a,e a%q=r a) =
     S.filter (fun e=>p e=ab):=by
    ext e
    simp only[S,p,ab,mem_filter,Prod.mk.injEq,Fin.mk.injEq]
    constructor
    · exact fun hu=>⟨⟨hu.1,fun a _=>hu.2 a⟩,hu.2 i,hu.2 j⟩
    · rintro ⟨⟨hm,hr'⟩,hi,hj⟩
      refine⟨hm,fun a=> ?_⟩
      by_cases hai:a=i
      · exact hai.symm ▸ hi
      by_cases haj:a=j
      · exact haj.symm ▸ hj
      exact hr' a (by simp[rest,hai,haj])
   rw[hs]
   refine fibers B hlin S p _ (∏a∈rest i j,x a^r a) ?_ (outside x i j hij hh r hr) ab
   intro e hme
   exact term_factor x B hp i j hij r e _ (mem_filter.mp hme).2
 · apply sum_eq_zero
   intro e he
   exfalso
   apply hr
   intro a
   rw[←(mem_filter.mp he).2 a]
   exact Nat.mod_lt _ hpos

end Aster71.Layers.Frob
end
