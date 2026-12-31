import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Data.Finsupp.Weight
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Tactic.Ring
import ProximityPrize.SubmissionLower.Arc117
import ProximityPrize.SubmissionLower.FrobeniusTerms
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace Aster71.Layers.Frob
section
open MvPolynomial Finset
open scoped Classical
local notation "M" => MvPolynomial (Fin 4)
local notation "D" => (Fin 4 →₀ ℕ)
variable{E ι:Type} [Field E]{T:Finset ι}{y:ι→Fin 4→E}{G:M E}
 {V:Submodule E (M E)}{p:ℕ}
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000
private theorem coefficients(ht:∀F∈V,(∀z∈T,eval (y z) F=0)→F=0)
  (a:D):∃w:T→E, ∀F∈V,(∑z:T,w z*eval (y z.val) F)=F.coeff a:=by
 let L:V →ₗ[E] (T→E):=LinearMap.pi fun z=>
  (aeval (y z.val)).toLinearMap.comp V.subtype
 have hL:LinearMap.ker L= ⊥ := by
  rw[LinearMap.ker_eq_bot']
  intro F hF
  apply Subtype.ext
  apply ht F F.property
  intro z hz
  rw[←aeval_eq_eval]
  exact congrFun hF ⟨z,hz⟩
 obtain⟨S,hS⟩:=L.exists_leftInverse_of_injective hL
 let u:(T→E) →ₗ[E] E:=(lcoeff E a).comp (V.subtype.comp S)
 let δ:T→T→E:=fun z j=>if z=j then 1 else 0
 refine⟨fun z=>u (δ z),fun F hF=> ?_⟩
 let f:V:=⟨F,hF⟩
 have h:(∑z:T,(eval (y z.val) F)•δ z)=L f:=by
  funext j
  simp[δ,L,aeval_eq_eval,f]
 have hi:S (L f)=f:=DFunLike.congr_fun hS f
 calc
  _=u (∑z:T,(eval (y z.val) F)•δ z):=by
   rw[map_sum]
   exact sum_congr rfl (fun z _=>by rw[map_smul,smul_eq_mul,mul_comm])
  _=F.coeff a:=by rw[h];change ((S (L f)).val).coeff a=_;rw[hi]

private theorem powered[ExpChar E p]
  (ht:∀F∈V,(∀z∈T,eval (y z) F=0)→F=0)
  (d:D→D)(hd:Set.InjOn d G.support)
  (hm:∀e∈G.support,monomial (d e) (1:E)∈V)
  (hz:∀z∈T,eval (y z) (∑e∈G.support,
   C (G.coeff e)*monomial (d e) (1:E)^p)=0):G=0:=by
 ext a
 change G.coeff a=0
 by_cases ha:a∈G.support
 · obtain⟨w,hw⟩:=coefficients ht (d a)
   have hs:(∑z:T,w z^p*eval (y z.val) (∑e∈G.support,
     C (G.coeff e)*monomial (d e) (1:E)^p))=0:=
    sum_eq_zero fun z _=>by rw[hz z.val z.property,mul_zero]
   simp only[map_sum,map_mul,map_pow,eval_C,mul_sum] at hs
   rw[sum_comm] at hs
   have aux (e:D) (he:e∈G.support):
     (∑z:T,w z^p*(G.coeff e*(eval (y z.val) (monomial (d e) 1))^p)) =
      G.coeff e*(if d e=d a then 1 else 0)^p:=by
    have hi:=congrArg (frobenius E p) (hw _ (hm e he))
    rw[coeff_monomial,map_sum] at hi
    simp only[map_mul,frobenius_def] at hi
    rw[←hi,mul_sum]
    exact sum_congr rfl fun z _=>by ring
   rw[sum_congr rfl aux,sum_eq_single_of_mem a ha] at hs
   · simpa using hs
   · intro b hb hba
     rw[if_neg (show d b≠d a from fun h=>hba (hd hb ha h)),
      zero_pow (expChar_pos E p).ne',mul_zero]
 exact notMem_support_iff.mp ha

/-- Injectivity persists for a common residue vector of monomials, whenever the
common monomial factor can be dropped before evaluating. -/
theorem low_frame{a w:ℕ} [CharP E p](hp:0<p)
  (hv:∀e:D,e.degree≤a→Finsupp.weight Fin.val e≤w →
   monomial e (1:E)∈V)
  (ht:∀F∈V,(∀z∈T,eval (y z) F=0)→F=0)
  {r:D}
  (hm:∀e∈G.support, ∀i,e i%p=r i)
  (hdeg:∀e∈G.support,e.degree<(a+1)*p∧Finsupp.weight Fin.val e<(w+1)*p)
  (hz:∀R,G=monomial r 1*R→ ∀z∈T,eval (y z) R=0):G=0:=by
 letI:ExpChar E p:=ExpChar.prime ((CharP.char_is_prime_or_zero E p).resolve_right hp.ne')
 let d:D→D:=fun e=>Finsupp.equivFunOnFinite.symm fun i=>e i/p
 have hs (e:D) (he:e∈G.support):e=r+p•d e:=by
  ext i
  rw[Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,←hm e he]
  exact(Nat.mod_add_div (e i) p).symm
 have hd:Set.InjOn d G.support:=by
  intro e he f hf h
  exact(hs e he).trans ((congrArg (fun x=>r+p•x) h).trans (hs f hf).symm)
 refine powered (p:=p) ht d hd ?_ (hz _ ?_)
 · intro e he
   have hw (L:D →+ ℕ) (u:ℕ) (hl:L e<(u+1)*p):L (d e)≤u:=by
    rw[hs e he,map_add,map_nsmul,smul_eq_mul,mul_comm (u+1)] at hl
    exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left
     ((Nat.le_add_left _ _).trans_lt hl))
   exact hv _ (hw Finsupp.degree a (hdeg e he).1)
    (hw (Finsupp.weight Fin.val) w (hdeg e he).2)
 · rw[mul_sum]
   refine G.as_sum.trans (sum_congr rfl fun e he=> ?_)
   rw[monomial_pow,one_pow,C_mul_monomial,mul_one,monomial_mul_monomial,one_mul]
   exact congrArg (fun x=>monomial x (G.coeff e)) (hs e he)

theorem prime_cancel{P:Ideal (M E)}(hg:G∈P)(hp:P.IsPrime)
  (hx:∀i,MvPolynomial.X i∉P){r:D}{R:M E}(he:G=monomial r 1*R):R∈P:=by
 have hnot:monomial r (1:E)∉P:=by
  rw[←prod_X_pow_eq_monomial]
  intro h
  obtain⟨i,hi,hi'⟩:=Ideal.IsPrime.prod_mem_iff.mp h
  exact hx i ((hp.pow_mem_iff_mem (r i)
   (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))).mp hi')
 rw[he] at hg
 exact(hp.mem_or_mem hg).resolve_left hnot

end
section
set_option backward.isDefEq.respectTransparency false
open MvPolynomial Finset
open scoped Classical
variable{E ι:Type} [Field E][CharP E 2130706433]
 {T:Finset ι}{y:ι→Fin 4→E}{G:MvPolynomial (Fin 4) E}
set_option maxHeartbeats 1300000
set_option maxRecDepth 18000
private theorem flat_monomial(e:Fin 4 →₀ ℕ)(hd:e.degree≤152)
  (hw:Finsupp.weight Fin.val e≤66):monomial e (1:E)∈flat.frame E 152 66:=by
 rw[flat.mem_frame,flat_standard.first,flat_standard.second]
 rw[Finsupp.degree_eq_weight_one] at hd
 constructor
 · intro f hf
   exact(mem_singleton.mp (support_monomial_subset hf):f=e).symm ▸ hd
 · intro f hf
   exact(mem_singleton.mp (support_monomial_subset hf):f=e).symm ▸ hw

theorem low_injective
  (ht:∀F∈flat.frame E 152 66,(∀z∈T,eval (y z) F=0)→F=0)
  (hm:∀e∈G.support, ∀i,e i%2130706433=0)
  (hdeg:∀e∈G.support,e.degree<153*2130706433∧Finsupp.weight Fin.val e<67*2130706433)
  (hz:∀z∈T,eval (y z) G=0):G=0:=by
 refine low_frame (p:=2130706433) (r:=0) (by decide) flat_monomial ht hm hdeg ?_
 intro R hR
 have he:G=R:=by simpa using hR
 rw[←he]
 exact hz


end
section
open MvPolynomial Finset
open scoped Classical
variable{E:Type} [Field E]
set_option maxHeartbeats 600000
theorem coeff_block(q:ℕ)(r:Fin 4→ℕ)(H:MvPolynomial (Fin 4) E)
  (e:Fin 4 →₀ ℕ):
  (block q r H).coeff e=if ∀i,e i%q=r i then H.coeff e else 0:=by
 by_cases h:e∈H.support
 · simp[block,coeff_sum,coeff_monomial,h]
 · have hz:H.coeff e=0:=by simpa[mem_support_iff] using h
   simp[block,coeff_sum,coeff_monomial,h,hz]

private theorem remCode_iff(q:ℕ)(r:Fin 4→ℕ)(e:Fin 4 →₀ ℕ):
  remCode q e=MonomialOrder.lex.toSyn (Finsupp.equivFunOnFinite.symm r)↔
   ∀i,e i%q=r i:=by
 rw[remCode,MonomialOrder.lex.toSyn.injective.eq_iff,
  Finsupp.equivFunOnFinite.symm.injective.eq_iff]
 exact funext_iff

private theorem remCode_le(q:ℕ)(a b:Fin 4 →₀ ℕ):
  remCode q (a+b)≤remCode q a+remCode q b:=by
 unfold remCode
 rw[←map_add]
 apply MonomialOrder.lex.toSyn_monotone
 intro i
 change (a i+b i)%q≤a i%q+b i%q
 rw[Nat.add_mod]
 exact Nat.mod_le _ _

theorem remainders_add_iff{q:ℕ}{r s:Fin 4→ℕ}{a b:Fin 4 →₀ ℕ}
  (ha:remCode q a≤MonomialOrder.lex.toSyn (Finsupp.equivFunOnFinite.symm r))
  (hb:remCode q b≤MonomialOrder.lex.toSyn (Finsupp.equivFunOnFinite.symm s))
  (hc:∀i,r i+s i<q):
  (∀i,(a+b) i%q=(r+s) i)↔(∀i,a i%q=r i)∧(∀i,b i%q=s i):=by
 constructor
 · intro h
   have hle:=remCode_le q a b
   rw[(remCode_iff q (r+s) _).mpr h,
    show Finsupp.equivFunOnFinite.symm (r+s) =
     Finsupp.equivFunOnFinite.symm r+Finsupp.equivFunOnFinite.symm s from by ext;rfl,
    map_add] at hle
   exact⟨(remCode_iff q r _).mp (le_antisymm ha
    (le_of_add_le_add_right (hle.trans (add_le_add_right hb _)))),
    (remCode_iff q s _).mp (le_antisymm hb
    (le_of_add_le_add_left (hle.trans (add_le_add_left ha _))))⟩
 · rintro ⟨h₁,h₂⟩ i
   rw[Finsupp.add_apply,Pi.add_apply,Nat.add_mod,h₁,h₂,Nat.mod_eq_of_lt (hc i)]

theorem block_mul{q:ℕ}(hp:0<q){r s:Fin 4→ℕ}{F G:MvPolynomial (Fin 4) E}
  (hf:∀e∈F.support,remCode q e≤MonomialOrder.lex.toSyn (Finsupp.equivFunOnFinite.symm r))
  (hg:∀e∈G.support,remCode q e≤MonomialOrder.lex.toSyn (Finsupp.equivFunOnFinite.symm s))
  (hc:∀i,r i+s i<q):block q (r+s) (F*G)=block q r F*block q s G:=by
 ext e
 have shift (H:Prop) [Decidable H] (w:(Fin 4 →₀ ℕ)×(Fin 4 →₀ ℕ)→E):
   (if H then ∑x∈Finset.antidiagonal e,w x else 0) =
    ∑x∈Finset.antidiagonal e,if H then w x else 0:=by
  by_cases h:H<;>simp[h]
 rw[coeff_block,coeff_mul,coeff_mul,shift]
 apply Finset.sum_congr rfl
 rintro ⟨a,b⟩ h
 obtain rfl:=Finset.mem_antidiagonal.mp h
 rw[coeff_block,coeff_block]
 by_cases h₁:F.coeff a=0
 · simp[h₁]
 by_cases h₂:G.coeff b=0
 · simp[h₂]
 rw[if_congr (remainders_add_iff (hf a (mem_support_iff.mpr h₁))
  (hg b (mem_support_iff.mpr h₂)) hc) rfl rfl]
 by_cases h₃:∀i,a i%q=r i
 · by_cases h₄:∀i,b i%q=s i
   · rw[if_pos ⟨h₃,h₄⟩,if_pos h₃,if_pos h₄]
   · rw[if_neg (fun h=>h₄ h.2),if_neg h₄,mul_zero]
 · rw[if_neg (fun h=>h₃ h.1),if_neg h₃,zero_mul]

end
end Aster71.Layers.Frob
end
set_option maxHeartbeats 1300000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers.Frob
open MvPolynomial Finset
open scoped Classical
variable{E ι:Type} [Field E][CharP E 2130706433]
 {T:Finset ι}{y:ι→Fin 4→E}{F G:MvPolynomial (Fin 4) E}
 {P:Ideal (MvPolynomial (Fin 4) E)}{r s:Fin 4→ℕ}
private theorem x_frame(i:Fin 4):MvPolynomial.X i∈flat.frame E 152 66:=by
 rw[flat.mem_frame,flat_standard.first,flat_standard.second]
 constructor
 · intro e he
   change e∈(monomial (Finsupp.single i 1) (1:E)).support at he
   rw[mem_singleton.mp (support_monomial_subset he),Finsupp.weight_single,one_smul]
   decide
 · intro e he
   change e∈(monomial (Finsupp.single i 1) (1:E)).support at he
   rw[mem_singleton.mp (support_monomial_subset he),Finsupp.weight_single,one_smul]
   exact i.isLt.le.trans (by decide)



end Aster71.Layers.Frob
end
