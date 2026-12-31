import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Data.Finsupp.Weight
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Tactic.Ring
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000
noncomputable section
namespace Aster71.Layers.Frob
open MvPolynomial Finset
open scoped Classical
local notation "M" => MvPolynomial (Fin 4)
local notation "D" => (Fin 4 →₀ ℕ)
variable{E ι:Type} [Field E]{T:Finset ι}{y:ι→Fin 4→E}{G:M E}
 {V:Submodule E (M E)}{p:ℕ}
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

theorem low_frame_shift{a w:ℕ} [CharP E p](hp:0<p)
  (hv:∀e:D,e.degree≤a→Finsupp.weight Fin.val e≤w →
   monomial e (1:E)∈V)
  (ht:∀F∈V,(∀z∈T,eval (y z) F=0)→F=0)
  {r:D}
  (hm:∀e∈G.support, ∀i,e i%p=r i)
  (hdeg:∀e∈G.support,e.degree<(a+1)*p∧Finsupp.weight Fin.val e<Finsupp.weight Fin.val r+(w+1)*p)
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
   have h:=(hdeg e he).2
   rw[hs e he,map_add,map_nsmul,smul_eq_mul,mul_comm (w+1)] at h
   exact hv _ (hw Finsupp.degree a (hdeg e he).1)
    (Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left (Nat.lt_of_add_lt_add_left h)))
 · rw[mul_sum]
   refine G.as_sum.trans (sum_congr rfl fun e he=> ?_)
   rw[monomial_pow,one_pow,C_mul_monomial,mul_one,monomial_mul_monomial,one_mul]
   exact congrArg (fun x=>monomial x (G.coeff e)) (hs e he)


end Aster71.Layers.Frob
end
