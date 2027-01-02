import Mathlib.Algebra.Polynomial.Expand
set_option linter.all false

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace aaa.Plane
open Polynomial
variable{E:Type} [Field E]
local notation "p₁₈" => (2130706433 : ℕ)
/-- Combine the two equations after the substitution T ↦ T^2130706433. -/
def f2e(σ:E →+* E)(A B:Polynomial E)(a b c d:E):Polynomial E:=
 expand E p₁₈ (A.map σ)*(C b*A-C a*B)+expand E p₁₈ (B.map σ)*(C d*A-C c*B)
/-- When the second factor has degree below p, each coefficient of its product
with F(T^p) comes from a single pair of terms. -/
private theorem f2g{p n i:ℕ}(F:Polynomial E){G:Polynomial E}
  (hg:G.natDegree<p)(hi:i<p):
  (expand E p F*G).coeff (p*n+i)=F.coeff n*G.coeff i:=by
 have hp:0<p:=(Nat.zero_le i).trans_lt hi
 rw[coeff_mul,Finset.sum_eq_single (p*n,i)]
 · exact congrArg (· * G.coeff i) (coeff_expand_mul' hp F n)
 · rintro ⟨r,s⟩ hmem hne
   have he:r+s=p*n+i:=Finset.mem_antidiagonal.mp hmem
   change (expand E p F).coeff r*G.coeff s=0
   by_cases hs:s<p
   · by_cases hr:p∣r
     · obtain⟨u,rfl⟩:=hr
       have hsi:s=i:=by
        have h:(p*u+s)%p=(p*n+i)%p:=congrArg (· % p) he
        rwa[Nat.mul_add_mod,Nat.mul_add_mod,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hi] at h
       rw[hsi] at he
       exact(hne (Prod.ext (Nat.add_right_cancel he) hsi)).elim
     rw[coeff_expand hp,ite_eq_right hr,zero_mul]
   rw[coeff_eq_zero_of_natDegree_lt (hg.trans_le (le_of_not_gt hs)),mul_zero]
 · exact fun h=>(h (Finset.mem_antidiagonal.mpr rfl)).elim
/-- The normalized coefficients force a nonzero eliminant, of bounded degree. -/
theorem f2f(σ:E →+* E){A B:Polynomial E}{a b c d:E}{n:ℕ}
  (hn:n<p₁₈)(hA:A.natDegree≤n)(hB:B.natDegree≤n)
  (hi:∃i,A.coeff i=1∧B.coeff i=0)
  (hAn:A.coeff n=0)(hBn:B.coeff n=1)(amJ:a*d-b*c≠0):
  f2e σ A B a b c d≠0∧(f2e σ A B a b c d).natDegree≤(p₁₈+1)*n:=by
 have hdeg (u v:E):(C u*A-C v*B).natDegree≤n:=
  (natDegree_sub_le ..).trans
   (max_le ((natDegree_C_mul_le ..).trans hA) ((natDegree_C_mul_le ..).trans hB))
 constructor
 · intro he
   have hcoeff (j:ℕ) (hj:j<p₁₈):d*A.coeff j-c*B.coeff j=0:=by
    have eq:=congrArg (fun P:Polynomial E=>P.coeff (p₁₈*n+j)) he
    change (f2e σ A B a b c d).coeff (p₁₈*n+j)=(0:Polynomial E).coeff (p₁₈*n+j) at eq
    rw[f2e,coeff_add,f2g _ ((hdeg b a).trans_lt hn) hj,
     f2g _ ((hdeg d c).trans_lt hn) hj,coeff_map,coeff_map,hAn,hBn,
     map_zero,map_one,zero_mul,zero_add,one_mul,coeff_sub,coeff_C_mul,coeff_C_mul,coeff_zero] at eq
    exact eq
   obtain⟨i,hAi,hBi⟩:=hi
   have hi':i<p₁₈:=(le_natDegree_of_ne_zero (hAi.trans_ne one_ne_zero)).trans_lt (hA.trans_lt hn)
   have hd:d=0:=by simpa only[hAi,hBi,mul_one,mul_zero,sub_zero] using hcoeff i hi'
   have hc:c=0:=by simpa only[hAn,hBn,mul_zero,mul_one,zero_sub,neg_eq_zero] using hcoeff n hn
   exact amJ (by rw[hc,hd,mul_zero,mul_zero,sub_zero])
 · have hex (F:Polynomial E) (hF:F.natDegree≤n):
     (expand E p₁₈ (F.map σ)).natDegree≤p₁₈*n:=by
    rw[natDegree_expand,Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (natDegree_map_le.trans hF)
   rw[f2e,Nat.add_mul,Nat.one_mul]
   exact natDegree_add_le_of_degree_le
    (natDegree_mul_le_of_le (hex A hA) (hdeg b a))
    (natDegree_mul_le_of_le (hex B hB) (hdeg d c))
theorem f2h(σ:E →+* E)(A B:Polynomial E)(a b c d Z:E):
  (f2e σ A B a b c d).eval Z =
   (A.map σ).eval (Z^p₁₈)*(b*A.eval Z-a*B.eval Z) +
   (B.map σ).eval (Z^p₁₈)*(d*A.eval Z-c*B.eval Z):=by
 simp only[f2e,eval_add,eval_mul,expand_eval,eval_sub,eval_C]
end aaa.Plane
end
