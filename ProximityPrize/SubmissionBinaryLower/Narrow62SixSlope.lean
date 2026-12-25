import ProximityPrize.SubmissionBinaryLower.Narrow62Eight
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 7000
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.Narrow62
open Polynomial B6444Field
open scoped BigOperators Classical
variable {F : Type} [Field F] [CharP F 2]
noncomputable section

private def obstruction16 {K : Type} [Field K] (h w₀ w₁ w₂ w₃ w₄ w₅ : K) :=
 ((((w₀^2+h^2*w₁)^2+h^6*w₂)^2+h^14*w₃)^2+h^30*w₄)^2+h^62*w₅

private def at16 (i:ℕ) :=
 cob62^2 * atIndex coW62 i + cob62*(cog62+cob62*coh62)*atIndex coV62 i

private theorem bad16Num :
 obstruction16 cog62 (at16 0) (at16 1) (at16 2) (at16 3) (at16 4) (at16 5) ≠ 0 := by decide +kernel

private theorem vanish16 (h x₀ x₁ x₂ x₃ x₄ : F) :
 obstruction16 h (h*x₀) (x₀^2+h*x₁) (x₁^2+h*x₂) (x₂^2+h*x₃) (x₃^2+h*x₄) (x₄^2)=0 := by
 unfold obstruction16
 have h1 : (h*x₀)^2+h^2*(x₀^2+h*x₁)=h^3*x₁ := by
  rw [mul_pow,mul_add,←add_assoc,CharTwo.add_self_eq_zero];ring
 have h2 : (h^3*x₁)^2+h^6*(x₁^2+h*x₂)=h^7*x₂ := by
  rw [mul_pow,←pow_mul,show 3*2=6 by decide,mul_add,←add_assoc,CharTwo.add_self_eq_zero];ring
 have h3 : (h^7*x₂)^2+h^14*(x₂^2+h*x₃)=h^15*x₃ := by
  rw [mul_pow,←pow_mul,show 7*2=14 by decide,mul_add,←add_assoc,CharTwo.add_self_eq_zero];ring
 have h4 : (h^15*x₃)^2+h^30*(x₃^2+h*x₄)=h^31*x₄ := by
  rw [mul_pow,←pow_mul,show 15*2=30 by decide,mul_add,←add_assoc,CharTwo.add_self_eq_zero];ring
 rw [h1,h2,h3,h4,mul_pow,←pow_mul,show 31*2=62 by decide,CharTwo.add_self_eq_zero]

private theorem obstruct16 (η : BF64 →+* F) (A : F[X]) (da : A.natDegree≤16)
    {H:F[X]} (eq:C (η cob62)*H=C (η cog62)) :
 0 < (linear η coW62-(H-C (η coh62))*linear η coV62+A^2-H*A).natDegree := by
 by_contra! lo
 let auxA:=C (η cob62)*A
 have dz:auxA.natDegree≤16:=(natDegree_C_mul_le _ _).trans da
 have k:=natDegree_mul_le (p:=(C (η cob62))^2)
   (q:=linear η coW62-(H-C (η coh62))*linear η coV62+A^2-H*A)
 rw[natDegree_pow,natDegree_C] at k
 have v:(C (η cob62))^2*(linear η coW62-(H-C (η coh62))*linear η coV62+A^2-H*A)=
    C (η (cob62^2))*linear η coW62+C (η (cob62*(cog62+cob62*coh62)))*linear η coV62+auxA^2+C (η cog62)*auxA := by
   simp only[auxA,sub_eq_add_neg,CharTwo.neg_eq,map_pow,map_mul,map_add]
   rw[←eq]
   ring
 rw[v] at k
 have step (n : ℕ) : η (at16 n) = (auxA^2).coeff (2^n) + η cog62*auxA.coeff (2^n) := by
  have hi := coeff_eq_zero_of_natDegree_lt (n:=2^n) (k.trans_lt (by have := (show 0 < (2:ℕ)^n by positivity);omega))
  rw [coeff_add,coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,coeff_C_mul,coeff_linear,coeff_linear] at hi
  rw [at16,map_add,map_mul,map_mul]
  rw[add_assoc] at hi
  exact (eq_neg_of_add_eq_zero_left hi).trans (CharTwo.neg_eq _)
 have no := (map_ne_zero η).mpr bad16Num
 simp only [obstruction16,map_add,map_mul,map_pow,step,coeffSquare62] at no
 apply no
 norm_num [coeff_eq_zero_of_natDegree_lt (dz.trans_lt (show 16<32 by decide))]
 exact vanish16 _ _ _ _ _ _

theorem degree16 (η : BF64 →+* F) {e p:F[X]} (he : 0<e.natDegree)
    (dp : p.natDegree ≤ e.natDegree+16) {H:F[X]} (eq:C (η cob62)*H=C (η cog62)) :
 2*e.natDegree < (e^2*linear η coW62+p^2-C (η coh62)*p*e-(H-C (η coh62))*(e*linear η coV62+p)*e).natDegree := by
 obtain ⟨A,B,bl,ef⟩ := decompose62 e p he
 have en : e≠0 := by intro z;rw [z,natDegree_zero] at he;omega
 have da := quotBound62 A B e p _ en dp bl.le ef
 have o := obstruct16 η A da eq
 have nz : linear η coW62-(H-C (η coh62))*linear η coV62+A^2-H*A ≠0 := by
  intro z;rw [z,natDegree_zero] at o;omega
 have h := natDegree_mul (pow_ne_zero 2 en) nz
 rw [natDegree_pow] at h
 have b0:η cob62≠0:=(map_ne_zero η).mpr (by decide +kernel)
 have d:=congrArg natDegree eq
 rw[natDegree_C_mul b0,natDegree_C] at d
 have t : (B^2-H*B*e).natDegree≤2*e.natDegree := by
   apply (natDegree_sub_le _ _).trans
   rw [natDegree_pow]
   exact max_le (by omega) (natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega)))
 have eq' : e^2*linear η coW62+p^2-C (η coh62)*p*e-(H-C (η coh62))*(e*linear η coV62+p)*e=
   e^2*(linear η coW62-(H-C (η coh62))*linear η coV62+A^2-H*A)+(B^2-H*B*e) := by
  rw [← ef,add_pow_char _ _ 2];ring
 rw [eq',natDegree_add_eq_left_of_natDegree_lt (by omega)]
 omega

end
end ProximityPrize.SubmissionBinaryLower.B6444Jet.Narrow62

