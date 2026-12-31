import ProximityPrize.SubmissionLower.QuadMoveSlope
import ProximityPrize.SubmissionLower.QuadPoleProcess
import Mathlib.RingTheory.Derivation.MapCoeffs
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Tactic.Ring
import ProximityPrize.SubmissionLower.QuadSingle
import ProximityPrize.SubmissionLower.Arc010
import ProximityPrize.SubmissionLower.PlaneImage
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import ProximityPrize.SubmissionLower.QuadPoleSolve
import ProximityPrize.SubmissionLower.QuadVerticalFront
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace Aster71.Plane.QuadTaylor.FormalFlow
open Polynomial Rank
section
variable{k K E:Type} [Field k][Field K][Field E][Algebra K E]
local notation "ι" => algebraMap K E
set_option maxHeartbeats 2200000
set_option maxRecDepth 9100
def jetCoeffDer(d:Derivation ℤ E E):Derivation ℤ (Polynomial E) (Polynomial E):=
 PolynomialModule.equivPolynomialSelf.compDer d.mapCoeffs

theorem jetCoeffDer_coeff(d:Derivation ℤ E E)(P:Polynomial E)(i:ℕ):
  (jetCoeffDer d P).coeff i=d (P.coeff i):=rfl

theorem jetCoeffDer_C(d:Derivation ℤ E E)(a:E):
  jetCoeffDer d (Polynomial.C a)=Polynomial.C (d a):=by
 ext i;rw[jetCoeffDer_coeff,Polynomial.coeff_C,Polynomial.coeff_C];split<;>simp

private theorem coeff_X_zero(d:Derivation ℤ E E):jetCoeffDer d Polynomial.X=0:=by
 ext j
 rw[jetCoeffDer_coeff,Polynomial.coeff_X,Polynomial.coeff_zero]
 split<;>simp

theorem shift_der(c:k →+* K)(ξ y γ:K)(s:E)(d:Derivation ℤ E E)
  (hs:d s=0)(hc:∀a:k,d (ι (c a))=0)(P:Form k):
  let ω:=move c ξ y γ s
  jetCoeffDer d (ω P)=C (d (ι ξ))*ω (MvPolynomial.pderiv 0 P) +
   C (d (ι y))*ω (MvPolynomial.pderiv 1 P)+C (d (ι γ))* (ω P).derivative:=by
 let ω:=move c ξ y γ s
 induction P using MvPolynomial.induction_on with
 | C r=>simp[move,jetCoeffDer_C,hc]
 | add p q hp hq=>
  dsimp only at hp hq ⊢
  simp only[map_add,hp,hq]
  ring
 | mul_X p i hp=>
  have hx:jetCoeffDer d (ω (MvPolynomial.X i)) =
    C (d (ι ξ))*ω (MvPolynomial.pderiv 0 (MvPolynomial.X i)) +
    C (d (ι y))*ω (MvPolynomial.pderiv 1 (MvPolynomial.X i)) +
    C (d (ι γ))*(ω (MvPolynomial.X i)).derivative:=by
   fin_cases i<;>simp[ω,move,jetCoeffDer_C,MvPolynomial.pderiv_X,Pi.single_apply,hs,coeff_X_zero]
  dsimp only at hp ⊢
  dsimp only[ω] at hx
  simp only[MvPolynomial.pderiv_mul,map_mul,Derivation.leibniz,smul_eq_mul,
   hp,hx,derivative_mul,map_add]
  ring


theorem shift_side(c:k →+* K)(ξ y γ:K)(s:E)
  (dx dy:Derivation ℤ E E)
  (hx:dx s=0)(hy:dy s=0)
  (h₁:∀a:k,dx (ι (c a))=0)(h₂:∀a:k,dy (ι (c a))=0)
  (h₃:dx (ι ξ)=1)(h₄:dy (ι ξ)=0)(h₅:dx (ι y)=0)(h₆:dy (ι y)=1)(P:Form k):
  let ω:=move c ξ y γ s
  let u:=Polynomial.X+C (ι γ)
  let r:=C (dx (ι γ))+u*C (dy (ι γ))
  ω (side P)=jetCoeffDer dx (ω P)+u*jetCoeffDer dy (ω P)-r*(ω P).derivative:=by
 let ω:=move c ξ y γ s
 have hω:ω (MvPolynomial.X 2)=Polynomial.X+C (ι γ):=by simp[ω,move]
 have hf:=shift_der c ξ y γ s dx hx h₁ P
 have hg:=shift_der c ξ y γ s dy hy h₂ P
 dsimp only at hf hg ⊢
 rw[hf,hg,h₃,h₄,h₅,h₆,side,map_add,map_mul,show move c ξ y γ s _=_ from hω,map_zero,map_one]
 ring

def formalG(dx dy:Derivation ℤ E E)(r:E)(U f g:Polynomial E):=
 Polynomial.X^2*(jetCoeffDer dx U+(Polynomial.X+C r)*jetCoeffDer dy U) +
 (C (dx r)+(Polynomial.X+C r)*C (dy r))*Polynomial.X*(U-Polynomial.X*U.derivative)+Polynomial.X*U*U.derivative +
 f*Polynomial.X*U+g*Polynomial.X^2

theorem shift_formalG(c:k →+* K)(ξ y γ:K)(s:E)
  (dx dy:Derivation ℤ E E)
  (hx:dx s=0)(hy:dy s=0)
  (h₁:∀a:k,dx (ι (c a))=0)(h₂:∀a:k,dy (ι (c a))=0)
  (h₃:dx (ι ξ)=1)(h₄:dy (ι ξ)=0)(h₅:dx (ι y)=0)(h₆:dy (ι y)=1)
  {P Q:Form k}{α:E}{U:Polynomial E}(ha:α≠0)
  (hP:move c ξ y γ s P=C α*U)(hQ:move c ξ y γ s Q=C α*Polynomial.X)
  (f g:Polynomial E):
  let ω:=move c ξ y γ s
  poleG α 1 U (ω (side P)) (ω (side Q)) f g=formalG dx dy (ι γ) U f g:=by
 have hd:=shift_side c ξ y γ s dx dy hx hy h₁ h₂ h₃ h₄ h₅ h₆
 have h (D:Form k):=hd D
 dsimp only at h ⊢
 rw[poleG,h P,h Q,hP,hQ,formalG]
 simp only[Derivation.leibniz,smul_eq_mul,coeff_X_zero,derivative_C_mul,derivative_X]
 have hi:C α⁻¹*C α=(1:Polynomial E):=by rw[←map_mul,inv_mul_cancel₀ ha,map_one]
 linear_combination (Polynomial.X^2*(jetCoeffDer dx U+(Polynomial.X+C (ι γ))*jetCoeffDer dy U) +
  (C (dx (ι γ))+(Polynomial.X+C (ι γ))*C (dy (ι γ)))*Polynomial.X*(U-Polynomial.X*U.derivative))*hi

end
section
variable{E:Type} [Field E]
set_option maxHeartbeats 3900000
set_option maxRecDepth 16000
private theorem formal_one(dx dy:Derivation ℤ E E)(r:E)(U f g:Polynomial E):
  (formalG dx dy r U f g).coeff 1 =
   U.coeff 0*(dx r+r*dy r+U.coeff 1+f.coeff 0):=by
 simp[formalG,coeff_sub,coeff_X_pow_mul',coeff_mul_X_pow',coeff_X,coeff_mul,
  Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
  Finset.sum_range_succ,Polynomial.coeff_X_pow,coeff_derivative,coeff_C]
 ring

private theorem formal_four(dx dy:Derivation ℤ E E)(r:E)(U f g:Polynomial E)
  (hd:U.natDegree≤3)(hf:f.natDegree≤2):
  (formalG dx dy r U f g).coeff 4 =
   (-2*(dx r+r*dy r)+4*U.coeff 1+f.coeff 0)*U.coeff 3 +
   (dx (U.coeff 2)+r*dy (U.coeff 2)+dy (U.coeff 1)-U.coeff 2*dy r +
    2*U.coeff 2^2+f.coeff 1*U.coeff 2+f.coeff 2*U.coeff 1+g.coeff 2):=by
 have h4:=coeff_eq_zero_of_natDegree_lt (show U.natDegree<4 by omega)
 have h3:=coeff_eq_zero_of_natDegree_lt (show f.natDegree<3 by omega)
 simp[formalG,coeff_sub,coeff_X_pow_mul',coeff_mul_X_pow',coeff_X,coeff_mul,
  Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,jetCoeffDer_coeff,
  Finset.sum_range_succ,Polynomial.coeff_X_pow,coeff_derivative,coeff_C,h4,h3]
 ring


theorem formal_residue(dx dy:Derivation ℤ E E)(r:E)(U f g:Polynomial E)
  (hd:U.natDegree≤3)(hf:f.natDegree≤2)(hU:U.coeff 0≠0)
  (h₁:(formalG dx dy r U f g).coeff 1=0):
  (formalG dx dy r U f g).coeff 4-3*(2*U.coeff 1+f.coeff 0)*U.coeff 3 =
   dx (U.coeff 2)+r*dy (U.coeff 2)+dy (U.coeff 1)-U.coeff 2*dy r +
    2*U.coeff 2^2+f.coeff 1*U.coeff 2+f.coeff 2*U.coeff 1+g.coeff 2:=by
 rw[formal_one] at h₁
 have h:=(mul_eq_zero.mp h₁).resolve_left hU
 rw[formal_four dx dy r U f g hd hf]
 linear_combination -2*U.coeff 3*h
end
end Aster71.Plane.QuadTaylor.FormalFlow
end
noncomputable section
namespace Aster71.Plane.Quad.Singularity
open Polynomial
variable{K:Type} [Field K]
local notation "E" => RatFunc K
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
private theorem preserve_poly(R:ValuationSubring E)
  (hv:∀c:K,algebraMap K E c∈R)
  (δ:Derivation ℤ E E)
  (hc:∀c:K, ∃d:K,δ (algebraMap K E c)=algebraMap K E d)
  {x:E}(hx:x∈R)(hs:δ x=0)(p:K[X]):
  aeval x p∈R∧δ (aeval x p)∈R:=by
 induction p using Polynomial.induction_on with
 | C c=>
  obtain⟨d,hd⟩:=hc c
  rw[aeval_C,hd]
  exact⟨hv _,hv _⟩
 | add p q hp hq=>
  rw[map_add,map_add]
  exact⟨add_mem hp.1 hq.1,add_mem hp.2 hq.2⟩
 | monomial n a ih=>
  rw[pow_succ,←mul_assoc,map_mul,aeval_X,δ.leibniz,hs,smul_zero,zero_add,smul_eq_mul]
  exact⟨mul_mem ih.1 hx,mul_mem hx ih.2⟩

private theorem preserve_adjoin(R:ValuationSubring E)
  (hv:∀c:K,algebraMap K E c∈R)
  (δ:Derivation ℤ E E)
  (hc:∀c:K, ∃d:K,δ (algebraMap K E c)=algebraMap K E d)
  {x:E}(hx:x∈R)(hs:δ x=0){z:E}
  (hz:z∈IntermediateField.adjoin K {x})(h:z∈R):δ z∈R:=by
 classical
 obtain⟨p,q,hpq⟩:=(IntermediateField.mem_adjoin_simple_iff K z).mp hz
 by_cases hq:aeval x q=0
 · rw[hpq,hq,div_zero,map_zero]
   exact R.zero_mem
 have hp:=(eq_div_iff hq).mp hpq
 let d:=EuclideanDomain.gcd p q
 obtain⟨P,hP⟩:d∣p:=EuclideanDomain.gcd_dvd_left p q
 obtain⟨Q,hQ⟩:d∣q:=EuclideanDomain.gcd_dvd_right p q
 rw[hQ,map_mul] at hq
 have hd:=left_ne_zero_of_mul hq
 have hzq:z*aeval x Q=aeval x P:=by
  apply mul_left_cancel₀ hd
  rw[mul_left_comm,←map_mul,←map_mul,←hP,←hQ,hp]
 let A:=EuclideanDomain.gcdA p q
 let B:=EuclideanDomain.gcdB p q
 have hu:aeval x Q*(z*aeval x A+aeval x B)=1:=by
  have he:d=p*A+q*B:=EuclideanDomain.gcd_eq_gcd_ab p q
  have ht:=congrArg (aeval x) he
  rw[map_add,map_mul,map_mul,←hp,hQ,map_mul] at ht
  apply mul_left_cancel₀ hd
  rw[mul_one]
  conv_rhs=>rw[ht]
  ring
 have ev:=preserve_poly R hv δ hc hx hs
 have huR:=add_mem (mul_mem h (ev A).1) (ev B).1
 have hdR:aeval x Q*δ z∈R:=by
  have hδ:=congrArg δ hzq
  rw[δ.leibniz,smul_eq_mul,smul_eq_mul] at hδ
  rw[eq_sub_of_add_eq' hδ]
  exact sub_mem (ev P).2 (mul_mem h (ev Q).2)
 have hprod:=mul_mem hdR huR
 rwa[mul_right_comm,hu,one_mul] at hprod

theorem preserve(R:ValuationSubring (RatFunc K))
  (hv:∀c:K,R.valuation (algebraMap K (RatFunc K) c)≤1)
  (δ:Derivation ℤ (RatFunc K) (RatFunc K))(hs:δ RatFunc.X=0)
  (hc:∀c:K, ∃d:K,δ (algebraMap K (RatFunc K) c)=algebraMap K (RatFunc K) d)
  (C:RatFunc K)(h:R.valuation C≤1):R.valuation (δ C)≤1:=by
 simp only[R.valuation_le_one_iff] at hv h ⊢
 rcases R.mem_or_inv_mem RatFunc.X with hx|hx
 · exact preserve_adjoin R hv δ hc hx hs (by rw[RatFunc.adjoin_X];trivial) h
 · refine preserve_adjoin R hv δ hc hx (by rw[δ.leibniz_inv,hs,smul_zero]) ?_ h
   have ht:IntermediateField.adjoin K {(RatFunc.X:RatFunc K)⁻¹}= ⊤ := by
    apply top_unique
    rw[←RatFunc.adjoin_X,IntermediateField.adjoin_le_iff]
    apply Set.singleton_subset_iff.mpr
    have hh:=(IntermediateField.adjoin K {(RatFunc.X:RatFunc K)⁻¹}).inv_mem (IntermediateField.mem_adjoin_simple_self K _)
    simpa using hh
   rw[ht]
   trivial

end Aster71.Plane.Quad.Singularity
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.FormalFlow
set_option backward.isDefEq.respectTransparency false
open Polynomial Rank
variable{k K E:Type} [Field k][Field K][Field E][Algebra K E]
local notation "ι" => algebraMap K E
open Aster71.Plane.Quad.Singularity
set_option maxHeartbeats 470000
set_option maxRecDepth 16000
theorem balance_four_generic(s:E)(c:k →+* K)(ξ y γ:K)
  (dx dy:Derivation ℤ E E)
  (hx:dx s=0)(hy:dy s=0)
  (hder:∀(R:ValuationSubring E),(∀a:K,R.valuation (ι a)≤1)→ ∀δ:Derivation ℤ E E,δ s=0→(∀c:K, ∃d:K,δ (ι c)=ι d)→ ∀P:E,R.valuation P≤1→R.valuation (δ P)≤1)
  (hcx:∀a:K, ∃d:K,dx (ι a)=ι d)
  (hcy:∀a:K, ∃d:K,dy (ι a)=ι d)
  (h₁:∀a:k,dx (ι (c a))=0)(h₂:∀a:k,dy (ι (c a))=0)
  (h₃:dx (ι ξ)=1)(h₄:dy (ι ξ)=0)(h₅:dx (ι y)=0)(h₆:dy (ι y)=1)
  {P Q:Form k}{α:E}{U:Polynomial E}{f g:Polynomial K}
  (ha:α≠0)(hd:U.natDegree≤3)(hf:f.natDegree≤2)
  (hU:U.coeff 0≠0)(hB:∃B:K,U.coeff 1=ι B)
  (hP:move c ξ y γ s P=C α*U)
  (hQ:move c ξ y γ s Q=C α*Polynomial.X):
  let ω:=move c ξ y γ (s:E)
  let G:=poleG α 1 U (ω (side P)) (ω (side Q)) (f.map ι) (g.map ι)
  G.coeff 1=0 →
  ∀R:ValuationSubring E,(∀a:K,R.valuation (ι a)≤1) →
   R.valuation (U.coeff 2)≤1 →
   R.valuation (G.coeff 4-3*(2*U.coeff 1+ι (f.coeff 0))*U.coeff 3)≤1:=by
 intro ω G hG R hv hc
 have hdv:=shift_formalG (E:=E) c ξ y γ s dx dy hx hy h₁ h₂ h₃ h₄ h₅ h₆ ha hP hQ (f.map ι) (g.map ι)
 change G=_ at hdv
 rw[hdv] at hG ⊢
 have hmf:(f.map ι).natDegree≤2:=natDegree_map_le.trans hf
 have he:=formal_residue dx dy (ι γ) U (f.map ι) (g.map ι) hd hmf hU hG
 simp only[coeff_map] at he
 rw[he]
 have hc₀:=hder R hv dx hx hcx (U.coeff 2) hc
 have hc₁:=hder R hv dy hy hcy (U.coeff 2) hc
 obtain⟨b,hb⟩:=hB
 obtain⟨b',hb'⟩:=hcy b
 obtain⟨r',hr'⟩:=hcy γ
 rw[hb,hb',hr']
 simp only[R.valuation_le_one_iff] at hv hc hc₀ hc₁ ⊢
 have ht:(2:E)∈R:=by simpa using add_mem R.one_mem R.one_mem
 exact add_mem (add_mem (add_mem (add_mem
  (sub_mem (add_mem (add_mem hc₀ (mul_mem (hv _) hc₁)) (hv _)) (mul_mem hc (hv _)))
  (mul_mem ht (pow_mem hc 2))) (mul_mem (hv _) hc)) (mul_mem (hv _) (hv _))) (hv _)

theorem balance_four_inst[z:Algebra ℤ E](s:E)(c:k →+* K)(ξ y γ:K)
  (dx dy:Derivation ℤ E E)
  (hx:dx s=0)(hy:dy s=0)
  (hder:∀(R:ValuationSubring E),(∀a:K,R.valuation (ι a)≤1)→ ∀δ:Derivation ℤ E E,δ s=0→(∀c:K, ∃d:K,δ (ι c)=ι d)→ ∀P:E,R.valuation P≤1→R.valuation (δ P)≤1)
  (hcx:∀a:K, ∃d:K,dx (ι a)=ι d)
  (hcy:∀a:K, ∃d:K,dy (ι a)=ι d)
  (h₁:∀a:k,dx (ι (c a))=0)(h₂:∀a:k,dy (ι (c a))=0)
  (h₃:dx (ι ξ)=1)(h₄:dy (ι ξ)=0)(h₅:dx (ι y)=0)(h₆:dy (ι y)=1)
  {P Q:Form k}{α:E}{U:Polynomial E}{f g:Polynomial K}
  (ha:α≠0)(hd:U.natDegree≤3)(hf:f.natDegree≤2)
  (hU:U.coeff 0≠0)(hB:∃B:K,U.coeff 1=ι B)
  (hP:move c ξ y γ s P=C α*U)
  (hQ:move c ξ y γ s Q=C α*Polynomial.X):
  let ω:=move c ξ y γ (s:E)
  let G:=poleG α 1 U (ω (side P)) (ω (side Q)) (f.map ι) (g.map ι)
  G.coeff 1=0 →
  ∀R:ValuationSubring E,(∀a:K,R.valuation (ι a)≤1) →
   R.valuation (U.coeff 2)≤1 →
   R.valuation (G.coeff 4-3*(2*U.coeff 1+ι (f.coeff 0))*U.coeff 3)≤1:=by
 have hz:z=Ring.toIntAlgebra E:=Subsingleton.elim _ _
 subst z
 exact balance_four_generic (g:=g) s c ξ y γ dx dy hx hy hder hcx hcy h₁ h₂ h₃ h₄ h₅ h₆ ha hd hf hU hB hP hQ

theorem balance_four(c:k →+* K)(ξ y γ:K)
  (dx dy:Derivation ℤ (RatFunc K) (RatFunc K))
  (hx:dx RatFunc.X=0)(hy:dy RatFunc.X=0)
  (hcx:∀a:K, ∃d:K,dx ((algebraMap K (RatFunc K)) a)=(algebraMap K (RatFunc K)) d)
  (hcy:∀a:K, ∃d:K,dy ((algebraMap K (RatFunc K)) a)=(algebraMap K (RatFunc K)) d)
  (h₁:∀a:k,dx ((algebraMap K (RatFunc K)) (c a))=0)(h₂:∀a:k,dy ((algebraMap K (RatFunc K)) (c a))=0)
  (h₃:dx ((algebraMap K (RatFunc K)) ξ)=1)(h₄:dy ((algebraMap K (RatFunc K)) ξ)=0)(h₅:dx ((algebraMap K (RatFunc K)) y)=0)(h₆:dy ((algebraMap K (RatFunc K)) y)=1)
  {P Q:Form k}{α:RatFunc K}{U:Polynomial (RatFunc K)}{f g:Polynomial K}
  (ha:α≠0)(hd:U.natDegree≤3)(hf:f.natDegree≤2)
  (hU:U.coeff 0≠0)(hB:∃B:K,U.coeff 1=(algebraMap K (RatFunc K)) B)
  (hP:move c ξ y γ RatFunc.X P=C α*U)
  (hQ:move c ξ y γ RatFunc.X Q=C α*Polynomial.X):
  let ω:=move c ξ y γ (RatFunc.X:RatFunc K)
  let G:=poleG α 1 U (ω (side P)) (ω (side Q)) (f.map (algebraMap K (RatFunc K))) (g.map (algebraMap K (RatFunc K)))
  G.coeff 1=0 →
  ∀R:ValuationSubring (RatFunc K),(∀a:K,R.valuation ((algebraMap K (RatFunc K)) a)≤1) →
   R.valuation (U.coeff 2)≤1 →
   R.valuation (G.coeff 4-3*(2*U.coeff 1+(algebraMap K (RatFunc K)) (f.coeff 0))*U.coeff 3)≤1:=by
 exact balance_four_inst (E:=RatFunc K) (P:=P) (Q:=Q) (g:=g) RatFunc.X c ξ y γ dx dy hx hy
  (preserve (K:=K)) hcx hcy h₁ h₂ h₃ h₄ h₅ h₆ ha hd hf hU hB hP hQ

end Aster71.Plane.QuadTaylor.FormalFlow
end
noncomputable section
namespace Aster71.Plane.Quad.Singularity
section
open Polynomial
variable{K E:Type} [Field K][Field E][Algebra K E]
local notation "ι" => algebraMap K E
local notation "px" => Polynomial.X
set_option maxHeartbeats 1250000
set_option maxRecDepth 4096
namespace Roof
variable{N T:Polynomial E}{r s a b:Polynomial K}

theorem initial_balance[CharP E 2130706433]
  (hT:T≠0)(hN:¬∀i,IsAlgebraic K (N.coeff i))
  (hN₁:N.coeff 1=0)(hd:N.natDegree≤3)
  (he:T*(px^4*T-N^2-r.map ι*px*N-s.map ι*px^2)=a.map ι*N+b.map ι*px)
  (hD:∀R:ValuationSubring E,(∀c:K,R.valuation (ι c)≤1) →
   R.valuation (N.coeff 2)≤1 →
   R.valuation (T.coeff 0-3*ι (r.coeff 0)*N.coeff 3)≤1):
  r.coeff 0=0:=by
 by_contra hn
 obtain⟨R,hv,ht⟩:=pole hT hN he
 let v:=R.valuation
 let L:=px^4*T-N^2-r.map ι*px*N-s.map ι*px^2
 obtain⟨hn₁,hL,hLN⟩:=weighted_low v hv he ht
 have hs (i):L.coeff i∈R:=
  (R.valuation_le_one_iff _).mp ((coeff_le v L i).trans hL.le)
 have hk (x:K):ι x∈R:=(R.valuation_le_one_iff _).mp (hv x)
 have hinv:(ι (r.coeff 0))⁻¹∈R:=by rw[←map_inv₀];exact hk _

 have hh:ι (r.coeff 0)≠0:=(map_ne_zero ι).mpr hn
 have strip {x:E} (h:ι (r.coeff 0)*x∈R):x∈R:=by
  simpa[←mul_assoc,hh] using mul_mem hinv h
 have hN₄:=coeff_eq_zero_of_natDegree_lt (p:=N) (n:=4) (by omega)
 have h₁:L.coeff 1= -(ι (r.coeff 0)*N.coeff 0):=by
  simp[L,sq,coeff_X_pow_mul',coeff_mul_X_pow',coeff_X,coeff_mul,
   Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_range_succ,hN₁]
 have h₃:L.coeff 3= -(2*N.coeff 0*N.coeff 3+ι (r.coeff 0)*N.coeff 2+
   ι (r.coeff 2)*N.coeff 0+ι (s.coeff 1)):=by
  simp[L,sq,coeff_X_pow_mul',coeff_mul_X_pow',coeff_X,coeff_mul,
   Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_range_succ,hN₁]
  ring
 have h₄:L.coeff 4=T.coeff 0-(N.coeff 2)^2-
   (ι (r.coeff 0)*N.coeff 3+ι (r.coeff 1)*N.coeff 2+ι (r.coeff 3)*N.coeff 0)-
   ι (s.coeff 2):=by
  simp[L,sq,coeff_X_pow_mul',coeff_mul_X_pow',coeff_X,coeff_mul,
   Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_range_succ,hN₁,hN₄]

 have hA:N.coeff 0∈R:=by
  have h:=hs 1
  rw[h₁,neg_mem_iff] at h
  exact strip h
 have hAD:N.coeff 0*N.coeff 3∈R:=by
  have hh':=(mul_le_mul (coeff_le v L 1) (coeff_le v N 3) zero_le zero_le).trans hLN
  rw[h₁,v.map_neg,←map_mul,mul_assoc] at hh'
  exact strip ((R.valuation_le_one_iff _).mp hh')
 have hC:N.coeff 2∈R:=by
  apply strip
  rw[show ι (r.coeff 0)*N.coeff 2= -L.coeff 3-2*(N.coeff 0*N.coeff 3)-
   ι (r.coeff 2)*N.coeff 0-ι (s.coeff 1) by rw[h₃];ring]
  exact sub_mem (sub_mem (sub_mem (neg_mem (hs 3)) (by simpa[two_mul] using add_mem hAD hAD)) (mul_mem (hk _) hA)) (hk _)
 have hD':=(R.valuation_le_one_iff _).mp
  (hD R hv ((R.valuation_le_one_iff _).mpr hC))
 have hM:T.coeff 0-ι (r.coeff 0)*N.coeff 3∈R:=by
  rw[show T.coeff 0-ι (r.coeff 0)*N.coeff 3=L.coeff 4+(N.coeff 2)^2+
   ι (r.coeff 1)*N.coeff 2+ι (r.coeff 3)*N.coeff 0+ι (s.coeff 2) by rw[h₄];ring]
  exact add_mem (add_mem (add_mem (add_mem (hs 4) (pow_mem hC 2))
   (mul_mem (hk _) hC)) (mul_mem (hk _) hA)) (hk _)
 have hV:N.coeff 3∈R:=by
  have h₂:(2:E)≠0:=by
   intro h
   have hh':((2:ℕ):E)=0:=by simpa using h
   have:=Nat.le_of_dvd (by decide:0<2) ((CharP.cast_eq_zero_iff E 2130706433 2).mp hh')
   omega
  have ht:(2:E)⁻¹∈R:=by simpa only[map_inv₀,map_ofNat] using hk (2⁻¹)
  have h:=sub_mem hM hD'
  rw[show(T.coeff 0-ι (r.coeff 0)*N.coeff 3)-(T.coeff 0-3*ι (r.coeff 0)*N.coeff 3) =
   2*(ι (r.coeff 0)*N.coeff 3) by ring] at h
  apply strip
  simpa[←mul_assoc,h₂] using mul_mem ht h
 apply hn₁.not_ge
 apply upper
 intro i
 apply(R.valuation_le_one_iff _).mpr
 rcases (by omega:i=0∨i=1∨i=2∨i=3∨N.natDegree< i) with
  rfl|rfl|rfl|rfl|h
 · exact hA
 · simp[hN₁]
 · exact hC
 · exact hV
 · simp[coeff_eq_zero_of_natDegree_lt h]

end Roof

theorem single_balance[Infinite K][CharP E 2130706433]{U G:Polynomial E}{u w a b:Polynomial K} 
  (hu:U.coeff 0≠0)
  (hg:G≠0)(hg₀:G.coeff 0=0)(hB:G.coeff 1=0→ ∃B:K,U.coeff 1=ι B)
  (htr:¬ ∀i,IsAlgebraic K (U.coeff i))
  (hR:(G-px*U*U.derivative).natDegree≤ max (1+2+U.natDegree) (2*1+4))
  (hu':u.natDegree≤2)(hw:w.natDegree≤4)(ha:a.natDegree≤5)
  (hb:b.natDegree≤7)(hU30:U.natDegree≤30)
  (he:G*(G-C (1:E)*U^2-u.map ι*px^1*U-w.map ι*px^(2*1)) =
   px^(3*1+1)*(a.map ι*U+b.map ι*px^1))
  (hD:∀R:ValuationSubring E,(∀c:K,R.valuation (ι c)≤1) →
   R.valuation (U.coeff 2)≤1 →
   R.valuation (G.coeff 4-3*(2*U.coeff 1+ι (u.coeff 0))*U.coeff 3)≤1):
  2*U.coeff 1+ι (u.coeff 0)=0:=by
 have hU:U.natDegree≤3:=symmetric_degree (m:=1) hu hg hR hu' hw ha hb hU30
  (by decide) (by simpa only[Nat.cast_one] using he)
 change G*(G-C (1:E)*U^2-u.map ι*px^1*U-w.map ι*px^2) =
   px^4*(a.map ι*U+b.map ι*px^1) at he
 simp only[pow_one,C_1,one_mul] at he
 let L:=G-U^2-u.map ι*px*U-w.map ι*px^2
 have hv:¬px∣L:=by
  rw[X_dvd_iff]
  simp[L,c₀,sq,hg₀,hu]
 have hdv:px^4∣G:=
  prime_X.pow_dvd_of_dvd_mul_right _ hv ⟨_,he⟩
 have h₁:=X_pow_dvd_iff.mp hdv 1 (by decide)
 obtain⟨B,hB⟩:=hB h₁
 let N:=U-C (ι B)*px
 have hN₁:N.coeff 1=0:=by simp[N,hB]
 have hNd:N.natDegree≤3:=
  (natDegree_sub_le ..).trans (max_le hU ((natDegree_C_mul_le ..).trans (by simp)))
 have hN:¬∀i,IsAlgebraic K (N.coeff i):=by
  intro h
  apply htr
  intro i
  rw[show U=N+C (ι B)*px from (sub_add_cancel U _).symm,coeff_add,coeff_C_mul,coeff_X]
  split<;>simp[IsAlgebraic.add (h i) (isAlgebraic_algebraMap B),h i]
 obtain⟨T,hT⟩:=hdv
 have hn:T≠0:=by intro ht;simp[hT,ht] at hg
 have hh:T*L=a.map ι*U+b.map ι*px:=by
  apply mul_left_cancel₀ (pow_ne_zero 4 (X_ne_zero (R:=E)))
  rw[←mul_assoc,←hT]
  exact he
 have htwo:ι 2=2:=map_ofNat ι 2
 have ht:(u+2*C B).coeff 0=0:=by
  refine Roof.initial_balance (s:=w+u*C B+(C B)^2) (a:=a) (b:=b+a*C B)
   hn hN hN₁ hNd ?_ ?_
  · simp only[Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,
     Polynomial.map_ofNat,N,←hT]
    dsimp only[L] at hh
    linear_combination hh
  intro R hh' hc
  have hc':R.valuation (U.coeff 2)≤1:=by simpa[N,coeff_X] using hc
  have hz:=hD R hh' hc'
  have ht':G.coeff 4=T.coeff 0:=by rw[hT,coeff_X_pow_mul'];simp
  simpa[N,coeff_X,hB,add_comm,ht',htwo] using hz
 have he':=congrArg ι ht
 simp[htwo] at he'
 rw[hB]
 linear_combination he'
end
section
open MvPolynomial
variable{k K:Type} [Field k][Field K]
local notation "j" => algebraMap K (RatFunc K)
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000
private theorem extend_inj{R L:Type} [CommRing R][Field L](f:R →+* L)
  (hi:Function.Injective f)(hg:Fractions f)(D:Derivation ℤ R R):
  ∃d:Derivation ℤ L L, ∀a:R,d (f a)=f (D a):=by
 apply hg.extend
 intro u hu
 have h:u=0:=hi ((RingHom.mem_ker.mp hu).trans (map_zero f).symm)
 rw[h,map_zero]
 exact Ideal.zero_mem _

private theorem extend_raw{R L:Type} [CommRing R][Field L](f:R →+* L)
  (hi:Function.Injective f)(hg:Fractions f)(D:Derivation ℤ R R):
  ∃d:L →+ L,(∀u v,d (u*v)=u*d v+v*d u)∧ ∀a:R,d (f a)=f (D a):=by
 obtain⟨d,hd⟩:=extend_inj f hi hg D
 exact⟨d.toLinearMap.toAddMonoidHom,d.leibniz,hd⟩

private theorem rawDer{L:Type} [Field L] [h:Algebra ℤ L](f:L →+ L)
  (hf:∀u v,f (u*v)=u*f v+v*f u):
  ∃d:Derivation ℤ L L, ∀x:L,d x=f x:=by
 have he:h=Ring.toIntAlgebra L:=Subsingleton.elim _ _
 subst h
 exact⟨Derivation.mk' f.toIntLinearMap hf,fun _=>rfl⟩

private theorem rational(D:Derivation ℤ K K):
  ∃δ:Derivation ℤ (RatFunc K) (RatFunc K),δ RatFunc.X=0 ∧
   ∀c:K,δ (j c)=j (D c):=by
 let f:=algebraMap (Polynomial K) (RatFunc K)
 have hi:Function.Injective f:=IsFractionRing.injective _ _
 have hg:Fractions f:=by
  intro x
  obtain⟨a,b,hb,he⟩:=IsFractionRing.div_surjective (A:=Polynomial K) x
  have hv:f b≠0:=(map_ne_zero_iff f hi).mpr (nonZeroDivisors.ne_zero hb)
  exact⟨a,b,hv,(div_eq_iff hv).mp he⟩
 letI:Differential K:=⟨D⟩
 obtain⟨δ,hprod,hδ⟩:=extend_raw f hi hg Differential.mapCoeffs
 obtain⟨δ',hd'⟩:=rawDer δ hprod
 refine⟨δ',?_,fun c=> ?_⟩
 · rw[hd']
   have h:f (Differential.mapCoeffs (Polynomial.X:Polynomial K))=0:=by simp
   exact(hδ Polynomial.X).trans h
 · rw[hd']
   have h:f (Differential.mapCoeffs (Polynomial.C c))=f (Polynomial.C (D c)):=by
    rw[Differential.mapCoeffs_C]
    rfl
   exact(hδ (Polynomial.C c)).trans h

theorem partials(ι:k →+* K)(ξ y:K)
  (hi:Function.Injective (eval₂Hom ι ![ξ,y]:MvPolynomial (Fin 2) k →+* K))
  (hg:Dense.Fractional.Full ι ξ y):
  ∃dx dy:Derivation ℤ (RatFunc K) (RatFunc K),
   dx RatFunc.X=0∧dy RatFunc.X=0 ∧
   (∀c:K, ∃d:K,dx (j c)=j d)∧(∀c:K, ∃d:K,dy (j c)=j d) ∧
   (∀a:k,dx (j (ι a))=0)∧(∀a:k,dy (j (ι a))=0) ∧
   dx (j ξ)=1∧dy (j ξ)=0∧dx (j y)=0∧dy (j y)=1:=by
 let f:=eval₂Hom ι ![ξ,y]
 have hf:Fractions f:=by
  intro u
  obtain⟨a,b,hb,ha⟩:=hg u
  exact⟨a,b,hb,ha.symm⟩
 have get (i:Fin 2):∃D:Derivation ℤ K K, ∀p,D (f p)=f (pderiv i p):=
  extend_inj f hi hf ((pderiv i).restrictScalars ℤ)
 obtain⟨D,hD⟩:=get 0
 obtain⟨E,hE⟩:=get 1
 obtain⟨dx,hx,hx'⟩:=rational D
 obtain⟨dy,hy,hy'⟩:=rational E
 refine⟨dx,dy,hx,hy,fun c=>⟨_,hx' c⟩,fun c=>⟨_,hy' c⟩,?_,?_,?_,?_,?_,?_⟩
 · intro a
   rw[hx']
   simpa[f] using congrArg (j) (hD (C a))
 · intro a
   rw[hy']
   simpa[f] using congrArg (j) (hE (C a))
 · rw[hx']
   simpa[f] using congrArg (j) (hD (MvPolynomial.X 0))
 · rw[hy']
   simpa[f] using congrArg (j) (hE (MvPolynomial.X 0))
 · rw[hx']
   simpa[f] using congrArg (j) (hD (MvPolynomial.X 1))
 · rw[hy']
   simpa[f] using congrArg (j) (hE (MvPolynomial.X 1))

end
end Aster71.Plane.Quad.Singularity
end
set_option maxHeartbeats 1800000
set_option maxRecDepth 11000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane.QuadTaylor.FormalFlow
open MvPolynomial Rank
variable{k K E:Type} [Field k][Field K][Field E][Algebra K E]
variable{P Q R B:Form k}
private theorem clear_balance(φ:Form k →+* E)
  (hi:∀A:Form k,degreeOf 2 A=0→φ A=0→ A=0)
  (hR:φ R=0)(hr:degreeOf 2 R=1)(hb:degreeOf 2 B=0)
  (hp:degreeOf 2 P≤3)(hh:φ (pderiv 2 P)+φ B*φ (side R)=0)
  (N U:Form k)(hn:degreeOf 2 N=0)(he:(pderiv 2 R)^3*P-N=R*U):
  R∣(pderiv 2 R)^2*(pderiv 2 R*U+(pderiv 2 R)^3*B*side R):=by
 let a:=pderiv 2 R
 let L:=a*U+a^3*B*side R
 have ha:degreeOf 2 a=0:=(Singular.affine_v hr.le).1
 have ha':degreeOf 2 (a^3)≤0:=(degreeOf_pow_le ..).trans (by simp[ha])
 have hu:degreeOf 2 U≤2:=by
  by_cases hu:U=0
  · simp[hu]
  have hr':R≠0:=by intro hh;simp[hh] at hr
  have hh:degreeOf 2 (R*U)≤3:=by
   rw[←he]
   refine(degreeOf_sub_le ..).trans (max_le ((degreeOf_mul_le ..).trans ?_) (by omega))
   exact Nat.add_le_add ha' hp
  rw[degreeOf_mul_eq hr' hu,hr] at hh
  omega
 have hL:degreeOf 2 L≤2:=by
  have hs:degreeOf 2 (side R)≤2:=(move_side_le 2 R).trans (by simp[hr,degreeOf_X])
  refine(degreeOf_add_le ..).trans (max_le ?_ ?_)
  · exact(degreeOf_mul_le ..).trans (by omega)
  · have hd:degreeOf 2 (a^3*B)≤0:=(degreeOf_mul_le ..).trans (by omega)
    exact(degreeOf_mul_le ..).trans (by omega)
 have hφ:φ L=0:=by
  change a^3*P-N=R*U at he
  have hd:=congrArg (fun A=>φ (pderiv 2 A)) he
  rw[map_sub,pderiv_mul,Singular.part_free_of_degree hn,
   Singular.part_free_of_degree (Nat.eq_zero_of_le_zero ha'),zero_mul,zero_add,sub_zero,
   pderiv_mul,map_add,map_mul,map_mul,map_mul,hR,zero_mul,add_zero,map_pow] at hd
  dsimp only[L,a]
  simp only[map_add,map_mul,map_pow]
  dsimp only[a] at hd
  linear_combination (φ (pderiv 2 R))^3*hh-hd
 obtain⟨J,hJ,hd⟩:=Singular.remainder R L 2 hr.le hL
 have hz:J=0:=by
  apply hi _ hJ
  have hv:=map_dvd φ hd
  simpa[hR,hφ] using hv
 rw[hz,sub_zero] at hd
 exact hd

theorem balance_dvd(ι:k →+* K)(ξ y γ:K)(t:E)
  (hi:Function.Injective (eval₂Hom ι ![ξ,y]:MvPolynomial (Fin 2) k →+* K))
  (ht:Transcendental K t)(hr:degreeOf 2 R=1)(hb:degreeOf 2 B=0)(he:Q=R*B)
  {α:E}{U:Polynomial E}(hα:α≠0)
  (hP:move ι ξ y γ t P=Polynomial.C α*U)
  (hQ:move ι ξ y γ t Q=Polynomial.C α*Polynomial.X)
  (hu:U.natDegree≤3)
  (h₁:α⁻¹*(move ι ξ y γ t (side Q)).coeff 0+U.coeff 1=0):
  degreeOf 2 P≤3∧ ∀N T:Form k,degreeOf 2 N=0 →
   (pderiv 2 R)^3*P-N=R*T →
   R∣(pderiv 2 R)^2*(pderiv 2 R*T+(pderiv 2 R)^3*B*side R):=by
 let φ:=Polynomial.constantCoeff.comp (move ι ξ y γ t)
 have hp:degreeOf 2 P≤3:=by
  rw[←move_degree hi ht γ,hP]
  exact(Polynomial.natDegree_C_mul_le ..).trans hu
 have hq:φ Q=0:=by
  change (move ι ξ y γ t Q).coeff 0=0
  rw[hQ]
  simp
 have hR:φ R=0:=by
  rw[he,map_mul] at hq
  refine(mul_eq_zero.mp hq).resolve_right (fun h=> ?_)
  have hh:=zero_inj ι ξ y γ t hi ht hb h
  rw[he,hh,mul_zero,map_zero] at hQ
  exact mul_ne_zero (Polynomial.C_ne_zero.mpr hα) Polynomial.X_ne_zero hQ.symm
 refine⟨hp,clear_balance φ (fun _=>zero_inj ι ξ y γ t hi ht) hR hr hb hp ?_⟩
 change α⁻¹*φ (side Q)+U.coeff 1=0 at h₁
 rw[he,move_side_mul,map_add,map_mul,map_mul,hR,zero_mul,add_zero] at h₁
 have hs:=congrArg (fun z=>α*z) h₁
 rw[mul_add,←mul_assoc,mul_inv_cancel₀ hα,one_mul,mul_zero] at hs
 rw[show φ (pderiv 2 P)=_ from coeff_at_one ι ξ y γ t P,hP,Polynomial.coeff_C_mul]
 linear_combination hs

end Aster71.Plane.QuadTaylor.FormalFlow
end

set_option linter.all false
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71.Plane.QuadTaylor.FormalFlow
open Polynomial Rank
variable{k K E:Type} [Field k][Field K][Field E][Algebra K E]
variable{P Q:Form k}{H:MvPolynomial (Fin 4) (Polynomial k)}
local notation "ι" => algebraMap K E
theorem pole_single_balance[Infinite K][CharP E 2130706433]
  (h:FormalFlow P Q H)(hw:MvPolynomial.weightedTotalDegree Fin.val H≤7)
  (ω:Form k →+* Polynomial E)
  (hparts:∀i j:ℕ, ∃L:Polynomial K,ω (part H i j)=L.map ι ∧
   L.natDegree≤7-2*i-3*j∧(i=0→j=2→ L≠0))
  (hline:∀D F:Polynomial K,
   (∀v:Polynomial K,image ω (v.map ι) ((-D*v-F).map ι) H=0)→False)
  {α:E}{U:Polynomial E}
  (hα:α≠0)(hu:U.coeff 0≠0)(hu30:U.natDegree≤30)
  (hP:ω P=Polynomial.C α*U)(hQ:ω Q=Polynomial.C α*Polynomial.X)
  (hd:∀R,ω (MvPolynomial.pderiv 2 R)=(ω R).derivative)
  (hM:(ω (side P)).natDegree≤U.natDegree+1)
  (hN:(ω (side Q)).natDegree≤2)
  (hN₀:∃L:K,α⁻¹*(ω (side Q)).coeff 0=ι L)
  (htr:¬∀i,IsAlgebraic K (U.coeff i))
  (hD:∀f g:Polynomial K,f.natDegree≤2→U.natDegree≤3 →
   (∃B:K,U.coeff 1=ι B) →
   let G:=poleG α 1 U (ω (side P)) (ω (side Q)) (f.map ι) (g.map ι)
   G.coeff 1=0→ ∀R:ValuationSubring E,(∀c:K,R.valuation (ι c)≤1) →
   R.valuation (U.coeff 2)≤1 →
   R.valuation (G.coeff 4-3*(2*U.coeff 1+ι (f.coeff 0))*U.coeff 3)≤1):
  U.natDegree≤3∧α⁻¹*(ω (side Q)).coeff 0+U.coeff 1=0:=by
 obtain⟨f,g,u,w,a,b,β,hg,bp,bq,bu,bw,ha,hb,heq,hfu,hgw,hβ,hE,hM',hf⟩:=
  pole_certificate h hw ω hparts hline (le_refl 1) (by decide) hα hu hu30 hP
   (by rwa[pow_one]) hd htr
 let G:=poleG α 1 U (ω (side P)) (ω (side Q)) (f.map ι) (g.map ι)
 obtain⟨hg₀,hg₁,hg₂,hR⟩:=poleG_simple (α:=α) hM hN
  ((natDegree_map_le (f:=ι)).trans bp) ((natDegree_map_le (f:=ι)).trans bq)
 obtain⟨L,hL⟩:=hN₀
 have hB:G.coeff 1=0→ ∃B:K,U.coeff 1=ι B:=by
  intro h₁
  rw[show G.coeff 1=_ from hg₁,hL,coeff_map] at h₁
  refine⟨L-f.coeff 0,?_⟩
  rw[map_sub]
  exact eq_sub_of_add_eq (sub_eq_zero.mp ((mul_eq_zero.mp h₁).resolve_left hu))
 simp only[Nat.cast_one,one_mul] at hM' heq
 obtain⟨h₁,_,_⟩:=Aster71.Plane.Quad.Singularity.single_deg hu hg hg₀ hB htr hR bu bw ha hb hu30 heq
 have hU:=Aster71.Plane.Quad.Singularity.symmetric_degree (m:=1)
  hu hg hR bu bw ha hb hu30 (by decide) (by simpa only[Nat.cast_one] using heq)
 have hw:=hD f g bp hU (hB h₁) h₁
 rw[hfu] at hw
 have hbal:=Aster71.Plane.Quad.Singularity.single_balance hu hg hg₀ hB htr hR bu bw ha hb hu30 heq hw
 rw[hg₁,coeff_map,hfu] at h₁
 have hm:=(mul_eq_zero.mp h₁).resolve_left hu
 exact⟨hU,by linear_combination hbal-hm⟩

end Aster71.Plane.QuadTaylor.FormalFlow
end

set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane.QuadTaylor.FormalFlow
open MvPolynomial Aster71.Plane.Quad
variable{k:Type} [Field k]
theorem single_balanced_dvd[Infinite k][CharP k 2130706433]
  {P Q R B:Form k}{H:MvPolynomial (Fin 4) (Polynomial k)}
  (h:FormalFlow P Q H)(hw:weightedTotalDegree Fin.val H≤7)
  (hPrime:Prime H)(hW:degreeOf 3 H=2)(hprep:Dense.Prepared P Q)
  (hq:Q≠0)(hP:degreeOf 2 P≤30)
  (hr:degreeOf 2 R=1)(hs:degreeOf 3 R=0)(hb:degreeOf 2 B=0)
  (he:Q=R*B)(hp:∀T:Form k,0<degreeOf 2 T→T∣Q→ ¬ T∣P):
  degreeOf 2 P≤3∧ ∀N T:Form k,degreeOf 2 N=0 →
   (pderiv 2 R)^3*P-N=R*T →
   R∣(pderiv 2 R)^2*(pderiv 2 R*T+(pderiv 2 R)^3*B*Rank.side R):=by
 let K:=FractionRing (MvPolynomial (Fin 2) k)
 let E:=RatFunc K
 obtain⟨ι,ξ,y,hi,hgen⟩:=via_fraction k
 letI:Infinite K:=Infinite.of_injective ι ι.injective
 letI:CharP K 2130706433:=charP_of_injective_ringHom ι.injective _
 letI:CharP E 2130706433:=charP_of_injective_ringHom (algebraMap K E).injective _
 let t:E:=RatFunc.X
 have ht:Transcendental K t:=RatFunc.transcendental_X
 obtain⟨γ,α,U,hg⟩:=move_simple_total ι ξ y t hi ht hq hP hr hs hb he hp hw (part_ne hw hW)
 dsimp only at hg
 obtain⟨hparts,hα,hu,hu30,hP',hQ',hd,hM,hN,hN₀⟩:=hg
 have htr:¬∀i,IsAlgebraic K (U.coeff i):=by
  intro halg
  refine Dense.forbidden ι ξ y γ t hi ht hprep 1 U ?_ halg
  rw[hP',hQ',pow_one]
  ring
 obtain⟨dx,dy,hx,hy,hcx,hcy,h₁,h₂,h₃,h₄,h₅,h₆⟩:=Singularity.partials ι ξ y hi hgen
 have hh:U.natDegree≤3 ∧
   α⁻¹*(move ι ξ y γ t (Rank.side Q)).coeff 0+U.coeff 1=0:=by
  refine pole_single_balance h hw (move ι ξ y γ t) hparts
   (Dense.no_line ι ξ y γ t hi hgen hPrime hW) hα hu hu30 hP' hQ' hd hM hN hN₀ htr ?_
  intro f g hf hd' hB
  exact balance_four ι ξ y γ dx dy hx hy hcx hcy h₁ h₂ h₃ h₄ h₅ h₆
   (f:=f) (g:=g) hα hd' hf hu hB hP' hQ'
 exact balance_dvd ι ξ y γ t hi ht hr hb he hα hP' hQ' hh.1 hh.2

end Aster71.Plane.QuadTaylor.FormalFlow
end
