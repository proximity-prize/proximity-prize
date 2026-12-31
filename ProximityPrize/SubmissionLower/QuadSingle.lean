import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Polynomial.Eval.Subring
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.CharP.Basic
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Valuation.IsTrivialOn
import Mathlib.FieldTheory.AlgebraicClosure
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 4096
noncomputable section
namespace Aster71.Plane.Quad.Singularity
open Polynomial
variable{K E:Type} [Field K][Field E][Algebra K E]
local notation "ι" => algebraMap K E
local notation "px" => Polynomial.X


theorem c₀(P Q:Polynomial E):
  (P*Q).coeff 0=P.coeff 0*Q.coeff 0:=by
 simp[coeff_mul]

theorem c₁(P Q:Polynomial E):
  (P*Q).coeff 1=P.coeff 0*Q.coeff 1+P.coeff 1*Q.coeff 0:=by
 rw[coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
 simp[Finset.sum_range_succ]

def over(D:IntermediateField K E)(P:Polynomial E):= ∀i,P.coeff i∈D

namespace over
variable{D:IntermediateField K E}{P Q:Polynomial E}

theorem add(p:over D P)(q:over D Q):over D (P+Q):=by
 intro i
 rw[coeff_add];exact D.add_mem (p i) (q i)

theorem sub(p:over D P)(q:over D Q):over D (P-Q):=by
 intro i
 rw[coeff_sub];exact D.sub_mem (p i) (q i)

theorem mul(p:over D P)(q:over D Q):over D (P*Q):=by
 intro i
 rw[coeff_mul]
 exact D.sum_mem fun _ _=>D.mul_mem (p _) (q _)

theorem pow(p:over D P)(n:ℕ):over D (P^n):=by
 induction n with
 | zero=>
  intro i
  simp only[pow_zero,coeff_one]
  split<;>simp
 | succ i ih=>rw[pow_succ];exact ih.mul p

theorem map(p:Polynomial K):over D (p.map ι):=by
 intro i
 rw[coeff_map]
 exact D.algebraMap_mem _

theorem const{x:E}(hx:x∈D):over D (C x):=by
 intro i
 rw[coeff_C]
 split<;>simp[hx]

theorem var:over D px:=by
 intro i
 rw[coeff_X]
 split<;>simp

theorem value(p:over D P)(x:K):P.eval (ι x)∈D:=by
 rw[eval_eq_sum,sum_def]
 exact D.sum_mem fun i _=>D.mul_mem (p _) (pow_mem (D.algebraMap_mem x) i)
end over

private theorem recover_coeff{D:IntermediateField K E}{J W:Polynomial E}
  (h:over D (J*W))(hw:W.coeff 0∈D)(hw':W.coeff 1∈D)
  (hn:¬ px^2∣W):J.coeff 0∈D:=by
 by_cases h₀:W.coeff 0=0
 · have h₁:W.coeff 1≠0:=by
    intro hx
    apply hn
    rw[X_pow_dvd_iff]
    intro i hi
    rcases (by omega:i=0∨i=1) with rfl|rfl<;>assumption
   have hm:=D.div_mem (h 1) hw'
   simpa[c₁,h₀,h₁] using hm
 have hm:=D.div_mem (h 0) hw
 simpa[c₀,h₀] using hm

/-- A quadratic relation with a simple zero after removing at most one
factor of the variable determines the coefficients from the initial value. -/
theorem over_quadratic{D:IntermediateField K E}{U P Q R:Polynomial E}
  (hp:over D P)(hq:over D Q)(hr:over D R)
  (hu:U.coeff 0∈D)(hu':U.coeff 1=0)
  (hu₀:U.coeff 0≠0)(hp₂:¬px^2∣P)(hr₂:px^2∣R)
  (he:P*U^2+Q*U+R=0):over D U:=by
 have approx (n:ℕ):∃Z:Polynomial E,over D Z∧px^(n+1)∣U-Z:=by
  induction n with
  | zero=>
   refine⟨C (U.coeff 0),over.const hu, ?_⟩
   rw[zero_add,pow_one,X_dvd_iff]
   simp
  | succ n ih=>
   obtain⟨Z,hz,hd⟩:=ih
   have hz₀:Z.coeff 0≠0:=by
    have h:=X_pow_dvd_iff.mp hd 0 (by omega)
    rw[coeff_sub,sub_eq_zero] at h
    exact h ▸ hu₀
   let W:=P*(U+Z)+Q
   have hw:¬px^2∣W:=by
    intro hdw
    have hsub:px^2∣W*U+R:=
     dvd_add (dvd_mul_of_dvd_left hdw _) hr₂
    have heq:W*U+R=P*Z*U:=by
     dsimp[W]
     linear_combination he
    rw[heq] at hsub
    exact hp₂ (prime_X.pow_dvd_of_dvd_mul_right 2 (mt X_dvd_iff.mp hz₀)
     (prime_X.pow_dvd_of_dvd_mul_right 2 (mt X_dvd_iff.mp hu₀) hsub))

   have hw₀:W.coeff 0∈D:=by
    simp only[W,coeff_add,c₀]
    exact D.add_mem (D.mul_mem (hp _) (D.add_mem hu (hz _))) (hq _)
   have hw₁:W.coeff 1∈D:=by
    simp only[W,coeff_add,c₁,hu',zero_add]
    exact D.add_mem (D.add_mem (D.mul_mem (hp _) (hz _))
     (D.mul_mem (hp _) (D.add_mem hu (hz _)))) (hq _)
   obtain⟨J,hj⟩:=hd
   have hover:over D (J*W):=by
    have heq:px^(n+1)*(J*W)= -(P*Z^2+Q*Z+R):=by
     rw[←mul_assoc,←hj]
     dsimp[W]
     linear_combination he
    intro i
    rw[←coeff_X_pow_mul (J*W) (n+1) i,heq,coeff_neg]
    exact D.neg_mem ((((hp.mul (hz.pow 2)).add (hq.mul hz)).add hr) _)
   have hc:=recover_coeff hover hw₀ hw₁ hw
   refine⟨Z+px^(n+1)*C (J.coeff 0),hz.add ((over.var.pow _).mul (over.const hc)), ?_⟩
   rw[←sub_sub,hj, ←mul_sub,pow_succ _ (n+1)]
   apply mul_dvd_mul_left
   rw[X_dvd_iff]
   simp
 intro i
 obtain⟨Z,hz,hd⟩:=approx i
 have hh:=X_pow_dvd_iff.mp hd i (by omega)
 rw[coeff_sub,sub_eq_zero] at hh
 rw[hh];exact hz _
end Aster71.Plane.Quad.Singularity
end
end
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 4096
noncomputable section
namespace Aster71.Plane.Quad.Singularity
open Polynomial
variable{K E:Type} [Field K][Field E][Algebra K E]
local notation "ι" => algebraMap K E
local notation "px" => Polynomial.X


private theorem scaled_low{m:ℕ}{U T L R:Polynomial E}{a:Polynomial K}
  (hm:(m:E)≠0)(hU:U.coeff 0≠0)(hU':U.coeff 1=0)
  (hT:T.natDegree≤1)
  (hL₀:L.coeff 0= - (m:E)*U.coeff 0^2)
  (hL₁:L.coeff 1=0)(hR:px^2∣R)
  (he:T*L=a.map ι *U+R):
  ∃h:Polynomial K,h.map ι=C (U.coeff 0)*T:=by
 change C (U.coeff 0)*T∈(mapRingHom ι).range
 rw[mem_map_range]
 intro i
 rw[coeff_C_mul]
 by_cases hi:i<2
 · have he':T.coeff i*(-(m:E)*U.coeff 0^2)=ι (a.coeff i)*U.coeff 0:=by
    have hh:=congrArg (fun J:Polynomial E=>J.coeff i) he
    have hRi:=X_pow_dvd_iff.mp hR i hi
    rcases (show i=0∨i=1 by omega) with rfl|rfl <;>
     simpa only[c₀,c₁,coeff_add,coeff_map,hRi,hL₀,hL₁,hU',
      mul_zero,zero_add,add_zero] using hh
   refine⟨-a.coeff i/(m:K), ?_⟩
   rw[map_div₀,map_neg,map_natCast,div_eq_iff hm]
   apply mul_right_cancel₀ hU
   linear_combination he'
 rw[coeff_eq_zero_of_natDegree_lt (show T.natDegree< i by omega),mul_zero]
 exact⟨0,map_zero _⟩

theorem extract{U G:Polynomial E}{u w a b:Polynomial K}{m:ℕ}
  (hm:2≤ m)(hc:(m:E)≠0)(hu:U.coeff 0≠0)
  (hg:G≠0)(hg₀:G.coeff 0=0)(hg₁:G.coeff 1=U.coeff 0*U.coeff 1)
  (hd:G.natDegree≤2*m+4)
  (he:G*(G-C (m:E)*U^2-u.map ι*px^m*U-w.map ι*px^(2*m)) =
   px^(3*m+1)*(a.map ι*U+b.map ι*px^m)):
  U.coeff 1=0∧ ∃h:Polynomial K,h.map ι≠0∧(h.map ι).natDegree≤1 ∧
   C (m:E)*h.map ι*U^2+(h.map ι*u.map ι*px^m+C (U.coeff 0)*a.map ι)*U +
    ((h.map ι*w.map ι*px^(2*m)+C (U.coeff 0)*b.map ι*px^m) -
     px^(3*m+1)*(h.map ι)^2*C ((U.coeff 0)⁻¹))=0:=by
 let L:=G-C (m:E)*U^2-u.map ι*px^m*U-w.map ι*px^(2*m)
 have hu₂:(px:Polynomial E)^2∣u.map ι*px^m*U:=
  dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow _ hm) _) _
 have hw₂:(px:Polynomial E)^2∣w.map ι*px^(2*m):=
  dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _
 have hL:L.coeff 0= -(m:E)*U.coeff 0^2:=by
  simp only[L,coeff_sub,X_pow_dvd_iff.mp hu₂ 0 (by decide),X_pow_dvd_iff.mp hw₂ 0 (by decide),
   hg₀,coeff_C_mul,sq,c₀,coeff_C_zero]
  ring
 have hL':¬ px∣L:=by
  rw[X_dvd_iff,hL]
  exact mul_ne_zero (neg_ne_zero.mpr hc) (pow_ne_zero _ hu)
 have hdv:=prime_X.pow_dvd_of_dvd_mul_right (3*m+1) hL'
  (show px^(3*m+1)∣G*L from ⟨_,he⟩)
 have hG₁:G.coeff 1=0:=X_pow_dvd_iff.mp hdv 1 (by omega)
 have hU₁:=(mul_eq_zero.mp (hg₁.symm.trans hG₁)).resolve_left hu
 have hL₁:L.coeff 1=0:=by
  simp only[L,coeff_sub,X_pow_dvd_iff.mp hu₂ 1 (by decide),X_pow_dvd_iff.mp hw₂ 1 (by decide),
   hG₁,coeff_C_mul,sq,c₁,hU₁,coeff_C_succ]
  ring
 obtain⟨T,hT⟩:=hdv
 have ht:T≠0:=by intro hh;simp[hT,hh] at hg
 rw[hT,natDegree_mul (pow_ne_zero _ X_ne_zero) ht,natDegree_X_pow] at hd
 have ht':T.natDegree≤1:=by omega
 have he':T*L=a.map ι*U+b.map ι*px^m:=by
  apply mul_left_cancel₀ (pow_ne_zero (3*m+1) (X_ne_zero (R:=E)))
  rw[←mul_assoc,←hT]
  exact he
 obtain⟨h,h₁⟩:=scaled_low hc hu hU₁ ht' hL hL₁
  (dvd_mul_of_dvd_right (pow_dvd_pow _ hm) _) he'
 refine⟨hU₁,h,?_,?_,?_⟩
 · rw[h₁];exact mul_ne_zero (C_ne_zero.mpr hu) ht
 · rw[h₁,natDegree_mul (C_ne_zero.mpr hu) ht,natDegree_C,zero_add]
   exact ht'
 · have hinv:C (U.coeff 0)*C ((U.coeff 0)⁻¹)=1:=by
    rw[←C_mul,mul_inv_cancel₀ hu,C_1]
   rw[h₁]
   dsimp only[L] at he'
   rw[hT] at he'
   linear_combination -C (U.coeff 0)*he'-px^(3*m+1)*C (U.coeff 0)*T^2*hinv
end Aster71.Plane.Quad.Singularity
end
end
section
set_option maxHeartbeats 1100000

namespace Aster71.Plane.Quad.Singularity
open Polynomial

/-- A quadratic with a unit leading term cannot have a rational solution
when its inhomogeneous term has a simple pole. -/
theorem rational_pole{K E:Type} [Field K][Field E][Algebra K E]{A V:E}
  (hA:Transcendental K A)
  (hV:V∈IntermediateField.adjoin K ({A}:Set E))
  (m p q r s t:K)(hm:m≠0)(ht:t≠0)
  (he:A*(algebraMap K E m*V^2+(algebraMap K E p+algebraMap K E q*A)*V +
   algebraMap K E r+algebraMap K E s*A)=algebraMap K E t):False:=by
 classical
 let D:ℕ→ Prop:=fun n=> ∃P Q:K[X],Q.natDegree=n ∧
  aeval A Q≠0∧V*aeval A Q=aeval A P
 have ex:∃n,D n:=by
  obtain⟨P,Q,h⟩:=(IntermediateField.mem_adjoin_simple_iff K V).mp hV
  by_cases hz:aeval A Q=0
  · rw[hz,div_zero] at h
    exact⟨0,0,1,by simp,by simp,by simp[h]⟩
  exact⟨Q.natDegree,P,Q,rfl,hz,(eq_div_iff hz).mp h⟩
 obtain⟨P,Q,hmin,hQ,hPQ⟩:=Nat.find_spec ex
 have hpoly:X*(C m*P^2+(C p+C q*X)*P*Q+C r*Q^2 +
    C s*X*Q^2)=C t*Q^2:=by
  apply(transcendental_iff_injective.mp hA)
  simp only[map_mul,map_add,map_pow,aeval_X,aeval_C,←hPQ,←he]
  ring
 have h₀:=congrArg (eval 0) hpoly
 have hz:Q.eval 0=0:=by simpa[ht] using h₀.symm
 have h₁:=congrArg (fun T:K[X]=>T.derivative.eval 0) hpoly
 have hp:P.eval 0=0:=by
  simpa[derivative_mul,pow_two,hz,hm] using h₁
 obtain⟨P',hP'⟩:=X_dvd_iff.mpr ((coeff_zero_eq_eval_zero P).trans hp)
 obtain⟨Q',hQ'⟩:=X_dvd_iff.mpr ((coeff_zero_eq_eval_zero Q).trans hz)
 rw[hQ',map_mul,aeval_X] at hQ
 rw[hQ',hP',map_mul,map_mul,aeval_X,mul_left_comm] at hPQ
 have hn:aeval A Q'≠0:=right_ne_zero_of_mul hQ
 have hne:Q'≠0:=fun h=>hn (by rw[h,map_zero])
 have hsmall:D Q'.natDegree:=⟨P',Q',rfl,hn,mul_left_cancel₀ (left_ne_zero_of_mul hQ) hPQ⟩
 rw[hQ',natDegree_X_mul hne] at hmin
 exact(Nat.not_succ_le_self _) (hmin ▸ Nat.find_min' ex hsmall)

end Aster71.Plane.Quad.Singularity
end
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 4096
noncomputable section
namespace Aster71.Plane.Quad.Singularity
open Polynomial
variable{K E:Type} [Field K][Field E][Algebra K E]
local notation "ι" => algebraMap K E
local notation "px" => Polynomial.X


private theorem test_value{A U M H u w a b x:E}{m:ℕ}
  (hA:A≠0)(hh:H≠0)
  (he:M*H*U^2+(H*u*x^m+A*a)*U+((H*w*x^(2*m)+A*b*x^m)-x^(3*m+1)*H^2*A⁻¹)=0):
  A*(M*U^2+(u*x^m+(a/H)*A)*U+w*x^(2*m)+(b*x^m/H)*A)=x^(3*m+1)*H:=by
 field_simp [hh]
 field_simp [hA] at he
 linear_combination he

theorem multiple[Infinite K]{U G:Polynomial E}{u w a b:Polynomial K}{m:ℕ}
  (hm:2≤ m)(hc:(m:E)≠0)(hu:U.coeff 0≠0)
  (hg:G≠0)(hg₀:G.coeff 0=0)(hg₁:G.coeff 1=U.coeff 0*U.coeff 1)
  (hd:G.natDegree≤2*m+4)
  (he:G*(G-C (m:E)*U^2-u.map ι*px^m*U-w.map ι*px^(2*m)) =
   px^(3*m+1)*(a.map ι*U+b.map ι*px^m)):
  ∀i,IsAlgebraic K (U.coeff i):=by
 obtain⟨hu',h,hn,hd',he'⟩:=extract hm hc hu hg hg₀ hg₁ hd he
 let A:=U.coeff 0
 let D:=IntermediateField.adjoin K ({A}:Set E)
 have hA:A∈D:=IntermediateField.mem_adjoin_simple_self K A
 have hx:over D px:=over.var
 have hm':over D (C (m:E)):=
  over.const (by simpa using D.algebraMap_mem (m:K))
 have hA':=over.const hA
 have hh:over D (h.map ι):=over.map _

 have hp₂:¬ px^2∣C (m:E)*h.map ι:=by
  intro hdv
  have hn':=mul_ne_zero (C_ne_zero.mpr hc) hn
  have hd'₀:=natDegree_le_of_dvd hdv hn'
  rw[natDegree_X_pow,natDegree_mul (C_ne_zero.mpr hc) hn,natDegree_C] at hd'₀
  omega
 have hover:over D U:=by
  refine over_quadratic (hm'.mul hh)
   (((hh.mul (over.map _)).mul (hx.pow _)).add (hA'.mul (over.map _)))
   ((((hh.mul (over.map _)).mul (hx.pow _)).add ((hA'.mul (over.map _)).mul (hx.pow _))).sub
    (((hx.pow _).mul (hh.pow 2)).mul (over.const (D.inv_mem hA))))
   hA hu' hu hp₂ ?_ he'
  exact dvd_sub (dvd_add (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _)
   (dvd_mul_of_dvd_right (pow_dvd_pow _ hm) _))
   (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _) _)
 by_cases hAlg:IsAlgebraic K A
 · haveI:Algebra.IsAlgebraic K D:=
    IntermediateField.isAlgebraic_adjoin_simple hAlg.isIntegral
   intro i
   exact(Algebra.IsAlgebraic.isAlgebraic (R:=K) (⟨U.coeff i,hover i⟩:D)).algebraMap

 exfalso
 have hn':h≠0:=fun h0=>hn (by rw[h0,Polynomial.map_zero])
 obtain⟨x,hx⟩:∃x:K,(px*h).eval x≠0:=by
  by_contra! hs
  exact mul_ne_zero X_ne_zero hn' (Polynomial.funext (fun z=>by rw[hs,eval_zero]))
 rw[eval_mul,eval_X] at hx
 have hx₀:=left_ne_zero_of_mul hx
 have hx₁:=right_ne_zero_of_mul hx
 refine rational_pole (K:=K) (A:=A) hAlg (hover.value x) (m:K)
  (u.eval x*x^m) (a.eval x/h.eval x) (w.eval x*x^(2*m)) (b.eval x*x^m/h.eval x)
  (x^(3*m+1)*h.eval x) ?_ (mul_ne_zero (pow_ne_zero _ hx₀) hx₁) ?_
 · intro hm'
   exact hc (by simpa using congrArg ι hm')
 · have hv:=congrArg (fun p:Polynomial E=>p.eval (ι x)) he'
   simp only[eval_add,eval_mul,eval_sub,eval_C,eval_X,eval_pow,
    eval_map_apply,eval_zero] at hv
   simp only[map_natCast,map_mul,map_div₀,map_pow]
   exact test_value hu ((map_ne_zero ι).mpr hx₁) hv
end Aster71.Plane.Quad.Singularity
end
end
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 4096
noncomputable section
namespace Aster71.Plane.Quad.Singularity
open Polynomial
variable{K E:Type} [Field K][Field E][Algebra K E]
local notation "ι" => algebraMap K E
local notation "px" => Polynomial.X


private theorem xder{U:Polynomial E}(hd:0<U.natDegree):
  (px*U.derivative).natDegree≤U.natDegree ∧
   (px*U.derivative).coeff U.natDegree=U.leadingCoeff*(U.natDegree:E):=by
 constructor
 · apply natDegree_mul_le.trans
   rw[natDegree_X]
   have:=natDegree_derivative_le U
   omega
 · have h:U.natDegree-1+1=U.natDegree:=by omega
   rw[←h,coeff_X_mul,coeff_derivative,h,coeff_natDegree,←Nat.cast_add_one,h]

private theorem small_nonzero[CharP E 2130706433]{d:ℕ}
  (hd:0<d)(hu:d≤30):(d:E)≠0:=by
 intro h
 have:=Nat.le_of_dvd hd ((CharP.cast_eq_zero_iff E 2130706433 d).mp h)
 omega

theorem symmetric_degree[CharP E 2130706433]
  {U G:Polynomial E}{u w a b:Polynomial K}{m:ℕ}
  (hu:U.coeff 0≠0)(hg:G≠0)
  (hR:(G-px*U*U.derivative).natDegree≤ max (m+2+U.natDegree) (2*m+4))
  (hu':u.natDegree≤2)(hw:w.natDegree≤4)(ha:a.natDegree≤5)
  (hb:b.natDegree≤7)(hU30:U.natDegree≤30)(hm30:m≤30)
  (he:G*(G-C (m:E)*U^2-u.map ι*px^m*U-w.map ι*px^(2*m)) =
   px^(3*m+1)*(a.map ι*U+b.map ι*px^m)):
  U.natDegree≤ m+2:=by
 let d:=U.natDegree
 by_contra hs
 have hd:0<U.natDegree:=by omega
 have hd':(d:E)≠0:=small_nonzero hd hU30
 have hdm:(d:E)-(m:E)≠0:=by
  have hd₀:m≤d:=by omega
  rw[←Nat.cast_sub hd₀]
  exact small_nonzero (by omega) (by dsimp[d];omega)
 have hlc:U.leadingCoeff≠0:=leadingCoeff_ne_zero.mpr (by intro h;simp[h] at hu)
 have hG:G.coeff (d+d)=U.leadingCoeff^2*(d:E):=by
  have hdlt:(G-px*U*U.derivative).natDegree<d+d:=by
   dsimp[d] at hs ⊢;omega
  have hz:=coeff_eq_zero_of_natDegree_lt hdlt
  rw[coeff_sub,sub_eq_zero,mul_comm px U,mul_assoc] at hz
  rw[hz,coeff_mul_add_eq_of_natDegree_le (le_refl d) (xder hd).1]
  dsimp only[d]
  rw[(xder hd).2,coeff_natDegree]
  ring
 let L:=G-C (m:E)*U^2-u.map ι*px^m*U-w.map ι*px^(2*m)
 have hL:L.coeff (d+d)=U.leadingCoeff^2*((d:E)-(m:E)):=by
  have hu₁:(u.map ι*px^m*U).natDegree<d+d:=by
   apply lt_of_le_of_lt (natDegree_mul_le_of_le (natDegree_mul_le_of_le
    (natDegree_map_le.trans hu') (le_of_eq (natDegree_X_pow m))) (le_refl d))
   omega
  have hw₁:(w.map ι*px^(2*m)).natDegree<d+d:=by
   apply lt_of_le_of_lt (natDegree_mul_le_of_le (natDegree_map_le.trans hw)
    (le_of_eq (natDegree_X_pow (2*m))))
   omega
  dsimp only[L]
  rw[coeff_sub,coeff_eq_zero_of_natDegree_lt hw₁,coeff_sub,
   coeff_eq_zero_of_natDegree_lt hu₁,coeff_sub,hG,coeff_C_mul,sq U,
   coeff_mul_add_eq_of_natDegree_le (le_refl d) (le_refl d)]
  dsimp only[d]
  rw[coeff_natDegree]
  ring
 have hg':=le_natDegree_of_ne_zero (hG.symm ▸ mul_ne_zero (pow_ne_zero 2 hlc) hd':
  G.coeff (d+d)≠0)
 have hL':L.coeff (d+d)≠0:=hL.symm ▸ mul_ne_zero (pow_ne_zero 2 hlc) hdm
 have hn:L≠0:=by intro h;simp[h] at hL'
 have hlg:=le_natDegree_of_ne_zero hL'
 have ht:(G*L).natDegree≤3*m+1+max (5+d) (7+m):=by
  dsimp only[L]
  rw[he]
  refine natDegree_mul_le_of_le (le_of_eq (natDegree_X_pow (3*m+1))) ?_
  apply(natDegree_add_le _ _).trans
  exact max_le_max (natDegree_mul_le_of_le (natDegree_map_le.trans ha) (le_refl d))
   (natDegree_mul_le_of_le (natDegree_map_le.trans hb) (le_of_eq (natDegree_X_pow m)))
 rw[natDegree_mul hg hn] at ht
 omega

theorem multiple_deg[Infinite K][CharP E 2130706433]{U G:Polynomial E}{u w a b:Polynomial K}{m:ℕ}
  (hm:2≤ m)(hc:(m:E)≠0)(hu:U.coeff 0≠0)
  (hg:G≠0)(hg₀:G.coeff 0=0)(hg₁:G.coeff 1=U.coeff 0*U.coeff 1)
  (hR:(G-px*U*U.derivative).natDegree≤ max (m+2+U.natDegree) (2*m+4))
  (hu':u.natDegree≤2)(hw:w.natDegree≤4)(ha:a.natDegree≤5)
  (hb:b.natDegree≤7)(hU30:U.natDegree≤30)(hm30:m≤30)
  (he:G*(G-C (m:E)*U^2-u.map ι*px^m*U-w.map ι*px^(2*m)) =
   px^(3*m+1)*(a.map ι*U+b.map ι*px^m)):
  ∀i,IsAlgebraic K (U.coeff i):=by
 refine multiple hm hc hu hg hg₀ hg₁ ?_ he
 let d:=U.natDegree
 let F:=px*U*U.derivative
 have hs:=symmetric_degree hu hg hR hu' hw ha hb hU30 hm30 he
 · have hf:F.natDegree≤2*m+4:=by
    have h:=natDegree_mul_le (p:=px*U) (q:=U.derivative)
    have h':=natDegree_mul_le (p:=px) (q:=U)
    have:=natDegree_derivative_le U
    rw[natDegree_X] at h'
    dsimp[F]
    omega
   calc
    G.natDegree=(G-F+F).natDegree:=by rw[sub_add_cancel]
    _≤ max (G-F).natDegree F.natDegree:=natDegree_add_le _ _
    _≤2*m+4:=max_le (hR.trans (max_le (by omega) le_rfl)) hf
end Aster71.Plane.Quad.Singularity
end
end
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 4096
noncomputable section
namespace Aster71.Plane.Quad.Singularity
open Polynomial Finset
variable{K E Γ:Type} [Field K][Field E][Algebra K E][LinearOrderedCommGroupWithZero Γ]
local notation "ι" => algebraMap K E
local notation "px" => Polynomial.X

namespace Roof

variable(v:Valuation E Γ)

def weight(P:Polynomial E):Γ:=P.support.sup (fun i=>v (P.coeff i))

theorem coeff_le(P:Polynomial E)(i:ℕ):v (P.coeff i)≤weight v P:=by
 by_cases hi:P.coeff i=0
 · simp[hi]
 exact Finset.le_sup (f:=fun j=>v (P.coeff j)) (Polynomial.mem_support_iff.mpr hi)

theorem upper{P:Polynomial E}{r:Γ}(h:∀i,v (P.coeff i)≤r):weight v P≤r:=
 Finset.sup_le fun i _=>h i

theorem top(P:Polynomial E):
  ∃i,v (P.coeff i)=weight v P∧ ∀j< i,v (P.coeff j)<weight v P:=by
 classical
 have hh:∃i,v (P.coeff i)=weight v P:=by
  by_cases hn:P.support.Nonempty
  · obtain⟨i,_,hi⟩:=Finset.exists_mem_eq_sup _ hn (fun i=>v (P.coeff i))
    exact⟨i,hi.symm⟩
  rw[not_nonempty_iff_eq_empty,Polynomial.support_eq_empty] at hn
  exact⟨0,by simp[hn,weight];exact le_antisymm zero_le bot_le⟩
 exact⟨Nat.find hh,Nat.find_spec hh,fun j hj=>(coeff_le v P j).lt_of_ne (Nat.find_min hh hj)⟩

theorem add(P Q:Polynomial E):
  weight v (P+Q)≤ max (weight v P) (weight v Q):=by
 apply upper
 intro i
 rw[coeff_add]
 exact(v.map_add _ _).trans (max_le_max (coeff_le ..) (coeff_le ..))

theorem sub(P Q:Polynomial E):
  weight v (P-Q)≤ max (weight v P) (weight v Q):=by
 apply upper
 intro i
 rw[coeff_sub]
 exact(v.map_sub _ _).trans (max_le_max (coeff_le ..) (coeff_le ..))

theorem prod(P Q:Polynomial E):
  weight v (P*Q)=weight v P*weight v Q:=by
 obtain⟨i,hi,hip⟩:=top v P
 obtain⟨j,hj,hjp⟩:=top v Q
 apply le_antisymm
 · apply upper
   intro n
   rw[coeff_mul]
   apply v.map_sum_le
   intro z _
   rw[map_mul]
   exact mul_le_mul (coeff_le ..) (coeff_le ..) zero_le zero_le
 by_cases hp:weight v P=0
 · simp[hp]
 by_cases hq:weight v Q=0
 · simp[hq]
 refine le_trans ?_ (coeff_le v (P*Q) (i+j))
 rw[coeff_mul,v.map_sum_eq_of_lt (j:=(i,j)) (by simp),map_mul,hi,hj]
 rintro ⟨a,b⟩ hab
 simp only[Finset.mem_sdiff,Finset.mem_antidiagonal,Finset.mem_singleton,
  Prod.mk.injEq] at hab
 rw[map_mul,map_mul,hi,hj]
 rcases (by omega:a< i∨b<j) with ha|hb
 · exact(mul_le_mul_of_nonneg_left (coeff_le v Q b) zero_le).trans_lt
    (mul_lt_mul_of_pos_right (hip a ha) (pos_of_ne_zero hq))
 · exact(mul_le_mul_of_nonneg_right (coeff_le v P a) zero_le).trans_lt
    (mul_lt_mul_of_pos_left (hjp b hb) (pos_of_ne_zero hp))

theorem xpow(n:ℕ):weight v ((px:Polynomial E)^n)=1:=by
 apply le_antisymm
 · apply upper
   intro i
   rw[Polynomial.coeff_X_pow];split<;>simp
 simpa[Polynomial.coeff_X_pow] using coeff_le v (px^n) n

theorem constants(hv:∀j:K,v (ι j)≤1)(p:Polynomial K):
  weight v (p.map ι)≤1:=by
 apply upper;intro j
 rw[Polynomial.coeff_map];exact hv _

theorem constants₀(hv:∀j:K,v (ι j)≤1){c:K}(hc:c≠0):
  v (ι c)=1:=by
 apply le_antisymm (hv _)
 have hh:=mul_le_mul_of_nonneg_right (hv c⁻¹) (zero_le:0≤v (ι c))
 rwa[←map_mul,←map_mul,inv_mul_cancel₀ hc,map_one,map_one,one_mul] at hh

end Roof
end Aster71.Plane.Quad.Singularity
end
end
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 4096
noncomputable section
namespace Aster71.Plane.Quad.Singularity
open Polynomial Finset
variable{K E Γ:Type} [Field K][Field E][Algebra K E][LinearOrderedCommGroupWithZero Γ]
local notation "ι" => algebraMap K E
local notation "px" => Polynomial.X

namespace Roof
variable(v:Valuation E Γ){N T:Polynomial E}{r s a b:Polynomial K}

theorem bound(hv:∀c:K,v (ι c)≤1)
  (he:T*(px^4*T-N^2-r.map ι*px*N-s.map ι*px^2)=a.map ι*N+b.map ι*px)(ht:1≤weight v T):
  weight v T≤ max (weight v N) 1^2 ∧
  weight v N^2≤ max (weight v T) (max (weight v N) 1) ∧
  weight v T*weight v (px^4*T-N^2-r.map ι*px*N-s.map ι*px^2)≤ max (weight v N) 1:=by
 let L:=px^4*T-N^2-r.map ι*px*N-s.map ι*px^2
 let n:=max (weight v N) 1
 have hr:=constants v hv r
 have hs:=constants v hv s
 have ha:=constants v hv a
 have hb:=constants v hv b
 have hx:weight v (px:Polynomial E)=1:=by simpa using xpow v (E:=E) 1
 have htL:weight v T*weight v L≤n:=by
  rw[←prod,show T*L=_ from he]
  apply(add ..).trans
  rw[prod,prod,hx,mul_one]
  exact max_le ((mul_le_of_le_one_left zero_le ha).trans (le_max_left ..))
   (hb.trans (le_max_right ..))
 have hl:weight v L≤n:=(le_mul_of_one_le_left zero_le ht).trans htL
 have hv':weight v (px^4*T-N^2)≤n:=by
  have h₁:weight v (px^4*T-N^2-r.map ι*px*N)≤n:=by
   have h:=(add v L (s.map ι*px^2)).trans (max_le hl
    (show weight v (s.map ι*px^2)≤n by
     rw[prod,xpow,mul_one];exact hs.trans (le_max_right ..)))
   simpa only[L,sub_add_cancel] using h
  have h:=(add v (px^4*T-N^2-r.map ι*px*N) (r.map ι*px*N)).trans
   (max_le h₁ (show weight v (r.map ι*px*N)≤n by
    rw[prod,prod,hx,mul_one]
    exact(mul_le_of_le_one_left zero_le hr).trans (le_max_left ..)))
  simpa only[sub_add_cancel] using h
 have h₀:1≤n:=le_max_right ..
 have h₁:weight v N≤n:=le_max_left ..
 have h₂:n≤n^2:=by rw[sq];exact le_mul_of_one_le_left zero_le h₀
 have he':weight v (N^2)=weight v N ^2:=by rw[sq,prod,sq]
 refine⟨?_,?_,htL⟩
 · have h:=(add v (px^4*T-N^2) (N^2)).trans (max_le (hv'.trans h₂)
    (he'.le.trans ((sq_le_sq₀ zero_le zero_le).mpr h₁)))
   rw[sub_add_cancel,prod,xpow,one_mul] at h
   exact h
 · have h:=sub v (px^4*T) (px^4*T-N^2)
   rw[sub_sub_cancel,prod,xpow,one_mul,he'] at h
   exact h.trans (max_le_max le_rfl hv')

theorem weighted_low(hv:∀c:K,v (ι c)≤1)
  (he:T*(px^4*T-N^2-r.map ι*px*N-s.map ι*px^2)=a.map ι*N+b.map ι*px)(ht:1<weight v T):
  let L:=px^4*T-N^2-r.map ι*px*N-s.map ι*px^2
  1<weight v N∧weight v L<1∧weight v L*weight v N≤1:=by
 obtain⟨hx,hy,hz⟩:=bound v hv he ht.le
 have hn:1<weight v N:=by
  by_contra! h
  rw[max_eq_right h,one_pow] at hx
  exact ht.not_ge hx
 rw[max_eq_left hn.le] at hy hz
 have hn':0<weight v N:=zero_lt_one.trans hn
 have hlt:weight v N<weight v N^2:=by
  rw[sq];exact lt_mul_of_one_lt_left hn' hn
 have ht₂:weight v N^2≤weight v T:=(le_max_iff.mp hy).resolve_right hlt.not_ge
 have h:=(mul_le_mul_of_nonneg_right ht₂ zero_le).trans hz
 rw[sq,mul_assoc] at h
 have hz':=le_of_mul_le_mul_left (h.trans (mul_one _).symm.le) hn'
 rw[mul_comm] at hz'
 exact⟨hn,lt_of_not_ge fun hge=>
  hn.not_ge ((le_mul_of_one_le_left zero_le hge).trans hz'),hz'⟩

private theorem isolate{y:E}(hy:¬ IsAlgebraic K y):
  ∃R:ValuationSubring E,
   (∀x:E,IsAlgebraic K x→R.valuation x≤1)∧1<R.valuation y:=by
 have ht:y∉(integralClosure K E).toSubring:=
  fun h=>hy ((show IsIntegral K y from h).isAlgebraic)
 obtain⟨R,hr,hn⟩:=Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn ht
 refine⟨R,?_,lt_of_not_ge fun hh=>hn ((R.valuation_le_one_iff _).mp hh)⟩
 intro x h
 exact(R.valuation_le_one_iff _).mpr (hr (show x∈(integralClosure K E).toSubring
  from h.isIntegral))

theorem pole(hT:T≠0)(hN:¬∀i,IsAlgebraic K (N.coeff i))
  (he:T*(px^4*T-N^2-r.map ι*px*N-s.map ι*px^2)=a.map ι*N+b.map ι*px):
  ∃R:ValuationSubring E,
   (∀c:K,R.valuation (ι c)≤1)∧1<weight R.valuation T:=by
 have ht:¬ ∀i,IsAlgebraic K (T.coeff i):=by
  intro h
  obtain⟨i,hi⟩:=not_forall.mp hN
  obtain⟨R,hr,hn⟩:=isolate hi
  let v:=R.valuation
  have hv (x:K):v (ι x)≤1:=hr _ (isAlgebraic_algebraMap x)
  have hh:1<weight v N:=hn.trans_le (coeff_le v N i)
  have ht₀:1≤weight v T:=by
   let c:=T.leadingCoeff
   have hc:c≠0:=leadingCoeff_ne_zero.mpr hT
   have h':v c⁻¹≤1:=hr _ (h T.natDegree).inv
   have h₀:=mul_le_mul_of_nonneg_right h' (zero_le:0≤v c)
   rw[←map_mul,inv_mul_cancel₀ hc,map_one,one_mul] at h₀
   exact h₀.trans (coeff_le v T T.natDegree)
  have ht₁:weight v T≤1:=upper v fun j=>hr _ (h j)
  have hh':=(bound v hv he ht₀).2.1
  rw[max_eq_left hh.le,max_eq_right (ht₁.trans hh.le),sq] at hh'
  exact(lt_mul_of_one_lt_left (zero_lt_one.trans hh) hh).not_ge hh'
 obtain⟨i,hi⟩:=not_forall.mp ht
 obtain⟨R,hr,hn⟩:=isolate hi
 exact⟨R,fun c=>hr _ (isAlgebraic_algebraMap c),hn.trans_le (coeff_le _ T i)⟩
end Aster71.Plane.Quad.Singularity.Roof
end
end
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 4096
noncomputable section
namespace Aster71.Plane.Quad.Singularity
open Polynomial Finset
variable{K E Γ:Type} [Field K][Field E][Algebra K E][LinearOrderedCommGroupWithZero Γ]
local notation "ι" => algebraMap K E
local notation "px" => Polynomial.X

namespace Roof
variable(v:Valuation E Γ){N T:Polynomial E}{r s a b:Polynomial K}

private theorem impossible{A U D H L₀ L₁ L₂ L₄ r₀ r₁ r₃ s₀ s₂:E}
  (ha:A≠0)(ht:v (H*A)≤1)
  (hr₁:v r₁≤1)(hr₃:v r₃≤1)(hs:v s₀=1)(hs₂:v s₂≤1)
  (h₀:v L₀<1)(h₁:v L₁*v D≤1)(h₂:v L₂<1)(h₄:v L₄<1)
  (l₀:L₀= -A^2)(l₁:L₁= -(r₀*A))
  (l₂:L₂= -(2*A*U+r₁*A+s₀))
  (l₄:L₄=H-U^2-(r₀*D+r₁*U+r₃*A)-s₂):False:=by
 have ha':0<v A:=pos_of_ne_zero ((map_ne_zero v).mpr ha)
 have ha₁:v A<1:=by
  rw[l₀,v.map_neg,map_pow] at h₀
  exact(sq_lt_sq₀ zero_le zero_le).mp (by simpa using h₀)
 have huv:1≤v A*v U:=by
  by_contra! hh
  have htw:v (2:E)≤1:=by
   simpa[one_add_one_eq_two] using v.map_add 1 1
  have hx:v (2*A*U+r₁*A)<1:=by
   apply lt_of_le_of_lt (v.map_add ..)
   rw[map_mul,map_mul,map_mul,mul_assoc]
   exact max_lt ((mul_le_of_le_one_left zero_le htw).trans_lt hh)
    ((mul_le_of_le_one_left zero_le hr₁).trans_lt ha₁)
  rw[l₂,v.map_neg,v.map_add_eq_of_lt_right (hx.trans_eq hs.symm),hs] at h₂
  exact lt_irrefl _ h₂
 have hu:1<v U:=by
  by_contra! hn
  exact ha₁.not_ge (huv.trans (mul_le_of_le_one_right zero_le hn))
 have hH:v H≤v U:=by
  rw[map_mul,mul_comm] at ht
  exact le_of_mul_le_mul_left (ht.trans huv) ha'
 have hdr:v (r₀*D)≤v U:=by
  rw[l₁,v.map_neg,map_mul,mul_comm (v r₀),mul_assoc] at h₁
  rw[map_mul]
  exact le_of_mul_le_mul_left (h₁.trans huv) ha'
 have he:U^2=H-(r₀*D+r₁*U+r₃*A)-s₂-L₄:=by rw[l₄];ring
 have hx:v (r₀*D+r₁*U+r₃*A)≤v U:=by
  apply(v.map_add ..).trans
  rw[map_mul v r₃]
  apply max_le _ ((mul_le_of_le_one_left zero_le hr₃).trans (ha₁.trans hu).le)
  apply(v.map_add ..).trans
  rw[map_mul v r₁]
  exact max_le hdr (mul_le_of_le_one_left zero_le hr₁)
 have ht':v (U^2)≤v U:=by
  rw[he]
  exact(v.map_sub ..).trans (max_le ((v.map_sub ..).trans (max_le
   ((v.map_sub ..).trans (max_le hH hx)) (hs₂.trans hu.le))) (h₄.trans hu).le)
 rw[sq,map_mul] at ht'
 exact(lt_mul_of_one_lt_left (zero_lt_one.trans hu) hu).not_ge ht'

theorem initial_zero(hT:T≠0)(hN:¬∀i,IsAlgebraic K (N.coeff i))
  (hN₀:N.coeff 0≠0)(hN₁:N.coeff 1=0)
  (hN₄:N.coeff 4=0)
  (he:T*(px^4*T-N^2-r.map ι*px*N-s.map ι*px^2)=a.map ι*N+b.map ι*px):
  s.coeff 0=0:=by
 by_contra hn
 obtain⟨R,hv,ht⟩:=pole hT hN he
 let f:=R.valuation
 let L:=px^4*T-N^2-r.map ι*px*N-s.map ι*px^2
 obtain⟨hn₁,hL,hLN⟩:=weighted_low f hv he ht
 have hs (i):f (L.coeff i)<1:=(coeff_le f L i).trans_lt hL
 have hl₀:L.coeff 0= -(N.coeff 0)^2:=by
  simp[L,Polynomial.coeff_mul,sq,Polynomial.coeff_X_pow]
 have hq:T.coeff 0*N.coeff 0= -ι (a.coeff 0):=by
  have hh:=congrArg (fun P:Polynomial E=>P.coeff 0) he
  change (T*L).coeff 0=_ at hh
  have hzero (P Q:Polynomial E):
    (P*Q).coeff 0=P.coeff 0*Q.coeff 0:=by simp[Polynomial.coeff_mul]
  simp only[hzero,hl₀,coeff_add,Polynomial.coeff_map,coeff_X_zero,mul_zero,add_zero] at hh
  apply mul_right_cancel₀ hN₀
  linear_combination -hh
 have ht':f (T.coeff 0*N.coeff 0)≤1:=by
  rw[hq,f.map_neg]
  exact hv _
 have h₁:=(mul_le_mul (coeff_le f L 1) (coeff_le f N 3) zero_le zero_le).trans hLN
 refine impossible f hN₀ ht' (hv (r.coeff 1)) (hv (r.coeff 3))
  (constants₀ f hv hn) (hv (s.coeff 2)) (hs 0) h₁ (hs 2) (hs 4) hl₀
  (r₀:=ι (r.coeff 0)) (U:=N.coeff 2) ?_ ?_ ?_ <;>
  simp[L,sq,coeff_sub,coeff_X_pow_mul',coeff_mul_X_pow',coeff_X,coeff_mul,
   Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
   Finset.sum_range_succ,hN₁,hN₄,Polynomial.coeff_X_pow]<;>ring
end Aster71.Plane.Quad.Singularity.Roof
end
end
set_option maxHeartbeats 1250000
set_option maxRecDepth 4096
noncomputable section
namespace Aster71.Plane.Quad.Singularity
open Polynomial
variable{K E:Type} [Field K][Field E][Algebra K E]
local notation "ι" => algebraMap K E
local notation "px" => Polynomial.X


/-- At a simple pole the constant term of the translated quadratic
in the second derivative must vanish. -/
theorem single_deg[Infinite K][CharP E 2130706433]{U G:Polynomial E}{u w a b:Polynomial K} 
  (hu:U.coeff 0≠0)
  (hg:G≠0)(hg₀:G.coeff 0=0)(hB:G.coeff 1=0→ ∃B:K,U.coeff 1=ι B)
  (htr:¬ ∀i,IsAlgebraic K (U.coeff i))
  (hR:(G-px*U*U.derivative).natDegree≤ max (1+2+U.natDegree) (2*1+4))
  (hu':u.natDegree≤2)(hw:w.natDegree≤4)(ha:a.natDegree≤5)
  (hb:b.natDegree≤7)(hU30:U.natDegree≤30)
  (he:G*(G-C (1:E)*U^2-u.map ι*px^1*U-w.map ι*px^(2*1)) =
   px^(3*1+1)*(a.map ι*U+b.map ι*px^1)):
  G.coeff 1=0∧G.coeff 2=0 ∧
  U.coeff 1^2+ι (u.coeff 0)*U.coeff 1+ι (w.coeff 0)=0:=by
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
 have h₂:=X_pow_dvd_iff.mp hdv 2 (by decide)
 refine⟨h₁,h₂,?_⟩
 obtain⟨B,hB⟩:=hB h₁
 let N:=U-C (ι B)*px
 have hN₀:N.coeff 0≠0:=by simpa[N] using hu
 have hN₁:N.coeff 1=0:=by simp[N,hB]
 have hN₄:N.coeff 4=0:=by
  simp[N,coeff_X,coeff_eq_zero_of_natDegree_lt (show U.natDegree<4 by omega)]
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
 have ht:(w+u*C B+(C B)^2).coeff 0=0:=by
  apply Roof.initial_zero (r:=u+2*C B) (a:=a) (b:=b+a*C B) hn hN hN₀ hN₁ hN₄
  simp only[Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,
   Polynomial.map_ofNat,N,←hT]
  dsimp only[L] at hh
  linear_combination hh
 have he':=congrArg ι ht
 simp only[coeff_add,c₀,sq,coeff_C_zero,map_add,map_zero,map_mul] at he'
 rw[hB]
 linear_combination he'
