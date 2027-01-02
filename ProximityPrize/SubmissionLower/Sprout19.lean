import ProximityPrize.SubmissionLower.Arc021
import Mathlib.Tactic
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1400000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI.nFt
open Finset Polynomial
open scoped Classical
variable{k:Type} [Field k]{α β:k}{n i j t r m d w:ℕ}
local notation "Form₄" => ahI k
local notation "T" => Polynomial (ahI k)
local notation "cc" => MvPolynomial.C (σ:=Fin 4) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Fin 4)
section Separated
variable{S:Type} [CommRing S]
/-- Evaluation on infinitely many scalars detects a polynomial even in an
infinitesimal neighbourhood.  The coefficient ring may have zero divisors. -/
theorem ajq(φ:k →+* S)(P:Polynomial S)(B:Set k)(hb:B.Infinite)
  (h:∀a∈B,P.eval (φ a)=0):P=0:=by
 nontriviality S
 obtain⟨a,ha⟩:=hb.nonempty
 obtain⟨Q,hq⟩:=(dvd_iff_isRoot.mpr (show P.IsRoot (φ a) from h a ha))
 by_cases hn:Q=0
 · rw[hq,hn,mul_zero]
 have lt:Q.natDegree<P.natDegree:=by
  rw[hq,(monic_X_sub_C _).natDegree_mul' hn,natDegree_X_sub_C]
  omega
 have h' (b:k) (hb:b∈B \ {a}):Q.eval (φ b)=0:=by
  have hv:=h b hb.1
  rw[hq,eval_mul,eval_sub,eval_X,eval_C,←map_sub] at hv
  have hne:b≠a:=hb.2
  exact((isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne)).map φ).mul_right_eq_zero.mp hv
 exact absurd (ajq φ Q _ (hb.diff (Set.finite_singleton a)) h') hn
termination_by P.natDegree
theorem uKw[Infinite k](φ:k →+* S){P:Polynomial S}{a:S}
  (h:∀b:S,a∣P.eval b):C a∣P:=by
 let I:=Ideal.span ({a}:Set S)
 let π:=Ideal.Quotient.mk I
 have him:P.map π=0:=by
  refine ajq (π.comp φ) _ Set.univ Set.infinite_univ (fun b _=> ?_)
  change (P.map π).eval (π (φ b))=0
  rw[eval_map,eval₂_at_apply]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (h _))
 apply(C_dvd_iff_dvd_coeff ..).mpr
 intro i
 have hi:=congrArg (fun x:Polynomial (S ⧸ I)=>x.coeff i) him
 rw[coeff_map,coeff_zero] at hi
 exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hi)
end Separated
def top(α:k):T:=C (xx 3)+C (aGg α)*Polynomial.X
def mWl(α β:k):T →+* T:=
 eval₂RingHom (C.comp (aHn α β).toRingHom) (-24*top α)
theorem uKx(α β:k)(F:Form₄):mWl α β (C F)=C (aHn α β F):=by
 simp[mWl]
theorem uKy(α β:k):mWl α β Polynomial.X= -24*top α:=by simp[mWl]
def Flat(α β:k)(m:ℕ)(P:T):=C (aGg α^m)∣mWl α β P
theorem flat_iff[Infinite k]{P:T}:
  Flat α β m P↔ ∀y,aGg α^m∣eval y (mWl α β P):=by
 constructor
 · intro h y
   have he:=map_dvd (evalRingHom y) (show C (aGg α^m)∣mWl α β P from h)
   simpa using he
 · exact uKw ((cc).comp (C:k →+* Polynomial k))
end aaa.adI.nFt
end
