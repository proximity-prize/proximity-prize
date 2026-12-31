import ProximityPrize.SubmissionLower.Arc010
import Mathlib.Algebra.Group.Pointwise.Set.Finite
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.DivisionRing
set_option linter.all false

set_option Elab.async false

private theorem Dp{p:Prop}(h:p:=by decide):p:=h
set_option autoImplicit false
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
section
set_option autoImplicit false
set_option linter.unusedSectionVars false

/- AsterOrigin71 -/
section
/-! Passing from the shifted primitive pair to normalized rational data. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial Finset ProximityPrize.Benchmark Koala73.Geometry Koala73.Protocol
open scoped Classical

variable{E F:Type} [Field E][Field F]{d:Derivation ℤ E E}
 {φ:MvPolynomial (Fin 4) E →+* F}{δ:Derivation ℤ F F}{M:Motion E (Fin 4)}
 {n a k x s:ℕ}{w:Fin 4→ℕ}{r:Rate}{u:E}{ι:K →+* E}

variable{f:Family}{b:f.Basis}

variable{χ:K →+* F}{z v:F}{P Q A B:Polynomial F}

theorem shifted_value(ρ:E →+* F)(ι:K →+* E)(u:E)(P:Polynomial K):
  eval 0 ((translate ι u P).map ρ)=eval (ρ u) (P.map (ρ.comp ι)):=by
 rw[translate,map_taylor,taylor_eval,zero_add,Polynomial.map_map]

theorem back_value(ρ:E →+* F)(u:E)(z:F)(P:Polynomial F):
  eval (ρ u) (back ρ u z P)=z*eval 0 P:=by
 rw[back_eval,sub_self,map_zero]

theorem back_coprime(h:IsCoprime P Q)(ρ:E →+* F)(u:E)(hz:z≠0):
  IsCoprime (back ρ u z P) (back ρ u z Q):=by
 obtain⟨x,y,he⟩:=h.map (taylorAlgHom (-(ρ u))).toRingHom
 change x*taylor _ P+y*taylor _ Q=1 at he
 refine⟨C z⁻¹*x,C z⁻¹*y,?_⟩
 rw[back,back,mul_mul_mul_comm,mul_mul_mul_comm (C z⁻¹) y,
  ←map_mul,inv_mul_cancel₀ hz,map_one,one_mul,one_mul,he]

theorem back_ne(ρ:E →+* F)(u:E)(hz:z≠0)(hp:P≠0):
  back ρ u z P≠0:=
 mul_ne_zero (C_ne_zero.mpr hz)
  ((map_ne_zero_iff (taylorAlgHom (-(ρ u))) (taylorEquiv (-(ρ u))).injective).mpr hp)

theorem mix_unit(b:f.Basis)(h:IsCoprime A B)
  (hf:∀i,χ (P1.node i)≠v)
  (hv:eval v (b.mixP χ A B)=z*eval v (b.mixQ χ A B)):
  eval v (b.mixQ χ A B)≠0:=by
 have hh:eval v (b.P.map χ)*eval v (b.S.map χ) -
   eval v (b.Q.map χ)*eval v (b.R.map χ)≠0:=by
  rw[←eval_mul,←eval_mul,←eval_sub,←Polynomial.map_mul,←Polynomial.map_mul,
   ←Polynomial.map_sub,b.det,locator,Polynomial.map_prod,eval_prod]
  exact prod_ne_zero_iff.mpr fun i _=>by
   rw[Polynomial.map_sub,map_X,map_C,eval_sub,eval_X,eval_C]
   exact sub_ne_zero.mpr (hf i).symm
 intro hq
 rw[hq,mul_zero] at hv
 simp only[Duo.mixP,Duo.mixQ,eval_add,eval_mul] at hv hq
 have ha:eval v A=0:=by
  apply mul_left_cancel₀ hh
  rw[mul_zero]
  linear_combination eval v (b.S.map χ)*hv-eval v (b.R.map χ)*hq
 have hb:eval v B=0:=by
  apply mul_left_cancel₀ hh
  rw[mul_zero]
  linear_combination eval v (b.P.map χ)*hq-eval v (b.Q.map χ)*hv
 obtain⟨x,y,he⟩:=h
 have he':=congrArg (eval v) he
 rw[eval_add,eval_mul,eval_mul,ha,hb,mul_zero,mul_zero,zero_add,eval_one] at he'
 exact zero_ne_one he'

end Aster71
end
end

/- AsterOriginValue71 -/
section
/-! The normalized pair satisfies the value equation; its denominator is a unit at the center. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial Finset ProximityPrize.Benchmark Koala73.Geometry Koala73.Protocol
open scoped Classical

variable{E F:Type} [Field E][Field F]{d:Derivation ℤ E E}
 {φ:MvPolynomial (Fin 4) E →+* F}{δ:Derivation ℤ F F}{M:Motion E (Fin 4)}
 {n a k x s:ℕ}{w:Fin 4→ℕ}{r:Rate}{u:E}{ι:K →+* E}

variable{f:Family}{b:f.Basis}

variable{χ:K →+* F}{z v:F}{P Q A B:Polynomial F}

namespace Reconstruction
variable(h:Reconstruction φ b ι u M d n x)

def num:=b.mixP ((baseMap φ).comp ι) h.A h.B
def den:=b.mixQ ((baseMap φ).comp ι) h.A h.B

theorem normalizer:h.pair.A.leadingCoeff⁻¹≠0:=
 inv_ne_zero (leadingCoeff_ne_zero.mpr h.pair.nonzeroA)

theorem coprime:IsCoprime h.A h.B:=
 back_coprime h.pair.gcd _ _ h.normalizer

theorem neA:h.A≠0:=back_ne _ _ h.normalizer h.pair.nonzeroA

theorem neB:h.B≠0:=back_ne _ _ h.normalizer h.pair.nonzeroB

theorem value(hf:∀i,nodeAt ι u i≠0)(hn:0<n):
  eval (baseMap φ u) h.num=φ (MvPolynomial.X M.value)*eval (baseMap φ u) h.den:=by
 have hh:=b.source_generic ι u hf (φ:=φ)
  (ρ:=baseMap φ) (G:=M.flow d) (fun _=>rfl) h.orbit.denom
  (by rw[Motion.flow];exact h.moving) hn
 obtain⟨G,hG⟩:=h.pair.contact
 have hc:=congrArg (eval (0:F)) hG
 unfold row at hc
 rw[eval_add,eval_mul,eval_mul,eval_mul,eval_pow,eval_X,zero_pow hn.ne',zero_mul,
  hh.left,hh.right] at hc
 change (eval 0 ((translate ι u b.P).map (baseMap φ)) -
  φ (MvPolynomial.X M.value)*eval 0 ((translate ι u b.Q).map (baseMap φ)))*eval 0 h.pair.A +
  (eval 0 ((translate ι u b.R).map (baseMap φ)) -
  φ (MvPolynomial.X M.value)*eval 0 ((translate ι u b.S).map (baseMap φ)))*eval 0 h.pair.B=0 at hc
 simp only[shifted_value] at hc
 simp only[num,den,Duo.mixP,Duo.mixQ,eval_add,eval_mul,A,B,back_value]
 linear_combination h.pair.A.leadingCoeff⁻¹*hc

theorem unit(hf:∀i,nodeAt ι u i≠0)(hn:0<n):
  eval (baseMap φ u) h.den≠0:=by
 apply mix_unit _ h.coprime _ (h.value hf hn)
 intro i he
 apply hf i
 exact sub_eq_zero.mpr ((baseMap φ).injective he)

theorem constMap(hc:∀a,d (ι a)=0):
  ∀a,h.deriv (((baseMap φ).comp ι) a)=0:=by
 intro a
 have he:h.deriv (baseMap φ (ι a))=baseMap φ (d (ι a)):=h.orbit.base _
 rw[RingHom.comp_apply,he,hc,map_zero]

theorem constants(hc:∀a,d (ι a)=0)(hu:d u=1):
  coeffDer h.deriv h.num=0∧coeffDer h.deriv h.den=0:=by
 obtain⟨ha,hb⟩:=h.fixed hu
 constructor<;>simp only[num,den,Duo.mixP,Duo.mixQ,map_add,Derivation.leibniz,ha,hb,
  coeffDer_map _ (h.constMap hc),smul_zero,zero_add]

end Reconstruction
end Aster71
end
end

/- AsterPhysical71 -/
section
/-! Bounds on the normalized physical polynomials, before clearing the jet denominators. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial Finset ProximityPrize.Benchmark Koala73.Geometry Koala73.Protocol
open scoped Classical

variable{E F:Type} [Field E][Field F]{d:Derivation ℤ E E}
 {φ:MvPolynomial (Fin 4) E →+* F}{δ:Derivation ℤ F F}{M:Motion E (Fin 4)}
 {n a k x s:ℕ}{w:Fin 4→ℕ}{r:Rate}{u:E}{ι:K →+* E}

variable{f:Family}{b:f.Basis}

variable{χ:K →+* F}{z v:F}{P Q A B:Polynomial F}

structure Physical(δ:Derivation ℤ F F) (v z:F) (P Q:Polynomial F):Prop where
 deriv:δ v=1
 left:coeffDer δ P=0
 right:coeffDer δ Q=0
 live:eval v Q≠0
 value:eval v P=z*eval v Q
 num:P.natDegree≤234368
 den:Q.natDegree≤102332

namespace Reconstruction
variable(h:Reconstruction φ b ι u M d n x)

theorem pair_deg:
  h.A.natDegree=h.pair.A.natDegree∧h.B.natDegree=h.pair.B.natDegree:=
 ⟨back_degree _ _ h.normalizer _,back_degree _ _ h.normalizer _⟩

theorem fit(hx:x≤37236):Fit 132080 234368 h.num h.den:=by
 let g:=b.lift ((baseMap φ).comp ι)
 apply g.fitL.combine g.fitR h.A h.B
 · change b.a+h.A.natDegree≤_
   rw[h.pair_deg.1]
   have:=b.leftSize
   have:=h.pair.capA
   have:=h.upper
   omega
 · change b.b+h.B.natDegree≤_
   rw[h.pair_deg.2]
   have:=b.rightSize
   have:=h.pair.capB
   have:=h.upper
   omega

theorem physical(hc:∀a,d (ι a)=0)(hu:d u=1)
  (hf:∀i,nodeAt ι u i≠0)(hn:0<n)(hx:x≤37236):
  Physical h.deriv (baseMap φ u) (φ (MvPolynomial.X M.value)) h.num h.den:=by
 obtain⟨ha,hb⟩:=h.constants hc hu
 have hq:=h.unit hf hn
 have hz:h.den≠0:=fun he=>hq (by rw[he,eval_zero])
 have hh:=(h.fit hx).den.resolve_left hz
 exact⟨h.center hu,ha,hb,hq,h.value hf hn,(h.fit hx).num,by omega⟩

end Reconstruction
end Aster71
end
end

/- AsterRawJet71 -/
section
/-! Denominator powers for the ordinary derivatives of the rational trajectory. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial Finset ProximityPrize.Benchmark Koala73.Geometry Koala73.Protocol
open scoped Classical

variable{E F:Type} [Field E][Field F]{d:Derivation ℤ E E}
 {φ:MvPolynomial (Fin 4) E →+* F}{δ:Derivation ℤ F F}{M:Motion E (Fin 4)}
 {n a k x s:ℕ}{w:Fin 4→ℕ}{r:Rate}{u:E}{ι:K →+* E}

variable{f:Family}{b:f.Basis}

variable{χ:K →+* F}{z v:F}{P Q A B:Polynomial F}

variable{i j:ℕ}

def rawJet(P Q:Polynomial F):ℕ→ Polynomial F
 | 0=>P
 | i+1=>Q*derivative (rawJet P Q i)-C (i+1:F)*derivative Q*rawJet P Q i

theorem const_derivative(h:coeffDer δ P=0):
  coeffDer δ (derivative P)=0:=by
 ext i
 have h':δ (P.coeff (i+1))=0:=by rw[←coeffDer_coeff,h,coeff_zero]
 rw[coeffDer_coeff,coeff_derivative,Derivation.leibniz,h']
 simp

theorem const_eval(hv:δ v=1)(h:coeffDer δ P=0):
  δ (eval v P)=eval v (derivative P):=by
 have hh:=congrArg (fun q:Polynomial F=>q.coeff 0) (translate_sweep hv P)
 rw[sweep_coeff,taylor_coeff_zero,Nat.cast_zero,zero_add,one_mul,
  taylor_coeff_one,h] at hh
 simpa using sub_eq_zero.mp (show δ (eval v P)-eval v (derivative P)=0 by simpa using hh)

theorem rawJet_fixed(hP:coeffDer δ P=0)(hQ:coeffDer δ Q=0)(i:ℕ):
  coeffDer δ (rawJet P Q i)=0:=by
 induction i with
 | zero=>exact hP
 | succ i ih=>
  rw[rawJet,map_sub,Derivation.leibniz,Derivation.leibniz,Derivation.leibniz,
   hQ,const_derivative ih,ih,const_derivative hQ,coeffDer_C]
  simp

theorem rawJet_degree(hp:P.natDegree≤234368)(hq:Q.natDegree≤102332)
  (i:ℕ):(rawJet P Q i).natDegree≤132080+(i+1)*102332:=by
 induction i with
 | zero=>exact hp.trans Dp
 | succ i ih=>
  rw[rawJet,Nat.succ_mul]
  apply(natDegree_sub_le ..).trans
  have hd:=natDegree_derivative_le (rawJet P Q i)
  have he:=natDegree_derivative_le Q
  apply max_le
  · exact(natDegree_mul_le ..).trans (by omega)
  · exact(natDegree_mul_le ..).trans ((Nat.add_le_add_right (natDegree_C_mul_le ..) _).trans
     (by omega))

theorem rawJet_value(h:Physical δ v z P Q)(i:ℕ):
  eval v (rawJet P Q i)=(δ^[i] z)*(eval v Q)^(i+1):=by
 induction i with
 | zero=>rw[rawJet,pow_one,Function.iterate_zero_apply,h.value]
 | succ i ih=>
  have he:=congrArg δ ih
  rw[const_eval h.deriv (rawJet_fixed h.left h.right i),Derivation.leibniz,
   Derivation.leibniz_pow,const_eval h.deriv h.right,smul_eq_mul,nsmul_eq_mul,
   smul_eq_mul,smul_eq_mul,Nat.succ_sub_one] at he
  rw[rawJet,eval_sub,eval_mul,eval_mul,eval_mul,eval_C,he,ih,Function.iterate_succ_apply']
  push_cast
  ring

end Aster71
end
end

/- AsterFreshJet71 -/
section
/-! Rational jets at the independent center. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial Finset
open scoped Classical Pointwise

variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}{x y:F}

variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}{a b:H}
 {σ:Type}{φ:MvPolynomial σ E →+* F}{ψ:MvPolynomial σ E →+* H}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}

def newJet(H:Type)[Field H][Algebra (Polynomial F) H]
  (P Q:Polynomial F)(i:ℕ):=
 algebraMap (Polynomial F) H (rawJet P Q i)/algebraMap (Polynomial F) H Q^(i+1)

theorem rawJet_map(ρ:F →+* H)(P Q:Polynomial F)(i:ℕ):
  (rawJet P Q i).map ρ=rawJet (P.map ρ) (Q.map ρ) i:=by
 induction i with
 | zero=>rfl
 | succ i ih=>
  rw[rawJet,rawJet,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_mul,
   Polynomial.map_mul,map_C,map_add,map_one,map_natCast,←derivative_map,←derivative_map,ih]

theorem fresh_eval(P:Polynomial F):
  eval (κ Polynomial.X) (P.map (lifted H))=κ P:=by
 induction P using Polynomial.induction_on' with
 | add p q hp hq=>rw[Polynomial.map_add,eval_add,hp,hq,map_add]
 | monomial n a=>
  rw[←C_mul_X_pow_eq_monomial,Polynomial.map_mul,map_C,Polynomial.map_pow,
   map_X,eval_mul,eval_C,eval_X_pow,map_mul,map_pow]
  rfl

theorem Physical.new_live(h:Physical δ₀ v x P Q):κ Q≠0:=
 (map_ne_zero_iff κ (IsFractionRing.injective ..)).mpr fun he=>
  h.live (by rw[he,eval_zero])

theorem Physical.fresh_trajectory(h:Physical δ₀ v x P Q)(hd:NaturalDeriv F δ):
  Physical δ (κ Polynomial.X) (κ P/κ Q) (P.map (lifted H)) (Q.map (lifted H)):=by
 refine⟨hd.var,coeffDer_map _ hd.constant _,coeffDer_map _ hd.constant _,
  ?_,?_,(natDegree_map_le ..).trans h.num,(natDegree_map_le ..).trans h.den⟩
 · rw[fresh_eval]
   exact h.new_live
 · rw[fresh_eval,fresh_eval,div_mul_cancel₀ _ h.new_live]

theorem Physical.new_value(h:Physical δ₀ v x P Q)(hd:NaturalDeriv F δ)(i:ℕ):
  newJet H P Q i=δ^[i] (κ P/κ Q):=by
 have hh:=rawJet_value (h.fresh_trajectory hd) i
 rw[←rawJet_map,fresh_eval,fresh_eval] at hh
 exact(div_eq_iff (pow_ne_zero _ h.new_live)).mpr hh

theorem Physical.same_jet(h:Physical δ₀ v x P Q)(i:ℕ):
  Same v (δ₀^[i] x) (newJet H P Q i):=by
 refine⟨rawJet P Q i,Q^(i+1),?_,?_,?_⟩
 · rw[eval_pow]
   exact pow_ne_zero _ h.live
 · rw[eval_pow]
   exact rawJet_value h i
 · rw[newJet,map_pow,div_mul_cancel₀ _ (pow_ne_zero _ h.new_live)]

end Aster71
end
end

/- AsterClearing71 -/
section
/-! Clearing powers of the rational denominator tracks physical height independently of jet index. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial Finset
open scoped Classical Pointwise

variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}{x y:F}

variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}{a b:H}
 {σ:Type}{φ:MvPolynomial σ E →+* F}{ψ:MvPolynomial σ E →+* H}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}

variable{l t:ℕ}

def Cleared(δ₀:Derivation ℤ F F)(v:F)(Q:Polynomial F)(n g:ℕ)
  (x:F)(a:H):=
 ∃R:Polynomial F,coeffDer δ₀ R=0∧R.natDegree≤g+n*102332 ∧
  eval v R=x*(eval v Q)^n∧κ R=a*(κ Q)^n

namespace Cleared

theorem mono(h:Cleared δ₀ v Q n i x a)(hi:i≤j):
  Cleared δ₀ v Q n j x a:=by
 obtain⟨R,hR,hg,hx,ha⟩:=h
 exact⟨R,hR,by omega,hx,ha⟩

theorem one:Cleared δ₀ v Q 0 0 1 (1:H):=⟨1,by simp,by simp,by simp,by simp⟩

theorem zero:Cleared δ₀ v Q n i 0 (0:H):=⟨0,by simp,by simp,by simp,by simp⟩

theorem mul(h:Cleared δ₀ v Q n i x a)(g:Cleared δ₀ v Q m j y b):
  Cleared δ₀ v Q (n+m) (i+j) (x*y) (a*b):=by
 obtain⟨R,hR,hg,hx,ha⟩:=h
 obtain⟨S,hS,hs,hy,hb⟩:=g
 refine⟨R*S,by rw[Derivation.leibniz,hR,hS,smul_zero,smul_zero,zero_add],
  (natDegree_mul_le ..).trans (by rw[add_mul];omega),?_,?_⟩
 · rw[eval_mul,hx,hy,pow_add,mul_mul_mul_comm]
 · rw[map_mul,ha,hb,pow_add,mul_mul_mul_comm]

theorem add(h:Cleared δ₀ v Q n i x a)(g:Cleared δ₀ v Q n i y b):
  Cleared δ₀ v Q n i (x+y) (a+b):=by
 obtain⟨R,hR,hg,hx,ha⟩:=h
 obtain⟨S,hS,hs,hy,hb⟩:=g
 refine⟨R+S,by rw[map_add,hR,hS,zero_add],natDegree_add_le_of_degree_le hg hs,?_,?_⟩
 · rw[eval_add,hx,hy,add_mul]
 · rw[map_add,ha,hb,add_mul]

theorem pad(h:Cleared δ₀ v Q n i x a)(hn:n≤ m)
  (hQ:coeffDer δ₀ Q=0)(hd:Q.natDegree≤102332):
  Cleared δ₀ v Q m i x a:=by
 have hu:Cleared δ₀ v Q 1 0 1 (1:H):=⟨Q,hQ,by omega,by simp,by simp⟩
 induction hn with
 | refl=>exact h
 | step _ ih=>simpa using ih.mul hu

theorem pow(h:Cleared δ₀ v Q n i x a)(l:ℕ):
  Cleared δ₀ v Q (l*n) (l*i) (x^l) (a^l):=by
 induction l with
 | zero=>rw[zero_mul,zero_mul,pow_zero,pow_zero];exact one
 | succ l ih=>rw[Nat.succ_mul,Nat.succ_mul,pow_succ,pow_succ];exact ih.mul h

theorem prod{s:Finset σ}{X₀:σ→F}{X₁:σ→H}{r g:σ→ℕ}
  (h:∀i∈s,Cleared δ₀ v Q (r i) (g i) (X₀ i) (X₁ i)):
  Cleared δ₀ v Q (∑i∈s,r i) (∑i∈s,g i) (∏i∈s,X₀ i) (∏i∈s,X₁ i):=by
 induction s using Finset.induction_on with
 | empty=>simpa using (one (δ₀:=δ₀) (v:=v) (Q:=Q) (H:=H))
 | @insert i s hi ih=>
  rw[sum_insert hi,sum_insert hi,prod_insert hi,prod_insert hi]
  exact(h _ (mem_insert_self ..)).mul (ih fun j hj=>h j (mem_insert_of_mem hj))

theorem sum{s:Finset σ}{X₀:σ→F}{X₁:σ→H}
  (h:∀i∈s,Cleared δ₀ v Q n j (X₀ i) (X₁ i)):
  Cleared δ₀ v Q n j (∑i∈s,X₀ i) (∑i∈s,X₁ i):=by
 induction s using Finset.induction_on with
 | empty=>rw[sum_empty,sum_empty];exact zero
 | @insert i s hi ih=>
  rw[sum_insert hi,sum_insert hi]
  exact(h _ (mem_insert_self ..)).add (ih fun j hj=>h j (mem_insert_of_mem hj))

end Cleared
end Aster71
end
end

/- AsterClearTerms71 -/
section
/-! Clearing a whole physical law term by term. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial Finset Koala73.Geometry
open scoped Classical Pointwise

variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}{x y:F}

variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}{a b:H}
 {σ:Type}{φ:MvPolynomial σ E →+* F}{ψ:MvPolynomial σ E →+* H}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}

variable{r:σ→ℕ}{N g:ℕ}

theorem Physical.jet_cleared(h:Physical δ₀ v x P Q)(i:ℕ):
  Cleared δ₀ v Q (i+1) 132080 (δ₀^[i] x) (newJet H P Q i):=
 ⟨rawJet P Q i,rawJet_fixed h.left h.right _,rawJet_degree h.num h.den _,
  rawJet_value h _,(div_mul_cancel₀ _ (pow_ne_zero _ h.new_live)).symm⟩

theorem Cleared.continue_value(h:Cleared δ₀ v Q N g x a)
  (hv:δ₀ v=1)(hq:Q≠0)(hn:∀i<g+N*102332,(i+1:F)≠0)
  (hx:x=0):a=0:=by
 obtain⟨R,hR,hd,he,ha⟩:=h
 rw[hx,zero_mul] at he
 rw[const_zero hv hR (fun i hi=>hn i (hi.trans_le hd)) he,map_zero] at ha
 exact(mul_eq_zero.mp ha.symm).resolve_right
  (pow_ne_zero _ ((map_ne_zero_iff κ (IsFractionRing.injective ..)).mpr hq))

theorem clear_product[Fintype σ]
  (hc:∀j,Cleared δ₀ v Q (r j+1) 132080
   (φ (MvPolynomial.X j)) (ψ (MvPolynomial.X j)))(a:σ →₀ ℕ):
  Cleared δ₀ v Q (a.degree+Finsupp.weight r a) (132080*a.degree)
   (φ (∏j,MvPolynomial.X j^a j)) (ψ (∏j,MvPolynomial.X j^a j)):=by
 rw[map_prod,map_prod]
 simp_rw [map_pow]
 have h:=Cleared.prod (s:=univ) (fun j _=>(hc j).pow (a j))
 have he:a.degree= ∑j,a j:=by
  rw[Finsupp.degree_eq_weight_one,Finsupp.weight_eq_sum]
  simp
 rw[Finsupp.weight_eq_sum,he]
 simp only[mul_add,mul_one,sum_add_distrib,←sum_mul] at h
 rw[add_comm,mul_comm 132080]
 exact h

def Height(t g:ℕ)(R:MvPolynomial σ (Polynomial k)):=
 ∀a∈R.support,(R.coeff a).natDegree+t*a.degree≤g

def Sheet(r:σ→ℕ)(N g:ℕ)(R:MvPolynomial σ (Polynomial k)):=
 Height 132080 g R∧ ∀a∈R.support,a.degree+Finsupp.weight r a≤N

theorem clear_terms[Fintype σ]{R:MvPolynomial σ (Polynomial k)}
  (hc:∀p:Polynomial k,Cleared δ₀ v Q 0 p.natDegree
   (φ (MvPolynomial.C (ν p))) (ψ (MvPolynomial.C (ν p))))
  (hv:∀j,Cleared δ₀ v Q (r j+1) 132080
   (φ (MvPolynomial.X j)) (ψ (MvPolynomial.X j)))
  (hQ:coeffDer δ₀ Q=0)(hd:Q.natDegree≤102332)
  (h:Sheet r N g R):
  Cleared δ₀ v Q N g (φ (MvPolynomial.map ν R)) (ψ (MvPolynomial.map ν R)):=by
 rw[MvPolynomial.as_sum R,map_sum,map_sum,map_sum]
 refine Cleared.sum fun a ha=> ?_
 rw[MvPolynomial.map_monomial,MvPolynomial.monomial_eq,Finsupp.prod_fintype _ _ (by simp),
  map_mul,map_mul]
 have he:=(hc (R.coeff a)).mul (clear_product hv a)
 rw[zero_add] at he
 exact(he.mono (h.1 a ha)).pad (h.2 a ha) hQ hd

end Aster71
end
end

/- AsterNewPoint71 -/
section
/-! A fresh rational point specializes to the original jet, and every short
physical equation at the original jet holds at the fresh point. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}{x y:F}

variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}

local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s:ℕ}

def newPoint(E H:Type)[Field E][Field H][Algebra (Polynomial F) H][Algebra E H]
  (P Q:Polynomial F):MvPolynomial Coord E →ₐ[E] H:=
 MvPolynomial.aeval (fun i:Coord=>newJet H P Q i)

structure OldPoint(k:Type) [Field k] [Algebra k F] [Algebra (Polynomial k) E]
  (φ:MvPolynomial Coord E →+* F)(δ₀:Derivation ℤ F F)(P Q:Polynomial F):Prop where
 old:Physical δ₀ (baseMap φ (algebraMap (Polynomial k) E Polynomial.X))
  (φ (MvPolynomial.X 0)) P Q
 scale:∀a:k,baseMap φ (lifted E a)=algebraMap k F a
 fixed:∀a:k,δ₀ (algebraMap k F a)=0
 jets:∀i:Coord,φ (MvPolynomial.X i)=δ₀^[i.val] (φ (MvPolynomial.X 0))

variable[Algebra E H][Algebra k F]
variable(h:OldPoint k φ δ₀ P Q)(hf:Fresh k F E H)

theorem newPoint_var(P Q:Polynomial F)(i:Coord):
  newPoint E H P Q (MvPolynomial.X i)=newJet H P Q i:=by
 rw[newPoint,MvPolynomial.aeval_X]

include h hf in
theorem OldPoint.specialize:
  RingHom.ker (newPoint E H P Q).toRingHom≤RingHom.ker φ:=by
 refine same_prime (v:=baseMap φ (ν Polynomial.X)) (fun a=> ?_) (fun i=> ?_)
 · change Same _ _ (newPoint E H P Q (MvPolynomial.C a))
   rw[show newPoint E H P Q (MvPolynomial.C a)=algebraMap E H a from
    (newPoint E H P Q).commutes _]
   exact hf.same (baseMap φ) h.scale a
 · change Same _ _ (newPoint E H P Q (MvPolynomial.X i))
   rw[h.jets i,newPoint_var]
   exact h.old.same_jet i

include h hf in
theorem OldPoint.lift(R:MvPolynomial Coord (Polynomial k))
  (hR:Sheet Fin.val N g R)(hs:φ (MvPolynomial.map ν R)=0)
  (hn:∀i<g+N*102332,(i+1:F)≠0):
  newPoint E H P Q (MvPolynomial.map ν R)=0:=by
 have hq:Q≠0:=fun hh=>h.old.live (by rw[hh,eval_zero])
 refine Cleared.continue_value (clear_terms (φ:=φ)
  (ψ:=(newPoint E H P Q).toRingHom) ?_ ?_ h.old.right h.old.den hR)
  h.old.deriv hq hn hs
 · intro p
   refine⟨p.map (algebraMap k F),coeffDer_map _ h.fixed _,?_,?_,?_⟩
   · exact(natDegree_map_le ..).trans (by omega)
   · rw[pow_zero,mul_one,same_map (baseMap φ) h.scale]
     rfl
   · rw[pow_zero,mul_one,←hf]
     exact((newPoint E H P Q).commutes _).symm
 · intro j
   change Cleared _ _ _ _ _ _ (newPoint E H P Q (MvPolynomial.X j))
   rw[h.jets j,newPoint_var]
   exact h.old.jet_cleared _

end Aster71
end
end

/- AsterJetOrbit71 -/
section
/-! On a regular hypersurface the lower three velocity equations determine
the remaining differential equation. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}{x y:F}

variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}

local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s:ℕ}

variable{R:MvPolynomial Coord E}

theorem scalar_next(d:Derivation ℤ E E)(R:MvPolynomial Coord E)
  (i:Coord)(hi:i<3):
  (scalarMotion d R).v i=(scalarMotion d R).D*MvPolynomial.X ⟨i.val+1,by omega⟩:=by
 simp only[scalarMotion,Implicit.motion,Implicit.W,ite_eq_right hi.ne,sub_zero,after,
  dite_eq_left hi,mul_assoc]

theorem Orbit.lower(h:Orbit φ (scalarMotion d R) d δ₀):
  ∀i:Coord,φ (MvPolynomial.X i)=δ₀^[i.val] (φ (MvPolynomial.X 0)):=by
 have he (i:Coord) (hi:i<3):
   φ (MvPolynomial.X ⟨i.val+1,by omega⟩)=δ₀ (φ (MvPolynomial.X i)):=by
  have hh:=h.coeff (MvPolynomial.X i)
  rw[Motion.differential,dr_X,scalar_next _ _ i hi,map_mul] at hh
  exact mul_left_cancel₀ h.denom hh
 intro i
 fin_cases i
 · rfl
 · exact he 0 Dp
 · exact(he 1 Dp).trans (congrArg δ₀ (he 0 Dp))
 · exact(he 2 Dp).trans (congrArg δ₀
    ((he 1 Dp).trans (congrArg δ₀ (he 0 Dp))))

theorem last_velocity(hd:∀c,δ (ψ (C c))=ψ (C (d c)))
  (hv:∀i:Coord,i<3→ψ (M.v i)=ψ M.D*δ (ψ (MvPolynomial.X i)))
  (R:MvPolynomial Coord E):
  ψ (M.differential d R)-ψ M.D*δ (ψ R) =
   (ψ (M.v 3)-ψ M.D*δ (ψ (MvPolynomial.X 3)))*ψ (pderiv 3 R):=by
 induction R using MvPolynomial.induction_on with
 | C c=>rw[Motion.differential,dr_C,map_mul,hd,pderiv_C,map_zero,mul_zero,sub_self]
 | add p q hp hq=>
  simp only[map_add]
  linear_combination hp+hq
 | mul_X p i hp=>
  have hi:ψ (M.differential d (MvPolynomial.X i))-ψ M.D*δ (ψ (MvPolynomial.X i)) =
    (ψ (M.v 3)-ψ M.D*δ (ψ (MvPolynomial.X 3)))*ψ (pderiv 3 (MvPolynomial.X i)):=by
   rw[Motion.differential,dr_X]
   by_cases he:i=3
   · subst i;rw[pderiv_X_self,map_one,mul_one]
   rw[pderiv_X_of_ne he,map_zero,mul_zero,hv i (by omega),sub_self]
  simp only[Derivation.leibniz,smul_eq_mul,map_add,map_mul]
  linear_combination ψ p*hi+ψ (MvPolynomial.X i)*hp

theorem orbit_last(hd:∀c,δ (ψ (C c))=ψ (C (d c)))
  (hv:∀i:Coord,i<3→ψ (M.v i)=ψ M.D*δ (ψ (MvPolynomial.X i)))
  (hq:ψ R=0)(hp:ψ (pderiv 3 R)≠0)(hM:M.differential d R=0)
  (hD:ψ M.D≠0)(hr:M.differential d M.D=M.D*M.R):Orbit ψ M d δ:=by
 have hh:=last_velocity hd hv R
 rw[hq,hM,map_zero,map_zero,mul_zero,sub_zero] at hh
 have he:=(mul_eq_zero.mp hh.symm).resolve_right hp
 have h (p:MvPolynomial Coord E):=last_velocity hd hv p
 have ha (p:MvPolynomial Coord E):ψ (M.differential d p)=ψ M.D*δ (ψ p):=by
  apply sub_eq_zero.mp
  rw[h,he,zero_mul]
 refine⟨ha,hD,mul_left_cancel₀ hD ?_⟩
 rw[←ha,hr,map_mul]

end Aster71
end
end

/- AsterNewOrbit71 -/
section
/-! Scalar jet motions on independent centers. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}{x y:F}

variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}

local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s:ℕ}

variable{R:MvPolynomial Coord E}

variable[Algebra k F][Algebra E H]

theorem OldPoint.orbit(h:OldPoint k φ δ₀ P Q)
  (hf:Fresh k F E H)(he:NaturalDeriv k d)(hd:NaturalDeriv F δ)
  (hR:newPoint E H P Q R=0)(hs:φ (pderiv 3 R)≠0):
  Orbit (newPoint E H P Q).toRingHom (scalarMotion d R) d δ:=by
 let g:=newPoint E H P Q
 have hp:g (pderiv 3 R)≠0:=fun h'=>hs (h.specialize hf h')
 have hD:g (scalarMotion d R).D≠0:=by
  change g (pderiv 3 R*pderiv 3 R)≠0
  rw[map_mul]
  exact mul_ne_zero hp hp
 refine orbit_last ?_ ?_ hR hp (scalar_fixed ..) hD (scalar_rate ..)
 · intro c
   change δ (g (C c))=g (C (d c))
   have hc (a:E):g (C a)=algebraMap E H a:=g.commutes a
   rw[hc,hc,hf.deriv he hd]
 · intro i hi
   change g ((scalarMotion d R).v i)=g (scalarMotion d R).D*δ (g (MvPolynomial.X i))
   rw[scalar_next _ _ i hi,map_mul]
   congr 1
   unfold g
   rw[newPoint_var,newPoint_var,h.old.new_value hd,h.old.new_value hd]
   exact Function.iterate_succ_apply' _ _ _

theorem Reconstruction.old(h:Reconstruction φ b ι (ν Polynomial.X)
  (scalarMotion d R) d n s)(he:NaturalDeriv k d)
  (hc:∀c:k,baseMap φ (lifted E c)=algebraMap k F c)
  (hc':∀a,d (ι a)=0)(hf:∀i,nodeAt ι (ν Polynomial.X) i≠0)
  (hn:0<n)(hs:s≤37236):
  OldPoint k φ h.deriv h.num h.den:=by
 refine⟨h.physical hc' he.var hf hn hs,hc,?_,h.orbit.lower⟩
 intro c
 have hd:h.deriv (baseMap φ (lifted E c)) =
   baseMap φ (d (lifted E c)):=h.orbit.base _
 rw[←hc,hd,he.constant,map_zero]

end Aster71
end
end

/- AsterStaticPair71 -/
section
/-! A normalized polynomial pair at an arbitrary independent center. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}

variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}

local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}

variable{A B:Polynomial H}{χ:K →+* H}{z w:H}

structure FixedPair(δ:Derivation ℤ H H) (b:f.Basis) (A B:Polynomial H) (y:ℕ):Prop where
 neA:A≠0
 neB:B≠0
 coprime:IsCoprime A B
 capA:A.natDegree≤y+b.d
 capB:B.natDegree+b.d≤y
 full:A.natDegree=y+b.d∨B.natDegree+b.d=y
 left:coeffDer δ A=0
 right:coeffDer δ B=0

theorem Reconstruction.mapped_pair(h:Reconstruction φ b ι u M d n s)
  (hd:NaturalDeriv F δ):
  FixedPair δ b (h.A.map (lifted H)) (h.B.map (lifted H)) h.size:=by
 let ρ:Polynomial F →+* Polynomial H:=mapRingHom (lifted H)
 have ha:(h.A.map (lifted H)).natDegree=h.pair.A.natDegree:=
  (natDegree_map_eq_of_injective (lifted H (F:=F)).injective h.A).trans h.pair_deg.1
 have hb:(h.B.map (lifted H)).natDegree=h.pair.B.natDegree:=
  (natDegree_map_eq_of_injective (lifted H (F:=F)).injective h.B).trans h.pair_deg.2
 exact⟨(Polynomial.map_ne_zero h.neA),(Polynomial.map_ne_zero h.neB),
  h.coprime.map ρ,ha.trans_le h.pair.capA,by rw[hb];exact h.pair.capB,
  by rw[ha,hb];exact h.pair.full,
  coeffDer_map _ hd.constant _,coeffDer_map _ hd.constant _⟩

theorem FixedPair.candidate(h:FixedPair δ b A B y)
  (r:Orbit ψ M d δ)
  (hc:∀a,d (ι a)=0)(hu:d u=1)
  (hchar:∀i,i+1<n→(i+1:E)≠0)
  (hf:∀i,nodeAt ι u i≠0)
  (hm:∀a,ψ (MvPolynomial.X M.value)≠baseMap ψ a)
  (hn:0<n)
  (he:eval (baseMap ψ u) (b.mixP ((baseMap ψ).comp ι) A B) =
   ψ (MvPolynomial.X M.value)*eval (baseMap ψ u) (b.mixQ ((baseMap ψ).comp ι) A B)):
  ∃p:ProjectivePair ψ b ι u (unwind ψ M.D (M.flow d) n) y n,
   p.A=taylor (baseMap ψ u) A∧p.B=taylor (baseMap ψ u) B:=by
 let T:=taylorAlgHom (baseMap ψ u)
 have hd:δ (baseMap ψ u)=1:=by
  have h':δ (baseMap ψ u)=baseMap ψ (d u):=r.base _
  rw[h',hu,map_one]
 have hi:Function.Injective T:=(taylorEquiv _).injective
 have hT (P:Polynomial H):(T P).natDegree=P.natDegree:=natDegree_taylor ..
 refine⟨⟨T A,T B,(map_ne_zero_iff _ hi).mpr h.neA,(map_ne_zero_iff _ hi).mpr h.neB,
  h.coprime.map T.toRingHom,(hT _).trans_le h.capA,
  by rw[hT];exact h.capB,by rw[hT,hT];exact h.full,?_⟩,rfl,rfl⟩
 have horizontal (P:Polynomial H) (hP:coeffDer δ P=0):
   Horizontal δ (n-1) (T P):=by
  apply Horizontal.of_zero
  change sweep δ (taylor _ P)=0
  rw[translate_sweep hd,hP,map_zero]
 have hh:=((r.horizontal_row hc hu hchar b.P b.Q).mul (horizontal _ h.left)).add
  ((r.horizontal_row hc hu hchar b.R b.S).mul (horizontal _ h.right))
 have hl:∀i<n-1,(i+1:H)≠0:=by
  intro i hi
  simpa only[map_add,map_natCast,map_one] using
   (map_ne_zero_iff (baseMap ψ) (baseMap ψ).injective).mpr (hchar i (by omega))
 have h₀:=b.source_generic ι u hf (φ:=ψ) (ρ:=baseMap ψ) (G:=M.flow d)
  (fun _=>rfl) r.denom (by rw[Motion.flow];exact hm) hn
 have hc':=hh.extend_order
 rw[Nat.sub_add_cancel hn] at hc'
 refine hc' ?_ hl
 unfold row
 rw[coeff_zero_eq_eval_zero,eval_add,eval_mul,eval_mul,h₀.left,h₀.right]
 have ht (P:Polynomial H):eval 0 (T P)=eval (baseMap ψ u) P:=by
  change eval _ (taylor _ _)=_
  rw[taylor_eval,zero_add]
 have hP:eval 0 ((b.shift ι u).P.map (baseMap ψ)) =
   eval (baseMap ψ u) (b.P.map ((baseMap ψ).comp ι)):=shifted_value (baseMap ψ) ι u b.P
 have hQ:eval 0 ((b.shift ι u).Q.map (baseMap ψ)) =
   eval (baseMap ψ u) (b.Q.map ((baseMap ψ).comp ι)):=shifted_value (baseMap ψ) ι u b.Q
 have hR:eval 0 ((b.shift ι u).R.map (baseMap ψ)) =
   eval (baseMap ψ u) (b.R.map ((baseMap ψ).comp ι)):=shifted_value (baseMap ψ) ι u b.R
 have hS:eval 0 ((b.shift ι u).S.map (baseMap ψ)) =
   eval (baseMap ψ u) (b.S.map ((baseMap ψ).comp ι)):=shifted_value (baseMap ψ) ι u b.S
 simp only[ht,Motion.flow,hP,hQ,hR,hS]
 simp only[Duo.mixP,Duo.mixQ,eval_add,eval_mul] at he
 linear_combination he

end Aster71
end
end

/- AsterContinued71 -/
section
/-! A fixed rational trajectory has the block coefficient bound at the fresh center. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}

variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}

local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}

variable{A B:Polynomial H}{χ:K →+* H}{z w:H}

variable{r:Rate}{W:Coord→ℕ}{l:ℕ}

structure Continued(ψ:MvPolynomial Coord E →+* H) (b:f.Basis)
  (ι:K →+* E)(u:E)(M:Motion E Coord)(d:Derivation ℤ E E)
  (A B:Polynomial H)(y n:ℕ):Prop where
 denom:ψ M.D≠0
 moving:∀a,ψ (MvPolynomial.X M.value)≠baseMap ψ a
 fresh:∀i,nodeAt ι u i≠0
 pair:∃p:ProjectivePair ψ b ι u (unwind ψ M.D (M.flow d) n) y n,
   p.A=taylor (baseMap ψ u) A∧p.B=taylor (baseMap ψ u) B

theorem Continued.block [Infinite E] (g : Continued ψ b ι u M d A B y n)
    (hr : r.Valid b.d) (hk : l = 1000000)
    (hx : y < r.x) (hn : 2*r.x+l ≤ n) (hs : M.Small W s) :
    ∃ v : H, v ≠ 0 ∧ ∀ (a : Fin l → Bool) (j : Fin l → ℕ),
      Fits ψ W (l*(51000*s)) (v * ∏ i,(if a i then A else B).coeff (j i)) := by
  obtain ⟨p,hA,hB⟩ := g.pair
  have hd : b.d ≤ y := (Nat.le_add_left ..).trans p.capB
  have hk' : 0 < l := by omega
  have hm : 2*y+l ≤ n := by omega
  let e : (Fin (2*y+l) ⊕ Fin l) ≃ Col (y+b.d+l) (y-b.d+l) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_sum,Fintype.card_sum]
                              simp only [Fintype.card_fin];omega)
  have hh := b.source_generic ι u g.fresh (φ:=ψ) (ρ:=baseMap ψ) (G:=M.flow d)
    (fun _ => rfl) g.denom (by rw [Motion.flow];exact g.moving) (by omega : 0<n)
  let J := Classical.choice (p.common hh.coeff hh.presents hh.liveL
    rfl (by omega) rfl hm hm hk' e)
  have hc := b.source_budget (G:=M.flow d) (n:=n) ι u hs.denom (fun _ _ => hs.flow d _)
  obtain ⟨v,hv,he⟩ := J.back hc hs.denom rfl (by omega) rfl hd hm u one_ne_zero
  refine ⟨v,hv,fun a j => ?_⟩
  obtain ⟨Q,hQ,hq⟩ := he a j
  simp only [hA,hB,back,taylor_taylor,neg_add_cancel,taylor_zero,map_one,one_mul] at hq
  exact ⟨Q,hQ.mono (hr.block hk hd hx _),hq⟩

end Aster71
end
end

/- AsterContinueCheck71 -/
section
/-! A rational trajectory keeps the shifted determinant singular at the fresh center. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}

variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}

local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}

variable{A B:Polynomial H}{χ:K →+* H}{z w:H}

variable{r:Rate}{W:Coord→ℕ}{l:ℕ}

theorem Primitive.singular{V W:Polynomial H}(p:Primitive V W t y n)
  (hy:y<s)(hn:2*s≤n):
  (square V W (s+t) (s-t)).det=0:=by
 have hb:=p.capB
 let v:=Sum.elim (toFn (s+t) p.A) (toFn (s-t) p.B)
 have ha:leftPoly v=p.A:=
  ofFn_comp_toFn_eq_id_of_natDegree_lt (p.capA.trans_lt (Nat.add_lt_add_right hy _))
 have hh:rightPoly v=p.B:=
  ofFn_comp_toFn_eq_id_of_natDegree_lt (by omega:p.B.natDegree<s-t)
 refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨v,?_,?_⟩
 · intro hv
   rw[hv] at ha
   exact p.nonzeroA (by simpa[leftPoly] using ha.symm)
 rw[square_kernel,ha,hh]
 exact dvd_trans (pow_dvd_pow _ (by omega)) p.contact

theorem Continued.singular (g:Continued ψ b ι u M d A B y n)
  (hy:y<s) (hn:2*s≤n) :
  ψ (M.check d b ι u n s)=0:=by
 obtain ⟨p,hA,hB⟩:=g.pair
 have hd:=p.capB
 have hh:=b.source_generic ι u g.fresh (φ:=ψ) (ρ:=baseMap ψ) (G:=M.flow d)
  (fun _ => rfl) g.denom (by rw [Motion.flow];exact g.moving) (by omega:0<n)
 exact (hh.presents.square_zero (by omega:s+b.d+(s-b.d)≤n)).mpr (p.singular hy hn)

end Aster71
end
end

/- AsterTransport71 -/
section
/-! Transport of the rational trajectory without field extensions of the old prime. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}

variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}

local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}

variable{A B:Polynomial H}{χ:K →+* H}{z w:H}

variable{r:Rate}{W:Coord→ℕ}{l:ℕ}

variable[Algebra E H][Algebra k F]
 {θ:MvPolynomial Coord E →ₐ[E] H}{κ₀:K →+* k}

theorem base_is(θ:MvPolynomial Coord E →ₐ[E] H):
  baseMap θ.toRingHom=algebraMap E H:=RingHom.ext fun x=>θ.commutes x

theorem Fresh.const_map(h:Fresh k F E H)
  (hc:∀c:k,baseMap φ (lifted E c)=algebraMap k F c)
  (hi:ι=(lifted E).comp κ₀):
  (algebraMap E H).comp ι=(lifted H).comp ((baseMap φ).comp ι):=by
 subst ι
 ext a
 change algebraMap E H (ν (C (κ₀ a)))=lifted H (baseMap φ (lifted E (κ₀ a)))
 rw[hc,h,map_C];rfl

theorem Fresh.mix(h:Fresh k F E H)(ρ:E →+* F)
  (hi:(algebraMap E H).comp ι=(lifted H).comp (ρ.comp ι))
  (R S:Polynomial K)(A B:Polynomial F):
  eval (algebraMap E H (ν Polynomial.X))
   (R.map ((algebraMap E H).comp ι)*A.map (lifted H) +
    S.map ((algebraMap E H).comp ι)*B.map (lifted H)) =
   κ (R.map (ρ.comp ι)*A+S.map (ρ.comp ι)*B):=by
 rw[h,map_X,hi]
 conv_rhs=>rw[←fresh_eval]
 simp only[Polynomial.map_add,Polynomial.map_mul,Polynomial.map_map]

theorem Reconstruction.fresh_value
  (g:Reconstruction φ b ι (ν Polynomial.X) M d n s)
  (h:Fresh k F E H)
  (hc:∀c:k,baseMap φ (lifted E c)=algebraMap k F c)
  (hi:ι=(lifted E).comp κ₀)
  (hQ:κ g.den≠0)
  (hθ:θ (MvPolynomial.X M.value)=κ g.num/κ g.den):
  eval (baseMap θ.toRingHom (ν Polynomial.X))
   (b.mixP ((baseMap θ.toRingHom).comp ι) (g.A.map (lifted H)) (g.B.map (lifted H))) =
  θ.toRingHom (MvPolynomial.X M.value) *
   eval (baseMap θ.toRingHom (ν Polynomial.X))
   (b.mixQ ((baseMap θ.toRingHom).comp ι) (g.A.map (lifted H)) (g.B.map (lifted H))):=by
 rw[base_is,Duo.mixP,Duo.mixQ,h.mix _ (h.const_map hc hi),h.mix _ (h.const_map hc hi)]
 exact(div_mul_cancel₀ _ hQ).symm.trans (congrArg (· * κ g.den) hθ.symm)

theorem Reconstruction.continued
  (g:Reconstruction φ b ι (ν Polynomial.X) M d n s)
  (h:Fresh k F E H)
  (hc:∀c:k,baseMap φ (lifted E c)=algebraMap k F c)
  (hi:ι=(lifted E).comp κ₀)
  (he:NaturalDeriv k d)(hd:NaturalDeriv F δ)
  (hf:∀i,nodeAt ι (ν Polynomial.X) i≠0)(hn:0<n)
  (hchar:∀i,i+1<n→(i+1:E)≠0)
  (hor:Orbit θ.toRingHom M d δ)
  (hker:RingHom.ker θ.toRingHom≤RingHom.ker φ)
  (hθ:θ (MvPolynomial.X M.value)=κ g.num/κ g.den):
  Continued θ.toRingHom b ι (ν Polynomial.X) M d
   (g.A.map (lifted H)) (g.B.map (lifted H)) g.size n:=by
 have hm (a:E):θ.toRingHom (MvPolynomial.X M.value)≠baseMap θ.toRingHom a:=by
  intro hh
  apply g.moving a
  have hr:MvPolynomial.X M.value-MvPolynomial.C a∈RingHom.ker θ.toRingHom:=by
   rw[RingHom.mem_ker,map_sub]
   exact sub_eq_zero.mpr hh
  have hh':=RingHom.mem_ker.mp (hker hr)
  rw[map_sub] at hh'
  exact sub_eq_zero.mp hh'
 have hQ:κ g.den≠0:=
  (map_ne_zero_iff κ (IsFractionRing.injective ..)).mpr fun h'=>
   g.unit hf hn (by rw[h',eval_zero])
 have hι (a:K):d (ι a)=0:=by rw[hi,RingHom.comp_apply,he.constant]
 exact⟨hor.denom,hm,hf,(g.mapped_pair hd).candidate hor hι he.var hchar hf hm hn
  (g.fresh_value h hc hi hQ hθ)⟩

end Aster71
end
end

/- AsterStretch71 -/
section
/-! Scalar extension to the rational functions of an independent indeterminate. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial Finset Module
open scoped Classical Pointwise

variable{E F:Type} [Field E][Field F][Algebra E F]{s:Set F}
 {V:Submodule E F}{n m i j:ℕ}{x y:F}

variable{L H:Type} [Field L][Field H][Algebra (Polynomial E) L]
 [IsFractionRing (Polynomial E) L][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H][Algebra L H]{I J:Type}

local notation "ν" => algebraMap (Polynomial E) L
local notation "κ" => algebraMap (Polynomial F) H
local notation "λ₀" => algebraMap L H

namespace Fresh
variable(h:Fresh E F L H)

include h in
theorem scalar(a:E):lifted H (algebraMap E F a)=λ₀ (ν (C a)):=by
 rw[h,map_C]
 rfl

include h in
theorem span(s:Set F):
  stretch L H (Submodule.span E s)=Submodule.span L (lifted H '' s):=by
 apply le_antisymm
 · rw[stretch,Submodule.span_le]
   rintro _ ⟨x,hx,rfl⟩
   change x∈Submodule.span E s at hx
   change lifted H x∈Submodule.span L (lifted H '' s)
   induction hx using Submodule.span_induction with
   | mem y hy=>exact Submodule.subset_span ⟨y,hy,rfl⟩
   | zero=>rw[map_zero];exact zero_mem _
   | add _ _ _ _ hu hv=>rw[map_add];exact add_mem hu hv
   | smul r y _ hy=>
    rw[Algebra.smul_def,map_mul,h.scalar,←Algebra.smul_def]
    exact Submodule.smul_mem _ _ hy
 · exact Submodule.span_mono (Set.image_mono (Submodule.subset_span (R:=E)))

include h in
theorem power(s:Set F)(n:ℕ):
  stretch L H ((Submodule.span E s)^n)=(Submodule.span L (lifted H '' s))^n:=by
 rw[Submodule.span_pow,Submodule.span_pow,h.span,Set.image_pow]

theorem basis[FiniteDimensional E V]:
  ∃v:Fin (finrank E V)→F,LinearIndependent E v ∧
   Submodule.span E (Set.range v)=V:=by
 let b:=Module.finBasis E V
 refine⟨V.subtype ∘ b,b.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr V.subtype_injective),?_⟩
 rw[Set.range_comp,←Submodule.map_span,b.span_eq,Submodule.map_subtype_top]

include h in
theorem rank[FiniteDimensional E V]:
  finrank L (stretch L H V)=finrank E V:=by
 obtain⟨v,hv,he⟩:=basis (V:=V)
 conv_lhs=>rw[←he,h.span,←Set.range_comp,finrank_span_eq_card (h.independent hv),Fintype.card_fin]

include h in
theorem finite[FiniteDimensional E V]:FiniteDimensional L (stretch L H V):=by
 obtain⟨v,hv,he⟩:=basis (V:=V)
 rw[←he,h.span]
 exact FiniteDimensional.span_of_finite L ((Set.finite_range v).image _)

end Fresh
end Aster71
end
end

/- AsterFreshClear71 -/
section
/-! Simultaneous denominator removal for a finite family from the extended space. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial Finset Module
open scoped Classical Pointwise

variable{E F:Type} [Field E][Field F][Algebra E F]{s:Set F}
 {V:Submodule E F}{n m i j:ℕ}{x y:F}

variable{L H:Type} [Field L][Field H][Algebra (Polynomial E) L]
 [IsFractionRing (Polynomial E) L][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H][Algebra L H]{I J:Type}

local notation "ν" => algebraMap (Polynomial E) L
local notation "κ" => algebraMap (Polynomial F) H
local notation "λ₀" => algebraMap L H

namespace Fresh
variable(h:Fresh E F L H)

include h in
theorem clear[Finite I][FiniteDimensional E V]{v:I→H}
  (hv:∀i,v i∈stretch L H V):
  ∃d:L,d≠0∧ ∃p:I→ Polynomial F,
   (∀i l,(p i).coeff l∈V)∧(∀i,κ (p i)=λ₀ d*v i):=by
 obtain⟨w,hw,he⟩:=basis (V:=V)
 have h' (i:I):=(Submodule.mem_span_range_iff_exists_fun L).mp
  (show v i∈Submodule.span L (Set.range (lifted H ∘ w)) by
   rw[Set.range_comp,←h.span,he];exact hv i)
 choose c hc using h'
 obtain⟨d,hd,p,hp⟩:=clear_scalar (E:=E) (Function.uncurry c)
 refine⟨ν d,hd,fun i=> ∑j,(p (i,j)).map (algebraMap E F)*C (w j),
  fun i l=> ?_,fun i=> ?_⟩
 · rw[finsetSum_coeff]
   refine V.sum_mem fun j _=> ?_
   rw[coeff_mul_C,coeff_map,←Algebra.smul_def]
   exact V.smul_mem _ (by rw[←he];exact Submodule.subset_span ⟨_,rfl⟩)
 · rw[map_sum,←hc i,mul_sum]
   refine sum_congr rfl fun j _=> ?_
   rw[map_mul,←h,hp,map_mul,mul_assoc,Algebra.smul_def]
   rfl

include h in
theorem polynomial_mem{p:Polynomial F}(hp:∀i,p.coeff i∈V):
  κ p∈stretch L H V:=by
 have hX:κ Polynomial.X=λ₀ (ν Polynomial.X):=by rw[h,map_X]
 rw[p.as_sum_range,map_sum]
 apply Submodule.sum_mem
 intro i hi
 rw[←C_mul_X_pow_eq_monomial,map_mul,map_pow,hX,←map_pow,mul_comm,←Algebra.smul_def]
 exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,hp i,rfl⟩)

end Fresh
end Aster71
end
end

/- AsterFiberBound71 -/
section
/-! Any relation among powers of the fixed rational value has leading
coefficient in the preceding layer times its denominator. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial Finset Module
open scoped Classical Pointwise

variable{E F:Type} [Field E][Field F][Algebra E F]{s:Set F}
 {V:Submodule E F}{n m i j:ℕ}{x y:F}

variable{L H:Type} [Field L][Field H][Algebra (Polynomial E) L]
 [IsFractionRing (Polynomial E) L][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H][Algebra L H]{I J:Type}

local notation "ν" => algebraMap (Polynomial E) L
local notation "κ" => algebraMap (Polynomial F) H
local notation "λ₀" => algebraMap L H

namespace Fresh
variable(h:Fresh E F L H)

variable{A B:Polynomial F}{u:H}

theorem table_finite(E:Type)[Field E][Algebra E F]
  (A B:Polynomial F)(n:ℕ):FiniteDimensional E ↥((tableSpace E A B)^n:Submodule E F):=by
 rw[tableSpace,Submodule.span_pow]
 refine FiniteDimensional.span_of_finite E ?_
 induction n with
 | zero=>rw[pow_zero];exact Set.finite_singleton _
 | succ n ih=>rw[pow_succ];exact ih.mul (finite_entries A B)

include h in
theorem leading(h1:1∈tableSpace E A B)(hab:IsCoprime A B)(hb:B≠0)
  (hu:κ B*u=κ A):
  ∃l:ℕ, ∀n≥l, ∀m:ℕ, ∀v:ℕ→H,
   (∀i≤ m,v i∈stretch L H ((tableSpace E A B)^(n+1))) →
   (∑i∈range (m+1),v i*u^i)=0 →
   ∃z∈stretch L H ((tableSpace E A B)^n),v m=κ B*z:=by
 obtain⟨l,hl⟩:=fiber_divide h1
 refine⟨l,fun n hn m v hv he=> ?_⟩
 letI:=table_finite E A B (n+1)
 obtain⟨d,hd,p,hp,hp'⟩:=h.clear (v:=fun i:Fin (m+1)=>v i)
  (fun i=>hv i (Nat.lt_succ_iff.mp i.isLt))
 let P:=ofFn (m+1) p
 have hm:P.natDegree< m+1:=ofFn_natDegree_lt (by omega) _
 have hv':P.eval₂ κ u=0:=by
  rw[eval₂_eq_sum_range' _ hm]
  have hs:=congrArg (fun x=>λ₀ d*x) he
  simp only[mul_sum,mul_zero] at hs
  refine Eq.trans (sum_congr rfl fun i hi=> ?_) hs
  rw[show P.coeff i=p ⟨i,mem_range.mp hi⟩ from ofFn_coeff_eq_val_of_lt p _,
   hp',mul_assoc]
 have hc (i j:ℕ):(P.coeff i).coeff j∈(tableSpace E A B)^(n+1):=by
  by_cases hi:i< m+1
  · rw[show P.coeff i=p ⟨i,hi⟩ from ofFn_coeff_eq_val_of_lt p _]
    exact hp _ _
  rw[coeff_eq_zero_of_natDegree_lt (hm.trans_le (not_lt.mp hi)),coeff_zero]
  exact zero_mem _
 obtain⟨Q,hQ⟩:=line_factor hab hb hu hv'
 rw[hQ] at hc hm
 obtain⟨R,hR,hr⟩:=line_lead hb (Nat.lt_succ_iff.mp hm) (hl _ hn _ hc)
 rw[←hQ,show P.coeff m=p ⟨m,Nat.lt_succ_self m⟩ from ofFn_coeff_eq_val_of_lt p _] at hr
 have hs:κ (p ⟨m,Nat.lt_succ_self m⟩)=λ₀ d*v m:=hp' _
 rw[hr,map_mul] at hs
 refine⟨d⁻¹•κ R,Submodule.smul_mem _ _ (h.polynomial_mem hR),?_⟩
 rw[Algebra.smul_def,map_inv₀,mul_left_comm,hs,
  inv_mul_cancel_left₀ ((map_ne_zero_iff λ₀ λ₀.injective).mpr hd)]

end Fresh
end Aster71
end
end

/- AsterRun71 -/
section
/-! Dimension estimates for consecutive powers of a field element. -/
set_option maxHeartbeats 150000
set_option maxRecDepth 1500
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial Finset Module
open scoped Classical Pointwise

variable{E F:Type} [Field E][Field F][Algebra E F]{s:Set F}
 {V W:Submodule E F}{n m i j:ℕ}{x y:F}

variable{u:F}

def boost(x:F)(V:Submodule E F):Submodule E F:=
 V.map (LinearMap.mul E F x)

theorem boost_iff:y∈boost x V↔ ∃z∈V,x*z=y:=Iff.rfl

theorem boost_mem(x:F)(hy:y∈V):x*y∈boost x V:=boost_iff.mpr ⟨y,hy,rfl⟩

instance boost_finite [FiniteDimensional E V]:FiniteDimensional E (boost x V):=by
 unfold boost
 infer_instance

theorem boost_rank(hx:x≠0)(V:Submodule E F):
  finrank E (boost x V)=finrank E V:=by
 exact(Submodule.equivMapOfInjective (LinearMap.mul E F x) (fun _ _ h=>mul_left_cancel₀ hx h) V).finrank_eq.symm

theorem boost_le[FiniteDimensional E V](x:F):
  finrank E (boost x V)≤finrank E V:=by
 by_cases hx:x=0
 · have hb:boost x V= ⊥ := by simp[boost,hx]
   rw[hb,finrank_bot]
   exact Nat.zero_le _
 exact le_of_eq (boost_rank hx V)

def runSpace(u:F)(V:Submodule E F):ℕ→ Submodule E F
 | 0=> ⊥
 | n+1=>runSpace u V n⊔boost (u^n) V

instance runSpace_finite [FiniteDimensional E V]:FiniteDimensional E (runSpace u V n):=by
 induction n with
 | zero=>rw[runSpace];infer_instance
 | succ n ih=>rw[runSpace];infer_instance

theorem runSpace_mono(u:F)(V:Submodule E F):Monotone (runSpace u V):=
 monotone_nat_of_le_succ fun i=>by rw[runSpace];exact le_sup_left

theorem runSpace_term(hy:y∈V)(hi:i<n):u^i*y∈runSpace u V n:=
 runSpace_mono u V hi (show u^i*y∈runSpace u V (i+1) by
  rw[runSpace];exact Submodule.mem_sup_right (boost_mem _ hy))


theorem runSpace_sum(hx:x∈runSpace u V n):
  ∃v:ℕ→F,(∀i,v i∈V)∧ ∑i∈range n,v i*u^i=x:=by
 induction n generalizing x with
 | zero=>
  rw[runSpace,Submodule.mem_bot] at hx
  exact⟨fun _=>0,fun _=>zero_mem _,by simp[hx]⟩
 | succ n ih=>
  rw[runSpace] at hx
  obtain⟨a,ha,b,hb,rfl⟩:=Submodule.mem_sup.mp hx
  obtain⟨c,hc,rfl⟩:=boost_iff.mp hb
  obtain⟨v,hv,he⟩:=ih ha
  refine⟨fun i=>if i=n then c else v i,fun i=>by dsimp only;split_ifs;exact hc;exact hv _,?_⟩
  dsimp only
  rw[sum_range_succ,ite_eq_left rfl,mul_comm c,←he]
  congr 1
  exact sum_congr rfl fun i hi=>by rw[ite_eq_right (mem_range.mp hi).ne]

end Aster71
end
end

/- AsterRamp71 -/
section
/-! The leading layer bound implies a lower growth rate for every finite run. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial Finset Module
open scoped Classical Pointwise

variable{E F:Type} [Field E][Field F][Algebra E F]{s:Set F}
 {V W:Submodule E F}{n m i j:ℕ}{x y:F}

variable{u:F}

variable{b:F}

def Leading(u b:F)(V W:Submodule E F):=
 ∀m:ℕ, ∀v:ℕ→F,(∀i≤ m,v i∈V) →
  (∑i∈range (m+1),v i*u^i)=0→ ∃z∈W,v m=b*z

theorem Leading.inter(h:Leading u b V W)(n:ℕ):
  runSpace u V n⊓boost (u^n) V≤boost (u^n*b) W:=by
 intro x hx
 obtain⟨v,hv,he⟩:=runSpace_sum hx.1
 obtain⟨y,hy,rfl⟩:=boost_iff.mp hx.2
 have hzero:(∑i∈range (n+1),(if i=n then y else -v i)*u^i)=0:=by
  rw[sum_range_succ,ite_eq_left rfl,mul_comm y]
  have hh:(∑i∈range n,(if i=n then y else -v i)*u^i) =
    -∑i∈range n,v i*u^i:=by
   rw[←sum_neg_distrib]
   exact sum_congr rfl fun i hi=>by rw[ite_eq_right (mem_range.mp hi).ne,neg_mul]
  rw[hh,he,neg_add_cancel]
 obtain⟨z,hz,hz'⟩:=h n (fun i=>if i=n then y else -v i) (fun i _=>by split_ifs;exact hy;exact neg_mem (hv _)) hzero
 rw[ite_eq_left rfl] at hz'
 exact boost_iff.mpr ⟨z,hz,by rw[hz',mul_assoc]⟩

theorem Leading.rank[FiniteDimensional E V][FiniteDimensional E W]
  (h:Leading u b V W)(hu:u≠0)(n:ℕ):
  n*finrank E V≤finrank E (runSpace u V n)+n*finrank E W:=by
 induction n with
 | zero=>simp
 | succ n ih=>
  have hr:=Submodule.finrank_sup_add_finrank_inf_eq (runSpace u V n) (boost (u^n) V)
  have hi:=(Submodule.finrank_mono (h.inter n)).trans (boost_le _)
  rw[boost_rank (pow_ne_zero _ hu)] at hr
  rw[runSpace,Nat.succ_mul,Nat.succ_mul]
  omega

end Aster71
end
end

end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
section
set_option autoImplicit false
set_option linter.unusedSectionVars false

/- AsterRunUpper71 -/
section
/-! Extending runs, bounding consecutive intervals, and quotienting out a finite prefix. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial Finset Module
open scoped Classical Pointwise

variable{E F:Type} [Field E][Field F][Algebra E F]{s:Set F}
 {V W:Submodule E F}{n m i j:ℕ}{x y:F}

variable{u:F}

theorem runSpace_le(h:∀i<n, ∀x∈V,u^i*x∈W):
  runSpace u V n≤W:=by
 induction n with
 | zero=>rw[runSpace];exact bot_le
 | succ n ih=>
  rw[runSpace]
  refine sup_le (ih (fun i hi=>h i (by omega))) ?_
  intro a ha
  obtain⟨x,hx,rfl⟩:=boost_iff.mp ha
  exact h n (by omega) x hx

theorem runSpace_add(u:F)(V:Submodule E F)(m n:ℕ):
  runSpace u V (m+n)≤runSpace u V m⊔boost (u^m) (runSpace u V n):=by
 apply runSpace_le
 intro i hi z hz
 by_cases h:i< m
 · exact Submodule.mem_sup_left (runSpace_term hz h)
 rw[←Nat.add_sub_of_le (not_lt.mp h),pow_add,mul_assoc]
 exact Submodule.mem_sup_right (boost_mem _ (runSpace_term hz (by omega)))

theorem runSpace_bound(u:F)(V:Submodule E F)
  [FiniteDimensional E V](m n:ℕ):
  finrank E (runSpace u V (m+n))≤finrank E (runSpace u V m)+finrank E (runSpace u V n):=by
 have h:=Submodule.finrank_mono (runSpace_add u V m n)
 have hh:=Submodule.finrank_sup_add_finrank_inf_eq (runSpace u V m)
  (boost (u^m) (runSpace u V n))
 have hi:=boost_le (V:=runSpace u V n) (u^m)
 omega

theorem runSpace_mult(u:F)(V:Submodule E F)[FiniteDimensional E V](m n:ℕ):
  finrank E (runSpace u V (m*n))≤ m*finrank E (runSpace u V n):=by
 induction m with
 | zero=>rw[zero_mul,runSpace,finrank_bot,zero_mul]
 | succ m ih=>
  rw[Nat.succ_mul,Nat.succ_mul]
  exact(runSpace_bound u V _ _).trans (Nat.add_le_add_right ih _)

theorem runSpace_next(hx:x∈runSpace u V n):u*x∈runSpace u V (n+1):=by
 obtain⟨v,hv,rfl⟩:=runSpace_sum hx
 rw[mul_sum]
 refine Submodule.sum_mem _ fun i hi=> ?_
 rw[mul_comm (v i),←mul_assoc,←pow_succ']
 exact runSpace_term (hv _) (Nat.succ_lt_succ (mem_range.mp hi))

def Aff(E:Type)[Field E][Algebra E F](u a:F):=
 ∃c d:E,a=algebraMap E F c+algebraMap E F d*u

theorem Aff.step{a:F}(h:Aff E u a)(hx:x∈runSpace u V n):
  a*x∈runSpace u V (n+1):=by
 obtain⟨c,d,rfl⟩:=h
 rw[add_mul,mul_assoc,←Algebra.smul_def,←Algebra.smul_def]
 exact add_mem (Submodule.smul_mem _ _ (runSpace_mono u V (Nat.le_succ _) hx))
  (Submodule.smul_mem _ _ (runSpace_next hx))

theorem Aff.pow_step{a:F}(h:Aff E u a)(hx:x∈runSpace u V n)(m:ℕ):
  a^m*x∈runSpace u V (n+m):=by
 induction m with
 | zero=>simpa using hx
 | succ m ih=>
  rw[pow_succ',mul_assoc]
  exact h.step ih

end Aster71
end
end

/- AsterRunCompare71 -/
section
/-! A fractional-linear coordinate change preserves the asymptotic dimension increment. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial Finset Module
open scoped Classical Pointwise

variable{E F:Type} [Field E][Field F][Algebra E F]{s:Set F}
 {V W:Submodule E F}{n m i j:ℕ}{x y:F}

variable{u:F}

variable{a b z:F}{D:Submodule E F}

theorem runSpace_boost(h:Aff E y a)(h':Aff E y b)(hu:b*u=a)
  (hv:∀w∈V,z*w∈runSpace y W m)(n:ℕ):
  boost (b^n*z) (runSpace u V n)≤runSpace y W (m+n):=by
 let P:=(runSpace y W (m+n)).comap (LinearMap.mul E F (b^n*z))
 suffices hle:runSpace u V n≤P from Submodule.map_le_iff_le_comap.mpr hle
 apply runSpace_le
 intro i hi w hw
 change b^n*z*(u^i*w)∈runSpace y W (m+n)
 have h1:=h'.pow_step (h.pow_step (hv w hw) i) (n-i)
 rw[show m+i+(n-i)=m+n by omega,←hu,mul_pow] at h1
 rw[show b^n*z*(u^i*w)=b^(n-i)*(b^i*u^i*(z*w)) by
  rw[←mul_assoc _ _ (z*w),←mul_assoc _ _ (u^i),←pow_add,Nat.sub_add_cancel hi.le]
  ring]
 exact h1

theorem natural_scale{d a b c:ℕ}(h:(c+1)*a≤c+(c+1)*b+(c+1)*d):
  a≤b+d:=by
 by_contra! ha
 have hi:=Nat.mul_le_mul_left (c+1) ha
 rw[Nat.mul_succ,mul_add] at hi
 omega

theorem Leading.compare[FiniteDimensional E V][FiniteDimensional E W]
  [FiniteDimensional E D]{g:F}(hp:Leading u g V D)(hu:u≠0)
  (h:Aff E y a)(h':Aff E y b)(hbu:b*u=a)(hb:b≠0)
  (hz:z≠0)(hv:∀w∈V,z*w∈runSpace y W m)(q:ℕ):
  q*finrank E V≤finrank E (runSpace y W q)+q*finrank E D:=by
 let c:=finrank E (runSpace y W m)
 let n:=(c+1)*q
 have hl:=hp.rank hu n
 have hi:=Submodule.finrank_mono (runSpace_boost h h' hbu hv n)
 rw[boost_rank (mul_ne_zero (pow_ne_zero _ hb) hz)] at hi
 have hh:=(runSpace_bound y W m n).trans (Nat.add_le_add_left (runSpace_mult y W (c+1) q) c)
 apply natural_scale (c:=c)
 rw[←mul_assoc,←mul_assoc (c+1) q]
 exact hl.trans (Nat.add_le_add_right (hi.trans hh) _)

end Aster71
end
end

/- AsterFree71 -/
section
/-! The coefficient dimension increment is bounded by a short run in the value direction. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial Finset Module
open scoped Classical Pointwise

variable{E F:Type} [Field E][Field F][Algebra E F]{s:Set F}
 {V:Submodule E F}{n m i j:ℕ}{x y:F}

variable{L H:Type} [Field L][Field H][Algebra (Polynomial E) L]
 [IsFractionRing (Polynomial E) L][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H][Algebra L H]{I J:Type}

local notation "ν" => algebraMap (Polynomial E) L
local notation "κ" => algebraMap (Polynomial F) H
local notation "λ₀" => algebraMap L H

namespace Fresh
variable(h:Fresh E F L H)

variable{A B:Polynomial F}{u a b y:H}

include h in
theorem compare(h1:1∈tableSpace E A B)(hab:IsCoprime A B)
  (ha:A≠0)(hb:B≠0)(hu:κ B*u=κ A)
  (h₁:Aff L y a)(h₂:Aff L y b)(he:b*u=a)(hb':b≠0):
  ∃l:ℕ, ∀n≥l, ∀W:Submodule L H,[FiniteDimensional L W] →
   ∀(m q:ℕ) (z:H),z≠0 →
   (∀w∈(Submodule.span L (lifted H '' entries A B))^(n+1),z*w∈runSpace y W m) →
   q*finrank E ↥((tableSpace E A B)^(n+1):Submodule E F)≤finrank L (runSpace y W q) +
   q*finrank E ↥((tableSpace E A B)^n:Submodule E F):=by
 obtain⟨l,hl⟩:=h.leading h1 hab hb hu
 refine⟨l,?_⟩
 intro n hn W _ m q z hz hv
 have hu':u≠0:=by
  intro h'
  rw[h',mul_zero] at hu
  exact(map_ne_zero_iff κ (IsFractionRing.injective ..)).mpr ha hu.symm
 letI:=table_finite E A B n
 letI:=table_finite E A B (n+1)
 letI:=h.finite (V:=((tableSpace E A B)^n:Submodule E F))
 letI:=h.finite (V:=((tableSpace E A B)^(n+1):Submodule E F))
 have hp:Leading u (κ B) (stretch L H ((tableSpace E A B)^(n+1)))
   (stretch L H ((tableSpace E A B)^n)):=hl n hn
 rw[←h.power] at hv
 have hh:=hp.compare hu' h₁ h₂ he hb' hz hv q
 rw[h.rank,h.rank] at hh
 exact hh

end Fresh
end Aster71
end
end

/- AsterImageSpace71 -/
section
/-! The ordinary filtered space is the image of an affine Hilbert layer. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Finset Module Koala73.Geometry MvPolynomial
open scoped Classical Pointwise

variable{E F σ:Type} [Field E][Field F][Algebra E F]
 {φ:MvPolynomial σ E →ₐ[E] F}
 {w:σ→ℕ}{m n q k:ℕ}{x y:F}{i:σ}

def imageSpace(φ:MvPolynomial σ E →ₐ[E] F)(w:σ→ℕ)(m:ℕ):Submodule E F where
 carrier:={x | Fits φ.toRingHom w m x}
 zero_mem':=Fits.zero
 add_mem':=by
  rintro _ _ ⟨p,hp,rfl⟩ ⟨q,hq,rfl⟩
  exact⟨_,hp.add hq,map_add _ _ _⟩
 smul_mem':=by
  rintro c _ ⟨p,hp,rfl⟩
  exact⟨MvPolynomial.C c*p,hp.scal c,by
   rw[map_mul,Algebra.smul_def];exact congrArg (· * φ p) (φ.commutes c)⟩


theorem imageSpace_mul(hx:x∈imageSpace φ w m)(hy:y∈imageSpace φ w n):
  x*y∈imageSpace φ w (m+n):=by
 obtain⟨p,hp,rfl⟩:=hx
 obtain⟨q,hq,rfl⟩:=hy
 exact⟨_,hp.mul hq,map_mul _ _ _⟩

theorem imageSpace_mono(φ:MvPolynomial σ E →ₐ[E] F)(w:σ→ℕ):
  Monotone (imageSpace φ w):=by
 rintro m n h _ ⟨p,hp,rfl⟩
 exact⟨p,hp.mono h,rfl⟩

def ordinaryMap(φ:MvPolynomial σ E →ₐ[E] F)(m:ℕ):
  quotientDegreeLE (RingHom.ker φ.toRingHom) m →ₗ[E] F:=
 (Ideal.Quotient.liftₐ (RingHom.ker φ.toRingHom) φ (fun _ h=>h)).toLinearMap.domRestrict _

theorem ordinary_range(φ:MvPolynomial σ E →ₐ[E] F)(m:ℕ):
  imageSpace φ (fun _=>1) m=LinearMap.range (ordinaryMap φ m):=by
 ext x
 constructor
 · rintro ⟨p,hp,rfl⟩
   exact⟨⟨Ideal.Quotient.mk _ p,mk_mem_quotientDegreeLE (total_of_cap hp)⟩,rfl⟩
 · rintro ⟨⟨v,hv⟩,rfl⟩
   obtain⟨p,hp,rfl⟩:=mem_quotientDegreeLE.mp hv
   exact⟨p,WeightCap.of_total hp,rfl⟩

instance ordinary_finite [Finite σ]:
  FiniteDimensional E (imageSpace φ (fun _=>1) m):=by
 rw[ordinary_range]
 infer_instance

theorem ordinary_rank[Finite σ](φ:MvPolynomial σ E →ₐ[E] F)(m:ℕ):
  finrank E (imageSpace φ (fun _=>1) m) ≤
   affineHilbertFunction (RingHom.ker φ.toRingHom) m:=by
 rw[ordinary_range]
 exact LinearMap.finrank_range_le _

end Aster71
end
end

/- AsterMultiply71 -/
section
/-! Iterating the common denominator of a coefficient block and padding by one. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Finset Module Koala73.Geometry MvPolynomial
open scoped Classical Pointwise

variable{E F σ:Type} [Field E][Field F][Algebra E F]
 {φ:MvPolynomial σ E →ₐ[E] F}
 {w:σ→ℕ}{m n q k:ℕ}{x y:F}{i:σ}

theorem product_tuple{s:Set F}(hx:x∈s^k):
  ∃y:Fin k→F,(∀i,y i∈s)∧ ∏i,y i=x:=by
 induction k generalizing x with
 | zero=>
  rw[pow_zero] at hx
  exact⟨fun _=>1,fun i=>Fin.elim0 i,by simpa using (show x=1 from hx).symm⟩
 | succ k ih=>
  rw[pow_succ'] at hx
  obtain⟨a,ha,b,hb,rfl⟩:=hx
  obtain⟨v,hv,rfl⟩:=ih hb
  refine⟨Fin.cons a v,?_,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero=>simpa using ha
    | succ i=>simpa using hv i
  · rw[Fin.prod_univ_succ]
    simp

theorem block_span{s:Set F}{z:F}
  (h:∀y:Fin k→F,(∀i,y i∈s)→z * ∏i,y i∈imageSpace φ w q):
  ∀x∈(Submodule.span E s)^k,z*x∈imageSpace φ w q:=by
 rw[Submodule.span_pow]
 intro x hx
 induction hx using Submodule.span_induction with
 | mem x hx=>
  obtain⟨v,hv,rfl⟩:=product_tuple hx
  exact h _ hv
 | zero=>rw[mul_zero];exact zero_mem _
 | add _ _ _ _ ha hb=>rw[mul_add];exact add_mem ha hb
 | smul c _ _ ha=>
  rw[mul_smul_comm]
  exact Submodule.smul_mem _ _ ha

theorem block_iterate{V:Submodule E F}{z:F}
  (h:∀x∈V,z*x∈imageSpace φ w q)(n:ℕ):
  ∀x∈V^n,z^n*x∈imageSpace φ w (n*q):=by
 induction n with
 | zero=>
  intro x hx
  rw[pow_zero,one_mul,zero_mul]
  rw[pow_zero] at hx
  obtain⟨c,rfl⟩:=Submodule.mem_one.mp hx
  exact⟨_,WeightCap.const c,φ.commutes c⟩
 | succ n ih=>
  intro x hx
  rw[pow_succ] at hx
  refine Submodule.mul_induction_on
   (C:=fun x=>z^(n+1)*x∈imageSpace φ w ((n+1)*q)) hx ?_ ?_
  · intro a ha b hb
    rw[Nat.succ_mul,pow_succ,mul_mul_mul_comm]
    exact imageSpace_mul (ih _ ha) (h _ hb)
  · intro a b ha hb;rw[mul_add];exact add_mem ha hb

theorem block_pad{V:Submodule E F}{z:F}(h1:1∈V)(hk:0<k)
  (h:∀x∈V^k,z*x∈imageSpace φ w (k*q))(hz:z≠0)(n:ℕ):
  ∃v:F,v≠0∧ ∀x∈V^n,v*x∈imageSpace φ w ((n+k)*q):=by
 let j:=n/k+1
 have hlo:n≤k*j:=by
  have h':=Nat.mod_add_div n k
  have hm:=Nat.mod_lt n hk
  rw[show j=n/k+1 from rfl,Nat.mul_succ]
  omega
 have hhi:j*k≤n+k:=by
  unfold j
  rw[Nat.succ_mul]
  exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
 refine⟨z^j,pow_ne_zero _ hz,fun x hx=> ?_⟩
 have hb:=block_iterate h j
 rw[←pow_mul,←mul_assoc] at hb
 exact imageSpace_mono _ _ (Nat.mul_le_mul_right _ hhi) (hb _ (power_mono h1 hlo hx))

end Aster71
end
end

/- AsterJetRun71 -/
section
/-! The first coordinate is free after the fiber comparison. All remaining
weights are positive, so one ordinary layer suffices. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Finset Module Koala73.Geometry MvPolynomial
open scoped Classical Pointwise

variable{E F σ:Type} [Field E][Field F][Algebra E F]
 {φ:MvPolynomial σ E →ₐ[E] F}
 {w:σ→ℕ}{m n q k:ℕ}{x y:F}{i:σ}

theorem reduced_degree[Fintype σ](hw:∀j,j≠i→1≤w j)(a:σ →₀ ℕ):
  (a.erase i).degree≤Finsupp.weight w a:=by
 rw[Finsupp.degree_eq_weight_one,Finsupp.weight_eq_sum,Finsupp.weight_eq_sum]
 refine sum_le_sum fun j _=> ?_
 by_cases h:j=i
 · simp[h]
 rw[Finsupp.erase_ne h]
 exact Nat.mul_le_mul_left _ (hw _ h)

theorem run_monomial[Fintype σ](hw:∀j,j≠i→1≤w j)
  (a:σ →₀ ℕ)(c:E)(ha:Finsupp.weight w a≤q)(hi:a i< m):
  φ (monomial a c)∈runSpace (φ (MvPolynomial.X i)) (imageSpace φ (fun _=>1) q) m:=by
 have h:φ (monomial (a.erase i) c)∈imageSpace φ (fun _=>1) q:=by
  exact⟨_,WeightCap.of_total ((totalDegree_monomial_le _ _).trans
   ((reduced_degree hw a).trans ha)),rfl⟩
 have hs:=runSpace_term (u:=φ (MvPolynomial.X i)) h hi
 rwa[←map_pow,←map_mul,X_pow_eq_monomial,monomial_mul_monomial,one_mul,
  Finsupp.single_add_erase] at hs

theorem run_weighted[Fintype σ](hw:∀j,j≠i→1≤w j)
  (hx:x∈imageSpace φ w q):
  ∃m,x∈runSpace (φ (MvPolynomial.X i)) (imageSpace φ (fun _=>1) q) m:=by
 obtain⟨p,hp,rfl⟩:=hx
 refine⟨(p.support.sup (fun a=>a i))+1,?_⟩
 change φ p∈_
 conv_rhs=>rw[as_sum p,map_sum]
 refine Submodule.sum_mem _ fun a ha=>run_monomial hw a _ (hp a ha) ?_
 exact Nat.lt_succ_of_le (le_sup (f:=fun a=>a i) ha)

theorem runSpace_common{V W:Submodule E F} [FiniteDimensional E V]{u:F}
  (h:∀y∈V, ∃m,y∈runSpace u W m):
  ∃m,V≤runSpace u W m:=by
 obtain⟨v,hv,he⟩:=Fresh.basis (V:=V)
 choose m hm using fun j=>h (v j) (by rw[←he];exact Submodule.subset_span ⟨j,rfl⟩)
 refine⟨univ.sup m,?_⟩
 conv_lhs=>rw[←he]
 rw[Submodule.span_le]
 rintro _ ⟨j,rfl⟩
 exact runSpace_mono _ _ (le_sup (f:=m) (mem_univ j)) (hm j)

theorem run_weighted_uniform[Fintype σ](hw:∀j,j≠i→1≤w j)
  {V:Submodule E F} [FiniteDimensional E V]
  (h:∀y∈V,x*y∈imageSpace φ w q):
  ∃m, ∀y∈V,x*y∈runSpace (φ (MvPolynomial.X i)) (imageSpace φ (fun _=>1) q) m:=by
 have hc (z:F) (hz:z∈boost x V):
   ∃m,z∈runSpace (φ (MvPolynomial.X i)) (imageSpace φ (fun _=>1) q) m:=by
  obtain⟨y,hy,rfl⟩:=boost_iff.mp hz
  exact run_weighted hw (h _ hy)
 obtain⟨m,hm⟩:=runSpace_common hc
 exact⟨m,fun _ hy=>hm (boost_mem _ hy)⟩

theorem ordinary_run[Finite σ](φ:MvPolynomial σ E →ₐ[E] F)(i:σ)(q m:ℕ):
  finrank E (runSpace (φ (MvPolynomial.X i)) (imageSpace φ (fun _=>1) q) m) ≤
   affineHilbertFunction (RingHom.ker φ.toRingHom) (m+q):=by
 refine(Submodule.finrank_mono ?_).trans (ordinary_rank φ _)
 refine runSpace_le fun j hj x hx=> ?_
 have hx':φ (MvPolynomial.X i)^j∈imageSpace φ (fun _=>1) j:=by
  rw[←map_pow]
  exact⟨_,((WeightCap.var _).pow j).mono (by simp),rfl⟩
 exact imageSpace_mono _ _ (Nat.add_le_add_right hj.le _) (imageSpace_mul hx' hx)

end Aster71
end
end

/- AsterFreeRank71 -/
section
/-! Comparison of first differences to ordinary Hilbert growth at a new center. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial Finset Module
open scoped Classical Pointwise

variable{E F:Type} [Field E][Field F][Algebra E F]{s:Set F}
 {V:Submodule E F}{n m i j:ℕ}{x y:F}

variable{L H:Type} [Field L][Field H][Algebra (Polynomial E) L]
 [IsFractionRing (Polynomial E) L][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H][Algebra L H]{I J:Type}

local notation "ν" => algebraMap (Polynomial E) L
local notation "κ" => algebraMap (Polynomial F) H
local notation "λ₀" => algebraMap L H

namespace Fresh
variable(h:Fresh E F L H)

variable{A B:Polynomial F}{u a b:H}
 {σ:Type} [Fintype σ]{i:σ}{w:σ→ℕ}
 {φ:MvPolynomial σ L →ₐ[L] H}{k D:ℕ}

include h in
theorem upper(h1:1∈tableSpace E A B)(hab:IsCoprime A B)
  (ha:A≠0)(hb:B≠0)(hu:κ B*u=κ A)
  (h₁:Aff L (φ (MvPolynomial.X i)) a)(h₂:Aff L (φ (MvPolynomial.X i)) b)
  (he:b*u=a)(hb':b≠0)
  (hw:∀j,j≠i→1≤w j)(hk:0<k)
  (hblock:∃z:H,z≠0∧ ∀(y:Fin k→Bool)(l:Fin k→ℕ),
   Fits φ.toRingHom w (k*D)
    (z * ∏i,(if y i then A.map (lifted H) else B.map (lifted H)).coeff (l i))):
  ∃l:ℕ, ∀n≥l,
   let q:=(n+1+k)*D
   q*finrank E ↥((tableSpace E A B)^(n+1):Submodule E F) ≤
   MvPolynomial.affineHilbertFunction (RingHom.ker φ.toRingHom) (q+q) +
   q*finrank E ↥((tableSpace E A B)^n:Submodule E F):=by
 obtain⟨l,hl⟩:=h.compare h1 hab ha hb hu h₁ h₂ he hb'
 let V:=Submodule.span L (lifted H '' entries A B)
 have heV:V=stretch L H (tableSpace E A B):=(h.span _).symm
 have h1':1∈V:=by
  rw[heV]
  exact Submodule.subset_span ⟨1,h1,map_one _⟩
 obtain⟨z,hz,hz'⟩:=hblock
 have hh:∀x∈V^k,z*x∈imageSpace φ w (k*D):=by
  apply block_span
  intro y hy
  have hi (i:Fin k):∃t:Bool, ∃j:ℕ,
    y i=(if t then A.map (lifted H) else B.map (lifted H)).coeff j:=by
   obtain⟨x,hx,he⟩:=hy i
   rcases hx with ⟨j,rfl⟩|⟨j,rfl⟩
   · exact⟨true,j,he.symm.trans (coeff_map _ _).symm⟩
   · exact⟨false,j,he.symm.trans (coeff_map _ _).symm⟩
  choose t j hej using hi
  simp_rw [hej]
  exact hz' t j
 refine⟨l,fun n hn=> ?_⟩
 let q:=(n+1+k)*D
 have hfin:=table_finite E A B (n+1)
 have hfin':FiniteDimensional L ↥(V^(n+1):Submodule L H):=by
  unfold V
  rw[←h.power]
  exact h.finite (V:=((tableSpace E A B)^(n+1):Submodule E F))
 obtain⟨r,hr,hr'⟩:=block_pad h1' hk hh hz (n+1)
 obtain⟨m,hm⟩:=run_weighted_uniform hw hr'
 exact(hl n hn _ m q r hr hm).trans (Nat.add_le_add_right (ordinary_run _ _ _ _) _)

end Fresh
end Aster71
end
end

/- AsterIncrement71 -/
section
/-! Summing the finite fiber comparison with a fixed block padding. -/
set_option maxHeartbeats 750000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial Filter Koala73.Geometry
open scoped Classical

variable{d t:ℕ}{V F:ℕ→ℕ}{q c:ℚ}

variable{k D:ℕ}{b e:ℚ}

theorem cap_shift_monomial(d k:ℕ)(b:ℚ):
  ∃P:ℚ[X],P.natDegree≤d∧P.coeff d≤b ∧
   ∀n:ℕ,P.eval (n:ℚ)=b*((n:ℚ)+(k:ℚ))^d:=by
 let P:=taylor (k:ℚ) (monomial d b)
 refine⟨P,?_,?_,fun n=> ?_⟩
 · unfold P
   rw[natDegree_taylor,natDegree_monomial]
   split<;>omega
 · by_cases hb:b=0
   · simp[P,hb]
   have he:=coeff_taylor_natDegree (k:ℚ) (monomial d b)
   rw[natDegree_monomial_eq _ hb,leadingCoeff_monomial] at he
   exact he.le
 · unfold P
   rw[taylor_eval,eval_monomial]

theorem cap_from_increment(hD:0<D)
  (h:∃l:ℕ,∀n≥l,let m:=(n+1+k)*D
    m*V (n+1)≤F (m+m)+m*V n)
  (hf:Cap F (d+1) c)(he:c<e)
  (hb:e*2^(d+1)*(D:ℚ)^d≤((d+1:ℕ):ℚ)*b):
  Cap V (d+1) b:=by
 let U:=fun n=>V n-V (n-1)
 refine Aster71.accumulate (F:=U) (t:=1) (c:=e*2^(d+1)*(D:ℚ)^d)
  (fun n=>by unfold U;rw[Nat.add_sub_cancel];omega) ?_ Dp (by omega) (by simpa using hb)
 obtain⟨P,hP,hP',hp⟩:=cap_shift_monomial d k (e*2^(d+1)*(D:ℚ)^d)
 refine⟨P,hP,hP',?_⟩
 obtain⟨l,hl⟩:=h
 obtain⟨a,ha⟩:=eventually_atTop.mp (hf.strict he)
 filter_upwards [eventually_ge_atTop (l+1+a)] with n hn
 let m:=(n+k)*D
 have hm:n≤ m:=(show n≤n+k by omega).trans (Nat.le_mul_of_pos_right _ hD)
 have hm':0< m:=by omega
 have hc:m*U n≤F (m+m):=by
  have hh:=hl (n-1) (by omega)
  rw[Nat.sub_add_cancel (by omega:1≤n)] at hh
  change m*V n≤F (m+m)+m*V (n-1) at hh
  rw[show U n=V n-V (n-1) from rfl,Nat.mul_sub]
  omega
 rw[hp]
 apply le_of_mul_le_mul_left _ (show(0:ℚ)< m from by positivity)
 apply le_trans (show(m:ℚ)*U n≤F (m+m) from by exact_mod_cast hc)
 refine(ha _ (by omega:a≤ m+m)).le.trans (le_of_eq ?_)
 unfold m
 push_cast
 rw[show(n+k:ℚ)*D+(n+k)*D=2*((n+k)*D) by ring,pow_succ,mul_pow,mul_pow,pow_succ]
 ring

end Aster71
end
end

/- AsterRatio71 -/
section
/-! The fixed fiber parameter is a fractional-linear coordinate in the initial jet. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}

variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}

local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}

variable{A B:Polynomial H}{χ:K →+* H}{z w:H}

variable{r:Rate}{W:Coord→ℕ}{l:ℕ}

variable[Algebra E H][Algebra k F]
 {θ:MvPolynomial Coord E →ₐ[E] H}{κ₀:K →+* k}

local notation "β₀" => algebraMap E H

theorem Fresh.lift_entry(h:Fresh k F E H)(ρ:E →+* F)
  (hi:(algebraMap E H).comp ι=(lifted H).comp (ρ.comp ι))
  (R:Polynomial K):
  κ (R.map (ρ.comp ι))=β₀ (eval 0 (translate ι (ν Polynomial.X) R)):=by
 have he:=shifted_value β₀ ι (ν Polynomial.X) R
 rw[h,map_X,hi,←Polynomial.map_map,fresh_eval] at he
 rw[←he]
 simpa only[map_zero] using eval_map_apply (p:=translate ι (ν Polynomial.X) R) β₀ 0

theorem aff_ratio(p q r t:E)(a b z:H)
  (hm:∀c,z≠β₀ c)(hp:p*q-r*t≠0)(hb:b≠0)
  (he:β₀ p*a+β₀ t*b=z*(β₀ r*a+β₀ q*b)):
  ∃x y:H,Aff E z x∧Aff E z y∧y*(a/b)=x∧y≠0:=by
 refine⟨z*β₀ q-β₀ t,β₀ p-z*β₀ r,⟨-t,q,?_⟩,⟨p,-r,?_⟩,?_,?_⟩
 · rw[map_neg];ring
 · rw[map_neg];ring
 · rw[←mul_div_assoc,div_eq_iff hb]
   linear_combination he
 · intro hy
   by_cases hr:r=0
   · rw[hr,map_zero,mul_zero,sub_zero] at hy
     have h:=(map_eq_zero_iff β₀ (algebraMap E H).injective).mp hy
     exact hp (by rw[h,hr,zero_mul,zero_mul,sub_zero])
   apply hm (p/r)
   rw[map_div₀,eq_div_iff ((map_ne_zero_iff β₀ (algebraMap E H).injective).mpr hr)]
   exact(sub_eq_zero.mp hy).symm

theorem Reconstruction.ratio(g:Reconstruction φ b ι (ν Polynomial.X) M d n s)
  (h:Fresh k F E H)
  (hc:∀c:k,baseMap φ (lifted E c)=algebraMap k F c)
  (hi:ι=(lifted E).comp κ₀)
  (hQ:κ g.den≠0)
  (hθ:θ (MvPolynomial.X M.value)=κ g.num/κ g.den)
  (hg:Continued θ.toRingHom b ι (ν Polynomial.X) M d
   (g.A.map (lifted H)) (g.B.map (lifted H)) g.size n):
  ∃x y:H,Aff E (θ (MvPolynomial.X M.value)) x∧Aff E (θ (MvPolynomial.X M.value)) y ∧
   y*(κ g.A/κ g.B)=x∧y≠0:=by
 have hh:κ g.num=θ (MvPolynomial.X M.value)*κ g.den:=by
  rw[hθ,div_mul_cancel₀ _ hQ]
 have hm:=hg.moving
 rw[base_is] at hm
 unfold num den Duo.mixP Duo.mixQ at hh
 simp only[map_add,map_mul,h.lift_entry _ (h.const_map hc hi)] at hh
 exact aff_ratio _ _ _ _ _ _ _ hm
  ((b.shift ι (ν Polynomial.X)).unit_at_zero hg.fresh)
  ((map_ne_zero_iff κ (IsFractionRing.injective ..)).mpr g.neB) hh

end Aster71
end
end

/- AsterCoeffRank71 -/
section
/-! The normalized coefficient tuple has one fewer charged derivative
than direct elimination would give. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}

variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}

local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}

variable{A B:Polynomial H}{χ:K →+* H}{z w:H}

variable{r:Rate}{W:Coord→ℕ}{l:ℕ}

variable[Algebra E H][Algebra k F]
 {θ:MvPolynomial Coord E →ₐ[E] H}{κ₀:K →+* k}

def coeffRank(k:Type)[Field k][Algebra k F](A B:Polynomial F)(n:ℕ):=
 Module.finrank k ↥((tableSpace k A B)^n:Submodule k F)

variable{e a:ℚ}

theorem Reconstruction.rank[Infinite E](g:Reconstruction φ b ι (ν Polynomial.X) M d n r.x)
  (h:Fresh k F E H)
  (hc:∀c:k,baseMap φ (lifted E c)=algebraMap k F c)
  (hi:ι=(lifted E).comp κ₀)
  (hQ:κ g.den≠0)
  (hθ:θ (MvPolynomial.X M.value)=κ g.num/κ g.den)
  (hg:Continued θ.toRingHom b ι (ν Polynomial.X) M d
   (g.A.map (lifted H)) (g.B.map (lifted H)) g.size n)
  (hr:r.Valid b.d)(hk:l=1000000)(hn:2*r.x+l≤n)
  (hW:M.Small W s)(hw:∀j,j≠M.value→1≤W j)(hs:0<s)
  (hp:RingHom.ker θ.toRingHom=RingHom.ker φ)
  (hm:dim (RingHom.ker φ)=m+1)
  (he:(MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff<e)
  (ha:e*2^(m+1)*((51000*s:ℕ):ℚ)^m≤((m+1:ℕ):ℚ)*a):
  Cap (coeffRank k g.A g.B) (m+1) a:=by
 obtain⟨x,y,hx,hy,hxy,hy'⟩:=g.ratio h hc hi hQ hθ hg
 have hu:κ g.B*(κ g.A/κ g.B)=κ g.A:=
  mul_div_cancel₀ _ ((map_ne_zero_iff κ (IsFractionRing.injective ..)).mpr g.neB)
 have h1:1∈tableSpace k g.A g.B:=
  Submodule.subset_span (Or.inl ⟨_,g.normalized⟩)
 have hi':=h.upper (φ:=θ) h1 g.coprime g.neA g.neB hu hx hy hxy hy' hw
  (show 0<l by omega) (hg.block hr hk g.upper hn hW)
 rw[hp] at hi'
 have hh:Cap (MvPolynomial.affineHilbertFunction (RingHom.ker φ)) (m+1)
   (MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff:=by
  rw[←hm]
  exact⟨_,le_rfl,le_rfl,(MvPolynomial.eventually_eval_affineHilbertPolynomial _).mono
   fun _ h=>h.ge⟩
 exact cap_from_increment (k:=l) (D:=51000*s) (by positivity) hi' hh he ha

end Aster71
end
end

/- AsterFreshPrime71 -/
section
/-! The fresh prime is contained in the original prime, so equality
follows from a matching dimension bound. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}

variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}

local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}

variable{A B:Polynomial H}{χ:K →+* H}{z w:H}

variable{r:Rate}{W:Coord→ℕ}{l:ℕ}

open MvPolynomial
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}

theorem prime_antichain(hg:G.IsPrime)(hp:G≤D)(hd:0<dim D)
  (h:dim G≤dim D):G=D:=by
 refine le_antisymm hp ?_
 intro a ha
 by_contra hn
 have h':G⊔Ideal.span {a}≤D:=
  sup_le hp ((Ideal.span_singleton_le_iff_mem _).mpr ha)
 have hd':dim D≤dim G-1:=
  (natDegree_affineHilbertPolynomial_le_of_le h').trans (cut_drop hg hn)
 omega

theorem prime_first(hg:G.IsPrime)(hr:R≠0)(hR:R∈G):dim G≤3:=by
 have he:dim (⊥ : Ideal (MvPolynomial Coord E))=4:=by
  rw[dim,natDegree_affineHilbertPolynomial_bot];simp
 have hp:(⊥ : Ideal (MvPolynomial Coord E)).IsPrime:=Ideal.isPrime_bot
 have hh:(⊥ : Ideal (MvPolynomial Coord E))⊔Ideal.span {R}≤G:=
  sup_le bot_le ((Ideal.span_singleton_le_iff_mem _).mpr hR)
 have hd:dim G≤dim (⊥ : Ideal (MvPolynomial Coord E))-1:=
  (natDegree_affineHilbertPolynomial_le_of_le hh).trans (cut_drop hp hr)
 omega

theorem prime_second(hr:Prime R)(hR:R∈G)
  (hs:S∉Ideal.span {R})(hS:S∈G):dim G≤2:=by
 have hp:=Ideal.isPrime_span_singleton_of_prime hr
 have hh:Ideal.span {R}⊔Ideal.span {S}≤G:=
  sup_le ((Ideal.span_singleton_le_iff_mem _).mpr hR)
   ((Ideal.span_singleton_le_iff_mem _).mpr hS)
 have hd:dim G≤dim (Ideal.span {R})-1:=
  (natDegree_affineHilbertPolynomial_le_of_le hh).trans (cut_drop hp hs)
 have he:=prime_first hp hr.ne_zero (Ideal.mem_span_singleton_self R)
 omega

end Aster71
end
end

/- AsterShort71 -/
section
/-! A short equation extends to a new independent Taylor centre.
The extra equation cutting to the desired dimension can instead
be a singular determinant on the same orbit. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}

variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}

local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}

variable{A B:Polynomial H}{χ:K →+* H}{z w:H}

variable{r:Rate}{W:Coord→ℕ}{l:ℕ}

variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}

def ShortEq(k:Type)[Field k][Algebra (Polynomial k) E]
  (R:MvPolynomial Coord E):Prop:=
 ∃(S:MvPolynomial Coord (Polynomial k)) (N g:ℕ),
  Sheet Fin.val N g S∧g+N*102332<2130706433 ∧
  R=MvPolynomial.map (algebraMap (Polynomial k) E) S

def ChartBound(k:Type)[Field k][Algebra (Polynomial k) E]
  (D:Ideal (MvPolynomial Coord E))(R:MvPolynomial Coord E)(m:ℕ):Prop:=
 ∀G:Ideal (MvPolynomial Coord E),G.IsPrime→G≤D →
  (∀S∈D,ShortEq k S→ S∈G)→R∈G→dim G≤ m+1

theorem chart_three(h:R∈D)(hR:ShortEq k R)(hr:R≠0):
  ChartBound k D S 2:=fun _ hg _ h' _=>prime_first hg hr (h' _ h hR)

theorem chart_two{T:MvPolynomial Coord E}(h:R∈D)
  (hR:ShortEq k R)(hr:Prime R)(hs:S∉Ideal.span {R})(hS:S∈D)
  (h':ShortEq k S∨S=T):
  ChartBound k D T 1:=by
 intro G _ _ hh ht
 refine prime_second hr (hh _ h hR) hs ?_
 rcases h' with h'|rfl
 · exact hh _ hS h'
 · exact ht

variable[Algebra k F][Algebra E H]

theorem OldPoint.extend(h:OldPoint k φ δ₀ P Q)(hf:Fresh k F E H)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hR:R∈RingHom.ker φ)(hr:ShortEq k R):
  R∈RingHom.ker (newPoint E H P Q).toRingHom:=by
 obtain⟨S,N',g',hs,hn,rfl⟩:=hr
 refine h.lift hf S hs hR ?_
 intro i hi
 have hh:=(map_ne_zero_iff (baseMap φ) (baseMap φ).injective).mpr
  (hchar i (by omega))
 rwa[map_add,map_natCast,map_one] at hh

end Aster71
end
end

/- AsterRegular71 -/
section
/-! Local parameters for any surface with a nonzero last separant. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise

variable{E:Type} [Field E]
 {P I J D A:Ideal (MvPolynomial (Fin 4) E)}{g:MvPolynomial (Fin 4) E}
 {x:Fin 4→E}{q t n d:ℕ}{a b:ℚ}

variable{H:MvPolynomial (Fin 4) E}

def lowShift(x:Fin 4→E):MvPolynomial (Fin 3) E →ₐ[E] MvPolynomial (Fin 4) E:=aeval (fun i:Fin 3=>offset x i.castSucc)

theorem lowShift_X(x:Fin 4→E)(i:Fin 3):
  lowShift x (MvPolynomial.X i)= offset x i.castSucc:=by
 simp[lowShift]

theorem low_nonzero[Infinite E](hp:P.IsPrime)(hd:dim P=2)
  (hx:x∈zeroLocus E P)(hH:H∈P)(hs:eval x (pderiv 3 H)≠0):
  ∃p:MvPolynomial (Fin 3) E,p≠0∧p.coeff 0=0∧lowShift x p∈P:=by
 have hh:pderiv 3 H∉P:=fun h=>
  hs (by rw[←aeval_eq_eval];exact hx _ h)
 have he:=Projection.base_dim hp hd hH hh
 obtain⟨f,hf,hg⟩:=Projection.prime_surface (Ideal.comap_isPrime _ _) he
 let y:Fin 3→E:=fun i=>x i.castSucc
 have hc:(lowShift x).comp (around y)=Projection.lower E:=by
  ext i
  simp[around,lowShift,y,offset,Projection.lower]
 have hm:lowShift x (around y f)∈P:=by
  rw[show lowShift x (around y f)=Projection.lower E f from DFunLike.congr_fun hc f]
  change f∈Ideal.comap (Projection.lower E) P
  rw[hg]
  exact Ideal.mem_span_singleton_self _
 refine⟨around y f,?_,?_,hm⟩
 · intro h
   apply hf.ne_zero
   have he:around (-y) (around y f)=f:=by simpa using around_around (-y) f
   rw[←he,h,map_zero]
 have hh:(aeval x).comp (lowShift x)=aeval (0:Fin 3→E):=by
  ext i
  simp[lowShift,offset]
 rw[←constantCoeff_eq,←eval_zero,←aeval_eq_eval,←hh]
 exact hx _ hm

theorem regular_two[Infinite E](hp:P.IsPrime)(hd:dim P=2)
  (hx:x∈zeroLocus E P)(hH:H∈P)
  (hs:eval x (pderiv 3 H)≠0):∃e,ReducedBy P x 2 e:=by
 obtain⟨p,hp',h0,hm⟩:=low_nonzero hp hd hx hH hs
 obtain⟨e,v,hv,hv',hl,hr⟩:=initial_form hp' h0 2
 let D:=thick x 1
 let z:=offset x 2*C ((v 2)⁻¹)
 have hz:z∈D:=Ideal.mul_mem_right _ _ (offset_mem _ _)
 let w (i:Fin 3):=offset x i.castSucc-z*C (v i)
 let L:=[w 0,w 1]
 let B:=cutList L
 have hw (i:Fin 3):w i∈B:=by
  fin_cases i
  · exact Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)
  · exact Ideal.mem_sup_right (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
  · have hh:w 2=0:=by
     change offset x 2-offset x 2*C ((v 2)⁻¹)*C (v 2)=0
     rw[mul_assoc,←map_mul,inv_mul_cancel₀ hv,map_one,mul_one,sub_self]
    change w 2∈B
    rw[hh];exact Ideal.zero_mem _
 have hd' (i:Fin 3):w i∈D:=Ideal.sub_mem _ (offset_mem _ _)
  (Ideal.mul_mem_right _ _ hz)
 refine⟨e,L,rfl,?_,?_⟩
 · simp only[L,cutList,sup_le_iff,Ideal.span_singleton_le_iff_mem]
   exact⟨hd' _,hd' _,bot_le⟩
 refine remove_direction hz ?_ (direction_force (fun i=>by
  rw[lowShift_X];exact offset_mem _ _) hm hz (fun i=>by
  rw[lowShift_X];exact hw i) hv' hl hr)
 apply regular_point hx hH hs (le_sup_left.trans (le_sup_left.trans le_sup_left)) le_sup_right
 intro i
 have hu:offset x i.castSucc∈B⊔Ideal.span {z}:=by
  exact Submodule.mem_sup.mpr ⟨_,hw i,_,
   Ideal.mul_mem_right (C (v i)) _ (Ideal.mem_span_singleton_self _),sub_add_cancel _ _⟩
 exact Ideal.mem_sup_left ((sup_le_sup (le_sup_right:B≤P⊔B) le_rfl) hu)

end Aster71
end
end

/- AsterForms71 -/
section
/-! Coefficient forms and the ideals they generate.  Passing from
ideal generation to linear generation costs a single point factor. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise

variable{E σ:Type} [Field E]
 {P I J D A:Ideal (MvPolynomial σ E)}{g:MvPolynomial σ E}
 {x:σ→E}{q t n d:ℕ}{a b:ℚ}

variable{ι:Type}{T:Finset ι}{u:ι→σ→E}{V:Submodule E (MvPolynomial σ E)}

variable{W U B:Submodule E (MvPolynomial σ E)}{l m r:ℕ}

def forms(V:Submodule E (MvPolynomial σ E)):=Ideal.span (↑V:Set (MvPolynomial σ E))

theorem forms_mem(h:g∈V):g∈forms V:=Ideal.subset_span h

theorem forms_le:forms V≤J↔V≤J.restrictScalars E:=
 Ideal.span_le

theorem forms_mono(h:V≤W):forms V≤forms W:=
 forms_le.mpr fun _ hv=>forms_mem (h hv)

theorem forms_mul(V W:Submodule E (MvPolynomial σ E)):
  forms (V*W)=forms V*forms W:=by
 refine le_antisymm (forms_le.mpr ?_) ?_
 · intro p hp
   change p∈forms V*forms W
   exact Submodule.mul_induction_on hp
    (fun a ha b hb=>Ideal.mul_mem_mul (forms_mem ha) (forms_mem hb))
    (fun a b ha hb=>Ideal.add_mem _ ha hb)
 · change Submodule.span (MvPolynomial σ E) (↑V:Set (MvPolynomial σ E)) *
    Submodule.span (MvPolynomial σ E) (↑W:Set (MvPolynomial σ E))≤_
   rw[Submodule.span_mul_span]
   apply Submodule.span_le.mpr
   rintro _ ⟨a,ha,b,hb,rfl⟩
   exact forms_mem (Submodule.mul_mem_mul ha hb)

theorem forms_pow(V:Submodule E (MvPolynomial σ E))(n:ℕ):
  forms (V^n)=forms V^n:=by
 induction n with
 | zero=>
  rw[pow_zero,pow_zero,Ideal.one_eq_top]
  exact(Ideal.eq_top_iff_one _).mpr (forms_mem (Submodule.one_le.mp le_rfl))
 | succ n ih=>rw[pow_succ,pow_succ,forms_mul,ih]

theorem forms_lift(x:σ→E)(h:g∈forms V):
  ∃v∈V,g-v∈thick x 1*forms V:=by
 induction h using Submodule.span_induction with
 | mem p hp=>exact⟨p,hp,by simp⟩
 | zero=>exact⟨0,zero_mem _,by simp⟩
 | add p q _ _ hp hq=>
  obtain⟨a,ha,hpa⟩:=hp
  obtain⟨b,hb,hqb⟩:=hq
  exact⟨a+b,add_mem ha hb,by rw[add_sub_add_comm];exact add_mem hpa hqb⟩
 | smul r p hp ih=>
  obtain⟨a,ha,he⟩:=ih
  refine⟨eval x r•a,V.smul_mem _ ha,?_⟩
  have hr:r-C (eval x r)∈thick x 1:=by rw[thick_one,aeval_eq_eval];simp
  rw[smul_eq_mul,Algebra.smul_def,MvPolynomial.algebraMap_eq,
   show r*p-C (eval x r)*a=(r-C (eval x r))*p+C (eval x r)*(p-a) by ring]
  exact Ideal.add_mem _ (Ideal.mul_mem_mul hr hp) (Ideal.mul_mem_left _ _ he)

end Aster71
end
end

/- AsterApprox71 -/
section
/-! Congruences of ideal generators modulo a point. Multiplication
preserves the order, so a fixed reserve suffices for all layers. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise

variable{E σ:Type} [Field E]
 {P I J D A:Ideal (MvPolynomial σ E)}{g:MvPolynomial σ E}
 {x:σ→E}{q t n d:ℕ}{a b:ℚ}

variable{ι:Type}{T:Finset ι}{u:ι→σ→E}{V:Submodule E (MvPolynomial σ E)}

variable{W U B:Submodule E (MvPolynomial σ E)}{l m r:ℕ}

variable{A' B' C':Ideal (MvPolynomial σ E)}

structure LocalGen(P D A J:Ideal (MvPolynomial σ E)):Prop where
 first:A≤P⊔J⊔D*A
 sub:J≤P⊔A

theorem below_mul(h:J≤P⊔A)(D:Ideal (MvPolynomial σ E)):
  D*J≤P⊔D*A:=by
 have hh:=Ideal.mul_mono (le_refl D) h
 rw[Ideal.mul_sup] at hh
 exact hh.trans (sup_le_sup Ideal.mul_le_right le_rfl)

theorem LocalGen.refl(P D A:Ideal (MvPolynomial σ E)):LocalGen P D A A:=
 ⟨le_sup_right.trans le_sup_left,le_sup_right⟩

theorem LocalGen.trans(h:LocalGen P D A' B')(g:LocalGen P D B' C'):
  LocalGen P D A' C':=by
 refine⟨h.first.trans (sup_le (sup_le (le_sup_left.trans le_sup_left)
  (g.first.trans (sup_le le_sup_left ?_))) le_sup_right),
  g.sub.trans (sup_le le_sup_left h.sub)⟩
 exact(below_mul h.sub D).trans (sup_le_sup le_sup_left le_rfl)

theorem LocalGen.left(h:LocalGen P D A' B')(I:Ideal (MvPolynomial σ E)):
  LocalGen P D (I*A') (I*B'):=by
 have hh:=Ideal.mul_mono (le_refl I) h.first
 rw[Ideal.mul_sup,Ideal.mul_sup,mul_left_comm I D] at hh
 exact⟨hh.trans (sup_le_sup (sup_le_sup Ideal.mul_le_right le_rfl) le_rfl),
  below_mul h.sub I⟩

theorem LocalGen.right(h:LocalGen P D A' B')(I:Ideal (MvPolynomial σ E)):
  LocalGen P D (A'*I) (B'*I):=by
 rw[mul_comm _ I,mul_comm _ I]
 exact h.left I

theorem LocalGen.mul(h:LocalGen P D A' B')(g:LocalGen P D I J):
  LocalGen P D (A'*I) (B'*J):=
 (h.right _).trans (g.left _)

theorem LocalGen.pow(h:LocalGen P D A' B')(r:ℕ):
  LocalGen P D (A'^r) (B'^r):=by
 induction r with
 | zero=>rw[pow_zero,pow_zero];exact LocalGen.refl ..
 | succ r ih=>rw[pow_succ,pow_succ];exact ih.mul h

theorem LocalGen.layer(h:LocalGen P D (D*J^(l+1)) (A*J^l))
  (hn:l≤n)(r:ℕ):
  LocalGen P D (D^r*J^(n+r)) (A^r*J^n):=by
 induction r with
 | zero=>simp;exact LocalGen.refl ..
 | succ r ih=>
  have hr:=h.right (D^r*J^(n+r-l))
  have e₁:D*J^(l+1)*(D^r*J^(n+r-l))=D^(r+1)*J^(n+r.succ):=by
   rw[mul_mul_mul_comm,←pow_succ',←pow_add,show l+1+(n+r-l)=n+r.succ by omega]
  have e₂:A*J^l*(D^r*J^(n+r-l))=A*(D^r*J^(n+r)):=by
   rw[mul_mul_mul_comm,←pow_add,show l+(n+r-l)=n+r by omega,mul_assoc]
  rw[e₁,e₂] at hr
  rw[pow_succ' A,mul_assoc A]
  exact hr.trans (ih.left A)

theorem LocalGen.lift(h:LocalGen P (thick x 1) A (forms W))(hg:g∈A):
  ∃v∈W,g-v∈P⊔thick x 1*A:=by
 obtain⟨a,ha,b,hb,rfl⟩:=Submodule.mem_sup.mp (h.first hg)
 obtain⟨p,hp,u,hu,rfl⟩:=Submodule.mem_sup.mp ha
 obtain⟨v,hv,he⟩:=forms_lift x hu
 refine⟨v,hv,?_⟩
 rw[show p+u+b-v=p+(u-v)+b by ring]
 exact add_mem (add_mem (Ideal.mem_sup_left hp) (below_mul h.sub _ he))
  (Ideal.mem_sup_right hb)

end Aster71
end
end

/- AsterLayer71 -/
section
/-! Degree-one point conditions plus a block of squarefree site
products suffice to interpolate arbitrary thick local conditions. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise

variable{E σ:Type} [Field E]
 {P I J D A:Ideal (MvPolynomial σ E)}{g:MvPolynomial σ E}
 {x:σ→E}{q t n d:ℕ}{a b:ℚ}

variable{ι:Type}{T:Finset ι}{u:ι→σ→E}{V:Submodule E (MvPolynomial σ E)}

variable{W U B:Submodule E (MvPolynomial σ E)}{l m r:ℕ}

variable{z:ι}{k i:ℕ}{A' B':Ideal (MvPolynomial σ E)}

theorem below_product(h:I≤P⊔A')(h':J≤P⊔B'):
  I*J≤P⊔A'*B':=by
 refine(below_mul h' _).trans (sup_le le_sup_left ?_)
 rw[mul_comm I,mul_comm A']
 exact below_mul h _

theorem below_power(h:I≤P⊔A')(r:ℕ):I^r≤P⊔A'^r:=by
 induction r with
 | zero=>rw[pow_zero,pow_zero];exact le_sup_right
 | succ r ih=>rw[pow_succ,pow_succ];exact below_product ih h

structure Layered(P:Ideal (MvPolynomial σ E)) (V:Submodule E (MvPolynomial σ E))
  (T:Finset ι)(u:ι→σ→E)(z:ι)(l:ℕ)
  (U B:Submodule E (MvPolynomial σ E)):Prop where
 small:U≤V
 large:B≤V^159810
 point:LocalGen P (thick (u z) 1) (thick (u z) 1*forms V^(l+1)) (forms U*forms V^l)
 block:LocalGen P (thick (u z) 1) (forms V^159810) (forms B)
 rest:∀y∈T,y≠z→forms B≤lands P (forms V^159810) (u y) 26635

variable(h:Layered P V T u z l U B)
include h

theorem Layered.approx(hn:l+i+159810*k≤n):
  LocalGen P (thick (u z) 1) (thick (u z) 1^i*forms V^n)
   (forms (U^i*V^(n-i-159810*k)*B^k)):=by
 have hh:=(h.point.layer (n:=n-i-159810*k) (by omega) i).mul (h.block.pow k)
 rw[←pow_mul,mul_assoc,←pow_add,show n-i-159810*k+i+159810*k=n by omega] at hh
 rw[forms_mul,forms_mul,forms_pow,forms_pow,forms_pow]
 exact hh

theorem Layered.sub(hn:l+i+159810*k≤n):
  U^i*V^(n-i-159810*k)*B^k≤V^n:=by
 have hh:=mul_le_mul' (mul_le_mul' (pow_le_pow_left' h.small i)
  (le_refl (V^(n-i-159810*k)))) (pow_le_pow_left' h.large k)
 rwa[←pow_mul,←pow_add,←pow_add,show i+(n-i-159810*k)+159810*k=n by omega] at hh

theorem Layered.other(hn:l+i+159810*k≤n)(ht:t≤26635*k)
  (y:ι)(hy:y∈T)(h':y≠z):
  forms (U^i*V^(n-i-159810*k)*B^k)≤lands P (forms V^n) (u y) t:=by
 have hb:=below_power (h.rest y hy h') k
 rw[mul_pow,←pow_mul,thick_eq_pow (u y),←pow_mul,←thick_eq_pow] at hb
 have hs:=forms_mono (mul_le_mul' (pow_le_pow_left' h.small i)
  (le_refl (V^(n-i-159810*k))))
 rw[←pow_add,forms_pow] at hs
 rw[forms_mul,forms_pow B]
 have hh:=below_product (hs.trans (le_sup_right (a:=P))) hb
 rw[mul_left_comm,←pow_add,show i+(n-i-159810*k)+159810*k=n by omega] at hh
 exact hh.trans (sup_le_sup le_rfl (Ideal.mul_mono (thick_anti _ ht) le_rfl))

end Aster71
end
end

/- AsterSeparation71 -/
section
/-! Lift the homogeneous layers successively. The separation cost is
at most six degrees per unit of precision, up to a fixed padding. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise

variable{E σ:Type} [Field E]
 {P I J D A:Ideal (MvPolynomial σ E)}{g:MvPolynomial σ E}
 {x:σ→E}{q t n d:ℕ}{a b:ℚ}

variable{ι:Type}{T:Finset ι}{u:ι→σ→E}{V:Submodule E (MvPolynomial σ E)}

variable{W U B:Submodule E (MvPolynomial σ E)}{l m r:ℕ}

variable{z:ι}{k i:ℕ}{A' B':Ideal (MvPolynomial σ E)}

theorem Layered.lift(h:Layered P V T u z l U B)
  (hn:l+t+159810*k≤n)(ht:t≤26635*k)
  (j:ℕ)(hi:i+j=t)
  (hg:g∈thick (u z) 1^i*forms V^n):
  ∃p∈V^n,g-p∈lands P (forms V^n) (u z) t ∧
   ∀y∈T,y≠z→p∈lands P (forms V^n) (u y) t:=by
 induction j generalizing i g with
 | zero=>
  have he:i=t:=by omega
  rw[he,←thick_eq_pow] at hg
  exact⟨0,zero_mem _,by rw[sub_zero];exact Ideal.mem_sup_right hg,
   fun _ _ _=>zero_mem _⟩
 | succ j ih=>
  have hl:l+i+159810*k≤n:=by omega
  obtain⟨p,hp,he⟩:=(h.approx hl).lift hg
  rw[←mul_assoc,←pow_succ'] at he
  obtain⟨a,ha,b,hb,hab⟩:=Submodule.mem_sup.mp he
  obtain⟨w,hw,he',hy⟩:=ih (i:=i+1) (by omega) hb
  refine⟨p+w,add_mem (h.sub hl hp) hw,?_,?_⟩
  · rw[←sub_sub,←hab,add_sub_assoc]
    exact add_mem (Ideal.mem_sup_left ha) he'
  · intro y hyt hyz
    exact add_mem (h.other hl ht y hyt hyz (forms_mem hp)) (hy y hyt hyz)

theorem Layered.separate(h:∀z∈T,∃l U B,Layered P V T u z l U B):
  ∃L:ℕ,∀t n:ℕ,7*t+L≤n→ Separates P (forms V^n) (V^n) T u t:=by
 choose! l U B h' using h
 let a:=T.sup l
 refine⟨a+159810,fun t n hn=>⟨forms_le.mp (forms_pow V n).le,?_⟩⟩
 intro z hz p hp
 let k:=t/26635+1
 have ht:t≤26635*k:=by unfold k;omega
 have hl:l z≤a:=le_sup hz
 have hk:l z+t+159810*k≤n:=by
  have hv:159810*k≤6*t+159810:=by
   unfold k
   rw[mul_add,mul_one]
   exact Nat.add_le_add_right ((show 159810*(t/26635)=6*(26635*(t/26635))
    by rw[←mul_assoc,show 6*26635=159810 by decide]).trans_le (Nat.mul_le_mul_left _ (Nat.mul_div_le _ _))) _
  generalize (159810*k)=b at hv ⊢
  generalize (159810:ℕ)=c at hv hn
  omega
 have hh:p∈thick (u z) 1^0*forms V^n:=by simpa using hp
 exact(h' z hz).lift hk ht t (zero_add _) hh

end Aster71
end
end

/- AsterPicks71 -/
section
/-! Homogeneous products of distinct members of a family of forms. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise

variable{E σ:Type} [Field E]
 {P I J D A:Ideal (MvPolynomial σ E)}{g:MvPolynomial σ E}
 {x:σ→E}{q t n d:ℕ}{a b:ℚ}

variable{ι:Type}{T:Finset ι}{u:ι→σ→E}{V:Submodule E (MvPolynomial σ E)}

variable{W U B:Submodule E (MvPolynomial σ E)}{l m r:ℕ}

variable{z:ι}{k i:ℕ}{A' B':Ideal (MvPolynomial σ E)}

variable{κ:Type} [DecidableEq κ]{F:κ→MvPolynomial σ E}
 {s b c:Finset κ}{e:κ}{f:Set (MvPolynomial σ E)}

theorem forms_span(f:Set (MvPolynomial σ E)):
  forms (Submodule.span E f)=Ideal.span f:=by
 exact le_antisymm (forms_le.mpr (Submodule.span_le.mpr Ideal.subset_span))
  (Ideal.span_le.mpr fun _ hp=>forms_mem (Submodule.subset_span hp))

def picked(F:κ→MvPolynomial σ E)(s:Finset κ)(n:ℕ):=
 {p | ∃b⊆s,b.card=n∧(∏i∈b,F i)=p}

def picks(F:κ→MvPolynomial σ E)(s:Finset κ)(n:ℕ):=
 Submodule.span E (picked F s n)

theorem picks_sub(hF:∀i,F i∈V)(s:Finset κ)(n:ℕ):
  picks F s n≤V^n:=by
 apply Submodule.span_le.mpr
 rintro _ ⟨b,hb,rfl,rfl⟩
 clear hb
 induction b using Finset.induction_on with
 | empty=>simp[Submodule.one_le.mp (le_refl (1:Submodule E (MvPolynomial σ E)))]
 | @insert i b hi ih=>
  rw[prod_insert hi,card_insert_of_notMem hi,pow_succ']
  exact Submodule.mul_mem_mul (hF _) ih

theorem picks_insert(he:e∈s)(n:ℕ):
  Ideal.span {F e}*forms (picks F (s.erase e) n)≤forms (picks F s (n+1)):=by
 rw[picks,forms_span,picks,forms_span]
 change Submodule.span (MvPolynomial σ E) {F e} *
  Submodule.span (MvPolynomial σ E) _≤_
 rw[Submodule.span_mul_span]
 apply Submodule.span_le.mpr
 rintro _ ⟨a,ha,p,⟨b,hb,rfl,rfl⟩,rfl⟩
 obtain rfl:=Set.mem_singleton_iff.mp ha
 have hn:e∉b:=fun h=>notMem_erase _ _ (hb h)
 exact Ideal.subset_span ⟨insert e b,insert_subset he (hb.trans (erase_subset ..)),
  card_insert_of_notMem hn,prod_insert hn⟩

theorem pick_unit(F:κ→MvPolynomial σ E)(s:Finset κ):
  forms (picks F s 0)= ⊤ := by
 apply(Ideal.eq_top_iff_one _).mpr
 exact forms_mem (Submodule.subset_span ⟨∅,empty_subset _,card_empty,prod_empty⟩)

end Aster71
end
end

/- AsterPickGen71 -/
section
/-! As long as every sufficiently large subset generates the original
ideal locally, products of distinct sites generate its powers locally. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise

variable{E σ:Type} [Field E]
 {P I J D A:Ideal (MvPolynomial σ E)}{g:MvPolynomial σ E}
 {x:σ→E}{q t n d:ℕ}{a b:ℚ}

variable{ι:Type}{T:Finset ι}{u:ι→σ→E}{V:Submodule E (MvPolynomial σ E)}

variable{W U B:Submodule E (MvPolynomial σ E)}{l m r:ℕ}

variable{z:ι}{k i:ℕ}{A' B':Ideal (MvPolynomial σ E)}

variable{κ:Type} [DecidableEq κ]{F:κ→MvPolynomial σ E}
 {s b c:Finset κ}{e:κ}{f:Set (MvPolynomial σ E)}

def siteIdeal(F:κ→MvPolynomial σ E)(s:Finset κ):=Ideal.span (F '' (s:Set κ))

theorem siteIdeal_mul(h:∀e∈s,Ideal.span {F e}*J≤A):
  siteIdeal F s*J≤A:=by
 apply Ideal.mul_le.mpr
 intro a ha b hb
 induction ha using Submodule.span_induction with
 | mem p hp=>
  obtain⟨i,hi,rfl⟩:=hp
  exact h i hi (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) hb)
 | zero=>simp
 | add p q _ _ hp hq=>rw[add_mul];exact add_mem hp hq
 | smul r p _ hp=>rw[smul_eq_mul,mul_assoc];exact Ideal.mul_mem_left _ _ hp

theorem picks_generate(hF:∀i,F i∈V)
  (h:∀c⊆s,s.card<c.card+n→forms V≤P⊔siteIdeal F c⊔D*forms V):
  LocalGen P D (forms V^n) (forms (picks F s n)):=by
 refine⟨?_,((forms_mono (picks_sub hF _ _)).trans (forms_pow V n).le).trans le_sup_right⟩
 induction n generalizing s with
 | zero=>rw[pick_unit];simp
 | succ n ih=>
  have hh:=Ideal.mul_mono (h s (Subset.refl _) (by omega)) (le_refl (forms V^n))
  rw[Ideal.sup_mul,Ideal.sup_mul,mul_assoc,←pow_succ'] at hh
  refine hh.trans (sup_le (sup_le (Ideal.mul_le_left.trans
   (le_sup_left.trans le_sup_left)) ?_) le_sup_right)
  apply siteIdeal_mul
  intro i hi
  have hs:∀c⊆s.erase i,(s.erase i).card<c.card+n →
    forms V≤P⊔siteIdeal F c⊔D*forms V:=by
   intro c hc hn
   rw[card_erase_of_mem hi] at hn
   exact h c (hc.trans (erase_subset ..)) (by omega)
  have hm:=Ideal.mul_mono (le_refl (Ideal.span {F i})) (ih hs)
  rw[Ideal.mul_sup,Ideal.mul_sup,mul_left_comm _ D] at hm
  refine hm.trans (sup_le_sup (sup_le_sup Ideal.mul_le_right (picks_insert hi n)) ?_)
  rw[pow_succ']
  exact Ideal.mul_mono le_rfl (Ideal.mul_mono
   ((Ideal.span_singleton_le_iff_mem _).mpr (forms_mem (hF i))) le_rfl)

end Aster71
end
end

/- AsterPickVanish71 -/
section
/-! Every product meeting a miss set many times has high order at
the corresponding coefficient point. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise

variable{E σ:Type} [Field E]
 {P I J D A:Ideal (MvPolynomial σ E)}{g:MvPolynomial σ E}
 {x:σ→E}{q t n d:ℕ}{a b:ℚ}

variable{ι:Type}{T:Finset ι}{u:ι→σ→E}{V:Submodule E (MvPolynomial σ E)}

variable{W U B:Submodule E (MvPolynomial σ E)}{l m r:ℕ}

variable{z:ι}{k i:ℕ}{A' B':Ideal (MvPolynomial σ E)}

variable{κ:Type} [DecidableEq κ]{F:κ→MvPolynomial σ E}
 {s b c:Finset κ}{e:κ}{f:Set (MvPolynomial σ E)}

theorem product_vanish(hF:∀i,F i∈V)(h:∀i∈c,F i∈P⊔D*forms V)
  (b:Finset κ):
  Ideal.span {∏i∈b,F i}≤P⊔D^(b ∩ c).card*forms V^b.card:=by
 induction b using Finset.induction_on with
 | empty=>simp
 | @insert i b hi ih=>
  rw[prod_insert hi,←Ideal.span_singleton_mul_span_singleton,card_insert_of_notMem hi]
  by_cases hic:i∈c
  · have hn:i∉b ∩ c:=fun h=>hi (mem_inter.mp h).1
    rw[insert_inter_of_mem hic,card_insert_of_notMem hn,pow_succ',pow_succ' (forms V),
     mul_mul_mul_comm]
    exact below_product ((Ideal.span_singleton_le_iff_mem _).mpr (h i hic)) ih
  · rw[insert_inter_of_notMem hic,pow_succ',mul_left_comm]
    exact below_product ((Ideal.span_singleton_le_iff_mem _).mpr
     (Ideal.mem_sup_right (forms_mem (hF _)))) ih

theorem picks_vanish(hF:∀i,F i∈V)(h:∀i∈c,F i∈P⊔D*forms V)
  (hb:∀b⊆s,b.card=n→t≤(b ∩ c).card):
  forms (picks F s n)≤P⊔D^t*forms V^n:=by
 rw[picks,forms_span,Ideal.span_le]
 rintro _ ⟨b,hs,rfl,rfl⟩
 apply(Ideal.span_singleton_le_iff_mem _).mp
 exact(product_vanish hF h b).trans (sup_le_sup le_rfl
  (Ideal.mul_mono (Ideal.pow_le_pow_right (hb b hs rfl)) le_rfl))

theorem siteIdeal_union(F:κ→MvPolynomial σ E)(s c:Finset κ):
  siteIdeal F (s ∪ c)=siteIdeal F s⊔siteIdeal F c:=by
 rw[siteIdeal,siteIdeal,siteIdeal,coe_union,Set.image_union,Ideal.span_union]

theorem omit_sites(h:forms V≤P⊔siteIdeal F (s ∪ c)⊔D*forms V)
  (hc:∀i∈c,F i∈P⊔D*forms V):
  forms V≤P⊔siteIdeal F s⊔D*forms V:=by
 have hh:siteIdeal F c≤P⊔D*forms V:=by
  apply Ideal.span_le.mpr
  rintro _ ⟨i,hi,rfl⟩
  exact hc _ hi
 rw[siteIdeal_union,←sup_assoc] at h
 exact h.trans (sup_le (sup_le le_sup_left (hh.trans (sup_le_sup le_sup_left le_rfl)))
  le_sup_right)

end Aster71
end
end

end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
section
set_option autoImplicit false
set_option linter.unusedSectionVars false

/- AsterSites71 -/
section
/-! The actual grid yields a deterministic separator. Every 159810
distinct hits of one decoder include over 26635 misses of any other. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open ProximityPrize.Benchmark Koala73.Protocol MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise

variable{E σ:Type} [Field E]
 {P J D A:Ideal (MvPolynomial σ E)}{g:MvPolynomial σ E}
 {x:σ→E}{q t n d:ℕ}{a b:ℚ}

variable{f:Family}{T:Finset K}{u:K→σ→E}
 {V U:Submodule E (MvPolynomial σ E)}{z y:K}{F:I→MvPolynomial σ E}

structure Sites(f:Family) (P:Ideal (MvPolynomial σ E)) (V:Submodule E (MvPolynomial σ E))
  (T:Finset K)(u:K→σ→E)(F:I→MvPolynomial σ E):Prop where
 labels:T⊆f.labels
 entry:∀i,F i∈V
 generate:∀z∈T,∀c:Finset I,102333≤c.card →
  forms V≤P⊔siteIdeal F c⊔thick (u z) 1*forms V
 dead:∀z∈T,∀i∈f.misses z,F i∈P⊔thick (u z) 1*forms V
 point:∀z∈T,∃l U,U≤V ∧
  LocalGen P (thick (u z) 1) (thick (u z) 1*forms V^(l+1)) (forms U*forms V^l)

theorem Family.many_misses(hz:z∈f.labels)(hy:y∈f.labels)(hn:y≠z)
  (b:Finset I)(hb:b⊆f.hits z)(he:b.card=159810):
  26635≤(b ∩ f.misses y).card:=by
 have hu:b ∩ f.hits y⊆f.hits z ∩ f.hits y:=inter_subset_inter hb (Subset.refl _)
 have hh:=(card_le_card hu).trans (f.pair_hits hz hy hn.symm)
 have ha:=card_inter_add_card_sdiff b (f.hits y)
 rw[Family.misses,←sdiff_eq_inter_compl]
 omega

theorem Family.large_set(f:Family)(z:K)(c:Finset I)(hc:c⊆f.hits z)
  (hs:(f.hits z).card<c.card+159810):102333≤(c ∪ f.misses z).card:=by
 have hd:Disjoint c (f.hits z)ᶜ:=Finset.disjoint_left.mpr fun _ hi hi'=>
  mem_compl.mp hi' (hc hi)
 rw[Family.misses,card_union_of_disjoint hd,card_compl,IRSProfile.card_index]
 omega

theorem Sites.separate(h:Sites f P V T u F):
  ∃L:ℕ,∀t n:ℕ,7*t+L≤n→ Separates P (forms V^n) (V^n) T u t:=by
 apply Layered.separate
 intro z hz
 obtain⟨l,U,hu,hg⟩:=h.point z hz
 obtain⟨n,hn⟩:∃n:ℕ,n=159810:=⟨_,rfl⟩
 obtain⟨t,ht⟩:∃t:ℕ,t=26635:=⟨_,rfl⟩
 refine⟨l,U,picks F (f.hits z) n,hu,?_,hg,?_,?_⟩
 · rw[←hn]
   exact picks_sub h.entry (f.hits z) n
 · rw[←hn]
   exact picks_generate (n:=n) (s:=f.hits z) h.entry fun c hc hs=>
    omit_sites (h.generate z hz _ (f.large_set _ _ hc (by rwa[←hn]))) (h.dead z hz)
 · intro y hy h'
   rw[←hn,←ht,lands,thick_eq_pow]
   exact picks_vanish (n:=n) (s:=f.hits z) (t:=t) h.entry (h.dead y hy)
    (fun b hb he=>by
     rw[ht]
     exact Family.many_misses (h.labels hz) (h.labels hy) h' b hb (he.trans hn))

end Aster71
end
end

/- AsterKnock71 -/
section
/-! A triangular reduction for homogeneous ideal products. If a
smaller coefficient ideal already works, the next coefficient can be
added one row at a time using a bounded number of extra factors. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Finset
open scoped Classical Pointwise

variable{R:Type} [CommRing R]
 {A B C D F J Z₀:Ideal R}{q h:ℕ→R}{i j m n:ℕ}

def Kills(J C A Z₀:Ideal R):Prop:= ∃r:ℕ,A^(r+1)*Z₀≤C*J^r

theorem Kills.mono(h:Kills J C A Z₀)(hF:F≤Z₀):Kills J C A F:=by
 obtain⟨r,hr⟩:=h
 exact⟨r,(Ideal.mul_mono le_rfl hF).trans hr⟩

theorem knock(hA:A≤J)(hB:B≤J)(hZ:A*Z₀≤C⊔B*Z₀⊔J*F)
  (hF:A^(n+1)*F≤C*J^n)(m:ℕ):
  A^(n+1+m)*Z₀≤C*J^(n+m)⊔B^m*(A^(n+1)*Z₀):=by
 induction m with
 | zero=>simp
 | succ m ih=>
  have hv:A^(n+1+m.succ)*Z₀=(A^(n+1+m))*(A*Z₀):=by
   rw[show n+1+m.succ=n+1+m+1 by omega,←mul_assoc,←pow_succ]
  rw[hv]
  have hh:=Ideal.mul_mono (le_refl (A^(n+1+m))) hZ
  rw[Ideal.mul_sup,Ideal.mul_sup,mul_comm _ C,mul_left_comm _ B,mul_left_comm _ J] at hh
  have h1:A^(n+1+m)≤J^(n+m.succ):=by
   rw[show n+1+m=n+m.succ by omega]
   exact Ideal.pow_right_mono hA _
  refine hh.trans (sup_le (sup_le ((Ideal.mul_mono le_rfl h1).trans le_sup_left)
   ?_) ?_)
  · have h':=Ideal.mul_mono (le_refl B) ih
    rw[Ideal.mul_sup,mul_left_comm B C,←mul_assoc B (B^m),←pow_succ'] at h'
    rw[show n+m.succ=n+m+1 by omega,pow_succ' J]
    exact h'.trans (sup_le_sup (Ideal.mul_mono le_rfl (Ideal.mul_mono hB le_rfl)) le_rfl)
  · rw[pow_add A (n+1) m,mul_comm (A^(n+1)),mul_assoc (A^m)]
    have ht:=Ideal.mul_mono (Ideal.pow_right_mono hA m) hF
    rw[mul_left_comm (J^m) C,mul_comm (J^m) (J^n),←pow_add] at ht
    have hu:=Ideal.mul_mono (le_refl J) ht
    rw[mul_left_comm J C,←pow_succ'] at hu
    exact hu.trans le_sup_left

theorem Kills.add(hA:A≤J)(hB:B≤J)(hZ:A*Z₀≤C⊔B*Z₀⊔J*F)
  (hF:Kills J C A F)(hb:Kills J C B Z₀):Kills J C A Z₀:=by
 obtain⟨n,hn⟩:=hF
 obtain⟨m,hm⟩:=hb
 refine⟨n+(m+1),?_⟩
 rw[show n+(m+1)+1=n+1+(m+1) by omega]
 refine(knock hA hB hZ hn (m+1)).trans (sup_le le_rfl ?_)
 have hh:=Ideal.mul_mono hm (Ideal.pow_right_mono hA (n+1))
 rw[mul_assoc,mul_comm Z₀,mul_assoc C,←pow_add,show m+(n+1)=n+(m+1) by omega] at hh
 exact hh

end Aster71
end
end

/- AsterFoldKills71 -/
section
/-! Each successive coefficient may be eliminated modulo the lower
ones. Repack a whole block of rows as a single homogeneous condition. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Finset
open scoped Classical Pointwise

variable{R:Type} [CommRing R]
 {A B C D F J Z₀:Ideal R}{q h:ℕ→R}{i j m n:ℕ}

theorem Kills.zero(J C A:Ideal R):Kills J C A ⊥ :=
 ⟨0,by simp⟩

theorem Kills.bot(J C Z₀:Ideal R):Kills J C ⊥ Z₀:=
 ⟨0,by simp⟩

theorem Kills.row(hA:A≤J)(h:A*Z₀≤C⊔J*F)(hF:Kills J C A F):
  Kills J C A Z₀:=
 Kills.add hA (bot_le:(⊥ : Ideal R)≤J) (by simpa using h) hF (Kills.bot ..)

theorem Kills.of_linear(hA:A≤J)(hB:B≤J)
  (h:A*Z₀≤C⊔B*Z₀)(hb:Kills J C B Z₀):Kills J C A Z₀:=
 Kills.add hA hB (by simpa using h) (Kills.zero ..) hb

theorem Kills.fold(hA:A≤J)(hB:B≤J)
  (h:Kills J (C⊔B*Z₀) A Z₀)(hb:Kills J C B Z₀):Kills J C A Z₀:=by
 obtain⟨r,hr⟩:=h
 have hA':A^(r+1)≤J^(r+1):=Ideal.pow_right_mono hA _
 have hB':B*J^r≤J^(r+1):=by rw[pow_succ'];exact Ideal.mul_mono hB le_rfl
 have hb':Kills (J^(r+1)) (C*J^r) (B*J^r) Z₀:=by
  obtain⟨n,hn⟩:=hb
  refine⟨n,?_⟩
  rw[mul_pow,←pow_mul,←pow_mul,mul_right_comm,mul_assoc C,←pow_add]
  have hh:=Ideal.mul_mono hn (le_refl (J^(r*(n+1))))
  rw[mul_assoc C,←pow_add,show n+r*(n+1)=r+(r+1)*n by
   simp[mul_add,add_mul,add_comm,add_left_comm]] at hh
  exact hh
 rw[Ideal.sup_mul,mul_right_comm B] at hr
 obtain⟨n,hn⟩:=Kills.of_linear hA' hB' hr hb'
 rw[←pow_mul,←pow_mul,mul_assoc C,←pow_add] at hn
 refine⟨r+(r+1)*n,?_⟩
 rw[show r+(r+1)*n+1=(r+1)*(n+1) by rw[mul_add,mul_one];omega]
 exact hn

end Aster71
end
end

/- AsterConvolution71 -/
section
/-! A low vanishing convolution supplies a triangular system of
relations on each chart selected by the first nonzero coefficient. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Finset
open scoped Classical Pointwise

variable{R:Type} [CommRing R]
 {A B C D F J Z₀:Ideal R}{q h:ℕ→R}{i j m n:ℕ}

def rows(q:ℕ→R)(n:ℕ):=Ideal.span (q '' (Set.Iio n))

theorem row_mem(q:ℕ→R)(hi:i<n):q i∈rows q n:=
 Ideal.subset_span ⟨i,hi,rfl⟩

theorem rows_le(hh:∀i,h i∈D)(n:ℕ):rows h n≤D:=by
 apply Ideal.span_le.mpr
 rintro _ ⟨i,_,rfl⟩
 exact hh i

theorem rows_zero(q:ℕ→R):rows q 0= ⊥ := by
 simp[rows]

def convolution(q h:ℕ→R)(n:ℕ):= ∑i∈range (n+1),q i*h (n-i)

theorem edge(hq:∀i,q i∈J)(hh:∀i,h i∈D)
  (hc:convolution q h (i+j)∈C):
  q i*h j∈C⊔rows q i*D⊔J*rows h j:=by
 let A:=C⊔rows q i*D⊔J*rows h j
 have hs: ∑a∈(range (i+j+1)).erase i,q a*h (i+j-a)∈A:=by
  apply Submodule.sum_mem
  intro a ha
  obtain⟨hne,ha⟩:=mem_erase.mp ha
  have hm:=mem_range.mp ha
  rcases lt_or_gt_of_ne hne with hl|hl
  · exact Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.mul_mem_mul
     (row_mem q hl) (hh _)))
  · exact Ideal.mem_sup_right (Ideal.mul_mem_mul (hq _) (row_mem h (by omega)))
 have hu:convolution q h (i+j)∈A:=Ideal.mem_sup_left (Ideal.mem_sup_left hc)
 rw[convolution,←sum_erase_add _ _ (show i∈range (i+j+1) from mem_range.mpr (by omega)),
  Nat.add_sub_cancel_left] at hu
 exact(add_mem_cancel_left hs).mp hu

theorem row_product(hq:∀i,q i∈J)(hh:∀i,h i∈D)
  (hc:convolution q h (i+j)∈C):
  rows q (i+1)*rows h (j+1)≤C⊔rows q i*D⊔J*rows h j:=by
 change Submodule.span R (q '' (Set.Iio _))*Submodule.span R (h '' (Set.Iio _))≤_
 rw[Submodule.span_mul_span]
 apply Submodule.span_le.mpr
 rintro _ ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,rfl⟩
 change a< i+1 at ha
 change b<j+1 at hb
 by_cases h1:a=i
 · subst a
   by_cases h2:b=j
   · subst b
     exact edge hq hh hc
   · exact Ideal.mem_sup_right (Ideal.mul_mem_mul (hq _) (row_mem h (by omega)))
 · exact Ideal.mem_sup_left (Ideal.mem_sup_right
    (Ideal.mul_mem_mul (row_mem q (by omega)) (hh _)))

end Aster71
end
end

/- AsterRowKill71 -/
section
/-! The low convolution controls a power of the entire coefficient
ideal, even at a base point of the projective presentation. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Finset
open scoped Classical Pointwise

variable{R:Type} [CommRing R]
 {A B C D F J Z₀:Ideal R}{q h:ℕ→R}{i j m n:ℕ}

theorem Kills.extend(hA:A≤J)(hD:D≤Z₀⊔F)(hF:J*F≤C)
  (h:Kills J C A Z₀):Kills J C A D:=by
 obtain⟨r,hr⟩:=h
 refine⟨r,(Ideal.mul_mono le_rfl hD).trans ?_⟩
 rw[Ideal.mul_sup]
 refine sup_le hr ?_
 have hh:=Ideal.mul_mono (Ideal.pow_right_mono hA (r+1)) (le_refl F)
 rw[pow_succ' J,mul_right_comm J] at hh
 exact hh.trans (Ideal.mul_mono hF le_rfl)

theorem rows_kill(hq:∀i,q i∈J)(hh:∀i,h i∈D)
  (hd:D≤rows h m⊔F)(hf:J*F≤C)
  (hc:∀i<n,∀j<m,convolution q h (i+j)∈C):
  Kills J C (rows q n) D:=by
 induction n with
 | zero=>rw[rows_zero];exact Kills.bot ..
 | succ n ih=>
  have hN:=ih (fun i hi=>hc i (by omega))
  apply Kills.fold (rows_le hq _) (rows_le hq _) _ hN
  apply Kills.extend (rows_le hq _) hd (hf.trans le_sup_left)
  suffices ∀j≤ m,Kills J (C⊔rows q n*D) (rows q (n+1)) (rows h j)
    from this m le_rfl
  intro j hj
  induction j with
  | zero=>rw[rows_zero];exact Kills.zero ..
  | succ j ih=>
   exact Kills.row (rows_le hq _) (row_product hq hh (hc _ (by omega) _ hj))
    (ih (by omega))

end Aster71
end
end

/- AsterContactPoint71 -/
section
/-! Closing the first-order generation argument. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise

variable{E σ:Type} [Field E]
 {P I J D A:Ideal (MvPolynomial σ E)}{g:MvPolynomial σ E}
 {x:σ→E}{q t n d:ℕ}{a b:ℚ}

variable{ι:Type}{T:Finset ι}{u:ι→σ→E}{V:Submodule E (MvPolynomial σ E)}

variable{W U B:Submodule E (MvPolynomial σ E)}{l m r:ℕ}

variable{Q H:ℕ→MvPolynomial σ E}

theorem contact_point(hq:∀i,Q i∈J)(hh:∀i,H i∈D)
  (hd:D≤rows H 4⊔(P⊔D^2))(hj:J≤P⊔rows Q n⊔D*J)
  (hi:I≤P⊔D*J)
  (hc:∀i<n,∀j<4,convolution Q H (i+j)∈P⊔I⊔D^2*J):
  ∃l:ℕ,LocalGen P D (D*J^(l+1)) (I*J^l):=by
 have hf:J*(P⊔D^2)≤P⊔I⊔D^2*J:=by
  rw[Ideal.mul_sup,mul_comm J (D^2)]
  exact sup_le_sup (Ideal.mul_le_right.trans le_sup_left) le_rfl
 obtain⟨l,hl⟩:=rows_kill hq hh hd hf hc
 have hgen:LocalGen P D J (rows Q n):=
  ⟨hj,(rows_le hq _).trans le_sup_right⟩
 have he:=(hgen.pow (l+1)).left D
 rw[Ideal.sup_mul,Ideal.sup_mul,mul_assoc (D^2),←pow_succ',sq D,
  mul_assoc D,mul_comm _ D] at hl
 refine⟨l,?_,?_⟩
 · refine he.first.trans (sup_le (sup_le (le_sup_left.trans le_sup_left) ?_) le_sup_right)
   exact hl.trans (sup_le_sup (sup_le_sup Ideal.mul_le_left le_rfl) le_rfl)
 · have hv:=below_mul hi (J^l)
   rw[mul_comm _ I,mul_left_comm _ D,←pow_succ] at hv
   exact hv

end Aster71
end
end

/- AsterEvalCoeff71 -/
section
/-! Point evaluations at field scalars generate the coefficient space
of polynomials even when the coefficients belong to a larger ring. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open ProximityPrize.Benchmark Koala73.Protocol Polynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise

variable{E σ:Type} [Field E]
 {P J D A:Ideal (MvPolynomial σ E)}{g:MvPolynomial σ E}
 {x:σ→E}{q t n d:ℕ}{a b:ℚ}

variable{f:Family}{T:Finset K}{u:K→σ→E}
 {V U:Submodule E (MvPolynomial σ E)}{z y:K}{F:I→MvPolynomial σ E}

variable{p q:Polynomial (MvPolynomial σ E)}{w:Polynomial E}
 {i:ℕ}{c:E}{φ:MvPolynomial σ E →+* E}{m:ℕ}

theorem eval_in_space(h:∀i,p.coeff i∈V)(c:E):
  eval (MvPolynomial.C c) p∈V:=by
 rw[eval_eq_sum_range]
 apply Submodule.sum_mem
 intro j _
 rw[←map_pow,mul_comm,←MvPolynomial.algebraMap_eq,←Algebra.smul_def]
 exact V.smul_mem _ (h _)

theorem eval_in_ideal(h:∀i,p.coeff i∈J)(c:E):
  eval (MvPolynomial.C c) p∈J:=by
 rw[eval_eq_sum_range]
 exact Ideal.sum_mem _ fun j _=>Ideal.mul_mem_right _ _ (h _)

theorem eval_generates{κ:Type}{a:κ→E}{s:Finset κ}
  (ha:Function.Injective a)(hs:p.natDegree<s.card)(i:ℕ):
  p.coeff i∈siteIdeal (fun j=>eval (MvPolynomial.C (a j)) p) s:=by
 let W:=(siteIdeal (fun j=>eval (MvPolynomial.C (a j)) p) s).restrictScalars E
 change p.coeff i∈W
 by_contra hi
 obtain⟨L,hL,hL'⟩:=Submodule.exists_dual_map_eq_bot_of_notMem hi inferInstance
 let Q:=ofFn s.card (fun j=>L (p.coeff j))
 have hQ:Q.natDegree<s.card:=ofFn_natDegree_lt (by omega) _
 have hco (j:ℕ) (hj:j<s.card):Q.coeff j=L (p.coeff j):=
  ofFn_coeff_eq_val_of_lt _ hj
 have hv (j:κ) (hj:j∈s):eval (a j) Q=0:=by
  have hx:eval (MvPolynomial.C (a j)) p∈W:=Ideal.subset_span ⟨j,hj,rfl⟩
  have he:L (eval (MvPolynomial.C (a j)) p)=0:=by
   rw[←Submodule.mem_bot (R:=E),←hL']
   exact Submodule.mem_map.mpr ⟨_,hx,rfl⟩
  rw[eval_eq_sum_range' hs,map_sum] at he
  rw[eval_eq_sum_range' hQ,←he]
  apply sum_congr rfl
  intro l hl
  rw[hco l (mem_range.mp hl),←map_pow,mul_comm (p.coeff _),
   ←MvPolynomial.algebraMap_eq,←Algebra.smul_def,map_smul,smul_eq_mul,mul_comm]
 have hne:Q≠0:=by
  intro he
  apply hL
  have hi':i<s.card:=by
   by_contra! h
   exact hL (by rw[coeff_eq_zero_of_natDegree_lt (hs.trans_le h),map_zero])
  rw[←hco i hi',he,coeff_zero]
 exact hQ.not_ge (card_le_natDegree_of_injOn_of_eval_eq_zero hne ha.injOn hv)

theorem convolution_coeff{R:Type} [CommRing R](P Q:Polynomial R)(i:ℕ):
  (P*Q).coeff i=convolution P.coeff Q.coeff i:=by
 rw[coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
 rfl

end Aster71
end
end

/- AsterPalette71 -/
section
/-! Linear homogeneous coordinate forms of a numerator and denominator,
and of their error relative to a fixed decoder. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open ProximityPrize.Benchmark Koala73.Protocol Polynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise

variable{E σ:Type} [Field E]
 {P J D A:Ideal (MvPolynomial σ E)}{g:MvPolynomial σ E}
 {x:σ→E}{q t n d:ℕ}{a b:ℚ}

variable{f:Family}{T:Finset K}{u:K→σ→E}
 {V U:Submodule E (MvPolynomial σ E)}{z y:K}{F:I→MvPolynomial σ E}

variable{p q:Polynomial (MvPolynomial σ E)}{w:Polynomial E}
 {i:ℕ}{c:E}{φ:MvPolynomial σ E →+* E}{m:ℕ}

def pool(p q:Polynomial (MvPolynomial σ E)):=
 Submodule.span E (Set.range p.coeff ∪ Set.range q.coeff)

def wrong(p q:Polynomial (MvPolynomial σ E))(w:Polynomial E):=
 p-q*w.map MvPolynomial.C

def palette(p q:Polynomial (MvPolynomial σ E))(w:Polynomial E):=
 Submodule.span E (Set.range (wrong p q w).coeff)

theorem pool_left(p q:Polynomial (MvPolynomial σ E))(i:ℕ):
  p.coeff i∈pool p q:=Submodule.subset_span (Or.inl ⟨i,rfl⟩)

theorem pool_right(p q:Polynomial (MvPolynomial σ E))(i:ℕ):
  q.coeff i∈pool p q:=Submodule.subset_span (Or.inr ⟨i,rfl⟩)

theorem wrong_mem(p q:Polynomial (MvPolynomial σ E))(w:Polynomial E)(i:ℕ):
  (wrong p q w).coeff i∈pool p q:=by
 rw[wrong,coeff_sub,coeff_mul]
 apply sub_mem (pool_left _ _ _)
 apply Submodule.sum_mem
 intro a _
 rw[coeff_map,mul_comm,←MvPolynomial.algebraMap_eq,←Algebra.smul_def]
 exact(pool p q).smul_mem _ (pool_right _ _ _)

theorem wrong_sub(p q:Polynomial (MvPolynomial σ E))(w:Polynomial E):
  palette p q w≤pool p q:=by
 apply Submodule.span_le.mpr
 rintro _ ⟨i,rfl⟩
 exact wrong_mem p q w i

theorem palette_le{w:Polynomial E}:
  forms (palette p q w)≤J↔ ∀i,(wrong p q w).coeff i∈J:=by
 rw[palette,forms_span,Ideal.span_le,Set.range_subset_iff]
 rfl

theorem pool_generate(hp:∀i,(wrong p q w).coeff i∈J)
  (hq:∀i,q.coeff i∈A):forms (pool p q)≤J⊔A:=by
 rw[pool,forms_span,Ideal.span_le,Set.union_subset_iff,Set.range_subset_iff,Set.range_subset_iff]
 refine⟨fun i=> ?_,fun i=>Ideal.mem_sup_right (hq i)⟩
 refine Submodule.mem_sup.mpr ⟨_,hp i,(q*w.map MvPolynomial.C).coeff i,?_,?_⟩
 · rw[coeff_mul]
   exact Ideal.sum_mem _ fun j _=>Ideal.mul_mem_right _ _ (hq _)
 · rw[wrong,coeff_sub,sub_add_cancel]

theorem pool_residue(hp:∀i,(wrong p q w).coeff i∈P⊔D*forms (pool p q))
  (hq:∀i,q.coeff i∈A):forms (pool p q)≤P⊔A⊔D*forms (pool p q):=by
 rw[sup_right_comm]
 exact pool_generate hp hq

end Aster71
end
end

/- AsterLocalData71 -/
section
/-! A common denominator clears the full convolution. At a regular
sample the denominator is a unit to first order relative to any ideal. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open ProximityPrize.Benchmark Koala73.Protocol Polynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise

variable{E σ:Type} [Field E]
 {P J D A:Ideal (MvPolynomial σ E)}{g:MvPolynomial σ E}
 {x:σ→E}{q t n d:ℕ}{a b:ℚ}

variable{f:Family}{T:Finset K}{u:K→σ→E}
 {V U:Submodule E (MvPolynomial σ E)}{z y:K}{F:I→MvPolynomial σ E}

variable{p q:Polynomial (MvPolynomial σ E)}{w:Polynomial E}
 {i:ℕ}{c:E}{φ:MvPolynomial σ E →+* E}{m:ℕ}

variable{L:MvPolynomial σ E}{H:ℕ→MvPolynomial σ E}

structure LocalData(P:Ideal (MvPolynomial σ E)) (x:σ→E)
  (p q:Polynomial (MvPolynomial σ E))(w:Polynomial E)
  (L:MvPolynomial σ E)(H:ℕ→MvPolynomial σ E)(n:ℕ):Prop where
 small:q.natDegree≤102332
 bound:(wrong p q w).natDegree<n
 long:102336≤n
 live:MvPolynomial.eval x L≠0
 vanish:∀i,H i∈thick x 1
 cover:thick x 1≤rows H 4⊔(P⊔(thick x 1)^2)
 clear:∀i<n,L*(wrong p q w).coeff i-convolution q.coeff H i∈P

theorem cancel_at(hL:MvPolynomial.eval x L≠0)
  (hg:g∈J)(he:L*g∈P⊔thick x 1*J):
  g∈P⊔thick x 1*J:=by
 let c:MvPolynomial σ E:=MvPolynomial.C ((MvPolynomial.eval x L)⁻¹)
 have hc:1-c*L∈thick x 1:=by
  rw[thick_one,MvPolynomial.aeval_eq_eval]
  simp[c,hL]
 have hh:=add_mem (Ideal.mul_mem_left _ c he)
  (Ideal.mem_sup_right (Ideal.mul_mem_mul hc hg))
 rwa[sub_mul,one_mul,mul_assoc,add_comm,sub_add_cancel] at hh

section
variable(h:LocalData P x p q w L H n)
include h

theorem LocalData.inside(i:ℕ):
  (wrong p q w).coeff i∈P⊔thick x 1*forms (pool p q):=by
 by_cases hi:i<n
 · apply cancel_at h.live (forms_mem (wrong_mem p q w i))
   have hc:convolution q.coeff H i∈thick x 1*forms (pool p q):=by
    rw[mul_comm]
    exact Ideal.sum_mem _ fun j _=>Ideal.mul_mem_mul
     (forms_mem (pool_right p q j)) (h.vanish _)
   exact Submodule.mem_sup.mpr ⟨_,h.clear i hi,_,hc,sub_add_cancel _ _⟩
 rw[coeff_eq_zero_of_natDegree_lt (h.bound.trans_le (le_of_not_gt hi))]
 exact zero_mem _

theorem LocalData.point:
  ∃l U,U≤pool p q∧LocalGen P (thick x 1)
   (thick x 1*forms (pool p q)^(l+1)) (forms U*forms (pool p q)^l):=by
 have hr (i:ℕ):q.coeff i∈rows q.coeff 102333:=by
  by_cases hi:i<102333
  · exact row_mem _ hi
  rw[coeff_eq_zero_of_natDegree_lt (by have:=h.small;omega)]
  exact zero_mem _
 have hh:=pool_residue h.inside hr
 obtain⟨l,hl⟩:=contact_point (fun i=>forms_mem (pool_right p q i))
  h.vanish h.cover hh (palette_le.mpr h.inside)
  (fun i hi j hj=>by
   have ht:i+j<n:=by have:=h.long;omega
   apply Ideal.mem_sup_left
   have hm:(wrong p q w).coeff (i+j)∈forms (palette p q w):=
    forms_mem (Submodule.subset_span ⟨_,rfl⟩)
   have he:L*(wrong p q w).coeff (i+j)-(L*(wrong p q w).coeff (i+j)-convolution q.coeff H (i+j))∈P⊔forms (palette p q w):=sub_mem (Ideal.mem_sup_right (Ideal.mul_mem_left _ L hm))
    (Ideal.mem_sup_left (h.clear _ ht))
   rwa[sub_sub_cancel] at he)
 exact⟨l,_,wrong_sub p q w,hl⟩

end
variable{ρ:K →+* E}{v:E}

def gridValue(ρ:K →+* E)(v:E)(q:Polynomial (MvPolynomial σ E))(i:I):=
 eval (MvPolynomial.C (nodeAt ρ v i)) q

theorem local_dead
  (h:LocalData P x p q (translate ρ v (f.g z)) L H n)
  (i:I)(hi:i∈f.misses z)
  (hc:gridValue ρ v p i-gridValue ρ v q i*MvPolynomial.C (ρ (f.r i))∈P):
  gridValue ρ v q i∈P⊔thick x 1*forms (pool p q):=by
 let a:=ρ (f.r i)-ρ (eval (P1.node i) (f.g z))
 have ha:a≠0:=sub_ne_zero.mpr fun h'=>
  f.mem_misses.mp hi (ρ.injective h'.symm)
 have he:=eval_in_ideal h.inside (nodeAt ρ v i)
 rw[wrong,eval_sub,eval_mul,eval_map_apply,nodeAt,translate_eval] at he
 have hh:gridValue ρ v q i*MvPolynomial.C a∈P⊔thick x 1*forms (pool p q):=by
  have ht:=sub_mem he (Ideal.mem_sup_left hc)
  simp only[gridValue,nodeAt] at ht ⊢
  unfold a
  rw[map_sub MvPolynomial.C (ρ (f.r i)),mul_sub]
  rwa[sub_sub_sub_cancel_left] at ht
 have hu:=Ideal.mul_mem_right (MvPolynomial.C (a⁻¹)) _ hh
 rwa[mul_assoc,←map_mul,mul_inv_cancel₀ ha,map_one,mul_one] at hu

theorem local_sites(ht:T⊆f.labels)
  (hh:∀z∈T,∃L H,LocalData P (u z) p q (translate ρ v (f.g z)) L H n)
  (hc:∀i,gridValue ρ v p i-gridValue ρ v q i*MvPolynomial.C (ρ (f.r i))∈P):
  Sites f P (pool p q) T u (gridValue ρ v q):=by
 refine⟨ht,fun i=>eval_in_space (pool_right p q) _,?_,?_,?_⟩
 · intro z hz c hc
   obtain⟨L,H,h⟩:=hh z hz
   have hd:q.natDegree<c.card:=lt_of_le_of_lt h.small hc
   exact pool_residue h.inside (eval_generates (nodeAt_inj ρ v) hd)
 · intro z hz i hi
   obtain⟨L,H,h⟩:=hh z hz
   exact local_dead h i hi (hc i)
 · intro z hz
   obtain⟨L,H,h⟩:=hh z hz
   exact h.point

variable[Fintype σ]{G:Type} [Field G]{π:MvPolynomial σ E →+* G}
 {M:Motion E σ}{d:Derivation ℤ E E}

def rawError(M:Motion E σ)(d:Derivation ℤ E E)(w:Polynomial E)
  (n i:ℕ):MvPolynomial σ E:=
 if i<n then M.D^(n-i)*M.flow d i-M.D^n*MvPolynomial.C (w.coeff i) else 0

theorem rawError_zero(hw:∀i<n,
  MvPolynomial.eval x (M.flow d i)=(MvPolynomial.eval x M.D)^i*w.coeff i)
  (i:ℕ):rawError M d w n i∈thick x 1:=by
 unfold rawError
 split_ifs with hi
 · rw[thick_one,MvPolynomial.aeval_eq_eval,map_sub,map_mul,map_mul,map_pow,map_pow,
    MvPolynomial.eval_C,hw i hi,←mul_assoc,←pow_add,Nat.sub_add_cancel hi.le,sub_self]
 · exact zero_mem _

theorem rawError_image(hd:π M.D≠0)(w:Polynomial E)
  (i:ℕ)(hi:i<n):
  π (rawError M d w n i)=(π M.D)^n *
   ((unwind π M.D (M.flow d) n).coeff i-π (MvPolynomial.C (w.coeff i))):=by
 rw[rawError,ite_eq_left hi,map_sub,map_mul,map_pow,map_mul,map_pow,
  unwind_coeff hd (M.flow d) _ hi,←mul_assoc,←pow_add,Nat.sub_add_cancel hi.le,mul_sub]

theorem cleared_convolution(hd:π M.D≠0)(w:Polynomial E)(i:ℕ)(hi:i<n)
  (h:π (p.coeff i)=((q.map π)*unwind π M.D (M.flow d) n).coeff i):
  M.D^n*(wrong p q w).coeff i -
   convolution q.coeff (rawError M d w n) i∈RingHom.ker π:=by
 rw[RingHom.mem_ker,map_sub,sub_eq_zero,map_mul,map_pow,wrong,coeff_sub,map_sub,h,
  convolution_coeff,convolution_coeff,convolution,convolution,convolution,map_sum,map_sum,
  ←sum_sub_distrib,mul_sum]
 apply sum_congr rfl
 intro j hj
 rw[map_mul,map_mul,rawError_image hd w _ (by omega:i-j<n),coeff_map,coeff_map]
 ring

structure CoveredRows(P:Ideal (MvPolynomial σ E)) (x:σ→E)
  (M:Motion E σ)(d:Derivation ℤ E E)(w:Polynomial E)(n:ℕ):Prop where
 enough:thick x 1≤rows (rawError M d w n) 4⊔(P⊔(thick x 1)^2)

theorem at_regular(hM:M.Regular d x)(hd:π M.D≠0)
  (hw:∀i<n,MvPolynomial.eval x (M.flow d i) =
   (MvPolynomial.eval x M.D)^i*w.coeff i)
  (hc:CoveredRows (RingHom.ker π) x M d w n)
  (h:∀i<n,π (p.coeff i)=((q.map π)*unwind π M.D (M.flow d) n).coeff i)
  (hp:p.natDegree≤234368)(hq:q.natDegree≤102332)(hw':w.natDegree≤132051)
  (hn:234441<n):
  LocalData (RingHom.ker π) x p q w (M.D^n) (rawError M d w n) n:=by
 refine⟨hq,?_,by omega,?_,rawError_zero hw,hc.enough,fun i hi=>
  cleared_convolution hd w i hi (h i hi)⟩
 · have h':(w.map (MvPolynomial.C (σ:=σ))).natDegree≤132051:=(natDegree_map_le ..).trans hw'
   exact(natDegree_sub_le ..).trans_lt (max_lt (hp.trans_lt (by omega))
    ((natDegree_mul_le ..).trans_lt (by omega)))
 · rw[map_pow]
   exact pow_ne_zero _ hM.unit

end Aster71
end
end

/- AsterObserve71 -/
section
/-! The lower Taylor errors generate the coordinate differences in
the first infinitesimal neighbourhood, with one common clearing factor. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open ProximityPrize.Benchmark Koala73.Protocol Polynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise

variable{E:Type} [Field E]
 {P J D A:Ideal (MvPolynomial (Fin 4) E)}{g:MvPolynomial (Fin 4) E}
 {x:Fin 4→E}{q t n d:ℕ}{a b:ℚ}

variable{f:Family}{T:Finset K}{u:K→Fin 4→E}
 {V U:Submodule E (MvPolynomial (Fin 4) E)}{z y:K}{F:I→MvPolynomial (Fin 4) E}

variable{p q:Polynomial (MvPolynomial (Fin 4) E)}{w:Polynomial E}
 {i:ℕ}{c:E}  {m:ℕ}

variable{L:MvPolynomial (Fin 4) E}{H:ℕ→MvPolynomial (Fin 4) E}

variable{G:Type} [Field G]{π:MvPolynomial (Fin 4) E →+* G}
 {M:Motion E (Fin 4)}{d:Derivation ℤ E E}{ρ:K →+* E}{v:E}

variable{δ:Derivation ℤ G G}{a₀:Fin 4}

theorem Orbit.recovers(h:Orbit π M d δ)
  (hc:∀i,i+1<n→(i+1:E)≠0)(i:ℕ)(hi:i<n):
  δ^[i] (π (MvPolynomial.X M.value)) =
   (i.factorial:G)*(unwind π M.D (M.flow d) n).coeff i:=by
 induction i with
 | zero=>
  rw[Function.iterate_zero_apply,coeff_zero_eq_eval_zero,unwind_value _ _ _ hi,
   Motion.flow,Nat.factorial_zero,Nat.cast_one,one_mul]
 | succ i ih=>
  have hh:=Horizontal.recurrence.mp (h.horizontal hc) i (by omega)
  rw[Function.iterate_succ_apply',ih (by omega),Derivation.leibniz,
   Derivation.map_natCast,hh,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
   smul_eq_mul,smul_eq_mul,mul_zero,add_zero]
  ring

theorem Orbit.observed(h:Orbit π M d δ)
  (hc:∀i,i+1<n→(i+1:E)≠0)(hi:a₀.val<n)
  (ho:π (MvPolynomial.X a₀)=δ^[a₀.val] (π (MvPolynomial.X M.value)))
  (hx:x∈MvPolynomial.zeroLocus E (RingHom.ker π))
  (hu:MvPolynomial.eval x M.D≠0)
  (hw:∀i<n,MvPolynomial.eval x (M.flow d i) =
   (MvPolynomial.eval x M.D)^i*w.coeff i):
  offset x a₀∈rows (rawError M d w n) 4⊔(RingHom.ker π⊔(thick x 1)^2):=by
 let c:=MvPolynomial.C (σ:=Fin 4) (a₀.val.factorial:E)
 let p:=M.D^n*MvPolynomial.X a₀-c*(M.D^(n-a₀.val)*M.flow d a₀.val)
 have hp:p∈RingHom.ker π:=by
  have he:π c=(a₀.val.factorial:G):=by
   unfold c
   rw[map_natCast,map_natCast]
  rw[RingHom.mem_ker]
  unfold p
  rw[map_sub,map_mul,map_pow,map_mul,he,map_mul,map_pow,
   unwind_coeff h.denom (M.flow d) _ hi,←mul_assoc ((π M.D)^(n-a₀.val)),
   ←pow_add,Nat.sub_add_cancel hi.le,ho,h.recovers hc _ hi,sub_eq_zero]
  ring
 have hv:MvPolynomial.eval x p=0:=by
  rw[←MvPolynomial.aeval_eq_eval];exact hx p hp
 have he:x a₀=(a₀.val.factorial:E)*w.coeff a₀.val:=by
  unfold p c at hv
  rw[map_sub,map_mul,map_mul,map_mul,map_pow,map_pow,MvPolynomial.eval_X,
   MvPolynomial.eval_C,hw _ hi,←mul_assoc ((MvPolynomial.eval x M.D)^(n-a₀.val)),
   ←pow_add,Nat.sub_add_cancel hi.le,mul_left_comm (a₀.val.factorial:E),sub_eq_zero] at hv
  exact mul_left_cancel₀ (pow_ne_zero _ hu) hv
 rw[←sup_assoc,sq]
 apply cancel_at (L:=M.D^n) (by rw[map_pow];exact pow_ne_zero _ hu) (offset_mem _ _)
 apply Ideal.mem_sup_left
 rw[show M.D^n*offset x a₀=c*rawError M d w n a₀.val+p by
  unfold offset p c;rw[rawError,ite_eq_left hi,he,map_mul];ring]
 exact Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mul_mem_left _ _ (row_mem _ a₀.isLt)))
  (Ideal.mem_sup_right hp)

def Sees(π:MvPolynomial (Fin 4) E →+* G)(M:Motion E (Fin 4))
  (δ:Derivation ℤ G G)(x:Fin 4→E):Prop:=
 ∀A:Ideal (MvPolynomial (Fin 4) E),RingHom.ker π≤A→(thick x 1)^2≤A →
  (∀i:Fin 4,π (MvPolynomial.X i)=δ^[i.val] (π (MvPolynomial.X M.value)) →
   offset x i∈A)→thick x 1≤A

theorem Orbit.covers(h:Orbit π M d δ)
  (hc:∀i,i+1<n→(i+1:E)≠0)(hn:4≤n)
  (hx:x∈MvPolynomial.zeroLocus E (RingHom.ker π))
  (hu:MvPolynomial.eval x M.D≠0)
  (hw:∀i<n,MvPolynomial.eval x (M.flow d i) =
   (MvPolynomial.eval x M.D)^i*w.coeff i)
  (hs:Sees π M δ x):CoveredRows (RingHom.ker π) x M d w n:=
 ⟨hs _ (le_sup_left.trans le_sup_right) (le_sup_right.trans le_sup_right)
  (fun i hi=>h.observed hc (i.isLt.trans_le hn) hi hx hu hw)⟩

end Aster71
end
end

/- AsterLiftPair71 -/
section
/-! Degree-preserving polynomial lifts with a single common denominator. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open ProximityPrize.Benchmark Koala73.Protocol Polynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise

variable{E:Type} [Field E]
 {P J D A:Ideal (MvPolynomial (Fin 4) E)}{g:MvPolynomial (Fin 4) E}
 {x:Fin 4→E}{q t n d:ℕ}{a b:ℚ}

variable{f:Family}{T:Finset K}{u:K→Fin 4→E}
 {V U:Submodule E (MvPolynomial (Fin 4) E)}{z y:K}{F:I→MvPolynomial (Fin 4) E}

variable{p q:Polynomial (MvPolynomial (Fin 4) E)}{w:Polynomial E}
 {i:ℕ}{c:E}  {m:ℕ}

variable{L:MvPolynomial (Fin 4) E}{H:ℕ→MvPolynomial (Fin 4) E}

variable{G:Type} [Field G]{π:MvPolynomial (Fin 4) E →+* G}
 {M:Motion E (Fin 4)}{d:Derivation ℤ E E}{ρ:K →+* E}{v:E}

variable{A₀ B₀:Polynomial G}{s:ℕ}{b:f.Basis}{c₀:G}

theorem Fractions.finite_set(h:Fractions π)(s:Finset G):
  ∃c:G,c≠0∧ ∀a∈s,∃p,π p=c*a:=by
 induction s using Finset.induction_on with
 | empty=>exact⟨1,one_ne_zero,by simp⟩
 | @insert a s ha ih=>
  obtain⟨c,hc,hs⟩:=ih
  obtain⟨p,q,hq,hp⟩:=h a
  obtain⟨e,b,hb,he⟩:=h c
  refine⟨π b*c*π q,mul_ne_zero (mul_ne_zero hb hc) hq,?_⟩
  intro x hx
  rcases mem_insert.mp hx with rfl|hx
  · exact⟨e*p,by rw[map_mul,he,hp];ring⟩
  obtain⟨r,hr⟩:=hs x hx
  exact⟨b*r*q,by rw[map_mul,map_mul,hr];ring⟩

theorem lift_poly(h:∀a∈A₀.support.image A₀.coeff, ∃p,π p=c₀*a):
  ∃p:Polynomial (MvPolynomial (Fin 4) E),p.natDegree≤A₀.natDegree ∧
   p.map π=C c₀*A₀:=by
 choose! q hq using h
 let p:= ∑i∈A₀.support,monomial i (q (A₀.coeff i))
 refine⟨p,?_,?_⟩
 · unfold p
   apply natDegree_sum_le_of_forall_le
   exact fun i hi=>(natDegree_monomial_le _).trans (le_natDegree_of_mem_supp _ hi)
 ext i
 rw[coeff_map,coeff_C_mul]
 unfold p
 rw[finsetSum_coeff]
 by_cases hi:i∈A₀.support
 · rw[sum_eq_single_of_mem i hi]
   · rw[coeff_monomial,Finsupp.single_apply,ite_eq_left rfl,hq _ (mem_image_of_mem _ hi)]
   · exact fun j _ hj=>by rw[coeff_monomial,Finsupp.single_apply,ite_eq_right hj]
 · rw[sum_eq_zero,notMem_support_iff.mp hi,mul_zero,map_zero]
   intro j hj
   rw[coeff_monomial,Finsupp.single_apply,ite_eq_right (fun he:j=i=>hi (he ▸ hj))]

structure LiftsPair(π:MvPolynomial (Fin 4) E →+* G)
  (p q:Polynomial (MvPolynomial (Fin 4) E))(A B:Polynomial G)(c:G):Prop where
 unit:c≠0
 left:p.map π=C c*A
 right:q.map π=C c*B
 psize:p.natDegree≤A.natDegree
 qsize:q.natDegree≤B.natDegree

theorem Fractions.lifts_pair(h:Fractions π)(A B:Polynomial G):
  ∃p q c,LiftsPair π p q A B c:=by
 obtain⟨c,hc,he⟩:=h.finite_set (A.support.image A.coeff ∪ B.support.image B.coeff)
 obtain⟨p,hp,hp'⟩:=lift_poly (A₀:=A) (fun _ hx=>he _ (mem_union_left _ hx))
 obtain⟨q,hq,hq'⟩:=lift_poly (A₀:=B) (fun _ hx=>he _ (mem_union_right _ hx))
 exact⟨p,q,c,hc,hp',hq',hp,hq⟩

namespace Reconstruction
variable(r:Reconstruction π b ρ v M d n s)
def tp:=taylor (baseMap π v) r.num
def tq:=taylor (baseMap π v) r.den

theorem shifted_contact:
  Polynomial.X^n∣r.tp-r.tq*unwind π M.D (M.flow d) n:=by
 let U:=unwind π M.D (M.flow d) n
 have hh:r.tp-r.tq*U=C r.pair.A.leadingCoeff⁻¹ *
   (row π ρ v U b.P b.Q*r.pair.A+row π ρ v U b.R b.S*r.pair.B):=by
  simp only[tp,tq,num,den,Duo.mixP,Duo.mixQ,row,translate,A,B,back,
   map_add,taylor_mul,taylor_C,taylor_taylor,add_neg_cancel,taylor_zero,map_taylor,
   Polynomial.map_map]
  ring
 exact hh.symm ▸ dvd_mul_of_dvd_right r.pair.contact _

theorem shifted_grid(i:I):
  eval (baseMap π (nodeAt ρ v i)) r.tp =
   eval (baseMap π (nodeAt ρ v i)) r.tq*baseMap π (ρ (f.r i)):=by
 simp only[tp,tq,taylor_eval,nodeAt,map_sub,sub_add_cancel]
 change eval (((baseMap π).comp ρ) (P1.node i)) _ =
  eval (((baseMap π).comp ρ) (P1.node i)) _*((baseMap π).comp ρ) (f.r i)
 simp only[num,den,Duo.mixP,Duo.mixQ,eval_add,eval_mul,eval_map_apply,
  b.left i (mem_univ _),b.right i (mem_univ _),map_mul]
 ring

theorem lifted_contact(h:LiftsPair π p q r.tp r.tq c₀)(i:ℕ)(hi:i<n):
  π (p.coeff i)=((q.map π)*unwind π M.D (M.flow d) n).coeff i:=by
 have he:=Polynomial.X_pow_dvd_iff.mp r.shifted_contact i hi
 rw[coeff_sub,sub_eq_zero] at he
 rw[←coeff_map,h.left,h.right,mul_assoc,coeff_C_mul,coeff_C_mul,he]

theorem lifted_grid(h:LiftsPair π p q r.tp r.tq c₀)(i:I):
  gridValue ρ v p i-gridValue ρ v q i*MvPolynomial.C (ρ (f.r i))∈RingHom.ker π:=by
 rw[RingHom.mem_ker,map_sub,map_mul,gridValue,gridValue,←eval_map_apply,←eval_map_apply,
  h.left,h.right,eval_mul,eval_mul,eval_C]
 change c₀*eval (baseMap π (nodeAt ρ v i)) r.tp -
  c₀*eval (baseMap π (nodeAt ρ v i)) r.tq*baseMap π (ρ (f.r i))=0
 rw[r.shifted_grid,mul_assoc,sub_self]

theorem sites{a₀:Fin 4}(h:LiftsPair π p q r.tp r.tq c₀)
  (hjet:JetData f ρ v d u T a₀ n)(hval:M.value=0)
  (hreg:∀z∈T,M.Regular d (u z))
  (hsee:∀z∈T,Sees π M r.deriv (u z))
  (hx:∀z∈T,u z∈MvPolynomial.zeroLocus E (RingHom.ker π))
  (hs:s≤37236)(hn:234441<n):
  Sites f (RingHom.ker π) (pool p q) T u (gridValue ρ v q):=by
 have hphy:=r.physical hjet.constant hjet.unit hjet.fresh (by omega:0<n) hs
 have hp:p.natDegree≤234368:=h.psize.trans (by rw[tp,natDegree_taylor];exact hphy.num)
 have hq:q.natDegree≤102332:=h.qsize.trans (by rw[tq,natDegree_taylor];exact hphy.den)
 apply local_sites (n:=n) hjet.inside _ (r.lifted_grid h)
 intro z hz
 have hw:=(hreg z hz).run (fun i=>(translate ρ v (f.g z)).coeff i)
  (by rw[hval];exact hjet.init _ hz)
  (translated_derivative hjet.constant hjet.unit (f.g z)) hjet.char
 have ho:=r.orbit.covers hjet.char (by omega:4≤n) (hx _ hz)
  (hreg z hz).unit hw (hsee _ hz)
 have hw':(translate ρ v (f.g z)).natDegree≤132051:=by
  rw[translate,natDegree_taylor]
  exact(natDegree_map_le ..).trans (b.capDegree (hjet.inside hz))
 exact⟨_,_,at_regular (hreg z hz) r.orbit.denom hw ho (r.lifted_contact h) hp hq hw' hn⟩

end Reconstruction
end Aster71
end
end

/- AsterWidth71 -/
section
/-! Linear coefficient rank after extending scalars to the Taylor base. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open ProximityPrize.Benchmark Koala73.Protocol Polynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise

variable{E:Type} [Field E]
 {P J D A:Ideal (MvPolynomial (Fin 4) E)}{g:MvPolynomial (Fin 4) E}
 {x:Fin 4→E}{q t n d:ℕ}{a b:ℚ}

variable{f:Family}{T:Finset K}{u:K→Fin 4→E}
 {V U:Submodule E (MvPolynomial (Fin 4) E)}{z y:K}{F:I→MvPolynomial (Fin 4) E}

variable{p q:Polynomial (MvPolynomial (Fin 4) E)}{w:Polynomial E}
 {i:ℕ}{c:E}  {m:ℕ}

variable{L:MvPolynomial (Fin 4) E}{H:ℕ→MvPolynomial (Fin 4) E}

variable{G:Type} [Field G]{π:MvPolynomial (Fin 4) E →+* G}
 {M:Motion E (Fin 4)}{d:Derivation ℤ E E}{ρ:K →+* E}{v:E}

variable{A₀ B₀:Polynomial G}{s:ℕ}{b:f.Basis}{c₀:G}

variable{k:Type} [Field k][Algebra k E][Algebra k G][Algebra E G]
 [IsScalarTower k E G]{W:Submodule E G}

theorem coeff_rank_tower(k E:Type)[Field k][Field E][Algebra k E]
  [Algebra k G][Algebra E G][IsScalarTower k E G](A B:Polynomial G)(n:ℕ):
  Module.finrank E ↥(tableSpace E A B^n:Submodule E G)≤coeffRank k A B n:=by
 rw[coeffRank,tableSpace,tableSpace,Submodule.span_pow,Submodule.span_pow]
 apply Submodule.finrank_span_le_finrank_span
 induction n with
 | zero=>rw[pow_zero];exact Set.finite_singleton _
 | succ n ih=>rw[pow_succ];exact ih.mul (finite_entries A B)

theorem powered_image
  (θ:MvPolynomial (Fin 4) E →ₐ[E] G)(c:G)
  (h:∀p∈V,c*θ p∈W)(n:ℕ):
  ∀p∈V^n,c^n*θ p∈W^n:=by
 induction n with
 | zero=>
  intro p hp
  rw[pow_zero] at hp
  obtain⟨a,rfl⟩:=Submodule.mem_one.mp hp
  rw[pow_zero,pow_zero,one_mul,θ.commutes]
  exact Submodule.mem_one.mpr ⟨a,rfl⟩
 | succ n ih=>
  intro p hp
  rw[pow_succ] at hp
  refine Submodule.mul_induction_on hp (fun a ha b hb=> ?_) (fun a b ha hb=> ?_)
  · rw[pow_succ,pow_succ,map_mul,mul_mul_mul_comm]
    exact Submodule.mul_mem_mul (ih _ ha) (h _ hb)
  · rw[map_add,mul_add];exact add_mem ha hb

theorem holds_mix(h:∀i,A₀.coeff i∈W)
  (v:Polynomial E)(i:ℕ):
  ((v.map (algebraMap E G))*A₀).coeff i∈W:=by
 rw[coeff_mul]
 apply Submodule.sum_mem
 intro j _
 rw[coeff_map,←Algebra.smul_def]
 exact W.smul_mem _ (h _)

theorem holds_taylor(h:∀i,A₀.coeff i∈W)(v:E)(i:ℕ):
  (taylor (algebraMap E G v) A₀).coeff i∈W:=by
 rw[taylor_coeff,eval_eq_sum_range]
 apply Submodule.sum_mem
 intro j _
 rw[hasseDeriv_coeff,←map_pow,mul_comm,←Algebra.smul_def]
 apply W.smul_mem
 rw[←map_natCast (algebraMap E G),←Algebra.smul_def]
 exact W.smul_mem _ (h _)

theorem mix_in_table(A B:Polynomial G)(p q:Polynomial K)
  (ρ:K →+* E)(v:E)(i:ℕ):
  (taylor (algebraMap E G v)
   (p.map ((algebraMap E G).comp ρ)*A+q.map ((algebraMap E G).comp ρ)*B)).coeff i ∈
   tableSpace E A B:=by
 apply holds_taylor
 intro j
 rw[coeff_add,←Polynomial.map_map,←Polynomial.map_map]
 exact add_mem (holds_mix (fun l=>Submodule.subset_span (Or.inl ⟨l,rfl⟩)) _ _)
  (holds_mix (fun l=>Submodule.subset_span (Or.inr ⟨l,rfl⟩)) _ _)

end Aster71
end
end

/- AsterCover71 -/
section
/-! Degree-bounded separation by the actual continued numerator and
denominator. The common multiplier drops out independently in each degree. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open ProximityPrize.Benchmark Koala73.Protocol Polynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise

variable{E:Type} [Field E]
 {P J D A:Ideal (MvPolynomial (Fin 4) E)}{g:MvPolynomial (Fin 4) E}
 {x:Fin 4→E}{q t n d:ℕ}{a b:ℚ}

variable{f:Family}{T:Finset K}{u:K→Fin 4→E}
 {V U:Submodule E (MvPolynomial (Fin 4) E)}{z y:K}{F:I→MvPolynomial (Fin 4) E}

variable{p q:Polynomial (MvPolynomial (Fin 4) E)}{w:Polynomial E}
 {i:ℕ}{c:E}  {m:ℕ}

variable{L:MvPolynomial (Fin 4) E}{H:ℕ→MvPolynomial (Fin 4) E}

variable{G:Type} [Field G]{π:MvPolynomial (Fin 4) E →+* G}
 {M:Motion E (Fin 4)}{d:Derivation ℤ E E}{ρ:K →+* E}{v:E}

variable{A₀ B₀:Polynomial G}{s:ℕ}{b:f.Basis}{c₀:G}

section
variable{k:Type} [Field k][Algebra k E][Algebra k G][Algebra E G]
 [IsScalarTower k E G]{θ:MvPolynomial (Fin 4) E →ₐ[E] G}
 {a₀:Fin 4}

theorem Sites.cover(h:Sites f (RingHom.ker θ.toRingHom) V T u F)
  (h0:∃p∈V,θ p≠0)
  (hc:c₀≠0)(hw:∀p∈V,c₀*θ p∈tableSpace E A₀ B₀):
  Covered (RingHom.ker θ.toRingHom) T u (coeffRank k A₀ B₀):=by
 obtain⟨l,hl⟩:=h.separate
 refine⟨l,fun t n hn=> ?_⟩
 let L:=(LinearMap.mul E G (c₀^n)).comp θ.toLinearMap
 have hk:LinearMap.ker L≤(RingHom.ker θ.toRingHom).restrictScalars E:=by
  intro p hp
  change c₀^n*θ p=0 at hp
  exact(mul_eq_zero.mp hp).resolve_left (pow_ne_zero _ hc)
 have hr:FiniteDimensional E ↥(tableSpace E A₀ B₀^n:Submodule E G):=
  Fresh.table_finite _ _ _ _
 obtain⟨W,hW,hb,hh⟩:=(hl t n hn).smaller hk (powered_image θ c₀ hw n)
 refine⟨_,W,?_,hW,hb.trans (coeff_rank_tower k E _ _ n),hh⟩
 obtain⟨p,hp,he⟩:=h0
 intro h'
 exact he ((RingHom.ker_isPrime θ.toRingHom).mem_of_pow_mem n
  (h' (Ideal.pow_mem_pow (forms_mem hp) _)))

namespace Reconstruction

variable(r:Reconstruction θ.toRingHom b ρ v M d n s)

theorem lifted_span(h:LiftsPair θ.toRingHom p q r.tp r.tq c₀):
  ∀g∈pool p q,c₀⁻¹*θ g∈tableSpace E r.A r.B:=by
 let L:=(LinearMap.mul E G c₀⁻¹).comp θ.toLinearMap
 change pool p q≤(tableSpace E r.A r.B).comap L
 apply Submodule.span_le.mpr
 rintro _ (⟨i,rfl⟩|⟨i,rfl⟩)
 · change c₀⁻¹*θ.toRingHom (p.coeff i)∈tableSpace E r.A r.B
   rw[←coeff_map,h.left,coeff_C_mul,←mul_assoc,inv_mul_cancel₀ h.unit,one_mul]
   rw[tp,num,Duo.mixP,base_is]
   exact mix_in_table _ _ _ _ _ _ _
 · change c₀⁻¹*θ.toRingHom (q.coeff i)∈tableSpace E r.A r.B
   rw[←coeff_map,h.right,coeff_C_mul,←mul_assoc,inv_mul_cancel₀ h.unit,one_mul]
   rw[tq,den,Duo.mixQ,base_is]
   exact mix_in_table _ _ _ _ _ _ _

theorem cover_theta(hjet:JetData f ρ v d u T a₀ n)(hval:M.value=0)
  (hreg:∀z∈T,M.Regular d (u z))
  (hsee:∀z∈T,Sees θ.toRingHom M r.deriv (u z))
  (hx:∀z∈T,u z∈MvPolynomial.zeroLocus E (RingHom.ker θ.toRingHom))
  (hs:s≤37236)(hn:234441<n):
  Covered (RingHom.ker θ.toRingHom) T u (coeffRank k r.A r.B):=by
 obtain⟨p,q,c,h⟩:=r.clear.lifts_pair r.tp r.tq
 apply(r.sites h hjet hval hreg hsee hx hs hn).cover _ (inv_ne_zero h.unit) (r.lifted_span h)
 refine⟨q.coeff 0,pool_right p q 0,?_⟩
 change θ.toRingHom (q.coeff 0)≠0
 rw[←coeff_map,h.right,coeff_C_mul,tq,taylor_coeff_zero]
 exact mul_ne_zero h.unit (r.unit hjet.fresh (by omega))

end Reconstruction
end

section
variable{a₀:Fin 4}
variable{k₀:Type} [Field k₀][Algebra k₀ G]

theorem Reconstruction.covered(r:Reconstruction π b ρ v M d n s)
  (κ:k₀ →+* E)
  (hκ:∀c:k₀,baseMap π (κ c)=algebraMap k₀ G c)
  (hjet:JetData f ρ v d u T a₀ n)(hval:M.value=0)
  (hreg:∀z∈T,M.Regular d (u z))
  (hsee:∀z∈T,Sees π M r.deriv (u z))
  (hx:∀z∈T,u z∈MvPolynomial.zeroLocus E (RingHom.ker π))
  (hs:s≤37236)(hn:234441<n):
  Covered (RingHom.ker π) T u (coeffRank k₀ r.A r.B):=by
 letI:=κ.toAlgebra
 letI:=(baseMap π).toAlgebra
 letI:IsScalarTower k₀ E G:=IsScalarTower.of_algebraMap_eq fun a=>(hκ a).symm
 let θ₀:MvPolynomial (Fin 4) E →ₐ[E] G:={π with commutes':=fun _=>rfl}
 exact Reconstruction.cover_theta (θ:=θ₀) (k:=k₀) r hjet hval hreg hsee hx hs hn
end

end Aster71
end
end

/- AsterScalarRank71 -/
section
/-! The scalar coefficient bound at arbitrary dimension, assuming the
physical equations, plus the singular determinant, cut out a component. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}

variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}

local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}

variable{A B:Polynomial H}{χ:K →+* H}{z w:H}

variable{r:Rate}{W:Coord→ℕ}{l:ℕ}

variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}

variable[Algebra k F][Infinite E]

theorem Reconstruction.scalar_rank
  (g:Reconstruction φ b ι (ν Polynomial.X) (scalarMotion d R) d n r.x)
  (hc:∀c:k,baseMap φ (lifted E c)=algebraMap k F c)
  (hi:ι=(lifted E).comp κ₀)(hd:NaturalDeriv k d)
  (hf:∀i,nodeAt ι (ν Polynomial.X) i≠0)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hW:(scalarMotion d R).Small W s)(hw:∀j,j≠0→1≤W j)(hs:0<s)
  (hR:R∈RingHom.ker φ)(hR':ShortEq k R)
  (hcut:ChartBound k (RingHom.ker φ)
   ((scalarMotion d R).check d b ι (ν Polynomial.X) n r.x) m)
  (hm:dim (RingHom.ker φ)=m+1)
  (he:(MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff<e)
  (ha:e*2^(m+1)*((51000*s:ℕ):ℚ)^m≤((m+1:ℕ):ℚ)*a):
  Cap (coeffRank k g.A g.B) (m+1) a:=by
 let H:=FractionRing (Polynomial F)
 letI:=(freshMap k E F H).toAlgebra
 have h:Fresh k F E H:=fun p=>freshMap_apply p
 obtain⟨δ,hδ⟩:=natural_exists F H
 let θ:=newPoint E H g.num g.den
 have hp:0<n:=by omega
 have hι (a:K):d (ι a)=0:=by rw[hi,RingHom.comp_apply,hd.constant]
 have ho:=g.old hd hc hι hf hp hr.bounds.2.2.1
 have hker:=ho.specialize h
 have hgen:∀S∈RingHom.ker φ,ShortEq k S→ S∈RingHom.ker θ.toRingHom:=
  fun _=>ho.extend h hchar
 have hsep:φ (MvPolynomial.pderiv 3 R)≠0:=by
  have h0:φ (MvPolynomial.pderiv 3 R*MvPolynomial.pderiv 3 R)≠0:=g.orbit.denom
  rw[map_mul] at h0
  exact left_ne_zero_of_mul h0
 have hor:=ho.orbit h hd hδ (hgen _ hR hR') hsep
 have hθ:θ (MvPolynomial.X (scalarMotion d R).value) =
   algebraMap (Polynomial F) H g.num/algebraMap (Polynomial F) H g.den:=by
  change newPoint E H _ _ (MvPolynomial.X 0)=_
  rw[newPoint_var]
  change newJet H g.num g.den 0=_
  rw[newJet,rawJet,pow_one]
 have hQ:algebraMap (Polynomial F) H g.den≠0:=
  (map_ne_zero_iff _ (IsFractionRing.injective ..)).mpr fun h'=>
   g.unit hf hp (by rw[h',eval_zero])
 have hg:=g.continued h hc hi hd hδ hf hp
  (fun i hi'=>hchar i (by omega)) hor hker hθ
 refine g.rank h hc hi hQ hθ hg hr rfl hn hW hw hs ?_ hm he ha
 apply prime_antichain (RingHom.ker_isPrime _) hker (by omega)
 rw[hm]
 exact hcut _ (RingHom.ker_isPrime _) hker hgen (hg.singular g.upper (by omega))

end Aster71
end
end

/- AsterGrow71 -/
section
/-! A monomial tile containing a full ordinary simplex yields a
uniform lower bound on its leading affine coefficient. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise

variable{E σ:Type} [Field E][Fintype σ][Nonempty σ]
 {P I J D A:Ideal (MvPolynomial σ E)}{g:MvPolynomial σ E}
 {x:σ→E}{q t n d:ℕ}{a b:ℚ}

variable{B:Box σ}

theorem Box.grow_rank(hq:∀i,q*B.S i≤B.a)(hv:∀i,q*B.T i≤B.b)
  (n:ℕ)(P:Ideal (MvPolynomial σ E)):
  affineHilbertFunction P (n*q)≤affineHilbertFunction ((B.chart E).pull P) n:=by
 let L:=((B.chart E).factor P).toLinearMap.domRestrict
  (quotientDegreeLE ((B.chart E).pull P) n)
 have he:quotientDegreeLE P (n*q)≤LinearMap.range L:=by
  intro p hp
  obtain⟨g,hg,rfl⟩:=mem_quotientDegreeLE.mp hp
  have hw (W:σ→ℕ) (c:ℕ) (h:∀i,q*W i≤c):
    WeightCap W (c*n) g:=by
   let m:=univ.sup W
   apply(weight_ordinary (k:=m) (fun i=>le_sup (f:=W) (mem_univ i)) g).mono
   have hm:q*m≤c:=by
    obtain⟨j,_,hj⟩:=Finset.exists_mem_eq_sup univ univ_nonempty W
    unfold m
    rw[hj]
    exact h j
   exact(Nat.mul_le_mul_right m hg).trans (by
    rw[mul_assoc,mul_comm n];exact Nat.mul_le_mul_right _ hm)
  obtain⟨Q,hQ,hh⟩:=B.lift (hw _ _ hq) (hw _ _ hv)
  exact⟨⟨Ideal.Quotient.mk _ Q,mk_mem_quotientDegreeLE hQ⟩,by
   change Ideal.Quotient.mk P ((B.chart E).tile Q)=_
   rw[hh]⟩
 exact(Submodule.finrank_mono he).trans L.finrank_range_le

theorem Box.grow_coeff(hp:0<q)(hq:∀i,q*B.S i≤B.a)(hv:∀i,q*B.T i≤B.b)
  (hd:dim P=d):
  (affineHilbertPolynomial P).leadingCoeff*(q:ℚ)^d≤coeff (B.chart E) P d:=by
 by_contra! ht
 obtain⟨c,hc,hc'⟩:=exists_between ht
 have hl:c/(q:ℚ)^d<(affineHilbertPolynomial P).coeff d:=by
  rw[div_lt_iff₀ (by positivity)]
  rwa[Polynomial.leadingCoeff,show(affineHilbertPolynomial P).natDegree=d from hd] at hc'
 let U:=(B.chart E).pull P
 have hh:Cap (affineHilbertFunction U) d (coeff (B.chart E) P d):=
  ⟨_,((B.chart E).dimension P).trans_le hd.le,le_rfl,
   (eventually_eval_affineHilbertPolynomial U).mono fun _ h=>h.ge⟩
 obtain⟨N,hN⟩:=eventually_atTop.mp (lower_eventual hd hl)
 obtain⟨n,hn,he⟩:=((eventually_ge_atTop N).and (hh.strict hc)).exists
 have h':=hN (n*q) (hn.trans (Nat.le_mul_of_pos_right n hp))
 rw[Nat.cast_mul,mul_pow,←mul_assoc,mul_right_comm,div_mul_cancel₀ _ (by positivity)] at h'
 have hs:(affineHilbertFunction P (n*q):ℚ)≤affineHilbertFunction U n:=by
  exact_mod_cast Box.grow_rank hq hv n P
 exact h'.not_ge (hs.trans he.le)

end Aster71
end
end

end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
section
set_option autoImplicit false
set_option linter.unusedSectionVars false

/- AsterSolid71 -/
section
/-! Partial differentiation and prolongation preserve the ordinary and
coefficient degree bounds needed for continuing the short equation. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}

variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}

local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}

variable{A B:Polynomial H}{χ:K →+* H}{z w:H}

variable{r:Rate}{W:Coord→ℕ}{l:ℕ}

variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}

variable{Z₀:MvPolynomial Coord (Polynomial k)}{w₀ h₀:ℕ}

def PolyBox(k:Type)[Field k][Algebra (Polynomial k) E](w:ℕ)
  (R:MvPolynomial Coord E):Prop:=
 ∀i,∃p:Polynomial k,p.natDegree≤w∧algebraMap (Polynomial k) E p=R.coeff i

theorem polyBox_map(h:Height h₀ w₀ Z₀):PolyBox k w₀ (MvPolynomial.map ν Z₀):=by
 intro i
 refine⟨Z₀.coeff i,?_,(coeff_map ..).symm⟩
 by_cases hi:i∈Z₀.support
 · exact(Nat.le_add_right _ _).trans (h _ hi)
 · rw[notMem_support_iff.mp hi,Polynomial.natDegree_zero];omega

theorem PolyBox.zero:PolyBox k w₀ (0:MvPolynomial Coord E):=
 fun i=>⟨0,by simp,by simp⟩

theorem PolyBox.add(h:PolyBox k w₀ R)(g:PolyBox k w₀ S):
  PolyBox k w₀ (R+S):=by
 intro i
 obtain⟨p,hp,hp'⟩:=h i
 obtain⟨q,hq,hq'⟩:=g i
 exact⟨p+q,Polynomial.natDegree_add_le_of_degree_le hp hq,by rw[map_add,hp',hq',MvPolynomial.coeff_add]⟩

theorem PolyBox.sum{F:Coord→MvPolynomial Coord E}
  (h:∀i,PolyBox k w₀ (F i)):PolyBox k w₀ (∑i,F i):=by
 induction (univ:Finset Coord) using Finset.induction_on with
 | empty=>rw[sum_empty];exact PolyBox.zero
 | @insert i s hi ih=>rw[sum_insert hi];exact(h i).add ih

theorem PolyBox.pd(h:PolyBox k w₀ R)(i:Coord):
  PolyBox k w₀ (pderiv i R):=by
 intro j
 obtain⟨p,hp,hp'⟩:=h (j+Finsupp.single i 1)
 refine⟨p*((j i+1:ℕ):Polynomial k),?_,?_⟩
 · exact(Polynomial.natDegree_mul_le ..).trans (by rw[Polynomial.natDegree_natCast,add_zero];exact hp)
 · rw[map_mul,hp',map_natCast,coeff_pderiv,Nat.cast_add,Nat.cast_one]

theorem PolyBox.var(h:PolyBox k w₀ R)(i:Coord):
  PolyBox k w₀ (MvPolynomial.X i*R):=by
 intro j
 rw[coeff_X_mul']
 split
 · exact h _
 · exact⟨0,by simp,by simp⟩

theorem PolyBox.prolong(h:PolyBox k w₀ R)(hd:NaturalDeriv k d)(i:Coord):
  PolyBox k w₀ (dr d 1 (after i) R):=by
 rw[dr_apply,one_mul]
 refine PolyBox.add ?_ (PolyBox.sum ?_)
 · intro j
   obtain⟨p,hp,hp'⟩:=h j
   exact⟨Polynomial.derivative p,(Polynomial.natDegree_derivative_le p).trans
    ((Nat.sub_le _ _).trans hp),by rw[shift_coeff,←hp',hd]⟩
 · intro j
   unfold after
   split
   · exact(h.pd j).var _
   · rw[zero_mul];exact PolyBox.zero

theorem Derived.polyBox(h:Derived d R S)(hd:NaturalDeriv k d)
  (hR:PolyBox k w₀ R):PolyBox k w₀ S:=by
 induction h with
 | base=>exact hR
 | pd h i ih=>exact ih.pd _
 | up h i ih=>exact ih.prolong hd _

theorem PolyBox.descent(h:PolyBox k w₀ R):
  ∃F:MvPolynomial Coord (Polynomial k),MvPolynomial.map ν F=R ∧
   ∀i,(F.coeff i).natDegree≤w₀:=by
 have he:R∈Set.range (MvPolynomial.map ν):=by
  rw[mem_range_map_iff_coeffs_subset]
  intro c hc
  obtain⟨i,_,rfl⟩:=mem_coeffs_iff.mp hc
  obtain⟨p,_,hp⟩:=h i
  exact⟨p,hp⟩
 obtain⟨F,rfl⟩:=he
 refine⟨F,rfl,fun i=> ?_⟩
 obtain⟨p,hp,hp'⟩:=h i
 rw[coeff_map] at hp'
 rwa[←IsFractionRing.injective (Polynomial k) E hp']

theorem Derived.total(h:Derived d R S)(hR:R.totalDegree≤w₀):
  S.totalDegree≤w₀:=by
 suffices WeightCap (fun _=>1) w₀ S from total_of_cap this
 induction h with
 | base=>exact WeightCap.of_total hR
 | pd h i ih=>exact(ih.pd i).mono (Nat.sub_le _ _)
 | up h i ih=>exact dr_cap d _ _ WeightCap.one (after_one i) ih

theorem PolyBox.short (h:PolyBox k w₀ R)
  (hw:w₀≤1100000000) (ht:R.totalDegree≤251):ShortEq k R:=by
 obtain ⟨F,rfl,hF⟩:=h.descent
 have hf:F.support=(MvPolynomial.map ν F).support :=
  (support_map_of_injective _ (IsFractionRing.injective ..)).symm
 have hm (i) (hi:i∈F.support):Finsupp.degree i≤251 :=
  (le_totalDegree (hf ▸ hi)).trans ht
 refine ⟨F,1044,1135000000,⟨?_,?_⟩,by decide,rfl⟩
 · intro i hi
   have he:=hm i hi
   have hw':=hF i
   omega
 · intro i hi
   have ht':WeightCap Fin.val (251*3) (MvPolynomial.map ν F) :=
    (weight_ordinary (k:=3) (fun j:Coord => by omega) _).mono
     (Nat.mul_le_mul_right _ ht)
   have hx:=ht' i (hf ▸ hi)
   have hdeg:=hm i hi
   omega

theorem Derived.short(h:Derived d R S)(hd:NaturalDeriv k d)
  (hR:PolyBox k w₀ R)(hw:w₀≤1100000000)(ht:R.totalDegree≤251):
  ShortEq k S:=(h.polyBox hd hR).short hw (h.total ht)

end Aster71
end

/-! Exclusion of the scalar invariant surface obstruction using
the one-free-coordinate rank and the uniform local lower bound. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}

variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}

local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}

variable{A B:Polynomial H}{χ:K →+* H}{z w:H}

variable{r:Rate}{W:Coord→ℕ}{l:ℕ}

variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}

variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 [Infinite E]

theorem scale_price(c r l q v:ℕ)(L C₀:ℚ)
  (hc:95000≤c)(hr:49584≤r)(hl:0<l)
  (hs:l=3*q)(hv:0<v)(hp:0<L)(he:L*((q*v:ℕ):ℚ)^2≤C₀):
  30000000*v*L≤((c+1:ℚ)/l)*(r/l)*C₀:=by
 apply le_trans _ (mul_le_mul_of_nonneg_left he (by positivity:
   0≤((c+1:ℚ)/l)*(r/l)))
 rw[div_mul_div_comm,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
 rw[hs]
 push_cast
 have hc':(95000:ℚ)≤c:=by exact_mod_cast hc
 have hr':(49584:ℚ)≤r:=by exact_mod_cast hr
 have hv':(1:ℚ)≤v:=by exact_mod_cast (show 1≤v from hv)
 have hh:(270000000:ℚ)≤(c+1:ℚ)*r*v:=
  calc
   _≤(95000:ℚ)*49584*1:=by norm_num
   _≤_:=mul_le_mul (mul_le_mul (by linarith only[hc']) hr'
     (by norm_num) (by positivity)) hv' (by norm_num) (by positivity)
 calc
  _=270000000*(L*q^2*v):=by ring
  _≤((c+1:ℚ)*r*v)*(L*q^2*v):=mul_le_mul_of_nonneg_right hh (by positivity)
  _=_:=by ring

theorem Invariant.closed(h:Invariant D T b ι (ν Polynomial.X) d j₀ n r B₀ l s v₀ R)
  (hι:ι=(lifted E).comp κ₀)(hd:NaturalDeriv k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hv:0<v₀)(hl:l≤49584)(h3:3∣l)(hi:B₀.T=Fin.val)
  (ha:∀i,l*v₀*B₀.S i≤B₀.a)(hb:l*v₀≤B₀.b)
  (hR:ShortEq k R)
  (hcut:ChartBound k D ((scalarMotion d R).check d b ι (ν Polynomial.X) n r.x) 1):
  False:=by
 have hc:=hr.bounds.2.2.2.1
 have ht:=hr.bounds.2.2.2.2.2.1
 obtain⟨F,inst,φ,rfl,⟨g⟩⟩:=h.reconstruct hr (by omega) (by omega) (by omega)
 letI:=((baseMap φ).comp (lifted E:k →+* E)).toAlgebra
 have hbase:∀c:k,baseMap φ (lifted E c)=algebraMap k F c:=fun _=>rfl
 have hs:∀z∈T,Sees φ (scalarMotion d R) g.deriv (j₀ z):=by
  intro z _ A _ _ he
  exact point_le fun i=>he i (g.orbit.lower i)
 have hg:=g.covered (lifted E) hbase h.jets rfl h.regular hs h.heavy.sites
  hr.bounds.2.2.1 (by omega)
 let L:=(MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff
 have hp:0<L:=MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos h.heavy.prime.ne_top
 have hu:Cap (coeffRank k g.A g.B) 2 (204000*v₀*L):=by
  refine g.scalar_rank hbase hι hd h.jets.fresh hchar hr hn hn' h.speed₂
   (fun i hi'=>by rw[hi];omega) hv h.law hR hcut h.heavy.dim_eq
   (e:=2*L) (by change L<2*L;linarith) ?_
  push_cast
  apply le_of_eq
  ring
 have he (z:K) (hz:z∈T):∃t,ReducedBy (RingHom.ker φ) (j₀ z) 2 t:=by
  apply regular_two h.heavy.prime h.heavy.dim_eq (h.heavy.sites z hz) h.law
  have hi':=(h.regular z hz).unit
  change MvPolynomial.eval (j₀ z) (MvPolynomial.pderiv 3 R*MvPolynomial.pderiv 3 R)≠0 at hi'
  rw[map_mul] at hi'
  exact left_ne_zero_of_mul hi'
 have hm:=hg.mass h.heavy.prime h.heavy.dim_eq Dp he hu
  (b:=30000000*v₀*L) (by
   norm_num[Nat.factorial]
   linarith only[show 0<(v₀:ℚ)*L by positivity])
 apply h.heavy.excess
 refine cap_mono hm (fun _=>le_rfl) ?_
 have hl':=h.heavy.scale
 obtain⟨q,hq⟩:=h3
 have hq':0<q:=by omega
 apply scale_price _ _ _ q _ _ _ hc ht hl' hq hv hp
 apply Box.grow_coeff (by positivity) _ _ h.heavy.dim_eq
 · exact fun i=>(Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega:q≤l))).trans (ha i)
 · intro i
   rw[hi,mul_comm (q*v₀)]
   refine(Nat.mul_le_mul_right _ (show i.val≤3 by omega)).trans ?_
   rwa[←mul_assoc,←hq]

end Aster71
end

/-! Strong surface tariff in the presence of a second independent
physical equation. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}

variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}

local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}

variable{A B:Polynomial H}{χ:K →+* H}{z w:H}

variable{r:Rate}{W:Coord→ℕ}{l:ℕ}

variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}

variable{Z₀:MvPolynomial Coord (Polynomial k)}{w₀ h₀:ℕ}

variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀ b₀:ℕ}
 [Infinite E]

theorem JetData.solid[CharP E 2130706433]
  (h:JetData f ι (ν Polynomial.X) d j₀ T 3 n)(hs:Speeds B₀ l s v₀)
  (hι:ι=(lifted E).comp κ₀)(hd:NaturalDeriv k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hl:l≤49584)(h3:3∣l)(ha:l*v₀≤B₀.a)
  (hQ:Law R 3 b₀ w₀)(hb:2*(b₀-1)≤ s)(hw:2*(w₀-3)+1≤v₀)
  (hi:3∈R.vars)(bmax:b₀≤251)(hq:Prime R)
  (hR:PolyBox k h₀ R)(h₀':h₀≤1100000000)
  (haux:∃F,F∉Ideal.span {R}∧F.totalDegree≤7652∧ShortEq k F ∧
   ∀z∈T,eval (j₀ z) F=0):
  RateCap (B₀.chart E) (Ideal.span {R}) T j₀ (fun _=>1) 2 (7709500000/(l:ℚ)^2):=by
 obtain⟨F,hF,hF',hS,hFs⟩:=haux
 have hβ:=hr.bounds.2.2.2.2.2.2.2.2.2.1
 have hc:=hr.bounds.2.2.2.1
 have ht:=hr.bounds.2.2.2.2.2.1
 refine h.strong hs hr (by omega) (by omega) (by omega) (p:=2130706433)
  Dp hQ hb hw hi bmax hq ⟨F,hF,hF',hFs⟩ ?_
 intro P hP T' hT R' hder he
 have hmem:F∈P:=he.heavy.contains (hs.ordinary_charge F)
  (t:=1) Dp (by omega)
  (fun z hz=>thick_one.mpr (by rw[aeval_eq_eval];exact hFs _ (hT hz)))
 refine he.closed hι hd hchar hr hn hn' hs.index hl h3 hs.second ?_ hs.vertical
  (hder.short hd hR h₀' (hQ.ordinary.trans bmax))
  (chart_two hP (hR.short h₀' (hQ.ordinary.trans bmax)) hq hF hmem (Or.inl hS))
 · intro i
   rwa[hs.first,mul_one]

end Aster71
end
end

/- AsterGraph71 -/
section
/-! Linear laws A R+Q use a fourth coordinate J=(∂₂A)R. The graph
equation A J+(∂₂A)Q has nonzero last partial wherever A is a unit. -/
set_option maxHeartbeats 1050000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E F:Type} [Field E][Field F]{d:Derivation ℤ E E}
 {φ:MvPolynomial Coord E →+* F}{δ:Derivation ℤ F F}{M:Motion E Coord}
 {n b s v l w p:ℕ}{Q:MvPolynomial Coord E}{x:Coord→E}{i:Coord}
 {f:Family}{ι:K →+* E}{u:E}{j:K→ Coord→E}
 {T S:Finset K}{B:Box Coord}{r:Rate}{basis:f.Basis}
 {P:Ideal (MvPolynomial Coord E)}

structure Graph(E:Type) [Field E] where
 A:MvPolynomial Coord E
 Q:MvPolynomial Coord E
 lower:active A 2
 fixed:active Q 2
 univariate:active (pderiv 2 A) 0

namespace Graph
variable(G:Graph E)

def a:=pderiv 2 G.A
def law:=G.A*MvPolynomial.X 3+G.Q
def eqn:=G.A*MvPolynomial.X 3+G.a*G.Q
def base(d:Derivation ℤ E E):=dr d 1 (after (2:Coord))
def last(d:Derivation ℤ E E):=
 -(base d G.a)*G.Q-MvPolynomial.X 3*(base d G.A+MvPolynomial.X 3)
  - G.a*base d G.Q-MvPolynomial.X 3*pderiv 2 G.Q

def motion(d:Derivation ℤ E E):Motion E Coord where
 D:=G.A
 R:=base d G.A+MvPolynomial.X 3
 v:= ![G.A*MvPolynomial.X 1,G.A*MvPolynomial.X 2,-G.Q,G.last d]
 value:=0

theorem pd_law:pderiv 3 G.law=G.A:=by
 simp[law,Derivation.leibniz,G.lower.silent (by decide:(2:Coord)<3),
  G.fixed.silent (by decide:(2:Coord)<3)]

theorem pd_eqn:pderiv 3 G.eqn=G.A:=by
 have ha:pderiv 3 G.a=0:=G.univariate.silent Dp
 simp[eqn,Derivation.leibniz,G.lower.silent (by decide:(2:Coord)<3),
  G.fixed.silent (by decide:(2:Coord)<3),ha]

theorem rate_formula(d:Derivation ℤ E E){R:MvPolynomial Coord E}(h:active R 2):
  (G.motion d).differential d R=G.A*base d R-G.Q*pderiv 2 R:=by
 simp only[Motion.differential,dr_apply,base,Fin.sum_univ_succ,motion,
  Matrix.cons_val_zero,Matrix.cons_val_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
 have h3:pderiv (Fin.succ (Fin.succ (Fin.succ (0:Fin 1)))) R=0:=
  h.silent Dp
 rw[h3]
 change G.A*shift d R+(G.A*MvPolynomial.X 1*pderiv 0 R +
  (G.A*MvPolynomial.X 2*pderiv 1 R+(-G.Q*pderiv 2 R+G.last d*0))) =
  G.A*(1*shift d R+(MvPolynomial.X 1*pderiv 0 R +
  (MvPolynomial.X 2*pderiv 1 R+(0*pderiv 2 R+0*0))))-G.Q*pderiv 2 R
 ring

theorem diff_denom(d:Derivation ℤ E E):
  (G.motion d).differential d (G.motion d).D =
   (G.motion d).D*(G.motion d).R-G.eqn:=by
 change (G.motion d).differential d G.A=G.A*(base d G.A+MvPolynomial.X 3)-G.eqn
 rw[G.rate_formula d G.lower,eqn,a]
 ring

theorem diff_eqn(d:Derivation ℤ E E):
  (G.motion d).differential d G.eqn= -(MvPolynomial.X 3+pderiv 2 G.Q)*G.eqn:=by
 have ha:pderiv 2 G.a=0:=G.univariate.silent Dp
 have hx:(G.motion d).differential d (MvPolynomial.X 3)=G.last d:=by
  rw[Motion.differential,dr_X]
  rfl
 rw[eqn,map_add,Derivation.leibniz,Derivation.leibniz,hx,G.rate_formula _ G.lower,
  G.rate_formula (R:=G.a) _ (G.univariate.weaken (by decide:(0:Coord)≤2)),G.rate_formula _ G.fixed]
 change G.A*G.last d+MvPolynomial.X 3*(G.A*base d G.A-G.Q*G.a) +
  (G.a*(G.A*base d G.Q-G.Q*pderiv 2 G.Q) +
   G.Q*(G.A*base d G.a-G.Q*pderiv 2 G.a))=_
 rw[ha,last]
 ring

theorem orbit(hd:∀c,δ (φ (C c))=φ (C (d c)))
  (hv:∀i:Coord,i<3 →
   φ ((G.motion d).v i)=φ G.A*δ (φ (MvPolynomial.X i)))
  (he:φ G.eqn=0)(hu:φ G.A≠0):
  Orbit φ (G.motion d) d δ:=by
 have hh:=last_velocity (M:=G.motion d) hd hv G.eqn
 rw[he,G.diff_eqn,map_mul,he,mul_zero,map_zero,mul_zero,sub_zero,G.pd_eqn] at hh
 have hi:=(mul_eq_zero.mp hh.symm).resolve_right hu
 have ho (R:MvPolynomial Coord E):
   φ ((G.motion d).differential d R)=φ (G.motion d).D*δ (φ R):=by
  apply sub_eq_zero.mp
  rw[last_velocity (M:=G.motion d) hd hv R,hi,zero_mul]
 refine⟨ho,hu,mul_left_cancel₀ (show φ (G.motion d).D≠0 from hu) ?_⟩
 rw[←ho,G.diff_denom,map_sub,map_mul,he,sub_zero]

def point(x:Coord→E):Coord→E:=
 fun i=>if i=3 then eval x G.a*x 3 else x i

theorem keep{R:MvPolynomial Coord E}(h:active R 2):
  eval (G.point x) R=eval x R:=by
 apply hom_congr_vars _ _ rfl
 · ext a;simp
 intro i hi _
 have h':=h _ hi
 rw[eval_X,eval_X,point,ite_eq_right (by omega)]

theorem eval_eqn(h:eval x G.law=0):eval (G.point x) G.eqn=0:=by
 rw[law,eval_add,eval_mul,eval_X] at h
 rw[eqn,eval_add,eval_mul,G.keep G.lower,eval_X,point,ite_eq_left rfl,
  eval_mul,G.keep (R:=G.a) (G.univariate.weaken (by decide:(0:Coord)≤2)),G.keep G.fixed]
 change _+eval x G.a*eval x G.Q=0
 linear_combination (eval x G.a)*h

theorem regular(hx:Aligned d x 3)(he:eval x G.law=0)(hu:eval x G.A≠0):
  (G.motion d).Regular d (G.point x):=by
 have hv (i:Coord) (hi:i<3):
   eval (G.point x) ((G.motion d).v i)=eval (G.point x) G.A *
    d (eval (G.point x) (MvPolynomial.X i)):=by
  rw[eval_X,point,ite_eq_right hi.ne,hx i hi,G.keep G.lower]
  fin_cases i
  · change eval (G.point x) (G.A*MvPolynomial.X 1)=eval x G.A*x 1
    rw[eval_mul,G.keep G.lower,eval_X];rfl
  · change eval (G.point x) (G.A*MvPolynomial.X 2)=eval x G.A*x 2
    rw[eval_mul,G.keep G.lower,eval_X];rfl
  · change eval (G.point x) (-G.Q)=eval x G.A*x 3
    rw[eval_neg,G.keep G.fixed]
    rw[law,eval_add,eval_mul,eval_X] at he
    exact(eq_neg_of_add_eq_zero_left he).symm
  · contradiction
 have ho:=G.orbit (φ:=eval (G.point x)) (d:=d) (δ:=d)
  (fun c=>by rw[eval_C,eval_C]) hv (G.eval_eqn he) (by rwa[G.keep G.lower])
 refine⟨ho.denom,ho.rate,fun i=> ?_⟩
 have hh:=ho.coeff (MvPolynomial.X i)
 rw[Motion.differential,dr_X,eval_X] at hh
 exact hh

theorem jet(h:JetData f ι u d j T 3 n):JetData f ι u d (G.point ∘ j) T 2 n:=by
 refine⟨h.constant,h.unit,h.char,h.fresh,h.inside,h.values,h.init,fun z hz i hi=> ?_⟩
 fin_cases i
 · exact h.aligned _ hz 0 Dp
 · exact h.aligned _ hz 1 Dp
 · contradiction
 · contradiction

end Graph
end Aster71
end
end

/- AsterGraphCost71 -/
section
/-! Sharp speeds of the polynomial motion on the fourth-coordinate graph. -/
set_option maxHeartbeats 1050000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E F:Type} [Field E][Field F]{d:Derivation ℤ E E}
 {φ:MvPolynomial Coord E →+* F}{δ:Derivation ℤ F F}{M:Motion E Coord}
 {n b s v l w p:ℕ}{Q:MvPolynomial Coord E}{x:Coord→E}{i:Coord}
 {f:Family}{ι:K →+* E}{u:E}{j:K→ Coord→E}
 {T S:Finset K}{B:Box Coord}{r:Rate}{basis:f.Basis}
 {P:Ideal (MvPolynomial Coord E)}

variable{W:Coord→ℕ}{t:ℕ}

theorem active.reweight(h:active Q 2){V:Coord→ℕ}(hQ:WeightCap W n Q)
  (he:∀i:Coord,i≤2→V i=W i):WeightCap V n Q:=by
 intro a ha
 have he':Finsupp.weight V a=Finsupp.weight W a:=by
  rw[Finsupp.weight_eq_sum,Finsupp.weight_eq_sum]
  refine sum_congr rfl fun i _=> ?_
  by_cases hi:a i=0
  · simp[hi]
  have hy:=h i ((mem_vars_iff_mem_support i).mpr ⟨a,ha,Finsupp.mem_support_iff.mpr hi⟩)
  rw[he _ hy]
 rw[he'];exact hQ _ ha

namespace Graph
variable(G:Graph E)

theorem charge_base(d:Derivation ℤ E E)(hw₁:W 1=W 0+t)(hw₂:W 2=W 1+t)
  (hQ:WeightCap W n Q):WeightCap W (n+t) (base d Q):=by
 apply dr_cap d _ _ (WeightCap.one.mono (Nat.zero_le _)) _ hQ
 intro i
 fin_cases i
 · exact(WeightCap.var (w:=W) (1:Coord)).mono hw₁.le
 · exact(WeightCap.var (w:=W) (2:Coord)).mono hw₂.le
 · exact WeightCap.zero
 · exact WeightCap.zero

theorem charge(d:Derivation ℤ E E)(hw₁:W 1=W 0+t)(hw₂:W 2=W 1+t)
  (hw₃:W 3=s)(hw₀:W 0≤ s)(ht:t≤ s)
  (hA:WeightCap W (s-t) G.A)(hQ:WeightCap W (s+W 2) G.Q):
  (G.motion d).Small W s:=by
 have hx:WeightCap W s (MvPolynomial.X 3:MvPolynomial Coord E):=
  (WeightCap.var _).mono hw₃.le
 have hR:=((charge_base d hw₁ hw₂ hA).mono (by omega:s-t+t≤ s)).add hx
 have hf:WeightCap W (s+s) (-(base d G.a)*G.Q) ∧
   WeightCap W (s+s) (G.a*base d G.Q):=by
  by_cases hh:W 2≤ s-t
  · have ha:WeightCap W (s-t-W 2) G.a:=hA.pd 2
    constructor
    · exact((charge_base d hw₁ hw₂ ha).neg.mul hQ).mono (by omega)
    exact(ha.mul (charge_base d hw₁ hw₂ hQ)).mono (by omega)
  have hh':G.a=0:=by
   apply pderiv_eq_zero_of_notMem_vars
   intro h
   obtain⟨y,hy,hy'⟩:=coord_term h
   obtain⟨a,rfl⟩:=lower_term hy'
   have h':=hA _ hy
   rw[map_add,Finsupp.weight_single,one_smul] at h'
   omega
  rw[hh',map_zero,neg_zero,zero_mul,zero_mul]
  exact⟨WeightCap.zero,WeightCap.zero⟩
 refine⟨hA.mono (Nat.sub_le _ _),hR,?_,hw₀⟩
 intro i
 fin_cases i
 · exact(hA.mul (WeightCap.var (1:Coord))).mono (by change _≤W 0+s;omega)
 · exact(hA.mul (WeightCap.var (2:Coord))).mono (by change _≤W 1+s;omega)
 · change WeightCap W (W 2+s) (-G.Q)
   exact hQ.neg.mono (by omega)
 change WeightCap W (W 3+s) (G.last d)
 rw[hw₃,last]
 exact((hf.1.sub (hx.mul hR)).sub hf.2).sub ((hx.mul (hQ.pd 2)).mono (by omega))

structure Bounded(s v:ℕ):Prop where
 pos:0<v
 wide:v≤ s
 degA:G.A.totalDegree≤ s
 degQ:G.Q.totalDegree≤ s+1
 indA:WeightCap Fin.val (v-1) G.A
 indQ:WeightCap Fin.val (v+2) G.Q

variable{G}

theorem Bounded.ordinary(h:G.Bounded s v)(d:Derivation ℤ E E):
  (G.motion d).Small (four s) s:=by
 refine G.charge (t:=0) d rfl rfl rfl (show 1≤ s from h.pos.trans_le h.wide)
  (Nat.zero_le _) ?_ ?_
 · exact G.lower.reweight (WeightCap.of_total h.degA)
    (fun i hi=>by fin_cases i<;>first | rfl | contradiction)
 exact G.fixed.reweight (WeightCap.of_total h.degQ)
  (fun i hi=>by fin_cases i<;>first | rfl | contradiction)

theorem Bounded.index(h:G.Bounded s v)(d:Derivation ℤ E E):
  (G.motion d).Small (three v) v:=by
 refine G.charge (t:=1) d rfl rfl rfl (Nat.zero_le _) h.pos ?_ ?_
 · exact G.lower.reweight h.indA (fun i hi=>by fin_cases i<;>first | rfl | contradiction)
 exact G.fixed.reweight h.indQ (fun i hi=>by fin_cases i<;>first | rfl | contradiction)

end Graph
end Aster71
end
end

/- AsterGraphSpecial71 -/
section
/-! A graph orbit produces the ordinary derivative jet. Conversely the
last-coordinate substitution carries a scalar orbit back to the graph. -/
set_option maxHeartbeats 1050000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E F:Type} [Field E][Field F]{d:Derivation ℤ E E}
 {φ:MvPolynomial Coord E →+* F}{δ:Derivation ℤ F F}{M:Motion E Coord}
 {n b s v l w p:ℕ}{Q:MvPolynomial Coord E}{x:Coord→E}{i:Coord}
 {f:Family}{ι:K →+* E}{u:E}{j:K→ Coord→E}
 {T S:Finset K}{B:Box Coord}{r:Rate}{basis:f.Basis}
 {P:Ideal (MvPolynomial Coord E)}

namespace Graph
variable{G:Graph E}

def changeLast(G:Graph E):
  MvPolynomial Coord E →ₐ[E] MvPolynomial Coord E:=
 aeval (fun i=>if i=3 then G.a*MvPolynomial.X 3 else MvPolynomial.X i)

theorem change_X(G:Graph E)(i:Coord):
  G.changeLast (MvPolynomial.X i)=if i=3 then G.a*MvPolynomial.X 3 else MvPolynomial.X i:=
 aeval_X _ _

theorem change_C(G:Graph E)(c:E):G.changeLast (C c)=C c:=
 G.changeLast.commutes c

theorem change_low(G:Graph E)(h:active Q 2):G.changeLast Q=Q:=by
 change G.changeLast.toRingHom Q=RingHom.id _ Q
 apply hom_congr_vars _ _ rfl
 · exact RingHom.ext (fun c=>G.change_C c)
 intro i hi _
 have hv:=h _ hi
 exact(G.change_X i).trans (ite_eq_right (by omega))

theorem change_eqn(G:Graph E):G.changeLast G.eqn=G.a*G.law:=by
 rw[eqn,map_add,map_mul,G.change_X,ite_eq_left rfl,map_mul,
  G.change_low G.lower,G.change_low G.fixed,G.change_low (Q:=G.a) (active_pd G.lower),law]
 ring

theorem from_scalar(h:Orbit φ (scalarMotion d G.law) d δ)(he:φ G.law=0):
  Orbit (φ.comp G.changeLast.toRingHom) (G.motion d) d δ:=by
 have hu:φ G.A≠0:=by
  have h₀:φ (pderiv 3 G.law*pderiv 3 G.law)≠0:=h.denom
  rw[map_mul,G.pd_law] at h₀
  exact left_ne_zero_of_mul h₀
 apply G.orbit
 · intro c
   change δ (φ (G.changeLast (C c)))=φ (G.changeLast (C (d c)))
   rw[G.change_C,G.change_C,h.base]
 · intro i hi
   change φ (G.changeLast ((G.motion d).v i)) =
    φ (G.changeLast G.A)*δ (φ (G.changeLast (MvPolynomial.X i)))
   rw[G.change_low G.lower,G.change_X,ite_eq_right hi.ne]
   fin_cases i
   · change φ (G.changeLast (G.A*MvPolynomial.X 1)) =
      φ G.A*δ (φ (MvPolynomial.X 0))
     rw[map_mul,G.change_low G.lower,G.change_X,ite_eq_right Dp,map_mul,h.lower 1]
     rfl
   · change φ (G.changeLast (G.A*MvPolynomial.X 2)) =
      φ G.A*δ (φ (MvPolynomial.X 1))
     rw[map_mul,G.change_low G.lower,G.change_X,ite_eq_right Dp,map_mul,h.lower 2,h.lower 1]
     rfl
   · change φ (G.changeLast (-G.Q))=φ G.A*δ (φ (MvPolynomial.X 2))
     rw[map_neg,G.change_low G.fixed,map_neg]
     rw[law,map_add,map_mul] at he
     rw[←eq_neg_of_add_eq_zero_left he,h.lower 3,h.lower 2]
     rfl
   · contradiction
 · change φ (G.changeLast G.eqn)=0
   rw[G.change_eqn,map_mul,he,mul_zero]
 change φ (G.changeLast G.A)≠0
 rwa[G.change_low G.lower]

def jets(φ:MvPolynomial Coord E →+* F)(δ:Derivation ℤ F F):=
 eval₂Hom (baseMap φ) (fun i:Coord=>δ^[i.val] (φ (MvPolynomial.X 0)))

theorem jet_X(i:Coord):
  jets φ δ (MvPolynomial.X i)=δ^[i.val] (φ (MvPolynomial.X 0)):=
 eval₂Hom_X' ..

theorem jet_C(c:E):jets φ δ (C c)=φ (C c):=eval₂Hom_C ..

theorem graph_jet(h:Orbit φ (G.motion d) d δ){i:Coord}(hi:i<3):
  jets φ δ (MvPolynomial.X i)=φ (MvPolynomial.X i):=by
 have h₀:=h.coeff (MvPolynomial.X 0)
 have h₁:=h.coeff (MvPolynomial.X 1)
 rw[Motion.differential,dr_X] at h₀ h₁
 change φ (G.A*MvPolynomial.X 1)=φ G.A*δ (φ (MvPolynomial.X 0)) at h₀
 change φ (G.A*MvPolynomial.X 2)=φ G.A*δ (φ (MvPolynomial.X 1)) at h₁
 rw[map_mul] at h₀ h₁
 have hu:φ G.A≠0:=h.denom
 have ht:=mul_left_cancel₀ hu h₀
 have ht':=mul_left_cancel₀ hu h₁
 rw[jet_X]
 fin_cases i
 · rfl
 · exact ht.symm
 · exact((congrArg δ ht.symm).trans ht'.symm)
 · contradiction

theorem lowers(h:Orbit φ (G.motion d) d δ)(hQ:active Q 2):jets φ δ Q=φ Q:=
 hom_congr_vars (RingHom.ext fun c=>jet_C c)
  (fun i hi _=>graph_jet h (by have:=hQ _ hi;omega)) rfl

theorem law_jet(h:Orbit φ (G.motion d) d δ):jets φ δ G.law=0:=by
 have h₂:=h.coeff (MvPolynomial.X 2)
 rw[Motion.differential,dr_X] at h₂
 change φ (-G.Q)=φ G.A*δ (φ (MvPolynomial.X 2)) at h₂
 have hh:jets φ δ (MvPolynomial.X 3)=δ (φ (MvPolynomial.X 2)):=
  by
   rw[←graph_jet h (i:=2) Dp,jet_X,jet_X]
   exact Function.iterate_succ_apply' δ 2 _
 rw[law,map_add,map_mul,lowers h G.lower,lowers h G.fixed,hh,←h₂,map_neg,neg_add_cancel]

theorem restore(h:Orbit φ (G.motion d) d δ)(he:φ G.eqn=0):
  (jets φ δ).comp G.changeLast.toRingHom=φ:=by
 apply MvPolynomial.ringHom_ext
 · intro c
   change jets φ δ (G.changeLast (C c))=_
   rw[G.change_C,jet_C]
 intro i
 change jets φ δ (G.changeLast (MvPolynomial.X i))=_
 rw[G.change_X]
 split
 · subst i
   have hu:φ G.A≠0:=h.denom
   apply mul_left_cancel₀ hu
   have hj:=law_jet h
   rw[law,map_add,map_mul,lowers h G.lower,lowers h G.fixed] at hj
   rw[eqn,map_add,map_mul,map_mul] at he
   rw[map_mul,lowers h (Q:=G.a) (active_pd G.lower)]
   linear_combination (φ G.a)*hj-he
 exact graph_jet h (by omega)

theorem sees(h:Orbit φ (G.motion d) d δ)(he:φ G.eqn=0)
  (hx:x∈zeroLocus E (RingHom.ker φ))(hu:eval x G.A≠0):
  Sees φ (G.motion d) δ x:=by
 intro L hL hv hh
 refine regular_point hx (H:=G.eqn) he (by rwa[G.pd_eqn]) hL hv ?_
 intro i
 exact hh _ ((graph_jet h (i:=i.castSucc) (show i.val<3 from i.isLt)).symm.trans (jet_X _))

end Graph
end Aster71
end
end

/- AsterGraphRank71 -/
section
/-! Rank of the coefficient block for a singular invariant graph
component over a rational-function base. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}

variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}

local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}

variable{A B:Polynomial H}{χ:K →+* H}{z w:H}

variable{r:Rate}{W:Coord→ℕ}{l:ℕ}

variable{D:Ideal (MvPolynomial Coord E)}{G:Graph E}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}

variable[Algebra k F][Infinite E]

theorem Reconstruction.graph_old(g:Reconstruction φ b ι (ν Polynomial.X)
  (G.motion d) d n s)(he:NaturalDeriv k d)
  (hc:∀c:k,baseMap φ (lifted E c)=algebraMap k F c)
  (hc':∀a,d (ι a)=0)(hf:∀i,nodeAt ι (ν Polynomial.X) i≠0)
  (hn:0<n)(hs:s≤37236):
  OldPoint k (Graph.jets φ g.deriv) g.deriv g.num g.den:=by
 have hb:baseMap (Graph.jets φ g.deriv)=baseMap φ:=
  RingHom.ext fun c=>Graph.jet_C c
 have hx:Graph.jets φ g.deriv (MvPolynomial.X 0)=φ (MvPolynomial.X 0):=
  Graph.graph_jet g.orbit Dp
 refine⟨?_,?_,?_,?_⟩
 · rw[hb,hx]
   exact g.physical hc' he.var hf hn hs
 · rwa[hb]
 · intro c
   have hd:g.deriv (baseMap φ (lifted E c)) =
     baseMap φ (d (lifted E c)):=g.orbit.base _
   rw[←hc,hd,he.constant,map_zero]
 · intro i
   rw[hx,Graph.jet_X]

theorem Reconstruction.graph_rank
  (g:Reconstruction φ b ι (ν Polynomial.X) (G.motion d) d n r.x)
  (hc:∀c:k,baseMap φ (lifted E c)=algebraMap k F c)
  (hi:ι=(lifted E).comp κ₀)(hd:NaturalDeriv k d)
  (hf:∀i,nodeAt ι (ν Polynomial.X) i≠0)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hW:(G.motion d).Small W s)(hw:∀j,j≠0→1≤W j)(hs:0<s)
  (hR:G.eqn∈RingHom.ker φ)(hR':ShortEq k G.law)
  (hcut:∀I:Ideal (MvPolynomial Coord E),I.IsPrime→I≤RingHom.ker φ →
   G.eqn∈I→(G.motion d).check d b ι (ν Polynomial.X) n r.x∈I→dim I≤ m+1)
  (hm:dim (RingHom.ker φ)=m+1)
  (he:(MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff<e)
  (ha:e*2^(m+1)*((51000*s:ℕ):ℚ)^m≤((m+1:ℕ):ℚ)*a):
  Cap (coeffRank k g.A g.B) (m+1) a:=by
 let H:=FractionRing (Polynomial F)
 letI:=(freshMap k E F H).toAlgebra
 have h:Fresh k F E H:=fun p=>freshMap_apply p
 obtain⟨δ,hδ⟩:=natural_exists F H
 let θ₀:=newPoint E H g.num g.den
 let θ:=θ₀.comp G.changeLast
 have hp:0<n:=by omega
 have hι (a:K):d (ι a)=0:=by rw[hi,RingHom.comp_apply,hd.constant]
 have ho:=g.graph_old hd hc hι hf hp hr.bounds.2.2.1
 have hker:RingHom.ker θ.toRingHom≤RingHom.ker φ:=by
  intro R h'
  have hh:Graph.jets φ g.deriv (G.changeLast R)=0:=ho.specialize h h'
  have eq:=RingHom.congr_fun (Graph.restore g.orbit hR) R
  exact eq.symm.trans hh
 have hgen:θ₀ G.law=0:=
  ho.extend h hchar (Graph.law_jet g.orbit) hR'
 have hsep:Graph.jets φ g.deriv (MvPolynomial.pderiv 3 G.law)≠0:=by
  rw[G.pd_law,Graph.lowers g.orbit G.lower]
  exact g.orbit.denom
 have hor:Orbit θ.toRingHom (G.motion d) d δ:=
  Graph.from_scalar (ho.orbit h hd hδ hgen hsep) hgen
 have hθ:θ (MvPolynomial.X (G.motion d).value) =
   algebraMap (Polynomial F) H g.num/algebraMap (Polynomial F) H g.den:=by
  change newPoint E H _ _ (G.changeLast (MvPolynomial.X 0))=_
  rw[G.change_X,ite_eq_right Dp,newPoint_var]
  change newJet H g.num g.den 0=_
  rw[newJet,rawJet,pow_one]
 have hQ:algebraMap (Polynomial F) H g.den≠0:=
  (map_ne_zero_iff _ (IsFractionRing.injective ..)).mpr fun h'=>
   g.unit hf hp (by rw[h',eval_zero])
 have hg:=g.continued h hc hi hd hδ hf hp
  (fun i hi'=>hchar i (by omega)) hor hker hθ
 refine g.rank h hc hi hQ hθ hg hr rfl hn hW hw hs ?_ hm he ha
 apply prime_antichain (RingHom.ker_isPrime _) hker (by omega)
 rw[hm]
 refine hcut _ (RingHom.ker_isPrime _) hker ?_ (hg.singular g.upper (by omega))
 change θ₀ (G.changeLast G.eqn)=0
 rw[G.change_eqn,map_mul,hgen,mul_zero]

end Aster71
end
end

/- AsterGraphClear71 -/
section
/-! Clearing J from a weighted equation loses one power of A per
occurrence. The cleared degree is bounded even for huge determinants. -/
set_option maxHeartbeats 1050000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E F:Type} [Field E][Field F]{d:Derivation ℤ E E}
 {φ:MvPolynomial Coord E →+* F}{δ:Derivation ℤ F F}{M:Motion E Coord}
 {n b s v l w p:ℕ}{Q:MvPolynomial Coord E}{x:Coord→E}{i:Coord}
 {f:Family}{ι:K →+* E}{u:E}{j:K→ Coord→E}
 {T S:Finset K}{B:Box Coord}{r:Rate}{basis:f.Basis}
 {P:Ideal (MvPolynomial Coord E)}

namespace Projection

theorem back(h:active Q 2):lower E (sectionAt 0 Q)=Q:=by
 change ((lower E).comp (sectionAt 0)).toRingHom Q=RingHom.id _ Q
 apply hom_congr_vars _ _ rfl
 · ext a;simp[sectionAt,lower]
 intro i hi _
 have he:=h _ hi
 fin_cases i
 · simp[sectionAt,lower]
 · simp[sectionAt,lower]
 · simp[sectionAt,lower]
 · contradiction

end Projection
namespace Graph

variable{G:Graph E}{k:ℕ}

def merged(G:Graph E)(a:Coord →₀ ℕ)(c:E)(k:ℕ):=
 monomial (a.erase 3) c*(-(G.a*G.Q))^(a 3)*G.A^(k-a 3)

theorem merged_mask(G:Graph E)(a:Coord →₀ ℕ)(c:E)(k:ℕ):
  WeightCap (mask 2) 0 (G.merged a c k):=by
 have hu:WeightCap (mask 2) 0 G.a:=kept_iff.mpr (active_pd G.lower)
 have hv:WeightCap (mask 2) 0 (monomial (a.erase 3) c:MvPolynomial Coord E):=by
  apply kept_iff.mpr
  intro i hi
  by_cases he:c=0
  · simp[he] at hi
  rw[vars_monomial he] at hi
  have hi':=hi
  by_contra he
  have hi'':i=3:=by omega
  rw[hi'',Finsupp.support_erase] at hi'
  exact notMem_erase _ _ hi'
 exact((hv.mul ((hu.mul (kept_iff.mpr G.fixed)).neg.pow (a 3))).mul
  ((kept_iff.mpr G.lower).pow (k-a 3))).mono (by simp)

theorem Bounded.merged_cap(h:G.Bounded s v)(a:Coord →₀ ℕ)(c:E)
  (ha:Finsupp.weight (four s) a≤k*s):
  WeightCap (fun _=>1) (2*(k*s)) (G.merged a c k):=by
 rw[four_fee] at ha
 have hs:0<s:=h.pos.trans_le h.wide
 have hh:a 3≤k:=Nat.le_of_mul_le_mul_left
  (show s*a 3≤ s*k by rw[mul_comm s k];omega) hs
 have h₀:WeightCap (fun _=>1) (a 0+a 1+a 2)
   (monomial (a.erase 3) c:MvPolynomial Coord E):=by
  intro i hi
  have hh':=mem_singleton.mp (support_monomial_subset hi)
  subst i
  have ht:(fun _:Coord=>(1:ℕ))=four 1:=by
   funext i;fin_cases i<;>rfl
  rw[ht,four_fee];simp
 have h₁:WeightCap (fun _=>1) s G.A:=WeightCap.of_total h.degA
 have h₂:WeightCap (fun _=>1) (2*s) (-(G.a*G.Q)):=
  (((h₁.pd 2).mul (WeightCap.of_total h.degQ)).neg).mono (by omega)
 apply((h₀.mul (h₂.pow (a 3))).mul (h₁.pow (k-a 3))).mono
 rw[Nat.sub_mul,mul_left_comm (a 3) 2]
 rw[mul_comm s (a 3)] at ha
 omega

theorem merged_equiv(G:Graph E)(a:Coord →₀ ℕ)(c:E)(h:a 3≤k):
  Ideal.Quotient.mk (Ideal.span {G.eqn}) (G.merged a c k) =
   Ideal.Quotient.mk (Ideal.span {G.eqn}) ((monomial a c)*G.A^k):=by
 let π:=Ideal.Quotient.mk (Ideal.span {G.eqn})
 have he:π (-(G.a*G.Q))=π (MvPolynomial.X 3)*π G.A:=by
  rw[←map_mul,mul_comm (MvPolynomial.X 3)]
  have hh:π G.eqn=0:=Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  change π (G.A*MvPolynomial.X 3+G.a*G.Q)=0 at hh
  rw[map_add] at hh
  rw[map_neg]
  exact(eq_neg_of_add_eq_zero_left hh).symm
 have ha:monomial a c=monomial (a.erase 3) c*MvPolynomial.X 3^(a 3):=by
  rw[←monomial_add_single]
  apply congrArg (fun y:Coord →₀ ℕ=>monomial y c)
  ext j
  by_cases hj:j=3<;>simp[hj]
 change π (G.merged a c k)=π (monomial a c*G.A^k)
 rw[merged,map_mul,map_mul,map_pow,he,map_pow,ha,map_mul,map_mul,map_pow,map_pow,
  mul_pow,←mul_assoc,mul_assoc _ (π G.A^_),←pow_add,Nat.add_sub_of_le h]

theorem Bounded.clear(h:G.Bounded s v)(hQ:WeightCap (four s) (k*s) Q):
  ∃F,active F 2∧F.totalDegree≤2*(k*s) ∧
   F-Q*G.A^k∈Ideal.span {G.eqn}:=by
 let F:= ∑a∈Q.support,G.merged a (Q.coeff a) k
 refine⟨F,kept_iff.mp (WeightCap.sum fun a _=>G.merged_mask _ _ _),
  total_of_cap (WeightCap.sum fun a ha=>h.merged_cap _ _ (hQ _ ha)),?_⟩
 apply Ideal.Quotient.eq.mp
 unfold F
 conv_rhs=>rw[as_sum Q,sum_mul]
 rw[map_sum,map_sum]
 apply sum_congr rfl
 intro i hi
 apply G.merged_equiv i
 have hx:=hQ _ hi
 rw[four_fee] at hx
 exact Nat.le_of_mul_le_mul_left (show s*i 3≤ s*k by rw[mul_comm s k];omega)
  (h.pos.trans_le h.wide)

end Graph
end Aster71
end
end

/- AsterGraphTangent71 -/
section
/-! Invariance on the graph is controlled by a single equation on its
three-coordinate projection. -/
set_option maxHeartbeats 1050000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E F:Type} [Field E][Field F]{d:Derivation ℤ E E}
 {φ:MvPolynomial Coord E →+* F}{δ:Derivation ℤ F F}{M:Motion E Coord}
 {n b s v l w p:ℕ}{Q:MvPolynomial Coord E}{x:Coord→E}{i:Coord}
 {f:Family}{ι:K →+* E}{u:E}{j:K→ Coord→E}
 {T S:Finset K}{B:Box Coord}{r:Rate}{basis:f.Basis}
 {P:Ideal (MvPolynomial Coord E)}

namespace Projection
variable{D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
 {q t:MvPolynomial (Fin 3) E}

theorem repeated[CharP E p](hp:P.IsPrime)(he:base P=Ideal.span {q})
  (ht:D (Projection.lower E q)∉P)(hn:n<p)
  (h:Still D P n (Projection.lower E t))(ht':t≠0):
  n*q.totalDegree≤t.totalDegree:=by
 have hq:Projection.lower E q∈P:=show q∈base P from he.symm ▸ Ideal.mem_span_singleton_self _
 induction n generalizing t with
 | zero=>simp
 | succ n ih=>
  have h₁:t∈base P:=h.now
  rw[he,Ideal.mem_span_singleton] at h₁
  obtain⟨t,rfl⟩:=h₁
  have hg:=right_ne_zero_of_mul ht'
  rw[map_mul,mul_comm] at h
  have h₂:=ih (by omega) (Still.cancel hp hq ht (excludes_cast hp (by omega)) h) hg
  rw[totalDegree_mul_of_isDomain (left_ne_zero_of_mul ht') hg,Nat.succ_mul]
  omega

end Projection

namespace Graph
open Projection
variable{G:Graph E}{q:MvPolynomial (Fin 3) E}{k:ℕ}{c:ℚ}

theorem tangent(G:Graph E)(d:Derivation ℤ E E):
  Tangent ((G.motion d).differential d) (Ideal.span {G.eqn}):=by
 apply Tangent.principal
 rw[G.diff_eqn]
 exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)

theorem Bounded.extend(h:G.Bounded s v)(hp:P.IsPrime)
  (hG:G.eqn∈P)(hu:G.A∉P)(he:Projection.base P=Ideal.span {q})
  (hq:(G.motion d).differential d (Projection.lower E q)∈P):
  Tangent ((G.motion d).differential d) P:=by
 let D:=(G.motion d).differential d
 have hq':Projection.lower E q∈P:=
  show q∈Projection.base P from he.symm ▸ Ideal.mem_span_singleton_self _
 have hG':Ideal.span {G.eqn}≤P:=(Ideal.span_singleton_le_iff_mem _).mpr hG
 intro F hF
 have hs:0<s:=h.pos.trans_le h.wide
 obtain⟨H,hH,_,hm⟩:=h.clear (weight_ordinary (W:=four s) (k:=s)
  (fun i=>by fin_cases i<;>simp[four]<;>omega) F)
 have hH':sectionAt 0 H∈Projection.base P:=by
  change Projection.lower E (sectionAt 0 H)∈P
  rw[Projection.back hH]
  simpa using P.add_mem (hG' hm) (Ideal.mul_mem_right (G.A^F.totalDegree) _ hF)
 have hd:D H∈P:=by
  rw[←Projection.back hH]
  rw[he,Ideal.mem_span_singleton] at hH'
  obtain⟨U,hU⟩:=hH'
  rw[hU,map_mul,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
  exact P.add_mem (Ideal.mul_mem_right _ _ hq') (Ideal.mul_mem_left _ _ hq)
 have hv:D (H-F*G.A^F.totalDegree)∈P:=hG' (G.tangent d _ hm)
 rw[map_sub,Derivation.leibniz,smul_eq_mul,smul_eq_mul] at hv
 have ht:=P.sub_mem hd hv
 rw[sub_sub_cancel] at ht
 have hw:=P.sub_mem ht (Ideal.mul_mem_right (D (G.A^F.totalDegree)) _ hF)
 rw[add_sub_cancel_left] at hw
 exact(hp.mem_or_mem hw).resolve_left (fun e=>hu (hp.mem_of_pow_mem _ e))

theorem Bounded.transverse[CharP E p](h:G.Bounded s v)(hp:P.IsPrime)
  (hG:G.eqn∈P)(hu:G.A∉P)(he:Projection.base P=Ideal.span {q})
  (hQ:WeightCap (four s) (k*s) Q)
  (ht:Still ((G.motion d).differential d) P n Q)(hn:n<p)
  (hd:2*(k*s)<n*q.totalDegree)
  (hf:∃I:Ideal (MvPolynomial Coord E),
   I.IsPrime∧I≤P∧G.eqn∈I∧Q∉I):
  Tangent ((G.motion d).differential d) P:=by
 apply h.extend hp hG hu he
 by_contra hq
 obtain⟨F,hF,hF',hm⟩:=h.clear hQ
 have hst:Still ((G.motion d).differential d) P n (Projection.lower E (sectionAt 0 F)):=by
  rw[Projection.back hF]
  have hh:=(G.tangent d).inside ((Ideal.span_singleton_le_iff_mem _).mpr hG) hm n
  apply Still.mem_ideal.mp
  simpa using (Still.ideal _ _ n).add_mem (Still.mem_ideal.mpr hh) (Still.mem_ideal.mpr (ht.mul (G.A^k)))
 have hne:sectionAt 0 F≠0:=by
  intro hh
  obtain⟨I,hi,hle,hI,hnot⟩:=hf
  have hh':=Projection.back hF
  rw[hh,map_zero] at hh'
  have he':Ideal.span {G.eqn}≤I:=(Ideal.span_singleton_le_iff_mem _).mpr hI
  have hx:=he' hm
  rw[←hh',zero_sub,Ideal.neg_mem_iff] at hx
  exact hnot ((hi.mem_or_mem hx).resolve_right (fun e=>hu (hle (hi.mem_of_pow_mem _ e))))
 exact hd.not_ge ((repeated hp he hq hn hst hne).trans ((section_degree 0 F).trans hF'))

end Graph
end Aster71
end
end

/- AsterGraphTest71 -/
section
/-! The shifted determinant forces invariance on any graph surface
which exceeds the stated two-dimensional price. -/
set_option maxHeartbeats 1050000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E F:Type} [Field E][Field F]{d:Derivation ℤ E E}
 {φ:MvPolynomial Coord E →+* F}{δ:Derivation ℤ F F}{M:Motion E Coord}
 {n b s v l w p:ℕ}{Q:MvPolynomial Coord E}{x:Coord→E}{i:Coord}
 {f:Family}{ι:K →+* E}{u:E}{j:K→ Coord→E}
 {T S:Finset K}{B:Box Coord}{r:Rate}{basis:f.Basis}
 {P:Ideal (MvPolynomial Coord E)}

namespace Graph
open Projection
variable{G:Graph E}{c:ℚ}

theorem Bounded.test[CharP E p][Infinite E](h:G.Bounded s v)
  (hB:B.S=four s)(hv:B.T=three v)(hs:s≤19)
  (h₀:2000000<p)
  (hh:Heavy B P T j s v l c r.graph)
  (hr:r.Valid basis.d)(hn:2*r.x≤n)
  (hJ:JetData f ι u d j T i n)
  (hm:∀z∈T,(G.motion d).Regular d (j z))
  (hG:G.eqn∈P)(hu:G.A∉P)
  (hf:∃I:Ideal (MvPolynomial Coord E),
   I.IsPrime∧I≤P∧G.eqn∈I∧(G.motion d).check d basis ι u n r.x∉I):
  Tangent ((G.motion d).differential d) P ∧
   (G.motion d).check d basis ι u n r.x∈P:=by
 have h₁:(G.motion d).Small B.S s:=by rw[hB];exact h.ordinary d
 have h₂:(G.motion d).Small B.T v:=by rw[hv];exact h.index d
 have ht:=hh.singular_graph hr hn hJ hm rfl h₁ h₂
 refine⟨?_,ht 0 Dp⟩
 have hq:=base_dim hh.prime hh.dim_eq hG (by rwa[G.pd_eqn])
 let _:=hh.prime
 have hp:(Projection.base P).IsPrime:=Ideal.comap_isPrime _ _
 obtain⟨q,_,he⟩:=prime_surface hp hq
 obtain⟨hd,hx,hx',_,_,_,hg,_⟩:=hr.bounds
 by_cases hdeg:2*q.totalDegree+1000≤r.graph
 · apply h.extend hh.prime hG hu he
   have hw:0<s:=(h.pos.trans_le h.wide)
   have hv':=h.pos
   have hcost:Tariff B s v (Projection.lower E q) (2*q.totalDegree):=by
    have hb:(Projection.lower E q).totalDegree≤q.totalDegree:=totalDegree_rename_le _ _
    constructor
    · rw[hB]
      exact(weight_ordinary (k:=s) (fun i=>by fin_cases i<;>simp[four]<;>omega) _).mono
       (Nat.mul_le_mul_right _ (by omega))
    · rw[hv]
      apply(weight_ordinary (k:=2*v) (fun i=>by fin_cases i<;>simp[three]<;>omega) _).mono
      rw[←mul_assoc];exact Nat.mul_le_mul_right _ (by omega)
   have hq':Projection.lower E q∈P:=
    show q∈Projection.base P from he.symm ▸ Ideal.mem_span_singleton_self _
   apply hh.contains ((Motion.controlled h₁ h₂ hm).deriv hcost) (t:=1) Dp (by omega)
   intro z hz
   exact(Motion.controlled h₁ h₂ hm).samples z hz _ (thick_one.mpr (hh.sites z hz _ hq'))
 have hy:basis.d≤r.x:=by omega
 apply h.transverse hh.prime hG hu he ((h.ordinary d).check _ basis ι u hy hn) ht (by omega) _ hf
 have hn':r.x*r.x+2*r.x-basis.d*basis.d≤r.graph*18468:=by
  have hw:=hr.charges.2.1
  unfold Rate.wt at hw
  exact(Nat.le_of_add_right_le hw).trans (Nat.mul_le_mul_left _ (by omega))
 have hmax:=Nat.mul_le_mul hn' hs
 omega

end Graph
end Aster71
end
end

/- AsterGraphLoad71 -/
section
/-! Reconstruction for either dimension on a singular invariant
component. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}

variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}

local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}

variable{A B:Polynomial H}{χ:K →+* H}{z w:H}

variable{r:Rate}{W:Coord→ℕ}{l:ℕ}

variable{D:Ideal (MvPolynomial Coord E)}{G:Graph E}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}

variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 {i₀:Coord} [Infinite E]

theorem JetData.assemble
  (h:JetData f ι u d j₀ T i₀ n)(hM:M.value=0)
  (hreg:∀z∈T,M.Regular d (j₀ z))
  (hr:r.Valid b.d)(hn:2*r.x≤n)
  (hp:D.IsPrime)(ht:1<T.card)(hs:∀z∈T,j₀ z∈MvPolynomial.zeroLocus E D)
  (htan:Tangent (M.differential d) D)
  (hsep:M.differential d M.D-M.D*M.R∈D)
  (hcheck:M.check d b ι u n r.x∈D):
  ∃(F:Type) (_:Field F) (φ:MvPolynomial Coord E →+* F),D=RingHom.ker φ ∧
   Nonempty (Reconstruction φ b ι u M d n r.x):=by
 obtain⟨F,inst,φ,rfl,hh⟩:=fraction_point D hp
 obtain⟨z,hz,y,hy,he⟩:=Finset.one_lt_card.mp ht
 have hD:φ M.D≠0:=by
  intro h'
  exact(hreg z hz).unit (by rw[←MvPolynomial.aeval_eq_eval];exact hs z hz _ h')
 rw[RingHom.mem_ker,map_sub,map_mul,sub_eq_zero] at hsep
 obtain⟨δ,hδ⟩:=Orbit.exists_orbit hh htan hD hsep
 have hm:∀a,φ (MvPolynomial.X M.value)≠baseMap φ a:=by
  rw[hM]
  intro a ha
  have hx:MvPolynomial.X 0-MvPolynomial.C a∈RingHom.ker φ:=by
   rw[RingHom.mem_ker,map_sub];exact sub_eq_zero.mpr ha
  have h' (x:K) (hx':x∈T):j₀ x 0=a:=by
   have hl:=hs _ hx' _ hx
   rwa[MvPolynomial.aeval_eq_eval,map_sub,MvPolynomial.eval_X,MvPolynomial.eval_C,
    sub_eq_zero] at hl
  exact he (h.values hz hy ((h' z hz).trans (h' y hy).symm))
 obtain⟨hd,hx,_⟩:=hr.bounds
 obtain⟨a,ha,ha',q,hq,hq'⟩:=hδ.pair (b:=b) h.constant h.unit
  h.char h.fresh hm (by omega:b.d<r.x) hn (RingHom.mem_ker.mp hcheck)
 exact⟨F,inst,φ,rfl,⟨⟨δ,hδ,hm,hh,a,ha,ha',q,hq,hq'⟩⟩⟩

structure PhysicalBase(k:Type) [Field k] {E:Type} [Field E]
  [Algebra (Polynomial k) E](d:Derivation ℤ E E)(ι:K →+* E)
  (n:ℕ):Prop where
 inclusion:∃κ₀:K →+* k,ι=(lifted E).comp κ₀
 deriv:NaturalDeriv k d
 char:∀i:ℕ,i+1<2130706433→(i+1:E)≠0
 length:1074472≤n
 upper:n≤2130706433

theorem graph_load_aux{c L C₀:ℚ}(hv:0<v₀)(hv':v₀≤4)
  (hl:0<L)(h₂:m=1∨m=2)
  (hC:L*((if v₀=1 then 1 else 2:ℕ):ℚ)^(m+1)≤C₀)
  (hc:95000/2*(64000/2:ℚ)^m≤c):
  ((3/2*L)*2^(m+1)*((51000*v₀:ℕ):ℚ)^m/((m+1:ℕ):ℚ)) *
   ((7*(m+1)+1:ℕ):ℚ)^(m+1)<c*C₀*((m+1).factorial:ℚ):=by
 have h0:0≤95000/2*(64000/2:ℚ)^m:=by positivity
 apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_right
  (mul_le_mul hc hC (by positivity) (h0.trans hc)) (by positivity))
 rcases h₂ with rfl|rfl<;>interval_cases v₀ <;>
  norm_num[Nat.factorial]<;>linarith only[hl]

theorem graph_load(hb:PhysicalBase k d ι n)
  (g:Reconstruction φ b ι (ν Polynomial.X) (G.motion d) d n r.x)
  (h:JetData f ι (ν Polynomial.X) d j₀ T 2 n)
  (hreg:∀z∈T,(G.motion d).Regular d (j₀ z))
  (hr:r.Valid b.d)(hx:G.Bounded s v₀)(hv:v₀≤4)
  (hB:B₀.S=four s)(hV:B₀.T=three v₀)(ha:2*s≤B₀.a)(hb':2*v₀≤B₀.b)
  (hG:G.eqn∈RingHom.ker φ)(hG':ShortEq k G.law)
  (hs:∀z∈T,j₀ z∈MvPolynomial.zeroLocus E (RingHom.ker φ))
  (hcut:∀I:Ideal (MvPolynomial Coord E),I.IsPrime→I≤RingHom.ker φ →
   G.eqn∈I→(G.motion d).check d b ι (ν Polynomial.X) n r.x∈I→dim I≤ m+1)
  (hm:dim (RingHom.ker φ)=m+1)(h₂:m=1∨m=2)
  {c:ℚ}(hc:95000/2*(64000/2:ℚ)^m≤c):
  Cap (load (RingHom.ker φ) T j₀ (fun _=>1)) (m+1)
   (c*coeff (B₀.chart E) (RingHom.ker φ) (m+1)):=by
 letI:=((baseMap φ).comp (lifted E:k →+* E)).toAlgebra
 have hbase:∀c:k,baseMap φ (lifted E c)=algebraMap k F c:=fun _=>rfl
 have hseen:∀z∈T,Sees φ (G.motion d) g.deriv (j₀ z):=
  fun z hz=>Graph.sees g.orbit hG (hs z hz) (hreg z hz).unit
 have hn:=hb.length
 have hx':=hr.bounds.2.2.1
 have hg:=g.covered (lifted E) hbase h rfl hreg hseen hs hx' (by omega)
 let L:=(MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff
 have hp:=RingHom.ker_isPrime φ
 have hl:0<L:=MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos hp.ne_top
 obtain⟨κ₀,hι⟩:=hb.inclusion
 have hv':=hx.pos
 have ht:=hx.wide
 have hw (i:Coord) (hi:i≠0):1≤three v₀ i:=by
  fin_cases i
  · contradiction
  · exact le_rfl
  · exact(by decide:1≤2)
  · exact hv'
 have hk:=g.graph_rank hbase hι hb.deriv h.fresh hb.char hr (by omega) hb.upper
  (hx.index d) hw hx.pos hG hG' hcut hm (e:=3/2*L) (by change L<3/2*L;linarith)
  (a:=(3/2*L)*2^(m+1)*((51000*v₀:ℕ):ℚ)^m/((m+1:ℕ):ℚ))
  (by rw[mul_div_cancel₀ _ (by positivity)])
 apply hg.mass hp hm (by omega) _ hk
 · refine graph_load_aux hx.pos hv hl h₂ ?_ hc
   refine Box.grow_coeff (by split<;>decide) ?_ ?_ hm
   · intro i
     apply le_trans _ ha
     rw[hB]
     exact Nat.mul_le_mul (by split<;>decide) (by fin_cases i<;>simp[four]<;>omega)
   · intro i
     apply le_trans _ hb'
     rw[hV]
     fin_cases i<;>simp[three]<;>split_ifs<;>omega
 intro z hz
 have hsep:MvPolynomial.eval (j₀ z) (MvPolynomial.pderiv 3 G.eqn)≠0:=by
  rw[G.pd_eqn];exact(hreg z hz).unit
 rcases h₂ with rfl | rfl
 · exact regular_two hp hm (hs z hz) hG hsep
 exact⟨0,regular_three (hs z hz) hG hsep⟩

end Aster71
end
end

/- AsterGraphPrime71 -/
section
/-! The graph can have factors supported on the denominator locus.
One prime component contains every sample with nonzero denominator. -/
set_option maxHeartbeats 1050000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E F:Type} [Field E][Field F]{d:Derivation ℤ E E}
 {φ:MvPolynomial Coord E →+* F}{δ:Derivation ℤ F F}{M:Motion E Coord}
 {n b s v l w p:ℕ}{Q:MvPolynomial Coord E}{x:Coord→E}{i:Coord}
 {f:Family}{ι:K →+* E}{u:E}{j:K→ Coord→E}
 {T S:Finset K}{B:Box Coord}{r:Rate}{basis:f.Basis}
 {P:Ideal (MvPolynomial Coord E)}

namespace Graph

variable{G:Graph E}{R:MvPolynomial Coord E}

theorem last_free(h:active R 2):R.degreeOf 3=0:=by
 by_contra he
 have:=h 3 (mem_vars_iff_degreeOf_ne_zero.mpr he)
 contradiction

theorem eqn_degree(G:Graph E):G.eqn.degreeOf 3≤1:=by
 apply(degreeOf_add_le 3 _ _).trans
 apply max_le
 · exact(degreeOf_mul_le ..).trans (by rw[last_free G.lower,degreeOf_X_self])
 exact(degreeOf_mul_le ..).trans (by
  rw[last_free (R:=G.a) (active_pd G.lower),last_free G.fixed];decide)

structure Component(G:Graph E) (R:MvPolynomial Coord E):Prop where
 prime:Prime R
 factor:R∣G.eqn
 unit:G.A∉Ideal.span {R}
 minimal:∀I:Ideal (MvPolynomial Coord E),I.IsPrime→G.A∉I→G.eqn∈I→R∈I

theorem component(he:eval x G.eqn=0)(hu:eval x G.A≠0):
  ∃R,G.Component R:=by
 let P:=RingHom.ker (eval x)
 have hp:P.IsPrime:=RingHom.ker_isPrime _
 have hh:pderiv 3 G.eqn∉P:=by rw[G.pd_eqn];exact hu
 have hn:G.eqn≠0:=by intro h;exact hh (by rw[h,map_zero];exact Ideal.zero_mem _)
 obtain⟨R,hr,hr',C,hC⟩:=prime_at hp (show G.eqn∈P from he) hn
 have hA:G.A=R*pderiv 3 C+C*pderiv 3 R:=by
  rw[←G.pd_eqn,hC,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
 have hv:pderiv 3 R≠0:=by
  intro hv
  rw[hv,mul_zero,add_zero] at hA
  exact hu (show G.A∈P from hA.symm ▸ Ideal.mul_mem_right _ _ hr)
 have hl:C.degreeOf 3=0:=by
  have hw:=G.eqn_degree
  have hc:C≠0:=right_ne_zero_of_mul (hC ▸ hn:R*C≠0)
  have hr₀:R.degreeOf 3≠0:=mem_vars_iff_degreeOf_ne_zero.mp
   (by by_contra h;exact hv (pderiv_eq_zero_of_notMem_vars h))
  rw[hC,degreeOf_mul_eq hr'.ne_zero hc] at hw
  omega
 have hs:pderiv 3 C=0:=pderiv_eq_zero_of_notMem_vars fun h=>
  mem_vars_iff_degreeOf_ne_zero.mp h hl
 rw[hs,mul_zero,zero_add] at hA
 refine⟨R,hr',⟨C,hC⟩,fun hx=>hu (show G.A∈P from
  (Ideal.span_singleton_le_iff_mem P).mpr hr hx),?_⟩
 intro I hi hi' h
 rw[hC] at h
 exact(hi.mem_or_mem h).resolve_right (fun hc=>
  hi' (hA.symm ▸ Ideal.mul_mem_right _ _ hc))

theorem Component.sites(h:G.Component R)(he:eval x G.eqn=0)(hu:eval x G.A≠0):
  x∈zeroLocus E (Ideal.span {R}):=by
 have hr:=h.minimal _ (RingHom.ker_isPrime (eval x)) hu he
 intro p hp
 rw[aeval_eq_eval]
 exact(Ideal.span_singleton_le_iff_mem (RingHom.ker (eval x))).mpr hr hp

theorem Component.fixed(h:G.Component R)(d:Derivation ℤ E E):
  Tangent ((G.motion d).differential d) (Ideal.span {R}):=by
 have hi:=Ideal.isPrime_span_singleton_of_prime h.prime
 have hr:R∈Ideal.span {R}:=Ideal.mem_span_singleton_self _
 have he:G.eqn∈Ideal.span {R}:=Ideal.mem_span_singleton.mpr h.factor
 have ht:(G.motion d).differential d G.eqn∈Ideal.span {R}:=by
  rw[G.diff_eqn];exact Ideal.mul_mem_left _ _ he
 obtain⟨C,hC⟩:=h.factor
 have hc:C∉Ideal.span {R}:=by
  intro hc
  apply h.unit
  rw[←G.pd_eqn,hC,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
  exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hr) (Ideal.mul_mem_right _ _ hc)
 apply Tangent.principal
 rw[hC,Derivation.leibniz,smul_eq_mul,smul_eq_mul] at ht
 have hh:=Ideal.sub_mem _ ht (Ideal.mul_mem_right ((G.motion d).differential d C) _ hr)
 rw[add_sub_cancel_left] at hh
 exact(hi.mem_or_mem hh).resolve_left hc

end Graph
end Aster71
end
end

end
end
-- SweepShort
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:Rate}{W:Coord→ℕ}{l:ℕ}
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{Z₀:MvPolynomial Coord (Polynomial k)}{w₀ h₀:ℕ}
theorem PolyBox.wide_short (h:PolyBox k w₀ R)
  (hw:w₀≤1100000000) (ht:R.totalDegree≤229):ShortEq k R:=by
 obtain ⟨F,rfl,hF⟩:=h.descent
 have hf:F.support=(MvPolynomial.map ν F).support :=
  (support_map_of_injective _ (IsFractionRing.injective ..)).symm
 have hm (i) (hi:i∈F.support):Finsupp.degree i≤229 :=
  (le_totalDegree (hf ▸ hi)).trans ht
 refine ⟨F,932,1133000000,⟨?_,?_⟩,by decide,rfl⟩
 · intro i hi
   have he:=hm i hi
   have hw':=hF i
   omega
 · intro i hi
   have ht':WeightCap Fin.val (229*3) (MvPolynomial.map ν F) :=
    (weight_ordinary (k:=3) (fun j:Coord => by omega) _).mono
     (Nat.mul_le_mul_right _ ht)
   have hx:=ht' i (hf ▸ hi)
   have hdeg:=hm i hi
   omega

theorem Derived.wide_short(h:Derived d R S)(hd:NaturalDeriv k d)
  (hR:PolyBox k w₀ R)(hw:w₀≤1100000000)(ht:R.totalDegree≤229):
  ShortEq k S:=(h.polyBox hd hR).wide_short hw (h.total ht)

end Aster71
end
