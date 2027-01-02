-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.Arc010
import Mathlib.Algebra.Group.Pointwise.Set.Finite
import Mathlib.Algebra.Algebra.Bilinear
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1000000
set_option maxRecDepth 15000
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
section
/-! Passing from the shifted primitive pair to normalized rational data. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open Polynomial Finset ProximityPrize.Benchmark abk.Geometry abk.Protocol
open scoped Classical
variable{E F:Type} [Field E][Field F]{d:Derivation ℤ E E}
 {φ:MvPolynomial (Fin 4) E →+* F}{δ:Derivation ℤ F F}{M:aeH E (Fin 4)}
 {n a k x s:ℕ}{w:Fin 4→ℕ}{r:aeQ}{u:E}{ι:K →+* E}
variable{f:Family}{b:f.Basis}
variable{χ:K →+* F}{z v:F}{P Q A B:Polynomial F}
theorem awJ(ρ:E →+* F)(ι:K →+* E)(u:E)(P:Polynomial K):
  eval 0 ((translate ι u P).map ρ)=eval (ρ u) (P.map (ρ.comp ι)):=by
 rw[translate,map_taylor,taylor_eval,zero_add,Polynomial.map_map]
theorem av0(ρ:E →+* F)(u:E)(z:F)(P:Polynomial F):
  eval (ρ u) (back ρ u z P)=z*eval 0 P:=by
 rw[avk,sub_self,map_zero]
theorem avY(h:IsCoprime P Q)(ρ:E →+* F)(u:E)(hz:z≠0):
  IsCoprime (back ρ u z P) (back ρ u z Q):=by
 obtain⟨x,y,he⟩:=h.map (taylorAlgHom (-(ρ u))).toRingHom
 change x*taylor _ P+y*taylor _ Q=1 at he
 refine⟨C z⁻¹*x,C z⁻¹*y,?_⟩
 rw[back,back,mul_mul_mul_comm,mul_mul_mul_comm (C z⁻¹) y,
  ←map_mul,inv_mul_cancel₀ hz,map_one,one_mul,one_mul,he]
theorem avZ(ρ:E →+* F)(u:E)(hz:z≠0)(hp:P≠0):
  back ρ u z P≠0:=
 mul_ne_zero (C_ne_zero.mpr hz)
  ((map_ne_zero_iff (taylorAlgHom (-(ρ u))) (taylorEquiv (-(ρ u))).injective).mpr hp)
theorem awm(b:f.Basis)(h:IsCoprime A B)
  (hf:∀i,χ (P1.node i)≠v)
  (hv:eval v (b.akS χ A B)=z*eval v (b.akT χ A B)):
  eval v (b.akT χ A B)≠0:=by
 have hh:eval v (b.P.map χ)*eval v (b.S.map χ) -
   eval v (b.Q.map χ)*eval v (b.R.map χ)≠0:=by
  rw[←eval_mul,←eval_mul,←eval_sub,←Polynomial.map_mul,←Polynomial.map_mul,
   ←Polynomial.map_sub,b.det,akH,Polynomial.map_prod,eval_prod]
  exact prod_ne_zero_iff.mpr fun i _=>by
   rw[Polynomial.map_sub,map_X,map_C,eval_sub,eval_X,eval_C]
   exact sub_ne_zero.mpr (hf i).symm
 intro hq
 rw[hq,mul_zero] at hv
 simp only[Duo.akS,Duo.akT,eval_add,eval_mul] at hv hq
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
end aaa
end
end
section
/-! The normalized pair satisfies the value equation; its denominator is a unit at the center. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open Polynomial Finset ProximityPrize.Benchmark abk.Geometry abk.Protocol
open scoped Classical
variable{E F:Type} [Field E][Field F]{d:Derivation ℤ E E}
 {φ:MvPolynomial (Fin 4) E →+* F}{δ:Derivation ℤ F F}{M:aeH E (Fin 4)}
 {n a k x s:ℕ}{w:Fin 4→ℕ}{r:aeQ}{u:E}{ι:K →+* E}
variable{f:Family}{b:f.Basis}
variable{χ:K →+* F}{z v:F}{P Q A B:Polynomial F}
namespace afV
variable(h:afV φ b ι u M d n x)
def num:=b.akS ((af4 φ).comp ι) h.A h.B
def den:=b.akT ((af4 φ).comp ι) h.A h.B
theorem normalizer:h.pair.A.leadingCoeff⁻¹≠0:=
 inv_ne_zero (leadingCoeff_ne_zero.mpr h.pair.ak2)
theorem coprime:IsCoprime h.A h.B:=
 avY h.pair.gcd _ _ h.normalizer
theorem neA:h.A≠0:=avZ _ _ h.normalizer h.pair.ak2
theorem neB:h.B≠0:=avZ _ _ h.normalizer h.pair.auE
theorem value(hf:∀i,ak0 ι u i≠0)(hn:0<n):
  eval (af4 φ u) h.num=φ (MvPolynomial.X M.value)*eval (af4 φ u) h.den:=by
 have hh:=b.anu ι u hf (φ:=φ)
  (ρ:=af4 φ) (G:=M.flow d) (fun _=>rfl) h.orbit.denom
  (by rw[aeH.flow];exact h.agu) hn
 obtain⟨G,hG⟩:=h.pair.adO
 have hc:=congrArg (eval (0:F)) hG
 unfold row at hc
 rw[eval_add,eval_mul,eval_mul,eval_mul,eval_pow,eval_X,zero_pow hn.ne',zero_mul,
  hh.left,hh.right] at hc
 change (eval 0 ((translate ι u b.P).map (af4 φ)) -
  φ (MvPolynomial.X M.value)*eval 0 ((translate ι u b.Q).map (af4 φ)))*eval 0 h.pair.A +
  (eval 0 ((translate ι u b.R).map (af4 φ)) -
  φ (MvPolynomial.X M.value)*eval 0 ((translate ι u b.S).map (af4 φ)))*eval 0 h.pair.B=0 at hc
 simp only[awJ] at hc
 simp only[num,den,Duo.akS,Duo.akT,eval_add,eval_mul,A,B,av0]
 linear_combination h.pair.A.leadingCoeff⁻¹*hc
theorem unit(hf:∀i,ak0 ι u i≠0)(hn:0<n):
  eval (af4 φ u) h.den≠0:=by
 apply awm _ h.coprime _ (h.value hf hn)
 intro i he
 apply hf i
 exact sub_eq_zero.mpr ((af4 φ).injective he)
theorem awb(hc:∀a,d (ι a)=0):
  ∀a,h.deriv (((af4 φ).comp ι) a)=0:=by
 intro a
 have he:h.deriv (af4 φ (ι a))=af4 φ (d (ι a)):=h.orbit.base _
 rw[RingHom.comp_apply,he,hc,map_zero]
theorem constants(hc:∀a,d (ι a)=0)(hu:d u=1):
  ab0 h.deriv h.num=0∧ab0 h.deriv h.den=0:=by
 obtain⟨ha,hb⟩:=h.fixed hu
 constructor<;>simp only[num,den,Duo.akS,Duo.akT,map_add,Derivation.leibniz,ha,hb,
  atT _ (h.awb hc),smul_zero,zero_add]
end afV
end aaa
end
end
section
/-! Bounds on the normalized physical polynomials, before clearing the jet denominators. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open Polynomial Finset ProximityPrize.Benchmark abk.Geometry abk.Protocol
open scoped Classical
variable{E F:Type} [Field E][Field F]{d:Derivation ℤ E E}
 {φ:MvPolynomial (Fin 4) E →+* F}{δ:Derivation ℤ F F}{M:aeH E (Fin 4)}
 {n a k x s:ℕ}{w:Fin 4→ℕ}{r:aeQ}{u:E}{ι:K →+* E}
variable{f:Family}{b:f.Basis}
variable{χ:K →+* F}{z v:F}{P Q A B:Polynomial F}
structure avW(δ:Derivation ℤ F F) (v z:F) (P Q:Polynomial F):Prop where
 deriv:δ v=1
 left:ab0 δ P=0
 right:ab0 δ Q=0
 akE:eval v Q≠0
 value:eval v P=z*eval v Q
 num:P.natDegree≤234368
 den:Q.natDegree≤102332
namespace afV
variable(h:afV φ b ι u M d n x)
theorem awt:
  h.A.natDegree=h.pair.A.natDegree∧h.B.natDegree=h.pair.B.natDegree:=
 ⟨avj _ _ h.normalizer _,avj _ _ h.normalizer _⟩
theorem fit(hx:x≤37236):Fit 132080 234368 h.num h.den:=by
 let g:=b.lift ((af4 φ).comp ι)
 apply g.akj.combine g.akk h.A h.B
 · change b.a+h.A.natDegree≤_
   rw[h.awt.1]
   have:=b.akD
   have:=h.pair.aj7
   have:=h.upper
   omega
 · change b.b+h.B.natDegree≤_
   rw[h.awt.2]
   have:=b.ali
   have:=h.pair.aj8
   have:=h.upper
   omega
theorem awu(hc:∀a,d (ι a)=0)(hu:d u=1)
  (hf:∀i,ak0 ι u i≠0)(hn:0<n)(hx:x≤37236):
  avW h.deriv (af4 φ u) (φ (MvPolynomial.X M.value)) h.num h.den:=by
 obtain⟨ha,hb⟩:=h.constants hc hu
 have hq:=h.unit hf hn
 have hz:h.den≠0:=fun he=>hq (by rw[he,eval_zero])
 have hh:=(h.fit hx).den.resolve_left hz
 exact⟨h.center hu,ha,hb,hq,h.value hf hn,(h.fit hx).num,by omega⟩
end afV
end aaa
end
end
section
/-! Denominator powers for the ordinary derivatives of the rational trajectory. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open Polynomial Finset ProximityPrize.Benchmark abk.Geometry abk.Protocol
open scoped Classical
variable{E F:Type} [Field E][Field F]{d:Derivation ℤ E E}
 {φ:MvPolynomial (Fin 4) E →+* F}{δ:Derivation ℤ F F}{M:aeH E (Fin 4)}
 {n a k x s:ℕ}{w:Fin 4→ℕ}{r:aeQ}{u:E}{ι:K →+* E}
variable{f:Family}{b:f.Basis}
variable{χ:K →+* F}{z v:F}{P Q A B:Polynomial F}
variable{i j:ℕ}
def aww(P Q:Polynomial F):ℕ→ Polynomial F
 | 0=>P
 | i+1=>Q*derivative (aww P Q i)-C (i+1:F)*derivative Q*aww P Q i
theorem awc(h:ab0 δ P=0):
  ab0 δ (derivative P)=0:=by
 ext i
 have h':δ (P.coeff (i+1))=0:=by rw[←ab2,h,coeff_zero]
 rw[ab2,coeff_derivative,Derivation.leibniz,h']
 simp
theorem awd(hv:δ v=1)(h:ab0 δ P=0):
  δ (eval v P)=eval v (derivative P):=by
 have hh:=congrArg (fun q:Polynomial F=>q.coeff 0) (ave hv P)
 rw[ava,taylor_coeff_zero,Nat.cast_zero,zero_add,one_mul,
  taylor_coeff_one,h] at hh
 simpa using sub_eq_zero.mp (show δ (eval v P)-eval v (derivative P)=0 by simpa using hh)
theorem awy(hP:ab0 δ P=0)(hQ:ab0 δ Q=0)(i:ℕ):
  ab0 δ (aww P Q i)=0:=by
 induction i with
 | zero=>exact hP
 | succ i ih=>
  rw[aww,map_sub,Derivation.leibniz,Derivation.leibniz,Derivation.leibniz,
   hQ,awc ih,ih,awc hQ,ab1]
  simp
theorem awx(hp:P.natDegree≤234368)(hq:Q.natDegree≤102332)
  (i:ℕ):(aww P Q i).natDegree≤132080+(i+1)*102332:=by
 induction i with
 | zero=>exact hp.trans Dp
 | succ i ih=>
  rw[aww,Nat.succ_mul]
  apply(natDegree_sub_le ..).trans
  have hd:=natDegree_derivative_le (aww P Q i)
  have he:=natDegree_derivative_le Q
  apply max_le
  · exact(natDegree_mul_le ..).trans (by omega)
  · exact(natDegree_mul_le ..).trans ((Nat.add_le_add_right (natDegree_C_mul_le ..) _).trans
     (by omega))
theorem awA(h:avW δ v z P Q)(i:ℕ):
  eval v (aww P Q i)=(δ^[i] z)*(eval v Q)^(i+1):=by
 induction i with
 | zero=>rw[aww,pow_one,Function.iterate_zero_apply,h.value]
 | succ i ih=>
  have he:=congrArg δ ih
  rw[awd h.deriv (awy h.left h.right i),Derivation.leibniz,
   Derivation.leibniz_pow,awd h.deriv h.right,smul_eq_mul,nsmul_eq_mul,
   smul_eq_mul,smul_eq_mul,Nat.succ_sub_one] at he
  rw[aww,eval_sub,eval_mul,eval_mul,eval_mul,eval_C,he,ih,Function.iterate_succ_apply']
  push_cast
  ring
end aaa
end
end
section
/-! Rational jets at the independent center. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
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
def awn(H:Type)[Field H][Algebra (Polynomial F) H]
  (P Q:Polynomial F)(i:ℕ):=
 algebraMap (Polynomial F) H (aww P Q i)/algebraMap (Polynomial F) H Q^(i+1)
theorem awz(ρ:F →+* H)(P Q:Polynomial F)(i:ℕ):
  (aww P Q i).map ρ=aww (P.map ρ) (Q.map ρ) i:=by
 induction i with
 | zero=>rfl
 | succ i ih=>
  rw[aww,aww,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_mul,
   Polynomial.map_mul,map_C,map_add,map_one,map_natCast,←derivative_map,←derivative_map,ih]
theorem awg(P:Polynomial F):
  eval (κ Polynomial.X) (P.map (afd H))=κ P:=by
 induction P using Polynomial.induction_on' with
 | add p q hp hq=>rw[Polynomial.map_add,eval_add,hp,hq,map_add]
 | monomial n a=>
  rw[←C_mul_X_pow_eq_monomial,Polynomial.map_mul,map_C,Polynomial.map_pow,
   map_X,eval_mul,eval_C,eval_X_pow,map_mul,map_pow]
  rfl
theorem avW.awq(h:avW δ₀ v x P Q):κ Q≠0:=
 (map_ne_zero_iff κ (IsFractionRing.injective ..)).mpr fun he=>
  h.akE (by rw[he,eval_zero])
theorem avW.awh(h:avW δ₀ v x P Q)(hd:afS F δ):
  avW δ (κ Polynomial.X) (κ P/κ Q) (P.map (afd H)) (Q.map (afd H)):=by
 refine⟨hd.var,atT _ hd.constant _,atT _ hd.constant _,
  ?_,?_,(natDegree_map_le ..).trans h.num,(natDegree_map_le ..).trans h.den⟩
 · rw[awg]
   exact h.awq
 · rw[awg,awg,div_mul_cancel₀ _ h.awq]
theorem avW.awr(h:avW δ₀ v x P Q)(hd:afS F δ)(i:ℕ):
  awn H P Q i=δ^[i] (κ P/κ Q):=by
 have hh:=awA (h.awh hd) i
 rw[←awz,awg,awg] at hh
 exact(div_eq_iff (pow_ne_zero _ h.awq)).mpr hh
theorem avW.awH(h:avW δ₀ v x P Q)(i:ℕ):
  atG v (δ₀^[i] x) (awn H P Q i):=by
 refine⟨aww P Q i,Q^(i+1),?_,?_,?_⟩
 · rw[eval_pow]
   exact pow_ne_zero _ h.akE
 · rw[eval_pow]
   exact awA h i
 · rw[awn,map_pow,div_mul_cancel₀ _ (pow_ne_zero _ h.awq)]
end aaa
end
end
section
/-! Clearing powers of the rational denominator tracks physical height independently of jet index. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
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
def avR(δ₀:Derivation ℤ F F)(v:F)(Q:Polynomial F)(n g:ℕ)
  (x:F)(a:H):=
 ∃R:Polynomial F,ab0 δ₀ R=0∧R.natDegree≤g+n*102332 ∧
  eval v R=x*(eval v Q)^n∧κ R=a*(κ Q)^n
namespace avR
theorem mono(h:avR δ₀ v Q n i x a)(hi:i≤j):
  avR δ₀ v Q n j x a:=by
 obtain⟨R,hR,hg,hx,ha⟩:=h
 exact⟨R,hR,by omega,hx,ha⟩
theorem one:avR δ₀ v Q 0 0 1 (1:H):=⟨1,by simp,by simp,by simp,by simp⟩
theorem zero:avR δ₀ v Q n i 0 (0:H):=⟨0,by simp,by simp,by simp,by simp⟩
theorem mul(h:avR δ₀ v Q n i x a)(g:avR δ₀ v Q m j y b):
  avR δ₀ v Q (n+m) (i+j) (x*y) (a*b):=by
 obtain⟨R,hR,hg,hx,ha⟩:=h
 obtain⟨S,hS,hs,hy,hb⟩:=g
 refine⟨R*S,by rw[Derivation.leibniz,hR,hS,smul_zero,smul_zero,zero_add],
  (natDegree_mul_le ..).trans (by rw[add_mul];omega),?_,?_⟩
 · rw[eval_mul,hx,hy,pow_add,mul_mul_mul_comm]
 · rw[map_mul,ha,hb,pow_add,mul_mul_mul_comm]
theorem add(h:avR δ₀ v Q n i x a)(g:avR δ₀ v Q n i y b):
  avR δ₀ v Q n i (x+y) (a+b):=by
 obtain⟨R,hR,hg,hx,ha⟩:=h
 obtain⟨S,hS,hs,hy,hb⟩:=g
 refine⟨R+S,by rw[map_add,hR,hS,zero_add],natDegree_add_le_of_degree_le hg hs,?_,?_⟩
 · rw[eval_add,hx,hy,add_mul]
 · rw[map_add,ha,hb,add_mul]
theorem pad(h:avR δ₀ v Q n i x a)(hn:n≤ m)
  (hQ:ab0 δ₀ Q=0)(hd:Q.natDegree≤102332):
  avR δ₀ v Q m i x a:=by
 have hu:avR δ₀ v Q 1 0 1 (1:H):=⟨Q,hQ,by omega,by simp,by simp⟩
 induction hn with
 | refl=>exact h
 | step _ ih=>simpa using ih.mul hu
theorem pow(h:avR δ₀ v Q n i x a)(l:ℕ):
  avR δ₀ v Q (l*n) (l*i) (x^l) (a^l):=by
 induction l with
 | zero=>rw[zero_mul,zero_mul,pow_zero,pow_zero];exact one
 | succ l ih=>rw[Nat.succ_mul,Nat.succ_mul,pow_succ,pow_succ];exact ih.mul h
theorem prod{s:Finset σ}{X₀:σ→F}{X₁:σ→H}{r g:σ→ℕ}
  (h:∀i∈s,avR δ₀ v Q (r i) (g i) (X₀ i) (X₁ i)):
  avR δ₀ v Q (∑i∈s,r i) (∑i∈s,g i) (∏i∈s,X₀ i) (∏i∈s,X₁ i):=by
 induction s using Finset.induction_on with
 | empty=>simpa using (one (δ₀:=δ₀) (v:=v) (Q:=Q) (H:=H))
 | @insert i s hi ih=>
  rw[sum_insert hi,sum_insert hi,prod_insert hi,prod_insert hi]
  exact(h _ (mem_insert_self ..)).mul (ih fun j hj=>h j (mem_insert_of_mem hj))
theorem sum{s:Finset σ}{X₀:σ→F}{X₁:σ→H}
  (h:∀i∈s,avR δ₀ v Q n j (X₀ i) (X₁ i)):
  avR δ₀ v Q n j (∑i∈s,X₀ i) (∑i∈s,X₁ i):=by
 induction s using Finset.induction_on with
 | empty=>rw[sum_empty,sum_empty];exact zero
 | @insert i s hi ih=>
  rw[sum_insert hi,sum_insert hi]
  exact(h _ (mem_insert_self ..)).add (ih fun j hj=>h j (mem_insert_of_mem hj))
end avR
end aaa
end
end
section
/-! Clearing a whole physical law term by term. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open Polynomial Finset abk.Geometry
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
theorem avW.awj(h:avW δ₀ v x P Q)(i:ℕ):
  avR δ₀ v Q (i+1) 132080 (δ₀^[i] x) (awn H P Q i):=
 ⟨aww P Q i,awy h.left h.right _,awx h.num h.den _,
  awA h _,(div_mul_cancel₀ _ (pow_ne_zero _ h.awq)).symm⟩
theorem avR.awe(h:avR δ₀ v Q N g x a)
  (hv:δ₀ v=1)(hq:Q≠0)(hn:∀i<g+N*102332,(i+1:F)≠0)
  (hx:x=0):a=0:=by
 obtain⟨R,hR,hd,he,ha⟩:=h
 rw[hx,zero_mul] at he
 rw[const_zero hv hR (fun i hi=>hn i (hi.trans_le hd)) he,map_zero] at ha
 exact(mul_eq_zero.mp ha.symm).resolve_right
  (pow_ne_zero _ ((map_ne_zero_iff κ (IsFractionRing.injective ..)).mpr hq))
theorem av9[Fintype σ]
  (hc:∀j,avR δ₀ v Q (r j+1) 132080
   (φ (MvPolynomial.X j)) (ψ (MvPolynomial.X j)))(a:σ →₀ ℕ):
  avR δ₀ v Q (a.degree+Finsupp.weight r a) (132080*a.degree)
   (φ (∏j,MvPolynomial.X j^a j)) (ψ (∏j,MvPolynomial.X j^a j)):=by
 rw[map_prod,map_prod]
 simp_rw [map_pow]
 have h:=avR.prod (s:=univ) (fun j _=>(hc j).pow (a j))
 have he:a.degree= ∑j,a j:=by
  rw[Finsupp.degree_eq_weight_one,Finsupp.weight_eq_sum]
  simp
 rw[Finsupp.weight_eq_sum,he]
 simp only[mul_add,mul_one,sum_add_distrib,←sum_mul] at h
 rw[add_comm,mul_comm 132080]
 exact h
def Height(t g:ℕ)(R:MvPolynomial σ (Polynomial k)):=
 ∀a∈R.support,(R.coeff a).natDegree+t*a.degree≤g
def avX(r:σ→ℕ)(N g:ℕ)(R:MvPolynomial σ (Polynomial k)):=
 Height 132080 g R∧ ∀a∈R.support,a.degree+Finsupp.weight r a≤N
theorem awa[Fintype σ]{R:MvPolynomial σ (Polynomial k)}
  (hc:∀p:Polynomial k,avR δ₀ v Q 0 p.natDegree
   (φ (MvPolynomial.C (ν p))) (ψ (MvPolynomial.C (ν p))))
  (hv:∀j,avR δ₀ v Q (r j+1) 132080
   (φ (MvPolynomial.X j)) (ψ (MvPolynomial.X j)))
  (hQ:ab0 δ₀ Q=0)(hd:Q.natDegree≤102332)
  (h:avX r N g R):
  avR δ₀ v Q N g (φ (MvPolynomial.map ν R)) (ψ (MvPolynomial.map ν R)):=by
 rw[MvPolynomial.as_sum R,map_sum,map_sum,map_sum]
 refine avR.sum fun a ha=> ?_
 rw[MvPolynomial.map_monomial,MvPolynomial.monomial_eq,Finsupp.prod_fintype _ _ (by simp),
  map_mul,map_mul]
 have he:=(hc (R.coeff a)).mul (av9 hv a)
 rw[zero_add] at he
 exact(he.mono (h.1 a ha)).pad (h.2 a ha) hQ hd
end aaa
end
end
section
/-! A fresh rational point specializes to the original jet, and every short
physical equation at the original jet holds at the fresh point. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open Polynomial Finset abk.Geometry abk.Protocol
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
 {M:aeH E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s:ℕ}
def awo(E H:Type)[Field E][Field H][Algebra (Polynomial F) H][Algebra E H]
  (P Q:Polynomial F):MvPolynomial Coord E →ₐ[E] H:=
 MvPolynomial.aeval (fun i:Coord=>awn H P Q i)
structure avV(k:Type) [Field k] [Algebra k F] [Algebra (Polynomial k) E]
  (φ:MvPolynomial Coord E →+* F)(δ₀:Derivation ℤ F F)(P Q:Polynomial F):Prop where
 old:avW δ₀ (af4 φ (algebraMap (Polynomial k) E Polynomial.X))
  (φ (MvPolynomial.X 0)) P Q
 scale:∀a:k,af4 φ (afd E a)=algebraMap k F a
 fixed:∀a:k,δ₀ (algebraMap k F a)=0
 jets:∀i:Coord,φ (MvPolynomial.X i)=δ₀^[i.val] (φ (MvPolynomial.X 0))
variable[Algebra E H][Algebra k F]
variable(h:avV k φ δ₀ P Q)(hf:atz k F E H)
theorem awp(P Q:Polynomial F)(i:Coord):
  awo E H P Q (MvPolynomial.X i)=awn H P Q i:=by
 rw[awo,MvPolynomial.aeval_X]
include h hf in
theorem avV.specialize:
  RingHom.ker (awo E H P Q).toRingHom≤RingHom.ker φ:=by
 refine auS (v:=af4 φ (ν Polynomial.X)) (fun a=> ?_) (fun i=> ?_)
 · change atG _ _ (awo E H P Q (MvPolynomial.C a))
   rw[show awo E H P Q (MvPolynomial.C a)=algebraMap E H a from
    (awo E H P Q).commutes _]
   exact hf.auP (af4 φ) h.scale a
 · change atG _ _ (awo E H P Q (MvPolynomial.X i))
   rw[h.jets i,awp]
   exact h.old.awH i
include h hf in
theorem avV.lift(R:MvPolynomial Coord (Polynomial k))
  (hR:avX Fin.val N g R)(hs:φ (MvPolynomial.map ν R)=0)
  (hn:∀i<g+N*102332,(i+1:F)≠0):
  awo E H P Q (MvPolynomial.map ν R)=0:=by
 have hq:Q≠0:=fun hh=>h.old.akE (by rw[hh,eval_zero])
 refine avR.awe (awa (φ:=φ)
  (ψ:=(awo E H P Q).toRingHom) ?_ ?_ h.old.right h.old.den hR)
  h.old.deriv hq hn hs
 · intro p
   refine⟨p.map (algebraMap k F),atT _ h.fixed _,?_,?_,?_⟩
   · exact(natDegree_map_le ..).trans (by omega)
   · rw[pow_zero,mul_one,auQ (af4 φ) h.scale]
     rfl
   · rw[pow_zero,mul_one,←hf]
     exact((awo E H P Q).commutes _).symm
 · intro j
   change avR _ _ _ _ _ _ (awo E H P Q (MvPolynomial.X j))
   rw[h.jets j,awp]
   exact h.old.awj _
end aaa
end
end
section
/-! On a regular hypersurface the lower three velocity equations determine
the remaining differential equation. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open MvPolynomial Finset abk.Geometry abk.Protocol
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
 {M:aeH E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s:ℕ}
variable{R:MvPolynomial Coord E}
theorem awI(d:Derivation ℤ E E)(R:MvPolynomial Coord E)
  (i:Coord)(hi:i<3):
  (agF d R).v i=(agF d R).D*MvPolynomial.X ⟨i.val+1,by omega⟩:=by
 simp only[agF,Implicit.agt,Implicit.W,ite_eq_right hi.ne,sub_zero,after,
  dite_eq_left hi,mul_assoc]
theorem Orbit.lower(h:Orbit φ (agF d R) d δ₀):
  ∀i:Coord,φ (MvPolynomial.X i)=δ₀^[i.val] (φ (MvPolynomial.X 0)):=by
 have he (i:Coord) (hi:i<3):
   φ (MvPolynomial.X ⟨i.val+1,by omega⟩)=δ₀ (φ (MvPolynomial.X i)):=by
  have hh:=h.coeff (MvPolynomial.X i)
  rw[aeH.differential,acE,awI _ _ i hi,map_mul] at hh
  exact mul_left_cancel₀ h.denom hh
 intro i
 fin_cases i
 · rfl
 · exact he 0 Dp
 · exact(he 1 Dp).trans (congrArg δ₀ (he 0 Dp))
 · exact(he 2 Dp).trans (congrArg δ₀
    ((he 1 Dp).trans (congrArg δ₀ (he 0 Dp))))
theorem awk(hd:∀c,δ (ψ (C c))=ψ (C (d c)))
  (hv:∀i:Coord,i<3→ψ (M.v i)=ψ M.D*δ (ψ (MvPolynomial.X i)))
  (R:MvPolynomial Coord E):
  ψ (M.differential d R)-ψ M.D*δ (ψ R) =
   (ψ (M.v 3)-ψ M.D*δ (ψ (MvPolynomial.X 3)))*ψ (pderiv 3 R):=by
 induction R using MvPolynomial.induction_on with
 | C c=>rw[aeH.differential,acD,map_mul,hd,pderiv_C,map_zero,mul_zero,sub_self]
 | add p q hp hq=>
  simp only[map_add]
  linear_combination hp+hq
 | mul_X p i hp=>
  have hi:ψ (M.differential d (MvPolynomial.X i))-ψ M.D*δ (ψ (MvPolynomial.X i)) =
    (ψ (M.v 3)-ψ M.D*δ (ψ (MvPolynomial.X 3)))*ψ (pderiv 3 (MvPolynomial.X i)):=by
   rw[aeH.differential,acE]
   by_cases he:i=3
   · subst i;rw[pderiv_X_self,map_one,mul_one]
   rw[pderiv_X_of_ne he,map_zero,mul_zero,hv i (by omega),sub_self]
  simp only[Derivation.leibniz,smul_eq_mul,map_add,map_mul]
  linear_combination ψ p*hi+ψ (MvPolynomial.X i)*hp
theorem aws(hd:∀c,δ (ψ (C c))=ψ (C (d c)))
  (hv:∀i:Coord,i<3→ψ (M.v i)=ψ M.D*δ (ψ (MvPolynomial.X i)))
  (hq:ψ R=0)(hp:ψ (pderiv 3 R)≠0)(hM:M.differential d R=0)
  (hD:ψ M.D≠0)(hr:M.differential d M.D=M.D*M.R):Orbit ψ M d δ:=by
 have hh:=awk hd hv R
 rw[hq,hM,map_zero,map_zero,mul_zero,sub_zero] at hh
 have he:=(mul_eq_zero.mp hh.symm).resolve_right hp
 have h (p:MvPolynomial Coord E):=awk hd hv p
 have ha (p:MvPolynomial Coord E):ψ (M.differential d p)=ψ M.D*δ (ψ p):=by
  apply sub_eq_zero.mp
  rw[h,he,zero_mul]
 refine⟨ha,hD,mul_left_cancel₀ hD ?_⟩
 rw[←ha,hr,map_mul]
end aaa
end
end
section
/-! Scalar jet motions on independent centers. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open MvPolynomial Finset abk.Geometry abk.Protocol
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
 {M:aeH E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s:ℕ}
variable{R:MvPolynomial Coord E}
variable[Algebra k F][Algebra E H]
theorem avV.orbit(h:avV k φ δ₀ P Q)
  (hf:atz k F E H)(he:afS k d)(hd:afS F δ)
  (hR:awo E H P Q R=0)(hs:φ (pderiv 3 R)≠0):
  Orbit (awo E H P Q).toRingHom (agF d R) d δ:=by
 let g:=awo E H P Q
 have hp:g (pderiv 3 R)≠0:=fun h'=>hs (h.specialize hf h')
 have hD:g (agF d R).D≠0:=by
  change g (pderiv 3 R*pderiv 3 R)≠0
  rw[map_mul]
  exact mul_ne_zero hp hp
 refine aws ?_ ?_ hR hp (avK ..) hD (agH ..)
 · intro c
   change δ (g (C c))=g (C (d c))
   have hc (a:E):g (C a)=algebraMap E H a:=g.commutes a
   rw[hc,hc,hf.deriv he hd]
 · intro i hi
   change g ((agF d R).v i)=g (agF d R).D*δ (g (MvPolynomial.X i))
   rw[awI _ _ i hi,map_mul]
   congr 1
   unfold g
   rw[awp,awp,h.old.awr hd,h.old.awr hd]
   exact Function.iterate_succ_apply' _ _ _
theorem afV.old(h:afV φ b ι (ν Polynomial.X)
  (agF d R) d n s)(he:afS k d)
  (hc:∀c:k,af4 φ (afd E c)=algebraMap k F c)
  (hc':∀a,d (ι a)=0)(hf:∀i,ak0 ι (ν Polynomial.X) i≠0)
  (hn:0<n)(hs:s≤37236):
  avV k φ h.deriv h.num h.den:=by
 refine⟨h.awu hc' he.var hf hn hs,hc,?_,h.orbit.lower⟩
 intro c
 have hd:h.deriv (af4 φ (afd E c)) =
   af4 φ (d (afd E c)):=h.orbit.base _
 rw[←hc,hd,he.constant,map_zero]
end aaa
end
end
section
/-! A normalized polynomial pair at an arbitrary independent center. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open Polynomial Finset abk.Geometry abk.Protocol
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
 {M:aeH E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
structure avT(δ:Derivation ℤ H H) (b:f.Basis) (A B:Polynomial H) (y:ℕ):Prop where
 neA:A≠0
 neB:B≠0
 coprime:IsCoprime A B
 aj7:A.natDegree≤y+b.d
 aj8:B.natDegree+b.d≤y
 full:A.natDegree=y+b.d∨B.natDegree+b.d=y
 left:ab0 δ A=0
 right:ab0 δ B=0
theorem afV.awl(h:afV φ b ι u M d n s)
  (hd:afS F δ):
  avT δ b (h.A.map (afd H)) (h.B.map (afd H)) h.size:=by
 let ρ:Polynomial F →+* Polynomial H:=mapRingHom (afd H)
 have ha:(h.A.map (afd H)).natDegree=h.pair.A.natDegree:=
  (natDegree_map_eq_of_injective (afd H (F:=F)).injective h.A).trans h.awt.1
 have hb:(h.B.map (afd H)).natDegree=h.pair.B.natDegree:=
  (natDegree_map_eq_of_injective (afd H (F:=F)).injective h.B).trans h.awt.2
 exact⟨(Polynomial.map_ne_zero h.neA),(Polynomial.map_ne_zero h.neB),
  h.coprime.map ρ,ha.trans_le h.pair.aj7,by rw[hb];exact h.pair.aj8,
  by rw[ha,hb];exact h.pair.full,
  atT _ hd.constant _,atT _ hd.constant _⟩
theorem avT.av8(h:avT δ b A B y)
  (r:Orbit ψ M d δ)
  (hc:∀a,d (ι a)=0)(hu:d u=1)
  (hchar:∀i,i+1<n→(i+1:E)≠0)
  (hf:∀i,ak0 ι u i≠0)
  (hm:∀a,ψ (MvPolynomial.X M.value)≠af4 ψ a)
  (hn:0<n)
  (he:eval (af4 ψ u) (b.akS ((af4 ψ).comp ι) A B) =
   ψ (MvPolynomial.X M.value)*eval (af4 ψ u) (b.akT ((af4 ψ).comp ι) A B)):
  ∃p:avh ψ b ι u (anG ψ M.D (M.flow d) n) y n,
   p.A=taylor (af4 ψ u) A∧p.B=taylor (af4 ψ u) B:=by
 let T:=taylorAlgHom (af4 ψ u)
 have hd:δ (af4 ψ u)=1:=by
  have h':δ (af4 ψ u)=af4 ψ (d u):=r.base _
  rw[h',hu,map_one]
 have hi:Function.Injective T:=(taylorEquiv _).injective
 have hT (P:Polynomial H):(T P).natDegree=P.natDegree:=natDegree_taylor ..
 refine⟨⟨T A,T B,(map_ne_zero_iff _ hi).mpr h.neA,(map_ne_zero_iff _ hi).mpr h.neB,
  h.coprime.map T.toRingHom,(hT _).trans_le h.aj7,
  by rw[hT];exact h.aj8,by rw[hT,hT];exact h.full,?_⟩,rfl,rfl⟩
 have horizontal (P:Polynomial H) (hP:ab0 δ P=0):
   atE δ (n-1) (T P):=by
  apply atE.of_zero
  change ai3 δ (taylor _ P)=0
  rw[ave hd,hP,map_zero]
 have hh:=((r.avu hc hu hchar b.P b.Q).mul (horizontal _ h.left)).add
  ((r.avu hc hu hchar b.R b.S).mul (horizontal _ h.right))
 have hl:∀i<n-1,(i+1:H)≠0:=by
  intro i hi
  simpa only[map_add,map_natCast,map_one] using
   (map_ne_zero_iff (af4 ψ) (af4 ψ).injective).mpr (hchar i (by omega))
 have h₀:=b.anu ι u hf (φ:=ψ) (ρ:=af4 ψ) (G:=M.flow d)
  (fun _=>rfl) r.denom (by rw[aeH.flow];exact hm) hn
 have hc':=hh.at9
 rw[Nat.sub_add_cancel hn] at hc'
 refine hc' ?_ hl
 unfold row
 rw[coeff_zero_eq_eval_zero,eval_add,eval_mul,eval_mul,h₀.left,h₀.right]
 have ht (P:Polynomial H):eval 0 (T P)=eval (af4 ψ u) P:=by
  change eval _ (taylor _ _)=_
  rw[taylor_eval,zero_add]
 have hP:eval 0 ((b.shift ι u).P.map (af4 ψ)) =
   eval (af4 ψ u) (b.P.map ((af4 ψ).comp ι)):=awJ (af4 ψ) ι u b.P
 have hQ:eval 0 ((b.shift ι u).Q.map (af4 ψ)) =
   eval (af4 ψ u) (b.Q.map ((af4 ψ).comp ι)):=awJ (af4 ψ) ι u b.Q
 have hR:eval 0 ((b.shift ι u).R.map (af4 ψ)) =
   eval (af4 ψ u) (b.R.map ((af4 ψ).comp ι)):=awJ (af4 ψ) ι u b.R
 have hS:eval 0 ((b.shift ι u).S.map (af4 ψ)) =
   eval (af4 ψ u) (b.S.map ((af4 ψ).comp ι)):=awJ (af4 ψ) ι u b.S
 simp only[ht,aeH.flow,hP,hQ,hR,hS]
 simp only[Duo.akS,Duo.akT,eval_add,eval_mul] at he
 linear_combination he
end aaa
end
end
section
/-! A fixed rational trajectory has the block coefficient bound at the fresh center. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open Polynomial Finset abk.Geometry abk.Protocol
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
 {M:aeH E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:aeQ}{W:Coord→ℕ}{l:ℕ}
structure avS(ψ:MvPolynomial Coord E →+* H) (b:f.Basis)
  (ι:K →+* E)(u:E)(M:aeH E Coord)(d:Derivation ℤ E E)
  (A B:Polynomial H)(y n:ℕ):Prop where
 denom:ψ M.D≠0
 agu:∀a,ψ (MvPolynomial.X M.value)≠af4 ψ a
 ae6:∀i,ak0 ι u i≠0
 pair:∃p:avh ψ b ι u (anG ψ M.D (M.flow d) n) y n,
   p.A=taylor (af4 ψ u) A∧p.B=taylor (af4 ψ u) B
theorem avS.block [Infinite E] (g : avS ψ b ι u M d A B y n)
    (hr : r.Valid b.d) (hk : l = 1000000)
    (hx : y < r.x) (hn : 2*r.x+l ≤ n) (hs : M.Small W s) :
    ∃ v : H, v ≠ 0 ∧ ∀ (a : Fin l → Bool) (j : Fin l → ℕ),
      ajh ψ W (l*(51000*s)) (v * ∏ i,(if a i then A else B).coeff (j i)) := by
  obtain ⟨p,hA,hB⟩ := g.pair
  have hd : b.d ≤ y := (Nat.le_add_left ..).trans p.aj8
  have hk' : 0 < l := by omega
  have hm : 2*y+l ≤ n := by omega
  let e : (Fin (2*y+l) ⊕ Fin l) ≃ Col (y+b.d+l) (y-b.d+l) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_sum,Fintype.card_sum]
                              simp only [Fintype.card_fin];omega)
  have hh := b.anu ι u g.ae6 (φ:=ψ) (ρ:=af4 ψ) (G:=M.flow d)
    (fun _ => rfl) g.denom (by rw [aeH.flow];exact g.agu) (by omega : 0<n)
  let J := Classical.choice (p.common hh.coeff hh.ak6 hh.akF
    rfl (by omega) rfl hm hm hk' e)
  have hc := b.ant (G:=M.flow d) (n:=n) ι u hs.denom (fun _ _ => hs.flow d _)
  obtain ⟨v,hv,he⟩ := J.back hc hs.denom rfl (by omega) rfl hd hm u one_ne_zero
  refine ⟨v,hv,fun a j => ?_⟩
  obtain ⟨Q,hQ,hq⟩ := he a j
  simp only [hA,hB,back,taylor_taylor,neg_add_cancel,taylor_zero,map_one,one_mul] at hq
  exact ⟨Q,hQ.mono (hr.block hk hd hx _),hq⟩
end aaa
end
end
section
/-! A rational trajectory keeps the shifted determinant singular at the fresh center. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open Polynomial Finset abk.Geometry abk.Protocol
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
 {M:aeH E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:aeQ}{W:Coord→ℕ}{l:ℕ}
theorem Primitive.singular{V W:Polynomial H}(p:Primitive V W t y n)
  (hy:y<s)(hn:2*s≤n):
  (square V W (s+t) (s-t)).det=0:=by
 have hb:=p.aj8
 let v:=Sum.elim (toFn (s+t) p.A) (toFn (s-t) p.B)
 have ha:akC v=p.A:=
  ofFn_comp_toFn_eq_id_of_natDegree_lt (p.aj7.trans_lt (Nat.add_lt_add_right hy _))
 have hh:alh v=p.B:=
  ofFn_comp_toFn_eq_id_of_natDegree_lt (by omega:p.B.natDegree<s-t)
 refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨v,?_,?_⟩
 · intro hv
   rw[hv] at ha
   exact p.ak2 (by simpa[akC] using ha.symm)
 rw[awK,ha,hh]
 exact dvd_trans (pow_dvd_pow _ (by omega)) p.adO
theorem avS.singular (g : avS ψ b ι u M d A B y n)
    (hy : y < s) (hn : 2*s ≤ n) :
    ψ (M.check d b ι u n s) = 0 := by
  obtain ⟨p,hA,hB⟩ := g.pair
  have hd := p.aj8
  have hh := b.anu ι u g.ae6 (φ:=ψ) (ρ:=af4 ψ) (G:=M.flow d)
    (fun _ => rfl) g.denom (by rw [aeH.flow];exact g.agu) (by omega : 0<n)
  exact (hh.ak6.alG (by omega : s+b.d+(s-b.d) ≤ n)).mpr (p.singular hy hn)
end aaa
end
end
section
/-! Transport of the rational trajectory without field extensions of the old prime. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open Polynomial Finset abk.Geometry abk.Protocol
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
 {M:aeH E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:aeQ}{W:Coord→ℕ}{l:ℕ}
variable[Algebra E H][Algebra k F]
 {θ:MvPolynomial Coord E →ₐ[E] H}{κ₀:K →+* k}
theorem av1(θ:MvPolynomial Coord E →ₐ[E] H):
  af4 θ.toRingHom=algebraMap E H:=RingHom.ext fun x=>θ.commutes x
theorem atz.const_map(h:atz k F E H)
  (hc:∀c:k,af4 φ (afd E c)=algebraMap k F c)
  (hi:ι=(afd E).comp κ₀):
  (algebraMap E H).comp ι=(afd H).comp ((af4 φ).comp ι):=by
 subst ι
 ext a
 change algebraMap E H (ν (C (κ₀ a)))=afd H (af4 φ (afd E (κ₀ a)))
 rw[hc,h,map_C];rfl
theorem atz.mix(h:atz k F E H)(ρ:E →+* F)
  (hi:(algebraMap E H).comp ι=(afd H).comp (ρ.comp ι))
  (R S:Polynomial K)(A B:Polynomial F):
  eval (algebraMap E H (ν Polynomial.X))
   (R.map ((algebraMap E H).comp ι)*A.map (afd H) +
    S.map ((algebraMap E H).comp ι)*B.map (afd H)) =
   κ (R.map (ρ.comp ι)*A+S.map (ρ.comp ι)*B):=by
 rw[h,map_X,hi]
 conv_rhs=>rw[←awg]
 simp only[Polynomial.map_add,Polynomial.map_mul,Polynomial.map_map]
theorem afV.awi
  (g:afV φ b ι (ν Polynomial.X) M d n s)
  (h:atz k F E H)
  (hc:∀c:k,af4 φ (afd E c)=algebraMap k F c)
  (hi:ι=(afd E).comp κ₀)
  (hQ:κ g.den≠0)
  (hθ:θ (MvPolynomial.X M.value)=κ g.num/κ g.den):
  eval (af4 θ.toRingHom (ν Polynomial.X))
   (b.akS ((af4 θ.toRingHom).comp ι) (g.A.map (afd H)) (g.B.map (afd H))) =
  θ.toRingHom (MvPolynomial.X M.value) *
   eval (af4 θ.toRingHom (ν Polynomial.X))
   (b.akT ((af4 θ.toRingHom).comp ι) (g.A.map (afd H)) (g.B.map (afd H))):=by
 rw[av1,Duo.akS,Duo.akT,h.mix _ (h.const_map hc hi),h.mix _ (h.const_map hc hi)]
 exact(div_mul_cancel₀ _ hQ).symm.trans (congrArg (· * κ g.den) hθ.symm)
theorem afV.awf
  (g:afV φ b ι (ν Polynomial.X) M d n s)
  (h:atz k F E H)
  (hc:∀c:k,af4 φ (afd E c)=algebraMap k F c)
  (hi:ι=(afd E).comp κ₀)
  (he:afS k d)(hd:afS F δ)
  (hf:∀i,ak0 ι (ν Polynomial.X) i≠0)(hn:0<n)
  (hchar:∀i,i+1<n→(i+1:E)≠0)
  (hor:Orbit θ.toRingHom M d δ)
  (hker:RingHom.ker θ.toRingHom≤RingHom.ker φ)
  (hθ:θ (MvPolynomial.X M.value)=κ g.num/κ g.den):
  avS θ.toRingHom b ι (ν Polynomial.X) M d
   (g.A.map (afd H)) (g.B.map (afd H)) g.size n:=by
 have hm (a:E):θ.toRingHom (MvPolynomial.X M.value)≠af4 θ.toRingHom a:=by
  intro hh
  apply g.agu a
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
 exact⟨hor.denom,hm,hf,(g.awl hd).av8 hor hι he.var hchar hf hm hn
  (g.awi h hc hi hQ hθ)⟩
end aaa
end
end
section
/-! Scalar extension to the rational functions of an independent indeterminate. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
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
namespace atz
variable(h:atz E F L H)
include h in
theorem scalar(a:E):afd H (algebraMap E F a)=λ₀ (ν (C a)):=by
 rw[h,map_C]
 rfl
include h in
theorem span(s:Set F):
  aba L H (Submodule.span E s)=Submodule.span L (afd H '' s):=by
 apply le_antisymm
 · rw[aba,Submodule.span_le]
   rintro _ ⟨x,hx,rfl⟩
   change x∈Submodule.span E s at hx
   change afd H x∈Submodule.span L (afd H '' s)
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
  aba L H ((Submodule.span E s)^n)=(Submodule.span L (afd H '' s))^n:=by
 rw[Submodule.span_pow,Submodule.span_pow,h.span,Set.image_pow]
theorem basis[FiniteDimensional E V]:
  ∃v:Fin (finrank E V)→F,LinearIndependent E v ∧
   Submodule.span E (Set.range v)=V:=by
 let b:=Module.finBasis E V
 refine⟨V.subtype ∘ b,b.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr V.subtype_injective),?_⟩
 rw[Set.range_comp,←Submodule.map_span,b.span_eq,Submodule.map_subtype_top]
include h in
theorem rank[FiniteDimensional E V]:
  finrank L (aba L H V)=finrank E V:=by
 obtain⟨v,hv,he⟩:=basis (V:=V)
 conv_lhs=>rw[←he,h.span,←Set.range_comp,finrank_span_eq_card (h.independent hv),Fintype.card_fin]
include h in
theorem finite[FiniteDimensional E V]:FiniteDimensional L (aba L H V):=by
 obtain⟨v,hv,he⟩:=basis (V:=V)
 rw[←he,h.span]
 exact FiniteDimensional.span_of_finite L ((Set.finite_range v).image _)
end atz
end aaa
end
end
section
/-! Simultaneous denominator removal for a finite family from the extended space. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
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
namespace atz
variable(h:atz E F L H)
include h in
theorem clear[Finite I][FiniteDimensional E V]{v:I→H}
  (hv:∀i,v i∈aba L H V):
  ∃d:L,d≠0∧ ∃p:I→ Polynomial F,
   (∀i l,(p i).coeff l∈V)∧(∀i,κ (p i)=λ₀ d*v i):=by
 obtain⟨w,hw,he⟩:=basis (V:=V)
 have h' (i:I):=(Submodule.mem_span_range_iff_exists_fun L).mp
  (show v i∈Submodule.span L (Set.range (afd H ∘ w)) by
   rw[Set.range_comp,←h.span,he];exact hv i)
 choose c hc using h'
 obtain⟨d,hd,p,hp⟩:=atR (E:=E) (Function.uncurry c)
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
theorem awv{p:Polynomial F}(hp:∀i,p.coeff i∈V):
  κ p∈aba L H V:=by
 have hX:κ Polynomial.X=λ₀ (ν Polynomial.X):=by rw[h,map_X]
 rw[p.as_sum_range,map_sum]
 apply Submodule.sum_mem
 intro i hi
 rw[←C_mul_X_pow_eq_monomial,map_mul,map_pow,hX,←map_pow,mul_comm,←Algebra.smul_def]
 exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,hp i,rfl⟩)
end atz
end aaa
end
end
section
/-! Any relation among powers of the fixed rational value has leading
coefficient in the preceding layer times its denominator. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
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
namespace atz
variable(h:atz E F L H)
variable{A B:Polynomial F}{u:H}
theorem awL(E:Type)[Field E][Algebra E F]
  (A B:Polynomial F)(n:ℕ):FiniteDimensional E ↥((avd E A B)^n:Submodule E F):=by
 rw[avd,Submodule.span_pow]
 refine FiniteDimensional.span_of_finite E ?_
 induction n with
 | zero=>rw[pow_zero];exact Set.finite_singleton _
 | succ n ih=>rw[pow_succ];exact ih.mul (aud A B)
include h in
theorem leading(h1:1∈avd E A B)(hab:IsCoprime A B)(hb:B≠0)
  (hu:κ B*u=κ A):
  ∃l:ℕ, ∀n≥l, ∀m:ℕ, ∀v:ℕ→H,
   (∀i≤ m,v i∈aba L H ((avd E A B)^(n+1))) →
   (∑i∈range (m+1),v i*u^i)=0 →
   ∃z∈aba L H ((avd E A B)^n),v m=κ B*z:=by
 obtain⟨l,hl⟩:=aub h1
 refine⟨l,fun n hn m v hv he=> ?_⟩
 letI:=awL E A B (n+1)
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
 have hc (i j:ℕ):(P.coeff i).coeff j∈(avd E A B)^(n+1):=by
  by_cases hi:i< m+1
  · rw[show P.coeff i=p ⟨i,hi⟩ from ofFn_coeff_eq_val_of_lt p _]
    exact hp _ _
  rw[coeff_eq_zero_of_natDegree_lt (hm.trans_le (not_lt.mp hi)),coeff_zero]
  exact zero_mem _
 obtain⟨Q,hQ⟩:=auw hab hb hu hv'
 rw[hQ] at hc hm
 obtain⟨R,hR,hr⟩:=auy hb (Nat.lt_succ_iff.mp hm) (hl _ hn _ hc)
 rw[←hQ,show P.coeff m=p ⟨m,Nat.lt_succ_self m⟩ from ofFn_coeff_eq_val_of_lt p _] at hr
 have hs:κ (p ⟨m,Nat.lt_succ_self m⟩)=λ₀ d*v m:=hp' _
 rw[hr,map_mul] at hs
 refine⟨d⁻¹•κ R,Submodule.smul_mem _ _ (h.awv hR),?_⟩
 rw[Algebra.smul_def,map_inv₀,mul_left_comm,hs,
  inv_mul_cancel_left₀ ((map_ne_zero_iff λ₀ λ₀.injective).mpr hd)]
end atz
end aaa
end
end
section
/-! Dimension estimates for consecutive powers of a field element. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open Polynomial Finset Module
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F][Algebra E F]{s:Set F}
 {V W:Submodule E F}{n m i j:ℕ}{x y:F}
variable{u:F}
def av2(x:F)(V:Submodule E F):Submodule E F:=
 V.map (LinearMap.mul E F x)
theorem av4:y∈av2 x V↔ ∃z∈V,x*z=y:=Iff.rfl
theorem av6(x:F)(hy:y∈V):x*y∈av2 x V:=av4.mpr ⟨y,hy,rfl⟩
instance av3 [FiniteDimensional E V]:FiniteDimensional E (av2 x V):=by
 unfold av2
 infer_instance
theorem av7(hx:x≠0)(V:Submodule E F):
  finrank E (av2 x V)=finrank E V:=by
 exact(Submodule.equivMapOfInjective (LinearMap.mul E F x) (fun _ _ h=>mul_left_cancel₀ hx h) V).finrank_eq.symm
theorem av5[FiniteDimensional E V](x:F):
  finrank E (av2 x V)≤finrank E V:=by
 by_cases hx:x=0
 · have hb:av2 x V= ⊥ := by simp[av2,hx]
   rw[hb,finrank_bot]
   exact Nat.zero_le _
 exact le_of_eq (av7 hx V)
def awB(u:F)(V:Submodule E F):ℕ→ Submodule E F
 | 0=> ⊥
 | n+1=>awB u V n⊔av2 (u^n) V
instance awD [FiniteDimensional E V]:FiniteDimensional E (awB u V n):=by
 induction n with
 | zero=>rw[awB];infer_instance
 | succ n ih=>rw[awB];infer_instance
theorem awE(u:F)(V:Submodule E F):Monotone (awB u V):=
 monotone_nat_of_le_succ fun i=>by rw[awB];exact le_sup_left
theorem awG(hy:y∈V)(hi:i<n):u^i*y∈awB u V n:=
 awE u V hi (show u^i*y∈awB u V (i+1) by
  rw[awB];exact Submodule.mem_sup_right (av6 _ hy))
theorem awC(u:F)(hy:y∈V)(hn:0<n):y∈awB u V n:=by
 simpa using awG (u:=u) hy hn
theorem awF(hx:x∈awB u V n):
  ∃v:ℕ→F,(∀i,v i∈V)∧ ∑i∈range n,v i*u^i=x:=by
 induction n generalizing x with
 | zero=>
  rw[awB,Submodule.mem_bot] at hx
  exact⟨fun _=>0,fun _=>zero_mem _,by simp[hx]⟩
 | succ n ih=>
  rw[awB] at hx
  obtain⟨a,ha,b,hb,rfl⟩:=Submodule.mem_sup.mp hx
  obtain⟨c,hc,rfl⟩:=av4.mp hb
  obtain⟨v,hv,he⟩:=ih ha
  refine⟨fun i=>if i=n then c else v i,fun i=>by dsimp only;split_ifs;exact hc;exact hv _,?_⟩
  dsimp only
  rw[sum_range_succ,ite_eq_left rfl,mul_comm c,←he]
  congr 1
  exact sum_congr rfl fun i hi=>by rw[ite_eq_right (mem_range.mp hi).ne]
end aaa
end
end
section
/-! The leading layer bound implies a lower growth rate for every finite run. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open Polynomial Finset Module
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F][Algebra E F]{s:Set F}
 {V W:Submodule E F}{n m i j:ℕ}{x y:F}
variable{u:F}
variable{b:F}
def avU(u b:F)(V W:Submodule E F):=
 ∀m:ℕ, ∀v:ℕ→F,(∀i≤ m,v i∈V) →
  (∑i∈range (m+1),v i*u^i)=0→ ∃z∈W,v m=b*z
theorem avU.inter(h:avU u b V W)(n:ℕ):
  awB u V n⊓av2 (u^n) V≤av2 (u^n*b) W:=by
 intro x hx
 obtain⟨v,hv,he⟩:=awF hx.1
 obtain⟨y,hy,rfl⟩:=av4.mp hx.2
 have hzero:(∑i∈range (n+1),(if i=n then y else -v i)*u^i)=0:=by
  rw[sum_range_succ,ite_eq_left rfl,mul_comm y]
  have hh:(∑i∈range n,(if i=n then y else -v i)*u^i) =
    -∑i∈range n,v i*u^i:=by
   rw[←sum_neg_distrib]
   exact sum_congr rfl fun i hi=>by rw[ite_eq_right (mem_range.mp hi).ne,neg_mul]
  rw[hh,he,neg_add_cancel]
 obtain⟨z,hz,hz'⟩:=h n (fun i=>if i=n then y else -v i) (fun i _=>by split_ifs;exact hy;exact neg_mem (hv _)) hzero
 rw[ite_eq_left rfl] at hz'
 exact av4.mpr ⟨z,hz,by rw[hz',mul_assoc]⟩
theorem avU.rank[FiniteDimensional E V][FiniteDimensional E W]
  (h:avU u b V W)(hu:u≠0)(n:ℕ):
  n*finrank E V≤finrank E (awB u V n)+n*finrank E W:=by
 induction n with
 | zero=>simp
 | succ n ih=>
  have hr:=Submodule.finrank_sup_add_finrank_inf_eq (awB u V n) (av2 (u^n) V)
  have hi:=(Submodule.finrank_mono (h.inter n)).trans (av5 _)
  rw[av7 (pow_ne_zero _ hu)] at hr
  rw[awB,Nat.succ_mul,Nat.succ_mul]
  omega
end aaa
end
end
end
