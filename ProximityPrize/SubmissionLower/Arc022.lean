-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.Arc021
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
section
section
/-! Diagonal dilations reveal the exact powers of the local variable carried by each jet monomial. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
def aH2(α:k)(r:ℕ):ahI k →ₐ[Polynomial k] ahI k:=
 aeval fun i:Coord=>aGg α^(i.val+r)*xx i
theorem aH1(α:k)(r:ℕ)(i:Coord):
  aH2 α r (xx i)=aGg α^(i.val+r)*xx i:=aeval_X _ _
theorem aH5(α:k)(r:ℕ):Stable (aH2 α r):=by
 intro i
 rw[aH1,aGg,←map_pow]
 exact aFG _ (aHt i)
theorem aIx(x:Shape)(r:ℕ):
  ∑i:Coord,(i.val+r)*x i= ord x+r*x.degree:=by
 rw[ad8,adW]
 simp[Fin.sum_univ_succ]
 ring
theorem aH4(α:k)(r:ℕ)(x:Shape)(P:Polynomial k):
  aH2 α r (monomial x P)=monomial x (aGn α^(ord x+r*x.degree)*P):=by
 rw[←C_mul_monomial,monomial_eq,Finsupp.prod_fintype _ _ (by simp),map_mul,
  algHom_C,algebraMap_eq,map_prod]
 simp_rw [map_pow (aH2 α r),aH1,mul_pow,←pow_mul]
 rw[prod_mul_distrib,Finset.prod_pow_eq_pow_sum,aIx,aGg,map_pow]
 ring
theorem aH3(α:k)(r:ℕ)(F:ahI k)(x:Shape):
  (aH2 α r F).coeff x=aGn α^(ord x+r*x.degree)*F.coeff x:=by
 conv=>lhs;rw[F.as_sum,map_sum,MvPolynomial.coeff_sum]
 simp_rw [aH4,MvPolynomial.coeff_monomial]
 rw[Finset.sum_ite_eq']
 split
 · rfl
 next h=>rw[notMem_support_iff.mp h,mul_zero]
end aaa.adI
end
end
section
/-! Successive differences convert ordinary jet coordinates to a triangular basis over the coefficient ring. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{A B:Polynomial k}
def delta(β:k):ahI k →ₐ[Polynomial k] ahI k:=
 aeval ![xx 0+cc (Polynomial.C β),xx 0-xx 1,cc 2*(xx 2-xx 1),cc 6*(xx 2-xx 3)]
def recover(β:k)(A B:Polynomial k):ahI k →ₐ[Polynomial k] ahI k:=
 let T:=xx 0-cc (Polynomial.C β)
 aeval ![T,T-xx 1,T-xx 1+cc A*xx 2,T-xx 1+cc A*xx 2-cc B*xx 3]
theorem aJc(i:Coord)(h:i.val≤w):(xx i:ahI k)∈box k 1 w w:=
 aFB le_rfl h h (aHt i)
theorem aH0(β:k):Stable (delta β):=by
 intro i
 rw[delta,aeval_X]
 fin_cases i
 · exact Submodule.add_mem _ (aHt 0) (aFK _)
 · exact Submodule.sub_mem _ (aJc 0 (by decide)) (aHt 1)
 · exact aFG 2 (Submodule.sub_mem _ (aHt 2) (aJc 1 (by decide)))
 exact aFG 6 (Submodule.sub_mem _ (aJc 2 (by decide)) (aHt 3))
theorem aIS(β:k)(A B:Polynomial k):Stable (recover β A B):=by
 have ht (w:ℕ):xx 0-cc (Polynomial.C β)∈box k 1 w w:=
  Submodule.sub_mem _ (aJc 0 (Nat.zero_le _)) (aFK _)
 have h₁ (w:ℕ) (h:1≤w):xx 0-cc (Polynomial.C β)-xx 1∈box k 1 w w:=
  Submodule.sub_mem _ (ht w) (aJc 1 h)
 have h₂ (w:ℕ) (h:2≤w):
   xx 0-cc (Polynomial.C β)-xx 1+cc A*xx 2∈box k 1 w w:=
  Submodule.add_mem _ (h₁ w (by omega)) (aFG _ (aJc 2 h))
 intro i
 unfold recover
 rw[aeval_X]
 fin_cases i
 · exact ht 0
 · exact h₁ 1 le_rfl
 · exact h₂ 2 le_rfl
 exact Submodule.sub_mem _ (h₂ 3 (by decide)) (aFG _ (aHt 3))
end aaa.adI
end
end
section
/-! The diagonal perturbation is obtained by shifting the locator jets. Clearing the factorials gives integral identities. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{M N:Type} [CommRing M][CommRing N]{T B C₀:M}{v₁ v₂:Coord→M}
def defect(T B:M)(v:Coord→M):M:=
 6*(v 0-B-T*v 1)+3*T^2*v 2-T^3*v 3
def aIu(T B:M)(v:Coord→M):=T^4∣defect T B v
def tick(v:Coord→M):Coord→M:= ![0,v 0,2*v 1,3*v 2]
theorem aIu.add(h₁:aIu T B v₁)(h₂:aIu T C₀ v₂):
  aIu T (B+C₀) (v₁+v₂):=by
 have he:defect T (B+C₀) (v₁+v₂)=defect T B v₁+defect T C₀ v₂:=by
  simp only[defect,Pi.add_apply]
  ring
 rw[aIu,he]
 exact dvd_add h₁ h₂
theorem aIu.scale(h₁:aIu T B v₁)(a:M):
  aIu T (a*B) (fun i=>a*v₁ i):=by
 have he:defect T (a*B) (fun i=>a*v₁ i)=a*defect T B v₁:=by
  unfold defect;ring
 rw[aIu,he]
 exact dvd_mul_of_dvd_right h₁ a
theorem aIu.map(h₁:aIu T B v₁)(φ:M →+* N):
  aIu (φ T) (φ B) (fun i=>φ (v₁ i)):=by
 simpa only[aIu,defect,map_mul,map_pow,map_sub,map_add,map_ofNat] using
  (map_dvd φ (show T^4∣defect T B v₁ from h₁))
theorem aIu.shift(h:aIu T 0 v₁):aIu T 0 (tick v₁):=by
 have he:defect T 0 (tick v₁)= -T*defect T 0 v₁-T^4*v₁ 3:=by
  simp only[defect,tick,Matrix.cons_val]
  ring
 rw[aIu,he]
 exact dvd_sub (dvd_mul_of_dvd_right h _) (dvd_mul_right ..)
def state(P:Polynomial k):Coord→ Polynomial k:=
 ![P,Polynomial.derivative P,Polynomial.derivative (Polynomial.derivative P),
   Polynomial.derivative (Polynomial.derivative (Polynomial.derivative P))]
theorem aI8(P Q:Polynomial k):state (P+Q)=state P+state Q:=by
 ext i:1
 fin_cases i<;>simp[state]
theorem aJa(P:Polynomial k):state (P*Polynomial.X) =
  (fun i=>Polynomial.X*state P i)+tick (state P):=by
 ext i:1
 fin_cases i<;>simp[state,tick,Polynomial.derivative_mul]<;>ring
theorem aI9(α:k)(P:Polynomial k):
  aIu (aGn α) (Polynomial.C (P.eval α)) (state P):=by
 induction P using Polynomial.induction_on with
 | C x=>simp[aIu,defect,state]
 | add P Q hp hq=>
  rw[Polynomial.eval_add,aI8,map_add]
  exact hp.add hq
 | monomial n x hp=>
  generalize he:Polynomial.C x*Polynomial.X^n=P at hp
  rw[pow_succ,←mul_assoc,he,Polynomial.eval_mul,Polynomial.eval_X,aJa]
  have h:defect (aGn α) (Polynomial.C (P.eval α*α)) ((fun i=>Polynomial.X*state P i)+tick (state P)) =
    Polynomial.C α*defect (aGn α) (Polynomial.C (P.eval α)) (state P)-aGn α^4*state P 3:=by
   simp only[defect,tick,Matrix.cons_val,Pi.add_apply,aGn,map_mul]
   ring
  rw[aIu,h]
  exact dvd_sub (dvd_mul_of_dvd_right hp _) (dvd_mul_right ..)
end aaa.adI
end
end
section
/-! Every trajectory satisfying the fourth-order identity factors through the local substitution. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{M:Type} [CommRing M]{T B:M}{v₁:Coord→M}
theorem aIu.output(h:aIu T B v₁)(hu:IsUnit (6:M)):
  ∃y:Coord→M,v₁ 0=B+(T*y 0+T^2*y 1+T^3*y 2+T^4*y 3) ∧
   v₁ 1=y 0∧v₁ 2= -2*y 1∧v₁ 3=6*y 2:=by
 obtain⟨q,hq⟩:=h
 obtain⟨u,he⟩:=isUnit_iff_exists_inv.mp hu
 unfold defect at hq
 refine⟨![v₁ 1,-3*u*v₁ 2,u*v₁ 3,u*q],?_,rfl,?_,?_⟩
 · simp only[Matrix.cons_val]
   linear_combination u*hq-(v₁ 0-B-T*v₁ 1)*he
 · simp only[Matrix.cons_val]
   linear_combination -(v₁ 2)*he
 simp only[Matrix.cons_val]
 linear_combination -(v₁ 3)*he
theorem aI7[CharP k 2130706433](φ:Polynomial k →+* M):IsUnit (6:M):=by
 have hh:(6:k)≠0:=by
  simpa using (CharP.cast_eq_zero_iff k 2130706433 6).not.mpr (by decide)
 simpa only[map_ofNat] using (isUnit_iff_ne_zero.mpr hh).map (φ.comp Polynomial.C)
theorem aIu.follow[CharP k 2130706433](φ:Polynomial k →+* M)
  (h:aIu (φ (aGn α)) (φ (Polynomial.C β)) v₁):
  ∃y:Coord→M,∀F:ahI k,eval₂Hom φ v₁ F=eval₂Hom φ y (aHn α β F):=by
 obtain⟨y,h₁,h₂,h₃,h₄⟩:=h.output (aI7 φ)
 refine⟨y,fun F=> ?_⟩
 induction F using MvPolynomial.induction_on with
 | C p=>rw[aHo,eval₂Hom_C,eval₂Hom_C]
 | add P Q hp hq=>rw[map_add,map_add,map_add,hp,hq]
 | mul_X P i ih=>
  rw[map_mul,map_mul,map_mul,ih,aHp,eval₂Hom_X']
  congr 1
  fin_cases i<;>simp[aGe,aGg,eval₂Hom_C,eval₂Hom_X',h₁,h₂,h₃,h₄]
theorem aIu.as3[CharP k 2130706433](φ:Polynomial k →+* M)
  (h:aIu (φ (aGn α)) (φ (Polynomial.C β)) v₁)
  (he:aGg α^m∣aHn α β F):
  φ (aGn α)^m∣eval₂Hom φ v₁ F:=by
 obtain⟨y,hy⟩:=h.follow φ
 rw[hy]
 simpa only[aGg,map_pow,eval₂Hom_C] using map_dvd (eval₂Hom φ y) he
end aaa.adI
end
end
section
/-! The change of basis is invertible whenever 6 is invertible. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
structure aHB(k:Type) [Field k] where
 A:Polynomial k
 B:Polynomial k
 left:2*A=1
 right:6*B=1
theorem aI0(k:Type)[Field k][CharP k 2130706433]:Nonempty (aHB k):=by
 obtain⟨B,hB⟩:=(aI7 (RingHom.id (Polynomial k))).exists_right_inv
 refine⟨⟨3*B,B,?_,hB⟩⟩
 linear_combination hB
variable(s₀:aHB k)
theorem aHB.two:2*cc s₀.A=1:=by
 simpa only[map_mul,map_one,map_ofNat] using congrArg cc s₀.left
theorem aHB.six:6*cc s₀.B=1:=by
 simpa only[map_mul,map_one,map_ofNat] using congrArg cc s₀.right
theorem aHZ(β:k)(F:ahI k):
  delta β (recover β s₀.A s₀.B F)=F:=by
 have he:(delta β).comp (recover β s₀.A s₀.B)=AlgHom.id _ _:=by
  ext i:1
  fin_cases i<;>simp[delta,recover,map_ofNat]
  all_goals first | ring1 | linear_combination (xx 2-xx 1)*s₀.two | linear_combination (xx 2-xx 1)*s₀.two-(xx 2-xx 3)*s₀.six
 exact DFunLike.congr_fun he F
theorem aIR(β:k)(F:ahI k):
  recover β s₀.A s₀.B (delta β F)=F:=by
 have he:(recover β s₀.A s₀.B).comp (delta β)=AlgHom.id _ _:=by
  ext i:1
  fin_cases i<;>simp[delta,recover,map_ofNat]
  all_goals first | linear_combination xx 2*s₀.two | linear_combination xx 3*s₀.six
 exact DFunLike.congr_fun he F
end aaa.adI
end
end
section
/-! Output shearing turns contact of a scaled input into coefficientwise divisibility. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
def aI5(α:k):ahI k →ₐ[Polynomial k] ahI k:=
 aeval ![xx 0-aGg α*xx 1,xx 1-aGg α*xx 2,xx 2-aGg α*xx 3,xx 3]
theorem aHK(f:ahI k →ₐ[Polynomial k] ahI k)(h:aGg α^m∣F):
  aGg α^m∣f F:=by
 obtain⟨G,rfl⟩:=h
 refine⟨f G,?_⟩
 rw[map_mul,map_pow,aGg,algHom_C,algebraMap_eq]
theorem aI6(α β:k)(F:ahI k):
  aI5 α (aHn α β (aH2 α 0 F))=aH2 α 1 (delta β F):=by
 have he:(aI5 α).comp ((aHn α β).comp (aH2 α 0)) =
   (aH2 α 1).comp (delta β):=by
  ext i:1
  fin_cases i<;>simp[aI5,aH2,aHn,delta,aGe,aGg,map_ofNat]<;>ring
 exact DFunLike.congr_fun he F
theorem aIZ(h:aGg α^m∣aHn α β (aH2 α 0 F)):
  aGg α^m∣aH2 α 1 (delta β F):=by
 rw[←aI6]
 exact aHK _ h
theorem aIm:aGg α^m∣F↔ ∀x,aGn α^m∣F.coeff x:=by
 rw[aGg,←map_pow,C_dvd_iff_dvd_coeff]
theorem aIY(h:aGg α^m∣aH2 α 1 F)(x:Shape):
  aGn α^(m-x.degree-ord x)∣F.coeff x:=by
 have hh:=aIm.mp h x
 rw[aH3,one_mul] at hh
 by_cases h₁:m≤ord x+x.degree
 · rw[show m-x.degree-ord x=0 by omega,pow_zero]
   exact one_dvd _
 have he:m=(ord x+x.degree)+(m-x.degree-ord x):=by omega
 rw[he,pow_add] at hh
 exact(mul_dvd_mul_iff_left (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero α))).mp hh
end aaa.adI
end
end
section
/-! Clear the negative index powers in a general input. The resulting scaled input remains inside both caps. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
theorem aHN(α:k)(hF:F∈box k a w w):
  ∃G∈box k a w w,aH2 α 0 G=aGg α^w*F:=by
 let g (x:Shape):=aGn α^(w-ord x)*F.coeff x
 let G:= ∑x∈F.support,monomial x (g x)
 have he (x:Shape):G.coeff x=g x:=by
  simp only[G,MvPolynomial.coeff_sum,MvPolynomial.coeff_monomial]
  rw[Finset.sum_ite_eq']
  split
  · rfl
  next h=>dsimp only[g];rw[notMem_support_iff.mp h,mul_zero]
 have hz (x:Shape) (hx:x∉F.support):G.coeff x=0:=by
  rw[he];dsimp only[g];rw[notMem_support_iff.mp hx,mul_zero]
 refine⟨G,mem_box.mpr (fun x hx=>mem_box.mp hF x (by
  by_contra hh;exact mem_support_iff.mp hx (hz _ hh))),?_⟩
 ext x:1
 rw[aH3,zero_mul,add_zero,aGg,←map_pow,MvPolynomial.coeff_C_mul]
 by_cases hx:x∈F.support
 · have hi:=(entry.mp (mem_box.mp hF x hx)).2.1
   rw[he];dsimp only[g];rw[←mul_assoc,←pow_add,Nat.add_sub_of_le hi]
 rw[hz _ hx,notMem_support_iff.mp hx,mul_zero,mul_zero]
theorem aH8(hF:F∈box k a w w)(h:aGg α^(m+w)∣aH2 α 1 F):
  aGg α^(m-a)∣F:=by
 rw[aIm]
 intro x
 by_cases hx:x∈F.support
 · obtain⟨hd,hi,_⟩:=entry.mp (mem_box.mp hF x hx)
   exact(pow_dvd_pow _ (by omega)).trans (aIY h x)
 rw[notMem_support_iff.mp hx]
 exact dvd_zero _
theorem aHI(h:aGg α^m∣aGg α^w*F):aGg α^(m-w)∣F:=by
 by_cases hw:w≤ m
 · have hh:aGg α^w*aGg α^(m-w)∣aGg α^w*F:=by
    rw[←pow_add,Nat.add_sub_of_le hw]
    exact h
   exact(mul_dvd_mul_iff_left (pow_ne_zero _ (aGh _))).mp hh
 rw[Nat.sub_eq_zero_of_le (le_of_not_ge hw),pow_zero]
 exact one_dvd _
end aaa.adI
end
end
section
/-! No primitive polynomial can have local contact exceeding the sum of its two jet caps. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
theorem aIo(α:k):Prime (aGg α):=
 (MvPolynomial.prime_C_iff Coord).mpr (Polynomial.prime_X_sub_C _)
theorem aIq(hH:Atom R H)(α:k):¬aGg α∣H:=by
 intro he
 have hh:=((aIo α).associated_of_dvd hH.prime he).symm.dvd
 have hd:=aFU (aGh _) hh
 rw[aGg,totalDegree_C] at hd
 exact hH.degree_pos.not_ge hd
variable[CharP k 2130706433]
theorem aHW(hF:F∈box k a w w)(hf:aGg α^m∣aHn α β F):
  aGg α^(m-a-w)∣F:=by
 obtain⟨s₀⟩:=aI0 k
 obtain⟨G,hG,he⟩:=aHN α hF
 have hh:aGg α^(m+w)∣aHn α β (aH2 α 0 G):=by
  rw[he,map_mul,map_pow,aGg,aHo,add_comm,pow_add]
  exact mul_dvd_mul dvd_rfl hf
 have hd:=aH8 ((aH0 β).aF8 hG) (aIZ hh)
 have hx:=aHK (recover β s₀.A s₀.B) hd
 rw[aIR] at hx
 have hg:=aHK (aH2 α 0) hx
 rw[he] at hg
 exact aHI hg
theorem aHV(hH:Atom R H)(hh:aGg α^m∣aHn α β H):
  m≤H.totalDegree+Raw.index H:=by
 have hb:=aHW (aF7.mpr ⟨le_rfl,le_rfl⟩) hh
 by_contra hn
 exact aIq hH α ((dvd_pow_self _ (by omega)).trans hb)
end aaa.adI
end
end
section
/-! At large precision a short coefficient vector and a second scaled vector give independent columns. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
def adu(m:ℕ)(x:Shape):=m-x.degree-ord x
theorem aI1{g:Shape→ℕ}(hf:F∈aG5 k (entries a w w) g):
  F∈box k a w w:=
 mem_box.mpr fun x hx=>(aG7.mp hf x hx).1
theorem aI2{g:Shape→ℕ}(hf:F∈aG5 k (entries a w w) g)
  (hh:∀x∈F.support,aGn α^(g x)∣F.coeff x):F=0:=by
 by_contra hn
 obtain⟨x,hx⟩:=support_nonempty.mpr hn
 have hd:=Polynomial.natDegree_le_of_dvd (hh x hx) (mem_support_iff.mp hx)
 rw[Polynomial.natDegree_pow,aGn,Polynomial.natDegree_X_sub_C,mul_one] at hd
 exact(aG7.mp hf x hx).2.not_ge hd
def normalized(α β:k)(s₀:aHB k):ahI k →ₐ[Polynomial k] ahI k:=
 (aH2 α 0).comp (recover β s₀.A s₀.B)
theorem aIv(α β:k)(s₀:aHB k)(hF:F∈box k a w w):
  normalized α β s₀ F∈box k a w w:=
 (aH5 α 0).aF8 ((aIS β s₀.A s₀.B).aF8 hF)
theorem aIw(α β:k)(s₀:aHB k)(F:ahI k)(x:Shape):
  aGn α^(ord x)∣(normalized α β s₀ F).coeff x:=by
 rw[normalized,AlgHom.comp_apply,aH3,zero_mul,add_zero]
 exact dvd_mul_right ..
variable[CharP k 2130706433]
theorem aIy(s₀:aHB k)(hm:a+2*w≤ m)
  (hf:F∈aG5 k (entries a w w) ord)
  (hg:G∈aG5 k (entries a w w) (adu m))
  (hh:aGg α^m∣aHn α β (F+normalized α β s₀ G)):F=0∧G=0:=by
 have hb:=aHW (Submodule.add_mem _ (aI1 hf)
  (aIv α β s₀ (aI1 hg))) hh
 have he:F=0:=by
  refine aI2 (α:=α) hf fun x hx=> ?_
  have hw:=(entry.mp (aG7.mp hf _ hx).1).2.1
  have hd:aGn α^(ord x)∣(F+normalized α β s₀ G).coeff x:=
   (pow_dvd_pow _ (by omega)).trans (aIm.mp hb x)
  rw[AddMonoidAlgebra.coeff_add,Finsupp.add_apply] at hd
  exact(dvd_add_left (aIw _ _ _ _ _)).mp hd
 rw[he,zero_add,normalized,AlgHom.comp_apply] at hh
 have hx:=aIZ hh
 rw[aHZ] at hx
 exact⟨he,aI2 hg (fun x _=>aIY hx x)⟩
end aaa.adI
end
end
section
/-! An injective linear map at high precision gives the required lower bound with one unit of loss per ordinary jet degree. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
abbrev aHA(k:Type) [Field k] (a w m:ℕ):=
 aG5 k (entries a w w) ord×aG5 k (entries a w w) (adu m)
def register(α β:k)(s₀:aHB k)(a w m:ℕ):
  aHA k a w m →ₗ[k] ahI k where
 toFun v:=v.1.val+normalized α β s₀ v.2.val
 map_add' x y:=by
  simp only[Prod.fst_add,Prod.snd_add,Submodule.coe_add,map_add,add_add_add_comm]
 map_smul' c x:=by
  simp only[Prod.smul_fst,Prod.smul_snd,Submodule.coe_smul_of_tower,aGd,
   map_mul,algHom_C,algebraMap_eq,RingHom.id_apply,mul_add]
theorem aIT(α β:k)(s₀:aHB k)(v:aHA k a w m):
  register α β s₀ a w m v=v.1.val+normalized α β s₀ v.2.val:=rfl
theorem aIz(k:Type)[Field k](hm:a+2*w≤ m):
  finrank k (aHA k a w m)=aFJ a w w 1 m:=by
 letI:Module.Free k (aG5 k (entries a w w) ord):=Module.Free.of_divisionRing k (aG5 k (entries a w w) ord)
 letI:Module.Free k (aG5 k (entries a w w) (adu m)):=Module.Free.of_divisionRing k (aG5 k (entries a w w) (adu m))
 unfold aHA
 rw[Module.finrank_prod,aG6,aG6,←sum_add_distrib,aFJ]
 refine sum_congr rfl fun x hx=> ?_
 obtain⟨hd,hi,_⟩:=entry.mp hx
 rw[adu,one_mul]
 omega
theorem aIc[CharP k 2130706433](α β:k)(hm:a+2*w≤ m):
  aFJ a w w 1 m≤finrank k (aGW α β a w w m):=by
 obtain⟨s₀⟩:=aI0 k
 let f:=(aFD α β m).comp (register α β s₀ a w m)
 have hf:Function.Injective f:=by
  apply(injective_iff_map_eq_zero _).mpr
  intro v h
  have h₁:register α β s₀ a w m v∈LinearMap.ker (aFD α β m):=
   LinearMap.mem_ker.mpr h
  obtain⟨he,hg⟩:=aIy s₀ hm v.1.property v.2.property (aFE.mp h₁)
  exact Prod.ext (Subtype.ext he) (Subtype.ext hg)
 have hs:LinearMap.range f≤aGW α β a w w m:=by
  rintro _ ⟨v,rfl⟩
  exact⟨register α β s₀ a w m v,Submodule.add_mem _ (aI1 v.1.property)
   (aIv _ _ _ (aI1 v.2.property)),rfl⟩
 have h:=Submodule.finrank_mono hs
 rw[LinearMap.finrank_range_of_inj hf,aIz k hm] at h
 exact h
end aaa.adI
end
end
section
/-! A numerical first moment certificate at high precision makes the selected columns a basis. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
def Balanced(a w n:ℕ):=
 a+2*w≤n∧cost a w w n≤aFJ a w w 1 n
def aHS(α:k)(a w m:ℕ)(j: ↥(aef a w w m)):=
 col α m j.val.1 j.val.2
theorem aII(hm:m≤n)(h:project α n F=project α n G):
  project α m F=project α m G:=by
 rw[←sub_eq_zero,←map_sub,aGV] at h ⊢
 exact(pow_dvd_pow _ hm).trans h
theorem aIp(hm:m≤n)(w:ℕ)(x:Shape):ajE w w m x≤ajE w w n x:=
 Nat.sub_le_sub_right hm _
variable[CharP k 2130706433]
theorem Balanced.full(h:Balanced a w n)(α β:k):
  aGW α β a w w n=ahE α a w w n:=
 Submodule.eq_of_le_of_finrank_le (upper ..)
  ((aG4 ..).trans (h.2.trans (aIc α β h.1)))
theorem Balanced.free(h:Balanced a w n)(α:k):
  LinearIndependent k (aHS α a w n):=by
 apply linearIndependent_iff_card_le_finrank_span.mpr
 change Fintype.card ↥(aef a w w n)≤finrank k (ahE α a w w n)
 rw[Fintype.card_coe,aFC,←h.full α α]
 exact h.2.trans (aIc α α h.1)
theorem Balanced.smaller(h:Balanced a w n)(hm:m≤n)(α β:k):
  aGW α β a w w m=ahE α a w w m:=by
 apply le_antisymm (upper ..)
 apply Submodule.span_le.mpr
 rintro _ ⟨j,rfl⟩
 obtain⟨hx,hi⟩:=mem_sigma.mp j.property
 have hc:=aFH hx ((mem_range.mp hi).trans_le (aIp hm _ _)) α
 rw[←h.full α β] at hc
 obtain⟨F,hF,he⟩:=hc
 exact⟨F,hF,aII hm he⟩
end aaa.adI
end
end
section
/-! Lift a relation at small precision by multiplying every term by the identical local power. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
def aIk(a w:ℕ)(hm:m≤n)(j: ↥(aef a w w m)):
  ↥(aef a w w n):=
 ⟨⟨j.val.1,n-m+j.val.2⟩,by
  obtain⟨hx,hi⟩:=mem_sigma.mp j.property
  refine mem_sigma.mpr ⟨hx,mem_range.mpr ?_⟩
  have hh:=mem_range.mp hi
  change n-m+j.val.2<ajE w w n j.val.1
  unfold ajE asd.fee at hh ⊢
  omega⟩
theorem aHT(a w:ℕ)(hm:m≤n):
  Function.Injective (aIk a w hm):=by
 rintro ⟨⟨x,i⟩,hi⟩ ⟨⟨y,j⟩,hj⟩ he
 have hx:x=y:=congrArg (fun j=>j.val.1) he
 have hy:n-m+i=n-m+j:=congrArg (fun j=>j.val.2) he
 subst y
 obtain rfl:=Nat.add_left_cancel hy
 rfl
def aHO(α:k)(x:Shape)(i:ℕ):=
 (aHr α).raw i (x 0) (x 1) (x 2) (x 3)
theorem aHP(α:k)(x:Shape)(i j:ℕ):
  aHO α x (i+j)=aGg α^i*aHO α x j:=by
 simp only[aHO,aHr,Jet.raw,pow_add,mul_assoc]
theorem aIH{ι:Type} [Fintype ι](α:k)(n:ℕ)(c:ι→k)(u:ι→ahI k):
  (∑i,c i•project α n (u i))=0↔aGg α^n∣ ∑i,c i•u i:=by
 rw[←aGV,map_sum]
 simp only[map_smul]
theorem aHL(α:k)(hm:m≤n)(j: ↥(aef a w w m)):
  aHS α a w n (aIk a w hm j) =
   project α n (aGg α^(n-m)*aHO α j.val.1 j.val.2):=by
 rw[←aHP]
 rfl
theorem aIl(hm:m≤n)(c: ↥(aef a w w m)→k)
  (hc: ∑j,c j•aHS α a w m j=0):
  ∑j,c j•aHS α a w n (aIk a w hm j)=0:=by
 let u (j: ↥(aef a w w m)):=aHO α j.val.1 j.val.2
 have h₀:=(aIH α m c u).mp hc
 simp_rw [aHL]
 apply(aIH α n c (fun j=>aGg α^(n-m)*u j)).mpr
 simp_rw [←mul_smul_comm,←mul_sum]
 have hh:=mul_dvd_mul (dvd_rfl (a:=aGg α^(n-m))) h₀
 rw[←pow_add,Nat.sub_add_cancel hm] at hh
 exact hh
end aaa.adI
end
end
section
/-! Exact local rank at every precision below the balancing certificate. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable[CharP k 2130706433]
theorem Balanced.independent(h:Balanced a w n)(hm:m≤n)(α:k):
  LinearIndependent k (aHS α a w m):=by
 rw[Fintype.linearIndependent_iff]
 intro c hc
 exact Fintype.linearIndependent_iff.mp
  ((h.free α).comp _ (aHT a w hm)) c (aIl hm c hc)
theorem Balanced.rank(h:Balanced a w n)(hm:m≤n)(α β:k):
  finrank k (aGW α β a w w m)=cost a w w m:=by
 rw[h.smaller hm]
 have he:=finrank_span_eq_card (h.independent hm α)
 rw[Fintype.card_coe,aFC] at he
 exact he
end aaa.adI
end
end
section
/-! Exact local contact orders of a primitive equation and cancellation in products. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
structure ajj(α β:k) (H:ahI k) (j:ℕ):Prop where
 divides:aGg α^j∣aHn α β H
 next:¬aGg α^(j+1)∣aHn α β H
theorem aIG[CharP k 2130706433](hH:Atom R H)(α β:k):
  ∃j,ajj α β H j:=by
 have h:∃j:ℕ,¬aGg α^(j+1)∣aHn α β H:=
  ⟨H.totalDegree+Raw.index H,fun hh=>(Nat.lt_succ_self _).not_ge (aHV hH hh)⟩
 refine⟨Nat.find h,?_,Nat.find_spec h⟩
 generalize he:Nat.find h=j
 cases j with
 | zero=>rw[pow_zero];exact one_dvd _
 | succ j=>
  by_contra hn
  have ht:=Nat.find_min' h hn
  omega
theorem ajj.cancel(h:ajj α β H j):
  aGg α^m∣aHn α β (H*G)↔aGg α^(m-j)∣aHn α β G:=by
 rw[map_mul]
 constructor
 · intro hx
   obtain⟨Q,hQ⟩:=h.divides
   have hn:¬aGg α∣Q:=by
    intro hv
    exact h.next (by rw[hQ,pow_succ];exact mul_dvd_mul dvd_rfl hv)
   rw[hQ,mul_assoc] at hx
   exact(aIo α).pow_dvd_of_dvd_mul_left _ hn (aHI hx)
 intro hx
 have hh:m≤j+(m-j):=by omega
 exact(pow_dvd_pow _ hh).trans (by rw[pow_add];exact mul_dvd_mul h.divides hx)
theorem ajj.aHJ(h:ajj α β H j)(e:ℕ):
  aGg α^m∣aHn α β (H^e*G)↔aGg α^(m-e*j)∣aHn α β G:=by
 induction e generalizing m with
 | zero=>rw[pow_zero,one_mul,zero_mul,Nat.sub_zero]
 | succ e ih=>
  rw[pow_succ',mul_assoc,h.cancel,ih,Nat.succ_mul,add_comm (e*j),Nat.sub_sub]
end aaa.adI
end
end
section
/-! Elementary dimension identities for local subquotients, allowing an infinite-dimensional polynomial domain. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{M N L:Type} [AddCommGroup M][Module k M]
 [AddCommGroup N][Module k N][AddCommGroup L][Module k L]
theorem aIX(V:Submodule k M)(f:M →ₗ[k] N)(g:M →ₗ[k] L)
  (h:∀x,f x=0↔g x=0):
  finrank k (V.map f)=finrank k (V.map g):=by
 have he:LinearMap.ker f=LinearMap.ker g:=by
  ext x
  rw[LinearMap.mem_ker,LinearMap.mem_ker]
  exact h x
 rw[←LinearMap.range_domRestrict,←LinearMap.range_domRestrict,
  ←(f.domRestrict V).quotKerEquivRange.finrank_eq,
  ←(g.domRestrict V).quotKerEquivRange.finrank_eq,LinearMap.ker_domRestrict,
  LinearMap.ker_domRestrict,he]
theorem aHX{V W:Submodule k M} [Module.Finite k V](h:W≤V):
  finrank k (V.map W.mkQ)+finrank k W=finrank k V:=by
 have ht:=(W.mkQ.domRestrict V).finrank_range_add_finrank_ker
 rw[LinearMap.range_domRestrict,LinearMap.ker_domRestrict,Submodule.ker_mkQ,
  ←Submodule.finrank_map_subtype_eq,Submodule.map_comap_eq,Submodule.range_subtype,
  inf_eq_right.mpr h] at ht
 exact ht
theorem aHY(V:Submodule k M)(f:M →ₗ[k] N)(W:Submodule k N)
  [Module.Finite k (V.map f)](h:W≤V.map f):
  finrank k (V.map (W.mkQ.comp f))+finrank k W=finrank k (V.map f):=by
 rw[Submodule.map_comp]
 exact aHX h
end aaa.adI
end
end
section
/-! Factor the local contact test by all multiples of the fixed equation with the residual jet caps. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
def shadow(H:ahI k)(α β:k)(a w m:ℕ):Submodule k (Image α m):=
 (box k a w w).map ((aFD α β m).comp (LinearMap.mulLeft k H))
def aIr(H:ahI k)(α β:k)(a w m:ℕ):=
 (shadow H α β a w m).mkQ.comp (aFD α β m)
theorem aI4(hb:H∈box k b u u)(ha:b≤a)(hw:u≤w):
  shadow H α β (a-b) (w-u) m≤aGW α β a w w m:=by
 rintro _ ⟨F,hF,rfl⟩
 refine⟨H*F,?_,rfl⟩
 have hg:=aGs hb hF
 rwa[Nat.add_sub_of_le ha,Nat.add_sub_of_le hw] at hg
theorem aHM:aFD α β m F=0↔aGg α^m∣aHn α β F:=by
 rw[←aFE,LinearMap.mem_ker]
theorem aIt:aIr H α β a w m F=0↔
  ∃G∈box k a w w,aGg α^m∣aHn α β (F-H*G):=by
 rw[aIr,LinearMap.comp_apply,←LinearMap.mem_ker,Submodule.ker_mkQ]
 constructor
 · rintro ⟨G,hG,he⟩
   refine⟨G,hG,?_⟩
   rw[←aHM,map_sub,sub_eq_zero]
   exact he.symm
 rintro ⟨G,hG,he⟩
 rw[←aHM,map_sub,sub_eq_zero] at he
 exact⟨G,hG,he.symm⟩
theorem aI3(hp:ajj α β H j)(a w m:ℕ):
  finrank k (shadow H α β a w m)=finrank k (aGW α β a w w (m-j)):=by
 apply aIX
 intro F
 change aFD α β m (H*F)=0↔aFD α β (m-j) F=0
 rw[aHM,aHM,hp.cancel]
theorem aIs[CharP k 2130706433](hb:H∈box k b u u)(ha:b≤a)
  (hw:u≤w)(hp:ajj α β H j)(hB:Balanced (a-b) (w-u) n)(hm:m-j≤n)
  (P:Submodule k (ahI k))(hP:P≤box k a w w):
  finrank k (P.map (aIr H α β (a-b) (w-u) m))+cost (a-b) (w-u) (w-u) (m-j)
   ≤ cost a w w m:=by
 let f:=aFD α β m
 let V:=shadow H α β (a-b) (w-u) m
 have hl:V≤(box k a w w).map f:=aI4 hb ha hw
 have h₁:Module.Finite k ((box k a w w).map f):=aF4
 have hg:=aHY _ f _ hl
 rw[show finrank k V=cost (a-b) (w-u) (w-u) (m-j) from
  (aI3 hp _ _ m).trans (hB.rank hm α β)] at hg
 have h₂:Module.Finite k ((box k a w w).map (V.mkQ.comp f)):=by
  rw[Submodule.map_comp]
  infer_instance
 change finrank k (P.map (V.mkQ.comp f))+_≤_
 refine(Nat.add_le_add_right (Submodule.finrank_mono (Submodule.map_mono hP)) _).trans ?_
 exact hg.le.trans (aHs ..)
end aaa.adI
end
end
section
/-! Take the residue and quotient of each scalar coefficient without changing either jet cap. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aab
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open adI Biv
local notation "Coord" => Fin 4
variable{F G H R:ahI k}{P Q S:ahJ k}{D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=ahI k)
local notation "LV" => (Polynomial.X : ahJ k)
open MvPolynomial
def aIU(f:Polynomial k→ Polynomial k)(F:ahI k):=
 ∑x∈F.support,monomial x (f (F.coeff x))
theorem aIW(f:Polynomial k→ Polynomial k)(hf:f 0=0)(F:ahI k)(x:Shape):
  (aIU f F).coeff x=f (F.coeff x):=by
 rw[aIU,coeff_sum]
 by_cases hx:x∈F.support
 · simp[coeff_monomial,hx]
 rw[notMem_support_iff.mp hx,hf]
 refine sum_eq_zero fun y hy=> ?_
 rw[coeff_monomial,ite_eq_right (by intro h;subst y;contradiction)]
theorem aIV(f:Polynomial k→ Polynomial k)(hf:f 0=0)
  (hF:F∈box k a w w):aIU f F∈box k a w w:=by
 refine mem_box.mpr fun x hx=>mem_box.mp hF x ?_
 by_contra he
 exact mem_support_iff.mp hx (by rw[aIW f hf,notMem_support_iff.mp he,hf])
theorem aH6(hD:0<D.natDegree)(hF:F∈box k a w w):
  ∃G∈awu k a w w 0 D.natDegree,∃R∈box k a w w,F=G+cc D*R:=by
 have hd:(0:Polynomial k)%D=0:=by simp
 have hq:(0:Polynomial k)/D=0:=by simp
 refine⟨aIU (· % D) F,(aHj hD).mpr ⟨aIV _ hd hF,fun x=> ?_⟩,
  aIU (· / D) F,aIV _ hq hF,?_⟩
 · rw[aIW _ hd]
   exact Polynomial.natDegree_mod_lt _ hD.ne'
 ext x:1
 rw[AddMonoidAlgebra.coeff_add,Finsupp.add_apply,MvPolynomial.coeff_C_mul,aIW _ hd,aIW _ hq]
 exact(EuclideanDomain.mod_add_div _ _).symm
end aaa.aab
end
end
section
/-! Split every allowed label polynomial into a low residue and a multiple with the same caps. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aab
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open adI Biv
local notation "Coord" => Fin 4
variable{F G H R:ahI k}{P Q S:ahJ k}{D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=ahI k)
local notation "LV" => (Polynomial.X : ahJ k)
theorem aHR{R:Type} [CommRing R][Algebra k R]{V:Submodule k R}
  (v:Fin (l+1)→V)(hi:i<l+1):
  (collect l V v).coeff i=(v ⟨i,hi⟩).val:=
 Polynomial.ofFn_coeff_eq_val_of_lt _ hi
theorem aHQ{R:Type} [CommRing R][Algebra k R]{V:Submodule k R}
  (v:Fin (l+1)→V)(hi:l+1≤ i):
  (collect l V v).coeff i=0:=Polynomial.ofFn_coeff_eq_zero_of_ge _ hi
theorem aH7(hD:0<D.natDegree)(hP:P∈ahS k l a w):
  ∃Q∈aBV k l a w D.natDegree,∃S∈ahS k l a w,P=Q+LC (cc D)*S:=by
 obtain⟨hd,h⟩:=ahL.mp hP
 have hp (i:Fin (l+1)):=aH6 hD (h i.val)
 choose G hG R hR he using hp
 let v (i:Fin (l+1)):awu k a w w 0 D.natDegree:=⟨G i,hG i⟩
 let z (i:Fin (l+1)):box k a w w:=⟨R i,hR i⟩
 refine⟨collect l _ v,⟨v,rfl⟩,collect l _ z,⟨z,rfl⟩,?_⟩
 apply Polynomial.ext
 intro i
 rw[Polynomial.coeff_add,Polynomial.coeff_C_mul]
 rcases lt_or_ge i (l+1) with hi|hi
 · rw[aHR v hi,aHR z hi]
   exact he ⟨i,hi⟩
 rw[aHQ v hi,aHQ z hi,mul_zero,add_zero]
 exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
theorem aIN(hF:F∈box k b u u)(hP:P∈ahS k l a w):
  LC F*P∈ahS k l (b+a) (u+w):=by
 obtain⟨hd,h⟩:=ahL.mp hP
 refine ahL.mpr ⟨(Polynomial.natDegree_C_mul_le ..).trans hd,fun i=> ?_⟩
 rw[Polynomial.coeff_C_mul]
 exact aGs hF (h i)
theorem aIK(D:Polynomial k)(hP:P∈ahS k l a w):
  LC (cc D)*P∈ahS k l a w:=by
 have hc:cc D∈box k 0 0 0:=by
  rw[aF7,Raw.index]
  simp
 simpa only[zero_add] using aIN hc hP
end aaa.aab
end
end
section
/-! The homogeneous fractional-linear transformation preserves each rack. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aab
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open adI Biv
local notation "Coord" => Fin 4
variable{F G H R:ahI k}{P Q S:ahJ k}{D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=ahI k)
local notation "LV" => (Polynomial.X : ahJ k)
variable{A B:Polynomial k}
def line(A B:Polynomial k):=LC (cc A)*LV+LC (cc B)
theorem aIn(A B:Polynomial k):(line A B).natDegree≤1:=
 Polynomial.natDegree_add_le_of_degree_le
  ((Polynomial.natDegree_C_mul_le ..).trans Polynomial.natDegree_X_le) (by simp)
theorem aIJ(hF:F∈box k a w w):LC F∈ahS k 0 a w:=by
 refine ahL.mpr ⟨by simp,fun i=> ?_⟩
 cases i with
 | zero=>rw[Polynomial.coeff_C_zero];exact hF
 | succ i=>rw[Polynomial.coeff_C_succ];exact zero_mem _
theorem aIO(hP:P∈ahS k l a w):P*LV∈ahS k (l+1) a w:=by
 obtain⟨hd,hf⟩:=ahL.mp hP
 refine ahL.mpr ⟨(Polynomial.natDegree_mul_le).trans
  (Nat.add_le_add hd Polynomial.natDegree_X_le),fun i=> ?_⟩
 cases i with
 | zero=>rw[Polynomial.coeff_mul_X_zero];exact zero_mem _
 | succ i=>rw[Polynomial.coeff_mul_X];exact hf i
theorem aIL(hP:P∈ahS k l a w)(A B:Polynomial k):
  P*line A B∈ahS k (l+1) a w:=by
 have h₁:=aIK A (aIO hP)
 have h₂:=aIK B hP
 rw[line,mul_add,mul_left_comm P (LC (cc A)) LV,mul_comm P (LC (cc B))]
 have h₃:ahS k l a w≤ahS k (l+1) a w:=afg (Nat.le_succ l) le_rfl
 exact Submodule.add_mem _ h₁ (h₃ h₂)
theorem aIM(hP:P∈ahS k l a w)(A B:Polynomial k)(i:ℕ):
  P*line A B^i∈ahS k (l+i) a w:=by
 induction i with
 | zero=>rwa[pow_zero,mul_one,add_zero]
 | succ i ih=>
  rw[pow_succ,←mul_assoc,←Nat.add_assoc]
  exact aIL ih A B
theorem aIB(hP:P∈ahS k l a w)(A B C D:Polynomial k):
  polar l (line A B) (line C D) P∈ahS k l a w:=by
 obtain⟨hd,hf⟩:=ahL.mp hP
 rw[aGN hd]
 refine Submodule.sum_mem _ fun i hi=> ?_
 have hx:=aIM (aIM (aIJ (hf i)) A B i) C D (l-i)
 rwa[zero_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))] at hx
theorem aIA(x y:ahJ k)(A B:Polynomial k):
  polar 1 x y (line A B)=LC (cc A)*x+LC (cc B)*y:=by
 rw[line,map_add,aGF,aGG,aGE,pow_one]
end aaa.aab
end
end
section
/-! The inverse pole transformation and its homogeneous determinant identity. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aab
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open adI Biv
local notation "Coord" => Fin 4
variable{F G H R:ahI k}{P Q S:ahJ k}{D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=ahI k)
local notation "LV" => (Polynomial.X : ahJ k)
structure ajz(k:Type) [Field k] where
 base:Polynomial k
 aIb:Polynomial k
 unit:Polynomial k
 anchor:k
namespace ajz
variable(A:ajz k)
def abE:=line (-A.unit) (Polynomial.C A.anchor*A.unit)
def denominator:=line A.aIb A.base
def aIe:=line (-A.base) (Polynomial.C A.anchor*A.unit)
def aId:=line A.aIb A.unit
def determinant:=A.unit*(A.base+Polynomial.C A.anchor*A.aIb)
def swap(l:ℕ):ahJ k →ₗ[k] ahJ k:=
 (polar l A.aIe A.aId).restrictScalars k
theorem aAn(P:ahJ k)(hp:P∈ahS k l a w):A.swap l P∈ahS k l a w:=
 aIB hp _ _ _ _
theorem aHG:
  polar 1 A.abE A.denominator A.aIe=LC (cc A.determinant)*LV:=by
 rw[aIe,aIA,abE,denominator,line,line,determinant]
 simp only[map_mul,map_neg,map_add]
 ring
theorem aHF:
  polar 1 A.abE A.denominator A.aId=LC (cc A.determinant):=by
 rw[aId,aIA,abE,denominator,line,line,determinant]
 simp only[map_mul,map_neg,map_add]
 ring
theorem back(hp:P.natDegree≤l):
  polar l A.abE A.denominator (A.swap l P)=LC (cc A.determinant)^l*P:=by
 change polar l A.abE A.denominator (polar l A.aIe A.aId P)=_
 have hu:A.aIe.natDegree≤1:=aIn ..
 have hv:A.aId.natDegree≤1:=aIn ..
 rw[polar_comp hp hu hv,A.aHG,A.aHF,aGM hp]
theorem aHH(hp:P.natDegree≤l)(Q:ahJ k)(H:ahI k):
  polar l A.abE A.denominator (A.swap l P-LC H*Q) =
   LC (cc A.determinant)^l*P-LC H*polar l A.abE A.denominator Q:=by
 rw[map_sub,A.back hp,aGF]
end ajz
end aaa.aab
end
end
section
/-! Coefficient orders in one label parameter over an arbitrary commutative ring. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aab
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
variable{R:Type} [CommRing R]{P Q x y u v:Polynomial R}
local notation "CV" => Polynomial.C (R:=R)
local notation "XV" => (Polynomial.X : Polynomial R)
variable{D:R}
def aHz(D:R)(n:ℕ)(P:Polynomial R):=
 ∀i,D^(n-i)∣P.coeff i
namespace aHz
theorem zero(P:Polynomial R):aHz D 0 P:=by
 intro i
 rw[Nat.zero_sub,pow_zero]
 exact one_dvd _
theorem weaken(h:aHz D m P)(hn:n≤m):aHz D n P:=
 fun i=>(pow_dvd_pow D (Nat.sub_le_sub_right hn i)).trans (h i)
theorem one(h:D∣P.coeff 0):aHz D 1 P:=by
 intro i
 cases i with
 | zero=>rwa[Nat.sub_zero,pow_one]
 | succ i=>rw[show 1-(i+1)=0 by omega,pow_zero];exact one_dvd _
theorem mul(h:aHz D m P)(g:aHz D n Q):aHz D (m+n) (P*Q):=by
 intro i
 rw[Polynomial.coeff_mul]
 refine Finset.dvd_sum fun x hx=> ?_
 have he:=mem_antidiagonal.mp hx
 have hh:=mul_dvd_mul (h x.1) (g x.2)
 rw[←pow_add] at hh
 exact(pow_dvd_pow D (by omega)).trans hh
theorem pow(h:aHz D 1 P)(i:ℕ):aHz D i (P^i):=by
 induction i with
 | zero=>exact zero _
 | succ i ih=>rw[pow_succ];exact ih.mul h
theorem right(h:aHz D n P)(Q:Polynomial R):aHz D n (P*Q):=
 h.mul (zero Q)
theorem of_dvd(h:CV D^n∣P):aHz D n P:=by
 intro i
 rw[←map_pow,Polynomial.C_dvd_iff_dvd_coeff] at h
 exact(pow_dvd_pow D (Nat.sub_le n i)).trans (h i)
theorem sum{ι:Type}{s:Finset ι}{p:ι→ Polynomial R}
  (h:∀i∈s,aHz D n (p i)):aHz D n (∑i∈s,p i):=by
 intro j
 rw[Polynomial.finsetSum_coeff]
 exact Finset.dvd_sum fun i hi=>h i hi j
end aHz
end aaa.aab
end
end
section
/-! Contact in the translated label, with powers of one common pole polynomial. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aab
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open adI Biv
local notation "Coord" => Fin 4
variable{F G H R:ahI k}{P Q S:ahJ k}{D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=ahI k)
local notation "LV" => (Polynomial.X : ahJ k)
def aHU(D:Polynomial k)(b:ℕ)(P:ahJ k):=
 ∀i<b,cc D^(b-i)∣(Polynomial.taylor (xx 0) P).coeff i
def aHD(D:Polynomial k)(b:ℕ):Submodule k (ahJ k) where
 carrier:={P | aHU D b P}
 zero_mem':=by
  intro i hi
  rw[map_zero,Polynomial.coeff_zero]
  exact dvd_zero _
 add_mem':=by
  intro P Q hP hQ i hi
  rw[map_add,Polynomial.coeff_add]
  exact dvd_add (hP i hi) (hQ i hi)
 smul_mem':=by
  intro c P hP i hi
  rw[LinearMap.map_smul_of_tower,Polynomial.coeff_smul,Algebra.smul_def]
  exact dvd_mul_of_dvd_right (hP i hi) _
theorem aHE:P∈aHD D b↔
  ∀i<b,cc D^(b-i)∣(Polynomial.taylor (xx 0) P).coeff i:=Iff.rfl
theorem aIF(D:Polynomial k):aHD D 0=⊤ := by
 apply top_unique
 exact fun _ _ i hi=>(Nat.not_lt_zero _ hi).elim
theorem aID(hP:P∈aHD D b)(F:ahI k):LC F*P∈aHD D b:=by
 intro i hi
 rw[Polynomial.taylor_mul,Polynomial.taylor_C,Polynomial.coeff_C_mul]
 exact dvd_mul_of_dvd_right (hP i hi) _
theorem aIE(hD:D≠0):
  LC (cc D)*P∈aHD D (b+1)↔P∈aHD D b:=by
 have hd:cc D≠0:=MvPolynomial.C_ne_zero.mpr hD
 constructor
 · intro h i hi
   have he:=h i (by omega)
   rw[Polynomial.taylor_mul,Polynomial.taylor_C,Polynomial.coeff_C_mul,
    show b+1-i=b-i+1 by omega,pow_succ'] at he
   exact(mul_dvd_mul_iff_left hd).mp he
 intro h i hi
 rw[Polynomial.taylor_mul,Polynomial.taylor_C,Polynomial.coeff_C_mul]
 rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|he
 · rw[show i+1-i=1 by omega,pow_one]
   exact dvd_mul_right _ _
 rw[show b+1-i=b-i+1 by omega,pow_succ']
 exact mul_dvd_mul_left _ (h i he)
def tangent(k:Type)[Field k]:ahJ k:=
 Polynomial.X-Polynomial.C (MvPolynomial.X (σ:=Fin 4) (R:=Polynomial k) 0)
theorem aJb(D:Polynomial k)(b:ℕ)(P:ahJ k):
  tangent k^b*P∈aHD D b:=by
 intro i hi
 rw[tangent,Polynomial.taylor_mul,Polynomial.taylor_pow,Polynomial.taylor_X_sub_C,
  Polynomial.X_pow_dvd_iff.mp (dvd_mul_right _ _) i hi]
 exact dvd_zero _
end aaa.aab
end
end
section
/-! Pulling the translated contact back through any trial substitution. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aab
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open adI Biv
local notation "Coord" => Fin 4
variable{F G H R:ahI k}{P Q S:ahJ k}{D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=ahI k)
local notation "LV" => (Polynomial.X : ahJ k)
variable{T:Type} [CommRing T]{f₀:ahJ k →+* Polynomial T}{δ:T}
theorem aIC(hD:f₀ (LC (cc D))=Polynomial.C δ)
  (hp:P∈aHD D a)(hl:P.natDegree≤l)(x y:ahJ k)
  (hx:δ∣(f₀ (x-LC (xx 0)*y)).coeff 0):
  aHz δ a (f₀ (polar l x y P)):=by
 have ht:(Polynomial.taylor (xx 0) P).natDegree≤l:=by
  rw[Polynomial.natDegree_taylor]
  exact hl
 rw[←aHm hl (xx 0),aGN ht,map_sum]
 refine aHz.sum fun i hi=> ?_
 rw[map_mul,map_mul,map_pow,map_pow]
 have hu:=(aHz.one hx).pow i
 have hc:aHz δ (a-i) (f₀ (LC ((Polynomial.taylor (xx 0) P).coeff i))):=by
  by_cases he:i<a
  · have hg:=map_dvd f₀ (map_dvd LC (hp i he))
    rw[map_pow,map_pow,hD] at hg
    exact aHz.of_dvd hg
  rw[Nat.sub_eq_zero_of_le (le_of_not_gt he)]
  exact aHz.zero _
 exact((hc.mul hu).weaken (by omega)).right _
namespace ajz
variable(A:ajz k)
def aIa:=A.abE-LC (xx 0)*A.denominator
theorem lift(hD:f₀ (LC (cc D))=Polynomial.C δ)
  (hp:P∈ahS k l a w)(hq:Q.natDegree≤l)
  (hc:A.swap l P-LC H*Q∈aHD D a)(hx:δ∣(f₀ A.aIa).coeff 0):
  aHz δ a (f₀ (LC (cc A.determinant)^l*P-LC H*polar l A.abE A.denominator Q)):=by
 have hl:(A.swap l P-LC H*Q).natDegree≤l:=
  (Polynomial.natDegree_sub_le ..).trans
   (max_le (ahL.mp (A.aAn P hp)).1 ((Polynomial.natDegree_C_mul_le ..).trans hq))
 have he:=aIC hD hc hl A.abE A.denominator hx
 rw[A.aHH (ahL.mp hp).1 Q H] at he
 exact he
end ajz
end aaa.aab
end
end
section
/-! The Taylor coefficient at a physical label and its substitution law. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aab
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open adI Biv
local notation "Coord" => Fin 4
variable{F G H R:ahI k}{P Q S:ahJ k}{D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=ahI k)
local notation "LV" => (Polynomial.X : ahJ k)
variable{T:Type} [CommRing T]
def aHC(z:k)(i:ℕ):ahJ k →ₗ[ahI k] ahI k:=
 (Polynomial.lcoeff _ i).comp (Polynomial.taylor (cc (Polynomial.C z)))
theorem aIg(z:k)(i:ℕ)(P:ahJ k):
  aHC z i P=(Polynomial.taylor (cc (Polynomial.C z)) P).coeff i:=rfl
theorem aIj(z:k)(i:ℕ)(F:ahI k)(P:ahJ k):
  aHC z i (LC F*P)=F*aHC z i P:=by
 rw[aIg,Polynomial.taylor_mul,Polynomial.taylor_C,Polynomial.coeff_C_mul,aIg]
theorem aIi(z:k)(A B:Polynomial k):
  aHC z 0 (line A B)=cc (A*Polynomial.C z+B):=by
 rw[aIg,Polynomial.taylor_coeff_zero,line,Polynomial.eval_add,Polynomial.eval_mul,
  Polynomial.eval_C,Polynomial.eval_C,Polynomial.eval_X,map_add,map_mul]
def aIf(z:k)(φ:ahI k →+* T):ahJ k →+* Polynomial T:=
 (Polynomial.mapRingHom φ).comp (Polynomial.taylorAlgHom (cc (Polynomial.C z))).toRingHom
theorem aIP(z:k)(φ:ahI k →+* T)(P:ahJ k)(i:ℕ):
  (aIf z φ P).coeff i=φ (aHC z i P):=
 Polynomial.coeff_map (p:=Polynomial.taylor (cc (Polynomial.C z)) P) φ i
theorem aIQ(z:k)(φ:ahI k →+* T)(F:ahI k):
  aIf z φ (LC F)=Polynomial.C (φ F):=by
 change (Polynomial.taylor _ (LC F)).map φ=_
 rw[Polynomial.taylor_C,Polynomial.map_C]
namespace ajz
variable(A:ajz k)
def aH9(z:k):=A.aIb*Polynomial.C z+A.base
theorem aIh(z:k):
  aHC z 0 A.aIa=cc ((Polynomial.C A.anchor-Polynomial.C z)*A.unit)-xx 0*cc (A.aH9 z):=by
 rw[aIa,map_sub,aIj,abE,denominator,aIi,aIi,aH9]
 congr 2
 ring
end ajz
end aaa.aab
end
end
end
