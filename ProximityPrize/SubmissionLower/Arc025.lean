import ProximityPrize.SubmissionLower.CroppedDifference
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
section
set_option autoImplicit false
set_option linter.unusedSectionVars false

/- AsterDilation71 -/
section
/-! Diagonal dilations reveal the exact powers of the local variable carried by each jet monomial. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

def dilation(α:k)(r:ℕ):Form k →ₐ[Polynomial k] Form k:=
 aeval fun i:Coord=>lineX α^(i.val+r)*xx i

theorem dilated(α:k)(r:ℕ)(i:Coord):
  dilation α r (xx i)=lineX α^(i.val+r)*xx i:=aeval_X _ _

theorem dilation_stable(α:k)(r:ℕ):Stable (dilation α r):=by
 intro i
 rw[dilated,lineX,←map_pow]
 exact coeff_box _ (var_box i)

theorem ord_sum(x:Shape)(r:ℕ):
  ∑i:Coord,(i.val+r)*x i= ord x+r*x.degree:=by
 rw[ord_eq,deg_eq]
 simp[Fin.sum_univ_succ]
 ring

theorem dilation_mono(α:k)(r:ℕ)(x:Shape)(P:Polynomial k):
  dilation α r (monomial x P)=monomial x (localX α^(ord x+r*x.degree)*P):=by
 rw[←C_mul_monomial,monomial_eq,Finsupp.prod_fintype _ _ (by simp),map_mul,
  algHom_C,algebraMap_eq,map_prod]
 simp_rw [map_pow (dilation α r),dilated,mul_pow,←pow_mul]
 rw[prod_mul_distrib,Finset.prod_pow_eq_pow_sum,ord_sum,lineX,map_pow]
 ring

theorem dilation_coeff(α:k)(r:ℕ)(F:Form k)(x:Shape):
  (dilation α r F).coeff x=localX α^(ord x+r*x.degree)*F.coeff x:=by
 conv=>lhs;rw[F.as_sum,map_sum,MvPolynomial.coeff_sum]
 simp_rw [dilation_mono,MvPolynomial.coeff_monomial]
 rw[Finset.sum_ite_eq']
 split
 · rfl
 next h=>rw[notMem_support_iff.mp h,mul_zero]

end Aster71.Contact
end
end

/- AsterRowChange71 -/
section
/-! Successive differences convert ordinary jet coordinates to a triangular basis over the coefficient ring. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable{A B:Polynomial k}

def delta(β:k):Form k →ₐ[Polynomial k] Form k:=
 aeval ![xx 0+cc (Polynomial.C β),xx 0-xx 1,cc 2*(xx 2-xx 1),cc 6*(xx 2-xx 3)]

def recover(β:k)(A B:Polynomial k):Form k →ₐ[Polynomial k] Form k:=
 let T:=xx 0-cc (Polynomial.C β)
 aeval ![T,T-xx 1,T-xx 1+cc A*xx 2,T-xx 1+cc A*xx 2-cc B*xx 3]

theorem var_down(i:Coord)(h:i.val≤w):(xx i:Form k)∈box k 1 w w:=
 box_mono le_rfl h h (var_box i)

theorem delta_stable(β:k):Stable (delta β):=by
 intro i
 rw[delta,aeval_X]
 fin_cases i
 · exact Submodule.add_mem _ (var_box 0) (const_box _)
 · exact Submodule.sub_mem _ (var_down 0 (by decide)) (var_box 1)
 · exact coeff_box 2 (Submodule.sub_mem _ (var_box 2) (var_down 1 (by decide)))
 exact coeff_box 6 (Submodule.sub_mem _ (var_down 2 (by decide)) (var_box 3))

theorem recover_stable(β:k)(A B:Polynomial k):Stable (recover β A B):=by
 have ht (w:ℕ):xx 0-cc (Polynomial.C β)∈box k 1 w w:=
  Submodule.sub_mem _ (var_down 0 (Nat.zero_le _)) (const_box _)
 have h₁ (w:ℕ) (h:1≤w):xx 0-cc (Polynomial.C β)-xx 1∈box k 1 w w:=
  Submodule.sub_mem _ (ht w) (var_down 1 h)
 have h₂ (w:ℕ) (h:2≤w):
   xx 0-cc (Polynomial.C β)-xx 1+cc A*xx 2∈box k 1 w w:=
  Submodule.add_mem _ (h₁ w (by omega)) (coeff_box _ (var_down 2 h))
 intro i
 unfold recover
 rw[aeval_X]
 fin_cases i
 · exact ht 0
 · exact h₁ 1 le_rfl
 · exact h₂ 2 le_rfl
 exact Submodule.sub_mem _ (h₂ 3 (by decide)) (coeff_box _ (var_box 3))

end Aster71.Contact
end
end

/- AsterPerturb71 -/
section
/-! The diagonal perturbation is obtained by shifting the locator jets. Clearing the factorials gives integral identities. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable{M N:Type} [CommRing M][CommRing N]{T B C₀:M}{v₁ v₂:Coord→M}

def defect(T B:M)(v:Coord→M):M:=
 6*(v 0-B-T*v 1)+3*T^2*v 2-T^3*v 3

def moves(T B:M)(v:Coord→M):=T^4∣defect T B v

def tick(v:Coord→M):Coord→M:= ![0,v 0,2*v 1,3*v 2]

theorem moves.add(h₁:moves T B v₁)(h₂:moves T C₀ v₂):
  moves T (B+C₀) (v₁+v₂):=by
 have he:defect T (B+C₀) (v₁+v₂)=defect T B v₁+defect T C₀ v₂:=by
  simp only[defect,Pi.add_apply]
  ring
 rw[moves,he]
 exact dvd_add h₁ h₂

theorem moves.scale(h₁:moves T B v₁)(a:M):
  moves T (a*B) (fun i=>a*v₁ i):=by
 have he:defect T (a*B) (fun i=>a*v₁ i)=a*defect T B v₁:=by
  unfold defect;ring
 rw[moves,he]
 exact dvd_mul_of_dvd_right h₁ a

theorem moves.map(h₁:moves T B v₁)(φ:M →+* N):
  moves (φ T) (φ B) (fun i=>φ (v₁ i)):=by
 simpa only[moves,defect,map_mul,map_pow,map_sub,map_add,map_ofNat] using
  (map_dvd φ (show T^4∣defect T B v₁ from h₁))

theorem moves.shift(h:moves T 0 v₁):moves T 0 (tick v₁):=by
 have he:defect T 0 (tick v₁)= -T*defect T 0 v₁-T^4*v₁ 3:=by
  simp only[defect,tick,Matrix.cons_val]
  ring
 rw[moves,he]
 exact dvd_sub (dvd_mul_of_dvd_right h _) (dvd_mul_right ..)

def state(P:Polynomial k):Coord→ Polynomial k:=
 ![P,Polynomial.derivative P,Polynomial.derivative (Polynomial.derivative P),
   Polynomial.derivative (Polynomial.derivative (Polynomial.derivative P))]

theorem state_add(P Q:Polynomial k):state (P+Q)=state P+state Q:=by
 ext i:1
 fin_cases i<;>simp[state]

theorem state_mul(P:Polynomial k):state (P*Polynomial.X) =
  (fun i=>Polynomial.X*state P i)+tick (state P):=by
 ext i:1
 fin_cases i<;>simp[state,tick,Polynomial.derivative_mul]<;>ring

theorem state_moves(α:k)(P:Polynomial k):
  moves (localX α) (Polynomial.C (P.eval α)) (state P):=by
 induction P using Polynomial.induction_on with
 | C x=>simp[moves,defect,state]
 | add P Q hp hq=>
  rw[Polynomial.eval_add,state_add,map_add]
  exact hp.add hq
 | monomial n x hp=>
  generalize he:Polynomial.C x*Polynomial.X^n=P at hp
  rw[pow_succ,←mul_assoc,he,Polynomial.eval_mul,Polynomial.eval_X,state_mul]
  have h:defect (localX α) (Polynomial.C (P.eval α*α)) ((fun i=>Polynomial.X*state P i)+tick (state P)) =
    Polynomial.C α*defect (localX α) (Polynomial.C (P.eval α)) (state P)-localX α^4*state P 3:=by
   simp only[defect,tick,Matrix.cons_val,Pi.add_apply,localX,map_mul]
   ring
  rw[moves,h]
  exact dvd_sub (dvd_mul_of_dvd_right hp _) (dvd_mul_right ..)

end Aster71.Contact
end
end

/- AsterFollow71 -/
section
/-! Every trajectory satisfying the fourth-order identity factors through the local substitution. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable{M:Type} [CommRing M]{T B:M}{v₁:Coord→M}

theorem moves.output(h:moves T B v₁)(hu:IsUnit (6:M)):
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

theorem six_unit[CharP k 2130706433](φ:Polynomial k →+* M):IsUnit (6:M):=by
 have hh:(6:k)≠0:=by
  simpa using (CharP.cast_eq_zero_iff k 2130706433 6).not.mpr (by decide)
 simpa only[map_ofNat] using (isUnit_iff_ne_zero.mpr hh).map (φ.comp Polynomial.C)

theorem moves.follow[CharP k 2130706433](φ:Polynomial k →+* M)
  (h:moves (φ (localX α)) (φ (Polynomial.C β)) v₁):
  ∃y:Coord→M,∀F:Form k,eval₂Hom φ v₁ F=eval₂Hom φ y (tube α β F):=by
 obtain⟨y,h₁,h₂,h₃,h₄⟩:=h.output (six_unit φ)
 refine⟨y,fun F=> ?_⟩
 induction F using MvPolynomial.induction_on with
 | C p=>rw[tube_C,eval₂Hom_C,eval₂Hom_C]
 | add P Q hp hq=>rw[map_add,map_add,map_add,hp,hq]
 | mul_X P i ih=>
  rw[map_mul,map_mul,map_mul,ih,tube_X,eval₂Hom_X']
  congr 1
  fin_cases i<;>simp[lead,lineX,eval₂Hom_C,eval₂Hom_X',h₁,h₂,h₃,h₄]

theorem moves.passes[CharP k 2130706433](φ:Polynomial k →+* M)
  (h:moves (φ (localX α)) (φ (Polynomial.C β)) v₁)
  (he:lineX α^m∣tube α β F):
  φ (localX α)^m∣eval₂Hom φ v₁ F:=by
 obtain⟨y,hy⟩:=h.follow φ
 rw[hy]
 simpa only[lineX,map_pow,eval₂Hom_C] using map_dvd (eval₂Hom φ y) he

end Aster71.Contact
end
end

/- AsterRowInverse71 -/
section
/-! The change of basis is invertible whenever 6 is invertible. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

structure Scales(k:Type) [Field k] where
 A:Polynomial k
 B:Polynomial k
 left:2*A=1
 right:6*B=1

theorem scales_exist(k:Type)[Field k][CharP k 2130706433]:Nonempty (Scales k):=by
 obtain⟨B,hB⟩:=(six_unit (RingHom.id (Polynomial k))).exists_right_inv
 refine⟨⟨3*B,B,?_,hB⟩⟩
 linear_combination hB

variable(s₀:Scales k)

theorem Scales.two:2*cc s₀.A=1:=by
 simpa only[map_mul,map_one,map_ofNat] using congrArg cc s₀.left
theorem Scales.six:6*cc s₀.B=1:=by
 simpa only[map_mul,map_one,map_ofNat] using congrArg cc s₀.right

theorem delta_recover(β:k)(F:Form k):
  delta β (recover β s₀.A s₀.B F)=F:=by
 have he:(delta β).comp (recover β s₀.A s₀.B)=AlgHom.id _ _:=by
  ext i:1
  fin_cases i<;>simp[delta,recover,map_ofNat]
  all_goals first | ring1 | linear_combination (xx 2-xx 1)*s₀.two | linear_combination (xx 2-xx 1)*s₀.two-(xx 2-xx 3)*s₀.six
 exact DFunLike.congr_fun he F

theorem recover_delta(β:k)(F:Form k):
  recover β s₀.A s₀.B (delta β F)=F:=by
 have he:(recover β s₀.A s₀.B).comp (delta β)=AlgHom.id _ _:=by
  ext i:1
  fin_cases i<;>simp[delta,recover,map_ofNat]
  all_goals first | linear_combination xx 2*s₀.two | linear_combination xx 3*s₀.six
 exact DFunLike.congr_fun he F

end Aster71.Contact
end
end

/- AsterShear71 -/
section
/-! Output shearing turns contact of a scaled input into coefficientwise divisibility. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

def shear(α:k):Form k →ₐ[Polynomial k] Form k:=
 aeval ![xx 0-lineX α*xx 1,xx 1-lineX α*xx 2,xx 2-lineX α*xx 3,xx 3]

theorem carries(f:Form k →ₐ[Polynomial k] Form k)(h:lineX α^m∣F):
  lineX α^m∣f F:=by
 obtain⟨G,rfl⟩:=h
 refine⟨f G,?_⟩
 rw[map_mul,map_pow,lineX,algHom_C,algebraMap_eq]

theorem shear_dilation(α β:k)(F:Form k):
  shear α (tube α β (dilation α 0 F))=dilation α 1 (delta β F):=by
 have he:(shear α).comp ((tube α β).comp (dilation α 0)) =
   (dilation α 1).comp (delta β):=by
  ext i:1
  fin_cases i<;>simp[shear,dilation,tube,delta,lead,lineX,map_ofNat]<;>ring
 exact DFunLike.congr_fun he F

theorem scaled_dvd(h:lineX α^m∣tube α β (dilation α 0 F)):
  lineX α^m∣dilation α 1 (delta β F):=by
 rw[←shear_dilation]
 exact carries _ h

theorem line_coeff:lineX α^m∣F↔ ∀x,localX α^m∣F.coeff x:=by
 rw[lineX,←map_pow,C_dvd_iff_dvd_coeff]

theorem scaled_coeff(h:lineX α^m∣dilation α 1 F)(x:Shape):
  localX α^(m-x.degree-ord x)∣F.coeff x:=by
 have hh:=line_coeff.mp h x
 rw[dilation_coeff,one_mul] at hh
 by_cases h₁:m≤ord x+x.degree
 · rw[show m-x.degree-ord x=0 by omega,pow_zero]
   exact one_dvd _
 have he:m=(ord x+x.degree)+(m-x.degree-ord x):=by omega
 rw[he,pow_add] at hh
 exact(mul_dvd_mul_iff_left (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero α))).mp hh

end Aster71.Contact
end
end

/- AsterScaleClear71 -/
section
/-! Clear the negative index powers in a general input. The resulting scaled input remains inside both caps. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

theorem clear_index(α:k)(hF:F∈box k a w w):
  ∃G∈box k a w w,dilation α 0 G=lineX α^w*F:=by
 let g (x:Shape):=localX α^(w-ord x)*F.coeff x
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
 rw[dilation_coeff,zero_mul,add_zero,lineX,←map_pow,MvPolynomial.coeff_C_mul]
 by_cases hx:x∈F.support
 · have hi:=(entry.mp (mem_box.mp hF x hx)).2.1
   rw[he];dsimp only[g];rw[←mul_assoc,←pow_add,Nat.add_sub_of_le hi]
 rw[hz _ hx,notMem_support_iff.mp hx,mul_zero,mul_zero]

theorem drop_scaled(hF:F∈box k a w w)(h:lineX α^(m+w)∣dilation α 1 F):
  lineX α^(m-a)∣F:=by
 rw[line_coeff]
 intro x
 by_cases hx:x∈F.support
 · obtain⟨hd,hi,_⟩:=entry.mp (mem_box.mp hF x hx)
   exact(pow_dvd_pow _ (by omega)).trans (scaled_coeff h x)
 rw[notMem_support_iff.mp hx]
 exact dvd_zero _

theorem cancel_line(h:lineX α^m∣lineX α^w*F):lineX α^(m-w)∣F:=by
 by_cases hw:w≤ m
 · have hh:lineX α^w*lineX α^(m-w)∣lineX α^w*F:=by
    rw[←pow_add,Nat.add_sub_of_le hw]
    exact h
   exact(mul_dvd_mul_iff_left (pow_ne_zero _ (lineX_ne _))).mp hh
 rw[Nat.sub_eq_zero_of_le (le_of_not_ge hw),pow_zero]
 exact one_dvd _

end Aster71.Contact
end
end

/- AsterContactCeiling71 -/
section
/-! No primitive polynomial can have local contact exceeding the sum of its two jet caps. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

theorem line_prime(α:k):Prime (lineX α):=
 (MvPolynomial.prime_C_iff Coord).mpr (Polynomial.prime_X_sub_C _)

theorem misses_line(hH:Atom R H)(α:k):¬lineX α∣H:=by
 intro he
 have hh:=((line_prime α).associated_of_dvd hH.prime he).symm.dvd
 have hd:=degree_factor (lineX_ne _) hh
 rw[lineX,totalDegree_C] at hd
 exact hH.degree_pos.not_ge hd

variable[CharP k 2130706433]

theorem contact_clear(hF:F∈box k a w w)(hf:lineX α^m∣tube α β F):
  lineX α^(m-a-w)∣F:=by
 obtain⟨s₀⟩:=scales_exist k
 obtain⟨G,hG,he⟩:=clear_index α hF
 have hh:lineX α^(m+w)∣tube α β (dilation α 0 G):=by
  rw[he,map_mul,map_pow,lineX,tube_C,add_comm,pow_add]
  exact mul_dvd_mul dvd_rfl hf
 have hd:=drop_scaled ((delta_stable β).in_box hG) (scaled_dvd hh)
 have hx:=carries (recover β s₀.A s₀.B) hd
 rw[recover_delta] at hx
 have hg:=carries (dilation α 0) hx
 rw[he] at hg
 exact cancel_line hg

theorem contact_bound(hH:Atom R H)(hh:lineX α^m∣tube α β H):
  m≤H.totalDegree+Raw.index H:=by
 have hb:=contact_clear (full_box.mpr ⟨le_rfl,le_rfl⟩) hh
 by_contra hn
 exact misses_line hH α ((dvd_pow_self _ (by omega)).trans hb)

end Aster71.Contact
end
end

/- AsterInputPair71 -/
section
/-! At large precision a short coefficient vector and a second scaled vector give independent columns. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

def rest(m:ℕ)(x:Shape):=m-x.degree-ord x

theorem series_box{g:Shape→ℕ}(hf:F∈seriesSpace k (entries a w w) g):
  F∈box k a w w:=
 mem_box.mpr fun x hx=>(series_mem.mp hf x hx).1

theorem series_zero{g:Shape→ℕ}(hf:F∈seriesSpace k (entries a w w) g)
  (hh:∀x∈F.support,localX α^(g x)∣F.coeff x):F=0:=by
 by_contra hn
 obtain⟨x,hx⟩:=support_nonempty.mpr hn
 have hd:=Polynomial.natDegree_le_of_dvd (hh x hx) (mem_support_iff.mp hx)
 rw[Polynomial.natDegree_pow,localX,Polynomial.natDegree_X_sub_C,mul_one] at hd
 exact(series_mem.mp hf x hx).2.not_ge hd

def normalized(α β:k)(s₀:Scales k):Form k →ₐ[Polynomial k] Form k:=
 (dilation α 0).comp (recover β s₀.A s₀.B)

theorem normal_box(α β:k)(s₀:Scales k)(hF:F∈box k a w w):
  normalized α β s₀ F∈box k a w w:=
 (dilation_stable α 0).in_box ((recover_stable β s₀.A s₀.B).in_box hF)

theorem normal_dvd(α β:k)(s₀:Scales k)(F:Form k)(x:Shape):
  localX α^(ord x)∣(normalized α β s₀ F).coeff x:=by
 rw[normalized,AlgHom.comp_apply,dilation_coeff,zero_mul,add_zero]
 exact dvd_mul_right ..

variable[CharP k 2130706433]

theorem pair_unique(s₀:Scales k)(hm:a+2*w≤ m)
  (hf:F∈seriesSpace k (entries a w w) ord)
  (hg:G∈seriesSpace k (entries a w w) (rest m))
  (hh:lineX α^m∣tube α β (F+normalized α β s₀ G)):F=0∧G=0:=by
 have hb:=contact_clear (Submodule.add_mem _ (series_box hf)
  (normal_box α β s₀ (series_box hg))) hh
 have he:F=0:=by
  refine series_zero (α:=α) hf fun x hx=> ?_
  have hw:=(entry.mp (series_mem.mp hf _ hx).1).2.1
  have hd:localX α^(ord x)∣(F+normalized α β s₀ G).coeff x:=
   (pow_dvd_pow _ (by omega)).trans (line_coeff.mp hb x)
  rw[AddMonoidAlgebra.coeff_add,Finsupp.add_apply] at hd
  exact(dvd_add_left (normal_dvd _ _ _ _ _)).mp hd
 rw[he,zero_add,normalized,AlgHom.comp_apply] at hh
 have hx:=scaled_dvd hh
 rw[delta_recover] at hx
 exact⟨he,series_zero hg (fun x _=>scaled_coeff hx x)⟩

end Aster71.Contact
end
end

/- AsterHighPrecision71 -/
section
/-! An injective linear map at high precision gives the required lower bound with one unit of loss per ordinary jet degree. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

abbrev Paired(k:Type) [Field k] (a w m:ℕ):=
 seriesSpace k (entries a w w) ord×seriesSpace k (entries a w w) (rest m)

def register(α β:k)(s₀:Scales k)(a w m:ℕ):
  Paired k a w m →ₗ[k] Form k where
 toFun v:=v.1.val+normalized α β s₀ v.2.val
 map_add' x y:=by
  simp only[Prod.fst_add,Prod.snd_add,Submodule.coe_add,map_add,add_add_add_comm]
 map_smul' c x:=by
  simp only[Prod.smul_fst,Prod.smul_snd,Submodule.coe_smul_of_tower,inner_smul,
   map_mul,algHom_C,algebraMap_eq,RingHom.id_apply,mul_add]

theorem register_apply(α β:k)(s₀:Scales k)(v:Paired k a w m):
  register α β s₀ a w m v=v.1.val+normalized α β s₀ v.2.val:=rfl

theorem paired_dim(k:Type)[Field k](hm:a+2*w≤ m):
  finrank k (Paired k a w m)=columns a w w 1 m:=by
 letI:Module.Free k (seriesSpace k (entries a w w) ord):=Module.Free.of_divisionRing k (seriesSpace k (entries a w w) ord)
 letI:Module.Free k (seriesSpace k (entries a w w) (rest m)):=Module.Free.of_divisionRing k (seriesSpace k (entries a w w) (rest m))
 unfold Paired
 rw[Module.finrank_prod,series_dim,series_dim,←sum_add_distrib,columns]
 refine sum_congr rfl fun x hx=> ?_
 obtain⟨hd,hi,_⟩:=entry.mp hx
 rw[rest,one_mul]
 omega

theorem high_lower[CharP k 2130706433](α β:k)(hm:a+2*w≤ m):
  columns a w w 1 m≤finrank k (rangeAt α β a w w m):=by
 obtain⟨s₀⟩:=scales_exist k
 let f:=(channel α β m).comp (register α β s₀ a w m)
 have hf:Function.Injective f:=by
  apply(injective_iff_map_eq_zero _).mpr
  intro v h
  have h₁:register α β s₀ a w m v∈LinearMap.ker (channel α β m):=
   LinearMap.mem_ker.mpr h
  obtain⟨he,hg⟩:=pair_unique s₀ hm v.1.property v.2.property (channel_ker.mp h₁)
  exact Prod.ext (Subtype.ext he) (Subtype.ext hg)
 have hs:LinearMap.range f≤rangeAt α β a w w m:=by
  rintro _ ⟨v,rfl⟩
  exact⟨register α β s₀ a w m v,Submodule.add_mem _ (series_box v.1.property)
   (normal_box _ _ _ (series_box v.2.property)),rfl⟩
 have h:=Submodule.finrank_mono hs
 rw[LinearMap.finrank_range_of_inj hf,paired_dim k hm] at h
 exact h

end Aster71.Contact
end
end

/- AsterHighColumns71 -/
section
/-! A numerical first moment certificate at high precision makes the selected columns a basis. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

def Balanced(a w n:ℕ):=
 a+2*w≤n∧cost a w w n≤columns a w w 1 n

def columnList(α:k)(a w m:ℕ)(j: ↥(shifted a w w m)):=
 col α m j.val.1 j.val.2

theorem project_smaller(hm:m≤n)(h:project α n F=project α n G):
  project α m F=project α m G:=by
 rw[←sub_eq_zero,←map_sub,project_zero] at h ⊢
 exact(pow_dvd_pow _ hm).trans h

theorem loss_inc(hm:m≤n)(w:ℕ)(x:Shape):loss w w m x≤loss w w n x:=
 Nat.sub_le_sub_right hm _

variable[CharP k 2130706433]

theorem Balanced.full(h:Balanced a w n)(α β:k):
  rangeAt α β a w w n=selected α a w w n:=
 Submodule.eq_of_le_of_finrank_le (upper ..)
  ((selected_bound ..).trans (h.2.trans (high_lower α β h.1)))

theorem Balanced.free(h:Balanced a w n)(α:k):
  LinearIndependent k (columnList α a w n):=by
 apply linearIndependent_iff_card_le_finrank_span.mpr
 change Fintype.card ↥(shifted a w w n)≤finrank k (selected α a w w n)
 rw[Fintype.card_coe,card_shifted,←h.full α α]
 exact h.2.trans (high_lower α α h.1)

theorem Balanced.smaller(h:Balanced a w n)(hm:m≤n)(α β:k):
  rangeAt α β a w w m=selected α a w w m:=by
 apply le_antisymm (upper ..)
 apply Submodule.span_le.mpr
 rintro _ ⟨j,rfl⟩
 obtain⟨hx,hi⟩:=mem_sigma.mp j.property
 have hc:=col_mem hx ((mem_range.mp hi).trans_le (loss_inc hm _ _)) α
 rw[←h.full α β] at hc
 obtain⟨F,hF,he⟩:=hc
 exact⟨F,hF,project_smaller hm he⟩

end Aster71.Contact
end
end

/- AsterCarryColumns71 -/
section
/-! Lift a relation at small precision by multiplying every term by the identical local power. -/
set_option maxHeartbeats 350000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

def liftColumn(a w:ℕ)(hm:m≤n)(j: ↥(shifted a w w m)):
  ↥(shifted a w w n):=
 ⟨⟨j.val.1,n-m+j.val.2⟩,by
  obtain⟨hx,hi⟩:=mem_sigma.mp j.property
  refine mem_sigma.mpr ⟨hx,mem_range.mpr ?_⟩
  have hh:=mem_range.mp hi
  change n-m+j.val.2<loss w w n j.val.1
  unfold loss Tickets.fee at hh ⊢
  omega⟩

theorem column_inj(a w:ℕ)(hm:m≤n):
  Function.Injective (liftColumn a w hm):=by
 rintro ⟨⟨x,i⟩,hi⟩ ⟨⟨y,j⟩,hj⟩ he
 have hx:x=y:=congrArg (fun j=>j.val.1) he
 have hy:n-m+i=n-m+j:=congrArg (fun j=>j.val.2) he
 subst y
 obtain rfl:=Nat.add_left_cancel hy
 rfl

def colForm(α:k)(x:Shape)(i:ℕ):=
 (unitJet α).raw i (x 0) (x 1) (x 2) (x 3)

theorem colForm_add(α:k)(x:Shape)(i j:ℕ):
  colForm α x (i+j)=lineX α^i*colForm α x j:=by
 simp only[colForm,unitJet,Jet.raw,pow_add,mul_assoc]

theorem project_rows{ι:Type} [Fintype ι](α:k)(n:ℕ)(c:ι→k)(u:ι→Form k):
  (∑i,c i•project α n (u i))=0↔lineX α^n∣ ∑i,c i•u i:=by
 rw[←project_zero,map_sum]
 simp only[map_smul]

theorem carry_eq(α:k)(hm:m≤n)(j: ↥(shifted a w w m)):
  columnList α a w n (liftColumn a w hm j) =
   project α n (lineX α^(n-m)*colForm α j.val.1 j.val.2):=by
 rw[←colForm_add]
 rfl

theorem lift_relation(hm:m≤n)(c: ↥(shifted a w w m)→k)
  (hc: ∑j,c j•columnList α a w m j=0):
  ∑j,c j•columnList α a w n (liftColumn a w hm j)=0:=by
 let u (j: ↥(shifted a w w m)):=colForm α j.val.1 j.val.2
 have h₀:=(project_rows α m c u).mp hc
 simp_rw [carry_eq]
 apply(project_rows α n c (fun j=>lineX α^(n-m)*u j)).mpr
 simp_rw [←mul_smul_comm,←mul_sum]
 have hh:=mul_dvd_mul (dvd_rfl (a:=lineX α^(n-m))) h₀
 rw[←pow_add,Nat.sub_add_cancel hm] at hh
 exact hh

end Aster71.Contact
end
end

/- AsterBalancedRank71 -/
section
/-! Exact local rank at every precision below the balancing certificate. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable[CharP k 2130706433]

theorem Balanced.independent(h:Balanced a w n)(hm:m≤n)(α:k):
  LinearIndependent k (columnList α a w m):=by
 rw[Fintype.linearIndependent_iff]
 intro c hc
 exact Fintype.linearIndependent_iff.mp
  ((h.free α).comp _ (column_inj a w hm)) c (lift_relation hm c hc)

theorem Balanced.rank(h:Balanced a w n)(hm:m≤n)(α β:k):
  finrank k (rangeAt α β a w w m)=cost a w w m:=by
 rw[h.smaller hm]
 have he:=finrank_span_eq_card (h.independent hm α)
 rw[Fintype.card_coe,card_shifted] at he
 exact he

end Aster71.Contact
end
end

/- AsterPrecision71 -/
section
/-! Exact local contact orders of a primitive equation and cancellation in products. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

structure Precision(α β:k) (H:Form k) (j:ℕ):Prop where
 divides:lineX α^j∣tube α β H
 next:¬lineX α^(j+1)∣tube α β H

theorem precision_exists[CharP k 2130706433](hH:Atom R H)(α β:k):
  ∃j,Precision α β H j:=by
 have h:∃j:ℕ,¬lineX α^(j+1)∣tube α β H:=
  ⟨H.totalDegree+Raw.index H,fun hh=>(Nat.lt_succ_self _).not_ge (contact_bound hH hh)⟩
 refine⟨Nat.find h,?_,Nat.find_spec h⟩
 generalize he:Nat.find h=j
 cases j with
 | zero=>rw[pow_zero];exact one_dvd _
 | succ j=>
  by_contra hn
  have ht:=Nat.find_min' h hn
  omega

theorem Precision.cancel(h:Precision α β H j):
  lineX α^m∣tube α β (H*G)↔lineX α^(m-j)∣tube α β G:=by
 rw[map_mul]
 constructor
 · intro hx
   obtain⟨Q,hQ⟩:=h.divides
   have hn:¬lineX α∣Q:=by
    intro hv
    exact h.next (by rw[hQ,pow_succ];exact mul_dvd_mul dvd_rfl hv)
   rw[hQ,mul_assoc] at hx
   exact(line_prime α).pow_dvd_of_dvd_mul_left _ hn (cancel_line hx)
 intro hx
 have hh:m≤j+(m-j):=by omega
 exact(pow_dvd_pow _ hh).trans (by rw[pow_add];exact mul_dvd_mul h.divides hx)

theorem Precision.cancel_power(h:Precision α β H j)(e:ℕ):
  lineX α^m∣tube α β (H^e*G)↔lineX α^(m-e*j)∣tube α β G:=by
 induction e generalizing m with
 | zero=>rw[pow_zero,one_mul,zero_mul,Nat.sub_zero]
 | succ e ih=>
  rw[pow_succ',mul_assoc,h.cancel,ih,Nat.succ_mul,add_comm (e*j),Nat.sub_sub]

end Aster71.Contact
end
end

/- AsterQuotientRank71 -/
section
/-! Elementary dimension identities for local subquotients, allowing an infinite-dimensional polynomial domain. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable{M N L:Type} [AddCommGroup M][Module k M]
 [AddCommGroup N][Module k N][AddCommGroup L][Module k L]

theorem same_rank(V:Submodule k M)(f:M →ₗ[k] N)(g:M →ₗ[k] L)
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

theorem cut_by{V W:Submodule k M} [Module.Finite k V](h:W≤V):
  finrank k (V.map W.mkQ)+finrank k W=finrank k V:=by
 have ht:=(W.mkQ.domRestrict V).finrank_range_add_finrank_ker
 rw[LinearMap.range_domRestrict,LinearMap.ker_domRestrict,Submodule.ker_mkQ,
  ←Submodule.finrank_map_subtype_eq,Submodule.map_comap_eq,Submodule.range_subtype,
  inf_eq_right.mpr h] at ht
 exact ht

theorem cut_domain(V:Submodule k M)(f:M →ₗ[k] N)(W:Submodule k N)
  [Module.Finite k (V.map f)](h:W≤V.map f):
  finrank k (V.map (W.mkQ.comp f))+finrank k W=finrank k (V.map f):=by
 rw[Submodule.map_comp]
 exact cut_by h

end Aster71.Contact
end
end

/- AsterLocalQuotient71 -/
section
/-! Factor the local contact test by all multiples of the fixed equation with the residual jet caps. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

def shadow(H:Form k)(α β:k)(a w m:ℕ):Submodule k (Image α m):=
 (box k a w w).map ((channel α β m).comp (LinearMap.mulLeft k H))

def modTest(H:Form k)(α β:k)(a w m:ℕ):=
 (shadow H α β a w m).mkQ.comp (channel α β m)

theorem shadow_le(hb:H∈box k b u u)(ha:b≤a)(hw:u≤w):
  shadow H α β (a-b) (w-u) m≤rangeAt α β a w w m:=by
 rintro _ ⟨F,hF,rfl⟩
 refine⟨H*F,?_,rfl⟩
 have hg:=mul_box hb hF
 rwa[Nat.add_sub_of_le ha,Nat.add_sub_of_le hw] at hg

theorem channel_zero:channel α β m F=0↔lineX α^m∣tube α β F:=by
 rw[←channel_ker,LinearMap.mem_ker]

theorem modTest_zero:modTest H α β a w m F=0↔
  ∃G∈box k a w w,lineX α^m∣tube α β (F-H*G):=by
 rw[modTest,LinearMap.comp_apply,←LinearMap.mem_ker,Submodule.ker_mkQ]
 constructor
 · rintro ⟨G,hG,he⟩
   refine⟨G,hG,?_⟩
   rw[←channel_zero,map_sub,sub_eq_zero]
   exact he.symm
 rintro ⟨G,hG,he⟩
 rw[←channel_zero,map_sub,sub_eq_zero] at he
 exact⟨G,hG,he.symm⟩

theorem shadow_dim(hp:Precision α β H j)(a w m:ℕ):
  finrank k (shadow H α β a w m)=finrank k (rangeAt α β a w w (m-j)):=by
 apply same_rank
 intro F
 change channel α β m (H*F)=0↔channel α β (m-j) F=0
 rw[channel_zero,channel_zero,hp.cancel]

theorem modTest_bound[CharP k 2130706433](hb:H∈box k b u u)(ha:b≤a)
  (hw:u≤w)(hp:Precision α β H j)(hB:Balanced (a-b) (w-u) n)(hm:m-j≤n)
  (P:Submodule k (Form k))(hP:P≤box k a w w):
  finrank k (P.map (modTest H α β (a-b) (w-u) m))+cost (a-b) (w-u) (w-u) (m-j)
   ≤ cost a w w m:=by
 let f:=channel α β m
 let V:=shadow H α β (a-b) (w-u) m
 have hl:V≤(box k a w w).map f:=shadow_le hb ha hw
 have h₁:Module.Finite k ((box k a w w).map f):=finite_rangeAt
 have hg:=cut_domain _ f _ hl
 rw[show finrank k V=cost (a-b) (w-u) (w-u) (m-j) from
  (shadow_dim hp _ _ m).trans (hB.rank hm α β)] at hg
 have h₂:Module.Finite k ((box k a w w).map (V.mkQ.comp f)):=by
  rw[Submodule.map_comp]
  infer_instance
 change finrank k (P.map (V.mkQ.comp f))+_≤_
 refine(Nat.add_le_add_right (Submodule.finrank_mono (Submodule.map_mono hP)) _).trans ?_
 exact hg.le.trans (upper_dim ..)

end Aster71.Contact
end
end

/- AsterBannerSplit71 -/
section
/-! Take the residue and quotient of each scalar coefficient without changing either jet cap. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable{F G H R:Form k}{P Q S:Labels k}{D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)

open MvPolynomial
def repaint(f:Polynomial k→ Polynomial k)(F:Form k):=
 ∑x∈F.support,monomial x (f (F.coeff x))

theorem repaint_coeff(f:Polynomial k→ Polynomial k)(hf:f 0=0)(F:Form k)(x:Shape):
  (repaint f F).coeff x=f (F.coeff x):=by
 rw[repaint,coeff_sum]
 by_cases hx:x∈F.support
 · simp[coeff_monomial,hx]
 rw[notMem_support_iff.mp hx,hf]
 refine sum_eq_zero fun y hy=> ?_
 rw[coeff_monomial,ite_eq_right (by intro h;subst y;contradiction)]

theorem repaint_box(f:Polynomial k→ Polynomial k)(hf:f 0=0)
  (hF:F∈box k a w w):repaint f F∈box k a w w:=by
 refine mem_box.mpr fun x hx=>mem_box.mp hF x ?_
 by_contra he
 exact mem_support_iff.mp hx (by rw[repaint_coeff f hf,notMem_support_iff.mp he,hf])

theorem divide_form(hD:0<D.natDegree)(hF:F∈box k a w w):
  ∃G∈physical k a w w 0 D.natDegree,∃R∈box k a w w,F=G+cc D*R:=by
 have hd:(0:Polynomial k)%D=0:=by simp
 have hq:(0:Polynomial k)/D=0:=by simp
 refine⟨repaint (· % D) F,(thin_column hD).mpr ⟨repaint_box _ hd hF,fun x=> ?_⟩,
  repaint (· / D) F,repaint_box _ hq hF,?_⟩
 · rw[repaint_coeff _ hd]
   exact Polynomial.natDegree_mod_lt _ hD.ne'
 ext x:1
 rw[AddMonoidAlgebra.coeff_add,Finsupp.add_apply,MvPolynomial.coeff_C_mul,repaint_coeff _ hd,repaint_coeff _ hq]
 exact(EuclideanDomain.mod_add_div _ _).symm

end Aster71.Banner
end
end

/- AsterBannerDivide71 -/
section
/-! Split every allowed label polynomial into a low residue and a multiple with the same caps. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable{F G H R:Form k}{P Q S:Labels k}{D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)

theorem collect_low{R:Type} [CommRing R][Algebra k R]{V:Submodule k R}
  (v:Fin (l+1)→V)(hi:i<l+1):
  (collect l V v).coeff i=(v ⟨i,hi⟩).val:=
 Polynomial.ofFn_coeff_eq_val_of_lt _ hi

theorem collect_high{R:Type} [CommRing R][Algebra k R]{V:Submodule k R}
  (v:Fin (l+1)→V)(hi:l+1≤ i):
  (collect l V v).coeff i=0:=Polynomial.ofFn_coeff_eq_zero_of_ge _ hi

theorem divide_labels(hD:0<D.natDegree)(hP:P∈rack k l a w):
  ∃Q∈slab k l a w D.natDegree,∃S∈rack k l a w,P=Q+LC (cc D)*S:=by
 obtain⟨hd,h⟩:=in_rack.mp hP
 have hp (i:Fin (l+1)):=divide_form hD (h i.val)
 choose G hG R hR he using hp
 let v (i:Fin (l+1)):physical k a w w 0 D.natDegree:=⟨G i,hG i⟩
 let z (i:Fin (l+1)):box k a w w:=⟨R i,hR i⟩
 refine⟨collect l _ v,⟨v,rfl⟩,collect l _ z,⟨z,rfl⟩,?_⟩
 apply Polynomial.ext
 intro i
 rw[Polynomial.coeff_add,Polynomial.coeff_C_mul]
 rcases lt_or_ge i (l+1) with hi|hi
 · rw[collect_low v hi,collect_low z hi]
   exact he ⟨i,hi⟩
 rw[collect_high v hi,collect_high z hi,mul_zero,add_zero]
 exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

theorem rack_product(hF:F∈box k b u u)(hP:P∈rack k l a w):
  LC F*P∈rack k l (b+a) (u+w):=by
 obtain⟨hd,h⟩:=in_rack.mp hP
 refine in_rack.mpr ⟨(Polynomial.natDegree_C_mul_le ..).trans hd,fun i=> ?_⟩
 rw[Polynomial.coeff_C_mul]
 exact mul_box hF (h i)

theorem rack_const(D:Polynomial k)(hP:P∈rack k l a w):
  LC (cc D)*P∈rack k l a w:=by
 have hc:cc D∈box k 0 0 0:=by
  rw[full_box,Raw.index]
  simp
 simpa only[zero_add] using rack_product hc hP

end Aster71.Banner
end
end

/- AsterBannerLines71 -/
section
/-! The homogeneous fractional-linear transformation preserves each rack. -/
set_option maxHeartbeats 150000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable{F G H R:Form k}{P Q S:Labels k}{D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)

variable{A B:Polynomial k}

def line(A B:Polynomial k):=LC (cc A)*LV+LC (cc B)

theorem line_deg(A B:Polynomial k):(line A B).natDegree≤1:=
 Polynomial.natDegree_add_le_of_degree_le
  ((Polynomial.natDegree_C_mul_le ..).trans Polynomial.natDegree_X_le) (by simp)

theorem rack_c(hF:F∈box k a w w):LC F∈rack k 0 a w:=by
 refine in_rack.mpr ⟨by simp,fun i=> ?_⟩
 cases i with
 | zero=>rw[Polynomial.coeff_C_zero];exact hF
 | succ i=>rw[Polynomial.coeff_C_succ];exact zero_mem _

theorem rack_x(hP:P∈rack k l a w):P*LV∈rack k (l+1) a w:=by
 obtain⟨hd,hf⟩:=in_rack.mp hP
 refine in_rack.mpr ⟨(Polynomial.natDegree_mul_le).trans
  (Nat.add_le_add hd Polynomial.natDegree_X_le),fun i=> ?_⟩
 cases i with
 | zero=>rw[Polynomial.coeff_mul_X_zero];exact zero_mem _
 | succ i=>rw[Polynomial.coeff_mul_X];exact hf i

theorem rack_line(hP:P∈rack k l a w)(A B:Polynomial k):
  P*line A B∈rack k (l+1) a w:=by
 have h₁:=rack_const A (rack_x hP)
 have h₂:=rack_const B hP
 rw[line,mul_add,mul_left_comm P (LC (cc A)) LV,mul_comm P (LC (cc B))]
 have h₃:rack k l a w≤rack k (l+1) a w:=palette_mono (Nat.le_succ l) le_rfl
 exact Submodule.add_mem _ h₁ (h₃ h₂)

theorem rack_line_pow(hP:P∈rack k l a w)(A B:Polynomial k)(i:ℕ):
  P*line A B^i∈rack k (l+i) a w:=by
 induction i with
 | zero=>rwa[pow_zero,mul_one,add_zero]
 | succ i ih=>
  rw[pow_succ,←mul_assoc,←Nat.add_assoc]
  exact rack_line ih A B

theorem polar_rack(hP:P∈rack k l a w)(A B C D:Polynomial k):
  polar l (line A B) (line C D) P∈rack k l a w:=by
 obtain⟨hd,hf⟩:=in_rack.mp hP
 rw[polar_sum hd]
 refine Submodule.sum_mem _ fun i hi=> ?_
 have hx:=rack_line_pow (rack_line_pow (rack_c (hf i)) A B i) C D (l-i)
 rwa[zero_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))] at hx

theorem polar_line(x y:Labels k)(A B:Polynomial k):
  polar 1 x y (line A B)=LC (cc A)*x+LC (cc B)*y:=by
 rw[line,map_add,polar_C_mul,polar_X,polar_C,pow_one]

end Aster71.Banner
end
end

/- AsterBannerAxis71 -/
section
/-! The inverse pole transformation and its homogeneous determinant identity. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable{F G H R:Form k}{P Q S:Labels k}{D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)

structure Axis(k:Type) [Field k] where
 base:Polynomial k
 grad:Polynomial k
 unit:Polynomial k
 anchor:k

namespace Axis
variable(A:Axis k)

def numerator:=line (-A.unit) (Polynomial.C A.anchor*A.unit)
def denominator:=line A.grad A.base
def inverseNum:=line (-A.base) (Polynomial.C A.anchor*A.unit)
def inverseDen:=line A.grad A.unit

def determinant:=A.unit*(A.base+Polynomial.C A.anchor*A.grad)

def swap(l:ℕ):Labels k →ₗ[k] Labels k:=
 (polar l A.inverseNum A.inverseDen).restrictScalars k

theorem stable(P:Labels k)(hp:P∈rack k l a w):A.swap l P∈rack k l a w:=
 polar_rack hp _ _ _ _

theorem back_num:
  polar 1 A.numerator A.denominator A.inverseNum=LC (cc A.determinant)*LV:=by
 rw[inverseNum,polar_line,numerator,denominator,line,line,determinant]
 simp only[map_mul,map_neg,map_add]
 ring

theorem back_den:
  polar 1 A.numerator A.denominator A.inverseDen=LC (cc A.determinant):=by
 rw[inverseDen,polar_line,numerator,denominator,line,line,determinant]
 simp only[map_mul,map_neg,map_add]
 ring

theorem back(hp:P.natDegree≤l):
  polar l A.numerator A.denominator (A.swap l P)=LC (cc A.determinant)^l*P:=by
 change polar l A.numerator A.denominator (polar l A.inverseNum A.inverseDen P)=_
 have hu:A.inverseNum.natDegree≤1:=line_deg ..
 have hv:A.inverseDen.natDegree≤1:=line_deg ..
 rw[polar_comp hp hu hv,A.back_num,A.back_den,polar_scaled hp]

theorem back_sub(hp:P.natDegree≤l)(Q:Labels k)(H:Form k):
  polar l A.numerator A.denominator (A.swap l P-LC H*Q) =
   LC (cc A.determinant)^l*P-LC H*polar l A.numerator A.denominator Q:=by
 rw[map_sub,A.back hp,polar_C_mul]

end Axis
end Aster71.Banner
end
end

/- AsterBannerBadge71 -/
section
/-! Coefficient orders in one label parameter over an arbitrary commutative ring. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}

variable{R:Type} [CommRing R]{P Q x y u v:Polynomial R}
local notation "CV" => Polynomial.C (R:=R)
local notation "XV" => (Polynomial.X : Polynomial R)

variable{D:R}

def Badge(D:R)(n:ℕ)(P:Polynomial R):=
 ∀i,D^(n-i)∣P.coeff i

namespace Badge

theorem zero(P:Polynomial R):Badge D 0 P:=by
 intro i
 rw[Nat.zero_sub,pow_zero]
 exact one_dvd _

theorem weaken(h:Badge D m P)(hn:n≤m):Badge D n P:=
 fun i=>(pow_dvd_pow D (Nat.sub_le_sub_right hn i)).trans (h i)

theorem one(h:D∣P.coeff 0):Badge D 1 P:=by
 intro i
 cases i with
 | zero=>rwa[Nat.sub_zero,pow_one]
 | succ i=>rw[show 1-(i+1)=0 by omega,pow_zero];exact one_dvd _

theorem mul(h:Badge D m P)(g:Badge D n Q):Badge D (m+n) (P*Q):=by
 intro i
 rw[Polynomial.coeff_mul]
 refine Finset.dvd_sum fun x hx=> ?_
 have he:=mem_antidiagonal.mp hx
 have hh:=mul_dvd_mul (h x.1) (g x.2)
 rw[←pow_add] at hh
 exact(pow_dvd_pow D (by omega)).trans hh

theorem pow(h:Badge D 1 P)(i:ℕ):Badge D i (P^i):=by
 induction i with
 | zero=>exact zero _
 | succ i ih=>rw[pow_succ];exact ih.mul h

theorem right(h:Badge D n P)(Q:Polynomial R):Badge D n (P*Q):=
 h.mul (zero Q)

theorem of_dvd(h:CV D^n∣P):Badge D n P:=by
 intro i
 rw[←map_pow,Polynomial.C_dvd_iff_dvd_coeff] at h
 exact(pow_dvd_pow D (Nat.sub_le n i)).trans (h i)

theorem sum{ι:Type}{s:Finset ι}{p:ι→ Polynomial R}
  (h:∀i∈s,Badge D n (p i)):Badge D n (∑i∈s,p i):=by
 intro j
 rw[Polynomial.finsetSum_coeff]
 exact Finset.dvd_sum fun i hi=>h i hi j

end Badge
end Aster71.Banner
end
end

/- AsterBannerContact71 -/
section
/-! Contact in the translated label, with powers of one common pole polynomial. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable{F G H R:Form k}{P Q S:Labels k}{D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)

def conditions(D:Polynomial k)(b:ℕ)(P:Labels k):=
 ∀i<b,cc D^(b-i)∣(Polynomial.taylor (xx 0) P).coeff i

def atPole(D:Polynomial k)(b:ℕ):Submodule k (Labels k) where
 carrier:={P | conditions D b P}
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

theorem at_iff:P∈atPole D b↔
  ∀i<b,cc D^(b-i)∣(Polynomial.taylor (xx 0) P).coeff i:=Iff.rfl

theorem pole_zero(D:Polynomial k):atPole D 0=⊤ := by
 apply top_unique
 exact fun _ _ i hi=>(Nat.not_lt_zero _ hi).elim

theorem pole_mul(hP:P∈atPole D b)(F:Form k):LC F*P∈atPole D b:=by
 intro i hi
 rw[Polynomial.taylor_mul,Polynomial.taylor_C,Polynomial.coeff_C_mul]
 exact dvd_mul_of_dvd_right (hP i hi) _

theorem pole_shift(hD:D≠0):
  LC (cc D)*P∈atPole D (b+1)↔P∈atPole D b:=by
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

def tangent(k:Type)[Field k]:Labels k:=
 Polynomial.X-Polynomial.C (MvPolynomial.X (σ:=Fin 4) (R:=Polynomial k) 0)

theorem tangent_mem(D:Polynomial k)(b:ℕ)(P:Labels k):
  tangent k^b*P∈atPole D b:=by
 intro i hi
 rw[tangent,Polynomial.taylor_mul,Polynomial.taylor_pow,Polynomial.taylor_X_sub_C,
  Polynomial.X_pow_dvd_iff.mp (dvd_mul_right _ _) i hi]
 exact dvd_zero _

end Aster71.Banner
end
end

/- AsterBannerBadgeLift71 -/
section
/-! Pulling the translated contact back through any trial substitution. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable{F G H R:Form k}{P Q S:Labels k}{D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)

variable{T:Type} [CommRing T]{f₀:Labels k →+* Polynomial T}{δ:T}

theorem pole_badge(hD:f₀ (LC (cc D))=Polynomial.C δ)
  (hp:P∈atPole D a)(hl:P.natDegree≤l)(x y:Labels k)
  (hx:δ∣(f₀ (x-LC (xx 0)*y)).coeff 0):
  Badge δ a (f₀ (polar l x y P)):=by
 have ht:(Polynomial.taylor (xx 0) P).natDegree≤l:=by
  rw[Polynomial.natDegree_taylor]
  exact hl
 rw[←translated hl (xx 0),polar_sum ht,map_sum]
 refine Badge.sum fun i hi=> ?_
 rw[map_mul,map_mul,map_pow,map_pow]
 have hu:=(Badge.one hx).pow i
 have hc:Badge δ (a-i) (f₀ (LC ((Polynomial.taylor (xx 0) P).coeff i))):=by
  by_cases he:i<a
  · have hg:=map_dvd f₀ (map_dvd LC (hp i he))
    rw[map_pow,map_pow,hD] at hg
    exact Badge.of_dvd hg
  rw[Nat.sub_eq_zero_of_le (le_of_not_gt he)]
  exact Badge.zero _
 exact((hc.mul hu).weaken (by omega)).right _

namespace Axis
variable(A:Axis k)

def gapLine:=A.numerator-LC (xx 0)*A.denominator

theorem lift(hD:f₀ (LC (cc D))=Polynomial.C δ)
  (hp:P∈rack k l a w)(hq:Q.natDegree≤l)
  (hc:A.swap l P-LC H*Q∈atPole D a)(hx:δ∣(f₀ A.gapLine).coeff 0):
  Badge δ a (f₀ (LC (cc A.determinant)^l*P-LC H*polar l A.numerator A.denominator Q)):=by
 have hl:(A.swap l P-LC H*Q).natDegree≤l:=
  (Polynomial.natDegree_sub_le ..).trans
   (max_le (in_rack.mp (A.stable P hp)).1 ((Polynomial.natDegree_C_mul_le ..).trans hq))
 have he:=pole_badge hD hc hl A.numerator A.denominator hx
 rw[A.back_sub (in_rack.mp hp).1 Q H] at he
 exact he

end Axis
end Aster71.Banner
end
end

/- AsterBannerLabel71 -/
section
/-! The Taylor coefficient at a physical label and its substitution law. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable{F G H R:Form k}{P Q S:Labels k}{D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)

variable{T:Type} [CommRing T]

def atLabel(z:k)(i:ℕ):Labels k →ₗ[Form k] Form k:=
 (Polynomial.lcoeff _ i).comp (Polynomial.taylor (cc (Polynomial.C z)))

theorem label_eq(z:k)(i:ℕ)(P:Labels k):
  atLabel z i P=(Polynomial.taylor (cc (Polynomial.C z)) P).coeff i:=rfl

theorem label_mul(z:k)(i:ℕ)(F:Form k)(P:Labels k):
  atLabel z i (LC F*P)=F*atLabel z i P:=by
 rw[label_eq,Polynomial.taylor_mul,Polynomial.taylor_C,Polynomial.coeff_C_mul,label_eq]

theorem label_line(z:k)(A B:Polynomial k):
  atLabel z 0 (line A B)=cc (A*Polynomial.C z+B):=by
 rw[label_eq,Polynomial.taylor_coeff_zero,line,Polynomial.eval_add,Polynomial.eval_mul,
  Polynomial.eval_C,Polynomial.eval_C,Polynomial.eval_X,map_add,map_mul]

def labelRead(z:k)(φ:Form k →+* T):Labels k →+* Polynomial T:=
 (Polynomial.mapRingHom φ).comp (Polynomial.taylorAlgHom (cc (Polynomial.C z))).toRingHom

theorem read_at(z:k)(φ:Form k →+* T)(P:Labels k)(i:ℕ):
  (labelRead z φ P).coeff i=φ (atLabel z i P):=
 Polynomial.coeff_map (p:=Polynomial.taylor (cc (Polynomial.C z)) P) φ i

theorem read_const(z:k)(φ:Form k →+* T)(F:Form k):
  labelRead z φ (LC F)=Polynomial.C (φ F):=by
 change (Polynomial.taylor _ (LC F)).map φ=_
 rw[Polynomial.taylor_C,Polynomial.map_C]

namespace Axis
variable(A:Axis k)

def factorAt(z:k):=A.grad*Polynomial.C z+A.base

theorem label_gap(z:k):
  atLabel z 0 A.gapLine=cc ((Polynomial.C A.anchor-Polynomial.C z)*A.unit)-xx 0*cc (A.factorAt z):=by
 rw[gapLine,map_sub,label_mul,numerator,denominator,label_line,label_line,factorAt]
 congr 2
 ring

end Axis
end Aster71.Banner
end
end

end
end
noncomputable section
namespace Aster71.Clipped
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
set_option linter.unusedSectionVars false
open Aster71.Contact MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
section
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
def tag(i:Coord):=if i=3 then 1 else 0

theorem tag_eq(x:Shape):Finsupp.weight tag x=x 3:=by
 rw[Finsupp.weight_eq_sum]
 simp[smul_eq_mul,tag]

theorem caps:F∈box k a w l↔F∈box k a w w∧WeightCap tag l F:=by
 constructor
 · intro hF
   constructor
   · refine mem_box.mpr fun x hx=> ?_
     obtain⟨hd,hw,_⟩:=entry.mp (mem_box.mp hF x hx)
     exact entry.mpr ⟨hd,hw,by rw[ord_eq] at hw;omega⟩
   · intro x hx
     rw[tag_eq]
     exact(entry.mp (mem_box.mp hF x hx)).2.2
 · rintro ⟨hf,hg⟩
   refine mem_box.mpr fun x hx=> ?_
   obtain⟨hd,hw,_⟩:=entry.mp (mem_box.mp hf x hx)
   exact entry.mpr ⟨hd,hw,by rw[←tag_eq];exact hg x hx⟩

theorem stable_cap{g:Form k →ₐ[Polynomial k] Form k}
  (hg:Contact.Stable g)(hF:F∈box k a w l):g F∈box k a w l:=by
 rw[caps] at hF ⊢
 refine⟨hg.in_box hF.1,hF.2.substitute g.toRingHom (fun c=> ?_) (fun i=> ?_)⟩
 · exact(show g (cc c)=cc c from algHom_C ..).symm ▸ WeightCap.const c
 · intro x hx
   obtain⟨hd,hw,_⟩:=entry.mp (mem_box.mp (hg i) x hx)
   rw[tag_eq]
   rw[ord_eq] at hw
   rw[deg_eq] at hd
   by_cases hi:i=3
   · rw[tag,if_pos hi];omega
   have hi':i.val≤2:=(by decide:∀j:Fin 4,j≠3→j.val≤2) i hi
   rw[tag,if_neg hi]
   omega

theorem product(hF:F∈box k a w l)(hG:G∈box k b u z):
  F*G∈box k (a+b) (w+u) (l+z):=by
 rw[caps] at hF hG ⊢
 exact⟨mul_box hF.1 hG.1,hF.2.mul hG.2⟩

theorem series_cap{g:Shape→ℕ}(hf:F∈seriesSpace k (Contact.entries a w l) g):
  F∈box k a w l:=
 mem_box.mpr fun x hx=>(series_mem.mp hf x hx).1

theorem relax{g:Shape→ℕ}(hf:F∈seriesSpace k (Contact.entries a w l) g):
  F∈seriesSpace k (Contact.entries a w w) g:=
 series_mem.mpr fun x hx=>⟨mem_box.mp (caps.mp (series_cap hf)).1 _ hx,(series_mem.mp hf _ hx).2⟩

theorem normal_cap(α β:k)(s₀:Scales k)(hF:F∈box k a w l):
  normalized α β s₀ F∈box k a w l:=
 stable_cap (g:=dilation α 0) (dilation_stable α 0)
  (stable_cap (g:=recover β s₀.A s₀.B) (recover_stable β s₀.A s₀.B) hF)

end
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
section

variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

abbrev PairedC(k:Type) [Field k] (a w z m:ℕ):=
 seriesSpace k (Contact.entries a w z) ord×seriesSpace k (Contact.entries a w z) (rest m)

def registerC(α β:k)(s₀:Scales k)(a w z m:ℕ):
  PairedC k a w z m →ₗ[k] Form k where
 toFun v:=v.1.val+normalized α β s₀ v.2.val
 map_add' x y:=by
  simp only[Prod.fst_add,Prod.snd_add,Submodule.coe_add,map_add,add_add_add_comm]
 map_smul' c x:=by
  simp only[Prod.smul_fst,Prod.smul_snd,Submodule.coe_smul_of_tower,inner_smul,
   map_mul,algHom_C,algebraMap_eq,RingHom.id_apply,mul_add]


theorem paired_dimC(k:Type)[Field k](z:ℕ)(hm:a+2*w≤ m):
  finrank k (PairedC k a w z m)=columns a w z 1 m:=by
 letI:Module.Free k (seriesSpace k (Contact.entries a w z) ord):=Module.Free.of_divisionRing k (seriesSpace k (Contact.entries a w z) ord)
 letI:Module.Free k (seriesSpace k (Contact.entries a w z) (rest m)):=Module.Free.of_divisionRing k (seriesSpace k (Contact.entries a w z) (rest m))
 unfold PairedC
 rw[Module.finrank_prod,series_dim,series_dim,←sum_add_distrib,columns]
 refine sum_congr rfl fun x hx=> ?_
 obtain⟨hd,hi,_⟩:=entry.mp hx
 rw[rest,one_mul]
 omega

theorem high_lowerC[CharP k 2130706433](α β:k)(z:ℕ)(hm:a+2*w≤ m):
  columns a w z 1 m≤finrank k (rangeAt α β a w z m):=by
 obtain⟨s₀⟩:=scales_exist k
 let f:=(channel α β m).comp (registerC α β s₀ a w z m)
 have hf:Function.Injective f:=by
  apply(injective_iff_map_eq_zero _).mpr
  intro v h
  have h₁:registerC α β s₀ a w z m v∈LinearMap.ker (channel α β m):=
   LinearMap.mem_ker.mpr h
  obtain⟨he,hg⟩:=pair_unique s₀ hm (relax v.1.property) (relax v.2.property) (channel_ker.mp h₁)
  exact Prod.ext (Subtype.ext he) (Subtype.ext hg)
 have hs:LinearMap.range f≤rangeAt α β a w z m:=by
  rintro _ ⟨v,rfl⟩
  exact⟨registerC α β s₀ a w z m v,Submodule.add_mem _ (series_cap v.1.property)
   (normal_cap _ _ _ (series_cap v.2.property)),rfl⟩
 have h:=Submodule.finrank_mono hs
 rw[LinearMap.finrank_range_of_inj hf,paired_dimC k z hm] at h
 exact h

end

section

variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

def BalancedC(a w z n:ℕ):=
 a+2*w≤n∧cost a w z n≤columns a w z 1 n

def columnListC(α:k)(a w z m:ℕ)(j: ↥(shifted a w z m)):=
 col α m j.val.1 j.val.2

theorem loss_incC(hm:m≤n)(w z:ℕ)(x:Shape):loss w z m x≤loss w z n x:=
 Nat.sub_le_sub_right hm _

variable[CharP k 2130706433]

theorem BalancedC.full(h:BalancedC a w z n)(α β:k):
  rangeAt α β a w z n=Contact.selected α a w z n:=
 Submodule.eq_of_le_of_finrank_le (Contact.upper ..)
  ((Contact.selected_bound ..).trans (h.2.trans (high_lowerC α β z h.1)))

theorem BalancedC.free(h:BalancedC a w z n)(α:k):
  LinearIndependent k (columnListC α a w z n):=by
 apply linearIndependent_iff_card_le_finrank_span.mpr
 change Fintype.card ↥(shifted a w z n)≤finrank k (Contact.selected α a w z n)
 rw[Fintype.card_coe,card_shifted,←h.full α α]
 exact h.2.trans (high_lowerC α α z h.1)

theorem BalancedC.smaller(h:BalancedC a w z n)(hm:m≤n)(α β:k):
  rangeAt α β a w z m=Contact.selected α a w z m:=by
 apply le_antisymm (Contact.upper ..)
 apply Submodule.span_le.mpr
 rintro _ ⟨j,rfl⟩
 obtain⟨hx,hi⟩:=mem_sigma.mp j.property
 have hc:=col_mem hx ((mem_range.mp hi).trans_le (loss_incC hm _ _ _)) α
 rw[←h.full α β] at hc
 obtain⟨F,hF,he⟩:=hc
 exact⟨F,hF,project_smaller hm he⟩

def liftColumnC(a w z:ℕ)(hm:m≤n)(j: ↥(shifted a w z m)):
  ↥(shifted a w z n):=
 ⟨⟨j.val.1,n-m+j.val.2⟩,by
  obtain⟨hx,hi⟩:=mem_sigma.mp j.property
  refine mem_sigma.mpr ⟨hx,mem_range.mpr ?_⟩
  have hh:=mem_range.mp hi
  change n-m+j.val.2<loss w z n j.val.1
  unfold loss Tickets.fee at hh ⊢
  omega⟩

theorem column_injC(a w z:ℕ)(hm:m≤n):
  Function.Injective (liftColumnC a w z hm):=by
 rintro ⟨⟨x,i⟩,hi⟩ ⟨⟨y,j⟩,hj⟩ he
 have hx:x=y:=congrArg (fun j=>j.val.1) he
 have hy:n-m+i=n-m+j:=congrArg (fun j=>j.val.2) he
 subst y
 obtain rfl:=Nat.add_left_cancel hy
 rfl

theorem carry_eqC(α:k)(hm:m≤n)(j: ↥(shifted a w z m)):
  columnListC α a w z n (liftColumnC a w z hm j) =
   project α n (lineX α^(n-m)*colForm α j.val.1 j.val.2):=by
 rw[←colForm_add]
 rfl

theorem lift_relationC(hm:m≤n)(c: ↥(shifted a w z m)→k)
  (hc: ∑j,c j•columnListC α a w z m j=0):
  ∑j,c j•columnListC α a w z n (liftColumnC a w z hm j)=0:=by
 let u (j: ↥(shifted a w z m)):=colForm α j.val.1 j.val.2
 have h₀:=(project_rows α m c u).mp hc
 simp_rw [carry_eqC]
 apply(project_rows α n c (fun j=>lineX α^(n-m)*u j)).mpr
 simp_rw [←mul_smul_comm,←mul_sum]
 have hh:=mul_dvd_mul (dvd_rfl (a:=lineX α^(n-m))) h₀
 rw[←pow_add,Nat.sub_add_cancel hm] at hh
 exact hh

theorem BalancedC.independent(h:BalancedC a w z n)(hm:m≤n)(α:k):
  LinearIndependent k (columnListC α a w z m):=by
 rw[Fintype.linearIndependent_iff]
 intro c hc
 exact Fintype.linearIndependent_iff.mp
  ((h.free α).comp _ (column_injC a w z hm)) c (lift_relationC hm c hc)

theorem BalancedC.rank(h:BalancedC a w z n)(hm:m≤n)(α β:k):
  finrank k (rangeAt α β a w z m)=cost a w z m:=by
 rw[h.smaller hm]
 have he:=finrank_span_eq_card (h.independent hm α)
 rw[Fintype.card_coe,card_shifted] at he
 exact he

end

section

variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

def shadowC(H:Form k)(α β:k)(a w z m:ℕ):Submodule k (Image α m):=
 (box k a w z).map ((channel α β m).comp (LinearMap.mulLeft k H))

def modTestC(H:Form k)(α β:k)(a w z m:ℕ):=
 (shadowC H α β a w z m).mkQ.comp (channel α β m)

theorem shadow_leC(hb:H∈box k b u 2)(ha:b≤a)(hw:u≤w)(hz:2≤z):
  shadowC H α β (a-b) (w-u) (z-2) m≤rangeAt α β a w z m:=by
 rintro _ ⟨F,hF,rfl⟩
 refine⟨H*F,?_,rfl⟩
 have hg:=product hb hF
 rwa[Nat.add_sub_of_le ha,Nat.add_sub_of_le hw,Nat.add_sub_of_le hz] at hg

theorem modTest_zeroC:modTestC H α β a w z m F=0↔
  ∃G∈box k a w z,lineX α^m∣tube α β (F-H*G):=by
 rw[modTestC,LinearMap.comp_apply,←LinearMap.mem_ker,Submodule.ker_mkQ]
 constructor
 · rintro ⟨G,hG,he⟩
   refine⟨G,hG,?_⟩
   rw[←channel_zero,map_sub,sub_eq_zero]
   exact he.symm
 rintro ⟨G,hG,he⟩
 rw[←channel_zero,map_sub,sub_eq_zero] at he
 exact⟨G,hG,he.symm⟩

theorem shadow_dimC(hp:Precision α β H j)(a w z m:ℕ):
  finrank k (shadowC H α β a w z m)=finrank k (rangeAt α β a w z (m-j)):=by
 apply same_rank
 intro F
 change channel α β m (H*F)=0↔channel α β (m-j) F=0
 rw[channel_zero,channel_zero,hp.cancel]

theorem modTest_boundC[CharP k 2130706433](hb:H∈box k b u 2)(ha:b≤a)
  (hw:u≤w)(hz:2≤z)(hp:Precision α β H j)(hB:BalancedC (a-b) (w-u) (z-2) n)(hm:m-j≤n)
  (P:Submodule k (Form k))(hP:P≤box k a w z):
  finrank k (P.map (modTestC H α β (a-b) (w-u) (z-2) m))+cost (a-b) (w-u) (z-2) (m-j)
   ≤ cost a w z m:=by
 let f:=channel α β m
 let V:=shadowC H α β (a-b) (w-u) (z-2) m
 have hl:V≤(box k a w z).map f:=shadow_leC hb ha hw hz
 have h₁:Module.Finite k ((box k a w z).map f):=finite_rangeAt
 have hg:=cut_domain _ f _ hl
 rw[show finrank k V=cost (a-b) (w-u) (z-2) (m-j) from
  (shadow_dimC hp _ _ _ m).trans (hB.rank hm α β)] at hg
 have h₂:Module.Finite k ((box k a w z).map (V.mkQ.comp f)):=by
  rw[Submodule.map_comp]
  infer_instance
 change finrank k (P.map (V.mkQ.comp f))+_≤_
 refine(Nat.add_le_add_right (Submodule.finrank_mono (Submodule.map_mono hP)) _).trans ?_
 exact hg.le.trans (upper_dim ..)

end
end
end Aster71.Clipped
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
section
set_option autoImplicit false
set_option linter.unusedSectionVars false

/- AsterBannerPull71 -/
section
/-! After a label derivative of order i, the common pole still counts with exponent a minus i. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable{F G H R:Form k}{P Q S:Labels k}{D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)

namespace Axis
variable{A:Axis k}{z:k}{g₀:Polynomial k}

def residue(A:Axis k)(D:Polynomial k)(z:k)(g₀:Polynomial k):=
 D∣(Polynomial.C A.anchor-Polynomial.C z)*A.unit-g₀*A.factorAt z

variable{T:Type} [CommRing T]{φ:Form k →+* T}

theorem gap_trace(hr:A.residue D z g₀)
  (ht:φ (cc D)∣φ (xx 0)-φ (cc g₀)):
  φ (cc D)∣(labelRead z φ A.gapLine).coeff 0:=by
 have hx:=map_dvd φ (map_dvd cc hr)
 rw[map_sub,map_sub,map_mul cc g₀,map_mul φ (cc g₀)] at hx
 have hy:=dvd_mul_of_dvd_left ht (φ (cc (A.factorAt z)))
 rw[sub_mul] at hy
 rw[read_at,A.label_gap,map_sub,map_mul φ (xx 0)]
 have hh:=dvd_sub hx hy
 rwa[sub_sub_sub_cancel_right] at hh

theorem pull(hr:A.residue D z g₀)
  (ht:φ (cc D)∣φ (xx 0)-φ (cc g₀))
  (hp:P∈rack k l a w)(hq:Q.natDegree≤l)
  (hc:A.swap l P-LC H*Q∈atPole D a)(i:ℕ):
  ∃G,φ (cc D)^(a-i)∣φ (cc (A.determinant^l)*atLabel z i P-H*G):=by
 have he:=A.lift (read_const z φ (cc D)) hp hq hc (gap_trace hr ht) i
 rw[read_at,map_sub (atLabel z i),←map_pow LC,label_mul,label_mul,←map_pow cc] at he
 exact⟨_,he⟩

end Axis
end Aster71.Banner
end
end

/- AsterBannerLight71 -/
section
/-! Translation by the zeroth jet preserves the scalar residue space. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable{F G H R:Form k}{P Q S:Labels k}{D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)

def Light(h:ℕ)(F:Form k):= ∀x,(F.coeff x).natDegree<h

theorem Light.zero(hh:0<h):Light h (0:Form k):=by
 intro x
 simp[hh]

theorem Light.add(hF:Light h F)(hG:Light h G):Light h (F+G):=by
 intro x
 rw[AddMonoidAlgebra.coeff_add,Finsupp.add_apply]
 exact lt_of_le_of_lt (Polynomial.natDegree_add_le ..) (max_lt (hF _) (hG _))

theorem Light.sum{ι:Type}(hh:0<h)(T:Finset ι)(f:ι→Form k)
  (hf:∀i∈T,Light h (f i)):Light h (∑i∈T,f i):=by
 induction T using Finset.induction_on with
 | empty=>rw[sum_empty];exact zero hh
 | @insert a T ha ih=>
  rw[sum_insert ha]
  exact(hf a (mem_insert_self ..)).add (ih (fun i hi=>hf i (mem_insert_of_mem hi)))

theorem Light.nat_mul(hh:0<h)(hF:Light h F)(n:ℕ):Light h ((n:Form k)*F):=by
 induction n with
 | zero=>rw[Nat.cast_zero,zero_mul];exact zero hh
 | succ n ih=>rw[Nat.cast_succ,add_mul,one_mul];exact ih.add hF

theorem Light.mul_var(hh:0<h)(hF:Light h F)(i:Coord):Light h (F*xx i):=by
 intro x
 rw[MvPolynomial.coeff_mul_X']
 split
 · exact hF _
 rw[Polynomial.natDegree_zero]
 exact hh

theorem Light.mul_pow(hh:0<h)(hF:Light h F)(n:ℕ):Light h (F*xx 0^n):=by
 induction n with
 | zero=>rw[pow_zero,mul_one];exact hF
 | succ n ih=>rw[pow_succ,←mul_assoc];exact ih.mul_var hh _

theorem slab_light(hh:0<h)(hP:P∈slab k l a w h)(i:ℕ):Light h (P.coeff i):=
 ((thin_column hh).mp ((in_slab.mp hP).2 i)).2

theorem taylor_light(hh:0<h)(hP:P∈slab k l a w h)(i:ℕ):
  Light h ((Polynomial.taylor (xx 0) P).coeff i):=by
 rw[Polynomial.taylor_coeff,Polynomial.eval_eq_sum,Polynomial.sum_def]
 apply Light.sum hh
 intro j _
 rw[Polynomial.hasseDeriv_coeff]
 exact((slab_light hh hP _).nat_mul hh _).mul_pow hh _

end Aster71.Banner
end
end

/- AsterBannerResidue71 -/
section
/-! In one residue layer, a contact is precisely divisibility by the translated label. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable{F G H R:Form k}{P Q S:Labels k}{D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)

theorem Light.cancel(hF:Light D.natDegree F)(h:cc D∣F):F=0:=by
 obtain⟨G,rfl⟩:=h
 by_contra he
 obtain⟨x,hx⟩:=MvPolynomial.support_nonempty.mpr he
 have hm:(cc D*G).coeff x≠0:=MvPolynomial.mem_support_iff.mp hx
 have hd:=hF x
 rw[MvPolynomial.coeff_C_mul] at hm hd
 exact(Polynomial.natDegree_le_of_dvd (dvd_mul_right _ _) hm).not_gt hd

theorem residue_dvd(hD:0<D.natDegree)(hP:P∈slab k l a w D.natDegree)
  (he:P-LC (cc D)*Q∈atPole D b):tangent k^b∣P:=by
 have hz:LV^b∣Polynomial.taylor (xx 0) P:=by
  refine Polynomial.X_pow_dvd_iff.mpr fun i hi=> ?_
  have hh:=(dvd_pow_self (cc D) (show b-i≠0 by omega)).trans (he i hi)
  rw[map_sub,Polynomial.coeff_sub,Polynomial.taylor_mul,Polynomial.taylor_C,
   Polynomial.coeff_C_mul] at hh
  exact(taylor_light hD hP i).cancel ((dvd_sub_left (dvd_mul_right _ _)).mp hh)
 obtain⟨S,hs⟩:=hz
 refine⟨Polynomial.taylor (-(xx 0)) S,?_⟩
 apply Polynomial.taylor_injective (xx 0)
 rw[tangent,Polynomial.taylor_mul,Polynomial.taylor_pow,Polynomial.taylor_X_sub_C,
  Polynomial.taylor_taylor,add_neg_cancel,Polynomial.taylor_zero,hs]

theorem residue_pole(hD:0<D.natDegree)(hP:P∈slab k l a w D.natDegree):
  P∈atPole D b↔tangent k^b∣P:=by
 constructor
 · intro h
   apply residue_dvd (Q:=(0:Labels k)) hD hP
   have hh:P-LC (cc D)*(0:Labels k)=P:=by simp
   rw[hh]
   exact h
 rintro ⟨Q,rfl⟩
 exact tangent_mem D b Q

theorem pole_separate(hD:0<D.natDegree)(hP:P∈slab k l a w D.natDegree)
  (he:P-LC (cc D)*Q∈atPole D b):P∈atPole D b:=
 (residue_pole hD hP).mpr (residue_dvd hD hP he)

end Aster71.Banner
end
end

/- AsterBannerColumn71 -/
section
/-! The zeroth jet raises exactly the total cap and preserves the other two bounds. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable{F G H R:Form k}{P Q S:Labels k}{D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)

theorem box_zero_var:xx 0∈box k 1 0 0:=by
 refine mem_box.mpr fun x hx=> ?_
 rw[MvPolynomial.support_X,mem_singleton] at hx
 subst x
 rw[entry,ord_eq,deg_eq]
 simp[Finsupp.single_apply]

theorem raise_column(hh:0<h)(hF:F∈physical k a w w 0 h):
  xx 0*F∈physical k (a+1) w w 0 h:=by
 obtain⟨hb,hf⟩:=(thin_column hh).mp hF
 refine(thin_column hh).mpr ⟨?_,?_⟩
 · simpa only[zero_add,add_comm 1] using mul_box box_zero_var hb
 rw[mul_comm]
 exact Light.mul_var hh hf _

theorem drop_column(hh:0<h)(hF:xx 0*F∈physical k a w w 0 h):
  F∈physical k (a-1) w w 0 h∧(a=0→F=0):=by
 by_cases he:F=0
 · exact⟨by rw[he];exact Submodule.zero_mem _,fun _=>he⟩
 obtain⟨hb,hf⟩:=(thin_column hh).mp hF
 have hx:xx 0≠0:=MvPolynomial.X_ne_zero _
 rw[full_box,MvPolynomial.totalDegree_mul_of_isDomain hx he,MvPolynomial.totalDegree_X,
  Raw.index_mul hx he] at hb
 refine⟨(thin_column hh).mpr ⟨full_box.mpr ⟨by omega,by omega⟩,fun x=> ?_⟩,by omega⟩
 rw[←MvPolynomial.coeff_X_mul x 0 F]
 exact hf _

theorem column_mono(ha:a≤b):physical k a w w 0 h≤physical k b w w 0 h:=by
 intro F hF
 refine phys_mem.mpr fun x hx=>⟨?_,(phys_mem.mp hF x hx).2⟩
 exact mem_box.mp (box_mono ha le_rfl le_rfl (phys_le hF)) x hx

end Aster71.Banner
end
end

/- AsterBannerTangent71 -/
section
/-! Multiplication by the translated label consumes one unit of each ordinary degree. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable{F G H R:Form k}{P Q S:Labels k}{D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)

theorem tangent_ne(k:Type)[Field k]:tangent k≠0:=Polynomial.X_sub_C_ne_zero _

theorem tangent_degree(k:Type)[Field k]:(tangent k).natDegree=1:=
 Polynomial.natDegree_X_sub_C _

theorem tangent_coeff(Q:Labels k)(i:ℕ):
  (tangent k*Q).coeff i=(LV*Q).coeff i-xx 0*Q.coeff i:=by
 have he:tangent k*Q=LV*Q-LC (xx 0)*Q:=_root_.sub_mul LV (LC (xx 0)) Q
 rw[he,Polynomial.coeff_sub,Polynomial.coeff_C_mul]

theorem raise_tangent(hh:0<h)(hP:P∈slab k l a w h):
  tangent k*P∈slab k (l+1) (a+1) w h:=by
 obtain⟨hd,hc⟩:=in_slab.mp hP
 refine in_slab.mpr ⟨Polynomial.natDegree_mul_le.trans ?_,fun i=> ?_⟩
 · rw[tangent_degree]
   omega
 rw[tangent_coeff]
 refine Submodule.sub_mem _ ?_ (raise_column hh (hc i))
 cases i with
 | zero=>rw[Polynomial.coeff_X_mul_zero];exact Submodule.zero_mem _
 | succ i=>rw[Polynomial.coeff_X_mul];exact column_mono (by omega) (hc i)

theorem drop_rows(hh:0<h)(hP:tangent k*P∈slab k l a w h)(i:ℕ):
  P.coeff i∈physical k (a-1) w w 0 h∧(a=0→ P.coeff i=0):=by
 induction i with
 | zero=>
  apply drop_column hh
  have he:=(in_slab.mp hP).2 0
  rw[tangent_coeff,Polynomial.coeff_X_mul_zero,zero_sub] at he
  exact(Submodule.neg_mem_iff _).mp he
 | succ i ih=>
  apply drop_column hh
  have he:=(in_slab.mp hP).2 (i+1)
  rw[tangent_coeff,Polynomial.coeff_X_mul] at he
  exact(Submodule.sub_mem_iff_right _ (column_mono (Nat.sub_le _ _) ih.1)).mp he

theorem drop_tangent(hh:0<h)(hP:tangent k*P∈slab k l a w h):
  P∈slab k (l-1) (a-1) w h∧(a=0→ P=0):=by
 refine⟨in_slab.mpr ⟨?_,fun i=>(drop_rows hh hP i).1⟩,fun ha=> ?_⟩
 · by_cases he:P=0
   · rw[he,Polynomial.natDegree_zero];omega
   have hd:=(in_slab.mp hP).1
   rw[Polynomial.natDegree_mul (tangent_ne _) he,tangent_degree] at hd
   omega
 apply Polynomial.ext
 intro i
 rw[Polynomial.coeff_zero]
 exact(drop_rows hh hP i).2 ha

end Aster71.Banner
end
end

/- AsterBannerKernel71 -/
section
/-! An exact description of the kernel in one residue layer. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable{F G H R:Form k}{P Q S:Labels k}{D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)

theorem raise_iterate(hh:0<h)(hP:P∈slab k l a w h)(b:ℕ):
  tangent k^b*P∈slab k (l+b) (a+b) w h:=by
 induction b with
 | zero=>simpa only[pow_zero,one_mul,add_zero] using hP
 | succ b ih=>
  rw[pow_succ',mul_assoc]
  exact raise_tangent hh ih

theorem drop_iterate(hh:0<h)(hP:tangent k^b*P∈slab k l a w h):
  P∈slab k (l-b) (a-b) w h∧(a<b→ P=0):=by
 induction b generalizing l a with
 | zero=>
  rw[pow_zero,one_mul] at hP
  exact⟨hP,by omega⟩
 | succ b ih=>
  rw[pow_succ',mul_assoc] at hP
  obtain⟨hq,he⟩:=drop_tangent hh hP
  obtain⟨hs,hz⟩:=ih hq
  rw[Nat.sub_sub,Nat.sub_sub,add_comm 1] at hs
  refine⟨hs,fun ha=> ?_⟩
  by_cases h₀:a=0
  · exact(mul_eq_zero.mp (he h₀)).resolve_left (pow_ne_zero _ (tangent_ne k))
  exact hz (by omega)

def remainderBox(k:Type)[Field k](l a w h b:ℕ):=
 if b≤a then slab k (l-b) (a-b) w h else ⊥

theorem residue_kernel(hD:0<D.natDegree)(hl:b≤l)(a w:ℕ):
  slab k l a w D.natDegree⊓atPole D b =
   (remainderBox k l a w D.natDegree b).map (LinearMap.mulLeft k (tangent k^b)):=by
 apply le_antisymm
 · intro P hP
   obtain⟨hp,he⟩:=Submodule.mem_inf.mp hP
   obtain⟨Q,rfl⟩:=(residue_pole hD hp).mp he
   refine⟨Q,?_,rfl⟩
   obtain⟨hq,hz⟩:=drop_iterate hD hp
   rw[remainderBox]
   split
   · exact hq
   change Q=0
   exact hz (by omega)
 rintro _ ⟨P,hP,rfl⟩
 change tangent k^b*P∈_
 refine Submodule.mem_inf.mpr ⟨?_,tangent_mem D b P⟩
 rw[remainderBox] at hP
 split at hP
 · rename_i ha
   have hh:=raise_iterate hD hP b
   rwa[Nat.sub_add_cancel hl,Nat.sub_add_cancel ha] at hh
 change P=0 at hP
 rw[hP,mul_zero]
 exact Submodule.zero_mem _

end Aster71.Banner
end
end

/- AsterBannerLinear71 -/
section
/-! Linear identities for one low residue and the shifted quotient. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}

variable{M N L:Type} [AddCommGroup M][Module k M]
 [AddCommGroup N][Module k N][AddCommGroup L][Module k L]

theorem same_finite(V:Submodule k M)(f:M →ₗ[k] N)(g:M →ₗ[k] L)
  (h:∀x,f x=0↔g x=0)[Module.Finite k (V.map g)]:
  Module.Finite k (V.map f):=by
 have he:LinearMap.ker f=LinearMap.ker g:=by
  ext x
  rw[LinearMap.mem_ker,LinearMap.mem_ker]
  exact h x
 have hg:Module.Finite k (LinearMap.range (g.domRestrict V)):=by
  rw[LinearMap.range_domRestrict]
  infer_instance
 rw[←LinearMap.range_domRestrict]
 have hh:=Module.Finite.equiv (g.domRestrict V).quotKerEquivRange.symm
 have hg':Module.Finite k (V ⧸ LinearMap.ker (f.domRestrict V)):=by
  rw[LinearMap.ker_domRestrict,he,←LinearMap.ker_domRestrict]
  exact hh
 exact Module.Finite.equiv (f.domRestrict V).quotKerEquivRange

theorem image_kernel(V W:Submodule k M)[Module.Finite k V]:
  finrank k (V.map W.mkQ)+finrank k (V⊓W:Submodule k M)=finrank k V:=by
 have hg:=(W.mkQ.domRestrict V).finrank_range_add_finrank_ker
 rw[LinearMap.range_domRestrict,LinearMap.ker_domRestrict,Submodule.ker_mkQ,
  ←Submodule.finrank_map_subtype_eq,Submodule.map_comap_eq,Submodule.range_subtype] at hg
 exact hg

theorem inj_map_dim(V:Submodule k M){f:M →ₗ[k] N}(hf:Function.Injective f):
  finrank k (V.map f)=finrank k V:=by
 rw[←LinearMap.range_domRestrict,LinearMap.finrank_range_of_inj]
 exact fun _ _ he=>Subtype.ext (hf he)

theorem add_dim(V W:Submodule k M)[Module.Finite k V][Module.Finite k W]
  (h:Disjoint V W):
  finrank k (V⊔W:Submodule k M)=finrank k V+finrank k W:=by
 have he:=Submodule.finrank_sup_add_finrank_inf_eq V W
 rw[disjoint_iff.mp h,finrank_bot,add_zero] at he
 exact he

end Aster71.Banner
end
end

/- AsterBannerImage71 -/
section
/-! Direct sum of the leading residue image and the image of all later layers. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable{F G H R:Form k}{P Q S:Labels k}{D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)

def testPole(D:Polynomial k)(b:ℕ):=
 Submodule.mkQ (R:=k) (M:=Labels k) (atPole D b)

def poleImage(D:Polynomial k)(l a w b:ℕ):=
 (rack k l a w).map (testPole D b)

def poleHead(D:Polynomial k)(l a w b:ℕ):=
 (slab k l a w D.natDegree).map (testPole D b)

def liftPole(D:Polynomial k)(b:ℕ):=
 (testPole D b).comp (LinearMap.mulLeft k (LC (cc D)))

def poleTail(D:Polynomial k)(l a w b:ℕ):=
 (rack k l a w).map (liftPole D b)

theorem pole_eq_zero:(testPole D b) P=0↔P∈atPole D b:=by
 unfold testPole
 rw[←LinearMap.mem_ker,Submodule.ker_mkQ (R:=k) (M:=Labels k) (atPole D b)]

theorem lift_apply(D:Polynomial k)(b:ℕ)(P:Labels k):
  liftPole D b P=(testPole D b) (LC (cc D)*P):=rfl


theorem pole_sum(hD:0<D.natDegree)(l a w b:ℕ):
  poleImage D l a w b=poleHead D l a w b⊔poleTail D l a w b:=by
 apply le_antisymm
 · rintro _ ⟨P,hP,rfl⟩
   obtain⟨Q,hQ,S,hS,rfl⟩:=divide_labels hD hP
   rw[map_add]
   exact Submodule.add_mem_sup ⟨Q,hQ,rfl⟩ ⟨S,hS,rfl⟩
 refine sup_le (Submodule.map_mono slab_le) ?_
 rintro _ ⟨P,hP,rfl⟩
 exact⟨_,rack_const D hP,rfl⟩

theorem pole_split(hD:0<D.natDegree)(l a w b:ℕ):
  Disjoint (poleHead D l a w b) (poleTail D l a w b):=by
 rw[Submodule.disjoint_def]
 rintro _ ⟨P,hP,rfl⟩ ⟨Q,_,he⟩
 rw[lift_apply] at he
 rw[pole_eq_zero]
 apply pole_separate (Q:=Q) hD hP
 rw[←pole_eq_zero,map_sub,he,sub_self]

instance head_finite:Module.Finite k (poleHead D l a w b):=by
 unfold poleHead
 infer_instance

end Aster71.Banner
end
end

/- AsterBannerShift71 -/
section
/-! Transfer a finite rank to another kernel presentation before specializing the polynomial module. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}

variable{M:Type} [AddCommGroup M][Module k M]

theorem shift_finite(V U W:Submodule k M)(f:M →ₗ[k] M)
  (h:∀x,f x∈U↔x∈W)(hg:Module.Finite k (V.map W.mkQ)):
  Module.Finite k (V.map (U.mkQ.comp f)):=by
 refine same_finite V _ W.mkQ fun x=> ?_
 rw[LinearMap.comp_apply,←LinearMap.mem_ker,←LinearMap.mem_ker,
  Submodule.ker_mkQ,Submodule.ker_mkQ]
 exact h x

theorem shift_rank(V U W:Submodule k M)(f:M →ₗ[k] M)
  (h:∀x,f x∈U↔x∈W):
  finrank k (V.map (U.mkQ.comp f))=finrank k (V.map W.mkQ):=by
 apply Contact.same_rank
 intro x
 rw[LinearMap.comp_apply,←LinearMap.mem_ker,←LinearMap.mem_ker,
  Submodule.ker_mkQ,Submodule.ker_mkQ]
 exact h x

theorem finite_sup(V W:Submodule k M)(hV:Module.Finite k V)(hW:Module.Finite k W):
  Module.Finite k (V⊔W:Submodule k M):=by infer_instance

end Aster71.Banner
end
end

/- AsterBannerContract71 -/
section
/-! Pull a quotient constraint back through a linear substitution with a fixed subspace of multiples. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}

variable{M:Type} [AddCommGroup M][Module k M]

def contraction(U W:Submodule k M)(g:M →ₗ[k] M):=(U⊔W.map g).mkQ

theorem contract_zero(U W:Submodule k M)(g:M →ₗ[k] M)(x:M):
  contraction U W g x=0↔ ∃y∈W,x-g y∈U:=by
 rw[contraction,←LinearMap.mem_ker,Submodule.ker_mkQ,Submodule.mem_sup]
 constructor
 · rintro ⟨u,hu,_,⟨y,hy,rfl⟩,rfl⟩
   exact⟨y,hy,by rw[add_sub_cancel_right];exact hu⟩
 rintro ⟨y,hy,h⟩
 exact⟨_,h,_,⟨y,hy,rfl⟩,sub_add_cancel _ _⟩

theorem contract_rank(V U W S:Submodule k M)(g f:M →ₗ[k] M)
  (hv:Module.Finite k (V.map U.mkQ))
  (hS:∀x∈S,f x∈V)(hw:∀x∈W,g x∈V)(hg:∀x,g x∈U↔x∈U):
  finrank k (S.map ((contraction U W g).comp f))+finrank k (W.map U.mkQ)
   ≤ finrank k (V.map U.mkQ):=by
 let T:=W.map (U.mkQ.comp g)
 let z:=T.mkQ.comp U.mkQ
 have ht:T≤V.map U.mkQ:=by
  rintro _ ⟨x,hx,rfl⟩
  exact⟨_,hw x hx,rfl⟩
 have he:∀x,contraction U W g x=0↔z x=0:=by
  intro x
  change _↔T.mkQ (U.mkQ x)=0
  rw[contract_zero,←LinearMap.mem_ker,Submodule.ker_mkQ]
  constructor
  · rintro ⟨y,hy,hh⟩
    rw[←Submodule.ker_mkQ U,LinearMap.mem_ker,map_sub,sub_eq_zero] at hh
    exact⟨y,hy,hh.symm⟩
  rintro ⟨y,hy,hh⟩
  refine⟨y,hy,?_⟩
  rw[←Submodule.ker_mkQ U,LinearMap.mem_ker,map_sub,sub_eq_zero]
  exact hh.symm
 have hf:Module.Finite k (V.map z):=by
  unfold z
  rw[Submodule.map_comp]
  infer_instance
 have hs:S.map f≤V:=by
  rintro _ ⟨x,hx,rfl⟩
  exact hS x hx
 rw[Contact.same_rank _ _ (z.comp f) (fun x=>he (f x)),Submodule.map_comp,
  ←shift_rank W U U g hg]
 exact(Nat.add_le_add_right (Submodule.finrank_mono (Submodule.map_mono hs)) _).trans
  (Contact.cut_domain V _ T ht).le

end Aster71.Banner
end
end

/- AsterBannerCancel71 -/
section
/-! Removing a primitive jet equation does not change translated contact. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable{F G H R:Form k}{P Q S:Labels k}{D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)

theorem pole_factor(hH:Raw.Atom R H)(hD:D≠0)(n:ℕ):
  ¬ H∣cc D^n:=by
 intro hd
 have hg:=Raw.degree_factor (pow_ne_zero n (MvPolynomial.C_ne_zero.mpr hD)) hd
 rw[←map_pow,MvPolynomial.totalDegree_C] at hg
 exact hH.degree_pos.not_ge hg

theorem pole_cancel(hH:Raw.Atom R H)(hD:D≠0):
  LC H*P∈atPole D b↔P∈atPole D b:=by
 refine⟨fun hh i hi=> ?_,fun h=>pole_mul h _⟩
 have h₁:=hh i hi
 rw[Polynomial.taylor_mul,Polynomial.taylor_C,Polynomial.coeff_C_mul] at h₁
 obtain⟨F,hF⟩:=h₁
 have hg:H∣cc D^(b-i)*F:=hF ▸ dvd_mul_right _ _
 obtain⟨G,rfl⟩:=(hH.prime.dvd_or_dvd hg).resolve_left (pole_factor hH hD _)
 refine⟨G,mul_left_cancel₀ hH.prime.ne_zero ?_⟩
 rw[hF,mul_left_comm]

theorem stretch(hh:H∈box k c u u)(hc:c≤a)(hu:u≤w)
  (hP:P∈rack k l (a-c) (w-u)):LC H*P∈rack k l a w:=by
 obtain⟨hd,hp⟩:=in_rack.mp hP
 refine in_rack.mpr ⟨Polynomial.natDegree_C_mul_le _ _ |>.trans hd,fun i=> ?_⟩
 rw[Polynomial.coeff_C_mul]
 have he:=mul_box hh (hp i)
 rwa[Nat.add_sub_of_le hc,Nat.add_sub_of_le hu] at he

end Aster71.Banner
end
end

/- AsterBannerLoss71 -/
section
/-! A closed sum for the dimensions removed by the translated-label powers. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}

open Biv

def lost(l a w b:ℕ):=
 if b≤a then (l-b+1)*sizeBox (a-b) w else 0

theorem lost_eq(hj:j<l)(a w:ℕ):
  lost l a w (j+1) =
   ∑x∈sheets w,(l-j)*(a-prefixDegree x-j):=by
 unfold lost
 split
 · rename_i ha
   rw[size_sheet,mul_sum]
   refine sum_congr rfl fun x _=>congrArg₂ Nat.mul (by omega) (by omega)
 symm
 refine sum_eq_zero fun x _=> ?_
 rw[show a-prefixDegree x-j=0 by omega,mul_zero]

theorem sum_choose2(n:ℕ): ∑i∈range (n+1),i=(n+1).choose 2:=by
 induction n with
 | zero=>decide
 | succ n ih=>
  rw[sum_range_succ,ih,Nat.choose_succ_succ' (n+1) 1,Nat.choose_one_right,add_comm]

theorem row_weight(hn:n≤l)(hb:n≤b):
  (∑j∈range b,(l-j)*(n-j))+(n+2).choose 3 =
   (l+1)*∑i∈range (n+1),i:=by
 induction n generalizing b l with
 | zero=>simp
 | succ n ih=>
  cases b with
  | zero=>omega
  | succ b=>
   cases l with
   | zero=>omega
   | succ l=>
    have hh:=ih (l:=l) (b:=b) (by omega) (by omega)
    rw[sum_range_succ',Nat.sub_zero,Nat.sub_zero]
    simp only[Nat.succ_sub_succ_eq_sub]
    rw[show n+1+2=n+2+1 by omega,Nat.choose_succ_succ',
     show(n+2).choose 2= ∑i∈range (n+2),i from (sum_choose2 _).symm,
     sum_range_succ (n:=n+1)]
    calc
     _=((∑j∈range b,(l-j)*(n-j))+(n+2).choose 3)+
      ((l+1)*(n+1)+(∑i∈range (n+1),i)+(n+1)):=by ring
     _=_:=by rw[hh];ring

end Aster71.Banner
end
end

/- AsterBannerTail71 -/
section
/-! The full pole map is finite rank, with an exact recurrence over the contact depth. -/
set_option maxHeartbeats 250000
set_option synthInstance.maxHeartbeats 1190
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable{F G H R:Form k}{P Q S:Labels k}{D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)

theorem tail_finite(hn:D≠0)(ih:Module.Finite k (poleImage D l a w b)):
  Module.Finite k (poleTail D l a w (b+1)):=by
 have hs:= @shift_finite k _ (Labels k) _ _ (rack k l a w) (atPole D (b+1)) (atPole D b)
 have hh:=hs (LinearMap.mulLeft k (LC (cc D)))
 have hp:=hh (fun x=>pole_shift (b:=b) (P:=x) hn)
 have ht:=hp ih
 exact ht

theorem tail_rank(hn:D≠0)(l a w b:ℕ):
  finrank k (poleTail D l a w (b+1))=finrank k (poleImage D l a w b):=by
 have hs:= @shift_rank k _ (Labels k) _ _ (rack k l a w) (atPole D (b+1)) (atPole D b)
 have hh:=hs (LinearMap.mulLeft k (LC (cc D)))
 have hp:=hh (fun x=>pole_shift (b:=b) (P:=x) hn)
 exact hp

end Aster71.Banner
end
end

/- AsterBannerRank71 -/
section
/-! The full pole map is finite rank, with an exact recurrence over the contact depth. -/
set_option maxHeartbeats 120000
set_option synthInstance.maxHeartbeats 1190
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable{F G H R:Form k}{P Q S:Labels k}{D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)

theorem pole_initial(D:Polynomial k)(l a w:ℕ):poleImage D l a w 0=⊥ := by
 apply eq_bot_iff.mpr
 rintro _ ⟨P,hP,rfl⟩
 rw[Submodule.mem_bot,pole_eq_zero,pole_zero]
 exact Submodule.mem_top

theorem pole_finite(hD:0<D.natDegree)(l a w b:ℕ):
  Module.Finite k (poleImage D l a w b):=by
 induction b with
 | zero=>rw[pole_initial];infer_instance
 | succ b ih=>
  have hn:D≠0:=Polynomial.ne_zero_of_natDegree_gt hD
  have ht:Module.Finite k (poleTail D l a w (b+1)):=
   tail_finite hn ih
  rw[pole_sum hD]
  exact finite_sup (poleHead D l a w (b+1)) (poleTail D l a w (b+1)) head_finite ht

theorem step_rank(hD:0<D.natDegree)(l a w b:ℕ):
  finrank k (poleImage D l a w (b+1))=
   finrank k (poleHead D l a w (b+1))+finrank k (poleImage D l a w b):=by
 have hn:=Polynomial.ne_zero_of_natDegree_gt hD
 have hi:=pole_finite hD l a w b
 have ht:Module.Finite k (poleTail D l a w (b+1)):=
  tail_finite hn hi
 rw[pole_sum hD]
 have he:= @add_dim k _ _ _ _ (poleHead D l a w (b+1)) (poleTail D l a w (b+1))
  head_finite ht (pole_split hD l a w (b+1))
 rw[he]
 exact congrArg (finrank k (poleHead D l a w (b+1)) + ·) (tail_rank hn l a w b)

theorem head_rank(hD:0<D.natDegree)(hl:b≤l)(a w:ℕ):
  finrank k (poleHead D l a w b)+D.natDegree*lost l a w b =
   D.natDegree*((l+1)*sizeBox a w):=by
 have hr:=image_kernel (M:=Labels k) (slab k l a w D.natDegree) (atPole D b)
 have hh:Function.Injective (LinearMap.mulLeft k (tangent k^b)):=
  fun _ _ h=>mul_left_cancel₀ (pow_ne_zero _ (tangent_ne k)) h
 rw[residue_kernel hD hl,inj_map_dim (k:=k) (M:=Labels k) (N:=Labels k) (remainderBox k l a w D.natDegree b) (f:=LinearMap.mulLeft k (tangent k^b)) hh,slab_dim] at hr
 change finrank k (poleHead D l a w b)+finrank k (remainderBox k l a w D.natDegree b)=_ at hr
 rw[mul_left_comm D.natDegree,←hr]
 apply congrArg (Nat.add _)
 rw[lost,remainderBox]
 by_cases hh:b≤a
 · rw[ite_eq_left hh,ite_eq_left hh,slab_dim];ring
 rw[ite_eq_right hh,ite_eq_right hh,mul_zero,finrank_bot]

end Aster71.Banner
end
end

/- AsterBannerSeries71 -/
section
/-! The local deficit sums to a linear term in the two jet weights and a fixed correction. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}

open Biv

theorem loss_total(hw:w≤a)(ha:a≤b)(hb:b≤l):
  (∑j∈range b,lost l a w (j+1))+poleBox a w+(l+1)*derBox a w =
   (l+1)*degBox a w:=by
 have hq: ∑j∈range b,lost l a w (j+1) =
   ∑x∈sheets w,∑j∈range b,(l-j)*(a-prefixDegree x-j):=by
  rw[sum_comm (s:=sheets w)]
  exact sum_congr rfl fun j hj=>lost_eq ((mem_range.mp hj).trans_le hb) a w
 rw[hq,poleBox,der_sheet,deg_sheet,mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]
 refine sum_congr rfl fun x hx=> ?_
 have hp:=(prefix_le hx).trans hw
 have hn:a-prefixDegree x≤b:=by omega
 rw[row_weight (hn.trans hb) hn,show a+1-prefixDegree x=a-prefixDegree x+1 by omega,
  sum_add_distrib,sum_const,card_range,smul_eq_mul,mul_add]

end Aster71.Banner
end
end

/- AsterBannerTally71 -/
section
/-! Exact pole rank with the cubic deficit separated. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable{F G H R:Form k}{P Q S:Labels k}{D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)

theorem depth_rank(hD:0<D.natDegree)(hb:b≤l)(a w:ℕ):
  finrank k (poleImage D l a w b)+D.natDegree*(∑j∈range b,lost l a w (j+1))=
   D.natDegree*(b*((l+1)*sizeBox a w)):=by
 induction b with
 | zero=>rw[pole_initial,finrank_bot,sum_range_zero,zero_mul,mul_zero,zero_add]
 | succ b ih=>
  rw[step_rank hD,sum_range_succ,mul_add,add_comm (D.natDegree*_),add_add_add_comm,
   head_rank hD hb,ih (by omega)]
  ring

theorem full_rank(hD:0<D.natDegree)(hw:w≤a)(ha:a≤b)(hb:b≤l):
  finrank k (poleImage D l a w b)+D.natDegree*((l+1)*degBox a w)=
   D.natDegree*((l+1)*(b*sizeBox a w+derBox a w)+poleBox a w):=by
 rw[←loss_total hw ha hb,mul_add,mul_add,←add_assoc,←add_assoc,depth_rank hD hb]
 ring

end Aster71.Banner
end
end

/- AsterContactDerivative71 -/
section
/-! Contact loss under differentiation in the top jet is at most one, even at singular points. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

theorem partial_tube_var(α β:k)(i:Coord):
  6*lineX α*tube α β (pderiv 3 (xx i)) =
   lineX α*pderiv 2 (tube α β (xx i))-pderiv 3 (tube α β (xx i)):=by
 have h₂ (j:Coord):pderiv j (2:Form k)=0:=by rw[←map_ofNat cc,pderiv_C]
 have h₆ (j:Coord):pderiv j (6:Form k)=0:=by rw[←map_ofNat cc,pderiv_C]
 fin_cases i<;>simp[tube_X,lead,lineX,pderiv_X,h₂,h₆]<;>ring

theorem partial_tube(α β:k)(F:Form k):
  6*lineX α*tube α β (pderiv 3 F) =
   lineX α*pderiv 2 (tube α β F)-pderiv 3 (tube α β F):=by
 induction F using MvPolynomial.induction_on with
 | C c=>simp
 | add F G hf hg=>
  simp only[map_add]
  linear_combination hf+hg
 | mul_X F i hf=>
  simp only[map_mul,pderiv_mul,map_add]
  linear_combination tube α β (xx i)*hf+tube α β F*partial_tube_var α β i

theorem partial_local(i:Coord)(hh:lineX α^m∣F):
  lineX α^m∣pderiv i F:=by
 obtain⟨G,rfl⟩:=hh
 rw[lineX,←map_pow,pderiv_C_mul]
 exact dvd_mul_right ..

theorem partial_drop[CharP k 2130706433](hh:lineX α^m∣tube α β F):
  lineX α^(m-1)∣tube α β (pderiv 3 F):=by
 have h:lineX α^m∣6*lineX α*tube α β (pderiv 3 F):=by
  rw[partial_tube]
  exact dvd_sub (dvd_mul_of_dvd_right (partial_local 2 hh) _) (partial_local 3 hh)
 have h₆:=six_unit (cc)
 rw[mul_assoc] at h
 apply cancel_line
 rw[pow_one]
 obtain⟨q,hq⟩:=h₆.exists_left_inv
 have ht:=dvd_mul_of_dvd_right h q
 rwa[←mul_assoc,hq,one_mul] at ht

end Aster71.Contact
end
end

/- AsterOrbitLine71 -/
section
/-! A four-parameter perturbation using the chosen hit locator and its first three derivatives. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable{M:Type} [CommRing M]{T:M}{v₁:Coord→M}

def arc(v₁ x:Coord→M):Coord→M:=
 (fun i=>x 0*v₁ i)+(fun i=>x 1*tick v₁ i)+
  (fun i=>x 2*tick (tick v₁) i)+(fun i=>x 3*tick (tick (tick v₁)) i)

theorem moves.arc(h:moves T 0 v₁)(x:Coord→M):moves T 0 (arc v₁ x):=by
 simpa only[mul_zero,zero_add,Contact.arc] using (((h.scale (x 0)).add (h.shift.scale (x 1))).add
  (h.shift.shift.scale (x 2))).add (h.shift.shift.shift.scale (x 3))

theorem arc_eq(v₁ x:Coord→M):arc v₁ x =
  ![x 0*v₁ 0,x 0*v₁ 1+x 1*v₁ 0,x 0*v₁ 2+2*x 1*v₁ 1+2*x 2*v₁ 0,
   x 0*v₁ 3+3*x 1*v₁ 2+6*x 2*v₁ 1+6*x 3*v₁ 0]:=by
 ext i:1
 fin_cases i<;>simp[arc,tick]<;>ring

def perturb(P Z₀:Polynomial k):Coord→Form k:=
 (fun i=>cc (state P i))+arc (fun i=>cc (state Z₀ i)) xx

theorem perturb_moves{P Z₀:Polynomial k}(hp:P.eval α=β)(hz:Z₀.eval α=0):
  moves (lineX α) (cc (Polynomial.C β)) (perturb P Z₀):=by
 have hh:=(state_moves α P).map cc
 have he:=(state_moves α Z₀).map cc
 rw[hp] at hh
 rw[hz,map_zero,map_zero] at he
 simpa only[add_zero,lineX,perturb] using hh.add (he.arc xx)

theorem perturb_pass[CharP k 2130706433]{P Z₀:Polynomial k}
  (hp:P.eval α=β)(hz:Z₀.eval α=0)
  (he:lineX α^m∣tube α β F):
  lineX α^m∣aeval (perturb P Z₀) F:=
 (perturb_moves hp hz).passes cc he

end Aster71.Contact
end
end

/- AsterUndoArc71 -/
section
/-! The triangular parametrization covers every tuple in an ideal once the zeroth locator component is a unit. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable{M:Type} [CommRing M]{v₀ v₁:Coord→M}{J:Ideal M}

theorem solve_step{u b r:M}(hu:IsUnit u)(hb:b∈J)(hr:r∈J):
  ∃x∈J,b+u*x=r:=by
 obtain⟨t,he⟩:=hu.exists_right_inv
 refine⟨t*(r-b),Ideal.mul_mem_left _ _ (Ideal.sub_mem J hr hb),?_⟩
 rw[←mul_assoc,he,one_mul]
 ring

theorem undo_arc(h₀:IsUnit (v₀ 0))(h₂:IsUnit (2:M))(h₆:IsUnit (6:M))
  (hv:∀i,v₁ i∈J):∃x:Coord→M,(∀i,x i∈J)∧arc v₀ x=v₁:=by
 obtain⟨x,hx,ex⟩:=solve_step h₀ (J.zero_mem) (hv 0)
 have hxi (i):=Ideal.mul_mem_right (v₀ i) J hx
 obtain⟨y,hy,ey⟩:=solve_step h₀ (hxi 1) (hv 1)
 have hyi (n:M) (i):=Ideal.mul_mem_right (v₀ i) J (Ideal.mul_mem_left J n hy)
 obtain⟨z,hz,ez⟩:=solve_step (h₂.mul h₀) (J.add_mem (hxi 2) (hyi 2 1)) (hv 2)
 have hzi:=Ideal.mul_mem_right (v₀ 1) J (Ideal.mul_mem_left J 6 hz)
 obtain⟨w,hw,ew⟩:=solve_step (h₆.mul h₀)
  (J.add_mem (J.add_mem (hxi 3) (hyi 3 2)) hzi) (hv 3)
 refine⟨![x,y,z,w],?_,?_⟩
 · intro i
   fin_cases i
   · exact hx
   · exact hy
   · exact hz
   exact hw
 rw[arc_eq]
 ext i:1
 fin_cases i<;>simp
 · linear_combination ex
 · linear_combination ey
 · linear_combination ez
 linear_combination ew

end Aster71.Contact
end
end

/- AsterAroundArc71 -/
section
/-! Recover ordinary Taylor coefficients over the rational function field by a linear reparametrization. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

def point(E:Type)[Field E][Algebra (Polynomial k) E](P:Polynomial k):Coord→E:=
 fun i=>algebraMap (Polynomial k) E (state P i)

theorem arc_map{U V:Type} [CommRing U][CommRing V]
  (φ:U →+* V)(f g:Coord→U)(i:Coord):
  φ (arc f g i)=arc (φ ∘ f) (φ ∘ g) i:=by
 rw[arc_eq,arc_eq]
 fin_cases i<;>simp[map_ofNat]

theorem arrange{P Z₀:Polynomial k}(y:Coord→MvPolynomial Coord E)
  (hy:arc (fun i=>CE (point E Z₀ i)) y=XE)(F:Form k):
  aeval y (toE (aeval (perturb P Z₀) F))=around (point E P) (toE F):=by
 induction F using MvPolynomial.induction_on with
 | C p=>simp[around]
 | add P Q hp hq=>simp only[map_add,hp,hq]
 | mul_X Q i hq=>
  simp only[map_mul,hq,map_X,aeval_X]
  congr 1
  rw[perturb,Pi.add_apply,map_add,map_add,map_C,aeval_C,algebraMap_eq,
   arc_map,←AlgHom.coe_toRingHom,arc_map]
  have hC:((aeval y:MvPolynomial Coord E →ₐ[E] MvPolynomial Coord E):MvPolynomial Coord E →+* MvPolynomial Coord E) ∘ (toE ∘ fun i=>cc (state Z₀ i)) =
    (fun i=>CE (point E Z₀ i)):=by
   ext i:1
   simp[point]
  have hX:((aeval y:MvPolynomial Coord E →ₐ[E] MvPolynomial Coord E):MvPolynomial Coord E →+* MvPolynomial Coord E) ∘ (toE ∘ xx)=y:=by
   ext i:1
   simp
  rw[hC,hX,hy,around,aeval_X]
  rfl

theorem inverse[CharP k 2130706433]{Z₀:Polynomial k}(hz:Z₀≠0):
  ∃y:Coord→MvPolynomial Coord E,(∀i,y i∈idealOfVars Coord E) ∧
   arc (fun i=>CE (point E Z₀ i)) y=XE:=by
 refine undo_arc ?_ ?_ (six_unit ((CE).comp ν)) ?_
 · exact(isUnit_iff_ne_zero.mpr ((map_ne_zero_iff ν (IsFractionRing.injective ..)).mpr hz)).map CE
 · have hh:(2:k)≠0:=by
    simpa using (CharP.cast_eq_zero_iff k 2130706433 2).not.mpr (by decide)
   simpa only[map_ofNat] using (isUnit_iff_ne_zero.mpr hh).map (((CE).comp ν).comp Polynomial.C)
 exact fun i=>Ideal.subset_span ⟨i,rfl⟩

end Aster71.Contact
end
end

/- AsterTiltBound71 -/
section
/-! Signed coefficient heights after introducing the four locator parameters. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

def TiltBound(g h:ℕ)(F:Form k):=
 ∀x:Shape,(F.coeff x).natDegree≤h+g*x.degree

variable{g:ℕ}

theorem TiltBound.mono(hf:TiltBound g h F)(hh:h≤ m):
  TiltBound g m F:=fun x=>(hf x).trans (Nat.add_le_add_right hh _)

theorem TiltBound.add(hf:TiltBound g h F)(ht:TiltBound g h G):
  TiltBound g h (F+G):=by
 intro x
 rw[AddMonoidAlgebra.coeff_add,Finsupp.add_apply]
 exact Polynomial.natDegree_add_le_of_degree_le (hf x) (ht x)

theorem TiltBound.mul(hf:TiltBound g h F)(ht:TiltBound g m G):
  TiltBound g (h+m) (F*G):=by
 intro x
 rw[MvPolynomial.coeff_mul]
 apply Polynomial.natDegree_sum_le_of_forall_le
 rintro ⟨i,j⟩ hij
 have he:i+j=x:=mem_antidiagonal.mp hij
 subst x
 rw[map_add,mul_add]
 exact Polynomial.natDegree_mul_le.trans ((Nat.add_le_add (hf i) (ht j)).trans (by omega))

theorem TiltBound.const{P:Polynomial k}(hp:P.natDegree≤h)(g:ℕ):
  TiltBound g h (cc P):=by
 intro x
 rw[MvPolynomial.coeff_C]
 split
 · exact hp.trans (Nat.le_add_right ..)
 simp

theorem TiltBound.num(g r:ℕ):TiltBound g 0 (r:Form k):=by
 simpa only[map_natCast] using TiltBound.const
  (P:=Polynomial.C (r:k)) (show(Polynomial.C (r:k)).natDegree≤0 by simp) g

theorem TiltBound.pow(hf:TiltBound g h F)(n:ℕ):
  TiltBound g (h*n) (F^n):=by
 induction n with
 | zero=>simpa only[pow_zero,mul_zero,Nat.cast_one] using TiltBound.num (k:=k) g 1
 | succ n ih=>
  rw[pow_succ,mul_add,mul_one]
  exact ih.mul hf

theorem TiltBound.sum{ι:Type}{s:Finset ι}{f:ι→Form k}
  (hf:∀i∈s,TiltBound g h (f i)):
  TiltBound g h (∑i∈s,f i):=by
 intro x
 rw[MvPolynomial.coeff_sum]
 apply Polynomial.natDegree_sum_le_of_forall_le
 exact fun i hi=>hf i hi x

theorem TiltBound.coord{P:Polynomial k}(hp:P.natDegree≤h+g)(i:Coord):
  TiltBound g h (xx i*cc P):=by
 intro x
 rw[mul_comm,MvPolynomial.coeff_C_mul,MvPolynomial.coeff_X]
 split
 · rename_i he
   rw[←he,mul_one,Finsupp.degree_single,mul_one]
   exact hp
 simp

end Aster71.Contact
end
end

/- AsterArcHeight71 -/
section
/-! Control the extra height from the locator independently on each homogeneous part. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable{g:ℕ}{P Z₀:Polynomial k}

theorem state_deg(hp:P.natDegree≤d)(i:Coord):(state P i).natDegree≤d:=by
 have ht {Q:Polynomial k} (hq:Q.natDegree≤d):
   (Polynomial.derivative Q).natDegree≤d:=
  (Polynomial.natDegree_derivative_le _).trans ((Nat.sub_le ..).trans hq)
 fin_cases i
 · exact hp
 · exact ht hp
 · exact ht (ht hp)
 · exact ht (ht (ht hp))

theorem TiltBound.scale(hf:TiltBound g h F)(m:ℕ):
  TiltBound g h ((m:Form k)*F):=by
 simpa only[zero_add] using (TiltBound.num g m).mul hf

theorem perturb_height(hp:P.natDegree≤d)(hz:Z₀.natDegree≤d+g)(i:Coord):
  TiltBound g d (perturb P Z₀ i):=by
 have hl (i j:Coord):=TiltBound.coord (state_deg hz j) i
 rw[perturb,Pi.add_apply,arc_eq]
 apply(TiltBound.const (state_deg hp i) _).add
 fin_cases i
 · exact hl 0 0
 · exact(hl 0 1).add (hl 1 0)
 · simp only[mul_assoc]
   exact_mod_cast
    ((hl 0 2).add ((hl 1 1).scale 2)).add ((hl 2 0).scale 2)
 · simp only[mul_assoc]
   exact_mod_cast
    (((hl 0 3).add ((hl 1 2).scale 3)).add ((hl 2 1).scale 6)).add ((hl 3 0).scale 6)

theorem perturb_total(hp:P.natDegree≤d)(hz:Z₀.natDegree≤d+g)
  (hf:altitude d F≤h):TiltBound g h (aeval (perturb P Z₀) F):=by
 have ht:=perturb_height hp hz
 rw[F.as_sum,map_sum]
 refine TiltBound.sum fun x hx=> ?_
 have he:=altitude_iff.mp hf x hx
 rw[deg_eq,mul_add,mul_add,mul_add,←add_assoc,←add_assoc,←add_assoc] at he
 rw[mono_eq]
 simp only[map_mul,map_pow,aeval_C,aeval_X,algebraMap_eq]
 exact(((((TiltBound.const (P:=F.coeff x) le_rfl g).mul ((ht 0).pow _)).mul
  ((ht 1).pow _)).mul ((ht 2).pow _)).mul ((ht 3).pow _)).mono he

end Aster71.Contact
end
end

/- AsterArcZero71 -/
section
/-! Divisibility at distinct pins forces the low homogeneous coefficients to vanish. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable{ι:Type}{pin msg:ι→k}

variable{g:ℕ}{P:Polynomial k}{J:Finset ι}

theorem packet_dvd(hi:Function.Injective pin)
  (hF:∀i∈J,lineX (pin i)^m∣F)(x:Shape):
  (locator pin J)^m∣F.coeff x:=by
 rw[locator,←Finset.prod_pow]
 apply Finset.prod_dvd_of_coprime
 · intro i _ j _ hij
   exact(Polynomial.pairwise_coprime_X_sub_C hi hij).pow_left.pow_right
 intro i hi
 have he:=hF i hi
 rw[lineX,←map_pow,C_dvd_iff_dvd_coeff] at he
 exact he x

theorem packet_zero(hi:Function.Injective pin)
  (hF:∀i∈J,lineX (pin i)^m∣F)(ht:TiltBound g h F)
  (hx:h+g*x.degree<J.card*m):F.coeff x=0:=by
 by_contra he
 have hh:=Polynomial.natDegree_le_of_dvd (packet_dvd hi hF x) he
 rw[Polynomial.natDegree_pow,locator_degree,mul_comm] at hh
 exact hx.not_ge (hh.trans (ht x))

theorem perturb_zero[CharP k 2130706433](hi:Function.Injective pin)
  (hp:P.natDegree≤d)(hz:J.card=d+g)(hits:∀i∈J,P.eval (pin i)=msg i)
  (hf:altitude d F≤h)(ha:accepts pin msg m F)
  (hx:h+g*x.degree<J.card*m):
  (aeval (perturb P (locator pin J)) F).coeff x=0:=by
 refine packet_zero hi (fun i hj=>perturb_pass (hits i hj)
  ((locator_eval pin J hi i).mpr hj) (ha i)) ?_ hx
 exact perturb_total hp (by rw[locator_degree,hz]) hf

end Aster71.Contact
end
end

/- AsterContactOrder71 -/
section
/-! A polynomial with sufficient physical contact vanishes to the required order at every designated state. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

variable{ι:Type}{pin msg:ι→k}

variable[CharP k 2130706433]{g:ℕ}{P Z₀:Polynomial k}{J:Finset ι}

theorem order_of_perturb(hz:Z₀≠0)
  (hf:∀x:Shape,x.degree<n→(aeval (perturb P Z₀) F).coeff x=0):
  toE F∈thick (point E P) n:=by
 obtain⟨y,hy,he⟩:=inverse (E:=E) hz
 change around (point E P) (toE F)∈idealOfVars Coord E^n
 rw[←arrange y he]
 refine map_origin (F:=aeval y) (fun i=>by rw[aeval_X];exact hy i) ?_
 rw[mem_pow_idealOfVars_iff']
 intro x hx
 rw[coeff_map,hf x hx,map_zero]

theorem order_at(hi:Function.Injective pin)
  (hp:P.natDegree≤d)(hz:J.card=d+g)(hits:∀i∈J,P.eval (pin i)=msg i)
  (hf:altitude d F+g*j< m*J.card)(ha:accepts pin msg m F):
  toE F∈thick (point E P) (j+1):=by
 refine order_of_perturb (locator_ne pin J) fun x hx=>
  perturb_zero hi hp hz hits le_rfl ha ?_
 rw[mul_comm J.card]
 exact(Nat.add_le_add_left (Nat.mul_le_mul_left g (Nat.le_of_lt_succ hx)) _).trans_lt hf

end Aster71.Contact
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

/- AsterPhysicalRead71 -/
section
/-! Evaluate on actual jets before passing to the rational function field. Differentiation saves one jet degree in the physical height. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

variable{P:Polynomial k}

theorem read_degree(hp:P.natDegree≤d)(F:Form k):
  (eval (state P) F).natDegree≤altitude d F:=by
 conv=>lhs;rw[F.as_sum,map_sum]
 apply Polynomial.natDegree_sum_le_of_forall_le
 intro x hx
 rw[eval_monomial,Finsupp.prod]
 refine Polynomial.natDegree_mul_le.trans (le_trans ?_ (ceiling d F x hx))
 refine Nat.add_le_add_left ((Polynomial.natDegree_prod_le _ _).trans ?_) _
 rw[Finsupp.degree_eq_sum,mul_sum]
 have hh (i:Coord):=Polynomial.natDegree_pow_le_of_le (x i) (state_deg hp i)
 refine(sum_le_sum_of_subset (Finset.subset_univ x.support)).trans
  (sum_le_sum fun i _=> ?_)
 simpa only[mul_comm] using hh i

theorem partial_height(i:Coord)(hF:pderiv i F≠0)(d:ℕ):
  altitude d (pderiv i F)+d≤altitude d F:=by
 have hh (x:Shape) (hx:x∈(pderiv i F).support):
   ((pderiv i F).coeff x).natDegree+d*x.degree+d≤altitude d F:=by
  have he:=mem_support_iff.mp hx
  rw[coeff_pderiv] at he ⊢
  have hf:=ceiling d F _ (mem_support_iff.mpr (left_ne_zero_of_mul he))
  rw[map_add Finsupp.degree,Finsupp.degree_single,mul_add,mul_one,←add_assoc] at hf
  refine(Nat.add_le_add_right (Nat.add_le_add_right ?_ _) _).trans hf
  have hx':((x i:Polynomial k)+1).natDegree=0:=by
   rw[←map_natCast (Polynomial.C (R:=k)),←map_one (Polynomial.C (R:=k)),←map_add]
   exact Polynomial.natDegree_C _
  exact Polynomial.natDegree_mul_le.trans (by rw[hx',add_zero])
 obtain⟨x,hx⟩:=support_nonempty.mpr hF
 have hd:d≤altitude d F:=(Nat.le_add_left ..).trans (hh _ hx)
 apply(Nat.le_sub_iff_add_le hd).mp
 exact altitude_iff.mpr fun x hx=>(Nat.le_sub_iff_add_le hd).mpr (hh _ hx)

theorem read_field(P:Polynomial k)(F:Form k):
  eval (point E P) (toE F)=ν (eval (state P) F):=by
 induction F using MvPolynomial.induction_on with
 | C p=>rw[map_C,eval_C,eval_C]
 | add F G hf hg=>simp only[map_add,hf,hg]
 | mul_X F i hf=>rw[map_mul,map_mul,hf,map_X,eval_X,map_mul,map_mul,eval_X];rfl

theorem read_zero:
  eval (point E P) (toE F)=0↔eval (state P) F=0:=by
 rw[read_field,map_eq_zero_iff ν (IsFractionRing.injective ..)]

theorem read_order[CharP k 2130706433](hp:P.eval α=β)
  (hh:lineX α^m∣tube α β F):localX α^m∣eval (state P) F:=by
 have ht:=state_moves α P
 rw[hp] at ht
 exact moves.passes (RingHom.id (Polynomial k)) ht hh

end Aster71.Contact
end
end

/- AsterRootWeights71 -/
section
/-! A regular hit set has a controlled sum of contact orders, by evaluating the separant on the actual jets. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable{ι:Type}{pin msg:ι→k}

variable{J:Finset ι}{P:Polynomial k}{μ:ι→ℕ}

theorem roots_bound(hi:Function.Injective pin)(hn:P≠0)
  (hh:∀i∈J,localX (pin i)^(μ i)∣P):
  ∑i∈J,μ i≤P.natDegree:=by
 have hd: ∏i∈J,localX (pin i)^(μ i)∣P:=by
  refine prod_dvd_of_coprime ?_ hh
  exact fun _ _ _ _ he=>(Polynomial.pairwise_coprime_X_sub_C hi he).pow_left.pow_right
 have ht:=Polynomial.natDegree_le_of_dvd hd hn
 rw[Polynomial.natDegree_prod_of_monic _ _
  (fun i _=>(Polynomial.monic_X_sub_C _).pow _)] at ht
 simpa only[localX,Polynomial.natDegree_pow,Polynomial.natDegree_X_sub_C,mul_one] using ht

theorem sum_shortfall(J:Finset ι)(μ:ι→ℕ)(e m:ℕ):
  m*J.card≤(∑i∈J,(m-e*μ i))+e*∑i∈J,μ i:=by
 rw[mul_sum,←sum_add_distrib,mul_comm m,←smul_eq_mul,←sum_const]
 exact sum_le_sum fun i _=>by omega

theorem sum_adjust(J:Finset ι)(μ:ι→ℕ):
  ∑i∈J,μ i≤(∑i∈J,(μ i-1))+J.card:=by
 have ht:J.card= ∑_∈J,(1:ℕ):=by simp
 rw[ht,←sum_add_distrib]
 exact sum_le_sum fun i _=>by omega

variable[CharP k 2130706433]

theorem regular_sum(hi:Function.Injective pin)
  (hp:P.natDegree≤d)(hits:∀i∈J,P.eval (pin i)=msg i)
  (hh:∀i,Precision (pin i) (msg i) H (μ i))
  (hs:eval (state P) (pderiv 3 H)≠0):
  (∑i∈J,μ i)+d≤altitude d H+J.card:=by
 have hn:pderiv 3 H≠0:=fun he=>hs (by rw[he,map_zero])
 have ht:=roots_bound (J:=J) (μ:=fun i=>μ i-1) hi hs
  (fun i h=>read_order (hits i h) (partial_drop (hh i).divides))
 have he:=(Nat.add_le_add_right (ht.trans (read_degree hp _)) d).trans (partial_height 3 hn d)
 have hh':=sum_adjust J μ
 omega

end Aster71.Contact
end
end

/- AsterPhysicalQuotient71 -/
section
/-! The dimension charged for global multiples uses the exact physical height and both exact jet degrees. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

def multiple(H:Form k)(a w d n:ℕ):=
 (physical k (a-H.totalDegree) (w-Raw.index H) (w-Raw.index H) d
  (n-altitude d H)).map (LinearMap.mulLeft k H)

instance multiple_finite:Module.Finite k (multiple H a w d n):=by
 unfold multiple
 infer_instance

theorem multiple_dim(H:Form k)(a w d n:ℕ):
  finrank k (multiple H a w d n) ≤
   columns (a-H.totalDegree) (w-Raw.index H) (w-Raw.index H) d (n-altitude d H):=by
 rw[←physical_dim k]
 exact Submodule.finrank_map_le ..

theorem factor_physical(hF:F∈physical k a w w d n)(hd:H∣F):
  F∈multiple H a w d n:=by
 by_cases h₀:F=0
 · rw[h₀]
   exact zero_mem _
 obtain⟨x,hx⟩:=support_nonempty.mpr h₀
 have hn:=(Nat.zero_le _).trans_lt (phys_mem.mp hF _ hx).2
 obtain⟨G,rfl⟩:=hd
 obtain⟨h₁,h₂⟩:=mul_ne_zero_iff.mp h₀
 obtain⟨hb,hh⟩:=(physical_iff hn).mp hF
 rw[full_box,totalDegree_mul_of_isDomain h₁ h₂,index_mul h₁ h₂] at hb
 rw[altitude_mul h₁ h₂] at hh
 refine⟨G,(physical_iff (by omega)).mpr ⟨full_box.mpr ⟨by omega,by omega⟩,by omega⟩,rfl⟩

variable{ι:Type} [Fintype ι]{pin msg:ι→k}{r₀:ι→ℕ}

theorem quotient_pick{δ:ℕ}(h₁:∀i,finrank k ((physical k a w w d n).map
  (modTest H (pin i) (msg i) (a-H.totalDegree) (w-Raw.index H) (r₀ i)))≤δ)
  (h₂:Fintype.card ι*δ+columns (a-H.totalDegree) (w-Raw.index H) (w-Raw.index H)
   d (n-altitude d H)<columns a w w d n):
  ∃F∈physical k a w w d n,¬H∣F∧ ∀i,∃G,lineX (pin i)^(r₀ i) ∣
   tube (pin i) (msg i) (F-H*G):=by
 by_contra! h
 let f (i:ι):=modTest H (pin i) (msg i) (a-H.totalDegree) (w-Raw.index H) (r₀ i)
 have he:∀F∈physical k a w w d n,(∀i,f i F=0)→F∈multiple H a w d n:=by
  intro F hF hh
  apply factor_physical hF
  by_contra hn
  obtain⟨i,hi⟩:=h F hF hn
  obtain⟨G,_,hg⟩:=modTest_zero.mp (hh i)
  exact hi G hg
 let T (i:ι):=Image (pin i) (r₀ i) ⧸ shadow H (pin i) (msg i)
   (a-H.totalDegree) (w-Raw.index H) (r₀ i)
 let _:∀i,AddCommGroup (T i):=fun i=>by unfold T;infer_instance
 let _:∀i,Module k (T i):=fun i=>by unfold T;infer_instance
 have ht:=simultaneous (V:=physical k a w w d n) (W:=multiple H a w d n)
  (P:=T) f he
 rw[physical_dim] at ht
 apply h₂.not_ge
 refine ht.trans (Nat.add_le_add ?_ (multiple_dim ..))
 rw[←card_univ,←smul_eq_mul,←sum_const]
 exact sum_le_sum fun i _=>h₁ i

end Aster71.Contact
end
end

/- AsterReadQuotient71 -/
section
/-! A local congruence modulo the common equation can be evaluated with its own representative at each pin. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable{ι:Type}{pin msg:ι→k}

variable{J:Finset ι}{P:Polynomial k}{μ:ι→ℕ}

def congruent(pin msg:ι→k)(μ:ι→ℕ)(H F:Form k):=
 ∀i,∃G,lineX (pin i)^(μ i)∣tube (pin i) (msg i) (F-H*G)

def limitAt(d L m e:ℕ):=m*178305-e*(L+178305-d)

variable[CharP k 2130706433]

theorem read_congruent(hi:Function.Injective pin)(hp:P.natDegree≤d)
  (hits:∀i∈J,P.eval (pin i)=msg i)
  (hF:congruent pin msg μ H F)(hz:eval (state P) H=0)
  (ht:altitude d F < ∑i∈J,μ i):
  eval (state P) F=0:=by
 by_contra he
 refine ht.not_ge ((roots_bound hi he ?_).trans (read_degree hp F))
 intro i hi
 obtain⟨G,hG⟩:=hF i
 have hh:=read_order (hits i hi) hG
 rwa[map_sub,map_mul,hz,zero_mul,sub_zero] at hh

theorem regular_vanish(hi:Function.Injective pin)(hp:P.natDegree≤d)
  (hits:∀i∈J,P.eval (pin i)=msg i)(hc:J.card=178305)
  (hh:∀i,Precision (pin i) (msg i) H (μ i))
  (hF:congruent pin msg (fun i=>m-e*μ i) H F)
  (hz:eval (state P) H=0)(hs:eval (state P) (pderiv 3 H)≠0)
  (ht:altitude d F<limitAt d (altitude d H) m e):
  eval (state P) F=0:=by
 have he:=regular_sum hi hp hits hh hs
 rw[hc] at he
 have hw:=Nat.mul_le_mul_left e
  (show ∑i∈J,μ i≤altitude d H+178305-d by omega)
 have hx:=sum_shortfall J μ e m
 rw[hc] at hx
 apply read_congruent hi hp hits hF hz
 unfold limitAt at ht
 omega

end Aster71.Contact
end
end

/- AsterGridMeter71 -/
section
/-! A uniform tariff for the local quotients and its interpolation consequence. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable{ι:Type}{pin msg:ι→k}

structure Meter(b u a w m e δ:ℕ):Prop where
 size:b≤a
 width:u≤w
 high:∃n,m≤n∧Balanced (a-b) (w-u) n
 localFee:∀j≤b+u,
  cost a w w (m-e*j)≤δ+cost (a-b) (w-u) (w-u) (m-(e+1)*j)

def Gain(d L b u a w m e δ:ℕ):=
 let n:=limitAt d L m e
 262144*δ+columns (a-b) (w-u) (w-u) d (n-L)<columns a w w d n

variable{δ:ℕ} [CharP k 2130706433]

theorem Meter.fee(h:Meter H.totalDegree (Raw.index H) a w m e δ)
  (hH:Atom R H)(hp:Precision α β H j)(d n:ℕ):
  finrank k ((physical k a w w d n).map
   (modTest H α β (a-H.totalDegree) (w-Raw.index H) (m-e*j)))≤δ:=by
 obtain⟨t,ht,hb⟩:=h.high
 have hh:=modTest_bound (H:=H) (full_box.mpr ⟨le_rfl,le_rfl⟩)
  h.size h.width hp hb (show m-e*j-j≤t by omega)
  (physical k a w w d n) phys_le
 have hl:=h.localFee j (contact_bound hH hp.divides)
 rw[Nat.succ_mul,←Nat.sub_sub] at hl
 exact Nat.le_of_add_le_add_right (hh.trans hl)

theorem Meter.pick[Fintype ι]{μ:ι→ℕ}(h:Meter H.totalDegree (Raw.index H) a w m e δ)
  (hH:Atom R H)(hp:∀i,Precision (pin i) (msg i) H (μ i))
  (hc:Fintype.card ι=262144)
  (hg:Gain d (altitude d H) H.totalDegree (Raw.index H) a w m e δ):
  ∃F∈physical k a w w d (limitAt d (altitude d H) m e),
   ¬H∣F∧congruent pin msg (fun i=>m-e*μ i) H F:=
 quotient_pick (r₀:=fun i=>m-e*μ i) (fun i=>h.fee hH (hp i) _ _) (by rw[hc];exact hg)

end Aster71.Contact
end
end

/- AsterBannerReserve71 -/
section
/-! Remaining coefficient space after the independent grid conditions have been imposed. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable{F G H R:Form k}{P Q S:Labels k}{D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)

variable{ι:Type}{pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}

def reserve(pin msg:ι→k)(μ:ι→ℕ)(H:Form k)(a w d n:ℕ):Submodule k (Form k) where
 carrier:={F | F∈physical k a w w d n∧congruent pin msg μ H F}
 zero_mem':=⟨zero_mem _,fun _=>⟨0,by rw[mul_zero,sub_zero,map_zero];exact dvd_zero _⟩⟩
 add_mem':=by
  rintro F G ⟨hF,h₁⟩ ⟨hG,h₂⟩
  refine⟨Submodule.add_mem _ hF hG,fun i=> ?_⟩
  obtain⟨F',hf⟩:=h₁ i
  obtain⟨G',hg⟩:=h₂ i
  use F'+G'
  rw[mul_add,add_sub_add_comm,map_add]
  exact dvd_add hf hg
 smul_mem':=by
  rintro c F ⟨hF,hh⟩
  refine⟨Submodule.smul_mem _ _ hF,fun i=> ?_⟩
  obtain⟨G,hg⟩:=hh i
  use c•G
  rw[mul_smul_comm,←smul_sub,AlgHom.map_smul_of_tower,Algebra.smul_def]
  exact dvd_mul_of_dvd_right hg _

theorem in_reserve:F∈reserve pin msg μ H a w d n↔
  F∈physical k a w w d n∧congruent pin msg μ H F:=Iff.rfl

theorem reserve_le:reserve pin msg μ H a w d n≤physical k a w w d n:=
 fun _ hf=>hf.1

instance finite_reserve:Module.Finite k (reserve pin msg μ H a w d n):=
 Submodule.finiteDimensional_of_le reserve_le

variable[Fintype ι]

theorem reserve_bound[CharP k 2130706433](h:Meter H.totalDegree (Raw.index H) a w m e δ)
  (hH:Raw.Atom R H)(hp:∀i,Precision (pin i) (msg i) H (μ i))
  (hc:Fintype.card ι=262144)(d n:ℕ):
  columns a w w d n≤262144*δ+finrank k (reserve pin msg (fun i=>m-e*μ i) H a w d n):=by
 let f (i:ι):=modTest H (pin i) (msg i) (a-H.totalDegree) (w-Raw.index H) (m-e*μ i)
 let T (i:ι):=Image (pin i) (m-e*μ i) ⧸ shadow H (pin i) (msg i)
  (a-H.totalDegree) (w-Raw.index H) (m-e*μ i)
 let _:∀i,AddCommGroup (T i):=fun i=>by unfold T;infer_instance
 let _:∀i,Module k (T i):=fun i=>by unfold T;infer_instance
 have ht:=simultaneous (V:=physical k a w w d n)
  (W:=reserve pin msg (fun i=>m-e*μ i) H a w d n) (P:=T) f (by
   intro F hF hh
   refine in_reserve.mpr ⟨hF,fun i=> ?_⟩
   obtain⟨G,_,hg⟩:=modTest_zero.mp (hh i)
   exact⟨G,hg⟩)
 rw[physical_dim] at ht
 refine ht.trans (Nat.add_le_add_right ?_ _)
 rw[←hc,←card_univ,←smul_eq_mul,←sum_const]
 exact sum_le_sum fun i _=>h.fee hH (hp i) d n

end Aster71.Banner
end
end

/- AsterBannerCurtail71 -/
section
/-! Lower bound for the space satisfying the contracted constraint. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}

variable{M:Type} [AddCommGroup M][Module k M]

def curtail(U W S:Submodule k M)(g f:M →ₗ[k] M):=
 S⊓LinearMap.ker ((contraction U W g).comp f)

theorem in_curtail(U W S:Submodule k M)(g f:M →ₗ[k] M)(x:M):
  x∈curtail U W S g f↔x∈S∧ ∃y∈W,f x-g y∈U:=by
 rw[curtail,Submodule.mem_inf,LinearMap.mem_ker,LinearMap.comp_apply,contract_zero]

theorem curtail_bound(V U W S:Submodule k M)(g f:M →ₗ[k] M)
  (hv:Module.Finite k (V.map U.mkQ))(hs:Module.Finite k S)
  (hS:∀x∈S,f x∈V)(hw:∀x∈W,g x∈V)(hg:∀x,g x∈U↔x∈U):
  finrank k S+finrank k (W.map U.mkQ)
   ≤ finrank k (V.map U.mkQ)+finrank k (curtail U W S g f):=by
 have hr:=contract_rank V U W S g f hv hS hw hg
 have hf:Module.Finite k (curtail U W S g f):=
  Submodule.finiteDimensional_of_le (inf_le_left:curtail U W S g f≤S)
 have ht:=Contact.cut_dim (V:=S) (W:=curtail U W S g f) ((contraction U W g).comp f)
  (fun _ hx he=>⟨hx,LinearMap.mem_ker.mpr he⟩)
 omega

end Aster71.Banner
end
end

/- AsterBannerArchive71 -/
section
/-! Interpolation on the grid and at the common pole, modulo local multiples. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable{F G H R:Form k}{P Q S:Labels k}{D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
variable{ι:Type}{pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:Labels k →ₗ[k] Labels k}

def archive(pin msg:ι→k)(μ:ι→ℕ)(H:Form k)(D:Polynomial k)
  (π:Labels k →ₗ[k] Labels k)(l a w d n:ℕ):=
 curtail (k:=k) (M:=Labels k) (atPole D a) (rack k l (a-H.totalDegree) (w-Raw.index H))
  (palette l (reserve pin msg μ H a w d n)) (LinearMap.mulLeft k (LC H)) π

theorem in_archive:P∈archive pin msg μ H D π l a w d n↔
  P∈palette l (reserve pin msg μ H a w d n) ∧
   ∃Q∈rack k l (a-H.totalDegree) (w-Raw.index H),π P-LC H*Q∈atPole D a:=by
 unfold archive
 exact in_curtail (M:=Labels k) (atPole D a) (rack k l (a-H.totalDegree) (w-Raw.index H))
  (palette l (reserve pin msg μ H a w d n)) (LinearMap.mulLeft k (LC H)) π P

theorem archive_le:archive pin msg μ H D π l a w d n≤physically k l a w d n:=
 fun _ hp=>palette_mono le_rfl reserve_le (in_archive.mp hp).1

instance finite_archive:Module.Finite k (archive pin msg μ H D π l a w d n):=
 Submodule.finiteDimensional_of_le (K:=k) (V:=Labels k) archive_le

theorem archive_rank(hh:Raw.Atom R H)(hD:0<D.natDegree)
  (ha:H.totalDegree≤a)(hw:Raw.index H≤w)
  (hp:∀P∈rack k l a w,π P∈rack k l a w)
  (pin msg:ι→k)(μ:ι→ℕ)(d n:ℕ):
  (l+1)*finrank k (reserve pin msg μ H a w d n)+
    finrank k (poleImage D l (a-H.totalDegree) (w-Raw.index H) a) ≤
   finrank k (poleImage D l a w a)+finrank k (archive pin msg μ H D π l a w d n):=by
 have hs:= @curtail_bound k _ (Labels k) _ _ (rack k l a w) (atPole D a)
  (rack k l (a-H.totalDegree) (w-Raw.index H)) (palette l (reserve pin msg μ H a w d n))
 have h₁:=hs (LinearMap.mulLeft k (LC H)) π
 have h₂:=h₁ (pole_finite hD l a w a) (palette_finite (l:=l) (V:=reserve pin msg μ H a w d n))
 have h₃:=h₂ (fun P hP=>hp P (palette_mono le_rfl (reserve_le.trans phys_le) hP))
 have h₄:=h₃ (fun P hP=>stretch (H:=H) (full_box.mpr ⟨le_rfl,le_rfl⟩) ha hw hP)
 have h₅:=h₄ (fun P=>pole_cancel (P:=P) (b:=a) hh (Polynomial.ne_zero_of_natDegree_gt hD))
 rw[←palette_dim]
 exact h₅

end Aster71.Banner
end
end

/- AsterBannerMoney71 -/
section
/-! Accounting identity for the two local ranks and the two physical dimensions. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}

open Biv

def credit(l a w b u n L h:ℕ):=
 (l+1)*(n*sizeBox a w+L*sizeBox (a-b) (w-u)+131071*degBox (a-b) (w-u)+
  h*derBox (a-b) (w-u))+h*poleBox (a-b) (w-u)

def debit(l a w b u n h δ c:ℕ):=
 (l+1)*(n*sizeBox (a-b) (w-u)+131071*degBox a w+h*derBox a w+262144*δ+c)+h*poleBox a w

theorem paid(z a n L h δ c x y t s v r C₀ C₁ T₀ T₁ P₀ P₁ E₀ E₁:ℕ)
  (h₁:(n+h*a)*C₀≤x+(131071+h)*T₀)
  (h₂:(n+h*a)*C₁=y+(131071+h)*T₁+L*C₁)
  (h₃:t+h*(z*T₀)=h*(z*(a*C₀+P₀)+E₀))
  (h₄:s+h*(z*T₁)=h*(z*(a*C₁+P₁)+E₁))
  (h₅:x≤262144*δ+v)(h₆:z*v+s≤t+r)
  (h₇:z*(n*C₁+131071*T₀+h*P₀+262144*δ+c)+h*E₀ <
   z*(n*C₀+L*C₁+131071*T₁+h*P₁)+h*E₁):
  z*c+z*y<r:=by
 have hu:=Nat.mul_le_mul_left z (h₁.trans (Nat.add_le_add_right h₅ _))
 have hv:=congrArg (z * ·) h₂
 clear h₁ h₂ h₅
 ring_nf at hu hv h₃ h₄ h₆ h₇ ⊢
 omega

end Aster71.Banner
end
end

/- AsterBannerSurplus71 -/
section
/-! Positive surplus over a prescribed layer budget after charging all global multiples. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable{F G H R:Form k}{P Q S:Labels k}{D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
variable{ι:Type}{pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:Labels k →ₗ[k] Labels k}

open Raw

theorem residual_columns{L:ℕ}(hn:L+131071*(a-b)≤n)(w h:ℕ):
  (n+h*a)*sizeBox (a-b) w =
   columns (a-b) w w (131071+h) (n+h*a-L)+(131071+h)*degBox (a-b) w+L*sizeBox (a-b) w:=by
 have he:(131071+h)*(a-b)≤n+h*a-L:=by
  rw[add_mul]
  have:=Nat.mul_le_mul_left h (Nat.sub_le a b)
  omega
 rw[←linear_exact he,←add_mul,Nat.sub_add_cancel (by omega)]

variable[Fintype ι][CharP k 2130706433]

theorem archive_surplus(hh:Raw.Atom R H)(hD:0<D.natDegree)
  (ha:w≤a)(hw:w-Raw.index H≤a-H.totalDegree)(hl:a≤l)
  (hp:∀P∈rack k l a w,π P∈rack k l a w)
  (hf:∀i,Precision (pin i) (msg i) H (μ i))(hc:Fintype.card ι=262144)
  (hM:Meter H.totalDegree (Raw.index H) a w m e δ)
  (hn:altitude (131071+D.natDegree) H+131071*(a-H.totalDegree)≤n)
  (hg:debit l a w H.totalDegree (Raw.index H) n D.natDegree δ c <
   credit l a w H.totalDegree (Raw.index H) n (altitude (131071+D.natDegree) H) D.natDegree):
  (l+1)*c+(l+1)*columns (a-H.totalDegree) (w-Raw.index H) (w-Raw.index H)
   (131071+D.natDegree) (n+D.natDegree*a-altitude (131071+D.natDegree) H) <
   finrank k (archive pin msg (fun i=>m-e*μ i) H D π l a w (131071+D.natDegree)
    (n+D.natDegree*a)):=by
 let h:=D.natDegree
 let L:=altitude (131071+h) H
 let b:=H.totalDegree
 let u:=Raw.index H
 have h₁:=linear_lower a w (131071+h) (n+h*a)
 have h₂:=residual_columns hn (w-u) h
 have h₃:=full_rank hD ha le_rfl hl
 have h₄:=full_rank hD hw (Nat.sub_le _ _) hl
 have h₅:=reserve_bound hM hh hf hc (131071+h) (n+h*a)
 have h₆:=archive_rank hh hD hM.size hM.width hp pin msg (fun i=>m-e*μ i)
  (131071+h) (n+h*a)
 exact paid (l+1) a n L h δ c _ _ _ _ _ _ (sizeBox a w) (sizeBox (a-b) (w-u))
  (degBox a w) (degBox (a-b) (w-u)) (derBox a w) (derBox (a-b) (w-u))
  (poleBox a w) (poleBox (a-b) (w-u)) h₁ h₂ h₃ h₄ h₅ h₆ hg

end Aster71.Banner
end
end

/- AsterBannerCeiling71 -/
section
/-! Physical height modulo any polynomial multiple of the static equation. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable{F G H R:Form k}{P Q S:Labels k}{D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)

theorem scale_column(D:Polynomial k)(hF:F∈physical k a w w d n)
  (hd:n=0∨D.natDegree+n≤m):cc D*F∈physical k a w w d m:=by
 refine phys_mem.mpr fun x hx=> ?_
 have h:=MvPolynomial.mem_support_iff.mp hx
 rw[MvPolynomial.coeff_C_mul] at h
 obtain⟨hb,hh⟩:=phys_mem.mp hF x (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul h))
 refine⟨hb,?_⟩
 rw[MvPolynomial.coeff_C_mul]
 have:=Polynomial.natDegree_mul_le (p:=D) (q:=F.coeff x)
 omega

theorem scale_palette(D:Polynomial k)(hP:P∈physically k l a w d n)
  (hd:n=0∨D.natDegree+n≤m):LC (cc D)*P∈physically k l a w d m:=by
 obtain⟨h₁,h₂⟩:=mem_palette.mp hP
 refine mem_palette.mpr ⟨(Polynomial.natDegree_C_mul_le ..).trans h₁,fun i=> ?_⟩
 rw[Polynomial.coeff_C_mul]
 exact scale_column _ (h₂ i) hd

def ceiling(H:Form k)(l a w d n:ℕ):Submodule k (Labels k):=
 physically k l a w d n⊔(Ideal.span {LC H}).restrictScalars k

theorem in_ceiling:P∈ceiling H l a w d n↔
  ∃Q∈physically k l a w d n,LC H∣P-Q:=by
 rw[ceiling,Submodule.mem_sup]
 constructor
 · rintro ⟨Q,hQ,R,hR,rfl⟩
   exact⟨Q,hQ,by rw[add_sub_cancel_left Q R];exact Ideal.mem_span_singleton.mp hR⟩
 rintro ⟨Q,hQ,h⟩
 exact⟨Q,hQ,P-Q,Ideal.mem_span_singleton.mpr h,add_sub_cancel Q P⟩

theorem scale_ceiling(D:Polynomial k)(hP:P∈ceiling H l a w d n)
  (hd:n=0∨D.natDegree+n≤m):LC (cc D)*P∈ceiling H l a w d m:=by
 obtain⟨Q,hQ,h⟩:=in_ceiling.mp hP
 refine in_ceiling.mpr ⟨_,scale_palette D hQ hd,?_⟩
 rw[←mul_sub (LC (cc D)) P Q]
 exact dvd_mul_of_dvd_right h _

theorem ceiling_mono(hn:n≤m):ceiling H l a w d n≤ceiling H l a w d m:=by
 intro P hP
 simpa only[map_one,one_mul] using scale_ceiling (m:=m) 1 hP (Or.inr (by simpa))

end Aster71.Banner
end
end

/- AsterBannerRetain71 -/
section
/-! The filtration at infinity using one cleared denominator, valid for every order even above the physical ceiling. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable{F G H R:Form k}{P Q S:Labels k}{D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)

variable{A B:Polynomial k}

def retain(H:Form k)(l a w d n r:ℕ):Submodule k (Labels k) where
 carrier:={P | ∃A:Polynomial k,A≠0∧LC (cc A)*P∈ceiling H l a w d (A.natDegree+n-r)}
 zero_mem':=⟨1,one_ne_zero,by rw[mul_zero];exact zero_mem _⟩
 add_mem':=by
  rintro P Q ⟨A,hA,hP⟩ ⟨B,hB,hQ⟩
  refine⟨A*B,mul_ne_zero hA hB,?_⟩
  rw[Polynomial.natDegree_mul hA hB,map_mul,map_mul,mul_add,
   mul_comm (LC (cc A)) (LC (cc B)),mul_assoc,mul_comm (LC (cc B)) (LC (cc A)),mul_assoc]
  exact Submodule.add_mem _ (scale_ceiling B hP (by omega)) (scale_ceiling A hQ (by omega))
 smul_mem':=by
  rintro c P ⟨A,hA,hP⟩
  refine⟨A,hA,?_⟩
  rw[mul_smul_comm c (LC (cc A)) P]
  exact Submodule.smul_mem _ _ hP


theorem retain_begin:physically k l a w d n≤retain H l a w d n 0:=by
 intro P hP
 refine⟨1,one_ne_zero,?_⟩
 rw[map_one,map_one,one_mul,Polynomial.natDegree_one,zero_add,Nat.sub_zero]
 exact in_ceiling.mpr ⟨P,hP,by rw[sub_self P];exact dvd_zero _⟩

theorem retain_mono(hs:s≤r):retain H l a w d n r≤retain H l a w d n s:=by
 rintro P ⟨A,hA,hP⟩
 exact⟨A,hA,ceiling_mono (by omega) hP⟩

theorem retain_multiple(hp:LC H∣P):P∈retain H l a w d n r:=by
 refine⟨1,one_ne_zero,?_⟩
 rw[map_one,map_one,one_mul]
 exact in_ceiling.mpr ⟨0,zero_mem _,by rw[sub_zero P];exact hp⟩

theorem retain_scale(hP:P∈retain H l a w d n r)(he:B.natDegree+n+s≤ m+r):
  LC (cc B)*P∈retain H l a w d m s:=by
 obtain⟨A,hA,h⟩:=hP
 refine⟨A,hA,?_⟩
 rw[mul_left_comm (LC (cc A)) (LC (cc B))]
 exact scale_ceiling B h (by omega)

theorem retain_cancel(hB:B≠0)
  (hp:LC (cc B)*P∈retain H l a w d (n+B.natDegree) r):
  P∈retain H l a w d n r:=by
 obtain⟨A,hA,h⟩:=hp
 refine⟨A*B,mul_ne_zero hA hB,?_⟩
 rw[map_mul,map_mul,mul_assoc,Polynomial.natDegree_mul hA hB,
  show A.natDegree+B.natDegree+n=A.natDegree+(n+B.natDegree) by omega]
 exact h

end Aster71.Banner
end
end

/- AsterBannerLower71 -/
section
/-! The top physical coefficient of a polynomial scalar after a common degree shift. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable{F G H R:Form k}{P Q S:Labels k}{D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)

variable{A:Polynomial k}

def lower(m:ℕ)(A:Polynomial k):=
 Polynomial.C (A.coeff m)*Polynomial.X^m-A

theorem lower_degree(ha:A.natDegree≤m)(hz:lower m A≠0):
  (lower m A).natDegree<m:=by
 have hb:(lower m A).natDegree≤ m:=by
  refine Polynomial.natDegree_sub_le _ _ |>.trans (max_le ?_ ha)
  exact(Polynomial.natDegree_C_mul_le ..).trans (Polynomial.natDegree_X_pow (R:=k) m).le
 refine lt_of_le_of_ne hb fun he=> ?_
 have hc:(lower m A).coeff m=0:=by
  rw[lower,Polynomial.coeff_sub,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow_self,
   mul_one,sub_self]
 apply Polynomial.leadingCoeff_ne_zero.mpr hz
 rw[←Polynomial.coeff_natDegree,he,hc]

theorem label_smul(β:k)(P:Labels k):
  β•P=LC (cc (Polynomial.C β))*P:=by
 apply AddMonoidAlgebra.ext
 apply Finsupp.ext
 intro i
 rw[AddMonoidAlgebra.coeff_smul_apply,Polynomial.coeff_C_mul,inner_smul]

theorem lower_eq(A:Polynomial k)(m:ℕ)(P:Labels k):
  LC (cc (Polynomial.X^m))*(A.coeff m•P) =
   LC (cc (lower m A))*P+LC (cc A)*P:=by
 rw[label_smul,←mul_assoc,←add_mul,←map_add,←map_add,lower,sub_add_cancel,
  mul_comm (Polynomial.C _),map_mul,map_mul]

theorem retain_lower(ha:A.natDegree≤m)(hp:P∈retain H l a w d n r):
  LC (cc (lower m A))*P∈retain H l a w d (n+m) (r+1):=by
 by_cases hz:lower m A=0
 · rw[hz,map_zero,map_zero,zero_mul]
   exact zero_mem _
 have:=lower_degree ha hz
 exact retain_scale hp (by omega)

end Aster71.Banner
end
end

/- AsterBannerIndependent71 -/
section
/-! A relation over the fraction field would lower at least one physical leading coefficient. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable{F G H R:Form k}{P Q S:Labels k}{D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)

variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

variable{ι:Type} [Fintype ι]{p₀:ι→ Labels k}

theorem lower_combination(hP:∀i,p₀ i∈retain H l a w d n r)(A:ι→ Polynomial k)
  (hm:∀i,(A i).natDegree≤m)(hh:LC H∣ ∑i,LC (cc (A i))*p₀ i):
  ∑i,(A i).coeff m•p₀ i∈retain H l a w d n (r+1):=by
 apply retain_cancel (pow_ne_zero m (Polynomial.X_ne_zero (R:=k)))
 rw[Polynomial.natDegree_X_pow,mul_sum]
 simp_rw [lower_eq]
 rw[sum_add_distrib]
 exact Submodule.add_mem _ (Submodule.sum_mem _ fun i _=>retain_lower (hm i) (hP i))
  (retain_multiple hh)

theorem retain_relation(hP:∀i,p₀ i∈retain H l a w d n r)
  (hi:∀c:ι→k,∑i,c i•p₀ i∈retain H l a w d n (r+1)→ ∀i,c i=0)
  (A:ι→ Polynomial k)(hh:LC H∣ ∑i,LC (cc (A i))*p₀ i)(i:ι):A i=0:=by
 by_contra he
 let S:=Finset.univ.filter (fun j=>A j≠0)
 obtain⟨j,hj,hmax⟩:=exists_max_image S (fun j=>(A j).natDegree)
  ⟨i,mem_filter.mpr ⟨mem_univ _,he⟩⟩
 have hle (i:ι):(A i).natDegree≤(A j).natDegree:=by
  by_cases h:A i=0
  · rw[h,Polynomial.natDegree_zero]
    exact Nat.zero_le _
  exact hmax i (mem_filter.mpr ⟨mem_univ _,h⟩)
 apply Polynomial.leadingCoeff_ne_zero.mpr (mem_filter.mp hj).2
 rw[←Polynomial.coeff_natDegree]
 exact hi (fun i=>(A i).coeff (A j).natDegree) (lower_combination hP A hle hh) j

variable{M:Type} [AddCommGroup M][Module E M]{z:ι→M}

theorem retain_independent(hP:∀i,p₀ i∈retain H l a w d n r)
  (hi:∀c:ι→k,∑i,c i•p₀ i∈retain H l a w d n (r+1)→ ∀i,c i=0)
  (hZ:∀A:ι→ Polynomial k,∑i,ν (A i)•z i=0→ LC H∣ ∑i,LC (cc (A i))*p₀ i):
  LinearIndependent E z:=by
 rw[Fintype.linearIndependent_iff]
 intro c hc i
 obtain⟨q,hq,A,hA⟩:=clear_scalar (E:=k) c
 have hh: ∑i,ν (A i)•z i=0:=by
  simp_rw [hA,mul_smul,←Finset.smul_sum,hc,smul_zero]
 have he:=retain_relation hP hi A (hZ A hh) i
 exact(mul_eq_zero.mp ((hA i).symm.trans (by rw[he,map_zero]))).resolve_left hq

end Aster71.Banner
end
end

/- AsterBannerGap71 -/
section
/-! Independent representatives for a single layer of an arbitrary pair of subspaces. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}

variable{M:Type} [AddCommGroup M][Module k M]

theorem gap(V W:Submodule k M)(hv:Module.Finite k V):
  ∃t:ℕ,finrank k V=t+finrank k (V⊓W:Submodule k M)∧ ∃z:Fin t→M,
   (∀i,z i∈V)∧(∀c:Fin t→k,∑i,c i•z i∈W→ ∀i,c i=0):=by
 let S:=V.map W.mkQ
 let B:=Module.finBasis k S
 have hm (i:Fin (finrank k S)):∃x∈V,W.mkQ x=(B i).val:=(B i).property
 choose z hz he using hm
 refine⟨finrank k S,(image_kernel V W).symm,z,hz,?_⟩
 have hi:LinearIndependent k (fun i=>W.mkQ (z i)):=by
  simp_rw [he]
  exact B.linearIndependent.map' S.subtype (LinearMap.ker_eq_bot.mpr S.subtype_injective)
 intro c hc
 have hh:W.mkQ (∑i,c i•z i)=0:=by
  rw[←LinearMap.mem_ker,Submodule.ker_mkQ]
  exact hc
 simp_rw [map_sum,map_smul] at hh
 exact Fintype.linearIndependent_iff.mp hi c hh

end Aster71.Banner
end
end

/- AsterBannerLayer71 -/
section
/-! Comparison of one quotient-height step with rational-function dimension. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable{F G H R:Form k}{P Q S:Labels k}{D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)

variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
variable{M:Type} [AddCommGroup M][Module E M]{z:Labels k→M}
 {V:Submodule k (Labels k)}{bill:ℕ→ℕ}

def faithful(H:Form k)(E:Type)[Field E][Algebra (Polynomial k) E]
  {M:Type} [AddCommGroup M][Module E M](z:Labels k→M):=
 ∀(t:ℕ) (p:Fin t→ Labels k) (A:Fin t→ Polynomial k),
  ∑i,algebraMap (Polynomial k) E (A i)•z (p i)=0 →
   LC H∣ ∑i,LC (cc (A i))*p i

def layer(V:Submodule k (Labels k))(H:Form k)(l a w d n r:ℕ):=
 V⊓retain H l a w d n r

instance layer_finite [Module.Finite k V]:Module.Finite k (layer V H l a w d n r):=
 Submodule.finiteDimensional_of_le (K:=k) (V:=Labels k)
  (inf_le_left:layer V H l a w d n r≤V)

theorem layer_start(hv:V≤physically k l a w d n):layer V H l a w d n 0=V:=
 inf_eq_left.mpr (hv.trans retain_begin)

theorem layer_gap[Module.Finite k V](hz:faithful H E z)(l a w d n r:ℕ):
  ∃t:ℕ,finrank k (layer V H l a w d n r)=t+finrank k (layer V H l a w d n (r+1)) ∧
   ∃p:Fin t→ Labels k,(∀i,p i∈layer V H l a w d n r) ∧
    LinearIndependent E (fun i=>z (p i)):=by
 obtain⟨t,ht,p,hp,hi⟩:=gap (M:=Labels k) (k:=k) (layer V H l a w d n r)
  (retain H l a w d n (r+1)) layer_finite
 refine⟨t,?_,p,hp,retain_independent (p₀:=p) (fun i=>(hp i).2) hi (hz t p)⟩
 unfold layer at ht ⊢
 rw[inf_assoc,inf_eq_right.mpr (retain_mono (Nat.le_succ r))] at ht
 exact ht

theorem layer_stop(hv:V≤physically k l a w d n)
  (hh:∀P∈layer V H l a w d n r,LC H∣P):
  finrank k (layer V H l a w d n r)≤(l+1)*columns (a-H.totalDegree)
   (w-Raw.index H) (w-Raw.index H) d (n-Raw.altitude d H):=by
 have he:layer V H l a w d n r≤palette l (multiple H a w d n):=by
  intro P hP
  obtain⟨hd,hf⟩:=mem_palette.mp (hv hP.1)
  have ht:=(Polynomial.C_dvd_iff_dvd_coeff H P).mp (hh P hP)
  exact mem_palette.mpr ⟨hd,fun i=>factor_physical (hf i) (ht i)⟩
 refine(Submodule.finrank_mono (R:=k) (M:=Labels k) he).trans ?_
 rw[palette_dim]
 exact Nat.mul_le_mul_left _ (multiple_dim ..)

end Aster71.Banner
end
end

/- AsterBannerBill71 -/
section
/-! Summing rational ranks independently of any height denominators. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable{F G H R:Form k}{P Q S:Labels k}{D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)

variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
variable{M:Type} [AddCommGroup M][Module E M]{z:Labels k→M}
 {V:Submodule k (Labels k)}{bill:ℕ→ℕ}

def layerLimit(E:Type)[Field E]{M:Type} [AddCommGroup M][Module E M]
  (z:Labels k→M)(V:Submodule k (Labels k))(c:ℕ):=
 ∀t:ℕ,∀p:Fin t→ Labels k,(∀i,p i∈V)→ LinearIndependent E (fun i=>z (p i))→t≤c

theorem layer_bill[Module.Finite k V](hz:faithful H E z)
  (hh:∀r< m,layerLimit E z (layer V H l a w d n r) (bill r)):
  finrank k (layer V H l a w d n 0)≤(∑r∈range m,bill r)+finrank k (layer V H l a w d n m):=by
 induction m with
 | zero=>rw[sum_range_zero,zero_add]
 | succ m ih=>
  obtain⟨t,ht,p,hp,hi⟩:=layer_gap (V:=V) hz l a w d n m
  have h₁:=hh m (Nat.lt_succ_self m) t p hp hi
  have h₂:=ih (fun r hr=>hh r (Nat.lt_succ_of_lt hr))
  rw[sum_range_succ]
  omega

theorem layer_due[Module.Finite k V](hz:faithful H E z)
  (hv:V≤physically k l a w d n)
  (hh:∀r< m,layerLimit E z (layer V H l a w d n r) (bill r))
  (he:∀P∈layer V H l a w d n m,LC H∣P)(hg: ∑r∈range m,bill r≤(l+1)*c):
  finrank k V≤(l+1)*c+(l+1)*columns (a-H.totalDegree) (w-Raw.index H)
   (w-Raw.index H) d (n-Raw.altitude d H):=by
 have hb:=layer_bill hz hh
 rw[layer_start hv] at hb
 exact hb.trans (Nat.add_le_add hg (layer_stop hv he))

end Aster71.Banner
end
end

/- AsterBannerSlices71 -/
section
/-! A second filtration by the last two jet variables. Thresholds may be nonmonotone. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
variable{E M:Type} [Field E][AddCommGroup M][Module E M]
 {U V W:Submodule E M}{cap:ℕ→ Submodule E M}{μ bdr:ℕ→ℕ}

theorem slice_cost(h:V≤W)(U:Submodule E M)(hw:Module.Finite E W)
  (hg:finrank E W=finrank E V+n):
  finrank E (U⊓W:Submodule E M)≤finrank E (U⊓V:Submodule E M)+n:=by
 have h₁:Module.Finite E (U⊓W:Submodule E M):=
  Submodule.finiteDimensional_of_le (inf_le_right:U⊓W≤W)
 have h₂:Module.Finite E V:=Submodule.finiteDimensional_of_le h
 have hh:=Submodule.finrank_sup_add_finrank_inf_eq (U⊓W) V
 rw[inf_assoc,inf_eq_right.mpr h] at hh
 have hh':=Submodule.finrank_mono (sup_le (inf_le_right:U⊓W≤W) h)
 omega

theorem slice_bound(h₀:cap 0=⊥)(hc:Monotone cap)
  (hf:∀t,Module.Finite E (cap t))(hm:∀t≤w,finrank E (cap (t+1))=finrank E (cap t)+μ t)
  (hr:∀t≤w,bdr t≤r→Disjoint U (cap (t+1))):
  finrank E (U⊓cap (w+1):Submodule E M) ≤
   ∑t∈range (w+1),if r<bdr t then μ t else 0:=by
 have hh (n:ℕ) (hn:n≤w+1):
   finrank E (U⊓cap n:Submodule E M)≤ ∑t∈range n,if r<bdr t then μ t else 0:=by
  induction n with
  | zero=>rw[h₀,inf_bot_eq,finrank_bot,sum_range_zero]
  | succ n ih=>
   rw[sum_range_succ]
   split
   · exact(slice_cost (hc (Nat.le_succ n)) U (hf _) (hm n (by omega))).trans
      (Nat.add_le_add_right (ih (by omega)) _)
   rw[disjoint_iff.mp (hr n (by omega) (by omega)),finrank_bot]
   exact Nat.zero_le _
 exact hh _ le_rfl

def due(w:ℕ)(μ bdr:ℕ→ℕ)(r:ℕ):=
 ∑t∈range (w+1),if r<bdr t then μ t else 0

theorem due_total(w m:ℕ)(μ bdr:ℕ→ℕ):
  ∑r∈range m,due w μ bdr r≤ ∑t∈range (w+1),μ t*bdr t:=by
 unfold due
 rw[sum_comm]
 refine sum_le_sum fun t _=> ?_
 rw[←sum_filter,sum_const,smul_eq_mul,mul_comm]
 apply Nat.mul_le_mul_left
 apply le_trans _ (card_range (bdr t)).le
 exact card_le_card fun r hr=>mem_range.mpr (mem_filter.mp hr).2

end Aster71.Banner
end
end

/- AsterBannerFleet71 -/
section
/-! At each height, pass to the full rational span of the admissible labels. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable{F G H R:Form k}{P Q S:Labels k}{D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)

variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
variable{M:Type} [AddCommGroup M][Module E M]{z:Labels k→M}
 {V:Submodule k (Labels k)}{bill:ℕ→ℕ}

variable{cap:ℕ→ Submodule E M}{μ bdr:ℕ→ℕ}

def fleet(E:Type)[Field E]{M:Type} [AddCommGroup M][Module E M]
  (z:Labels k→M)(V:Submodule k (Labels k)):=Submodule.span E (z '' (V:Set (Labels k)))

theorem enters(hP:P∈V):z P∈fleet E z V:=Submodule.subset_span ⟨P,hP,rfl⟩

theorem slower(hs:s≤r):fleet E z (layer V H l a w d n r)≤fleet E z (layer V H l a w d n s):=
 Submodule.span_mono (Set.image_mono fun _ h=>⟨h.1,retain_mono hs h.2⟩)

theorem fleet_le(hc:∀P∈V,z P∈cap (w+1))(H:Form k)(l a d n r:ℕ):
  fleet E z (layer V H l a w d n r)≤cap (w+1):=by
 apply Submodule.span_le.mpr
 rintro _ ⟨P,hP,rfl⟩
 exact hc P hP.1

theorem zero_factor(hz:faithful H E z)(he:z P=0):LC H∣P:=by
 have hx:=hz 1 (fun _=>P) (fun _=>1) (by simp[he])
 simpa using hx

theorem fleet_limit(h₀:cap 0=⊥)(hc:Monotone cap)
  (hf:∀t,Module.Finite E (cap t))(hm:∀t≤w,finrank E (cap (t+1))=finrank E (cap t)+μ t)
  (hv:∀P∈V,z P∈cap (w+1))
  (hr:∀t≤w,Disjoint (fleet E z (layer V H l a w d n (bdr t))) (cap (t+1)))(r:ℕ):
  layerLimit E z (layer V H l a w d n r) (due w μ bdr r):=by
 intro t p hp hi
 let U:=fleet E z (layer V H l a w d n r)
 have he:=fleet_le hv H l a d n r
 have hU:Module.Finite E U:=by
  have:=hf (w+1)
  exact Submodule.finiteDimensional_of_le he
 have hx:Submodule.span E (Set.range fun i=>z (p i))≤U:=by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact enters (hp i)
 have ht:=Submodule.finrank_mono hx
 rw[finrank_span_eq_card hi,Fintype.card_fin] at ht
 have hb:=slice_bound (U:=U) (bdr:=bdr) (r:=r) h₀ hc hf hm
  (fun i hi hs=>(hr i hi).mono_left (slower hs))
 rw[inf_eq_left.mpr he] at hb
 exact ht.trans hb

end Aster71.Banner
end
end

/- AsterBannerSieve71 -/
section
/-! One last-two index must contain a nonzero class with the prescribed physical multiplicity. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable{F G H R:Form k}{P Q S:Labels k}{D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)

variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
variable{M:Type} [AddCommGroup M][Module E M]{z:Labels k→M}
 {V:Submodule k (Labels k)}{bill:ℕ→ℕ}

variable{cap:ℕ→ Submodule E M}{μ bdr:ℕ→ℕ}

theorem sieve[Module.Finite k V](hz:faithful H E z)(hv:V≤physically k l a w d n)
  (h₀:cap 0=⊥)(hc:Monotone cap)
  (hf:∀t,Module.Finite E (cap t))(hm:∀t≤w,finrank E (cap (t+1))=finrank E (cap t)+(l+1)*μ t)
  (hV:∀P∈V,z P∈cap (w+1))
  (hg: ∑t∈range (w+1),μ t*bdr t≤c)
  (hp:(l+1)*c+(l+1)*columns (a-H.totalDegree) (w-Raw.index H)
   (w-Raw.index H) d (n-Raw.altitude d H)<finrank k V):
  ∃t≤w,∃y∈fleet E z (layer V H l a w d n (bdr t)),y∈cap (t+1)∧y≠0:=by
 by_contra! hx
 have hr:∀t≤w,Disjoint (fleet E z (layer V H l a w d n (bdr t))) (cap (t+1)):=
  fun t ht=>Submodule.disjoint_def.mpr (hx t ht)
 have hs:∀P∈layer V H l a w d n (bdr w),LC H∣P:=
  fun P hP=>zero_factor hz (hx w le_rfl _ (enters hP) (hV P hP.1))
 have hh: ∑r∈range (bdr w),due w (fun t=>(l+1)*μ t) bdr r≤(l+1)*c:=by
  apply(due_total ..).trans
  simp_rw [Nat.mul_assoc]
  rw[←mul_sum]
  exact Nat.mul_le_mul_left _ hg
 exact hp.not_ge (layer_due hz hv (fun r _=>fleet_limit h₀ hc hf hm hV hr r) hs hh)

end Aster71.Banner
end
end

/- AsterBannerTailBox71 -/
section
/-! The extra grading restricted to the second and third derivatives. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}

open Contact Biv MvPolynomial Census Koala73.Geometry Koala73.Loom
local notation "Coord" => Fin 4
variable{E L:Type} [Field E][Field L][Algebra E L]
 {φ:MvPolynomial Coord E →ₐ[E] L}{x:Shape}
 {F G H:MvPolynomial Coord E}

def scale(i:Coord):=if 2≤ i.val then i.val else 0

def tail(x:Shape):=Finsupp.weight scale x

theorem tail_eq(x:Shape):tail x=2*x 2+3*x 3:=by
 rw[tail,Finsupp.weight_eq_sum]
 simp[Fin.sum_univ_succ,smul_eq_mul,scale]
 omega

def width(F:MvPolynomial Coord E):=weightedTotalDegree scale F

theorem width_bound(F:MvPolynomial Coord E):width F≤ idx F:=by
 refine cap_equiv.mpr fun x hx=> ?_
 have hh:ord x≤ idx F:=highest Fin.val F _ hx
 change tail x≤_
 rw[tail_eq]
 rw[ord_eq] at hh
 omega

def strip(a w r:ℕ):=(Contact.entries a w w).filter (fun x=>tail x<r)

def tailBox(E:Type)[Field E](a w r:ℕ):=
 restrictSupport E (↑(strip a w r):Set Shape)

theorem strip_mem:x∈strip a w r↔x.degree≤a∧ord x≤w∧tail x<r:=by
 rw[strip,mem_filter,entry,ord_eq]
 omega

theorem tail_mem:F∈tailBox E a w r↔ ∀x∈F.support,x∈strip a w r:=
 mem_restrictSupport_iff E

theorem tail_mono(a w:ℕ):Monotone (tailBox E a w):=by
 intro r s hrs F hF
 refine tail_mem.mpr fun x hx=> ?_
 obtain⟨hx,hh,ht⟩:=strip_mem.mp (tail_mem.mp hF x hx)
 exact strip_mem.mpr ⟨hx,hh,ht.trans_le hrs⟩

theorem tail_iff(hn:F≠0):F∈tailBox E a w r↔
  F.totalDegree≤a∧idx F≤w∧width F<r:=by
 rw[tail_mem]
 constructor
 · intro h
   obtain⟨x,hx,hg⟩:=F.support.exists_mem_eq_sup (support_nonempty.mpr hn)
    (fun y=>Finsupp.weight scale y)
   refine⟨Finset.sup_le fun x hx=>(strip_mem.mp (h x hx)).1,
    Finset.sup_le fun x hx=>(strip_mem.mp (h x hx)).2.1,?_⟩
   rw[width,weightedTotalDegree,hg]
   exact(strip_mem.mp (h x hx)).2.2
 rintro ⟨ha,hw,hr⟩ x hx
 exact strip_mem.mpr ⟨(le_totalDegree hx).trans ha,(highest Fin.val F _ hx).trans hw,
  (highest scale F _ hx).trans_lt hr⟩

instance tail_finite_space:Module.Finite E (tailBox E a w r):=
 Module.Finite.of_basis (basisRestrictSupport E _)

theorem tail_size(E:Type)[Field E](a w r:ℕ):
  finrank E (tailBox E a w r)=(strip a w r).card:=by
 rw[tailBox,finrank_eq_card_basis (basisRestrictSupport E _)]
 exact Fintype.card_coe _

end Aster71.Banner
end
end

/- AsterBannerTailLaw71 -/
section
/-! Principal kernel of the extra index filtration and its exact cost. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}

open Contact Biv MvPolynomial Census Koala73.Geometry Koala73.Loom
local notation "Coord" => Fin 4
variable{E L:Type} [Field E][Field L][Algebra E L]
 {φ:MvPolynomial Coord E →ₐ[E] L}{x:Shape}
 {F G H:MvPolynomial Coord E}

def principal(φ:MvPolynomial Coord E →ₐ[E] L)(H:MvPolynomial Coord E):=
 ∀F,φ F=0↔H∣F

def residualTail(H:MvPolynomial Coord E)(a w r:ℕ):=
 tailBox E (a-H.totalDegree) (w-idx H) (r-width H)

def tailView(φ:MvPolynomial Coord E →ₐ[E] L)(a w r:ℕ):=
 (tailBox E a w r).map φ.toLinearMap

instance view_finite:Module.Finite E (tailView φ a w r):=by
 unfold tailView
 infer_instance

theorem tail_product(hh:H≠0)(hb:H.totalDegree≤a)(hu:idx H≤w):
  H*F∈tailBox E a w r↔F∈residualTail H a w r:=by
 by_cases he:F=0
 · rw[he,mul_zero]
   exact iff_of_true (zero_mem _) (zero_mem _)
 rw[tail_iff (mul_ne_zero hh he),residualTail,tail_iff he,totalDegree_mul_of_isDomain hh he,
  idx,width,weight_mul _ hh he,weight_mul _ hh he]
 unfold idx width at *
 omega

theorem tail_kernel(hp:principal φ H)(hh:H≠0)(hb:H.totalDegree≤a)(hu:idx H≤w)
  (r:ℕ):tailBox E a w r⊓LinearMap.ker φ.toLinearMap =
   (residualTail H a w r).map (LinearMap.mulLeft E H):=by
 ext F
 rw[Submodule.mem_inf,LinearMap.mem_ker]
 change F∈tailBox E a w r∧φ F=0↔_
 rw[hp F]
 constructor
 · rintro ⟨hF,G,rfl⟩
   exact⟨G,(tail_product hh hb hu).mp hF,rfl⟩
 rintro ⟨G,hG,rfl⟩
 exact⟨(tail_product hh hb hu).mpr hG,dvd_mul_right _ G⟩

theorem tail_rank_sum(hp:principal φ H)(hh:H≠0)(hb:H.totalDegree≤a)(hu:idx H≤w)
  (r:ℕ):finrank E (tailView φ a w r)+(strip (a-H.totalDegree) (w-idx H) (r-width H)).card =
   (strip a w r).card:=by
 have hx:Function.Injective (LinearMap.mulLeft E H):=fun _ _ he=>mul_left_cancel₀ hh he
 have hg:=(φ.toLinearMap.domRestrict (tailBox E a w r)).finrank_range_add_finrank_ker
 rw[LinearMap.range_domRestrict,LinearMap.ker_domRestrict,←Submodule.finrank_map_subtype_eq,
  Submodule.map_comap_eq,Submodule.range_subtype,tail_kernel hp hh hb hu,inj_map_dim _ hx,
  residualTail,tail_size,tail_size] at hg
 exact hg

end Aster71.Banner
end
end

end
end
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
section
set_option autoImplicit false
set_option linter.unusedSectionVars false

/- AsterBannerTailRows71 -/
section
/-! Increment in the quotient, expressed by shifted rows of the two boxes. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}

open Contact Biv MvPolynomial Census Koala73.Geometry Koala73.Loom
local notation "Coord" => Fin 4
variable{E L:Type} [Field E][Field L][Algebra E L]
 {φ:MvPolynomial Coord E →ₐ[E] L}{x:Shape}
 {F G H:MvPolynomial Coord E}

def row(a w q t:ℕ):=(Contact.entries a w w).filter (fun x=>tail x+q=t)

theorem row_split(a w q t:ℕ):
  (strip a w (t+1-q)).card=(strip a w (t-q)).card+(row a w q t).card:=by
 have he:strip a w (t+1-q)=strip a w (t-q) ∪ row a w q t:=by
  ext x
  by_cases hx:x∈Contact.entries a w w<;>simp[row,strip,hx]<;>omega
 rw[he,card_union_of_disjoint]
 rw[disjoint_left]
 intro x hx hx'
 have h₁:=(mem_filter.mp hx).2
 have h₂:=(mem_filter.mp hx').2
 omega

theorem view_mono(φ:MvPolynomial Coord E →ₐ[E] L)(a w:ℕ):
  Monotone (tailView φ a w):=
 fun _ _ hrs=>Submodule.map_mono (tail_mono a w hrs)

theorem view_start(φ:MvPolynomial Coord E →ₐ[E] L)(a w:ℕ):
  tailView φ a w 0=⊥ := by
 apply eq_bot_iff.mpr
 rintro _ ⟨F,hF,rfl⟩
 have hz:F=0:=by
  by_contra he
  exact Nat.not_lt_zero _ ((tail_iff he).mp hF).2.2
 rw[hz,map_zero]
 exact zero_mem _

def increment(a w b u q t:ℕ):=(row a w 0 t).card-(row (a-b) (w-u) q t).card

theorem view_increment(hp:principal φ H)(hh:H≠0)(hb:H.totalDegree≤a)
  (hu:idx H≤w)(t:ℕ):
  finrank E (tailView φ a w (t+1))=finrank E (tailView φ a w t)+
   increment a w H.totalDegree (idx H) (width H) t ∧
  (row (a-H.totalDegree) (w-idx H) (width H) t).card≤(row a w 0 t).card:=by
 have hm:=Submodule.finrank_mono (view_mono φ a w (Nat.le_succ t))
 rw[Nat.succ_eq_add_one] at hm
 have h₁:=tail_rank_sum hp hh hb hu t
 have h₂:=tail_rank_sum hp hh hb hu (t+1)
 have he:=row_split a w 0 t
 rw[Nat.sub_zero,Nat.sub_zero] at he
 rw[row_split,he] at h₂
 unfold increment
 omega

def roof(φ:MvPolynomial Coord E →ₐ[E] L)(l a w t:ℕ):=
 palette l (tailView φ a w t)

theorem roof_mono(φ:MvPolynomial Coord E →ₐ[E] L)(l a w:ℕ):
  Monotone (roof φ l a w):=fun _ _ ht=>palette_mono le_rfl (view_mono φ a w ht)

theorem roof_start(φ:MvPolynomial Coord E →ₐ[E] L)(l a w:ℕ):roof φ l a w 0=⊥ := by
 apply eq_bot_iff.mpr
 intro P hP
 rw[Submodule.mem_bot]
 rw[roof,view_start] at hP
 apply AddMonoidAlgebra.ext
 apply Finsupp.ext
 intro i
 rw[Polynomial.coeff_zero]
 exact(mem_palette.mp hP).2 i

instance roof_finite:Module.Finite E (roof φ l a w t):=palette_finite

theorem roof_increment(hp:principal φ H)(hh:H≠0)(hb:H.totalDegree≤a)
  (hu:idx H≤w)(l t:ℕ):
  finrank E (roof φ l a w (t+1))=finrank E (roof φ l a w t)+
   (l+1)*increment a w H.totalDegree (idx H) (width H) t:=by
 rw[roof,roof,palette_dim,palette_dim,(view_increment hp hh hb hu t).1,mul_add]

end Aster71.Banner
end
end

/- AsterBannerProjection71 -/
section
/-! Evaluate label coefficients on the function field of the prime hypersurface. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable{F G H R:Form k}{P Q S:Labels k}{D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)

variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open Census Koala73.Geometry Koala73.Loom
variable{L:Type} [Field L][Algebra E L]{φ:MvPolynomial Coord E →ₐ[E] L}

def castJet(k:Type)[Field k]{E L:Type} [Field E][Field L][Algebra E L]
  [Algebra (Polynomial k) E](φ:MvPolynomial Coord E →ₐ[E] L):Form k →+* L:=
 φ.toRingHom.comp (MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E))

def project(k:Type)[Field k]{E L:Type} [Field E][Field L][Algebra E L]
  [Algebra (Polynomial k) E](φ:MvPolynomial Coord E →ₐ[E] L):Labels k →+* Polynomial L:=
 Polynomial.mapRingHom (castJet k φ)

theorem project_coeff(P:Labels k)(φ:MvPolynomial Coord E →ₐ[E] L)(i:ℕ):
  (project k φ P).coeff i=φ (toE (P.coeff i)):=Polynomial.coeff_map (p:=P) (castJet k φ) i

theorem project_zero(hp:principal φ (toE H))(hh:Raw.Atom R H):
  project k φ P=0↔LC H∣P:=by
 rw[Polynomial.C_dvd_iff_dvd_coeff]
 constructor
 · intro he i
   rw[←Raw.local_dvd (E:=E) hh.prime hh.degree_pos,←hp,←project_coeff,he,Polynomial.coeff_zero]
 intro he
 apply AddMonoidAlgebra.ext
 apply Finsupp.ext
 intro i
 rw[project_coeff,Polynomial.coeff_zero,hp,Raw.local_dvd hh.prime hh.degree_pos]
 exact he i

theorem project_constant(φ:MvPolynomial Coord E →ₐ[E] L)(A:Polynomial k):
  project k φ (LC (cc A))=algebraMap E (Polynomial L) (ν A):=by
 change (LC (cc A)).map (castJet k φ)=_
 rw[Polynomial.map_C,castJet,RingHom.comp_apply,MvPolynomial.map_C]
 exact congrArg Polynomial.C (φ.commutes (ν A))

theorem project_faithful(hp:principal φ (toE H))(hh:Raw.Atom R H):
  faithful H E (project k φ):=by
 intro t p A h
 rw[←project_zero hp hh,map_sum]
 refine Eq.trans (sum_congr rfl fun i _=> ?_) h
 rw[map_mul,project_constant,Algebra.smul_def]

theorem project_cap(φ:MvPolynomial Coord E →ₐ[E] L)(hP:P∈rack k l a w):
  project k φ P∈roof φ l a w (w+1):=by
 obtain⟨hd,hf⟩:=in_rack.mp hP
 refine mem_palette.mpr ⟨(Polynomial.natDegree_map_le ..).trans hd,fun i=> ?_⟩
 rw[project_coeff]
 refine⟨toE (P.coeff i),?_,rfl⟩
 apply tail_mem.mpr
 intro x hx
 rw[Raw.base_support] at hx
 obtain⟨ha,hw,_⟩:=entry.mp (mem_box.mp (hf i) _ hx)
 exact strip_mem.mpr ⟨ha,hw,by rw[tail_eq];rw[ord_eq] at hw;omega⟩

end Aster71.Banner
end
end

/- AsterBannerInterpolate71 -/
section
/-! The complete dimension comparison for grid and translated-pole interpolation. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable{F G H R:Form k}{P Q S:Labels k}{D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)

variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open Census Koala73.Geometry Koala73.Loom
variable{L:Type} [Field L][Algebra E L]{φ:MvPolynomial Coord E →ₐ[E] L}
variable{ι:Type}{pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:Labels k →ₗ[k] Labels k}

open Raw
variable{bdr:ℕ→ℕ}

def towerSpace(φ:MvPolynomial Coord E →ₐ[E] L)(pin msg:ι→k)(μ:ι→ℕ)
  (H:Form k)(D:Polynomial k)(π:Labels k →ₗ[k] Labels k)
  (l a w d n r:ℕ):=
 fleet E (project k φ) (layer (archive pin msg μ H D π l a w d n) H l a w d n r)

structure Funding(b u L h l a w m e δ c:ℕ):Prop where
 meter:Meter b u a w m e δ
 large:w≤a
 small:w-u≤a-b
 labels:a≤l
 whole:L+131071*(a-b)≤limitAt (131071+h) L m e
 extra:debit l a w b u (limitAt (131071+h) L m e) h δ c <
  credit l a w b u (limitAt (131071+h) L m e) L h

variable[Fintype ι][CharP k 2130706433]

theorem interpolate(hh:Raw.Atom R H)(hD:0<D.natDegree)
  (hp:∀P∈rack k l a w,π P∈rack k l a w)
  (hf:∀i,Precision (pin i) (msg i) H (μ i))(hc:Fintype.card ι=262144)
  (hφ:principal φ (toE H))
  (hM:Funding H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
   D.natDegree l a w m e δ c)
  (ht: ∑t∈range (w+1),
   increment a w H.totalDegree (Raw.index H) (width (toE H)) t*bdr t≤c):
  ∃t≤w,∃y∈towerSpace φ pin msg (fun i=>m-e*μ i) H D π l a w
   (131071+D.natDegree)
   (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a)
   (bdr t),y∈roof φ l a w (t+1)∧y≠0:=by
 have h₁:=archive_surplus hh hD hM.large hM.small hM.labels hp hf hc hM.meter hM.whole hM.extra
 have hr (t:ℕ):=roof_increment hφ (base_ne hh.prime.ne_zero)
  ((base_degree _).le.trans hM.meter.size) ((base_index _).le.trans hM.meter.width) l t
 simp_rw [base_degree,base_index] at hr
 exact sieve (project_faithful hφ hh) archive_le (roof_start φ l a w) (roof_mono φ l a w)
  (fun _=>roof_finite) (fun t _=>hr t)
  (fun P hP=>project_cap φ (physically_le (archive_le hP))) ht h₁

end Aster71.Banner
end
end

/- AsterBannerAt71 -/
section
/-! An evaluated label coefficient inherits physical height, all grid contacts, and its rationally reduced height. -/
set_option maxHeartbeats 180000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable{F G H R:Form k}{P Q S:Labels k}{D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
variable{ι:Type}{pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:Labels k →ₗ[k] Labels k}

variable{V:Submodule k (Form k)}

theorem label_power(z:k)(i j:ℕ):atLabel z i (LV^j)=
  cc (Polynomial.C ((Polynomial.taylor z (Polynomial.X^j)).coeff i)):=by
 let g:k →+* Form k:=(cc).comp Polynomial.C
 have h:=Polynomial.coeff_map (p:=Polynomial.taylor z (Polynomial.X^j)) g i
 rw[Polynomial.map_taylor,Polynomial.map_pow,Polynomial.map_X] at h
 exact h

theorem label_mem(hp:P∈palette l V)(z:k)(i:ℕ):atLabel z i P∈V:=by
 obtain⟨hd,hf⟩:=mem_palette.mp hp
 rw[P.as_sum_range_C_mul_X_pow,map_sum]
 refine Submodule.sum_mem _ fun j _=> ?_
 rw[label_mul,label_power,mul_comm,←inner_smul]
 exact Submodule.smul_mem _ _ (hf j)

theorem label_height(hp:P∈retain H l a w d n r)(z:k)(i:ℕ):
  ∃A:Polynomial k,A≠0∧ ∃G∈physical k a w w d (A.natDegree+n-r),
   H∣cc A*atLabel z i P-G:=by
 obtain⟨A,hA,h₁⟩:=hp
 obtain⟨Q,hQ,F,hF⟩:=in_ceiling.mp h₁
 have he:=congrArg (atLabel z i) hF
 rw[map_sub,label_mul,label_mul] at he
 exact⟨A,hA,_,label_mem hQ z i,_,he⟩

theorem label_grid(hp:P∈archive pin msg μ H D π l a w d n)(z:k)(i:ℕ):
  congruent pin msg μ H (atLabel z i P):=
 (in_reserve.mp (label_mem (in_archive.mp hp).1 z i)).2

theorem label_pole{T:Type} [CommRing T]{φ:Form k →+* T}
  {A:Axis k}{g₀:Polynomial k}{z:k}
  (hr:A.residue D z g₀)(ht:φ (cc D)∣φ (xx 0)-φ (cc g₀))
  (hp:P∈archive pin msg μ H D (A.swap l) l a w d n)(i:ℕ):
  ∃G,φ (cc D)^(a-i)∣φ (cc (A.determinant^l)*atLabel z i P-H*G):=by
 obtain⟨Q,hQ,hc⟩:=(in_archive.mp hp).2
 exact Axis.pull hr ht (physically_le (archive_le hp)) (in_rack.mp hQ).1 hc i

end Aster71.Banner
end
end

/- AsterSprigBound71 -/
section
/-! Signed degree bounds permit a negative offset after dividing by the hit locator. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Sprig
open Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable{g:ℕ}{A B P D W:Polynomial k}{L M:ℤ}

def Under(L:ℤ)(A:Polynomial k):=A≠0→(A.natDegree:ℤ)≤L

namespace Under

theorem zero(L:ℤ):Under L (0:Polynomial k):=fun h=>(h rfl).elim

theorem mono(hA:Under L A)(hh:L≤M):Under M A:=fun hn=>(hA hn).trans hh

theorem add(hA:Under L A)(hB:Under L B):Under L (A+B):=by
 by_cases ha:A=0
 · rwa[ha,zero_add]
 by_cases hb:B=0
 · rwa[hb,add_zero]
 intro _
 have hh:=Polynomial.natDegree_add_le A B
 have:=hA ha
 have:=hB hb
 omega

theorem neg(hA:Under L A):Under L (-A):=by
 intro hn
 rw[Polynomial.natDegree_neg]
 exact hA (neg_ne_zero.mp hn)

theorem mul(hA:Under L A)(hB:Under M B):Under (L+M) (A*B):=by
 intro hn
 obtain⟨ha,hb⟩:=mul_ne_zero_iff.mp hn
 rw[Polynomial.natDegree_mul ha hb,Nat.cast_add]
 exact add_le_add (hA ha) (hB hb)

theorem cancel(ha:A≠0)(h:Under L (A*B)):Under (L-A.natDegree) B:=by
 intro hb
 have he:=h (mul_ne_zero ha hb)
 rw[Polynomial.natDegree_mul ha hb] at he
 omega

theorem sum{ι:Type}{s:Finset ι}{f:ι→ Polynomial k}
  (hh:∀i∈s,Under L (f i)):Under L (∑i∈s,f i):=by
 induction s using Finset.cons_induction with
 | empty=>rw[sum_empty];exact zero _
 | cons i s hi ih=>
  rw[sum_cons]
  simp only[forall_mem_cons] at hh
  exact hh.1.add (ih hh.2)

end Under

def Slope(g:ℕ)(L:ℤ)(F:Form k):=
 ∀x:Shape,Under (L+g*(x.degree:ℤ)) (F.coeff x)

theorem slope_nat:Slope g h F↔TiltBound g h F:=by
 constructor
 · intro he x
   by_cases hx:F.coeff x=0
   · rw[hx,Polynomial.natDegree_zero];exact Nat.zero_le _
   exact_mod_cast he x hx
 intro he x _
 exact_mod_cast he x

namespace Slope

theorem mono(hf:Slope g L F)(hh:L≤M):Slope g M F:=
 fun x=>(hf x).mono (add_le_add_left hh _)

theorem add(hf:Slope g L F)(ht:Slope g L G):Slope g L (F+G):=by
 intro x
 rw[AddMonoidAlgebra.coeff_add,Finsupp.add_apply]
 exact(hf x).add (ht x)

theorem neg(hf:Slope g L F):Slope g L (-F):=by
 intro x
 rw[MvPolynomial.coeff_neg]
 exact(hf x).neg

theorem mul(hf:Slope g L F)(ht:Slope g M G):Slope g (L+M) (F*G):=by
 intro x
 rw[MvPolynomial.coeff_mul]
 apply Under.sum
 rintro ⟨i,j⟩ hij
 have he:i+j=x:=mem_antidiagonal.mp hij
 subst x
 rw[map_add,Nat.cast_add,mul_add]
 exact((hf i).mul (ht j)).mono (by omega)

theorem cancel(ha:A≠0)(hf:Slope g L (cc A*F)):
  Slope g (L-A.natDegree) F:=by
 intro x
 have hx:=hf x
 rw[MvPolynomial.coeff_C_mul] at hx
 exact(Under.cancel ha hx).mono (by omega)

theorem zero(g:ℕ)(L:ℤ):Slope g L (0:Form k):=by
 intro x
 rw[MvPolynomial.coeff_zero]
 exact Under.zero _

end Slope
end Aster71.Sprig
end
end

/- AsterSprigCorrection71 -/
section
/-! Finite polynomial correction for an implicit equation with normalized linear term. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Sprig
open Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable{g:ℕ}{A B P D W:Polynomial k}{L M:ℤ}

def Deep(n:ℕ)(F:Form k):=F∈idealOfVars Coord (Polynomial k)^n

theorem deep_iff:Deep n F↔ ∀x:Shape,x.degree<n→F.coeff x=0:=
 mem_pow_idealOfVars_iff' ..

theorem deep_one:Deep 1 F↔constantCoeff F=0:=by
 rw[deep_iff]
 constructor
 · intro he
   exact he 0 (by simp)
 intro he x hx
 have hz:x=0:=(Finsupp.degree_eq_zero_iff x).mp (by omega)
 subst x
 exact he

theorem Deep.mul(hF:Deep m F)(hG:Deep n G):Deep (m+n) (F*G):=by
 rw[Deep,pow_add]
 exact Ideal.mul_mem_mul hF hG

theorem Deep.right(hF:Deep n F)(G:Form k):Deep n (F*G):=
 Ideal.mul_mem_right _ _ hF

theorem Deep.left(hF:Deep n F)(G:Form k):Deep n (G*F):=
 Ideal.mul_mem_left _ _ hF

theorem Deep.cc(hF:Deep n F)(hn:0<n):constantCoeff F=0:=
 deep_iff.mp hF 0 (by simpa)

theorem Slope.sub(hF:Slope g L F)(hG:Slope g L G):Slope g L (F-G):=by
 rw[sub_eq_add_neg]
 exact hF.add hG.neg

theorem Slope.quad(hF:Slope g (-L) F)(hG:Slope g 0 G)
  (hH:Slope g L H)(hQ:Slope g (-L) Q):
  Slope g (-L) (F+G*Q+H*Q^2):=by
 rw[sq,←mul_assoc]
 refine(hF.add ((hG.mul hQ).mono (by omega))).add ?_
 exact((hH.mul hQ).mul hQ).mono (by omega)

theorem correct(hf:constantCoeff F=0)(hg:constantCoeff G=1)
  (hF:Slope g (-L) F)(hG:Slope g 0 G)(hH:Slope g L H)(n:ℕ):
  ∃Q:Form k,constantCoeff Q=0∧Slope g (-L) Q∧Deep (n+1) (F+G*Q+H*Q^2):=by
 induction n with
 | zero=>
  refine⟨0,map_zero _,Slope.zero _ _,deep_one.mpr ?_⟩
  simp[hf]
 | succ n ih=>
  obtain⟨Q,hq,hQ,h⟩:=ih
  let V:=F+G*Q+H*Q^2
  have hv:constantCoeff V=0:=h.cc (Nat.succ_pos _)
  refine⟨Q-V,by rw[map_sub,hq,hv,sub_zero],hQ.sub (hF.quad hG hH hQ),?_⟩
  have hx:Deep 1 (1-G-2*H*Q+H*V):=by
   rw[deep_one]
   simp[hq,hg,hv]
  have he:F+G*(Q-V)+H*(Q-V)^2=V*(1-G-2*H*Q+H*V):=by unfold V;ring
  rw[he]
  exact h.mul hx

end Aster71.Sprig
end
end

/- AsterSprigDial71 -/
section
/-! Scale the perturbation parameters by a power of the normalized separant. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Sprig
open Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable{g:ℕ}{A B P D W:Polynomial k}{L M:ℤ}

def dial(A:Polynomial k):Form k →ₐ[Polynomial k] Form k:=
 aeval fun i:Coord=>cc A*xx i

theorem dial_var(A:Polynomial k)(i:Coord):dial A (xx i)=cc A*xx i:=aeval_X ..

theorem dial_mon(A:Polynomial k)(x:Shape)(P:Polynomial k):
  dial A (monomial x P)=monomial x (A^x.degree*P):=by
 rw[←C_mul_monomial,monomial_eq,Finsupp.prod_fintype _ _ (by simp),map_mul,
  algHom_C,algebraMap_eq,map_prod]
 simp_rw [map_pow (dial A),dial_var,mul_pow]
 rw[prod_mul_distrib,Finset.prod_pow_eq_pow_sum,map_pow,deg_eq]
 rw[show ∑i,x i=x 0+x 1+x 2+x 3 by simp[Fin.sum_univ_succ,add_assoc]]
 ring

theorem dial_coeff(A:Polynomial k)(F:Form k)(x:Shape):
  (dial A F).coeff x=A^x.degree*F.coeff x:=by
 conv=>lhs;rw[F.as_sum,map_sum,MvPolynomial.coeff_sum]
 simp_rw [dial_mon,MvPolynomial.coeff_monomial]
 rw[Finset.sum_ite_eq']
 split
 · rfl
 next h=>rw[notMem_support_iff.mp h,mul_zero]

def shave(A:Polynomial k)(e c:ℕ)(F:Form k):=
 ∑x∈F.support,monomial x (A^(e*x.degree-c)*F.coeff x)

theorem shave_coeff(A:Polynomial k)(e c:ℕ)(F:Form k)(x:Shape):
  (shave A e c F).coeff x=A^(e*x.degree-c)*F.coeff x:=by
 rw[shave,MvPolynomial.coeff_sum]
 simp_rw [MvPolynomial.coeff_monomial]
 rw[Finset.sum_ite_eq']
 split
 · rfl
 next h=>rw[notMem_support_iff.mp h,mul_zero]

theorem shave_origin(A:Polynomial k)(e c:ℕ)(F:Form k):
  constantCoeff (shave A e c F)=constantCoeff F:=by
 change (shave A e c F).coeff 0=F.coeff 0
 rw[shave_coeff,map_zero,mul_zero,Nat.zero_sub,pow_zero,one_mul]

theorem degree_cut(hc:c≤e)(hf:c=0∨constantCoeff F=0)(hx:F.coeff x≠0):
  c≤e*x.degree:=by
 rcases hf with rfl|hf
 · exact Nat.zero_le _
 have hh:x.degree≠0:=fun he=>hx (by rw[(Finsupp.degree_eq_zero_iff x).mp he];exact hf)
 exact hc.trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hh))

theorem shave_eq(A:Polynomial k)(hc:c≤e)(hf:c=0∨constantCoeff F=0):
  dial (A^e) F=cc (A^c)*shave A e c F:=by
 ext x:1
 rw[dial_coeff,MvPolynomial.coeff_C_mul,shave_coeff,←pow_mul,←mul_assoc,←pow_add]
 by_cases hx:F.coeff x=0
 · rw[hx,mul_zero,mul_zero]
 rw[Nat.add_sub_of_le (degree_cut hc hf hx)]

end Aster71.Sprig
end
end

/- AsterSprigRate71 -/
section
/-! The normalization saves exactly one separant on the linear term and e on the constant term. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Sprig
open Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable{g:ℕ}{A B P D W:Polynomial k}{L M:ℤ}
variable{δ ε γ:ℕ}

theorem shave_rate(hA:A.natDegree≤δ)(hF:Slope g L F)
  (hc:c≤e)(hf:c=0∨constantCoeff F=0):
  Slope (g+e*δ) (L-(c:ℤ)*δ) (shave A e c F):=by
 intro x hx
 rw[shave_coeff] at hx ⊢
 obtain⟨h₁,h₂⟩:=mul_ne_zero_iff.mp hx
 rw[Polynomial.natDegree_mul h₁ h₂,Polynomial.natDegree_pow,Nat.cast_add]
 have h₃:=Nat.mul_le_mul_left (e*x.degree-c) hA
 have h₄:=degree_cut hc hf h₂
 refine(add_le_add (Int.ofNat_le.mpr h₃) (hF x h₂)).trans ?_
 simp only[Nat.cast_add,Nat.cast_mul,Nat.cast_sub h₄]
 apply le_of_eq
 ring

theorem dial_rate(hA:A.natDegree≤δ)(hF:Slope g L F)(e:ℕ):
  Slope (g+e*δ) L (dial (A^e) F):=by
 rw[shave_eq A (Nat.zero_le e) (Or.inl rfl),pow_zero,map_one,one_mul]
 simpa using shave_rate hA hF (Nat.zero_le e) (Or.inl rfl)

theorem origin_bound(hF:Slope g δ F):(constantCoeff F).natDegree≤δ:=by
 exact(slope_nat.mp hF 0).trans (by simp)

theorem normalize_linear(hG:Slope g δ G)(he:1≤e):
  ∃R:Form k,constantCoeff R=1∧Slope (g+e*δ) 0 R ∧
   dial (constantCoeff G^e) G=cc (constantCoeff G)*R:=by
 let A:=constantCoeff G
 have hA:=origin_bound hG
 have hc:Slope g δ (cc A):=slope_nat.mpr (TiltBound.const hA g)
 have h₀:constantCoeff (G-cc A)=0:=by simp[A]
 let T:=shave A e 1 (G-cc A)
 refine⟨1+T,?_,?_,?_⟩
 · rw[map_add,map_one,show constantCoeff T=_ from shave_origin ..,h₀,add_zero]
 · have h₁:Slope (g+e*δ) 0 (1:Form k):=by
    simpa using slope_nat.mpr (TiltBound.num (k:=k) (g+e*δ) 1)
   have h₂:=shave_rate hA (hG.sub hc) he (Or.inr h₀)
   exact h₁.add (by simpa[T,A] using h₂)
 have hx:=shave_eq A he (Or.inr h₀)
 rw[map_sub,algHom_C,algebraMap_eq,pow_one] at hx
 rw[mul_add,mul_one,add_comm]
 exact sub_eq_iff_eq_add.mp hx

end Aster71.Sprig
end
end

/- AsterSprigSolve71 -/
section
/-! Solve the scaled equation to arbitrary finite order at the full linear or quadratic rate. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Sprig
open Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable{g:ℕ}{A B P D W:Polynomial k}{L M:ℤ}
variable{δ ε γ:ℕ}

theorem solve_mul(F G H Q:Form k)(A:Polynomial k)(he:e=0∧H=0∨e=1):
  cc (A^(e+1))*F+(cc A*G)*(cc (A^e)*Q)+H*(cc (A^e)*Q)^2 =
   cc (A^(e+1))*(F+G*Q+H*Q^2):=by
 rcases he with ⟨rfl,rfl⟩|rfl
 · simp;ring
 rw[map_pow,map_pow]
 ring

theorem solve_aux(hF:Slope g ((δ:ℤ)-γ) F)(hf:constantCoeff F=0)
  (hG:Slope g δ G)(hH:Slope g ((γ:ℤ)+e*δ) H)
  (he:e=0∧H=0∨e=1)(hA:A=constantCoeff G)(n:ℕ):
  ∃Q:Form k,constantCoeff Q=0∧Slope (g+(e+1)*δ) (-(γ:ℤ)) Q ∧
   Deep (n+1) (dial (A^(e+1)) F+dial (A^(e+1)) G*Q+dial (A^(e+1)) H*Q^2):=by
 have ha:A.natDegree≤δ:=hA.symm ▸ origin_bound hG
 let L':ℤ:=γ+e*δ
 let U:=shave A (e+1) (e+1) F
 have hu:constantCoeff U=0:=(shave_origin ..).trans hf
 have hU:Slope (g+(e+1)*δ) (-L') U:=by
  have hx:=shave_rate ha hF (le_rfl:e+1≤e+1) (Or.inr hf)
  apply hx.mono
  unfold L'
  push_cast
  linarith
 obtain⟨V,hv,hV,hy⟩:=normalize_linear hG (show 1≤e+1 by omega)
 rw[←hA] at hy
 obtain⟨Q,hq,hQ,h⟩:=correct hu hv hU hV (dial_rate ha hH (e+1)) n
 refine⟨cc (A^e)*Q,by rw[map_mul,hq,mul_zero],?_,?_⟩
 · have hb:(A^e).natDegree≤e*δ:=by
    rw[Polynomial.natDegree_pow]
    exact Nat.mul_le_mul_left _ ha
   have hz:=slope_nat.mpr (TiltBound.const hb (g+(e+1)*δ))
   refine(hz.mul hQ).mono ?_
   unfold L'
   push_cast
   linarith
 have hh:e=0∧dial (A^(e+1)) H=0∨e=1:=by
  rcases he with ⟨he,hz⟩|he
  · exact Or.inl ⟨he,by rw[hz,map_zero]⟩
  exact Or.inr he
 rw[shave_eq A (le_rfl:e+1≤e+1) (Or.inr hf),hy,solve_mul _ _ _ _ _ hh]
 exact h.left _

theorem solve(hF:Slope g ((δ:ℤ)-γ) F)(hf:constantCoeff F=0)
  (hG:Slope g δ G)(hH:Slope g ((γ:ℤ)+δ) H)
  (he:e=1∧H=0∨e=2)(hA:A=constantCoeff G)(n:ℕ):
  ∃Q:Form k,constantCoeff Q=0∧Slope (g+e*δ) (-(γ:ℤ)) Q ∧
   Deep (n+1) (dial (A^e) F+dial (A^e) G*Q+dial (A^e) H*Q^2):=by
 rcases he with ⟨rfl,rfl⟩|rfl
 · exact solve_aux (e:=0) hF hf hG (Slope.zero _ _) (Or.inl ⟨rfl,rfl⟩) hA n
 exact solve_aux (e:=1) hF hf hG (by simpa using hH) (Or.inr rfl) hA n

end Aster71.Sprig
end
end

/- AsterSprigTaylor71 -/
section
/-! An exact second-order Taylor identity in the highest derivative. Twice the expression avoids divisions. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Sprig
open Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable{g:ℕ}{A B P D W:Polynomial k}{L M:ℤ}

def raise(v:Coord→Form k)(F:Form k):Coord→Form k:=
 ![v 0,v 1,v 2,v 3+F]

def bottom(x:Shape)(P:Polynomial k):=
 cc P*xx 0^x 0*xx 1^x 1*xx 2^x 2

theorem bottom_der(x:Shape)(P:Polynomial k):pderiv 3 (bottom x P)=0:=by
 simp[bottom,pderiv_X]

theorem bottom_fix(x:Shape)(P:Polynomial k)(v:Coord→Form k)(F:Form k):
  aeval (raise v F) (bottom x P)=aeval v (bottom x P):=by
 simp[bottom,raise]

theorem top_taylor(hF:pderiv 3 F=0)
  (v:Coord→Form k)(Q:Form k)(hf:aeval (raise v Q) F=aeval v F)
  (hi:i≤2):
  2*aeval (raise v Q) (F*xx 3^i)=2*aeval v (F*xx 3^i)+
   (2*aeval v (pderiv 3 (F*xx 3^i)))*Q+
   aeval v (pderiv 3 (pderiv 3 (F*xx 3^i)))*Q^2:=by
 simp[raise] at hf
 interval_cases i<;>simp[sq,hF,raise,hf]<;>ring

theorem mono_taylor(x:Shape)(P:Polynomial k)(v:Coord→Form k)(Q:Form k)
  (hi:x 3≤2):
  2*aeval (raise v Q) (monomial x P)=2*aeval v (monomial x P)+
   (2*aeval v (pderiv 3 (monomial x P)))*Q+
   aeval v (pderiv 3 (pderiv 3 (monomial x P)))*Q^2:=by
 rw[mono_eq]
 exact top_taylor (bottom_der x P) v Q (bottom_fix x P v Q) hi

theorem quadratic(hh:Raw.index H≤8)(v:Coord→Form k)(Q:Form k):
  2*aeval (raise v Q) H=2*aeval v H+
   (2*aeval v (pderiv 3 H))*Q+
   aeval v (pderiv 3 (pderiv 3 H))*Q^2:=by
 rw[H.as_sum]
 simp only[map_sum,mul_sum,sum_mul,←sum_add_distrib]
 refine sum_congr rfl fun x hx=>mono_taylor x _ v Q ?_
 have h₀:ord x ≤8:=(Finset.le_sup (f:=Finsupp.weight Fin.val) hx).trans hh
 rw[ord_eq] at h₀
 omega

theorem second_zero(hh:Raw.index H≤5):pderiv 3 (pderiv 3 H)=0:=by
 rw[H.as_sum,map_sum,map_sum]
 refine sum_eq_zero fun x hx=> ?_
 have h₀:ord x ≤5:=(Finset.le_sup (f:=Finsupp.weight Fin.val) hx).trans hh
 rw[ord_eq] at h₀
 have he:x 3=0∨x 3=1:=by omega
 rw[mono_eq]
 change pderiv 3 (pderiv 3 (bottom x (H.coeff x)*xx 3^x 3))=0
 rcases he with he|he<;>simp[he,bottom_der]

end Aster71.Sprig
end
end

/- AsterSprigBundle71 -/
section
/-! A single polynomial recording all local contact orders at the designated hits. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Sprig
open Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable{g:ℕ}{A B P D W:Polynomial k}{L M:ℤ}
variable{δ ε γ:ℕ}

variable{ι:Type}{pin msg:ι→k}
variable{J:Finset ι}{μ:ι→ℕ}{Z₀:Polynomial k}

def bundle(pin:ι→k)(J:Finset ι)(μ:ι→ℕ):=
 ∏i∈J,localX (pin i)^μ i

theorem bundle_monic(pin:ι→k)(J:Finset ι)(μ:ι→ℕ):
  (bundle pin J μ).Monic:=
 Polynomial.monic_prod_of_monic _ _ fun _ _=>(Polynomial.monic_X_sub_C _).pow _

theorem bundle_degree(pin:ι→k)(J:Finset ι)(μ:ι→ℕ):
  (bundle pin J μ).natDegree=∑i∈J,μ i:=by
 rw[bundle,Polynomial.natDegree_prod_of_monic _ _
  (fun i _=>(Polynomial.monic_X_sub_C _).pow _)]
 simp[localX,Polynomial.natDegree_pow]

theorem bundle_dvd(hi:Function.Injective pin)
  (hx:∀i∈J,localX (pin i)^μ i∣P):bundle pin J μ∣P:=
 prod_dvd_of_coprime (fun _ _ _ _ he=>
  (Polynomial.pairwise_coprime_X_sub_C hi he).pow_left.pow_right) hx

theorem bundle_form(hi:Function.Injective pin)
  (hx:∀i∈J,lineX (pin i)^μ i∣F):cc (bundle pin J μ)∣F:=by
 rw[C_dvd_iff_dvd_coeff]
 refine fun x=>bundle_dvd hi fun i hj=> ?_
 have he:=hx i hj
 rw[lineX,←map_pow,C_dvd_iff_dvd_coeff] at he
 exact he x

theorem local_factor{i:ι}(hi:i∈J):localX (pin i)∣locator pin J:=
 dvd_prod_of_mem _ hi

theorem locator_contact(hi:Function.Injective pin)
  (hf:∀i∈J,lineX (pin i)^(μ i-j)∣F):
  cc (bundle pin J μ)∣cc ((locator pin J)^j)*F:=by
 apply bundle_form hi
 intro i hj
 have hx:lineX (pin i)^j∣cc ((locator pin J)^j):=by
  rw[map_pow]
  exact pow_dvd_pow_of_dvd (map_dvd cc (local_factor hj)) _
 have hd:=mul_dvd_mul hx (hf i hj)
 rw[←pow_add] at hd
 exact(pow_dvd_pow _ (by omega)).trans hd

theorem Slope.twice(hf:Slope g L F):Slope g L (2*F):=by
 rw[two_mul]
 exact hf.add hf

theorem strip_rate(hi:Function.Injective pin)
  (hf:∀i∈J,lineX (pin i)^(μ i-j)∣F)(hF:TiltBound g h F):
  ∃Q:Form k,cc (bundle pin J μ)*Q=cc ((locator pin J)^j)*F ∧
   Slope g ((j:ℤ)*J.card+h-↑(∑i∈J,μ i)) Q:=by
 obtain⟨Q,hq⟩:=locator_contact hi hf
 refine⟨Q,hq.symm,?_⟩
 have hl:((locator pin J)^j).natDegree≤j*J.card:=by
  rw[Polynomial.natDegree_pow,locator_degree]
 have he:=slope_nat.mpr ((TiltBound.const hl g).mul hF)
 rw[hq] at he
 have hx:=Slope.cancel (bundle_monic ..).ne_zero he
 rwa[bundle_degree,Nat.cast_add,Nat.cast_mul] at hx

end Aster71.Sprig
end
end

/- AsterSprigHit71 -/
section
/-! Regular hit data and the constant term of the perturbed physical substitution. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Sprig
open Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable{g:ℕ}{A B P D W:Polynomial k}{L M:ℤ}
variable{δ ε γ:ℕ}

variable{ι:Type}{pin msg:ι→k}
variable{J:Finset ι}{μ:ι→ℕ}{Z₀:Polynomial k}

theorem perturb_origin(P Z₀:Polynomial k)(i:Coord):
  constantCoeff (perturb P Z₀ i)=state P i:=by
 rw[perturb,Pi.add_apply,arc_eq]
 fin_cases i<;>simp

theorem trial_origin(P Z₀:Polynomial k)(F:Form k):
  constantCoeff (aeval (perturb P Z₀) F)=eval (state P) F:=by
 induction F using MvPolynomial.induction_on with
 | C p=>rw[aeval_C,algebraMap_eq,constantCoeff_C,eval_C]
 | add F G h₁ h₂=>rw[map_add,map_add,map_add,h₁,h₂]
 | mul_X F i ih=>rw[map_mul,map_mul,map_mul,ih,aeval_X,perturb_origin,eval_X]

theorem second_cost(h:pderiv 3 (pderiv 3 F)≠0)(d:ℕ):
  altitude d (pderiv 3 (pderiv 3 F))+2*d≤altitude d F:=by
 have h₁:=partial_height 3 h d
 have h₂:=partial_height 3 (show pderiv 3 F≠0 from fun he=>h (by rw[he,map_zero])) d
 omega

structure Hit(pin msg:ι→k) (J:Finset ι) (μ:ι→ℕ) (H:Form k)
  (P Z₀:Polynomial k)(d γ δ g:ℕ):Prop where
 inj:Function.Injective pin
 count:J.card=d+γ
 degree:P.natDegree≤d
 reach:Z₀.natDegree≤d+g
 hits:∀i∈J,P.eval (pin i)=msg i
 zero:∀i∈J,Z₀.eval (pin i)=0
 contact:∀i,Precision (pin i) (msg i) H (μ i)
 mass:(∑i∈J,μ i)+δ=altitude d H+γ
 vanish:eval (state P) H=0
 regular:eval (state P) (pderiv 3 H)≠0

namespace Hit
variable[CharP k 2130706433](ctx:Hit pin msg J μ H P Z₀ d γ δ g)
include ctx

theorem cut(hf:∀i,lineX (pin i)^(μ i-j)∣tube (pin i) (msg i) F)
  (ht:F≠0→altitude d F+j*d≤altitude d H):
  ∃Q:Form k,cc (bundle pin J μ)*Q=cc ((locator pin J)^j)*aeval (perturb P Z₀) F ∧
   Slope g ((δ:ℤ)-γ+j*γ) Q∧(F=0→Q=0):=by
 by_cases he:F=0
 · exact⟨0,by rw[he,map_zero,mul_zero,mul_zero],Slope.zero _ _,fun _=>rfl⟩
 have hx (i) (hi:i∈J):=perturb_pass (ctx.hits i hi) (ctx.zero i hi) (hf i)
 obtain⟨Q,hq,hQ⟩:=strip_rate ctx.inj hx (perturb_total ctx.degree ctx.reach le_rfl)
 refine⟨Q,hq,hQ.mono ?_,fun hz=>(he hz).elim⟩
 have hh:=ht he
 have hs:=ctx.mass
 rw[ctx.count,Nat.cast_add,mul_add]
 have hh':=Int.ofNat_le.mpr hh
 rw[Nat.cast_add,Nat.cast_mul] at hh'
 omega

end Hit
end Aster71.Sprig
end
end

/- AsterSprigNormalize71 -/
section
/-! The three normalized coefficients after factoring out every hit multiplicity. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Sprig
open Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable{g:ℕ}{A B P D W:Polynomial k}{L M:ℤ}
variable{δ ε γ:ℕ}

variable{ι:Type}{pin msg:ι→k}
variable{J:Finset ι}{μ:ι→ℕ}{Z₀:Polynomial k}

theorem two_unit[CharP k 2130706433]{T:Type} [CommRing T](φ:Polynomial k →+* T):
  IsUnit (2:T):=
 isUnit_of_dvd_unit ⟨3,by norm_num⟩ (six_unit φ)

namespace Hit
variable[CharP k 2130706433](ctx:Hit pin msg J μ H P Z₀ d γ δ g)
include ctx

theorem low:∃F:Form k,cc (bundle pin J μ)*F=2*aeval (perturb P Z₀) H ∧
  Slope g ((δ:ℤ)-γ) F∧constantCoeff F=0:=by
 obtain⟨F,hf,hF,_⟩:=ctx.cut (j:=0) (F:=H)
  (fun i=>(ctx.contact i).divides) (fun _=>by simp)
 rw[pow_zero,map_one,one_mul] at hf
 have hx:=congrArg constantCoeff hf
 rw[map_mul,constantCoeff_C,trial_origin,ctx.vanish] at hx
 have he:=(mul_eq_zero.mp hx).resolve_left (bundle_monic pin J μ).ne_zero
 exact⟨2*F,by rw[mul_left_comm,hf],by simpa using hF.twice,by rw[map_mul,he,mul_zero]⟩

theorem middle:∃G:Form k,cc (bundle pin J μ)*G=
  2*(cc (locator pin J)*aeval (perturb P Z₀) (pderiv 3 H)) ∧
  Slope g δ G∧constantCoeff G≠0:=by
 obtain⟨G,hg,hG,_⟩:=ctx.cut (j:=1) (F:=pderiv 3 H)
  (fun i=>partial_drop (ctx.contact i).divides)
  (fun hh=>by rw[one_mul];exact partial_height _ hh d)
 rw[pow_one] at hg
 have hx:=congrArg constantCoeff hg
 rw[map_mul,map_mul,constantCoeff_C,constantCoeff_C,trial_origin] at hx
 have he:constantCoeff G ≠0:=by
  intro hz
  rw[hz,mul_zero] at hx
  exact mul_ne_zero (locator_ne _ _) ctx.regular hx.symm
 refine⟨2*G,by rw[mul_left_comm,hg],?_,?_⟩
 · apply hG.twice.mono
   simp
 rw[map_mul,map_ofNat]
 exact mul_ne_zero (two_unit (RingHom.id (Polynomial k))).ne_zero he

theorem high:∃F:Form k,cc (bundle pin J μ)*F=
  cc ((locator pin J)^2)*aeval (perturb P Z₀) (pderiv 3 (pderiv 3 H)) ∧
  Slope g ((γ:ℤ)+δ) F∧(Raw.index H≤5→F=0):=by
 have hp (i:ι):lineX (pin i)^(μ i-2)∣tube (pin i) (msg i) (pderiv 3 (pderiv 3 H)):=by
  have hx:=partial_drop (partial_drop (ctx.contact i).divides)
  rw[Nat.sub_sub] at hx
  exact hx
 obtain⟨F,hf,hF,he⟩:=ctx.cut hp (fun hh=>second_cost hh d)
 exact⟨F,hf,hF.mono (by push_cast;omega),fun h=>he (second_zero h)⟩

end Hit
end Aster71.Sprig
end
end

/- AsterSprigScaled71 -/
section
/-! The corrected arc and the exact identity linking the normalized and unnormalized equations. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Sprig
open Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable{g:ℕ}{A B P D W:Polynomial k}{L M:ℤ}
variable{δ ε γ:ℕ}

variable{ι:Type}{pin msg:ι→k}
variable{J:Finset ι}{μ:ι→ℕ}{Z₀:Polynomial k}

def motion(P Z₀ A:Polynomial k):Coord→Form k:=fun i=>dial A (perturb P Z₀ i)

def corrected(P Z₀ A W:Polynomial k)(Q:Form k):=
 raise (motion P Z₀ A) (cc W*Q)

theorem motion_eval(P Z₀ A:Polynomial k)(F:Form k):
  aeval (motion P Z₀ A) F=dial A (aeval (perturb P Z₀) F):=by
 induction F using MvPolynomial.induction_on with
 | C p=>rw[aeval_C,aeval_C,algebraMap_eq,algHom_C,algebraMap_eq]
 | add F G h₁ h₂=>rw[map_add,map_add,map_add,h₁,h₂]
 | mul_X F i ih=>rw[map_mul,map_mul,map_mul,ih,aeval_X,aeval_X];rfl

theorem cleared(hh:Raw.index H≤8)
  (hf:cc B*F=2*aeval (perturb P Z₀) H)
  (hg:cc B*G=2*(cc W*aeval (perturb P Z₀) (pderiv 3 H)))
  (hr:cc B*R=cc (W^2)*aeval (perturb P Z₀) (pderiv 3 (pderiv 3 H)))
  (A:Polynomial k)(Q:Form k):
  2*aeval (corrected P Z₀ A W Q) H =
   cc B*(dial A F+dial A G*Q+dial A R*Q^2):=by
 have h₁:=congrArg (dial A) hf
 have h₂:=congrArg (dial A) hg
 have h₃:=congrArg (dial A) hr
 simp only[map_mul,map_ofNat,algHom_C,algebraMap_eq,map_pow] at h₁ h₂ h₃
 rw[corrected,quadratic hh]
 simp only[motion_eval]
 rw[mul_add (cc B),mul_add (cc B),←mul_assoc (cc B),←mul_assoc (cc B),
  h₁,h₂,h₃]
 ring

theorem deep_two[CharP k 2130706433](hf:Deep n (2*F)):Deep n F:=by
 obtain⟨u,hu⟩:=(two_unit (cc)).exists_left_inv
 have hx:=hf.left u
 rwa[←mul_assoc,hu,one_mul] at hx

end Aster71.Sprig
end
end

/- AsterSprigLift71 -/
section
/-! At each regular hit set, a polynomial chart of arbitrary finite precision exists. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Sprig
open Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable{g:ℕ}{A B P D W:Polynomial k}{L M:ℤ}
variable{δ ε γ:ℕ}

variable{ι:Type}{pin msg:ι→k}
variable{J:Finset ι}{μ:ι→ℕ}{Z₀:Polynomial k}

structure Lift(P Z₀ W:Polynomial k) (H:Form k) (γ g p n:ℕ)
  (A:Polynomial k)(Q:Form k):Prop where
 ne:A≠0
 height:A.natDegree≤p
 zero:constantCoeff Q=0
 slope:Slope (g+p) (-(γ:ℤ)) Q
 depth:Deep (n+1) (aeval (corrected P Z₀ A W Q) H)

namespace Hit
variable[CharP k 2130706433](ctx:Hit pin msg J μ H P Z₀ d γ δ g)
include ctx

theorem lift(hh:Raw.index H≤8)(he:e=1∧Raw.index H≤5∨e=2)(n:ℕ):
  ∃A Q,Lift P Z₀ (locator pin J) H γ g (e*δ) n A Q:=by
 obtain⟨F,hf,hF,hf₀⟩:=ctx.low
 obtain⟨G,hg,hG,hg₀⟩:=ctx.middle
 obtain⟨R,hr,hR,hr₀⟩:=ctx.high
 have he':e=1∧R=0∨e=2:=he.imp_left fun h=>⟨h.1,hr₀ h.2⟩
 obtain⟨Q,hq,hQ,h⟩:=solve hF hf₀ hG hR he' rfl n
 refine⟨constantCoeff G^e,Q,pow_ne_zero _ hg₀,?_,hq,hQ,?_⟩
 · rw[Polynomial.natDegree_pow]
   exact Nat.mul_le_mul_left _ (origin_bound hG)
 apply deep_two
 rw[cleared hh hf hg hr]
 exact h.left _

end Hit

theorem dial_tilt(hA:A.natDegree≤p)(hF:TiltBound g d F):TiltBound (g+p) d (dial A F):=by
 simpa using slope_nat.mp (dial_rate hA (slope_nat.mpr hF) 1)

theorem motion_height(hp:P.natDegree≤d)(hz:Z₀.natDegree≤d+g)
  (ha:A.natDegree≤p)(i:Coord):TiltBound (g+p) d (motion P Z₀ A i):=
 dial_tilt ha (perturb_height hp hz i)

theorem Lift.height_top(hx:Lift P Z₀ W H γ g p n A Q)(hw:W.natDegree≤d+γ):
  TiltBound (g+p) d (cc W*Q):=by
 refine slope_nat.mp ?_
 have he:=(slope_nat.mpr (TiltBound.const hw (g+p))).mul hx.slope
 exact he.mono (by push_cast;omega)

theorem Lift.height_all(hx:Lift P Z₀ W H γ g p n A Q)(hp:P.natDegree≤d)
  (hz:Z₀.natDegree≤d+g)(hw:W.natDegree≤d+γ)(i:Coord):
  TiltBound (g+p) d (corrected P Z₀ A W Q i):=by
 have ht:=motion_height hp hz hx.height
 fin_cases i
 · exact ht 0
 · exact ht 1
 · exact ht 2
 · exact(ht 3).add (hx.height_top hw)

end Aster71.Sprig
end
end

/- AsterSprigTrial71 -/
section
/-! Trial substitution preserves the full grid chart and the pole residue. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Sprig
open Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable{g:ℕ}{A B P D W:Polynomial k}{L M:ℤ}
variable{δ ε γ:ℕ}

variable{ι:Type}{pin msg:ι→k}
variable{J:Finset ι}{μ:ι→ℕ}{Z₀:Polynomial k}

theorem raise_moves{v:Coord→Form k}(hv:moves (lineX α) (cc (Polynomial.C β)) v)
  (hf:lineX α∣F):moves (lineX α) (cc (Polynomial.C β)) (raise v F):=by
 have he:Contact.defect (lineX α) (cc (Polynomial.C β)) (raise v F)=
   Contact.defect (lineX α) (cc (Polynomial.C β)) v-(lineX α)^3*F:=by
  simp only[Contact.defect,raise,Matrix.cons_val]
  ring
 rw[moves,he]
 refine dvd_sub hv ?_
 rw[pow_succ]
 exact mul_dvd_mul_left _ hf

theorem motion_moves(hp:P.eval α=β)(hz:Z₀.eval α=0)(A:Polynomial k):
  moves (lineX α) (cc (Polynomial.C β)) (motion P Z₀ A):=by
 have hh:=(perturb_moves hp hz).map (dial A).toRingHom
 change moves (dial A (lineX α)) (dial A (cc (Polynomial.C β))) (motion P Z₀ A) at hh
 rwa[lineX,algHom_C,algHom_C,algebraMap_eq] at hh

theorem corrected_moves(hp:P.eval α=β)(hz:Z₀.eval α=0)
  (hw:localX α∣W)(A:Polynomial k)(Q:Form k):
  moves (lineX α) (cc (Polynomial.C β)) (corrected P Z₀ A W Q):=
 raise_moves (motion_moves hp hz A) (dvd_mul_of_dvd_left (map_dvd cc hw) _)

theorem corrected_pole(hd:D∣Z₀)(P A W:Polynomial k)(Q:Form k):
  cc D∣corrected P Z₀ A W Q 0-cc P:=by
 change cc D∣dial A (perturb P Z₀ 0)-cc P
 rw[perturb,Pi.add_apply,arc_eq]
 change cc D∣dial A (cc P+xx 0*cc Z₀)-cc P
 rw[map_add,map_mul,algHom_C,algHom_C,algebraMap_eq,add_sub_cancel_left]
 exact dvd_mul_of_dvd_right (map_dvd cc hd) _

theorem trial_total{v:Coord→Form k}(ht:∀i,TiltBound g d (v i))
  (hf:altitude d F≤h):TiltBound g h (aeval v F):=by
 rw[F.as_sum,map_sum]
 refine TiltBound.sum fun x hx=> ?_
 have he:=altitude_iff.mp hf x hx
 rw[deg_eq,mul_add,mul_add,mul_add,←add_assoc,←add_assoc,←add_assoc] at he
 rw[mono_eq]
 simp only[map_mul,map_pow,aeval_C,aeval_X,algebraMap_eq]
 exact(((((TiltBound.const (P:=F.coeff x) le_rfl g).mul ((ht 0).pow _)).mul
  ((ht 1).pow _)).mul ((ht 2).pow _)).mul ((ht 3).pow _)).mono he

end Aster71.Sprig
end
end

/- AsterSprigCoefficient71 -/
section
/-! Actual corrected coefficients inherit all local divisibilities and the reduced height at infinity. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Sprig
open Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable{g:ℕ}{A B P D W:Polynomial k}{L M:ℤ}
variable{δ ε γ:ℕ}

variable{ι:Type}{pin msg:ι→k}
variable{J:Finset ι}{μ:ι→ℕ}{Z₀:Polynomial k}
open Banner
variable{v₀:Coord→Form k}{T:Labels k}{S:Axis k}{z:k}

theorem trial_eq(hh:Deep (n+1) (aeval v₀ H))(hx:x.degree≤n)(G:Form k):
  (aeval v₀ (F-H*G)).coeff x=(aeval v₀ F).coeff x:=by
 rw[map_sub,map_mul,MvPolynomial.coeff_sub,
  deep_iff.mp (hh.right _) _ (Nat.lt_succ_of_le hx),sub_zero]

theorem trial_congruent(hh:Deep (n+1) (aeval v₀ H))(hx:x.degree≤n)
  (he:H∣F-G):(aeval v₀ F).coeff x=(aeval v₀ G).coeff x:=by
 obtain⟨Q,hQ⟩:=he
 rw[←trial_eq (F:=F) hh hx Q,←hQ,sub_sub_cancel]

theorem trial_height(hh:Deep (n+1) (aeval v₀ H))(hx:x.degree≤n)
  (ht:∀i,TiltBound g d (v₀ i))(hp:T∈retain H l a w d b r)
  (z:k)(i:ℕ)(he:(aeval v₀ (atLabel z i T)).coeff x≠0):
  ((aeval v₀ (atLabel z i T)).coeff x).natDegree+r<b+g*x.degree:=by
 obtain⟨A,hA,G,hG,hd⟩:=label_height hp z i
 have hg:=trial_congruent hh hx hd
 rw[map_mul,aeval_C,algebraMap_eq,MvPolynomial.coeff_C_mul] at hg
 have hG':G≠0:=fun hz=>mul_ne_zero hA he (hg.trans (by rw[hz,map_zero];rfl))
 obtain⟨y,hy⟩:=support_nonempty.mpr hG'
 have hp':=(Nat.zero_le _).trans_lt (phys_mem.mp hG _ hy).2
 have hh':=((physical_iff hp').mp hG).2
 have hh₁:=trial_total ht (F:=G) le_rfl x
 rw[←hg,Polynomial.natDegree_mul hA he] at hh₁
 omega

theorem trial_grid[CharP k 2130706433](hh:Deep (n+1) (aeval v₀ H))(hx:x.degree≤n)
  (hv:moves (lineX α) (cc (Polynomial.C β)) v₀)
  (hf:lineX α^m∣tube α β (F-H*G)):
  localX α^m∣(aeval v₀ F).coeff x:=by
 rw[←trial_eq (F:=F) hh hx G]
 have hd:lineX α^m∣aeval v₀ (F-H*G):=hv.passes cc hf
 rw[lineX,←map_pow,C_dvd_iff_dvd_coeff] at hd
 exact hd x

theorem trial_pole(hh:Deep (n+1) (aeval v₀ H))(hx:x.degree≤n)
  (hc:IsCoprime D A)(hd:cc D^m∣aeval v₀ (cc (A^l)*F-H*G)):
  D^m∣(aeval v₀ F).coeff x:=by
 rw[←map_pow,C_dvd_iff_dvd_coeff] at hd
 have hu:=hd x
 rw[trial_eq hh hx,map_mul,aeval_C,algebraMap_eq,MvPolynomial.coeff_C_mul] at hu
 exact hc.pow_left.pow_right.dvd_of_dvd_mul_left hu

end Aster71.Sprig
end
end

/- AsterSprigZero71 -/
section
/-! Direct root counting with the label loss and the separant slack included. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Sprig
open Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable{g:ℕ}{A B P D W:Polynomial k}{L M:ℤ}
variable{δ ε γ:ℕ}

variable{ι:Type}{pin msg:ι→k}
variable{J:Finset ι}{μ:ι→ℕ}{Z₀:Polynomial k}
open Banner
variable{v₀:Coord→Form k}{T:Labels k}{S:Axis k}{z:k}

theorem trial_roots(hd:D≠0)(hi:Function.Injective pin)
  (hs:∀i∈J,IsCoprime D (localX (pin i)))(hp:P≠0)
  (hh:∀i∈J,localX (pin i)^(μ i)∣P)(hr:D^m∣P):
  D.natDegree*m+(∑i∈J,μ i)≤P.natDegree:=by
 have hc:IsCoprime D (bundle pin J μ):=
  IsCoprime.prod_right fun i hi=>(hs i hi).pow_right
 have he:=hc.pow_left.mul_dvd hr (bundle_dvd hi hh)
 have ht:=Polynomial.natDegree_le_of_dvd he hp
 rwa[Polynomial.natDegree_mul (pow_ne_zero _ hd) (bundle_monic ..).ne_zero,
  Polynomial.natDegree_pow,mul_comm m,bundle_degree] at ht

theorem root_credit(L δ γ u N h b s x y:ℕ)
  (hs:s+δ=L+γ)(hb:b+e*(L+γ)=m*N+h*a)
  (hv:m*N≤y+e*s)(hf:h*(a-i)+y≤x)
  (ht:x+r<b+(g+u*δ)*j)(hj:g*j+h*i≤r)(hi:u*j≤e):False:=by
 rw[←hs,mul_add] at hb
 rw[add_mul,mul_right_comm u] at ht
 have h₁:=Nat.mul_le_mul_right δ hi
 have h₂:h*a≤h*(a-i)+h*i:=by
  rw[←mul_add]
  exact Nat.mul_le_mul_left h (by omega)
 omega

theorem pole_dvd(hh:Deep (n+1) (aeval v₀ H))(hx:x.degree≤n)
  (hc:IsCoprime D S.determinant)(hr:S.residue D z P)
  (hv:cc D∣v₀ 0-cc P)
  (hp:T∈archive pin msg μ H D (S.swap l) l a w d b)(i:ℕ):
  D^(a-i)∣(aeval v₀ (atLabel z i T)).coeff x:=by
 have he:(aeval v₀).toRingHom (cc D) ∣
   (aeval v₀).toRingHom (xx 0)-(aeval v₀).toRingHom (cc P):=by
  simpa only[AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,aeval_C,algebraMap_eq,aeval_X]
   using hv
 obtain⟨G,hG⟩:=label_pole hr he hp i
 apply trial_pole (G:=G) (l:=l) hh hx hc
 change (aeval v₀ (cc D))^(a-i)∣aeval v₀ _ at hG
 rwa[aeval_C,algebraMap_eq] at hG

end Aster71.Sprig
end
end

/- AsterSprigVanish71 -/
section
/-! Counting trial roots forces every coefficient in the indicated weighted triangle to vanish. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Sprig
open Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable{g:ℕ}{A B P D W:Polynomial k}{L M:ℤ}
variable{δ ε γ:ℕ}

variable{ι:Type}{pin msg:ι→k}
variable{J:Finset ι}{μ:ι→ℕ}{Z₀:Polynomial k}
open Banner
variable{v₀:Coord→Form k}{T:Labels k}{S:Axis k}{z:k}

namespace Hit
variable[CharP k 2130706433](ctx:Hit pin msg J μ H P Z₀ d γ δ g)
include ctx

theorem cancel(hl:Lift P Z₀ (locator pin J) H γ g (ε*δ) n A Q)
  (hd:D≠0)(hz:D∣Z₀)(hs:∀i∈J,IsCoprime D (localX (pin i)))
  (hc:IsCoprime D S.determinant)(hr:S.residue D z P)
  (hp:T∈layer (archive pin msg (fun i=>m-e*μ i) H D (S.swap l) l a w d b) H l a w d b r)
  (hb:b+e*(altitude d H+γ)=m*J.card+D.natDegree*a)
  (hx:x.degree≤n)(h₁:g*x.degree+D.natDegree*i≤r)(h₂:ε*x.degree≤e):
  (aeval (corrected P Z₀ A (locator pin J) Q) (atLabel z i T)).coeff x=0:=by
 by_contra he
 have ht:=trial_height hl.depth hx
  (hl.height_all ctx.degree ctx.reach (by rw[locator_degree,ctx.count])) hp.2 z i he
 have hg:=label_grid hp.1 z i
 have hv:=pole_dvd hl.depth hx hc hr (corrected_pole hz _ _ _ _) hp.1 i
 have hu (j) (hj:j∈J):localX (pin j)^(m-e*μ j) ∣
   (aeval (corrected P Z₀ A (locator pin J) Q) (atLabel z i T)).coeff x:=by
  obtain⟨G,hG⟩:=hg j
  exact trial_grid hl.depth hx
   (corrected_moves (ctx.hits j hj) (ctx.zero j hj) (local_factor hj) A Q) hG
 exact root_credit _ _ _ _ _ _ _ _ _ _ ctx.mass hb (sum_shortfall J μ e m)
  (trial_roots hd ctx.inj hs he hu hv) ht h₁ h₂

end Hit
end Aster71.Sprig
end
end

/- AsterSprigArrange71 -/
section
/-! Invert the scaled motion on the uncorrected chart, carrying vanishing to ordinary sample order. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Sprig
open Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable{g:ℕ}{A B P D W:Polynomial k}{L M:ℤ}

variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

variable{Z₀:Polynomial k}{y₀ y₁:Coord→MvPolynomial Coord E}
 {ψ:MvPolynomial Coord E →ₐ[E] MvPolynomial Coord E}
 {u₀:MvPolynomial Coord E}{Φ:Type} [Field Φ]
 {φ:MvPolynomial Coord E →+* Φ}

theorem reverse_dial(hy:∀i,CE (ν A)*y₁ i=y₀ i)(F:Form k):
  aeval y₁ (toE (dial A F))=aeval y₀ (toE F):=by
 induction F using MvPolynomial.induction_on with
 | C p=>rw[algHom_C,algebraMap_eq,map_C,aeval_C,aeval_C]
 | add F G h₁ h₂=>simp only[map_add,h₁,h₂]
 | mul_X F i ih=>
  simp only[map_mul,ih,dial_var,map_C,map_X,aeval_C,algebraMap_eq,aeval_X,hy]

theorem reverse_motion[CharP k 2130706433](hz:Z₀≠0)(ha:A≠0)(P:Polynomial k):
  ∃ψ:MvPolynomial Coord E →ₐ[E] MvPolynomial Coord E,
   (∀n F,Deep n F→ψ (toE F)∈thick (point E P) n) ∧
   (∀i,ψ (toE (motion P Z₀ A i))=XE i):=by
 obtain⟨y,hy,he⟩:=Contact.inverse (E:=E) hz
 let t (i:Coord):=CE (ν A)⁻¹*y i
 have hu (i):CE (ν A)*t i=y i:=by
  have h:ν A≠0:=(map_ne_zero_iff _ (IsFractionRing.injective ..)).mpr ha
  rw[show t i=_ from rfl,←mul_assoc,←map_mul,mul_inv_cancel₀ h,map_one,one_mul]
 refine⟨(around (-point E P)).comp (aeval t),?_,?_⟩
 · intro n F hf
   change around (point E P) (around (-point E P) (aeval t (toE F)))∈idealOfVars Coord E^n
   rw[around_around]
   refine map_origin (F:=aeval t)
    (fun i=>by rw[aeval_X];exact Ideal.mul_mem_left _ _ (hy i)) ?_
   rw[mem_pow_idealOfVars_iff']
   intro x hx
   rw[coeff_map,deep_iff.mp hf x hx,map_zero]
 intro i
 rw[AlgHom.comp_apply,motion,reverse_dial hu]
 have hi:=Contact.arrange (P:=P) y he (xx i)
 rw[aeval_X,map_X] at hi
 rw[hi]
 simpa using around_around (-point E P) (XE i)

end Aster71.Sprig
end
end

end
