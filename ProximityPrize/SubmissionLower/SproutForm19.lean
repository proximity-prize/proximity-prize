import ProximityPrize.SubmissionLower.BevelPoint
import Mathlib.Tactic
import ProximityPrize.SubmissionLower.Grid01
import ProximityPrize.SubmissionLower.LinearSmallFast19
set_option autoImplicit false
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1400000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
section
noncomputable section
namespace Aster71.Contact.Spring
open Finset Polynomial
open scoped Classical
variable{k:Type} [Field k]{α β:k}{n i j t r m d w:ℕ}
local notation "Form₄" => Form k
local notation "T" => Polynomial (Form k)
local notation "cc" => MvPolynomial.C (σ:=Fin 4) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Fin 4)
section Separated
variable{S:Type} [CommRing S]
/-- Evaluation on infinitely many scalars detects a polynomial even in an
infinitesimal neighbourhood.  The coefficient ring may have zero divisors. -/
theorem detect(φ:k →+* S)(P:Polynomial S)(B:Set k)(hb:B.Infinite)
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
 exact absurd (detect φ Q _ (hb.diff (Set.finite_singleton a)) h') hn
termination_by P.natDegree
theorem constant_divisor[Infinite k](φ:k →+* S){P:Polynomial S}{a:S}
  (h:∀b:S,a∣P.eval b):C a∣P:=by
 let I:=Ideal.span ({a}:Set S)
 let π:=Ideal.Quotient.mk I
 have him:P.map π=0:=by
  refine detect (π.comp φ) _ Set.univ Set.infinite_univ (fun b _=> ?_)
  change (P.map π).eval (π (φ b))=0
  rw[eval_map,eval₂_at_apply]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (h _))
 apply(C_dvd_iff_dvd_coeff ..).mpr
 intro i
 have hi:=congrArg (fun x:Polynomial (S ⧸ I)=>x.coeff i) him
 rw[coeff_map,coeff_zero] at hi
 exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hi)
end Separated
def top(α:k):T:=C (xx 3)+C (lineX α)*Polynomial.X
def plug(α β:k):T →+* T:=
 eval₂RingHom (C.comp (tube α β).toRingHom) (-24*top α)
theorem plug_C(α β:k)(F:Form₄):plug α β (C F)=C (tube α β F):=by
 simp[plug]
theorem plug_X(α β:k):plug α β Polynomial.X= -24*top α:=by simp[plug]
def Flat(α β:k)(m:ℕ)(P:T):=C (lineX α^m)∣plug α β P
theorem flat_iff[Infinite k]{P:T}:
  Flat α β m P↔ ∀y,lineX α^m∣eval y (plug α β P):=by
 constructor
 · intro h y
   have he:=map_dvd (evalRingHom y) (show C (lineX α^m)∣plug α β P from h)
   simpa using he
 · exact constant_divisor ((cc).comp (C:k →+* Polynomial k))
end Aster71.Contact.Spring
end
end
section
noncomputable section
namespace Aster71.Contact.Spring
open Finset Polynomial
open scoped Classical
variable{k:Type} [Field k]{α β:k}{n i j t r m d w:ℕ}
local notation "Form₄" => Form k
local notation "T" => Polynomial (Form k)
local notation "cc" => MvPolynomial.C (σ:=Fin 4) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Fin 4)
variable{P Q:T}
def low(i:Fin 4):Derivation ℤ T T:=
 PolynomialModule.equivPolynomialSelf.compDer
  ((MvPolynomial.pderiv i:Derivation (Polynomial k) Form₄ Form₄).restrictScalars ℤ).mapCoeffs
theorem low_coeff(i:Fin 4)(P:T)(j:ℕ):
  (low i P).coeff j=MvPolynomial.pderiv i (P.coeff j):=rfl
theorem low_C(i:Fin 4)(f:Form₄):
  low i (C f)=C (MvPolynomial.pderiv i f):=by
 ext j
 simp only[low_coeff,coeff_C]
 split<;>simp
theorem low_X(i:Fin 4):
  low i (Polynomial.X:T)=0:=by
 ext j
 simp only[low_coeff,coeff_X,coeff_zero]
 split<;>simp
def diff(i:Fin 5):Derivation ℤ T T:=
 if h:i.val<4 then low ⟨i.val,h⟩ else derivative'.restrictScalars ℤ
theorem diff_four(P:T):diff 4 P=derivative P:=by
 rw[diff,dif_neg (by decide)]
 rfl
theorem diff_num(i:Fin 5)(f:Polynomial k):
  diff i (C (cc f))=0:=by
 rw[diff]
 split
 · rw[low_C,MvPolynomial.pderiv_C,map_zero]
 · exact derivative_C
end Aster71.Contact.Spring
end
end
section
noncomputable section
namespace Aster71.Contact.Spring
open Finset Polynomial
open scoped Classical
variable{k:Type} [Field k]{α β:k}{n i j t r m d w:ℕ}
local notation "Form₄" => Form k
local notation "T" => Polynomial (Form k)
local notation "cc" => MvPolynomial.C (σ:=Fin 4) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Fin 4)
set_option maxHeartbeats 210000
variable{P Q:T}
def mult{R:Type} [CommRing R](P:R)(d:Derivation ℤ R R):Derivation ℤ R R:=P•d
theorem mult_apply{R:Type} [CommRing R](P:R)(d:Derivation ℤ R R)(Q:R):
  mult P d Q=P*d Q:=rfl
def sidestep(α:k)(i:Fin 5):Derivation ℤ T T:=
 mult (C (lineX α)) (diff i)+if h:(i:ℕ)+1<5 then
  mult (((i:ℕ)+1:ℕ):T) (diff ⟨(i:ℕ)+1,h⟩) else 0
def minus{R:Type} [CommRing R](x y:Derivation ℤ R R):Derivation ℤ R R:=
 x+mult (-1) y
theorem minus_apply{R:Type} [CommRing R](x y:Derivation ℤ R R)(P:R):
  minus x y P=x P-y P:=by
 change x P+(-1)*y P=x P-y P
 ring
def direct(α:k)(i:Fin 5):Derivation ℤ T T:=
 ![low (k:=k) 0,minus (mult (C (lineX α)) (low 0)) (low 1),
   minus (mult (C (lineX α)) (low 1)) (low 2),minus (mult (C (lineX α)) (low 2)) (low 3),diff (k:=k) 4] i
def scale(i:Fin 5):ℤ:= ![1,1,-2,6,-24] i
theorem sidestep_apply(α:k)(i:Fin 5)(P:T):
  sidestep α i P=C (lineX α)*diff i P +
   if h:(i:ℕ)+1<5 then ((((i:ℕ)+1:ℕ):T)*diff ⟨(i:ℕ)+1,h⟩ P) else 0:=by
 unfold sidestep
 split<;>simp[Derivation.add_apply,mult_apply]
theorem direct_num(α:k)(i:Fin 5)(f:Polynomial k):
  direct α i (C (cc f))=0:=by
 have hx (j:Fin 4):low j (C (cc f))=0:=by rw[low_C,MvPolynomial.pderiv_C,map_zero]
 fin_cases i
 · exact hx 0
 · change minus (mult (C (lineX α)) (low 0)) (low 1) (C (cc f))=0
   rw[minus_apply,mult_apply,hx,hx,mul_zero];exact sub_self _
 · change minus (mult (C (lineX α)) (low 1)) (low 2) (C (cc f))=0
   rw[minus_apply,mult_apply,hx,hx,mul_zero];exact sub_self _
 · change minus (mult (C (lineX α)) (low 2)) (low 3) (C (cc f))=0
   rw[minus_apply,mult_apply,hx,hx,mul_zero];exact sub_self _
 · exact diff_num 4 f
theorem side_num(α:k)(i:Fin 5)(f:Polynomial k):
  sidestep α i (C (cc f))=0:=by
 rw[sidestep_apply]
 split<;>simp[diff_num]
theorem diff_mul_num(i:Fin 5)(f:Polynomial k)(P:T):
  diff i (C (cc f)*P)=C (cc f)*diff i P:=by
 rw[Derivation.leibniz,diff_num,smul_eq_mul,smul_eq_mul,mul_zero,add_zero]
end Aster71.Contact.Spring
end
end
section
noncomputable section
namespace Aster71.Contact.Spring
open Finset Polynomial
open scoped Classical
variable{k:Type} [Field k]{α β:k}{n i j t r m d w:ℕ}
local notation "Form₄" => Form k
local notation "T" => Polynomial (Form k)
local notation "cc" => MvPolynomial.C (σ:=Fin 4) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Fin 4)
variable{u:Fin 5}
def Moves(α β:k)(u:Fin 5)(P:T):Prop:=
 direct α u (plug α β P)=(scale u:T)*plug α β (sidestep α u P)
theorem Moves.add{P Q:Polynomial (Form k)}(h:Moves α β u P)(g:Moves α β u Q):Moves α β u (P+Q):=by
 unfold Moves at h g ⊢
 rw[map_add,map_add,h,g,map_add,map_add,mul_add]
theorem Moves.mul{P Q:Polynomial (Form k)}(h:Moves α β u P)(g:Moves α β u Q):Moves α β u (P*Q):=by
 unfold Moves at h g ⊢
 rw[map_mul,Derivation.leibniz,h,g,Derivation.leibniz]
 simp only[smul_eq_mul,map_add,map_mul]
 ring
theorem Moves.num(α β:k)(u:Fin 5)(p:Polynomial k):
  Moves α β u (C (cc p)):=by
 rw[Moves,plug_C,tube_C,direct_num,side_num,map_zero,mul_zero]
theorem diff_outer(u:Fin 5):
  diff u (Polynomial.X:T)=if u.val<4 then 0 else 1:=by
 rw[diff]
 split
 · rw[low_X]
 · exact derivative_X
theorem diff_inner(u:Fin 5)(j:Fin 4):
  diff u (C (xx j):T)=if u.val=j.val then 1 else 0:=by
 rw[diff]
 split
 next h=>
  rw[low_C,MvPolynomial.pderiv_X]
  simp[Pi.single_apply,Fin.ext_iff,eq_comm]
 next h=>
  rw[if_neg (by omega)]
  exact derivative_C
theorem deriv_ofnat{R:Type} [CommRing R](D:Derivation ℤ R R)(n:ℕ) [n.AtLeastTwo]:
  D (OfNat.ofNat n:R)=0:=D.map_natCast n
theorem Moves.outer(α β:k)(u:Fin 5):Moves α β u Polynomial.X:=by
 have h₂₄ (v:Fin 4):low v (24:T)=0:=(low v).map_natCast 24
 rw[Moves,plug_X,sidestep_apply]
 simp only[diff_outer]
 fin_cases u <;>
  norm_num[h₂₄,scale,direct,minus_apply,mult_apply,top,low_C,low_X,
   MvPolynomial.pderiv_X,MvPolynomial.pderiv_C,diff_four,
   Derivation.leibniz,Derivation.map_natCast,deriv_ofnat,_root_.map_ofNat,
   smul_eq_mul,derivative_mul,plug_C,lineX,tube_C]<;>ring
end Aster71.Contact.Spring
end
end
section
noncomputable section
namespace Aster71.Contact.Spring
open Finset Polynomial
open scoped Classical
variable{k:Type} [Field k]{α β:k}{n i j t r m d w:ℕ}
local notation "Form₄" => Form k
local notation "T" => Polynomial (Form k)
local notation "cc" => MvPolynomial.C (σ:=Fin 4) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Fin 4)
theorem Moves.inner(α β:k)(u:Fin 5)(j:Fin 4):Moves α β u (C (xx j)):=by
 have h₂ (v:Fin 4):low v (2:T)=0:=(low v).map_natCast 2
 have h₆ (v:Fin 4):low v (6:T)=0:=(low v).map_natCast 6
 rw[Moves,plug_C,tube_X,sidestep_apply]
 simp only[diff_inner]
 fin_cases j<;>fin_cases u <;>
  norm_num[h₂,h₆,scale,direct,minus_apply,mult_apply,low_C,low_X,
   MvPolynomial.pderiv_X,MvPolynomial.pderiv_C,diff_four,lead,
   Derivation.leibniz,Derivation.map_natCast,deriv_ofnat,_root_.map_ofNat,
   smul_eq_mul,derivative_pow,derivative_mul,plug_C,lineX,tube_C]<;>ring
theorem all_moves(α β:k)(u:Fin 5)(P:T):Moves α β u P:=by
 have hF (f:Form₄):Moves α β u (C f):=by
  induction f using MvPolynomial.induction_on with
  | C f=>exact Moves.num α β u f
  | add f g hf hg=>rw[map_add];exact hf.add hg
  | mul_X f j hf=>rw[map_mul];exact hf.mul (Moves.inner α β u j)
 induction P using Polynomial.induction_on' with
 | add p q hp hq=>exact hp.add hq
 | monomial n f=>
  rw[←C_mul_X_pow_eq_monomial]
  induction n with
  | zero=>rw[pow_zero,mul_one];exact hF f
  | succ n h=>rw[pow_succ,←mul_assoc];exact h.mul (Moves.outer α β u)
end Aster71.Contact.Spring
end
end
section
noncomputable section
namespace Aster71.Contact.Spring
open Finset Polynomial
open scoped Classical
variable{k:Type} [Field k]{α β:k}{n i j t r m d w:ℕ}
local notation "Form₄" => Form k
local notation "T" => Polynomial (Form k)
local notation "cc" => MvPolynomial.C (σ:=Fin 4) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Fin 4)
variable[CharP k 2130706433]
theorem scale_unit(u:Fin 5):IsUnit (scale u:T):=by
 let φ:k →+* T:=C.comp ((cc).comp (C:k →+* Polynomial k))
 have hn (i:ℕ) (hi:0< i) (he:i≤24):(i:k)≠0:=by
  exact(CharP.cast_eq_zero_iff k 2130706433 i).not.mpr
   (fun h=>by have:=Nat.le_of_dvd hi h;omega)
 have hu:(scale u:k)≠0:=by
  have h₂:(2:k)≠0:=hn 2 (by decide) (by decide)
  have h₆:(6:k)≠0:=hn 6 (by decide) (by decide)
  have h₂₄:(24:k)≠0:=hn 24 (by decide) (by decide)
  fin_cases u<;>norm_num[scale,h₂,h₆,h₂₄]
 have:=(isUnit_iff_ne_zero.mpr hu).map φ
 rw[map_intCast] at this
 exact this
theorem Flat.step{P:Polynomial (Form k)}(h:Flat α β m P)(u:Fin 5):
  Flat α β m (sidestep α u P):=by
 unfold Flat at *
 apply(scale_unit (k:=k) u).dvd_mul_left.mp
 have hh:=all_moves α β u P
 unfold Moves at hh
 rw[←hh]
 obtain⟨Q,hQ⟩:=h
 rw[hQ,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
 have hm:direct α u (C (lineX α^m))=0:=by
  rw[lineX,←map_pow (cc),direct_num]
 rw[hm,mul_zero,add_zero]
 exact dvd_mul_right _ _
def mixed(l:List (Fin 5))(P:T):T:=l.foldl (fun Q u=>diff u Q) P
def shifted(α:k)(l:List (Fin 5))(P:T):T:=
 l.foldl (fun Q u=>sidestep α u Q) P
theorem Flat.iter{P:Polynomial (Form k)}(h:Flat α β m P)(l:List (Fin 5)):
  Flat α β m (shifted α l P):=by
 induction l generalizing P with
 | nil=>exact h
 | cons i l ih=>exact ih (h.step i)
theorem mixed_add(l:List (Fin 5))(P Q:T):
  mixed l (P+Q)=mixed l P+mixed l Q:=by
 induction l generalizing P Q with
 | nil=>rfl
 | cons i l ih=>
  change mixed l (diff i (P+Q))=mixed l (diff i P)+mixed l (diff i Q)
  rw[map_add,ih]
theorem mixed_num(l:List (Fin 5))(F:Polynomial k)(P:T):
  mixed l (C (cc F)*P)=C (cc F)*mixed l P:=by
 induction l generalizing P with
 | nil=>rfl
 | cons i l ih=>
  change mixed l (diff i (C (cc F)*P))=C (cc F)*mixed l (diff i P)
  rw[diff_mul_num,ih]
end Aster71.Contact.Spring
end
end
section
noncomputable section
namespace Aster71.Contact.Spring
open Finset Polynomial
open scoped Classical
variable{k:Type} [Field k]{α β:k}{n i j t r m d w:ℕ}
local notation "Form₄" => Form k
local notation "T" => Polynomial (Form k)
local notation "cc" => MvPolynomial.C (σ:=Fin 4) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Fin 4)
variable[CharP k 2130706433]
def mark:List (Fin 5)→ℕ
 | []=>0
 | x :: u=>x.val+mark u
theorem mixed_zero(u:List (Fin 5)):mixed u (0:T)=0:=by
 induction u with
 | nil=>rfl
 | cons i u ih=>
  change mixed u (diff i (0:T))=0
  rw[map_zero,ih]
theorem mixed_numeral(u:List (Fin 5))(n:ℕ)(P:T):
  mixed u ((n:T)*P)=(n:T)*mixed u P:=by
 have he:=mixed_num u n P
 simpa only[map_natCast] using he
theorem mixed_side(α:k)(u:List (Fin 5))(i:Fin 5)(P:T):
  mixed u (sidestep α i P) =
  C (lineX α)*mixed (i::u) P +
  if h:i.val+1<5 then ((i.val+1:ℕ):T)*mixed (⟨i.val+1,h⟩::u) P else 0:=by
 rw[sidestep_apply,mixed_add,lineX,mixed_num]
 split
 · rw[mixed_numeral]
   rfl
 · rw[mixed_zero]
   rfl
variable{R:Type} [CommRing R]
theorem mixed_side_exact(f:T →+* R)(α:k)(u:List (Fin 5))(i:Fin 5)(P:T)
  (hz:∀j:Fin 5,i.val<j.val→f (mixed (j::u) P)=0):
  f (mixed u (sidestep α i P))=f (C (lineX α))*f (mixed (i::u) P):=by
 rw[mixed_side,map_add,map_mul]
 split
 next h=>rw[map_mul,hz ⟨i.val+1,h⟩ (by simp),mul_zero,add_zero]
 · rw[map_zero,add_zero]
theorem triangle(f:T →+* R)(α:k)(u:List (Fin 5))(P:T)
  (hz:∀v:List (Fin 5),v.length=u.length→mark u< mark v→f (mixed v P)=0):
  f (shifted α u P)=f (C (lineX α))^u.length*f (mixed u P):=by
 induction u generalizing P with
 | nil=>simp[shifted,mixed]
 | cons i u ih=>
  have hz' (v:List (Fin 5)) (he:v.length=u.length) (hm:mark u< mark v):
    f (mixed v (sidestep α i P))=0:=by
   rw[mixed_side_exact f _ _ _ _ (fun j hj=>hz (j::v)
    (by simp[he]) (by simp only[mark];omega)),hz (i::v) (by simp[he])
      (by simp only[mark];omega),mul_zero]
  change f (shifted α u (sidestep α i P))=_
  rw[ih _ hz',mixed_side_exact f _ _ _ _ (fun j hj=>hz (j::u) rfl
   (by simp only[mark];omega)),List.length_cons,pow_succ,mul_assoc]
theorem mark_le(u:List (Fin 5)):mark u≤4*u.length:=by
 induction u with
 | nil=>simp[mark]
 | cons i u ih=>
  rw[mark,List.length_cons]
  omega
end Aster71.Contact.Spring
end
end
section
noncomputable section
namespace Aster71.Contact.Spring
open Finset
open scoped Classical
variable{k:Type} [Field k]{α β:k}{n i j t r m d w:ℕ}
local notation "Form₄" => Form k
local notation "T" => Polynomial (Form k)
local notation "cc" => MvPolynomial.C (σ:=Fin 4) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Fin 4)
open Koala73.Geometry Koala73.Loom Koala73.Pivot7101 Layers Raw Census
open MvPolynomial
/- The order-five contact identity and the change of variables below use
the corresponding parts of FourthEquation18 and ExtraEquation18 from the
Harry0597 certificate #1020, adapting espitau #1015, a12a547da9757db47b87bd1545a094bec36fa519.
Here the interpolation polynomial and both order parameters are arbitrary. -/
def last(P:Polynomial k):=Polynomial.derivative (state P 3)
theorem higher(α:k)(P:Polynomial k):
  localX α^5∣4*defect (localX α) (Polynomial.C (P.eval α)) (state P)+localX α^4*last P:=by
 induction P using Polynomial.induction_on with
 | C x=>simp[last,defect,state]
 | add P Q hp hq=>
  convert dvd_add hp hq using 1
  simp only[last,Polynomial.eval_add,state_add,defect,map_add,Pi.add_apply]
  ring
 | monomial n x hp=>
  generalize he:Polynomial.C x*Polynomial.X^n=P at hp
  rw[pow_succ _ n,←mul_assoc,he,Polynomial.eval_mul,Polynomial.eval_X]
  have h:4*defect (localX α) (Polynomial.C (P.eval α*α)) (state (P*Polynomial.X)) +
    localX α^4*last (P*Polynomial.X)=Polynomial.C α *
    (4*defect (localX α) (Polynomial.C (P.eval α)) (state P)+localX α^4*last P) +
    localX α^5*last P:=by
   rw[last,last,state_mul]
   simp only[defect,tick,Matrix.cons_val,Pi.add_apply,localX,map_mul,
    Polynomial.derivative_add,Polynomial.derivative_mul,Polynomial.derivative_X,state,
    Polynomial.derivative_ofNat]
   ring
  rw[h]
  exact dvd_add (dvd_mul_of_dvd_right hp _) (dvd_mul_right ..)
def readAt(P:Polynomial k):T →+* Polynomial k:=
 Polynomial.eval₂RingHom (eval (state P)) (last P)
theorem readAt_C(P:Polynomial k)(f:Polynomial k):
  readAt P (Polynomial.C (cc f))=f:=by simp[readAt]
theorem readAt_line(P:Polynomial k)(α:k):
  readAt P (Polynomial.C (lineX α))=localX α:=readAt_C P _
variable[CharP k 2130706433]
theorem read_exact{P:Polynomial k}(hp:P.eval α=β)
  {Q:Polynomial (Form k)}(hF:Flat α β m Q):
  localX α^m∣readAt P Q:=by
 subst β
 obtain⟨y,h₁,h₂,h₃,h₄⟩:=
  (state_moves α P).output (six_unit (RingHom.id (Polynomial k)))
 have ht (U:Form k):eval y (tube α (P.eval α) U)=eval (state P) U:=by
  induction U using MvPolynomial.induction_on with
  | C p=>rw[tube_C,eval_C,eval_C]
  | add U V h k=>rw[map_add,map_add,map_add,h,k]
  | mul_X U i ih=>
   rw[map_mul,map_mul,map_mul,ih,tube_X,eval_X]
   congr 1
   fin_cases i<;>simp[lead,lineX,eval_C,eval_X,h₁,h₂,h₃,h₄]
 have h:=higher α P
 rw[defect,h₁,h₂,h₃,h₄,show localX α^5=localX α^4*localX α by ring] at h
 have he:localX α∣24*y 3+last P:=by
  apply(mul_dvd_mul_iff_left (pow_ne_zero 4 (show localX α≠0 from Polynomial.X_sub_C_ne_zero α))).mp
  convert h using 1
  ring
 obtain⟨z,hz⟩:=he
 let w:=Polynomial.C (24:k)⁻¹
 have hn:(24:k)≠0:=by
  simpa only[Nat.cast_ofNat] using (CharP.cast_eq_zero_iff k 2130706433 24).not.mpr (by decide)
 have hw:24*w=1:=by
  rw[show w=Polynomial.C (24:k)⁻¹ by rfl,←map_ofNat (Polynomial.C (R:=k)),←map_mul,
   mul_inv_cancel₀ hn,map_one]
 let r:= -(w*z)
 have hs: -(last P)=24*(y 3+localX α*r):=by
  change -last P=24*(y 3+localX α * -(w*z))
  calc
   _=24*y 3-localX α*z:=by rw[←hz];ring
   _=24*y 3-localX α*(24*w)*z:=by rw[hw,mul_one]
   _=_:=by ring
 let ev:T →+* Polynomial k:=(eval y).comp (Polynomial.evalRingHom (cc r))
 have ev_C (F:Form k):ev (Polynomial.C F)=eval y F:=by simp[ev]
 have ev_X:ev Polynomial.X=r:=by simp[ev]
 have hh:=_root_.map_dvd ev (show Polynomial.C (lineX α^m)∣plug α (P.eval α) Q from hF)
 rw[ev_C,map_pow,lineX,eval_C] at hh
 have c (f:Form k):ev (plug α (P.eval α) (Polynomial.C f))=readAt P (Polynomial.C f):=by
  rw[plug_C,ev_C,ht]
  simp[readAt]
 have d:ev (plug α (P.eval α) Polynomial.X)=readAt P Polynomial.X:=by
  rw[plug_X,top,map_mul,map_neg,_root_.map_ofNat,map_add,map_mul,ev_C,ev_C,ev_X,
   eval_X,lineX,eval_C]
  rw[neg_mul,←hs,neg_neg]
  simp[readAt]
 have he (V:T):ev (plug α (P.eval α) V)=readAt P V:=by
  induction V using Polynomial.induction_on' with
  | add F G hf hg=>rw[map_add,map_add,hf,hg,map_add]
  | monomial i x=>
   rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_mul,c,map_pow,map_pow,d,map_mul,map_pow]
 rw[he] at hh
 exact hh
end Aster71.Contact.Spring
end
end
section
noncomputable section
namespace Aster71.Contact.Spring
open Finset Polynomial
open scoped Classical
variable{k:Type} [Field k]{α β:k}{n i j t r m d w:ℕ}
local notation "Form₄" => Form k
local notation "T" => Polynomial (Form k)
local notation "cc" => MvPolynomial.C (σ:=Fin 4) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Fin 4)
open Raw
def Below(d H t:ℕ)(Q:T):Prop:=
 ∀i,Q.coeff i≠0→altitude d (Q.coeff i)+i*d+t*d<H
variable{H:ℕ}
theorem nat_height(d a:ℕ):altitude d (a:Form₄)=0:=by
 have he:(a:Form₄)=cc (C (a:k)):=by simp
 apply Nat.eq_zero_of_le_zero
 rw[he,altitude_iff]
 intro x hx
 have h':=MvPolynomial.mem_support_iff.mp hx
 by_cases h:x=0
 · subst x
   simp
 · simp[MvPolynomial.coeff_C,h,Ne.symm h] at h'
theorem Below.next{Q:Polynomial (Form k)}(h:Below d H t Q)(u:Fin 5):
  Below d H (t+1) (diff u Q):=by
 intro i hi
 rw[diff] at hi ⊢
 split at hi
 next hu=>
  rw[dif_pos hu,low_coeff]
  rw[low_coeff] at hi
  have hh:=partial_height _ hi d
  have hf:Q.coeff i≠0:=fun he=>hi (by rw[he,map_zero])
  rw[Nat.add_mul,one_mul]
  have:=h i hf
  omega
 next hu=>
  rw[dif_neg hu]
  change (derivative Q).coeff i≠0 at hi
  change altitude d ((derivative Q).coeff i)+i*d+(t+1)*d<H
  rw[coeff_derivative] at hi ⊢
  have hl:=left_ne_zero_of_mul hi
  have hr:=right_ne_zero_of_mul hi
  have ht:=h (i+1) hl
  rw[altitude_mul hl hr,←Nat.cast_succ,nat_height,Nat.add_mul,one_mul]
  rw[Nat.add_mul,one_mul] at ht
  omega
theorem Below.mixed_bound{Q:Polynomial (Form k)}(h:Below d H t Q)
  (u:List (Fin 5)):Below d H (t+u.length) (mixed u Q):=by
 induction u generalizing t Q with
 | nil=>exact h
 | cons i u ih=>
  rw[List.length_cons,show t+(u.length+1)=t+1+u.length by omega]
  exact ih (h.next i)
theorem Below.spread{Q:Polynomial (Form k)}(h:Below d H t Q)
  {P:Polynomial k}(hp:P.natDegree≤d)(hn:readAt P Q≠0):
  (readAt P Q).natDegree+t*d<H:=by
 have hn':Q≠0:=fun he=>hn (by rw[he,map_zero])
 obtain⟨b,hb⟩:=Polynomial.support_nonempty.mpr hn'
 have ht:=h b (Polynomial.mem_support_iff.mp hb)
 have hd:(last P).natDegree≤d:=
  (natDegree_derivative_le ..).trans ((Nat.sub_le ..).trans (state_deg hp 3))
 suffices (readAt P Q).natDegree≤H-1-t*d by omega
 change (Q.eval₂ (MvPolynomial.eval (state P)) (last P)).natDegree≤_
 rw[eval₂_eq_sum,Polynomial.sum_def]
 apply Polynomial.natDegree_sum_le_of_forall_le
 intro i hi
 refine Polynomial.natDegree_mul_le.trans ((Nat.add_le_add (read_degree hp _)
  (Polynomial.natDegree_pow_le_of_le i hd)).trans ?_)
 have hv:=h i (Polynomial.mem_support_iff.mp hi)
 omega
end Aster71.Contact.Spring
end
end
section
noncomputable section
namespace Aster71.Contact.Spring
open Finset Polynomial
open scoped Classical
variable{k:Type} [Field k]{α β:k}{n i j t r m d w:ℕ}
local notation "Form₄" => Form k
local notation "T" => Polynomial (Form k)
local notation "cc" => MvPolynomial.C (σ:=Fin 4) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Fin 4)
open ProximityPrize.Benchmark Koala73.Protocol
open Koala73.Geometry Koala73.Loom Koala73.Pivot7101 Layers Raw Census
variable[CharP k 2130706433]{H:ℕ}
/-- At a hit, a step in a direction tangent to the interpolation tube
can be exchanged for an ordinary partial after spending one local zero. -/
theorem spend{Q:Polynomial (Form k)}{P:Polynomial k}
  (hp:P.eval α=β)(h:Flat α β m Q)(u:List (Fin 5))(hm:u.length≤ m)
  (hz:∀v:List (Fin 5),v.length=u.length→mark u< mark v →
     readAt P (mixed v Q)=0):
  localX α^(m-u.length)∣readAt P (mixed u Q):=by
 have he:=read_exact hp (h.iter u)
 rw[triangle _ _ _ _ hz,readAt_line] at he
 apply(mul_dvd_mul_iff_left (pow_ne_zero u.length
  (show localX α≠0 from Polynomial.X_sub_C_ne_zero α))).mp
 rw[←pow_add,Nat.add_sub_of_le hm]
 exact he
theorem vanishes{ι:Type}{pin msg:ι→k}(hi:Function.Injective pin)
  (J:Finset ι)(hj:J.card=178286){P:Polynomial k}(hd:P.natDegree≤132178)
  (hits:∀z∈J,P.eval (pin z)=msg z){Q:Polynomial (Form k)}
  (hc:∀z∈J,Flat (pin z) (msg z) m Q)
  (hh:Below 132178 H 0 Q)(hm:r≤ m)
  (hb:H+(r-1)*46108≤ m*178286)(u:List (Fin 5))(hu:u.length<r):
  readAt P (mixed u Q)=0:=by
 suffices hh':∀a:ℕ, ∀v:List (Fin 5),v.length<r →
   4*v.length-mark v=a→ readAt P (mixed v Q)=0 from hh' _ u hu rfl
 intro a
 induction a using Nat.strong_induction_on with
 | ind a ih=>
  intro v hv ha
  have hv':=mark_le v
  have hz (w:List (Fin 5)) (hw:w.length=v.length) (hy:mark v< mark w):
    readAt P (mixed w Q)=0:=
   ih (4*w.length-mark w) (by have:=mark_le w;omega) w (by omega) rfl
  by_contra hn
  have low:=roots_bound (J:=J) (μ:=fun _=>m-v.length) hi hn
   (fun j hj=>spend (hits j hj) (hc j hj) v (by omega) hz)
  rw[sum_const,hj,smul_eq_mul] at low
  have high:=(hh.mixed_bound v).spread hd hn
  omega
theorem family_vanishes(ρ:K →+* k)(fam:Family)(fit:Fits fam 132178)
  {Q:Polynomial (Form k)}(hc:∀z,Flat (grid ρ z) (word ρ fam z) m Q)
  (hh:Below 132178 H 0 Q)(hm:r≤ m)
  (hb:H+(r-1)*46108≤ m*178286)(u:List (Fin 5))(hu:u.length<r)
  {z:K}(hz:z∈fam.labels):
  readAt ((fam.g z).map ρ) (mixed u Q)=0:=by
 obtain⟨J,hj,hits⟩:=chosen ρ fam hz
 exact vanishes (grid_inj ρ) J hj ((natDegree_map_le ..).trans (fit _ hz)) hits
  (fun j _=>hc j) hh hm hb u hu
end Aster71.Contact.Spring
end
end
section
noncomputable section
namespace Aster71.Contact.Spring
open Finset Polynomial
open scoped Classical
variable{k:Type} [Field k]{α β:k}{n i j t r m d w:ℕ}
local notation "Form₄" => Form k
local notation "T" => Polynomial (Form k)
local notation "cc" => MvPolynomial.C (σ:=Fin 4) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Fin 4)
set_option maxHeartbeats 210000
open Mix Raw
def weightUnit(k:Type)[Field k]:Form k:=
 MvPolynomial.C (C ((-24:k)⁻¹))
def bundle{N:ℕ}(V:Fin N→Form k):T:=
 Polynomial.ofFn N (fun i=>V i*(weightUnit k)^i.val)
theorem bundle_coeff{N:ℕ}(V:Fin N→Form k)(hi:i<N):
  (bundle V).coeff i=V ⟨i,hi⟩*(weightUnit k)^i:=
 ofFn_coeff_eq_val_of_lt _ hi
theorem bundle_stop{N:ℕ}(V:Fin N→Form k)(hi:N≤ i):
  (bundle V).coeff i=0:=ofFn_coeff_eq_zero_of_ge _ hi
theorem weight_height(d i:ℕ):altitude d (weightUnit k^i)=0:=by
 apply Nat.eq_zero_of_le_zero
 rw[weightUnit,←map_pow (cc),←map_pow C,altitude_iff]
 intro x hx
 have h':=MvPolynomial.mem_support_iff.mp hx
 by_cases h:x=0
 · subst x
   simp only[MvPolynomial.coeff_C,if_true,natDegree_C]
   simp
 · exfalso
   apply h'
   simp only[MvPolynomial.coeff_C,h,Ne.symm h,if_false]
def Qualified(Q:T)(n w:ℕ):Prop:=
 ∀i,Q.coeff i≠0→i≤n∧4*i≤w∧Q.coeff i∈box k (n-i) (w-4*i) (w-4*i)
def ceiling(A:Quota):=A.M*178286-(A.depth-1)*46108
end Aster71.Contact.Spring
end
end
