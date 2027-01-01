import ProximityPrize.SubmissionLower.Arc005
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.RingTheory.FiniteType
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.Derivation.MapCoeffs
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Group.Pointwise.Set.Finite
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.DivisionRing
set_option linter.all false

set_option Elab.async false

private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
section
set_option autoImplicit false
set_option linter.unusedSectionVars false
/- AsterCardOrder71 -/
section
/-! Local order charges are read out by lifting once to the full affine
space. This also works with varying orders and weights. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical
variable{E σ τ J:Type} [Field E][Finite σ][Finite τ]
 {P I:Ideal (MvPolynomial σ E)}{g:MvPolynomial σ E}
 {T:Finset J}{u:J→σ→E}{w v:J→ℕ}
 {d l:ℕ}{c b:ℚ}{B:Embedding E σ τ}
theorem cap_total(hd:Nat.card σ=d)
  (h:Cap (load (⊥ : Ideal (MvPolynomial σ E)) T u w) d c):
  (↑(∑z∈T,w z):ℚ)≤c*d.factorial:=by
 let H:=affineHilbertPolynomial (⊥ : Ideal (MvPolynomial σ E))
 have hh:H.natDegree=d:=natDegree_affineHilbertPolynomial_bot.trans hd
 let M:=Polynomial.C (↑(∑z∈T,w z):ℚ)*H
 have hm:M.natDegree≤d:=(Polynomial.natDegree_C_mul_le _ _).trans_eq hh
 obtain⟨Q,hq,hc,he⟩:=h
 have hl:M.coeff d≤c:=by
  apply le_trans _ hc
  apply Polynomial.coeff_le_of_natDegree_le_of_eventually_eval_natCast_le hm hq
  filter_upwards [he,eventually_eval_affineHilbertPolynomial (⊥ : Ideal (MvPolynomial σ E))]
   with n hn hn'
  unfold M H
  rw[Polynomial.eval_mul,Polynomial.eval_C,hn',←Nat.cast_mul,sum_mul]
  apply le_trans _ hn
  apply Nat.cast_le.mpr
  apply sum_le_sum
  intro z _
  have hs:localSize ⊥ (u z) n=affineHilbertFunction (⊥ : Ideal (MvPolynomial σ E)) n:=by
   simpa only[volume,sum_singleton,card_singleton,one_mul] using volume_bot {u z} n
  rw[hs]
 have h₀:(d.factorial:ℚ)*H.coeff d=1:=by
  have h₁:affineDegree (⊥ : Ideal (MvPolynomial σ E))=1:=by rw[affineDegree_bot]
  change (↑(H.natDegree.factorial):ℚ)*H.coeff H.natDegree=1 at h₁
  rwa[hh] at h₁
 unfold M at hl
 rw[Polynomial.coeff_C_mul] at hl
 have h':=mul_le_mul_of_nonneg_right hl (by positivity:(0:ℚ)≤d.factorial)
 rwa[mul_assoc,mul_comm (H.coeff d),h₀,mul_one] at h'
theorem cap_order(hd:Nat.card σ=d+1)
  (hv:∀z∈T,g∈thick (u z) (v z))
  (h:Cap (load (Ideal.span {g}) T u w) d c):
  (↑(∑z∈T,w z*v z):ℚ)≤c*d.factorial:=by
 have hh:Cap (load (⊥ : Ideal (MvPolynomial σ E)) T u (fun z=>w z*v z)) (d+1)
   (c/↑(d+1:ℕ)):=by
  apply load_cut (g:=g) (c:=c) (fun z hz=>Ideal.mem_sup_right (hv _ hz)) (by omega)
  · simpa using h
  rw[mul_div_cancel₀ _ (by positivity)]
 have h':=cap_total hd hh
 rwa[Nat.factorial_succ,Nat.cast_mul,←mul_assoc,div_mul_cancel₀ _ (by positivity)] at h'
theorem cap_points(hd:Nat.card σ=d+1)
  (hv:∀z∈T,u z∈zeroLocus E (Ideal.span {g}))
  (h:Cap (load (Ideal.span {g}) T u (fun _=>1)) d c):
  (T.card:ℚ)≤c*d.factorial:=by
 simpa using cap_order hd (v:=fun _=>1)
  (fun z hz=>thick_one.mpr (hv z hz _ (Ideal.mem_span_singleton_self g))) h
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
/- AsterBiv71 -/
section
/-! Two formal variables for width and local precision. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable{a b c d e f g h i j l m n p q r s t u v w:ℕ}
abbrev Series:=PowerSeries (PowerSeries ℤ)
def pick(i j:ℕ):Series →+ ℤ:=
 (PowerSeries.coeff (R:=ℤ) j).toAddMonoidHom.comp
  (PowerSeries.coeff (R:=PowerSeries ℤ) i).toAddMonoidHom
theorem separate{A B:Series}(h:∀i j,pick i j A=pick i j B):A=B:=
 PowerSeries.ext fun i=>PowerSeries.ext fun j=>h i j
def build(f:ℕ→ℕ→ℤ):Series:=PowerSeries.mk fun i=>PowerSeries.mk (f i)
theorem pick_build(i j:ℕ)(f:ℕ→ℕ→ℤ):pick i j (build f)=f i j:=by
 simp[build,pick]
theorem pick_one(i j:ℕ):pick i j 1=if i=0∧j=0 then 1 else 0:=by
 simp only[pick,AddMonoidHom.comp_apply,LinearMap.toAddMonoidHom_coe,
  PowerSeries.coeff_one]
 split_ifs<;>simp_all[PowerSeries.coeff_one]
def rune(i j:ℕ):Series:=
 (PowerSeries.X:Series)^i*PowerSeries.C ((PowerSeries.X:PowerSeries ℤ)^j)
@[simp] theorem rune_zero:rune 0 0=1:=by simp[rune]
theorem rune_mul(i j n m:ℕ):
  rune i j*rune n m=rune (i+n) (j+m):=by
 simp only[rune,pow_add,map_mul]
 ring
theorem rune_pow(i j n:ℕ):rune i j^n=rune (i*n) (j*n):=by
 simp only[rune,mul_pow,map_pow,pow_mul]
theorem pick_mul(i j n m:ℕ)(A:Series):
  pick n m (rune i j*A)=if i≤n∧j≤m then pick (n-i) (m-j) A else 0:=by
 change PowerSeries.coeff m (PowerSeries.coeff n (rune i j*A))=_
 rw[rune,mul_assoc,PowerSeries.coeff_X_pow_mul']
 split
 · rw[PowerSeries.coeff_C_mul,PowerSeries.coeff_X_pow_mul']
   split_ifs<;>first | rfl | omega
 rw[map_zero,if_neg (by omega)]
theorem pick_rune(i j n m:ℕ):
  pick n m (rune i j)=if i=n∧j=m then 1 else 0:=by
 rw[←mul_one (rune i j),pick_mul,pick_one]
 split_ifs<;>first | rfl | omega
theorem pick_int(i j:ℕ)(x:ℤ)(A:Series):
  pick i j (x*A)=x*pick i j A:=by
 change PowerSeries.coeff j (PowerSeries.coeff i ((x:Series)*A))=_
 rw[PowerSeries.coeff_intCast_mul,PowerSeries.coeff_intCast_mul]
 rfl
end Aster71.Biv
end
end
/- AsterDigits71 -/
section
/-! Vanishing at a base larger than the coefficient mass implies every linear interpretation vanishes. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable{a b c d e f g h i j l m n p q r s t u v w:ℕ}
variable{ι:Type}
theorem digit_zero(S:Finset ι)(f:ι→ℕ)(v:ι→ℤ)(V:ℕ→ Series)
  (hh:∀x∈S,f x<n)
  (hw: ∑x∈S,(v x).natAbs<b)
  (hz: ∑x∈S,v x*(b:ℤ)^f x=0):
  ∑x∈S,(v x:Series)*V (f x)=0:=by
 induction n generalizing S f V with
 | zero=>
  exact sum_eq_zero fun x hx=>(Nat.not_lt_zero _ (hh x hx)).elim
 | succ n ih=>
  let A:=S.filter fun x=>f x=0
  let B:=S.filter fun x=> ¬f x=0
  have hs {G:Type} [AddCommMonoid G] (g:ι→G):
    ∑x∈S,g x=(∑x∈A,g x) + ∑x∈B,g x:=
   (sum_filter_add_sum_filter_not _ (fun x=>f x=0) _).symm
  have hw':=hw
  rw[hs] at hw'
  have he: ∑x∈A,v x*(b:ℤ)^f x= ∑x∈A,v x:=by
   refine sum_congr rfl fun x hx=> ?_
   rw[(mem_filter.mp hx).2,pow_zero,mul_one]
  have hn: ∑x∈B,v x*(b:ℤ)^f x =
    (∑x∈B,v x*(b:ℤ)^(f x-1))*b:=by
   rw[sum_mul]
   refine sum_congr rfl fun x hx=> ?_
   rw[mul_assoc,←pow_succ,Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (mem_filter.mp hx).2)]
  rw[hs,he,hn] at hz
  have ha: ∑x∈A,v x=0:=by
   apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (d:=(b:ℤ))
   · rw[eq_neg_of_add_eq_zero_left hz]
     exact dvd_neg.mpr (dvd_mul_left _ _)
   exact lt_of_le_of_lt (Int.natAbs_sum_le A v) (show ∑x∈A,(v x).natAbs<b by omega)
  rw[ha,zero_add,mul_eq_zero] at hz
  have hb:=hz.resolve_right (by omega)
  have ha': ∑x∈A,(v x:Series)*V (f x)=0:=by
   calc
    _=((∑x∈A,v x:ℤ):Series)*V 0:=by
     rw[Int.cast_sum,sum_mul]
     refine sum_congr rfl fun x hx=> ?_
     rw[(mem_filter.mp hx).2]
    _=0:=by rw[ha,Int.cast_zero,zero_mul]
  rw[hs,ha',zero_add]
  have hb':=ih B (fun x=>f x-1) (fun t=>V (t+1))
   (fun x hx=>by
    obtain⟨hs,hf⟩:=mem_filter.mp hx
    have:=hh x hs
    omega) (by omega) hb
  apply Eq.trans _ hb'
  refine sum_congr rfl fun x hx=> ?_
  rw[Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (mem_filter.mp hx).2)]
end Aster71.Biv
end
end
/- AsterSeal71 -/
section
/-! Pack two-variable polynomials into integers with explicit width and mass bounds. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable{a b c d e f g h i j l m n p q r s t u v w:ℕ}
structure Seal where
 p:ℕ
 q:ℕ
 deg:ℕ
 weight:ℕ
def radix:ℕ:=2^48
def mark(i j:ℕ):=i+80*j
def Seal.code(s:Seal):ℤ:=(s.p:ℤ)-s.q
def Seal.atom(i j p q:ℕ):Seal:=
 ⟨p*radix^mark i j,q*radix^mark i j,i,p+q⟩
def Seal.add(s t:Seal):Seal:=
 ⟨s.p+t.p,s.q+t.q,max s.deg t.deg,s.weight+t.weight⟩
def Seal.mul(s t:Seal):Seal:=
 ⟨s.p*t.p+s.q*t.q,s.p*t.q+s.q*t.p,s.deg+t.deg,s.weight*t.weight⟩
def Seal.neg(s:Seal):Seal:=⟨s.q,s.p,s.deg,s.weight⟩
def Seal.good(s:Seal):Bool:=s.p==s.q && s.deg<80 && s.weight<radix
def Models(s:Seal)(A:Series):Prop:=
 ∃(ι:Type) (_:Fintype ι) (v:ι→ℤ) (f g:ι→ℕ),
  (∀x,f x≤ s.deg)∧(∑x,(v x).natAbs≤ s.weight) ∧
  (∑x,v x*(radix:ℤ)^mark (f x) (g x)=s.code) ∧
  (∑x,(v x:Series)*rune (f x) (g x)=A)
theorem Models.sound{s:Seal}{A:Series}(h:Models s A)(hs:s.good=true):A=0:=by
 obtain⟨ι,I,v,f,g,hd,hw,hv,ha⟩:=h
 let:Fintype ι:=I
 simp only[Seal.good,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hs
 obtain⟨⟨hp,hd'⟩,hw'⟩:=hs
 rw[Seal.code,hp,sub_self] at hv
 let e (x:ι):=mark (f x) (g x)
 let V (n:ℕ):=rune (n%80) (n/80)
 have hh (x:ι) (_:x∈univ):e x<univ.sup e+1:=
  Nat.lt_succ_of_le (le_sup (f:=e) (mem_univ x))
 have ht:=digit_zero univ e v V hh (hw.trans_lt hw') hv
 rw[←ha]
 apply Eq.trans _ ht
 refine sum_congr rfl fun x _=> ?_
 have:=hd x
 simp only[V,e,mark,show(f x+80*g x)%80=f x by clear * - hd' this; omega,show(f x+80*g x)/80=g x by omega]
theorem Models.atom(i j p q:ℕ):
  Models (Seal.atom i j p q) (((p:Series)-q)*rune i j):=by
 refine⟨Unit,inferInstance,fun _=>(p:ℤ)-q,fun _=>i,fun _=>j,fun _=>le_rfl,?_,?_,?_⟩
 · simp only[Fintype.sum_unique,Seal.atom];omega
 · simp only[Fintype.sum_unique,Seal.atom,Seal.code,Nat.cast_mul,Nat.cast_pow]
   ring
 simp
end Aster71.Biv
end
end
/- AsterSealOps71 -/
section
/-! Addition, negation and multiplication preserve the numerical certificate. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable{a b c d e f g h i j l m n p q r s t u v w:ℕ}
variable{x y:Seal}{A B:Series}
theorem Models.add(h:Models x A)(k:Models y B):Models (x.add y) (A+B):=by
 obtain⟨I,_,a,f,g,ha,wa,ca,ea⟩:=h
 obtain⟨J,_,b,p,q,hb,wb,cb,eb⟩:=k
 refine⟨I ⊕ J,inferInstance,Sum.elim a b,Sum.elim f p,Sum.elim g q,?_,?_,?_,?_⟩
 · intro i
   cases i with
   | inl i=>exact le_max_of_le_left (ha i)
   | inr i=>exact le_max_of_le_right (hb i)
 · rw[Fintype.sum_sum_type]
   exact Nat.add_le_add wa wb
 · simp only[Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,ca,cb,Seal.code,Seal.add,
    Nat.cast_add]
   ring
 simp only[Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,ea,eb]
theorem Models.neg(h:Models x A):Models x.neg (-A):=by
 obtain⟨I,_,a,f,g,ha,wa,ca,ea⟩:=h
 refine⟨I,inferInstance,fun i=> -a i,f,g,ha,?_,?_,?_⟩
 · simpa only[Int.natAbs_neg,Seal.neg] using wa
 · simp only[neg_mul,sum_neg_distrib,ca,Seal.code,Seal.neg]
   ring
 simp only[Int.cast_neg,neg_mul,sum_neg_distrib,ea]
theorem Models.mul(h:Models x A)(k:Models y B):Models (x.mul y) (A*B):=by
 obtain⟨I,_,a,f,g,ha,wa,ca,ea⟩:=h
 obtain⟨J,_,b,p,q,hb,wb,cb,eb⟩:=k
 refine⟨I×J,inferInstance,fun z=>a z.1*b z.2,fun z=>f z.1+p z.2,fun z=>g z.1+q z.2,
  fun _=>Nat.add_le_add (ha _) (hb _),?_,?_,?_⟩
 · simp only[Fintype.sum_prod_type,Int.natAbs_mul,←mul_sum,←sum_mul]
   exact Nat.mul_le_mul wa wb
 · have hp:(x.mul y).code=x.code*y.code:=by
    simp only[Seal.mul,Seal.code,Nat.cast_add,Nat.cast_mul]
    ring
   rw[hp,←ca,←cb,sum_mul_sum,Fintype.sum_prod_type]
   refine sum_congr rfl fun i _=>sum_congr rfl fun j _=> ?_
   rw[show mark (f i+p j) (g i+q j)=mark (f i) (g i)+mark (p j) (q j) by unfold mark;clear * -; omega,
    pow_add]
   ring
 rw[←ea,←eb,sum_mul_sum,Fintype.sum_prod_type]
 refine sum_congr rfl fun i _=>sum_congr rfl fun j _=> ?_
 rw[Int.cast_mul,←rune_mul]
 ring
end Aster71.Biv
end
end
/- AsterStamp71 -/
section
/-! Polynomial arithmetic whose evaluated certificate is sound in the power series ring. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable{a b c d e f g h i j l m n p q r s t u v w:ℕ}
structure Stamp where
 sigil:Seal
 val:Series
 checked:Models sigil val
namespace Stamp
def raw(i j p q:ℕ):Stamp:=⟨_,_,Models.atom i j p q⟩
def lone(i j:ℕ):Stamp:=
 ⟨Seal.atom i j 1 0,rune i j,by simpa using Models.atom i j 1 0⟩
def zero:Stamp:=
 ⟨Seal.atom 0 0 0 0,0,by simpa using Models.atom 0 0 0 0⟩
def one:Stamp:=
 ⟨Seal.atom 0 0 1 0,1,by simpa using Models.atom 0 0 1 0⟩
def add(x y:Stamp):Stamp:=⟨_,_,x.checked.add y.checked⟩
def mul(x y:Stamp):Stamp:=⟨_,_,x.checked.mul y.checked⟩
def neg(x:Stamp):Stamp:=⟨_,_,x.checked.neg⟩
def sub(x y:Stamp):Stamp:=x.add y.neg
def pow(x:Stamp):ℕ→ Stamp
 | 0=>one
 | n+1=>(x.pow n).mul x
@[simp] theorem val_raw (i j p q:ℕ):
  (raw i j p q).val=((p:Series)-q)*rune i j:=rfl
@[simp] theorem val_lone (i j:ℕ):(lone i j).val=rune i j:=rfl
@[simp] theorem val_zero:zero.val=0:=rfl
@[simp] theorem val_one:one.val=1:=rfl
@[simp] theorem val_add (x y:Stamp):(x.add y).val=x.val+y.val:=rfl
@[simp] theorem val_mul (x y:Stamp):(x.mul y).val=x.val*y.val:=rfl
@[simp] theorem val_neg (x:Stamp):x.neg.val= -x.val:=rfl
@[simp] theorem val_sub (x y:Stamp):(x.sub y).val=x.val-y.val:=by
 rw[sub,val_add,val_neg,sub_eq_add_neg]
@[simp] theorem val_pow (x:Stamp) (n:ℕ):(x.pow n).val=x.val^n:=by
 induction n with
 | zero=>rw[pow,val_one,pow_zero]
 | succ n ih=>rw[pow,val_mul,ih,pow_succ]
theorem eq{x y:Stamp}(h:(x.sub y).sigil.good=true):x.val=y.val:=
 sub_eq_zero.mp ((val_sub x y).symm.trans ((x.sub y).checked.sound h))
def total{ι:Type}(f:ι→ Stamp):List ι→ Stamp
 | []=>zero
 | i::is=>(f i).add (total f is)
def group{ι:Type}(f:ι→ Stamp):List ι→ Stamp
 | []=>one
 | i::is=>(f i).mul (group f is)
def diff(i j:ℕ):Stamp:=one.sub (lone i j)
@[simp] theorem val_diff (i j:ℕ):(diff i j).val=1-rune i j:=val_sub _ _
end Stamp
end Aster71.Biv
end
end
/- AsterStrand71 -/
section
/-! Finite sections of geometric series suffice for coefficient extraction. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable{a b c d e f g h i j l m n p q r s t u v w:ℕ}
def strand(i j:ℕ)(v:ℕ→ℤ):Series:=
 build fun n m=> ∑t∈range (n+m+1),v t*pick n m (rune (i*t) (j*t))
def Past(i j n m T:ℕ):Prop:=n< i*T∨m<j*T
theorem Past.bound(h:Past i j n m t)(hu:t≤u):Past i j n m u:=
 h.imp (fun h=>lt_of_lt_of_le h (Nat.mul_le_mul_left i hu))
  (fun h=>lt_of_lt_of_le h (Nat.mul_le_mul_left j hu))
theorem Past.smaller(h:Past i j n m t)(ha:a≤n)(hb:b≤ m):Past i j a b t:=
 h.imp (fun h=>lt_of_le_of_lt ha h) (fun h=>lt_of_le_of_lt hb h)
theorem Past.edge(h:0< i+j)(n m:ℕ):Past i j n m (n+m+1):=by
 rcases (show 1≤ i∨1≤j by omega) with hi|hj
 · exact Or.inl (lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_left _ hi))
 exact Or.inr (lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_left _ hj))
theorem picked(hp:Past i j n m t)(v:ℕ→ℤ):
  pick n m (strand i j v) =
   ∑u∈range t,v u*pick n m (rune (i*u) (j*u)):=by
 rw[strand,pick_build]
 have he (a b:ℕ) (ha:Past i j n m a) (hab:a≤b):
   ∑u∈range a,v u*pick n m (rune (i*u) (j*u)) =
    ∑u∈range b,v u*pick n m (rune (i*u) (j*u)):=by
  refine sum_subset (range_mono hab) fun u _ hu=> ?_
  rw[mem_range] at hu
  have hz:=ha.bound (le_of_not_gt hu)
  rw[pick_rune,ite_eq_right (by unfold Past at hz;omega),mul_zero]
 rcases le_total (n+m+1) t with hh|hh
 · apply he _ _ _ hh
   refine Past.edge ?_ _ _
   by_contra! hu
   obtain⟨rfl,rfl⟩:i=0∧j=0:=by omega
   simp[Past] at hp
 exact(he _ _ hp hh).symm
theorem pick_prod(n m:ℕ)(A B:Series):
  pick n m (A*B)= ∑p∈antidiagonal n,∑q∈antidiagonal m,
   pick p.1 q.1 A*pick p.2 q.2 B:=by
 simp only[pick,AddMonoidHom.comp_apply,LinearMap.toAddMonoidHom_coe,PowerSeries.coeff_mul,map_sum]
theorem pick_agree{A B:Series}(h:∀a≤n,∀b≤ m,pick a b A=pick a b B)(C:Series):
  pick n m (A*C)=pick n m (B*C):=by
 rw[pick_prod,pick_prod]
 refine sum_congr rfl fun p hp=>sum_congr rfl fun q hq=> ?_
 rw[h _ (Nat.le.intro (mem_antidiagonal.mp hp)) _ (Nat.le.intro (mem_antidiagonal.mp hq))]
theorem pick_strand(hp:Past i j n m t)(v:ℕ→ℤ)(A:Series):
  pick n m (strand i j v*A) =
   ∑u∈range t,v u*pick n m (rune (i*u) (j*u)*A):=by
 let B:= ∑u∈range t,(v u:Series)*rune (i*u) (j*u)
 have he:∀a≤n,∀b≤ m,pick a b (strand i j v)=pick a b B:=by
  intro a ha b hb
  rw[picked (hp.smaller ha hb)]
  simp only[B,map_sum,pick_int]
 rw[pick_agree he]
 simp only[B,sum_mul,map_sum,mul_assoc,pick_int]
end Aster71.Biv
end
end
/- AsterGeom71 -/
section
/-! Geometric denominators along rays, with exact finite extraction. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable{a b c d e f g h i j l m n p q r s t u v w:ℕ}
def geo(i j:ℕ):Series:=strand i j (fun _=>1)
theorem strand_step(h:0< i+j)(v:ℕ→ℤ):
  strand i j v=(v 0:Series)+strand i j (fun t=>v (t+1))*rune i j:=by
 apply separate
 intro n m
 have hp:=Past.edge h n m
 rw[picked (hp.bound (Nat.le_succ _)),map_add,pick_strand hp,sum_range_succ',add_comm]
 simp only[Nat.mul_add,mul_one,mul_zero,rune_zero,rune_mul]
 rw[←mul_one (v 0:Series),pick_int]
theorem strand_plus(i j:ℕ)(v w:ℕ→ℤ):
  strand i j (fun t=>v t+w t)=strand i j v+strand i j w:=by
 apply separate
 intro n m
 simp only[map_add,strand,pick_build,add_mul,sum_add_distrib]
theorem strand_scale(i j:ℕ)(v:ℕ→ℤ)(x:ℤ):
  strand i j (fun t=>x*v t)=(x:Series)*strand i j v:=by
 apply separate
 intro n m
 simp only[pick_int,strand,pick_build,mul_assoc,mul_sum]
theorem geo_inv(h:0< i+j):geo i j*(1-rune i j)=1:=by
 have he:=strand_step h (fun _=>1)
 rw[Int.cast_one] at he
 rw[mul_sub,mul_one]
 exact sub_eq_iff_eq_add.mpr he
end Aster71.Biv
end
end
/- AsterRayCover71 -/
section
/-! Clear a list of geometric factors from an explicitly supplied common denominator. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable{a b c d e f g h i j l m n p q r s t u v w:ℕ}
abbrev Ray:=ℕ×ℕ
def denominator(D:List Ray):=Stamp.group (fun p=>Stamp.diff p.1 p.2) D
def basket:List Ray→ Series
 | []=>1
 | t :: ts=>geo t.1 t.2*basket ts
def cover(D:List Ray):List Ray→Bool
 | []=>true
 | t::ts=>0<t.1+t.2 && decide (t∈D) && cover (D.erase t) ts
def leftover(D:List Ray):List Ray→ List Ray
 | []=>D
 | t::ts=>leftover (D.erase t) ts
theorem den_cons(p:Ray)(D:List Ray):
  (denominator (p::D)).val=(1-rune p.1 p.2)*(denominator D).val:=by
 simp[denominator,Stamp.group]
theorem den_erase{D:List Ray}{p:Ray}(h:p∈D):
  (denominator D).val=(1-rune p.1 p.2)*(denominator (D.erase p)).val:=by
 induction D with
 | nil=>contradiction
 | cons q D ih=>
  by_cases hp:p=q
  · subst q
    rw[List.erase_cons_head,den_cons]
  rw[List.erase_cons_tail (by simpa using Ne.symm hp),den_cons,den_cons q,
   ih ((List.mem_cons.mp h).resolve_left hp)]
  ring
theorem cover_eq{D T:List Ray}(h:cover D T=true):
  basket T*(denominator D).val=(denominator (leftover D T)).val:=by
 induction T generalizing D with
 | nil=>rw[basket,one_mul,leftover]
 | cons p T ih=>
  simp only[cover,Bool.and_eq_true,decide_eq_true_eq] at h
  rw[basket,leftover,den_erase h.1.2,←ih h.2]
  calc
   _=geo p.1 p.2*(1-rune p.1 p.2) *
     (basket T*(denominator (D.erase p)).val):=by ring
   _=_:=by rw[geo_inv h.1.1,one_mul]
theorem basket_inv{D:List Ray}(h:D.all (fun p=>decide (0<p.1+p.2))=true):
  basket D*(denominator D).val=1:=by
 induction D with
 | nil=>rw[basket,denominator,Stamp.group,Stamp.val_one,one_mul]
 | cons p D ih=>
  simp only[List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
  rw[basket,den_cons,mul_mul_mul_comm,geo_inv h.1,ih h.2,mul_one]
end Aster71.Biv
end
end
/- AsterRise71 -/
section
/-! Pascal recurrence for powers of the geometric series. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable{a b c d e f g h i j l m n p q r s t u v w:ℕ}
def rise(p n:ℕ):ℤ:=(n+p).choose p
theorem rise_start(p:ℕ):rise p 0=1:=by simp[rise]
theorem rise_step(p n:ℕ):rise (p+1) (n+1)=rise (p+1) n+rise p (n+1):=by
 unfold rise
 rw[←Nat.add_assoc,Nat.choose_succ_succ',show n+(p+1)=n+1+p by omega,Nat.cast_add]
 ring
theorem strand_pascal(h:0< i+j)(p:ℕ):
  strand i j (rise (p+1))*(1-rune i j)=strand i j (rise p):=by
 have ha:=strand_step h (rise (p+1))
 have hb:=strand_step h (rise p)
 rw[rise_start,Int.cast_one] at ha hb
 simp only[rise_step,strand_plus] at ha
 rw[mul_sub,mul_one,hb]
 rw[sub_eq_iff_eq_add]
 exact ha.trans (by ring)
theorem geo_pow(h:0< i+j)(p:ℕ):
  geo i j^(p+1)=strand i j (rise p):=by
 induction p with
 | zero=>
  rw[pow_one,geo]
  simp[show rise 0=fun _=>(1:ℤ) by ext n;simp[rise]]
 | succ p ih=>
  rw[pow_succ,ih,←strand_pascal h p,mul_assoc,mul_comm (1-rune i j),geo_inv h,mul_one]
theorem pick_pure(hp:0<p)(n m d:ℕ):
  pick n m (geo 0 p^(d+1)) =
   if n=0∧m%p=0 then rise d (m/p) else 0:=by
 have ht:Past 0 p n m (m+1):=Or.inr
  (lt_of_lt_of_le (Nat.lt_succ_self m) (Nat.le_mul_of_pos_left _ hp))
 rw[geo_pow (by omega),picked ht,sum_eq_single_of_mem (m/p) (mem_range.mpr
  (Nat.lt_succ_of_le (Nat.div_le_self _ _)))]
 · rw[pick_rune,zero_mul]
   have he:p*(m/p)=m↔m%p=0:=by
    have hm:=Nat.mod_add_div m p
    omega
   simp only[he,show 0=n↔n=0 from eq_comm]
   split<;>simp
 intro u _ hu
 rw[pick_rune,ite_eq_right,mul_zero]
 rintro ⟨_,rfl⟩
 exact hu (Nat.mul_div_cancel_left _ hp).symm
end Aster71.Biv
end
end
/- AsterRayBox71 -/
section
/-! Rectangular truncation on rays whose first coordinate is positive. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable{a b c d e f g h i j l m n p q r s t u v w:ℕ}
def Agree(w:ℕ)(A B:Series):= ∀n≤w,∀m,pick n m A=pick n m B
theorem Agree.mul{A B C D:Series}(h:Agree w A B)(g:Agree w C D):
  Agree w (A*C) (B*D):=by
 intro n hn m
 rw[pick_agree (fun a ha b _=>h a (ha.trans hn) b),mul_comm B,mul_comm B D]
 exact pick_agree (fun a ha b _=>g a (ha.trans hn) b) B
theorem Agree.self(w:ℕ)(A:Series):Agree w A A:=by
 intro _ _ _
 rfl
def partialGeo(w i j:ℕ):= ∑u∈range (w+1),rune (i*u) (j*u)
theorem agree_geo(hi:0< i)(w j:ℕ):Agree w (geo i j) (partialGeo w i j):=by
 intro n hn m
 have hp:Past i j n m (w+1):=
  Or.inl (lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_left (w+1) hi))
 simp only[geo,picked hp,one_mul,partialGeo,map_sum]
abbrev Cell:=ℕ×ℕ×ℕ×ℕ
def high(x:Cell)(i j k l:ℕ):=i*x.1+j*x.2.1+k*x.2.2.1+l*x.2.2.2
def cube(w:ℕ):Finset Cell:=
 let A:=range (w+1)
 A ×ˢ A ×ˢ A ×ˢ A
def face(w a i j k l:ℕ):=(cube w).filter fun x=>a+high x i j k l=w
variable{k:ℕ}
theorem mem_face(hi:0< i)(hj:0<j)(hk:0<k)(hl:0<l){x:Cell}:
  x∈face w a i j k l↔a+high x i j k l=w:=by
 simp only[face,mem_filter,cube,mem_product,mem_range,high]
 have h₁:=Nat.le_mul_of_pos_left x.1 hi
 have h₂:=Nat.le_mul_of_pos_left x.2.1 hj
 have h₃:=Nat.le_mul_of_pos_left x.2.2.1 hk
 have h₄:=Nat.le_mul_of_pos_left x.2.2.2 hl
 clear * - h₁ h₂ h₃ h₄; omega
def beam(i j k l a r s t u b:ℕ)(A:Series):=
 geo i r*geo j s*geo k t*geo l u*rune a b*A
theorem pick_beam(hi:0< i)(hj:0<j)(hk:0<k)(hl:0<l)
  (w m a b r s t u:ℕ)(A:Series):
  pick w m (beam i j k l a r s t u b A) =
   ∑x∈cube w,pick w m (rune (high x i j k l+a) (high x r s t u+b)*A):=by
 have hh:=(((((agree_geo hi w r).mul (agree_geo hj w s)).mul
  (agree_geo hk w t)).mul (agree_geo hl w u)).mul (Agree.self w (rune a b))).mul
   (Agree.self w A)
 rw[beam,hh w le_rfl]
 have rev (a b c d:Series):a*b*c*d=d*c*b*a:=by ring
 rw[rev (partialGeo w i r) (partialGeo w j s) (partialGeo w k t) (partialGeo w l u)]
 simp only[partialGeo,sum_mul,mul_sum,map_sum,cube,sum_product,high,rune_mul]
 refine sum_congr rfl fun _ _=>sum_congr rfl fun _ _=>sum_congr rfl fun _ _=>sum_congr rfl fun _ _=> ?_
 apply congrArg (pick w m)
 apply congrArg (· * A)
 apply congrArg₂ rune<;>ac_rfl
end Aster71.Biv
end
end
/- AsterRayFace71 -/
section
/-! Coefficient extraction along a bounded face at the specified width. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable{a b c d e f g h i j l m n p q r s t u v w:ℕ}
def Thin(A:Series):= ∀n m,n≠0→pick n m A=0
theorem Thin.rune0(j:ℕ):Thin (rune 0 j):=by
 intro n m hn
 rw[pick_rune,ite_eq_right (by omega)]
theorem Thin.geo0(j:ℕ):Thin (geo 0 j):=by
 intro n m hn
 rw[geo,strand,pick_build]
 refine sum_eq_zero fun t _=> ?_
 rw[Nat.zero_mul,rune0 _ n m hn,mul_zero]
theorem Thin.mul{A B:Series}(h:Thin A)(g:Thin B):Thin (A*B):=by
 intro n m hn
 rw[pick_prod]
 refine sum_eq_zero fun p hp=>sum_eq_zero fun q _=> ?_
 by_cases he:p.1=0
 · have hh:=mem_antidiagonal.mp hp
   rw[g _ _ (by omega),mul_zero]
 rw[h _ _ he,zero_mul]
theorem Thin.pow{A:Series}(h:Thin A)(t:ℕ):Thin (A^t):=by
 induction t with
 | zero=>rw[pow_zero,←rune_zero];exact rune0 _
 | succ t ih=>rw[pow_succ];exact ih.mul h
def grab(m:ℕ)(A:Series)(u:ℕ):=pick 0 m (rune 0 u*A)
theorem Thin.read{A:Series}(h:Thin A)(w m i j:ℕ):
  pick w m (rune i j*A)=if i=w then grab m A j else 0:=by
 rw[grab,pick_mul,pick_mul]
 split_ifs<;>first | rfl | omega | rw[h _ _ (by omega)] | simp_all
variable{k:ℕ}
theorem pick_face(hi:0< i)(hj:0<j)(hk:0<k)(hl:0<l)
  (w m a b r s t u:ℕ){A:Series}(h:Thin A):
  pick w m (beam i j k l a r s t u b A) =
   ∑x∈face w a i j k l,grab m A (b+high x r s t u):=by
 rw[pick_beam hi hj hk hl,face,sum_filter]
 refine sum_congr rfl fun x _=> ?_
 rw[h.read,add_comm (high x i j k l),add_comm (high x r s t u)]
end Aster71.Biv
end
end
/- AsterTent71 -/
section
/-! Represent a descending arithmetic sum by two translates. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable{a b c d e f g h i j l m n p q r s t u v w:ℕ}
def unitFee:=rune 0 1*geo 0 1^2
def tent(s:ℕ):=geo 0 s*unitFee
theorem thin_tent(s:ℕ):Thin (tent s):=
 (Thin.geo0 _).mul ((Thin.rune0 _).mul ((Thin.geo0 _).pow _))
theorem unit_fee(m:ℕ):pick 0 m unitFee=(m:ℤ):=by
 rw[unitFee,pick_mul]
 split
 · rw[pick_pure (d:=1) Dp]
   simp only[Nat.sub_self,Nat.mod_one,and_self,ite_true,Nat.div_one,rise,Nat.choose_one_right]
   omega
 omega
theorem grab_unit(m u:ℕ):grab m unitFee u=((m-u:ℕ):ℤ):=by
 rw[grab,pick_mul]
 split
 · exact unit_fee _
 omega
theorem grab_tent(m u s:ℕ):grab m (tent s) u=pick 0 (m-u) (tent s):=by
 rw[grab,pick_mul]
 split
 · rfl
 rw[show m-u=0 by omega]
 unfold tent unitFee
 rw[mul_left_comm,pick_mul,ite_eq_right Dp]
theorem tent_step(hs:0<s)(m u:ℕ):
  grab m (tent s) u=((m-u:ℕ):ℤ)+grab m (tent s) (u+s):=by
 have he:rune 0 u*tent s=rune 0 u*unitFee+rune 0 (u+s)*tent s:=by
  rw[show rune 0 (u+s)=rune 0 u*rune 0 s by rw[rune_mul],tent]
  have h:=geo_inv (show 0<0+s by omega)
  calc
   _=rune 0 u*(geo 0 s*(1-rune 0 s))*unitFee+
     rune 0 u*rune 0 s*(geo 0 s*unitFee):=by ring
   _=_:=by rw[h,mul_one]
 rw[←grab_unit,grab,grab,grab,he,map_add]
theorem tent_sum(hs:0<s)(m u n:ℕ):
  ∑a∈range n,((m-(u+s*a):ℕ):ℤ) =
   grab m (tent s) u-grab m (tent s) (u+s*n):=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[sum_range_succ,ih,Nat.mul_succ,←Nat.add_assoc,tent_step hs m (u+s*n)]
  ring
end Aster71.Biv
end
end
/- AsterWedges71 -/
section
/-! Split the width plane into three disjoint regions indexed by the active minimum. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable{a b c d e f g h i j l m n p q r s t u v w:ℕ}
def sheets(w:ℕ):=face w 0 1 2 3 1
theorem sheet_mem:(b,c,d,s)∈sheets w↔b+2*c+3*d+s=w:=by
 rw[sheets,mem_face Dp Dp Dp Dp]
 simp[high]
def discount(x:Cell):=
 let b:=x.1
 let c:=x.2.1
 let s:=x.2.2.2
 min (3*s) (min (s+b+c) ((6*s+3*b)/4))
def lag(x:Cell):=x.2.1+2*x.2.2.1+x.2.2.2+discount x
def wedgeA(w:ℕ):=(sheets w).filter fun x=>2*x.2.2.2≤x.1
def wedgeB(w:ℕ):=(sheets w).filter fun x=>x.1+4*x.2.1<2*x.2.2.2
def wedgeC(w:ℕ):=(sheets w).filter fun x=>x.1<2*x.2.2.2∧2*x.2.2.2≤x.1+4*x.2.1
def tagB(x:Cell):=(2*x.2.2.2-x.1-4*x.2.1-1)/2%3
def tagC(x:Cell):=(2*x.2.2.2-x.1-1)%4
def edgeB(w t r:ℕ):=((wedgeB w).filter fun x=>x.1%2=t).filter fun x=>tagB x=r
def edgeC(w t:ℕ):=(wedgeC w).filter fun x=>tagC x=t
theorem tag_split(A:Finset Cell)(f:Cell→ℤ)(tag:Cell→ℕ)
  (h:∀x,tag x<n):
  ∑x∈A,f x= ∑i∈range n,∑x∈A.filter (fun x=>tag x=i),f x:=by
 simp only[sum_filter]
 rw[sum_comm (s:=range n)]
 refine sum_congr rfl fun x _=> ?_
 rw[sum_ite_eq,ite_eq_left (mem_range.mpr (h x))]
theorem split_sheet(w:ℕ)(F:Cell→ℤ):
  ∑x∈sheets w,F x=(∑x∈wedgeA w,F x) +
   (∑t∈range 2,∑r∈range 3,∑x∈edgeB w t r,F x) +
   ∑t∈range 4,∑x∈edgeC w t,F x:=by
 have hb: ∑x∈wedgeB w,F x =
   ∑t∈range 2,∑r∈range 3,∑x∈edgeB w t r,F x:=by
  rw[tag_split (wedgeB w) F (fun x=>x.1%2) (show ∀x:Cell,x.1%2<2 by intros;omega)]
  refine sum_congr rfl fun t _=> ?_
  exact tag_split _ _ tagB (show ∀x,tagB x<3 by intro x;unfold tagB;omega)
 have hc: ∑x∈wedgeC w,F x= ∑t∈range 4,∑x∈edgeC w t,F x:=
  tag_split _ _ tagC (show ∀x,tagC x<4 by intro x;unfold tagC;omega)
 rw[←hb,←hc,wedgeA,wedgeB,wedgeC,sum_filter,sum_filter,sum_filter,←sum_add_distrib,
  ←sum_add_distrib]
 refine sum_congr rfl fun x _=> ?_
 split_ifs<;>first | omega | simp
end Aster71.Biv
end
end
/- AsterFirstWedges71 -/
section
/-! Explicit coordinates on the first two regions. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable{a b c d e f g h i j l m n p q r s t u v w:ℕ}
def outA(x:Cell):Cell:=(x.1+2*x.2.2.2,x.2.1,x.2.2.1,x.2.2.2)
def inA(x:Cell):Cell:=(x.1-2*x.2.2.2,x.2.1,x.2.2.1,x.2.2.2)
theorem sum_A(w:ℕ)(F:ℕ→ℕ→ℤ):
  ∑x∈wedgeA w,F (discount x) (lag x) =
   ∑x∈face w 0 1 2 3 3,F (high x 0 0 0 3) (high x 0 1 2 4):=by
 symm
 refine sum_nbij' outA inA ?_ ?_ ?_ ?_ ?_
 all_goals
  rintro ⟨i,c,d,s⟩ h
  simp only[outA,inA,wedgeA,lag,discount,mem_filter,sheet_mem,
   mem_face (by decide:0<1) (by decide:0<2) (by decide:0<3) (by decide:0<3),
   high,Prod.mk.injEq,and_true,true_and] at *
  first | omega | apply congrArg₂ F<;>omega
def outB(t r:ℕ)(x:Cell):Cell:=
 (2*x.2.2.2+t,x.2.1,x.2.2.1,2*x.2.1+3*x.1+r+1+x.2.2.2)
def inB(x:Cell):Cell:=
 ((2*x.2.2.2-x.1-4*x.2.1-1)/2/3,x.2.1,x.2.2.1,x.1/2)
theorem sum_B(ht:t<2)(hr:r<3)(w:ℕ)(F:ℕ→ℕ→ℤ):
  ∑x∈edgeB w t r,F (discount x) (lag x) =
   ∑x∈face w (1+t+r) 3 4 3 3,
    F (1+t+r+high x 3 3 0 3) (2+t+2*r+high x 6 6 2 4):=by
 symm
 refine sum_nbij' (outB t r) inB ?_ ?_ ?_ ?_ ?_
 all_goals
  rintro ⟨i,c,d,s⟩ h
  simp only[outB,inB,edgeB,wedgeB,tagB,lag,discount,mem_filter,sheet_mem,
   mem_face (by decide:0<3) (by decide:0<4) (by decide:0<3) (by decide:0<3),
   high,Prod.mk.injEq,and_true,true_and] at *
  first | omega | apply congrArg₂ F<;>omega
end Aster71.Biv
end
end
/- AsterLastWedge71 -/
section
/-! Coordinates on the middle region including its upper boundary. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable{a b c d e f g h i j l m n p q r s t u v w:ℕ}
def zeroC(t:ℕ):=(t+1)%2
def slackC(t:ℕ):=t/2+1
def widthC(t:ℕ):=zeroC t+2+slackC t
def cutC(t:ℕ):=(6*slackC t+3*zeroC t)/4
def offC(t:ℕ):=1+slackC t+cutC t
def outC(t:ℕ)(x:Cell):Cell:=
 (2*x.2.2.2+zeroC t,x.2.1+1+x.1,x.2.2.1,2*x.2.1+slackC t+x.2.2.2)
def inC(x:Cell):Cell:=
 let j:=(2*x.2.2.2-x.1-1)/4
 (x.2.1-j-1,j,x.2.2.1,x.1/2)
theorem sum_C(ht:t<4)(w:ℕ)(F:ℕ→ℕ→ℤ):
  ∑x∈edgeC w t,F (discount x) (lag x) =
   ∑x∈face w (widthC t) 2 4 3 3,
    F (cutC t+high x 0 3 0 3) (offC t+high x 1 6 2 4):=by
 symm
 refine sum_nbij' (outC t) inC ?_ ?_ ?_ ?_ ?_
 all_goals
  rintro ⟨i,c,d,s⟩ h
  simp only[outC,inC,edgeC,wedgeC,tagC,offC,cutC,widthC,slackC,zeroC,lag,discount,
   mem_filter,sheet_mem,
   mem_face (by decide:0<2) (by decide:0<4) (by decide:0<3) (by decide:0<3),
   high,Prod.mk.injEq,true_and] at *
  first | omega | apply congrArg₂ F<;>omega
theorem sum_sheet(w:ℕ)(F:ℕ→ℕ→ℤ):
  ∑x∈sheets w,F (discount x) (lag x) =
   (∑x∈face w 0 1 2 3 3,F (high x 0 0 0 3) (high x 0 1 2 4)) +
   (∑t∈range 2,∑r∈range 3,∑x∈face w (1+t+r) 3 4 3 3,
    F (1+t+r+high x 3 3 0 3) (2+t+2*r+high x 6 6 2 4)) +
   ∑t∈range 4,∑x∈face w (widthC t) 2 4 3 3,
    F (cutC t+high x 0 3 0 3) (offC t+high x 1 6 2 4):=by
 rw[split_sheet,sum_A]
 refine congrArg₂ Int.add (congrArg₂ Int.add rfl ?_) ?_
 · refine sum_congr rfl fun t ht=>sum_congr rfl fun r hr=> ?_
   exact sum_B (mem_range.mp ht) (mem_range.mp hr) _ _
 exact sum_congr rfl fun _ ht=>sum_C (mem_range.mp ht) _ _
end Aster71.Biv
end
end
/- AsterDiscount71 -/
section
/-! Separate the local fee into an infinite first part and a tail independent of the active slope. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable{a b c d e f g h i j l m n p q r s t u v w:ℕ}
def third(l:ℕ):=(l+2)/3
def bonus(m l:ℕ):=
 grab m (tent 1) (l+third l)-grab m (tent 4) (4*third l)
theorem fee_row(hl:third l≤n)(m:ℕ):
  ∑a∈range n,((m-(a+min (3*a) l):ℕ):ℤ) =
   grab m (tent 4) 0+bonus m l-grab m (tent 1) (l+n):=by
 have hs (f:ℕ→ℤ): ∑a∈range n,f a =
   (∑a∈range (third l),f a) + ∑a∈range (n-third l),f (third l+a):=by
  rw[←sum_range_add,Nat.add_sub_of_le hl]
 rw[hs]
 have ha: ∑a∈range (third l),((m-(a+min (3*a) l):ℕ):ℤ) =
   grab m (tent 4) 0-grab m (tent 4) (4*third l):=by
  simpa only[zero_add] using
   (show ∑a∈range (third l),((m-(a+min (3*a) l):ℕ):ℤ) =
    grab m (tent 4) 0-grab m (tent 4) (0+4*third l) by
     rw[←tent_sum Dp]
     refine sum_congr rfl fun a h=> ?_
     rw[mem_range,third] at h
     omega)
 have hb: ∑a∈range (n-third l),
   ((m-(third l+a+min (3*(third l+a)) l):ℕ):ℤ) =
   grab m (tent 1) (l+third l)-grab m (tent 1) (l+n):=by
  rw[show l+n=l+third l+1*(n-third l) by omega,←tent_sum Dp]
  refine sum_congr rfl fun a _=> ?_
  unfold third
  clear * -; omega
 rw[ha,hb,bonus]
 ring
def charge(m a:ℕ)(x:Cell):=
 ∑i∈range (a+1-(x.1+x.2.1+x.2.2.1)),((m-(i+min (3*i) (discount x)):ℕ):ℤ)
theorem charge_eq(ha:w≤a){x:Cell}(hx:x∈sheets w)(m:ℕ):
  charge m a x=grab m (tent 4) 0+bonus m (discount x)-
   grab (w+m-a) (tent 1) (1+lag x):=by
 rcases x with ⟨b,c,d,s⟩
 rw[sheet_mem] at hx
 rw[charge,fee_row,grab_tent (u:=1+lag _),grab_tent (s:=1)]
 · simp only[lag]
   rw[show m-(discount (b,c,d,s)+(a+1-(b+c+d))) =
    w+m-a-(1+(c+2*d+s+discount (b,c,d,s))) by clear * - ha hx; omega]
 simp only[third,discount]
 clear * - ha hx; omega
end Aster71.Biv
end
end
/- AsterMainSeries71 -/
section
/-! The first part of the local rank has this fixed rational generating series. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable{a b c d e f g h i j l m n p q r s t u v w:ℕ}
def packet(i j a r s b:ℕ):=
 beam i j 3 3 a (4*r) (4*s) 0 4 (b+third b) (tent 1) -
  beam i j 3 3 a (4*r) (4*s) 0 4 (4*third b) (tent 4)
def mainCap:=
 beam 1 2 3 1 0 0 0 0 0 0 (tent 4)+packet 1 2 0 0 0 0 +
  (∑t∈range 2,∑r∈range 3,packet 3 4 (1+t+r) 1 1 (1+t+r)) +
  ∑t∈range 4,packet 2 4 (widthC t) 0 1 (cutC t)
theorem pick_base(w m:ℕ):
  pick w m (beam 1 2 3 1 0 0 0 0 0 0 (tent 4)) =
   ∑_∈sheets w,grab m (tent 4) 0:=by
 rw[pick_face Dp Dp Dp Dp _ _ _ _ _ _ _ _ (thin_tent _)]
 simp[sheets,high]
theorem pick_packet(hi:0< i)(hj:0<j)(w m a r s b:ℕ):
  pick w m (packet i j a r s b) =
   ∑x∈face w a i j 3 3,bonus m (b+high x (3*r) (3*s) 0 3):=by
 rw[packet,map_sub,pick_face hi hj Dp Dp _ _ _ _ _ _ _ _ (thin_tent _),
  pick_face hi hj Dp Dp _ _ _ _ _ _ _ _ (thin_tent _),←sum_sub_distrib]
 refine sum_congr rfl fun x _=> ?_
 unfold bonus
 refine congrArg₂ Int.sub (congrArg _ ?_) (congrArg _ ?_)
 all_goals simp only[third,high,Nat.mul_assoc];omega
theorem pick_main(w m:ℕ):
  pick w m mainCap= ∑x∈sheets w,(grab m (tent 4) 0+bonus m (discount x)):=by
 rw[mainCap,map_add,map_add,map_add,pick_base,sum_add_distrib,
  sum_sheet w (fun l _=>bonus m l)]
 simp only[map_sum,pick_packet (by decide:0<1) (by decide:0<2),
  pick_packet (by decide:0<3) (by decide:0<4),pick_packet (by decide:0<2) (by decide:0<4),
  Nat.mul_zero,Nat.mul_one,zero_add,add_assoc]
end Aster71.Biv
end
end
/- AsterTailSeries71 -/
section
/-! The complementary tail and the final two-coefficient formula. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable{a b c d e f g h i j l m n p q r s t u v w:ℕ}
def tailCap:=
 beam 1 2 3 3 0 0 1 2 4 1 (tent 1) +
  (∑t∈range 2,∑r∈range 3,beam 3 4 3 3 (1+t+r) 6 6 2 4 (1+(2+t+2*r)) (tent 1)) +
  ∑t∈range 4,beam 2 4 3 3 (widthC t) 1 6 2 4 (1+offC t) (tent 1)
theorem pick_tail(w m:ℕ):
  pick w m tailCap= ∑x∈sheets w,grab m (tent 1) (1+lag x):=by
 rw[tailCap,map_add,map_add,sum_sheet w (fun _ l=>grab m (tent 1) (1+l))]
 have h (i j:ℕ) (hi:0< i) (hj:0<j) (a r s b:ℕ):=
  pick_face hi hj (by decide:0<3) (by decide:0<3) w m a b r s 2 4 (thin_tent 1)
 simp only[map_sum,h 1 2 Dp Dp,h 3 4 Dp Dp,
  h 2 4 Dp Dp,add_assoc]
theorem fee_eq(ha:w≤a)(m:ℕ):
  ∑x∈sheets w,charge m a x=pick w m mainCap-pick w (w+m-a) tailCap:=by
 rw[pick_main,pick_tail,←sum_sub_distrib]
 exact sum_congr rfl fun x hx=>charge_eq ha hx m
end Aster71.Biv
end
end
/- AsterLot71 -/
section
/-! Numerators certified relative to a common denominator. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable{a b c d e f g h i j l m n p q r s t u v w:ℕ}
structure Lot(D:List Ray) (A:Series) where
 num:Stamp
 valid:num.val=A*(denominator D).val
namespace Lot
variable{D:List Ray}{A B:Series}
def add(x:Lot D A)(y:Lot D B):Lot D (A+B):=
 ⟨x.num.add y.num,by rw[Stamp.val_add,x.valid,y.valid,add_mul]⟩
def sub(x:Lot D A)(y:Lot D B):Lot D (A-B):=
 ⟨x.num.sub y.num,by rw[Stamp.val_sub,x.valid,y.valid,sub_mul]⟩
def collate{f:ℕ→ Series}(F:∀i,Lot D (f i))(n:ℕ):Lot D (∑i∈range n,f i):=
 match n with
 | 0=>⟨Stamp.zero,by rw[Stamp.val_zero,sum_range_zero,zero_mul]⟩
 | n+1=>
  let G:=(collate F n).add (F n)
  ⟨G.num,by rw[sum_range_succ];exact G.valid⟩
def beams{i j k l r s t u v:ℕ}(a b:ℕ)
  (h:cover D [(i,r),(j,s),(k,t),(l,u),(0,v),(0,1),(0,1)]=true):
  Lot D (beam i j k l a r s t u b (tent v)):=by
 let T:List Ray:=[(i,r),(j,s),(k,t),(l,u),(0,v),(0,1),(0,1)]
 refine⟨(Stamp.lone a (b+1)).mul (denominator (leftover D T)),?_⟩
 rw[Stamp.val_mul,Stamp.val_lone,←cover_eq (T:=T) h,
  show rune a (b+1)=rune a b*rune 0 1 by simp only[rune_mul,Nat.add_zero]]
 simp only[T,basket,beam,tent,unitFee]
 ring
end Lot
end Aster71.Biv
end
end
/- AsterCapLots71 -/
section
/-! Certified numerators of the two parts of the rank. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable{a b c d e f g h i j l m n p q r s t u v w:ℕ}
def dMain:List Ray:=
 [(1,0),(1,0),(2,0),(3,0),(0,4),(0,1),(0,1),(0,1),(3,4),(3,4),(4,4)]
def dTail:List Ray:=
 [(3,2),(3,4),(0,1),(0,1),(0,1),(2,1),(1,0),(4,6),(3,6)]
def lotMain:Lot dMain mainCap:=
 let a:Lot dMain (beam 1 2 3 1 0 0 0 0 0 0 (tent 4)):=Lot.beams _ _ Dp
 let b:Lot dMain (packet 1 2 0 0 0 0):=
  (Lot.beams _ _ Dp).sub (Lot.beams _ _ Dp)
 let c (t r:ℕ):Lot dMain (packet 3 4 (1+t+r) 1 1 (1+t+r)):=
  (Lot.beams _ _ Dp).sub (Lot.beams _ _ Dp)
 let d (t:ℕ):Lot dMain (packet 2 4 (widthC t) 0 1 (cutC t)):=
  (Lot.beams _ _ Dp).sub (Lot.beams _ _ Dp)
 ((a.add b).add (Lot.collate (fun t=>Lot.collate (c t) 3) 2)).add (Lot.collate d 4)
def lotTail:Lot dTail tailCap:=
 let a:Lot dTail (beam 1 2 3 3 0 0 1 2 4 1 (tent 1)):=Lot.beams _ _ Dp
 let b (t r:ℕ):Lot dTail (beam 3 4 3 3 (1+t+r) 6 6 2 4 (1+(2+t+2*r)) (tent 1)):=
  Lot.beams _ _ Dp
 let c (t:ℕ):Lot dTail (beam 2 4 3 3 (widthC t) 1 6 2 4 (1+offC t) (tent 1)):=
  Lot.beams _ _ Dp
 (a.add (Lot.collate (fun t=>Lot.collate (b t) 3) 2)).add (Lot.collate c 4)
end Aster71.Biv
end
end
/- AsterRayDirection71 -/
section
/-! Choose which coordinate is evaluated before extracting a residue class. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable{a b c d e f g h i j l m n p q r s t u v w:ℕ}
variable(δ:Bool)
def pt(i j:ℕ):Ray:=if δ then (j,i) else (i,j)
def fetch(n m:ℕ):=pick (pt δ n m).1 (pt δ n m).2
def move(i j:ℕ):=rune (pt δ i j).1 (pt δ i j).2
def arc(i j:ℕ):=geo (pt δ i j).1 (pt δ i j).2
def token(i j:ℕ):=Stamp.lone (pt δ i j).1 (pt δ i j).2
@[simp] theorem token_val (i j:ℕ):(token δ i j).val=move δ i j:=rfl
theorem fetch_move(n m i j:ℕ)(A:Series):
  fetch δ n m (move δ i j*A) =
   if i≤n∧j≤ m then fetch δ (n-i) (m-j) A else 0:=by
 cases δ<;>simp only[fetch,pt,move,Bool.false_eq_true,ite_false,ite_true,pick_mul,and_comm]
theorem arc_inv(h:0< i+j):arc δ i j*(1-move δ i j)=1:=
 geo_inv (by cases δ<;>simp[pt]<;>omega)
theorem pick_left(hp:0<p)(n m d:ℕ):
  pick m n (geo p 0^(d+1)) =
   if n=0∧m%p=0 then rise d (m/p) else 0:=by
 have ht:Past p 0 m n (m+1):=Or.inl
  (lt_of_lt_of_le (Nat.lt_succ_self m) (Nat.le_mul_of_pos_left _ hp))
 rw[geo_pow (by omega),picked ht,sum_eq_single_of_mem (m/p) (mem_range.mpr
  (Nat.lt_succ_of_le (Nat.div_le_self _ _)))]
 · rw[pick_rune,zero_mul]
   have he:p*(m/p)=m↔m%p=0:=by
    have hm:=Nat.mod_add_div m p
    omega
   simp only[he,show 0=n↔n=0 from eq_comm,and_comm]
   split<;>simp
 intro u _ hu
 rw[pick_rune,ite_eq_right,mul_zero]
 rintro ⟨rfl,_⟩
 exact hu (Nat.mul_div_cancel_left _ hp).symm
theorem fetch_arc(hp:0<p)(n m d:ℕ):
  fetch δ n m (arc δ 0 p^(d+1)) =
   if n=0∧m%p=0 then rise d (m/p) else 0:=by
 cases δ
 · exact pick_pure hp _ _ _
 exact pick_left hp _ _ _
theorem fetch_int(n m:ℕ)(c:ℤ)(A:Series):
  fetch δ n m (c*A)=c*fetch δ n m A:=pick_int _ _ _ _
theorem arc_extract(hi:0< i)(j d n m:ℕ)(A:Series):
  fetch δ n m (arc δ i j^(d+1)*A) =
   ∑u∈range (n+1),rise d u*fetch δ n m (move δ (i*u) (j*u)*A):=by
 have hh:=Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (Nat.le_mul_of_pos_left (n+1) hi)
 cases δ
 · change pick n m (geo i j^(d+1)*A)=_
   rw[geo_pow (by omega)]
   exact pick_strand (Or.inl hh) _ _
 change pick m n (geo j i^(d+1)*A)=_
 rw[geo_pow (by omega)]
 exact pick_strand (Or.inr hh) _ _
end Aster71.Biv
end
end
/- AsterRayNote71 -/
section
/-! Integer coefficients as pairs of naturals and a short convolution kernel. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable{a b c d e f g h i j l m n p q r s t u v w:ℕ}
abbrev Note:=ℕ×ℕ
def tone(c:Note):ℤ:=(c.1:ℤ)-c.2
def quiet:Note:=(0,0)
def blend(a b:Note):Note:=(a.1+b.1,a.2+b.2)
def invert(a:Note):Note:=(a.2,a.1)
def amplify(n:ℕ)(a:Note):Note:=(n*a.1,n*a.2)
@[simp] theorem tone_zero:tone quiet=0:=rfl
@[simp] theorem tone_blend (a b:Note):tone (blend a b)=tone a+tone b:=by
 simp only[tone,blend,Nat.cast_add]
 ring
@[simp] theorem tone_invert (a:Note):tone (invert a)= -tone a:=by
 simp only[tone,invert]
 ring
@[simp] theorem tone_amplify (n:ℕ) (a:Note):tone (amplify n a)=n*tone a:=by
 simp only[tone,amplify,Nat.cast_mul]
 ring
/- These six orders recur throughout the finite volume tests. -/
def chooseFast(d n:ℕ):ℕ:=
 match d with
 | 0=>1
 | 1=>n+1
 | 2=>(n+1)*(n+2)/2
 | 3=>(n+1)*(n+2)*(n+3)/6
 | 4=>(n+1)*(n+2)*(n+3)*(n+4)/24
 | 5=>(n+1)*(n+2)*(n+3)*(n+4)*(n+5)/120
 | _=>(n+1).ascFactorial d/d.factorial
theorem chooseFast_eq(d n:ℕ):
  chooseFast d n=(n+1).ascFactorial d/d.factorial:=by
 by_cases h:d≤5
 · interval_cases d<;>norm_num[chooseFast,Nat.ascFactorial,Nat.factorial]<;>ring_nf
 · obtain⟨j,rfl⟩:=Nat.exists_eq_add_of_le' (show 6≤d by omega)
   rfl
theorem rise_fast(d n:ℕ):(chooseFast d n:ℤ)=rise d n:=by
 rw[chooseFast_eq]
 exact congrArg Nat.cast (Nat.choose_eq_asc_factorial_div_factorial n d).symm
def linePoly(δ:Bool)(p:ℕ):List Note→ Stamp
 | []=>Stamp.zero
 | x::xs=>(Stamp.raw 0 0 x.1 x.2).add ((token δ 0 p).mul (linePoly δ p xs))
def tune(d:ℕ):List Note→ℕ→Note
 | [],_=>quiet
 | x::xs,n=>blend (amplify (chooseFast d n) x) (if n=0 then quiet else tune d xs (n-1))
theorem line_cons(δ:Bool)(p:ℕ)(x:Note)(xs:List Note):
  (linePoly δ p (x::xs)).val=(tone x:Series)+move δ 0 p*(linePoly δ p xs).val:=by
 simp[linePoly,tone]
end Aster71.Biv
end
end
/- AsterTune71 -/
section
/-! Extract a coefficient from one residue class of a power of a geometric series. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable{a b c d e f g h i j l m n p q r s t u v w:ℕ}
theorem fetch_line(δ:Bool)(hp:0<p)(d n m:ℕ)(xs:List Note):
  fetch δ n m ((linePoly δ p xs).val*arc δ 0 p^(d+1)) =
   if n=0∧m%p=0 then tone (tune d xs (m/p)) else 0:=by
 induction xs generalizing m with
 | nil=>
  simp only[linePoly,Stamp.val_zero,zero_mul,map_zero,tune,tone_zero,ite_self]
 | cons x xs ih=>
  rw[line_cons,add_mul,mul_assoc,map_add,fetch_int,fetch_arc _ hp,fetch_move]
  by_cases hm:p≤ m
  · rw[ite_eq_left (show 0≤n∧p≤ m from ⟨Nat.zero_le _,hm⟩),Nat.sub_zero,ih]
    obtain⟨k,rfl⟩:=Nat.exists_eq_add_of_le hm
    rw[Nat.add_sub_cancel_left,Nat.add_mod_left,Nat.add_div_left _ hp]
    split
    · rw[tune,ite_eq_right (Nat.succ_ne_zero _),Nat.add_sub_cancel,tone_blend,tone_amplify,rise_fast]
      ring
    ring
  rw[ite_eq_right (show ¬(0≤n∧p≤m) by omega),Nat.div_eq_of_lt (by omega)]
  split
  · rw[tune,ite_eq_left rfl,tone_blend,tone_zero,tone_amplify,rise_fast]
    ring
  ring
def ridge(δ:Bool)(p:ℕ):List (List Note)→ Stamp
 | []=>Stamp.zero
 | x::xs=>(linePoly δ p x).add ((token δ 0 1).mul (ridge δ p xs))
/- On the frequent row lengths, read both coordinates at once.
   Writing n as q plus the row length guarantees that every recursive
   call on a nonempty row has positive index. All other inputs follow
   the original recursion, including the truncation at index zero. -/
def shortTune(k:ℕ)(xs:List Note)(n:ℕ):Note:=
 match k,xs,n with
 | 3,[a,b,c],q+3=>
   (((q+4)*(q+5)*(q+6)/6)*a.1+(((q+3)*(q+4)*(q+5)/6)*b.1+(((q+2)*(q+3)*(q+4)/6)*c.1+(0))),
    ((q+4)*(q+5)*(q+6)/6)*a.2+(((q+3)*(q+4)*(q+5)/6)*b.2+(((q+2)*(q+3)*(q+4)/6)*c.2+(0))))
 | 4,[a,b,c,d],q+4=>
   (((q+5)*(q+6)*(q+7)*(q+8)/24)*a.1+(((q+4)*(q+5)*(q+6)*(q+7)/24)*b.1+(((q+3)*(q+4)*(q+5)*(q+6)/24)*c.1+(((q+2)*(q+3)*(q+4)*(q+5)/24)*d.1+(0)))),
    ((q+5)*(q+6)*(q+7)*(q+8)/24)*a.2+(((q+4)*(q+5)*(q+6)*(q+7)/24)*b.2+(((q+3)*(q+4)*(q+5)*(q+6)/24)*c.2+(((q+2)*(q+3)*(q+4)*(q+5)/24)*d.2+(0)))))
 | 5,[a,b,c,d],q+4=>
   (((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*a.1+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*b.1+(((q+3)*(q+4)*(q+5)*(q+6)*(q+7)/120)*c.1+(((q+2)*(q+3)*(q+4)*(q+5)*(q+6)/120)*d.1+(0)))),
    ((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*a.2+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*b.2+(((q+3)*(q+4)*(q+5)*(q+6)*(q+7)/120)*c.2+(((q+2)*(q+3)*(q+4)*(q+5)*(q+6)/120)*d.2+(0)))))
 | 5,[a,b,c,d,e],q+5=>
   (((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*a.1+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*b.1+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*c.1+(((q+3)*(q+4)*(q+5)*(q+6)*(q+7)/120)*d.1+(((q+2)*(q+3)*(q+4)*(q+5)*(q+6)/120)*e.1+(0))))),
    ((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*a.2+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*b.2+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*c.2+(((q+3)*(q+4)*(q+5)*(q+6)*(q+7)/120)*d.2+(((q+2)*(q+3)*(q+4)*(q+5)*(q+6)/120)*e.2+(0))))))
 | 5,[a,b,c,d,e,f],q+6=>
   (((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*a.1+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*b.1+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*c.1+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*d.1+(((q+3)*(q+4)*(q+5)*(q+6)*(q+7)/120)*e.1+(((q+2)*(q+3)*(q+4)*(q+5)*(q+6)/120)*f.1+(0)))))),
    ((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*a.2+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*b.2+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*c.2+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*d.2+(((q+3)*(q+4)*(q+5)*(q+6)*(q+7)/120)*e.2+(((q+2)*(q+3)*(q+4)*(q+5)*(q+6)/120)*f.2+(0)))))))
 | 5,[a,b,c,d,e,f,g],q+7=>
   (((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*a.1+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*b.1+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*c.1+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*d.1+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*e.1+(((q+3)*(q+4)*(q+5)*(q+6)*(q+7)/120)*f.1+(((q+2)*(q+3)*(q+4)*(q+5)*(q+6)/120)*g.1+(0))))))),
    ((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*a.2+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*b.2+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*c.2+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*d.2+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*e.2+(((q+3)*(q+4)*(q+5)*(q+6)*(q+7)/120)*f.2+(((q+2)*(q+3)*(q+4)*(q+5)*(q+6)/120)*g.2+(0))))))))
 | 4,[a,b,c],q+3=>
   (((q+4)*(q+5)*(q+6)*(q+7)/24)*a.1+(((q+3)*(q+4)*(q+5)*(q+6)/24)*b.1+(((q+2)*(q+3)*(q+4)*(q+5)/24)*c.1+(0))),
    ((q+4)*(q+5)*(q+6)*(q+7)/24)*a.2+(((q+3)*(q+4)*(q+5)*(q+6)/24)*b.2+(((q+2)*(q+3)*(q+4)*(q+5)/24)*c.2+(0))))
 | 4,[a,b,c,d,e],q+5=>
   (((q+6)*(q+7)*(q+8)*(q+9)/24)*a.1+(((q+5)*(q+6)*(q+7)*(q+8)/24)*b.1+(((q+4)*(q+5)*(q+6)*(q+7)/24)*c.1+(((q+3)*(q+4)*(q+5)*(q+6)/24)*d.1+(((q+2)*(q+3)*(q+4)*(q+5)/24)*e.1+(0))))),
    ((q+6)*(q+7)*(q+8)*(q+9)/24)*a.2+(((q+5)*(q+6)*(q+7)*(q+8)/24)*b.2+(((q+4)*(q+5)*(q+6)*(q+7)/24)*c.2+(((q+3)*(q+4)*(q+5)*(q+6)/24)*d.2+(((q+2)*(q+3)*(q+4)*(q+5)/24)*e.2+(0))))))
 | 5,[a,b,c,d,e,f,g,h],q+8=>
   (((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*a.1+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*b.1+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*c.1+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*d.1+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*e.1+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*f.1+(((q+3)*(q+4)*(q+5)*(q+6)*(q+7)/120)*g.1+(((q+2)*(q+3)*(q+4)*(q+5)*(q+6)/120)*h.1+(0)))))))),
    ((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*a.2+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*b.2+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*c.2+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*d.2+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*e.2+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*f.2+(((q+3)*(q+4)*(q+5)*(q+6)*(q+7)/120)*g.2+(((q+2)*(q+3)*(q+4)*(q+5)*(q+6)/120)*h.2+(0)))))))))
 | 5,[a,b,c,d,e,f,g,h,i],q+9=>
   (((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*a.1+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*b.1+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*c.1+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*d.1+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*e.1+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*f.1+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*g.1+(((q+3)*(q+4)*(q+5)*(q+6)*(q+7)/120)*h.1+(((q+2)*(q+3)*(q+4)*(q+5)*(q+6)/120)*i.1+(0))))))))),
    ((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*a.2+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*b.2+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*c.2+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*d.2+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*e.2+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*f.2+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*g.2+(((q+3)*(q+4)*(q+5)*(q+6)*(q+7)/120)*h.2+(((q+2)*(q+3)*(q+4)*(q+5)*(q+6)/120)*i.2+(0))))))))))
 | _,_,_=>tune k xs n
set_option maxHeartbeats 10000000 in
theorem shortTune_eq(d n:ℕ)(xs:List Note):
  shortTune d xs n=tune d xs n:=by
 unfold shortTune
 split<;>rfl
def toneAt(d n:ℕ):List (List Note)→ℕ→Note
 | [],_=>quiet
 | x::_,0=>shortTune d x n
 | _::xs,t+1=>toneAt d n xs t
theorem toneAt_end(d n:ℕ){xs:List (List Note)}(h:xs.length≤t):
  toneAt d n xs t=quiet:=by
 induction xs generalizing t with
 | nil=>rw[toneAt]
 | cons x xs ih=>
  rw[List.length_cons] at h
  cases t with
  | zero=>omega
  | succ t=>rw[toneAt,ih (by omega)]
end Aster71.Biv
end
end
/- AsterRayRidge71 -/
section
/-! Select one residue bucket before evaluating the convolution. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable{a b c d e f g h i j l m n p q r s t u v w:ℕ}
variable{k:ℕ}
theorem fetch_ridge_aux(δ:Bool)(hp:0<p)(d n:ℕ){xs:List (List Note)}
  (hx:xs.length≤p)(k:ℕ)(hr:r<p):
  fetch δ n (r+p*k) ((ridge δ p xs).val*arc δ 0 p^(d+1)) =
   if n=0 then tone (toneAt d k xs r) else 0:=by
 induction xs generalizing r k with
 | nil=>
  simp only[ridge,Stamp.val_zero,zero_mul,map_zero,toneAt,tone_zero,ite_self]
 | cons x xs ih=>
  rw[List.length_cons] at hx
  rw[ridge,Stamp.val_add,Stamp.val_mul,token_val,add_mul,mul_assoc,map_add,fetch_line δ hp,
   fetch_move,Nat.sub_zero,Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt hr,Nat.zero_add,
   Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr]
  have hl:xs.length≤p:=by omega
  cases r with
  | zero=>
   rw[toneAt,shortTune_eq]
   simp only[and_true,zero_add]
   cases k with
   | zero=>
    simp
   | succ k=>
    have hh:1≤p*(k+1):=by rw[Nat.mul_succ];omega
    rw[ite_eq_left (show 0≤n∧1≤p*(k+1) from ⟨Nat.zero_le _,hh⟩),
     show p*(k+1)-1=p-1+p*k by rw[Nat.mul_succ];omega,
     ih hl k (show p-1<p by omega),toneAt_end _ _ (show xs.length≤p-1 by omega),
     tone_zero,ite_self,add_zero]
  | succ r=>
   rw[ite_eq_right (show ¬(n=0∧r+1=0) by omega),zero_add,
    ite_eq_left (show 0≤n∧1≤r+1+p*k by omega),
    show r+1+p*k-1=r+p*k by omega,ih hl k (by omega),toneAt]
theorem fetch_ridge(δ:Bool)(hp:0<p)(d n m:ℕ){xs:List (List Note)}
  (hx:xs.length≤p):
  fetch δ n m ((ridge δ p xs).val*arc δ 0 p^(d+1)) =
   if n=0 then tone (toneAt d (m/p) xs (m%p)) else 0:=by
 have hh:=fetch_ridge_aux δ hp d n hx (m/p) (Nat.mod_lt m hp)
 rw[Nat.mod_add_div] at hh
 exact hh
end Aster71.Biv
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
/- AsterRayPhase71 -/
section
/-! Extract along the remaining ray and a fixed origin. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable{a b c d e f g h i j l m n p q r s t u v w:ℕ}
variable{k:ℕ}
theorem fetch_both(δ:Bool)(hl:0<l)(hp:0<p)(d k n m c:ℕ)
  {xs:List (List Note)}(hx:xs.length≤p):
  fetch δ n m (arc δ l c^(d+1)*((ridge δ p xs).val*arc δ 0 p^(k+1))) =
   if n%l=0∧c*(n/l)≤m then
    tone (amplify (chooseFast d (n/l))
     (toneAt k ((m-c*(n/l))/p) xs ((m-c*(n/l))%p))) else 0:=by
 rw[arc_extract δ hl,sum_eq_single_of_mem (n/l)
  (mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_self _ _)))]
 · rw[fetch_move,fetch_ridge δ hp _ _ _ hx,tone_amplify,rise_fast]
   have hh:=Nat.mod_add_div n l
   split_ifs<;>first | omega | rfl | rw[mul_zero]
 intro u _ hu
 have he:l*u≠n:=by
  rintro rfl
  exact hu (Nat.mul_div_cancel_left _ hl).symm
 rw[fetch_move,fetch_ridge δ hp _ _ _ hx]
 split_ifs<;>first | omega | rw[mul_zero]
structure Channel where
 slope:ℕ
 order:ℕ
 period:ℕ
 power:ℕ
 table:List (List Note)
namespace Channel
def valid(x:Channel):=0<x.period∧x.table.length≤x.period
def value(δ:Bool)(l:ℕ)(x:Channel):=
 arc δ l x.slope^(x.order+1) *
  ((ridge δ x.period x.table).val*arc δ 0 x.period^(x.power+1))
def calcAt(n m:ℕ)(x:Channel):=
 let s:=x.slope*n
 let b:=m-s
 if s≤m then amplify (chooseFast x.order n)
  (toneAt x.power (b/x.period) x.table (b%x.period)) else quiet
theorem tap(δ:Bool)(hl:0<l)(n m:ℕ){x:Channel}(hx:x.valid):
  fetch δ n m (value δ l x) =
   if n%l=0 then tone (calcAt (n/l) m x) else 0:=by
 rw[value,fetch_both δ hl hx.1 _ _ _ _ _ hx.2]
 unfold calcAt
 dsimp only
 split_ifs<;>first | rfl | omega
end Channel
end Aster71.Biv
end
end
/- AsterRayCollection71 -/
section
/-! Group the rational summands by the residue of the first argument. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable{a b c d e f g h i j l m n p q r s t u v w:ℕ}
def openChannels(δ:Bool)(l:ℕ):List Channel→ Series
 | []=>0
 | x::xs=>x.value δ l+openChannels δ l xs
def applyChannels(n m:ℕ):List Channel→Note
 | []=>quiet
 | x::xs=>blend (x.calcAt n m) (applyChannels n m xs)
def clean(xs:List Channel):Bool:=
 xs.all fun x=>decide (0<x.period) && decide (x.table.length≤x.period)
theorem fetch_channels(δ:Bool)(hl:0<l)(n m:ℕ){xs:List Channel}
  (h:clean xs=true):
  fetch δ n m (openChannels δ l xs) =
   if n%l=0 then tone (applyChannels (n/l) m xs) else 0:=by
 induction xs with
 | nil=>simp only[openChannels,map_zero,applyChannels,tone_zero,ite_self]
 | cons x xs ih=>
  simp only[clean,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
  rw[openChannels,map_add,Channel.tap δ hl _ _ h.1,ih h.2,applyChannels,tone_blend]
  split<;>simp
theorem fetch_shift(δ:Bool)(hl:0<l)(hr:r<l)(n m:ℕ){xs:List Channel}
  (h:clean xs=true):
  fetch δ n m (move δ r 0*openChannels δ l xs) =
   if n%l=r then tone (applyChannels (n/l) m xs) else 0:=by
 rw[fetch_move,Nat.sub_zero,fetch_channels δ hl _ _ h]
 by_cases he:n%l=r
 · subst r
   have hz:n-n%l=l*(n/l):=by have:=Nat.mod_add_div n l;omega
   rw[ite_eq_left (And.intro (Nat.mod_le n l) (Nat.zero_le m)),hz,Nat.mul_mod_right,
    Nat.mul_div_cancel_left _ hl,ite_eq_left rfl,ite_eq_left rfl]
 rw[ite_eq_right he]
 split
 · rename_i hh
   apply ite_eq_right
   intro hh'
   have heq:r+l*((n-r)/l)=n:=by have:=Nat.mod_add_div (n-r) l;omega
   apply he
   conv_lhs=>rw[←heq]
   rw[Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr]
 rfl
abbrev Network:=ℕ→ List Channel
def flow(δ:Bool)(l:ℕ)(T:Network):=
 ∑r∈range l,move δ r 0*openChannels δ l (T r)
def report(l:ℕ)(T:Network)(n m:ℕ):=
 applyChannels (n/l) m (T (n%l))
theorem fetch_flow(δ:Bool)(hl:0<l)(n m:ℕ){T:Network}
  (h:∀r<l,clean (T r)=true):
  fetch δ n m (flow δ l T)=tone (report l T n m):=by
 rw[flow,map_sum,report,sum_eq_single_of_mem (n%l) (mem_range.mpr (Nat.mod_lt n hl))]
 · rw[fetch_shift δ hl (Nat.mod_lt n hl) _ _ (h _ (Nat.mod_lt n hl)),ite_eq_left rfl]
 intro r hr he
 rw[fetch_shift δ hl (mem_range.mp hr) _ _ (h _ (mem_range.mp hr)),ite_eq_right (Ne.symm he)]
end Aster71.Biv
end
end
/- AsterRayRatio71 -/
section
/-! Raise a geometric factor to a common period before clearing denominators. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable{a b c d e f g h i j l m n p q r s t u v w:ℕ}
variable{δ:Bool}
def axis(δ:Bool)(i j:ℕ):=Stamp.one.sub (token δ i j)
theorem axis_val(δ:Bool)(i j:ℕ):(axis δ i j).val=1-move δ i j:=by
 rw[axis,Stamp.val_sub,Stamp.val_one,token_val]
theorem move_pow(δ:Bool)(i j n:ℕ):
  move δ i j^n=move δ (i*n) (j*n):=by
 cases δ<;>exact rune_pow _ _ _
def ratio(δ:Bool)(p:ℕ):ℕ→ Stamp
 | 0=>Stamp.one
 | n+1=>Stamp.one.add ((token δ 0 p).mul (ratio δ p n))
theorem ratio_eq(δ:Bool)(p n:ℕ):
  (ratio δ p n).val*(1-move δ 0 p)=1-move δ 0 p^(n+1):=by
 induction n with
 | zero=>rw[ratio,Stamp.val_one,one_mul,pow_one]
 | succ n ih=>
  rw[ratio,Stamp.val_add,Stamp.val_one,Stamp.val_mul,token_val,add_mul,
   mul_assoc,ih,pow_succ _ (n+1)]
  ring
theorem grow(δ:Bool)(hp:0<p)(hq:p*(n+1)=q):
  arc δ 0 p*(axis δ 0 q).val=(ratio δ p n).val:=by
 have hh:=ratio_eq δ p n
 rw[move_pow,Nat.zero_mul,hq] at hh
 rw[axis_val,←hh,mul_left_comm,arc_inv δ (by omega),mul_one]
def promote(δ:Bool)(q p j:ℕ):=
 ((ratio δ p (q/p-1)).pow (j+1)).mul ((axis δ 0 q).pow (5-j))
theorem grow_pow(δ:Bool)(hp:0<p)(hq:p*(q/p-1+1)=q)(hj:j≤5):
  arc δ 0 p^(j+1)*(axis δ 0 q).val^6=(promote δ q p j).val:=by
 rw[promote,Stamp.val_mul,Stamp.val_pow,Stamp.val_pow,←grow δ hp hq,mul_pow,
  mul_assoc,←pow_add,show j+1+(5-j)=6 by omega]
def repeatPoint(δ:Bool)(l c n:ℕ):=List.replicate n (pt δ l c)
theorem basket_rep(δ:Bool)(l c n:ℕ):
  basket (repeatPoint δ l c n)=arc δ l c^n:=by
 induction n with
 | zero=>rw[repeatPoint,List.replicate_zero,basket,pow_zero]
 | succ n ih=>
  rw[pow_succ',←ih,repeatPoint,List.replicate_succ,basket]
  rfl
end Aster71.Biv
end
end
/- AsterRayFrame71 -/
section
/-! A common denominator for all partial fractions in the given table. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable{a b c d e f g h i j l m n p q r s t u v w:ℕ}
structure Frame where
 rev:Bool
 period:ℕ
 base:ℕ
 rays:List Ray
namespace Frame
def divisor(F:Frame):=
 ((axis F.rev 0 F.base).pow 6).mul (denominator F.rays)
def points(F:Frame)(x:Channel):=
 repeatPoint F.rev F.period x.slope (x.order+1)
def numerator(F:Frame)(x:Channel):=
 ((ridge F.rev x.period x.table).mul (promote F.rev F.base x.period x.power)).mul
  (denominator (leftover F.rays (F.points x)))
def okay(F:Frame)(x:Channel):Bool:=
 (0<x.period && x.table.length≤x.period) &&
  (x.period*(F.base/x.period-1+1)==F.base && x.power≤5) && cover F.rays (F.points x)
theorem cleared(F:Frame){x:Channel}(h:F.okay x=true):
  (F.numerator x).val=x.value F.rev F.period*F.divisor.val:=by
 simp only[okay,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
 rw[numerator,Stamp.val_mul,Stamp.val_mul,←cover_eq h.2,points,basket_rep,divisor,
  Stamp.val_mul,Stamp.val_pow,←grow_pow F.rev h.1.1.1 h.1.2.1 h.1.2.2,Channel.value]
 ring
theorem all_clean(F:Frame){xs:List Channel}(h:xs.all F.okay=true):clean xs=true:=by
 simp only[clean,List.all_eq_true] at *
 intro x hx
 have hh:=h x hx
 simp only[okay,Bool.and_eq_true] at hh ⊢
 exact hh.1.1
theorem all_cleared(F:Frame){xs:List Channel}(h:xs.all F.okay=true):
  (Stamp.total F.numerator xs).val=openChannels F.rev F.period xs*F.divisor.val:=by
 induction xs with
 | nil=>rw[Stamp.total,Stamp.val_zero,openChannels,zero_mul]
 | cons x xs ih=>
  simp only[List.all_cons,Bool.and_eq_true] at h
  rw[Stamp.total,Stamp.val_add,F.cleared h.1,ih h.2,openChannels,add_mul]
def expand(F:Frame)(T:Network):ℕ→ Stamp
 | 0=>Stamp.zero
 | n+1=>(expand F T n).add ((token F.rev n 0).mul (Stamp.total F.numerator (T n)))
theorem expand_eq(F:Frame){T:Network}(h:∀r<n,(T r).all F.okay=true):
  (F.expand T n).val =
   (∑r∈range n,move F.rev r 0*openChannels F.rev F.period (T r))*F.divisor.val:=by
 induction n with
 | zero=>rw[expand,Stamp.val_zero,sum_range_zero,zero_mul]
 | succ n ih=>
  rw[expand,Stamp.val_add,Stamp.val_mul,token_val,F.all_cleared (h n (by omega)),
   ih (fun r hr=>h r (by omega)),sum_range_succ,add_mul,mul_assoc]
end Frame
end Aster71.Biv
end
end
/- AsterRayVerify71 -/
section
/-! Turn two small closed numerical checks into a uniform evaluation theorem. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable{a b c d e f g h i j l m n p q r s t u v w:ℕ}
namespace Frame
variable{F:Frame}{A:Series}{D:List Ray}
def valid(F:Frame)(T:Network)(D:List Ray):Bool:=
 (0<F.period && 0<F.base) &&
  (D.all (fun p=>decide (0<p.1+p.2)) && F.rays.all (fun p=>decide (0<p.1+p.2))) &&
  (List.range F.period).all (fun r=>(T r).all F.okay)
def passes(F:Frame)(T:Network)(L:Lot D A):Bool:=
 (((F.expand T F.period).mul (denominator D)).sub (L.num.mul F.divisor)).sigil.good
theorem divisor_inv(hq:0<F.base)(hd:F.rays.all (fun p=>decide (0<p.1+p.2))=true):
  (arc F.rev 0 F.base^6*basket F.rays)*F.divisor.val=1:=by
 rw[divisor,Stamp.val_mul,Stamp.val_pow,axis_val,mul_mul_mul_comm,basket_inv hd,mul_one,
  ←mul_pow,arc_inv _ (by omega),one_pow]
theorem cancel_aux{X₀ Y₀ P Q:Series}(h:P*Q=1)(he:X₀*Q=Y₀*Q):X₀=Y₀:=by
 calc
  _=X₀*(P*Q):=by rw[h,mul_one]
  _=Y₀*(P*Q):=by rw[mul_left_comm,he,mul_left_comm]
  _=_:=by rw[h,mul_one]
theorem read{T:Network}{L:Lot D A}(h:F.valid T D=true)(he:F.passes T L=true)
  (n m:ℕ):
  fetch F.rev n m A=tone (report F.period T n m):=by
 simp only[valid,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨⟨hl,hq⟩,hd,hf⟩,ha⟩:=h
 have hv:∀r<F.period,(T r).all F.okay=true:=
  fun _ hr=>List.all_eq_true.mp ha _ (List.mem_range.mpr hr)
 have hp:=Stamp.eq (x:=(F.expand T F.period).mul (denominator D))
  (y:=L.num.mul F.divisor) he
 rw[Stamp.val_mul,F.expand_eq hv,Stamp.val_mul,L.valid,mul_right_comm A] at hp
 have hh:flow F.rev F.period T=A:=
  cancel_aux (divisor_inv hq hf) (cancel_aux (basket_inv hd) hp)
 rw[←hh,fetch_flow F.rev hl n m (fun _ hr=>F.all_clean (hv _ hr))]
end Frame
def mainGrid:Frame:=⟨true,4,6,[(0,4),(0,4),(0,4),(3,4),(3,4),(4,4)]⟩
def tailGrid:Frame:=⟨false,6,20,[(6,0),(6,3),(6,4),(6,8),(6,9),(6,12)]⟩
end Aster71.Biv
end
end
/- AsterRayWeighted71 -/
section
/-! A separable weighted sum on all width sheets. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable{a b c d e f g h i j l m n p q r s t u v w:ℕ}
def partialStrand(w i:ℕ)(v:ℕ→ℤ):=
 ∑t∈range (w+1),(v t:Series)*rune (i*t) 0
theorem agree_strand(hi:0< i)(w:ℕ)(v:ℕ→ℤ):
  Agree w (strand i 0 v) (partialStrand w i v):=by
 intro n hn m
 have hp:Past i 0 n m (w+1):=
  Or.inl (lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_left (w+1) hi))
 simp only[picked hp,partialStrand,map_sum,pick_int,Nat.zero_mul]
def weighted(f g h:ℕ→ℤ):=
 geo 1 0*strand 3 0 h*strand 2 0 g*strand 1 0 f
theorem pick_weighted(w:ℕ)(f g h:ℕ→ℤ):
  pick w 0 (weighted f g h) =
   ∑x∈sheets w,f x.1*g x.2.1*h x.2.2.1:=by
 have he:=(((agree_geo (by decide:0<1) w 0).mul
  (agree_strand (by decide:0<3) w h)).mul (agree_strand (by decide:0<2) w g)).mul
   (agree_strand (by decide:0<1) w f)
 rw[weighted,he w le_rfl,sheets,face,sum_filter]
 simp only[partialStrand,partialGeo,sum_mul,mul_sum,map_sum,cube,sum_product,high,zero_mul]
 refine sum_congr rfl fun b _=>sum_congr rfl fun c _=>
  sum_congr rfl fun d _=>sum_congr rfl fun s _=> ?_
 have hh (a b c d:Series) (e f g:ℤ):
   d*((g:Series)*c)*((f:Series)*b)*((e:Series)*a)=((e*f*g:ℤ):Series)*(a*b*c*d):=by
  rw[Int.cast_mul,Int.cast_mul]
  ring
 rw[hh,pick_int,rune_mul,rune_mul,rune_mul,pick_rune]
 simp
def weight(a:ℕ)(v:ℕ):=(v:ℤ)^a
def mixed(a b c:ℕ):=weighted (weight a) (weight b) (weight c)
theorem pick_mixed(w a b c:ℕ):
  pick w 0 (mixed a b c) =
   ∑x∈sheets w,(x.1:ℤ)^a*(x.2.1:ℤ)^b*(x.2.2.1:ℤ)^c:=pick_weighted _ _ _ _
end Aster71.Biv
end
end
/- AsterEulerRec71 -/
section
/-! First differences give denominator recurrences for the first three moments. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable{a b c d e f g h i j l m n p q r s t u v w:ℕ}
def orderSum(i d:ℕ):=strand i 0 (weight d)
theorem order_zero(i:ℕ):orderSum i 0=geo i 0:=by
 rw[orderSum,geo,show weight 0=fun _=>1 by ext;simp[weight]]
theorem increment(hi:0< i)(v w:ℕ→ℤ)(h:∀t,v (t+1)=v t+w t):
  strand i 0 v*(1-rune i 0)=(v 0:Series)+rune i 0*strand i 0 w:=by
 have hv:=strand_step (show 0< i+0 by omega) v
 simp only[h,strand_plus] at hv
 rw[mul_sub,mul_one,sub_eq_iff_eq_add]
 exact hv.trans (by ring)
theorem order_one(hi:0< i):
  orderSum i 1*(1-rune i 0)=rune i 0*orderSum i 0:=by
 rw[orderSum,increment hi _ (weight 0) (by intro t;simp[weight]),orderSum]
 simp[weight]
theorem order_two(hi:0< i):
  orderSum i 2*(1-rune i 0)=rune i 0*(2*orderSum i 1+orderSum i 0):=by
 have he (t:ℕ):weight 2 (t+1)=weight 2 t+(2*weight 1 t+weight 0 t):=by
  simp[weight]
  ring
 rw[orderSum,increment hi _ _ he,strand_plus,strand_scale,orderSum,orderSum]
 simp[weight]
theorem order_three(hi:0< i):
  orderSum i 3*(1-rune i 0) =
   rune i 0*(3*orderSum i 2+3*orderSum i 1+orderSum i 0):=by
 have he (t:ℕ):
   weight 3 (t+1)=weight 3 t+(3*weight 2 t+3*weight 1 t+weight 0 t):=by
  simp[weight]
  ring
 rw[orderSum,increment hi _ _ he,strand_plus,strand_plus,strand_scale,strand_scale,
  orderSum,orderSum,orderSum]
 simp[weight]
end Aster71.Biv
end
end
/- AsterEulerNum71 -/
section
/-! Explicit polynomial numerators for one-variable power sums. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable{a b c d e f g h i j l m n p q r s t u v w:ℕ}
def euler(i:ℕ):ℕ→ Stamp
 | 0=>Stamp.one
 | 1=>Stamp.lone i 0
 | 2=>(Stamp.lone i 0).add ((Stamp.lone i 0).pow 2)
 | _=>
  let x:=Stamp.lone i 0
  (x.add ((Stamp.raw 0 0 4 0).mul (x.pow 2))).add (x.pow 3)
theorem euler_zero(hi:0< i):orderSum i 0*(1-rune i 0)=1:=by
 rw[order_zero,geo_inv (by omega)]
theorem euler_one(hi:0< i):
  orderSum i 1*(1-rune i 0)^2=rune i 0:=by
 rw[sq,←mul_assoc,order_one hi,mul_assoc,euler_zero hi,mul_one]
theorem euler_two(hi:0< i):
  orderSum i 2*(1-rune i 0)^3=rune i 0+rune i 0^2:=by
 rw[pow_succ',←mul_assoc,order_two hi,mul_assoc,add_mul,mul_assoc (2:Series),
  euler_one hi,show orderSum i 0*(1-rune i 0)^2=1-rune i 0 by
   rw[sq,←mul_assoc,euler_zero hi,one_mul]]
 ring
theorem euler_three(hi:0< i):
  orderSum i 3*(1-rune i 0)^4=rune i 0+4*rune i 0^2+rune i 0^3:=by
 rw[pow_succ',←mul_assoc,order_three hi,mul_assoc,add_mul,add_mul,
  mul_assoc (3:Series),euler_two hi,mul_assoc (3:Series),
  show orderSum i 1*(1-rune i 0)^3=rune i 0*(1-rune i 0) by
   rw[pow_succ,←mul_assoc,euler_one hi],
  show orderSum i 0*(1-rune i 0)^3=(1-rune i 0)^2 by
   rw[pow_succ',←mul_assoc,euler_zero hi,one_mul]]
 ring
theorem euler_eq(hi:0< i)(ha:a≤3):
  orderSum i a*(1-rune i 0)^(a+1)=(euler i a).val:=by
 rcases (show a=0∨a=1∨a=2∨a=3 by omega) with rfl|rfl|rfl|rfl
 · rw[pow_one,euler_zero hi,euler,Stamp.val_one]
 · exact euler_one hi
 · rw[euler,Stamp.val_add,Stamp.val_lone,Stamp.val_pow,Stamp.val_lone];exact euler_two hi
 simp only[euler,Stamp.val_add,Stamp.val_mul,Stamp.val_raw,Stamp.val_lone,Stamp.val_pow,
  Nat.cast_ofNat,Nat.cast_zero,sub_zero,rune_zero,mul_one]
 exact euler_three hi
end Aster71.Biv
end
end
/- AsterEulerMix71 -/
section
/-! Uniform normalization for all mixed moments through degree three. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable{a b c d e f g h i j l m n p q r s t u v w:ℕ}
def kernelM(d:ℕ):=
 (((Stamp.diff 1 0).pow (d+1)).mul ((Stamp.diff 2 0).pow (d+1))).mul
  (((Stamp.diff 3 0).pow (d+1)).mul (Stamp.diff 1 0))
def inverseM(d:ℕ):=
 (geo 1 0^(d+1)*geo 2 0^(d+1))*(geo 3 0^(d+1)*geo 1 0)
theorem inverseM_eq(d:ℕ):inverseM d*(kernelM d).val=1:=by
 have he (i:ℕ) (h:0< i):geo i 0^(d+1)*(1-rune i 0)^(d+1)=1:=by
  rw[←mul_pow,geo_inv (by omega),one_pow]
 simp only[inverseM,kernelM,Stamp.val_mul,Stamp.val_pow,Stamp.val_diff]
 rw[mul_mul_mul_comm,mul_mul_mul_comm (geo 1 0^_),mul_mul_mul_comm (geo 3 0^_),
  he 1 Dp,he 2 Dp,he 3 Dp,geo_inv Dp,mul_one,mul_one]
def chunk(i a d:ℕ):=(euler i a).mul ((Stamp.diff i 0).pow (d-a))
theorem chunk_eq(hi:0< i)(ha:a≤d)(hd:d≤3):
  (chunk i a d).val=orderSum i a*(1-rune i 0)^(d+1):=by
 rw[chunk,Stamp.val_mul,Stamp.val_pow,Stamp.val_diff,←euler_eq hi (ha.trans hd),
  mul_assoc,←pow_add,show a+1+(d-a)=d+1 by omega]
def mixNum(d a b c:ℕ):=
 ((chunk 1 a d).mul (chunk 2 b d)).mul (chunk 3 c d)
theorem mix_num(hd:d≤3)(ha:a≤d)(hb:b≤d)(hc:c≤d):
  (mixNum d a b c).val=mixed a b c*(kernelM d).val:=by
 rw[mixNum,Stamp.val_mul,Stamp.val_mul,chunk_eq Dp ha hd,chunk_eq Dp hb hd,
  chunk_eq Dp hc hd]
 change _=geo 1 0*orderSum 3 c*orderSum 2 b*orderSum 1 a*_
 simp only[kernelM,Stamp.val_mul,Stamp.val_pow,Stamp.val_diff]
 have hh:geo 1 0*(1-rune 1 0)=1:=geo_inv Dp
 calc
  _=(geo 1 0*(1-rune 1 0))*((orderSum 1 a*(1-rune 1 0)^(d+1))*
     (orderSum 2 b*(1-rune 2 0)^(d+1))*(orderSum 3 c*(1-rune 3 0)^(d+1))):=by
      rw[hh,one_mul]
  _=_:=by ring
end Aster71.Biv
end
end
/- AsterPowerBundle71 -/
section
/-! Integral multinomial expansions for the first three moments. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable{a b c d e f g h i j l m n p q r s t u v w:ℕ}
structure Moment(d:ℕ) where
 val:Series
 num:Stamp
 valid:num.val=val*(kernelM d).val
def Moment.add(x y:Moment d):Moment d:=
 ⟨x.val+y.val,x.num.add y.num,by rw[Stamp.val_add,x.valid,y.valid,add_mul]⟩
theorem pick_add_mom(x y:Moment d)(w:ℕ):
  pick w 0 (x.add y).val=pick w 0 x.val+pick w 0 y.val:=map_add _ _ _
def dot(d a b c n:ℕ)(h:d≤3∧a≤d∧b≤d∧c≤d):Moment d:=
 ⟨(n:Series)*mixed a b c,(Stamp.raw 0 0 n 0).mul (mixNum d a b c),by
  rw[Stamp.val_mul,Stamp.val_raw,mix_num h.1 h.2.1 h.2.2.1 h.2.2.2,
   Nat.cast_zero,sub_zero,rune_zero,mul_one,mul_assoc]⟩
theorem pick_dot(w d a b c n:ℕ)(h:d≤3∧a≤d∧b≤d∧c≤d):
  pick w 0 (dot d a b c n h).val =
   ∑x∈sheets w,(n:ℤ)*((x.1:ℤ)^a*(x.2.1:ℤ)^b*(x.2.2.1:ℤ)^c):=by
 have hh:=pick_int w 0 (n:ℤ) (mixed a b c)
 rw[Int.cast_natCast,pick_mixed,mul_sum] at hh
 exact hh
def moment:(d:ℕ)→Moment d
 | 0=>(dot 0 0 0 0 1 Dp)
 | 1=>(((dot 1 1 0 0 1 Dp).add
   (dot 1 0 1 0 1 Dp)).add
   (dot 1 0 0 1 1 Dp))
 | 2=>((((((dot 2 2 0 0 1 Dp).add
   (dot 2 1 1 0 2 Dp)).add
   (dot 2 1 0 1 2 Dp)).add
   (dot 2 0 2 0 1 Dp)).add
   (dot 2 0 1 1 2 Dp)).add
   (dot 2 0 0 2 1 Dp))
 | 3=>((((((((((dot 3 3 0 0 1 Dp).add
   (dot 3 2 1 0 3 Dp)).add
   (dot 3 2 0 1 3 Dp)).add
   (dot 3 1 2 0 3 Dp)).add
   (dot 3 1 1 1 6 Dp)).add
   (dot 3 1 0 2 3 Dp)).add
   (dot 3 0 3 0 1 Dp)).add
   (dot 3 0 2 1 3 Dp)).add
   (dot 3 0 1 2 3 Dp)).add
   (dot 3 0 0 3 1 Dp))
 | _=>⟨0,Stamp.zero,by rw[Stamp.val_zero,zero_mul]⟩
def prefixDegree(x:Cell):=x.1+x.2.1+x.2.2.1
theorem pick_moment(hd:d≤3)(w:ℕ):
  pick w 0 (moment d).val= ∑x∈sheets w,(prefixDegree x:ℤ)^d:=by
 rcases (show d=0∨d=1∨d=2∨d=3 by omega) with rfl|rfl|rfl|rfl
 all_goals
  simp only[moment,pick_add_mom,pick_dot,←sum_add_distrib]
  refine sum_congr rfl fun x _=> ?_
  simp only[prefixDegree,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  ring
end Aster71.Biv
end
end
/- AsterPowerTable71 -/
section
/-! The four width moments via constant-size residue calculations. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable{a b c d e f g h i j l m n p q r s t u v w:ℕ}
def powerTable:ℕ→ List (List Note)
 | 0=>[
   [(1,0),(19,0),(16,0)],
   [(2,0),(23,0),(11,0)],
   [(4,0),(25,0),(7,0)],
   [(7,0),(25,0),(4,0)],
   [(11,0),(23,0),(2,0)],
   [(16,0),(19,0),(1,0)]]
 | 1=>[
   [(0,0),(65,0),(245,0),(86,0)],
   [(1,0),(97,0),(244,0),(54,0)],
   [(4,0),(134,0),(227,0),(31,0)],
   [(10,0),(173,0),(197,0),(16,0)],
   [(21,0),(208,0),(160,0),(7,0)],
   [(38,0),(236,0),(119,0),(3,0)]]
 | 2=>[
   [(0,0),(231,0),(2408,0),(2993,0),(488,0)],
   [(1,0),(410,0),(2857,0),(2574,0),(278,0)],
   [(6,0),(672,0),(3203,0),(2096,0),(143,0)],
   [(20,0),(1019,0),(3410,0),(1605,0),(66,0)],
   [(53,0),(1443,0),(3442,0),(1157,0),(25,0)],
   [(116,0),(1922,0),(3299,0),(774,0),(9,0)]]
 | 3=>[
   [(0,0),(935,0),(21805,0),(63501,0),(35053,0),(2906,0)],
   [(1,0),(1919,0),(29469,0),(64505,0),(26812,0),(1494,0)],
   [(10,0),(3612,0),(37805,0),(62609,0),(19479,0),(685,0)],
   [(46,0),(6249,0),(46193,0),(58073,0),(13359,0),(280,0)],
   [(153,0),(10090,0),(53777,0),(51465,0),(8624,0),(91,0)],
   [(404,0),(15262,0),(59829,0),(43477,0),(5201,0),(27,0)]]
 | _=>[]
def rightM(d:ℕ):=ridge true 6 (powerTable d)
def passesM(d:ℕ):=
 (((rightM d).mul (kernelM d)).sub
  ((moment d).num.mul ((Stamp.diff 6 0).pow (d+3+1)))).sigil.good
theorem checkedM(hd:d≤3):passesM d=true∧(powerTable d).length≤6:=by
 rcases (show d=0∨d=1∨d=2∨d=3 by omega) with rfl|rfl|rfl|rfl<;>decide+kernel
theorem moment_formula(hd:d≤3):
  (rightM d).val*geo 6 0^(d+3+1)=(moment d).val:=by
 have he:=Stamp.eq (x:=(rightM d).mul (kernelM d))
  (y:=(moment d).num.mul ((Stamp.diff 6 0).pow (d+3+1))) (checkedM hd).1
 rw[Stamp.val_mul,Stamp.val_mul,(moment d).valid,Stamp.val_pow,Stamp.val_diff,
  mul_right_comm (moment d).val] at he
 have hh:=Frame.cancel_aux (inverseM_eq d) he
 rw[hh,mul_assoc,←mul_pow,mul_comm (1-rune 6 0),geo_inv Dp,one_pow,mul_one]
def unsigned(x:Note):=x.1-x.2
theorem unsigned_eq{x:Note}(h:tone x=(n:ℤ)):unsigned x=n:=by
 unfold unsigned
 unfold tone at h
 omega
def momentN(d w:ℕ):=unsigned (toneAt (d+3) (w/6) (powerTable d) (w%6))
theorem moment_eq(hd:d≤3)(w:ℕ):
  (∑x∈sheets w,prefixDegree x^d)=momentN d w:=by
 symm
 apply unsigned_eq
 have hg:=fetch_ridge true (by decide:0<6) (d+3) 0 w (checkedM hd).2
 rw[ite_eq_left rfl] at hg
 change pick w 0 ((rightM d).val*geo 6 0^(d+3+1))=_ at hg
 rw[moment_formula hd,pick_moment hd] at hg
 rw[←hg,Nat.cast_sum]
 simp only[Nat.cast_pow]
end Aster71.Biv
end
end
/- AsterRayMainNet71 -/
section
/-! Partial fraction certificate for the main series. -/
set_option maxHeartbeats 10000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable{a b c d e f g h i j l m n p q r s t u v w:ℕ}
def mainLane0:List Channel:=[
 ⟨0,2,6,3,[
  [(16,0),(304,0),(256,0)],
  [(32,0),(368,0),(176,0)],
  [(64,0),(400,0),(112,0)],
  [(112,0),(400,0),(64,0)],
  [(176,0),(368,0),(32,0)],
  [(256,0),(304,0),(16,0)]]⟩,
 ⟨0,1,6,4,[
  [(0,22),(0,656),(0,914),(8,0)],
  [(0,48),(0,850),(0,712),(26,0)],
  [(0,104),(0,998),(0,512),(30,0)],
  [(0,194),(0,1088),(0,326),(24,0)],
  [(0,326),(0,1096),(0,178),(16,0)],
  [(0,504),(0,1010),(0,80),(10,0)]]⟩,
 ⟨0,0,6,5,[
  [(6,0),(567,0),(2558,0),(1589,0),(104,0)],
  [(17,0),(855,0),(2698,0),(1205,0),(49,0)],
  [(46,0),(1198,0),(2699,0),(862,0),(19,0)],
  [(101,0),(1580,0),(2561,0),(576,0),(6,0)],
  [(199,0),(1959,0),(2308,0),(357,0),(1,0)],
  [(352,0),(2303,0),(1964,0),(205,0)]]⟩,
 ⟨3,1,3,4,[
  [(0,0),(0,20),(0,44),(0,8)],
  [(0,2),(0,34),(0,34),(0,2)],
  [(0,8),(0,44),(0,20)]]⟩,
 ⟨3,0,3,5,[
  [(0,0),(4,0),(0,37),(0,52),(0,5)],
  [(1,0),(0,1),(0,56),(0,33),(0,1)],
  [(3,0),(0,16),(0,61),(0,16)]]⟩,
 ⟨4,0,2,5,[
  [(0,0),(0,1),(0,4),(0,3)],
  [(0,0),(0,3),(0,4),(0,1)]]⟩]
def mainLane1:List Channel:=[
 ⟨0,2,6,3,[
  [(16,0),(304,0),(256,0)],
  [(32,0),(368,0),(176,0)],
  [(64,0),(400,0),(112,0)],
  [(112,0),(400,0),(64,0)],
  [(176,0),(368,0),(32,0)],
  [(256,0),(304,0),(16,0)]]⟩,
 ⟨0,1,6,4,[
  [(0,18),(0,584),(0,926),(0,56)],
  [(0,40),(0,766),(0,760),(0,18)],
  [(0,88),(0,914),(0,584),(2,0)],
  [(0,166),(0,1016),(0,410),(8,0)],
  [(0,282),(0,1048),(0,262),(8,0)],
  [(0,440),(0,998),(0,152),(6,0)]]⟩,
 ⟨0,0,6,5,[
  [(3,0),(451,0),(2441,0),(1787,0),(142,0)],
  [(10,0),(702,0),(2650,0),(1392,0),(70,0)],
  [(30,0),(1017,0),(2723,0),(1025,0),(29,0)],
  [(70,0),(1384,0),(2654,0),(706,0),(10,0)],
  [(145,0),(1769,0),(2455,0),(453,0),(2,0)],
  [(266,0),(2144,0),(2144,0),(270,0)]]⟩,
 ⟨3,1,3,4,[
  [(0,0),(0,8),(0,50),(0,14)],
  [(0,0),(0,22),(0,46),(0,4)],
  [(0,2),(0,38),(0,32)]]⟩,
 ⟨3,0,6,5,[
  [(0,0),(0,32),(0,744),(0,1616),(0,480),(0,8)],
  [(0,0),(0,67),(0,977),(0,1519),(0,315),(0,2)],
  [(0,0),(0,128),(0,1208),(0,1352),(0,192)],
  [(0,1),(0,225),(0,1403),(0,1147),(0,104)],
  [(0,4),(0,360),(0,1552),(0,912),(0,52)],
  [(0,12),(0,537),(0,1625),(0,683),(0,23)]]⟩,
 ⟨4,0,2,5,[
  [(0,0),(0,0),(0,2),(0,6)],
  [(0,0),(0,0),(0,6),(0,2)]]⟩]
def mainLane2:List Channel:=[
 ⟨0,2,6,3,[
  [(16,0),(304,0),(256,0)],
  [(32,0),(368,0),(176,0)],
  [(64,0),(400,0),(112,0)],
  [(112,0),(400,0),(64,0)],
  [(176,0),(368,0),(32,0)],
  [(256,0),(304,0),(16,0)]]⟩,
 ⟨0,1,6,4,[
  [(0,14),(0,512),(0,938),(0,120)],
  [(0,32),(0,682),(0,808),(0,62)],
  [(0,72),(0,830),(0,656),(0,26)],
  [(0,138),(0,944),(0,494),(0,8)],
  [(0,238),(0,1000),(0,346)],
  [(0,376),(0,986),(0,224),(2,0)]]⟩,
 ⟨0,0,6,5,[
  [(1,0),(352,0),(2303,0),(1972,0),(196,0)],
  [(5,0),(568,0),(2569,0),(1580,0),(102,0)],
  [(18,0),(853,0),(2708,0),(1199,0),(46,0)],
  [(46,0),(1199,0),(2708,0),(853,0),(18,0)],
  [(102,0),(1580,0),(2569,0),(568,0),(5,0)],
  [(196,0),(1972,0),(2303,0),(352,0),(1,0)]]⟩,
 ⟨3,1,3,4,[
  [(0,0),(0,2),(0,44),(0,26)],
  [(0,0),(0,10),(0,52),(0,10)],
  [(0,0),(0,26),(0,44),(0,2)]]⟩,
 ⟨3,0,3,5,[
  [(0,0),(0,1),(0,25),(0,52),(0,12)],
  [(0,0),(0,4),(0,41),(0,41),(0,4)],
  [(0,0),(0,12),(0,52),(0,25),(0,1)]]⟩,
 ⟨4,0,6,5,[
  [(0,0),(0,6),(0,336),(0,1107),(0,480),(0,15)],
  [(0,0),(0,15),(0,480),(0,1107),(0,336),(0,6)],
  [(0,0),(0,37),(0,635),(0,1050),(0,221),(0,1)],
  [(0,0),(0,72),(0,801),(0,936),(0,135)],
  [(0,0),(0,135),(0,936),(0,801),(0,72)],
  [(0,1),(0,221),(0,1050),(0,635),(0,37)]]⟩]
def mainLane3:List Channel:=[
 ⟨0,2,6,3,[
  [(16,0),(304,0),(256,0)],
  [(32,0),(368,0),(176,0)],
  [(64,0),(400,0),(112,0)],
  [(112,0),(400,0),(64,0)],
  [(176,0),(368,0),(32,0)],
  [(256,0),(304,0),(16,0)]]⟩,
 ⟨0,1,6,4,[
  [(0,10),(0,440),(0,950),(0,184)],
  [(0,24),(0,598),(0,856),(0,106)],
  [(0,56),(0,746),(0,728),(0,54)],
  [(0,110),(0,872),(0,578),(0,24)],
  [(0,194),(0,952),(0,430),(0,8)],
  [(0,312),(0,974),(0,296),(0,2)]]⟩,
 ⟨0,0,6,5,[
  [(0,0),(270,0),(2144,0),(2144,0),(266,0)],
  [(2,0),(453,0),(2455,0),(1769,0),(145,0)],
  [(10,0),(706,0),(2654,0),(1384,0),(70,0)],
  [(29,0),(1025,0),(2723,0),(1017,0),(30,0)],
  [(70,0),(1392,0),(2650,0),(702,0),(10,0)],
  [(142,0),(1787,0),(2441,0),(451,0),(3,0)]]⟩,
 ⟨3,1,3,4,[
  [(0,0),(0,0),(0,32),(0,38),(0,2)],
  [(0,0),(0,4),(0,46),(0,22)],
  [(0,0),(0,14),(0,50),(0,8)]]⟩,
 ⟨3,0,6,5,[
  [(0,0),(0,23),(0,683),(0,1625),(0,537),(0,12)],
  [(0,0),(0,52),(0,912),(0,1552),(0,360),(0,4)],
  [(0,0),(0,104),(0,1147),(0,1403),(0,225),(0,1)],
  [(0,0),(0,192),(0,1352),(0,1208),(0,128)],
  [(0,2),(0,315),(0,1519),(0,977),(0,67)],
  [(0,8),(0,480),(0,1616),(0,744),(0,32)]]⟩,
 ⟨4,0,2,5,[
  [(0,0),(0,0),(0,0),(0,2),(0,6)],
  [(0,0),(0,0),(0,0),(0,6),(0,2)]]⟩]
def mainNet:Network
 | 0=>mainLane0
 | 1=>mainLane1
 | 2=>mainLane2
 | 3=>mainLane3
 | _=>[]
theorem main_valid:mainGrid.valid mainNet dMain=true:=by decide+kernel
theorem main_passed:mainGrid.passes mainNet lotMain=true:=by decide+kernel
end Aster71.Biv
end
end
/- AsterRayTailNet71 -/
section
/-! Partial fraction certificate for the tail series. -/
set_option maxHeartbeats 10000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable{a b c d e f g h i j l m n p q r s t u v w:ℕ}
def tailLane0:List Channel:=[
 ⟨0,0,4,5,[
  [(0,0),(11,0),(75,0),(41,0),(1,0)],
  [(0,0),(24,0),(80,0),(24,0)],
  [(1,0),(41,0),(75,0),(11,0)],
  [(4,0),(60,0),(60,0),(4,0)]]⟩,
 ⟨3,0,10,5,[
  [(0,0),(0,549),(0,10804),(0,21894),(0,6604),(0,149)],
  [(0,0),(0,853),(0,12663),(0,21193),(0,5213),(0,78)],
  [(0,0),(0,1277),(0,14532),(0,20142),(0,4012),(0,37)],
  [(0,2),(0,1842),(0,16347),(0,18787),(0,3007),(0,15)],
  [(0,8),(0,2573),(0,18028),(0,17198),(0,2188),(0,5)],
  [(0,23),(0,3484),(0,19509),(0,15439),(0,1544),(0,1)],
  [(0,53),(0,4588),(0,20718),(0,13588),(0,1053)],
  [(0,107),(0,5887),(0,21597),(0,11717),(0,692)],
  [(0,197),(0,7372),(0,22102),(0,9892),(0,437)],
  [(0,338),(0,9023),(0,22203),(0,8173),(0,263)]]⟩,
 ⟨4,0,20,5,[
  [(0,0),(6934,0),(165864,0),(396404,0),(145864,0),(4934,0)],
  [(0,0),(8797,0),(181537,0),(394307,0),(131587,0),(3772,0)],
  [(0,0),(11039,0),(197644,0),(390434,0),(118044,0),(2839,0)],
  [(1,0),(13711,0),(214061,0),(384841,0),(105286,0),(2100,0)],
  [(3,0),(16871,0),(230646,0),(377606,0),(93351,0),(1523,0)],
  [(9,0),(20569,0),(247259,0),(368819,0),(82264,0),(1080,0)],
  [(21,0),(24862,0),(263742,0),(358592,0),(72037,0),(746,0)],
  [(44,0),(29799,0),(279939,0),(347049,0),(62669,0),(500,0)],
  [(83,0),(35431,0),(295686,0),(334326,0),(54151,0),(323,0)],
  [(146,0),(41801,0),(310821,0),(320571,0),(46461,0),(200,0)],
  [(242,0),(48949,0),(325184,0),(305934,0),(39574,0),(117,0)],
  [(383,0),(56907,0),(338617,0),(290577,0),(33452,0),(64,0)],
  [(582,0),(65704,0),(350964,0),(274664,0),(28054,0),(32,0)],
  [(857,0),(75351,0),(362091,0),(258351,0),(23336,0),(14,0)],
  [(1226,0),(85861,0),(371856,0),(241806,0),(19246,0),(5,0)],
  [(1713,0),(97224,0),(380149,0),(225179,0),(15734,0),(1,0)],
  [(2342,0),(109432,0),(386852,0),(208632,0),(12742,0)],
  [(3144,0),(122449,0),(391889,0),(192299,0),(10219,0)],
  [(4151,0),(136236,0),(395186,0),(176316,0),(8111,0)],
  [(5401,0),(150731,0),(396701,0),(160801,0),(6366,0)]]⟩,
 ⟨8,0,20,5,[
  [(0,0),(0,3772),(0,131587),(0,394307),(0,181537),(0,8797)],
  [(0,0),(0,4934),(0,145864),(0,396404),(0,165864),(0,6934)],
  [(0,0),(0,6366),(0,160801),(0,396701),(0,150731),(0,5401)],
  [(0,0),(0,8111),(0,176316),(0,395186),(0,136236),(0,4151)],
  [(0,0),(0,10219),(0,192299),(0,391889),(0,122449),(0,3144)],
  [(0,0),(0,12742),(0,208632),(0,386852),(0,109432),(0,2342)],
  [(0,1),(0,15734),(0,225179),(0,380149),(0,97224),(0,1713)],
  [(0,5),(0,19246),(0,241806),(0,371856),(0,85861),(0,1226)],
  [(0,14),(0,23336),(0,258351),(0,362091),(0,75351),(0,857)],
  [(0,32),(0,28054),(0,274664),(0,350964),(0,65704),(0,582)],
  [(0,64),(0,33452),(0,290577),(0,338617),(0,56907),(0,383)],
  [(0,117),(0,39574),(0,305934),(0,325184),(0,48949),(0,242)],
  [(0,200),(0,46461),(0,320571),(0,310821),(0,41801),(0,146)],
  [(0,323),(0,54151),(0,334326),(0,295686),(0,35431),(0,83)],
  [(0,500),(0,62669),(0,347049),(0,279939),(0,29799),(0,44)],
  [(0,746),(0,72037),(0,358592),(0,263742),(0,24862),(0,21)],
  [(0,1080),(0,82264),(0,368819),(0,247259),(0,20569),(0,9)],
  [(0,1523),(0,93351),(0,377606),(0,230646),(0,16871),(0,3)],
  [(0,2100),(0,105286),(0,384841),(0,214061),(0,13711),(0,1)],
  [(0,2839),(0,118044),(0,390434),(0,197644),(0,11039)]]⟩,
 ⟨9,0,10,5,[
  [(0,0),(78,0),(5213,0),(21193,0),(12663,0),(853,0)],
  [(0,0),(149,0),(6604,0),(21894,0),(10804,0),(549,0)],
  [(0,0),(263,0),(8173,0),(22203,0),(9023,0),(338,0)],
  [(0,0),(437,0),(9892,0),(22102,0),(7372,0),(197,0)],
  [(0,0),(692,0),(11717,0),(21597,0),(5887,0),(107,0)],
  [(0,0),(1053,0),(13588,0),(20718,0),(4588,0),(53,0)],
  [(1,0),(1544,0),(15439,0),(19509,0),(3484,0),(23,0)],
  [(5,0),(2188,0),(17198,0),(18028,0),(2573,0),(8,0)],
  [(15,0),(3007,0),(18787,0),(16347,0),(1842,0),(2,0)],
  [(37,0),(4012,0),(20142,0),(14532,0),(1277,0)]]⟩,
 ⟨12,0,4,5,[
  [(0,0),(0,0),(0,0),(0,24),(0,80),(0,24)],
  [(0,0),(0,0),(0,1),(0,41),(0,75),(0,11)],
  [(0,0),(0,0),(0,4),(0,60),(0,60),(0,4)],
  [(0,0),(0,0),(0,11),(0,75),(0,41),(0,1)]]⟩]
def tailLane1:List Channel:=[
 ⟨0,0,4,5,[
  [(0,0),(11,0),(75,0),(41,0),(1,0)],
  [(0,0),(24,0),(80,0),(24,0)],
  [(1,0),(41,0),(75,0),(11,0)],
  [(4,0),(60,0),(60,0),(4,0)]]⟩,
 ⟨3,0,10,5,[
  [(0,0),(0,437),(0,9892),(0,22102),(0,7372),(0,197)],
  [(0,0),(0,692),(0,11717),(0,21597),(0,5887),(0,107)],
  [(0,0),(0,1053),(0,13588),(0,20718),(0,4588),(0,53)],
  [(0,1),(0,1544),(0,15439),(0,19509),(0,3484),(0,23)],
  [(0,5),(0,2188),(0,17198),(0,18028),(0,2573),(0,8)],
  [(0,15),(0,3007),(0,18787),(0,16347),(0,1842),(0,2)],
  [(0,37),(0,4012),(0,20142),(0,14532),(0,1277)],
  [(0,78),(0,5213),(0,21193),(0,12663),(0,853)],
  [(0,149),(0,6604),(0,21894),(0,10804),(0,549)],
  [(0,263),(0,8173),(0,22203),(0,9023),(0,338)]]⟩,
 ⟨4,0,20,5,[
  [(0,0),(5867,0),(155732,0),(396802,0),(155732,0),(5867,0)],
  [(0,0),(7504,0),(171059,0),(395899,0),(141009,0),(4529,0)],
  [(0,0),(9486,0),(186896,0),(393196,0),(126976,0),(3446,0)],
  [(0,0),(11866,0),(203121,0),(388741,0),(113691,0),(2581,0)],
  [(1,0),(14694,0),(219614,0),(382584,0),(101209,0),(1898,0)],
  [(4,0),(18027,0),(236227,0),(374817,0),(89557,0),(1368,0)],
  [(11,0),(21919,0),(252814,0),(365534,0),(78759,0),(963,0)],
  [(26,0),(26421,0),(269221,0),(354851,0),(68821,0),(660,0)],
  [(53,0),(31586,0),(285286,0),(342896,0),(59741,0),(438,0)],
  [(99,0),(37459,0),(300849,0),(329809,0),(51504,0),(280,0)],
  [(171,0),(44087,0),(315742,0),(315742,0),(44087,0),(171,0)],
  [(280,0),(51504,0),(329809,0),(300849,0),(37459,0),(99,0)],
  [(438,0),(59741,0),(342896,0),(285286,0),(31586,0),(53,0)],
  [(660,0),(68821,0),(354851,0),(269221,0),(26421,0),(26,0)],
  [(963,0),(78759,0),(365534,0),(252814,0),(21919,0),(11,0)],
  [(1368,0),(89557,0),(374817,0),(236227,0),(18027,0),(4,0)],
  [(1898,0),(101209,0),(382584,0),(219614,0),(14694,0),(1,0)],
  [(2581,0),(113691,0),(388741,0),(203121,0),(11866,0)],
  [(3446,0),(126976,0),(393196,0),(186896,0),(9486,0)],
  [(4529,0),(141009,0),(395899,0),(171059,0),(7504,0)]]⟩,
 ⟨8,0,20,5,[
  [(0,0),(0,2581),(0,113691),(0,388741),(0,203121),(0,11866)],
  [(0,0),(0,3446),(0,126976),(0,393196),(0,186896),(0,9486)],
  [(0,0),(0,4529),(0,141009),(0,395899),(0,171059),(0,7504)],
  [(0,0),(0,5867),(0,155732),(0,396802),(0,155732),(0,5867)],
  [(0,0),(0,7504),(0,171059),(0,395899),(0,141009),(0,4529)],
  [(0,0),(0,9486),(0,186896),(0,393196),(0,126976),(0,3446)],
  [(0,0),(0,11866),(0,203121),(0,388741),(0,113691),(0,2581)],
  [(0,1),(0,14694),(0,219614),(0,382584),(0,101209),(0,1898)],
  [(0,4),(0,18027),(0,236227),(0,374817),(0,89557),(0,1368)],
  [(0,11),(0,21919),(0,252814),(0,365534),(0,78759),(0,963)],
  [(0,26),(0,26421),(0,269221),(0,354851),(0,68821),(0,660)],
  [(0,53),(0,31586),(0,285286),(0,342896),(0,59741),(0,438)],
  [(0,99),(0,37459),(0,300849),(0,329809),(0,51504),(0,280)],
  [(0,171),(0,44087),(0,315742),(0,315742),(0,44087),(0,171)],
  [(0,280),(0,51504),(0,329809),(0,300849),(0,37459),(0,99)],
  [(0,438),(0,59741),(0,342896),(0,285286),(0,31586),(0,53)],
  [(0,660),(0,68821),(0,354851),(0,269221),(0,26421),(0,26)],
  [(0,963),(0,78759),(0,365534),(0,252814),(0,21919),(0,11)],
  [(0,1368),(0,89557),(0,374817),(0,236227),(0,18027),(0,4)],
  [(0,1898),(0,101209),(0,382584),(0,219614),(0,14694),(0,1)]]⟩,
 ⟨9,0,10,5,[
  [(0,0),(23,0),(3484,0),(19509,0),(15439,0),(1544,0),(1,0)],
  [(0,0),(53,0),(4588,0),(20718,0),(13588,0),(1053,0)],
  [(0,0),(107,0),(5887,0),(21597,0),(11717,0),(692,0)],
  [(0,0),(197,0),(7372,0),(22102,0),(9892,0),(437,0)],
  [(0,0),(338,0),(9023,0),(22203,0),(8173,0),(263,0)],
  [(0,0),(549,0),(10804,0),(21894,0),(6604,0),(149,0)],
  [(0,0),(853,0),(12663,0),(21193,0),(5213,0),(78,0)],
  [(0,0),(1277,0),(14532,0),(20142,0),(4012,0),(37,0)],
  [(2,0),(1842,0),(16347,0),(18787,0),(3007,0),(15,0)],
  [(8,0),(2573,0),(18028,0),(17198,0),(2188,0),(5,0)]]⟩,
 ⟨12,0,4,5,[
  [(0,0),(0,0),(0,0),(0,4),(0,60),(0,60),(0,4)],
  [(0,0),(0,0),(0,0),(0,11),(0,75),(0,41),(0,1)],
  [(0,0),(0,0),(0,0),(0,24),(0,80),(0,24)],
  [(0,0),(0,0),(0,1),(0,41),(0,75),(0,11)]]⟩]
def tailLane2:List Channel:=[
 ⟨0,0,4,5,[
  [(0,0),(11,0),(75,0),(41,0),(1,0)],
  [(0,0),(24,0),(80,0),(24,0)],
  [(1,0),(41,0),(75,0),(11,0)],
  [(4,0),(60,0),(60,0),(4,0)]]⟩,
 ⟨3,0,10,5,[
  [(0,0),(0,338),(0,9023),(0,22203),(0,8173),(0,263)],
  [(0,0),(0,549),(0,10804),(0,21894),(0,6604),(0,149)],
  [(0,0),(0,853),(0,12663),(0,21193),(0,5213),(0,78)],
  [(0,0),(0,1277),(0,14532),(0,20142),(0,4012),(0,37)],
  [(0,2),(0,1842),(0,16347),(0,18787),(0,3007),(0,15)],
  [(0,8),(0,2573),(0,18028),(0,17198),(0,2188),(0,5)],
  [(0,23),(0,3484),(0,19509),(0,15439),(0,1544),(0,1)],
  [(0,53),(0,4588),(0,20718),(0,13588),(0,1053)],
  [(0,107),(0,5887),(0,21597),(0,11717),(0,692)],
  [(0,197),(0,7372),(0,22102),(0,9892),(0,437)]]⟩,
 ⟨4,0,20,5,[
  [(0,0),(4934,0),(145864,0),(396404,0),(165864,0),(6934,0)],
  [(0,0),(6366,0),(160801,0),(396701,0),(150731,0),(5401,0)],
  [(0,0),(8111,0),(176316,0),(395186,0),(136236,0),(4151,0)],
  [(0,0),(10219,0),(192299,0),(391889,0),(122449,0),(3144,0)],
  [(0,0),(12742,0),(208632,0),(386852,0),(109432,0),(2342,0)],
  [(1,0),(15734,0),(225179,0),(380149,0),(97224,0),(1713,0)],
  [(5,0),(19246,0),(241806,0),(371856,0),(85861,0),(1226,0)],
  [(14,0),(23336,0),(258351,0),(362091,0),(75351,0),(857,0)],
  [(32,0),(28054,0),(274664,0),(350964,0),(65704,0),(582,0)],
  [(64,0),(33452,0),(290577,0),(338617,0),(56907,0),(383,0)],
  [(117,0),(39574,0),(305934,0),(325184,0),(48949,0),(242,0)],
  [(200,0),(46461,0),(320571,0),(310821,0),(41801,0),(146,0)],
  [(323,0),(54151,0),(334326,0),(295686,0),(35431,0),(83,0)],
  [(500,0),(62669,0),(347049,0),(279939,0),(29799,0),(44,0)],
  [(746,0),(72037,0),(358592,0),(263742,0),(24862,0),(21,0)],
  [(1080,0),(82264,0),(368819,0),(247259,0),(20569,0),(9,0)],
  [(1523,0),(93351,0),(377606,0),(230646,0),(16871,0),(3,0)],
  [(2100,0),(105286,0),(384841,0),(214061,0),(13711,0),(1,0)],
  [(2839,0),(118044,0),(390434,0),(197644,0),(11039,0)],
  [(3772,0),(131587,0),(394307,0),(181537,0),(8797,0)]]⟩,
 ⟨8,0,20,5,[
  [(0,0),(0,1713),(0,97224),(0,380149),(0,225179),(0,15734),(0,1)],
  [(0,0),(0,2342),(0,109432),(0,386852),(0,208632),(0,12742)],
  [(0,0),(0,3144),(0,122449),(0,391889),(0,192299),(0,10219)],
  [(0,0),(0,4151),(0,136236),(0,395186),(0,176316),(0,8111)],
  [(0,0),(0,5401),(0,150731),(0,396701),(0,160801),(0,6366)],
  [(0,0),(0,6934),(0,165864),(0,396404),(0,145864),(0,4934)],
  [(0,0),(0,8797),(0,181537),(0,394307),(0,131587),(0,3772)],
  [(0,0),(0,11039),(0,197644),(0,390434),(0,118044),(0,2839)],
  [(0,1),(0,13711),(0,214061),(0,384841),(0,105286),(0,2100)],
  [(0,3),(0,16871),(0,230646),(0,377606),(0,93351),(0,1523)],
  [(0,9),(0,20569),(0,247259),(0,368819),(0,82264),(0,1080)],
  [(0,21),(0,24862),(0,263742),(0,358592),(0,72037),(0,746)],
  [(0,44),(0,29799),(0,279939),(0,347049),(0,62669),(0,500)],
  [(0,83),(0,35431),(0,295686),(0,334326),(0,54151),(0,323)],
  [(0,146),(0,41801),(0,310821),(0,320571),(0,46461),(0,200)],
  [(0,242),(0,48949),(0,325184),(0,305934),(0,39574),(0,117)],
  [(0,383),(0,56907),(0,338617),(0,290577),(0,33452),(0,64)],
  [(0,582),(0,65704),(0,350964),(0,274664),(0,28054),(0,32)],
  [(0,857),(0,75351),(0,362091),(0,258351),(0,23336),(0,14)],
  [(0,1226),(0,85861),(0,371856),(0,241806),(0,19246),(0,5)]]⟩,
 ⟨9,0,10,5,[
  [(0,0),(5,0),(2188,0),(17198,0),(18028,0),(2573,0),(8,0)],
  [(0,0),(15,0),(3007,0),(18787,0),(16347,0),(1842,0),(2,0)],
  [(0,0),(37,0),(4012,0),(20142,0),(14532,0),(1277,0)],
  [(0,0),(78,0),(5213,0),(21193,0),(12663,0),(853,0)],
  [(0,0),(149,0),(6604,0),(21894,0),(10804,0),(549,0)],
  [(0,0),(263,0),(8173,0),(22203,0),(9023,0),(338,0)],
  [(0,0),(437,0),(9892,0),(22102,0),(7372,0),(197,0)],
  [(0,0),(692,0),(11717,0),(21597,0),(5887,0),(107,0)],
  [(0,0),(1053,0),(13588,0),(20718,0),(4588,0),(53,0)],
  [(1,0),(1544,0),(15439,0),(19509,0),(3484,0),(23,0)]]⟩,
 ⟨12,0,4,5,[
  [(0,0),(0,0),(0,0),(0,0),(0,24),(0,80),(0,24)],
  [(0,0),(0,0),(0,0),(0,1),(0,41),(0,75),(0,11)],
  [(0,0),(0,0),(0,0),(0,4),(0,60),(0,60),(0,4)],
  [(0,0),(0,0),(0,0),(0,11),(0,75),(0,41),(0,1)]]⟩]
def tailLane3:List Channel:=[
 ⟨0,0,4,5,[
  [(0,0),(11,0),(75,0),(41,0),(1,0)],
  [(0,0),(24,0),(80,0),(24,0)],
  [(1,0),(41,0),(75,0),(11,0)],
  [(4,0),(60,0),(60,0),(4,0)]]⟩,
 ⟨3,0,10,5,[
  [(0,0),(0,263),(0,8173),(0,22203),(0,9023),(0,338)],
  [(0,0),(0,437),(0,9892),(0,22102),(0,7372),(0,197)],
  [(0,0),(0,692),(0,11717),(0,21597),(0,5887),(0,107)],
  [(0,0),(0,1053),(0,13588),(0,20718),(0,4588),(0,53)],
  [(0,1),(0,1544),(0,15439),(0,19509),(0,3484),(0,23)],
  [(0,5),(0,2188),(0,17198),(0,18028),(0,2573),(0,8)],
  [(0,15),(0,3007),(0,18787),(0,16347),(0,1842),(0,2)],
  [(0,37),(0,4012),(0,20142),(0,14532),(0,1277)],
  [(0,78),(0,5213),(0,21193),(0,12663),(0,853)],
  [(0,149),(0,6604),(0,21894),(0,10804),(0,549)]]⟩,
 ⟨4,0,20,5,[
  [(0,0),(4151,0),(136236,0),(395186,0),(176316,0),(8111,0)],
  [(0,0),(5401,0),(150731,0),(396701,0),(160801,0),(6366,0)],
  [(0,0),(6934,0),(165864,0),(396404,0),(145864,0),(4934,0)],
  [(0,0),(8797,0),(181537,0),(394307,0),(131587,0),(3772,0)],
  [(0,0),(11039,0),(197644,0),(390434,0),(118044,0),(2839,0)],
  [(1,0),(13711,0),(214061,0),(384841,0),(105286,0),(2100,0)],
  [(3,0),(16871,0),(230646,0),(377606,0),(93351,0),(1523,0)],
  [(9,0),(20569,0),(247259,0),(368819,0),(82264,0),(1080,0)],
  [(21,0),(24862,0),(263742,0),(358592,0),(72037,0),(746,0)],
  [(44,0),(29799,0),(279939,0),(347049,0),(62669,0),(500,0)],
  [(83,0),(35431,0),(295686,0),(334326,0),(54151,0),(323,0)],
  [(146,0),(41801,0),(310821,0),(320571,0),(46461,0),(200,0)],
  [(242,0),(48949,0),(325184,0),(305934,0),(39574,0),(117,0)],
  [(383,0),(56907,0),(338617,0),(290577,0),(33452,0),(64,0)],
  [(582,0),(65704,0),(350964,0),(274664,0),(28054,0),(32,0)],
  [(857,0),(75351,0),(362091,0),(258351,0),(23336,0),(14,0)],
  [(1226,0),(85861,0),(371856,0),(241806,0),(19246,0),(5,0)],
  [(1713,0),(97224,0),(380149,0),(225179,0),(15734,0),(1,0)],
  [(2342,0),(109432,0),(386852,0),(208632,0),(12742,0)],
  [(3144,0),(122449,0),(391889,0),(192299,0),(10219,0)]]⟩,
 ⟨8,0,20,5,[
  [(0,0),(0,1080),(0,82264),(0,368819),(0,247259),(0,20569),(0,9)],
  [(0,0),(0,1523),(0,93351),(0,377606),(0,230646),(0,16871),(0,3)],
  [(0,0),(0,2100),(0,105286),(0,384841),(0,214061),(0,13711),(0,1)],
  [(0,0),(0,2839),(0,118044),(0,390434),(0,197644),(0,11039)],
  [(0,0),(0,3772),(0,131587),(0,394307),(0,181537),(0,8797)],
  [(0,0),(0,4934),(0,145864),(0,396404),(0,165864),(0,6934)],
  [(0,0),(0,6366),(0,160801),(0,396701),(0,150731),(0,5401)],
  [(0,0),(0,8111),(0,176316),(0,395186),(0,136236),(0,4151)],
  [(0,0),(0,10219),(0,192299),(0,391889),(0,122449),(0,3144)],
  [(0,0),(0,12742),(0,208632),(0,386852),(0,109432),(0,2342)],
  [(0,1),(0,15734),(0,225179),(0,380149),(0,97224),(0,1713)],
  [(0,5),(0,19246),(0,241806),(0,371856),(0,85861),(0,1226)],
  [(0,14),(0,23336),(0,258351),(0,362091),(0,75351),(0,857)],
  [(0,32),(0,28054),(0,274664),(0,350964),(0,65704),(0,582)],
  [(0,64),(0,33452),(0,290577),(0,338617),(0,56907),(0,383)],
  [(0,117),(0,39574),(0,305934),(0,325184),(0,48949),(0,242)],
  [(0,200),(0,46461),(0,320571),(0,310821),(0,41801),(0,146)],
  [(0,323),(0,54151),(0,334326),(0,295686),(0,35431),(0,83)],
  [(0,500),(0,62669),(0,347049),(0,279939),(0,29799),(0,44)],
  [(0,746),(0,72037),(0,358592),(0,263742),(0,24862),(0,21)]]⟩,
 ⟨9,0,10,5,[
  [(0,0),(0,0),(1277,0),(14532,0),(20142,0),(4012,0),(37,0)],
  [(0,0),(2,0),(1842,0),(16347,0),(18787,0),(3007,0),(15,0)],
  [(0,0),(8,0),(2573,0),(18028,0),(17198,0),(2188,0),(5,0)],
  [(0,0),(23,0),(3484,0),(19509,0),(15439,0),(1544,0),(1,0)],
  [(0,0),(53,0),(4588,0),(20718,0),(13588,0),(1053,0)],
  [(0,0),(107,0),(5887,0),(21597,0),(11717,0),(692,0)],
  [(0,0),(197,0),(7372,0),(22102,0),(9892,0),(437,0)],
  [(0,0),(338,0),(9023,0),(22203,0),(8173,0),(263,0)],
  [(0,0),(549,0),(10804,0),(21894,0),(6604,0),(149,0)],
  [(0,0),(853,0),(12663,0),(21193,0),(5213,0),(78,0)]]⟩,
 ⟨12,0,4,5,[
  [(0,0),(0,0),(0,0),(0,0),(0,4),(0,60),(0,60),(0,4)],
  [(0,0),(0,0),(0,0),(0,0),(0,11),(0,75),(0,41),(0,1)],
  [(0,0),(0,0),(0,0),(0,0),(0,24),(0,80),(0,24)],
  [(0,0),(0,0),(0,0),(0,1),(0,41),(0,75),(0,11)]]⟩]
def tailLane4:List Channel:=[
 ⟨0,0,4,5,[
  [(0,0),(11,0),(75,0),(41,0),(1,0)],
  [(0,0),(24,0),(80,0),(24,0)],
  [(1,0),(41,0),(75,0),(11,0)],
  [(4,0),(60,0),(60,0),(4,0)]]⟩,
 ⟨3,0,10,5,[
  [(0,0),(0,197),(0,7372),(0,22102),(0,9892),(0,437)],
  [(0,0),(0,338),(0,9023),(0,22203),(0,8173),(0,263)],
  [(0,0),(0,549),(0,10804),(0,21894),(0,6604),(0,149)],
  [(0,0),(0,853),(0,12663),(0,21193),(0,5213),(0,78)],
  [(0,0),(0,1277),(0,14532),(0,20142),(0,4012),(0,37)],
  [(0,2),(0,1842),(0,16347),(0,18787),(0,3007),(0,15)],
  [(0,8),(0,2573),(0,18028),(0,17198),(0,2188),(0,5)],
  [(0,23),(0,3484),(0,19509),(0,15439),(0,1544),(0,1)],
  [(0,53),(0,4588),(0,20718),(0,13588),(0,1053)],
  [(0,107),(0,5887),(0,21597),(0,11717),(0,692)]]⟩,
 ⟨4,0,20,5,[
  [(0,0),(3446,0),(126976,0),(393196,0),(186896,0),(9486,0)],
  [(0,0),(4529,0),(141009,0),(395899,0),(171059,0),(7504,0)],
  [(0,0),(5867,0),(155732,0),(396802,0),(155732,0),(5867,0)],
  [(0,0),(7504,0),(171059,0),(395899,0),(141009,0),(4529,0)],
  [(0,0),(9486,0),(186896,0),(393196,0),(126976,0),(3446,0)],
  [(0,0),(11866,0),(203121,0),(388741,0),(113691,0),(2581,0)],
  [(1,0),(14694,0),(219614,0),(382584,0),(101209,0),(1898,0)],
  [(4,0),(18027,0),(236227,0),(374817,0),(89557,0),(1368,0)],
  [(11,0),(21919,0),(252814,0),(365534,0),(78759,0),(963,0)],
  [(26,0),(26421,0),(269221,0),(354851,0),(68821,0),(660,0)],
  [(53,0),(31586,0),(285286,0),(342896,0),(59741,0),(438,0)],
  [(99,0),(37459,0),(300849,0),(329809,0),(51504,0),(280,0)],
  [(171,0),(44087,0),(315742,0),(315742,0),(44087,0),(171,0)],
  [(280,0),(51504,0),(329809,0),(300849,0),(37459,0),(99,0)],
  [(438,0),(59741,0),(342896,0),(285286,0),(31586,0),(53,0)],
  [(660,0),(68821,0),(354851,0),(269221,0),(26421,0),(26,0)],
  [(963,0),(78759,0),(365534,0),(252814,0),(21919,0),(11,0)],
  [(1368,0),(89557,0),(374817,0),(236227,0),(18027,0),(4,0)],
  [(1898,0),(101209,0),(382584,0),(219614,0),(14694,0),(1,0)],
  [(2581,0),(113691,0),(388741,0),(203121,0),(11866,0)]]⟩,
 ⟨8,0,20,5,[
  [(0,0),(0,660),(0,68821),(0,354851),(0,269221),(0,26421),(0,26)],
  [(0,0),(0,963),(0,78759),(0,365534),(0,252814),(0,21919),(0,11)],
  [(0,0),(0,1368),(0,89557),(0,374817),(0,236227),(0,18027),(0,4)],
  [(0,0),(0,1898),(0,101209),(0,382584),(0,219614),(0,14694),(0,1)],
  [(0,0),(0,2581),(0,113691),(0,388741),(0,203121),(0,11866)],
  [(0,0),(0,3446),(0,126976),(0,393196),(0,186896),(0,9486)],
  [(0,0),(0,4529),(0,141009),(0,395899),(0,171059),(0,7504)],
  [(0,0),(0,5867),(0,155732),(0,396802),(0,155732),(0,5867)],
  [(0,0),(0,7504),(0,171059),(0,395899),(0,141009),(0,4529)],
  [(0,0),(0,9486),(0,186896),(0,393196),(0,126976),(0,3446)],
  [(0,0),(0,11866),(0,203121),(0,388741),(0,113691),(0,2581)],
  [(0,1),(0,14694),(0,219614),(0,382584),(0,101209),(0,1898)],
  [(0,4),(0,18027),(0,236227),(0,374817),(0,89557),(0,1368)],
  [(0,11),(0,21919),(0,252814),(0,365534),(0,78759),(0,963)],
  [(0,26),(0,26421),(0,269221),(0,354851),(0,68821),(0,660)],
  [(0,53),(0,31586),(0,285286),(0,342896),(0,59741),(0,438)],
  [(0,99),(0,37459),(0,300849),(0,329809),(0,51504),(0,280)],
  [(0,171),(0,44087),(0,315742),(0,315742),(0,44087),(0,171)],
  [(0,280),(0,51504),(0,329809),(0,300849),(0,37459),(0,99)],
  [(0,438),(0,59741),(0,342896),(0,285286),(0,31586),(0,53)]]⟩,
 ⟨9,0,10,5,[
  [(0,0),(0,0),(692,0),(11717,0),(21597,0),(5887,0),(107,0)],
  [(0,0),(0,0),(1053,0),(13588,0),(20718,0),(4588,0),(53,0)],
  [(0,0),(1,0),(1544,0),(15439,0),(19509,0),(3484,0),(23,0)],
  [(0,0),(5,0),(2188,0),(17198,0),(18028,0),(2573,0),(8,0)],
  [(0,0),(15,0),(3007,0),(18787,0),(16347,0),(1842,0),(2,0)],
  [(0,0),(37,0),(4012,0),(20142,0),(14532,0),(1277,0)],
  [(0,0),(78,0),(5213,0),(21193,0),(12663,0),(853,0)],
  [(0,0),(149,0),(6604,0),(21894,0),(10804,0),(549,0)],
  [(0,0),(263,0),(8173,0),(22203,0),(9023,0),(338,0)],
  [(0,0),(437,0),(9892,0),(22102,0),(7372,0),(197,0)]]⟩,
 ⟨12,0,4,5,[
  [(0,0),(0,0),(0,0),(0,0),(0,0),(0,24),(0,80),(0,24)],
  [(0,0),(0,0),(0,0),(0,0),(0,1),(0,41),(0,75),(0,11)],
  [(0,0),(0,0),(0,0),(0,0),(0,4),(0,60),(0,60),(0,4)],
  [(0,0),(0,0),(0,0),(0,0),(0,11),(0,75),(0,41),(0,1)]]⟩]
def tailLane5:List Channel:=[
 ⟨0,0,4,5,[
  [(0,0),(11,0),(75,0),(41,0),(1,0)],
  [(0,0),(24,0),(80,0),(24,0)],
  [(1,0),(41,0),(75,0),(11,0)],
  [(4,0),(60,0),(60,0),(4,0)]]⟩,
 ⟨3,0,10,5,[
  [(0,0),(0,149),(0,6604),(0,21894),(0,10804),(0,549)],
  [(0,0),(0,263),(0,8173),(0,22203),(0,9023),(0,338)],
  [(0,0),(0,437),(0,9892),(0,22102),(0,7372),(0,197)],
  [(0,0),(0,692),(0,11717),(0,21597),(0,5887),(0,107)],
  [(0,0),(0,1053),(0,13588),(0,20718),(0,4588),(0,53)],
  [(0,1),(0,1544),(0,15439),(0,19509),(0,3484),(0,23)],
  [(0,5),(0,2188),(0,17198),(0,18028),(0,2573),(0,8)],
  [(0,15),(0,3007),(0,18787),(0,16347),(0,1842),(0,2)],
  [(0,37),(0,4012),(0,20142),(0,14532),(0,1277)],
  [(0,78),(0,5213),(0,21193),(0,12663),(0,853)]]⟩,
 ⟨4,0,20,5,[
  [(0,0),(2839,0),(118044,0),(390434,0),(197644,0),(11039,0)],
  [(0,0),(3772,0),(131587,0),(394307,0),(181537,0),(8797,0)],
  [(0,0),(4934,0),(145864,0),(396404,0),(165864,0),(6934,0)],
  [(0,0),(6366,0),(160801,0),(396701,0),(150731,0),(5401,0)],
  [(0,0),(8111,0),(176316,0),(395186,0),(136236,0),(4151,0)],
  [(0,0),(10219,0),(192299,0),(391889,0),(122449,0),(3144,0)],
  [(0,0),(12742,0),(208632,0),(386852,0),(109432,0),(2342,0)],
  [(1,0),(15734,0),(225179,0),(380149,0),(97224,0),(1713,0)],
  [(5,0),(19246,0),(241806,0),(371856,0),(85861,0),(1226,0)],
  [(14,0),(23336,0),(258351,0),(362091,0),(75351,0),(857,0)],
  [(32,0),(28054,0),(274664,0),(350964,0),(65704,0),(582,0)],
  [(64,0),(33452,0),(290577,0),(338617,0),(56907,0),(383,0)],
  [(117,0),(39574,0),(305934,0),(325184,0),(48949,0),(242,0)],
  [(200,0),(46461,0),(320571,0),(310821,0),(41801,0),(146,0)],
  [(323,0),(54151,0),(334326,0),(295686,0),(35431,0),(83,0)],
  [(500,0),(62669,0),(347049,0),(279939,0),(29799,0),(44,0)],
  [(746,0),(72037,0),(358592,0),(263742,0),(24862,0),(21,0)],
  [(1080,0),(82264,0),(368819,0),(247259,0),(20569,0),(9,0)],
  [(1523,0),(93351,0),(377606,0),(230646,0),(16871,0),(3,0)],
  [(2100,0),(105286,0),(384841,0),(214061,0),(13711,0),(1,0)]]⟩,
 ⟨8,0,20,5,[
  [(0,0),(0,383),(0,56907),(0,338617),(0,290577),(0,33452),(0,64)],
  [(0,0),(0,582),(0,65704),(0,350964),(0,274664),(0,28054),(0,32)],
  [(0,0),(0,857),(0,75351),(0,362091),(0,258351),(0,23336),(0,14)],
  [(0,0),(0,1226),(0,85861),(0,371856),(0,241806),(0,19246),(0,5)],
  [(0,0),(0,1713),(0,97224),(0,380149),(0,225179),(0,15734),(0,1)],
  [(0,0),(0,2342),(0,109432),(0,386852),(0,208632),(0,12742)],
  [(0,0),(0,3144),(0,122449),(0,391889),(0,192299),(0,10219)],
  [(0,0),(0,4151),(0,136236),(0,395186),(0,176316),(0,8111)],
  [(0,0),(0,5401),(0,150731),(0,396701),(0,160801),(0,6366)],
  [(0,0),(0,6934),(0,165864),(0,396404),(0,145864),(0,4934)],
  [(0,0),(0,8797),(0,181537),(0,394307),(0,131587),(0,3772)],
  [(0,0),(0,11039),(0,197644),(0,390434),(0,118044),(0,2839)],
  [(0,1),(0,13711),(0,214061),(0,384841),(0,105286),(0,2100)],
  [(0,3),(0,16871),(0,230646),(0,377606),(0,93351),(0,1523)],
  [(0,9),(0,20569),(0,247259),(0,368819),(0,82264),(0,1080)],
  [(0,21),(0,24862),(0,263742),(0,358592),(0,72037),(0,746)],
  [(0,44),(0,29799),(0,279939),(0,347049),(0,62669),(0,500)],
  [(0,83),(0,35431),(0,295686),(0,334326),(0,54151),(0,323)],
  [(0,146),(0,41801),(0,310821),(0,320571),(0,46461),(0,200)],
  [(0,242),(0,48949),(0,325184),(0,305934),(0,39574),(0,117)]]⟩,
 ⟨9,0,10,5,[
  [(0,0),(0,0),(338,0),(9023,0),(22203,0),(8173,0),(263,0)],
  [(0,0),(0,0),(549,0),(10804,0),(21894,0),(6604,0),(149,0)],
  [(0,0),(0,0),(853,0),(12663,0),(21193,0),(5213,0),(78,0)],
  [(0,0),(0,0),(1277,0),(14532,0),(20142,0),(4012,0),(37,0)],
  [(0,0),(2,0),(1842,0),(16347,0),(18787,0),(3007,0),(15,0)],
  [(0,0),(8,0),(2573,0),(18028,0),(17198,0),(2188,0),(5,0)],
  [(0,0),(23,0),(3484,0),(19509,0),(15439,0),(1544,0),(1,0)],
  [(0,0),(53,0),(4588,0),(20718,0),(13588,0),(1053,0)],
  [(0,0),(107,0),(5887,0),(21597,0),(11717,0),(692,0)],
  [(0,0),(197,0),(7372,0),(22102,0),(9892,0),(437,0)]]⟩,
 ⟨12,0,4,5,[
  [(0,0),(0,0),(0,0),(0,0),(0,0),(0,4),(0,60),(0,60),(0,4)],
  [(0,0),(0,0),(0,0),(0,0),(0,0),(0,11),(0,75),(0,41),(0,1)],
  [(0,0),(0,0),(0,0),(0,0),(0,0),(0,24),(0,80),(0,24)],
  [(0,0),(0,0),(0,0),(0,0),(0,1),(0,41),(0,75),(0,11)]]⟩]
def tailNet:Network
 | 0=>tailLane0
 | 1=>tailLane1
 | 2=>tailLane2
 | 3=>tailLane3
 | 4=>tailLane4
 | 5=>tailLane5
 | _=>[]
theorem tail_valid:tailGrid.valid tailNet dTail=true:=by decide+kernel
theorem tail_passed:tailGrid.passes tailNet lotTail=true:=by decide+kernel
end Aster71.Biv
end
end
/- AsterSlots71 -/
section
/-! Allocate the available third-derivative factors among the seven elementary identities. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Tickets
open Koala73.Pivot7101 Finset
variable{a b c d e f h i j l k m n p q r s t u w x y z:ℕ}
 {R:Type*} [CommRing R]{J:Jet R}
structure Fits(a b c s e k:ℕ):Prop where
 gain:k≤3*a
 third:k≤2*a+e
 slack:k≤3*s
 pair:k≤2*s+e
 space:k≤ s+b+c
 stock:k≤ s+b+e
 light:4*k≤6*s+3*b
 tight:3*k≤4*s+2*b+e
structure Reserve(a b c s k j n l u:ℕ):Prop where
 value:k=3*j+2*n+l
 used:j+n+l≤a
 need:u≤k
 saving:k≤ s+u
 singles:u≤2*j+n
 plain:u≤b+c
 doubles:u≤b+j
 joint:2*u≤2*j+b+n
theorem slots(h:Fits a b c s e k):
  ∃j n l u,j≤e∧Reserve a b c s k j n l u:=by
 obtain⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩:=h
 let j:=max (max (k-2*a) (k-2*s)) (max (k-s-b) (3*k-4*s-2*b))
 have hj:j≤e:=by unfold j;clear * - h₂ h₄ h₆ h₈; omega
 have hg:3*j≤k:=by unfold j;clear * - h₁ h₃ h₇; omega
 have ha:k≤2*a+j:=by unfold j;clear * -; omega
 have hs:k≤2*s+j:=by unfold j;clear * - ha; omega
 have hb:k≤ s+b+j:=by unfold j;clear * - ha; omega
 have hc:3*k≤4*s+2*b+j:=by unfold j;clear * - ha hs hb; omega
 let n:=(k-3*j)/2
 let l:=k-3*j-2*n
 let u:=k-s
 refine⟨j,n,l,u,hj,?_⟩
 constructor<;>simp only[u,l,n]<;>omega
theorem distribute(h:Reserve a b c s k j n l u):
  ∃r x y h z,r≤n∧x+y+h+z=j∧r+2*x+y≤b∧h≤c∧r+2*x+y+h=u:=by
 obtain⟨_,_,_,_,h₁,h₂,h₃,h₄⟩:=h
 let r:=min (min n b) u
 let v:=u-r
 have hr:r≤n∧r≤b∧r≤u:=by unfold r;omega
 have hv:v≤2*j:=by unfold v r;omega
 have hs:v≤b-r+c:=by unfold v;omega
 let x:=v-j
 have hx:2*x≤b-r:=by unfold x v r;clear * - h₃ h₄ hr; omega
 let d:=min c (v-2*x)
 let y:=v-2*x-d
 let z:=j-x-d-y
 refine⟨r,x,y,d,z,hr.1,?_⟩
 have he:r+v=u:=by unfold v;omega
 simp only[z,y,d]
 have hx':x=v-j:=rfl
 clear * - h₂ hr hv hx he; omega
end Aster71.Tickets
end
end
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
section JetPrelude
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000
noncomputable section
namespace Koala73.Pivot7101
open Finset
variable{m W a b c d i j h k s:ℕ}
variable{R:Type*} [CommRing R]
namespace Jet
variable(J:Jet R)
inductive Narrow(l r e H:ℕ):R→ Prop where
 | base (h a b c d:ℕ) (hl:l≤b+2*c+3*d) (hr:b+2*c+3*d≤r)
   (he:l=b+2*c+3*d→e≤c)(hz:d≤H):Narrow l r e H (J.raw h a b c d)
 | zero:Narrow l r e H 0
 | add {x y:R}:Narrow l r e H x→Narrow l r e H y→Narrow l r e H (x+y)
 | sub {x y:R}:Narrow l r e H x→Narrow l r e H y→Narrow l r e H (x-y)
variable{J}{l r e l' r' e' H H':ℕ}{x y:R}
theorem Narrow.mul(hx:J.Narrow l r e H x)(hy:J.Narrow l' r' e' H' y):
  J.Narrow (l+l') (r+r') (e+e') (H+H') (x*y):=by
 induction hx with
 | zero=>rw[zero_mul];exact .zero
 | add _ _ hx hy=>rw[add_mul];exact .add hx hy
 | sub _ _ hx hy=>rw[sub_mul];exact .sub hx hy
 | base h a b c d h₁ h₂ h₃ h₇=>
  induction hy with
  | zero=>rw[mul_zero];exact .zero
  | add _ _ hx hy=>rw[mul_add];exact .add hx hy
  | sub _ _ hx hy=>rw[mul_sub];exact .sub hx hy
  | base k p q s u h₄ h₅ h₆ h₈=>
   rw[raw_mul]
   exact .base _ _ _ _ _ (by omega) (by omega) (by clear * - h₁ h₃ h₄ h₆; omega) (by omega)
theorem Narrow.expand(hx:J.Narrow l r e H x)(hr:r≤r')(he:e'≤e)(hh:H≤H'):
  J.Narrow l r' e' H' x:=by
 induction hx with
 | zero=>exact .zero
 | add _ _ hx hy=>exact .add hx hy
 | sub _ _ hx hy=>exact .sub hx hy
 | base h a b c d h₁ h₂ h₃ h₇=>
  exact .base _ _ _ _ _ h₁ (h₂.trans hr) (fun h=>he.trans (h₃ h)) (h₇.trans hh)
def Ticket(J:Jet R)(a b c s k H:ℕ):Prop:=
 ∃x,J.t^(a+k)∣x∧J.Narrow (b+2*c) (b+2*c+s) (c+1) H (x-J.raw 0 a b c 0)
theorem Ticket.mul{p q v w f:ℕ}(hu:J.Ticket a b c s k H)(hv:J.Ticket p q v w f H'):
  J.Ticket (a+p) (b+q) (c+v) (s+w) (k+f) (H+H'):=by
 obtain⟨x,hd,hx⟩:=hu
 obtain⟨y,hg,hy⟩:=hv
 refine⟨x*y,?_,?_⟩
 · rw[show a+p+(k+f)=a+k+(p+f) by omega,pow_add]
   exact mul_dvd_mul hd hg
 have hr:J.Narrow (b+2*c) (b+2*c+s) c H (J.raw 0 a b c 0):=
  .base _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)
 have hq:J.Narrow (q+2*v) (q+2*v+w) v H' y:=by
  have ht:J.Narrow (q+2*v) (q+2*v+w) v H' (J.raw 0 p q v 0):=
   .base _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)
  simpa only[sub_add_cancel] using (hy.expand le_rfl (Nat.le_succ _) le_rfl).add ht
 have h₁:=hx.mul hq
 have h₂:=hr.mul hy
 rw[show c+1+v=c+(v+1) by omega] at h₁
 have h₃:=h₁.add h₂
 rw[sub_mul,mul_sub,sub_add_sub_cancel,raw_mul] at h₃
 rw[show b+q+2*(c+v)=b+2*c+(q+2*v) by omega,
  show b+2*c+(q+2*v)+(s+w)=b+2*c+s+(q+2*v+w) by omega,add_assoc c v 1]
 exact h₃
theorem Ticket.spare(hu:J.Ticket a b c s k H)(hs:s≤ i)(hh:H≤H'):J.Ticket a b c i k H':=by
 obtain⟨x,hd,hx⟩:=hu
 exact⟨x,hd,hx.expand (by omega) le_rfl hh⟩
end Jet
end Koala73.Pivot7101
end
end JetPrelude
/- SlimSteps71 -/
section
set_option autoImplicit false
section
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000
noncomputable section
namespace Koala73.Pivot7101
open Finset
variable{m W a b c d i j h k s:ℕ}
variable{R:Type*} [CommRing R]
namespace Jet
variable{J:Jet R}
theorem Hit.slim_one(hp:J.Hit):J.Ticket 1 0 0 1 1 0:=by
 refine⟨J.L,?_,?_⟩
 · exact hp.next
 rw[show(J.L)-J.raw 0 1 0 0 0 =
   0-J.raw 1 0 1 0 0 by
  unfold L raw
  ring]
 exact .sub (.zero) (.base 1 0 1 0 0 Dp Dp Dp Dp)
theorem Hit.slim_two(hp:J.Hit):J.Ticket 1 0 0 2 2 0:=by
 refine⟨J.M,?_,?_⟩
 · exact hp.third
 rw[show(J.M)-J.raw 0 1 0 0 0 =
   0-J.raw 1 0 1 0 0+J.raw 2 0 0 1 0 by
  unfold M L raw
  ring]
 exact .add (.sub (.zero) (.base 1 0 1 0 0 Dp Dp Dp Dp)) (.base 2 0 0 1 0 Dp Dp Dp Dp)
theorem Hit.slim_three(hp:J.Hit):J.Ticket 1 0 0 3 3 1:=by
 refine⟨J.N,?_,?_⟩
 · exact hp.fourth
 rw[show(J.N)-J.raw 0 1 0 0 0 =
   0-J.raw 1 0 1 0 0+J.raw 2 0 0 1 0-J.raw 3 0 0 0 1 by
  unfold N M L raw
  ring]
 exact .sub (.add (.sub (.zero) (.base 1 0 1 0 0 Dp Dp Dp Dp)) (.base 2 0 0 1 0 Dp Dp Dp Dp)) (.base 3 0 0 0 1 Dp Dp Dp Dp)
theorem Hit.slim_cross(hp:J.Hit):J.Ticket 1 1 0 1 2 0:=by
 refine⟨J.v*J.M+J.t*J.L*J.w,?_,?_⟩
 · exact dvd_add (dvd_mul_of_dvd_right hp.third _) (dvd_mul_of_dvd_left (by rw[pow_add,pow_one];exact mul_dvd_mul dvd_rfl hp.next) _)
 rw[show(J.v*J.M+J.t*J.L*J.w)-J.raw 0 1 1 0 0 =
   0-J.raw 1 0 2 0 0+J.raw 1 1 0 1 0 by
  unfold M L raw
  ring]
 exact .add (.sub (.zero) (.base 1 0 2 0 0 Dp Dp Dp Dp)) (.base 1 1 0 1 0 Dp Dp Dp Dp)
theorem Hit.slim_tall(hp:J.Hit):J.Ticket 1 1 0 2 3 1:=by
 refine⟨J.v*J.N-J.t^2*J.L*J.z,?_,?_⟩
 · exact dvd_sub (dvd_mul_of_dvd_right hp.fourth _) (dvd_mul_of_dvd_left (by rw[show 1+3=2+2 by rfl,pow_add];exact mul_dvd_mul dvd_rfl hp.next) _)
 rw[show(J.v*J.N-J.t^2*J.L*J.z)-J.raw 0 1 1 0 0 =
   0-J.raw 1 0 2 0 0+J.raw 2 0 1 1 0-J.raw 2 1 0 0 1 by
  unfold N M L raw
  ring]
 exact .sub (.add (.sub (.zero) (.base 1 0 2 0 0 Dp Dp Dp Dp)) (.base 2 0 1 1 0 Dp Dp Dp Dp)) (.base 2 1 0 0 1 Dp Dp Dp Dp)
theorem Hit.slim_high(hp:J.Hit):J.Ticket 1 0 1 2 3 1:=by
 refine⟨J.w*J.N+J.t*J.M*J.z,?_,?_⟩
 · exact dvd_add (dvd_mul_of_dvd_right hp.fourth _) (dvd_mul_of_dvd_left (by rw[pow_add,pow_one];exact mul_dvd_mul dvd_rfl hp.third) _)
 rw[show(J.w*J.N+J.t*J.M*J.z)-J.raw 0 1 0 1 0 =
   0-J.raw 1 0 1 1 0+J.raw 2 0 0 2 0+J.raw 1 1 0 0 1-J.raw 2 0 1 0 1 by
  unfold N M L raw
  ring]
 exact .sub (.add (.add (.sub (.zero) (.base 1 0 1 1 0 Dp Dp Dp Dp)) (.base 2 0 0 2 0 Dp Dp Dp Dp)) (.base 1 1 0 0 1 Dp Dp Dp Dp)) (.base 2 0 1 0 1 Dp Dp Dp Dp)
theorem Hit.slim_cubic(hp:J.Hit):J.Ticket 1 2 0 1 3 1:=by
 refine⟨J.v^2*J.N-J.w*J.L^2-J.t*J.z*J.L*(J.u+J.t*J.v),?_,?_⟩
 · exact dvd_sub (dvd_sub (dvd_mul_of_dvd_right hp.fourth _) (dvd_mul_of_dvd_right (by rw[show 1+3=2*2 by rfl,pow_mul];exact pow_dvd_pow_of_dvd hp.next 2) _)) (by rw[show 1+3=1+2+1 by rfl,pow_add,pow_add,pow_one];exact mul_dvd_mul (mul_dvd_mul (dvd_mul_right _ _) hp.next) (dvd_add hp.first (dvd_mul_right _ _)))
 rw[show(J.v^2*J.N-J.w*J.L^2-J.t*J.z*J.L*(J.u+J.t*J.v))-J.raw 0 1 2 0 0 =
   0-J.raw 1 0 3 0 0-J.raw 0 2 0 1 0+J.raw 1 1 1 1 0+J.raw 1 1 1 1 0-J.raw 1 2 0 0 1 by
  unfold N M L raw
  ring]
 exact .sub (.add (.add (.sub (.sub (.zero) (.base 1 0 3 0 0 Dp Dp Dp Dp)) (.base 0 2 0 1 0 Dp Dp Dp Dp)) (.base 1 1 1 1 0 Dp Dp Dp Dp)) (.base 1 1 1 1 0 Dp Dp Dp Dp)) (.base 1 2 0 0 1 Dp Dp Dp Dp)
end Jet
end Koala73.Pivot7101
end
end
section
set_option linter.unusedSectionVars false
/- AsterPackTicket71 -/
section
/-! Multiply the selected identities and the unused factors to obtain a triangular replacement. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Tickets
open Koala73.Pivot7101 Finset
variable{a b c d e f h i j l k m n p q r s t u w x y z:ℕ}
 {R:Type*} [CommRing R]{J:Jet R}
theorem plain(h:J.Hit)(a b c:ℕ):J.Ticket a b c 0 0 0:=by
 refine⟨J.raw 0 a b c 0,?_,by rw[sub_self];exact .zero⟩
 simp only[Jet.raw,pow_zero,one_mul,mul_one,Nat.add_zero]
 exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd h.first _) _) _
theorem multiple(ht:J.Hit)(h:J.Ticket 1 b c s k e)(i:ℕ):
  J.Ticket i (i*b) (i*c) (i*s) (i*k) (i*e):=by
 induction i with
 | zero=>simpa using plain ht 0 0 0
 | succ i ih=>
  simp only[Nat.succ_mul]
  exact ih.mul h
theorem pad(ht:J.Hit)(h:J.Ticket i j l t k r)
  (ha:i≤a)(hb:j≤b)(hc:l≤c)(hs:t≤ s)(he:r≤e):
  J.Ticket a b c s k e:=by
 have hm:=h.mul (plain ht (a-i) (b-j) (c-l))
 rw[Nat.add_sub_of_le ha,Nat.add_sub_of_le hb,Nat.add_sub_of_le hc,
  Nat.add_zero,Nat.add_zero,Nat.add_zero] at hm
 exact hm.spare hs he
theorem allocate(ht:J.Hit)(h:Fits a b c s e k):
  J.Ticket a b c s k e:=by
 obtain⟨j,n,l,u,hj,hp⟩:=slots h
 obtain⟨r,x,y,g,z,hr,he,hb,hg,hu⟩:=distribute hp
 obtain⟨hval,ha,hk,hs,_⟩:=hp
 have hp₁:=(multiple ht ht.slim_one l).mul (multiple ht ht.slim_two (n-r))
 have hp₂:=(multiple ht ht.slim_cross r).mul (multiple ht ht.slim_cubic x)
 have hp₃:=(multiple ht ht.slim_tall y).mul (multiple ht ht.slim_high g)
 have hp₄:=((hp₁.mul hp₂).mul hp₃).mul (multiple ht ht.slim_three z)
 simp only[Nat.mul_one,Nat.mul_zero,Nat.add_zero,Nat.zero_add] at hp₄
 rw[show l+(n-r)*2+(r*2+x*3)+(y*3+g*3)+z*3=k by clear * - hr he hu hval; omega] at hp₄
 exact pad ht hp₄ (by omega) (by omega) (by omega) (by clear * - hr he hu hval hs; omega) (by omega)
def limit(b c s e:ℕ):=
 min (min (min (3*s) (2*s+e)) (min (s+b+c) (s+b+e)))
  (min ((6*s+3*b)/4) ((4*s+2*b+e)/3))
def gain(a b c s e:ℕ):=
 min (min (3*a) (2*a+e)) (limit b c s e)
theorem gain_fits(a b c s e:ℕ):Fits a b c s e (gain a b c s e):=by
 let k := gain a b c s e
 have h : k ≤ min (min (3*a) (2*a+e)) (limit b c s e) := le_rfl
 simp only [limit, le_min_iff] at h
 obtain ⟨⟨ha,he⟩,⟨⟨hs,hp⟩,hw,hb⟩,hl,ht⟩ := h
 refine ⟨ha,he,hs,hp,hw,hb,?_,?_⟩
 · rw [Nat.mul_comm]
   exact (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mp hl
 · rw [Nat.mul_comm]
   exact (Nat.le_div_iff_mul_le (by decide : 0 < 3)).mp ht
end Aster71.Tickets
end
end
/- AsterTicketRows71 -/
section
/-! Eliminate the later rows in derivative-index order, breaking ties by the second-derivative exponent. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Tickets
open Koala73.Pivot7101 Finset
variable{a b c d e f h i j l k m n p q r s t u w x y z:ℕ}
 {R:Type*} [CommRing R]{J:Jet R}
variable{F:Type*} [Field F][Algebra F R]{S:Submodule F R}
def saved(w l a b c d:ℕ):=
 a+gain a b c (w-(b+2*c+3*d)) (l-d)
def fee(w l m a b c d:ℕ):=m-saved w l a b c d
theorem unbounded(hw:b+2*c+3*d≤w):
  saved w w a b c d=a+min (3*a) (gap w b c d):=by
 let s := w-(b+2*c+3*d)
 let e := w-d
 have hse : s+b+2*c ≤ e := by unfold s e; omega
 change a+gain a b c s e = a+min (3*a) (min (3*s) (min (s+b+c) ((6*s+3*b)/4)))
 congr 1
 apply le_antisymm
 · have h := gain_fits a b c s e
   exact le_min h.gain (le_min h.slack (le_min h.space
    ((Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr (by rw [Nat.mul_comm]; exact h.light))))
 · let k := min (3*a) (min (3*s) (min (s+b+c) ((6*s+3*b)/4)))
   have h : k ≤ min (3*a) (min (3*s) (min (s+b+c) ((6*s+3*b)/4))) := le_rfl
   simp only [le_min_iff] at h
   obtain ⟨ha,hs,hc,hl⟩ := h
   change k ≤ gain a b c s e
   unfold gain limit
   simp only [le_min_iff]
   exact ⟨⟨ha,by omega⟩,⟨⟨hs,by omega⟩,hc,by omega⟩,hl,by omega⟩
theorem narrow_mem{v:R}(h:J.Narrow i w j l v)
  (hs:∀h a b c d,i≤b+2*c+3*d→ b+2*c+3*d≤w →
   (i=b+2*c+3*d→j≤c)→d≤l→J.raw h a b c d∈S):v∈S:=by
 induction h with
 | zero=>exact S.zero_mem
 | add _ _ hx hy=>exact S.add_mem hx hy
 | sub _ _ hx hy=>exact S.sub_mem hx hy
 | base h a b c d h₁ h₂ h₃ h₄=>exact hs h a b c d h₁ h₂ h₃ h₄
theorem exchange(hp:J.Hit)(hw:b+2*c+3*d≤w)(hd:d≤l)
  (hh:fee w l m a b c d≤h)
  (hz:∀v,J.t^m∣v→v∈S)
  (hs:∀h' a' b' c' d',b+2*c+3*d≤b'+2*c'+3*d'→ b'+2*c'+3*d'≤w →
   (b+2*c+3*d=b'+2*c'+3*d'→c<c')→d'≤l→J.raw h' a' b' c' d'∈S):
  J.raw h a b c d∈S:=by
 let s:=w-(b+2*c+3*d)
 obtain⟨v,hv,he⟩:=allocate hp (gain_fits a b c s (l-d))
 have ht:J.Narrow (3*d) (3*d) 0 d (J.raw h 0 0 0 d):=
  .base _ _ _ _ _ (by omega) (by omega) (by omega) le_rfl
 have hm:=he.mul ht
 rw[sub_mul,Jet.raw_mul,zero_add,zero_add] at hm
 have hx:v*J.raw h 0 0 0 d∈S:=by
  apply hz
  have hu:m≤a+gain a b c s (l-d)+h:=by
   unfold fee saved at hh
   unfold s
   omega
  refine(pow_dvd_pow _ hu).trans ?_
  rw[pow_add,Jet.raw]
  exact mul_dvd_mul hv (by simp)
 have hn:=narrow_mem (S:=S) hm (fun _ _ _ _ _ h₁ h₂ h₃ h₄=>
  hs _ _ _ _ _ h₁ (by unfold s at h₂;clear * - hw hd h₁ h₂ h₃; omega) h₃ (by omega))
 simpa only[sub_sub_cancel,Nat.add_zero] using S.sub_mem hx hn
theorem reduce(hp:J.Hit)
  (hz:∀v,J.t^m∣v→v∈S)
  (hs:∀h a b c d,b+2*c+3*d≤w→d≤l→h<fee w l m a b c d →
   J.raw h a b c d∈S)
  (hw:b+2*c+3*d≤w)(hd:d≤l):J.raw h a b c d∈S:=by
 suffices ∀i j h a b c d,b+2*c+3*d≤w→d≤l→w-(b+2*c+3*d)< i→w-c<j →
   J.raw h a b c d∈S from this (w+1) (w+1) _ _ _ _ _ hw hd (by omega) (by omega)
 intro i
 induction i with
 | zero=>intros;omega
 | succ i ih=>
  intro j
  induction j with
  | zero=>intros;omega
  | succ j jh=>
   intro h a b c d h₁ h₂ h₃ h₄
   by_cases hh:h<fee w l m a b c d
   · exact hs _ _ _ _ _ h₁ h₂ hh
   apply exchange hp h₁ h₂ (le_of_not_gt hh) hz
   intro h' a' b' c' d' h₅ h₆ h₇ h₈
   by_cases h₉:b+2*c+3*d=b'+2*c'+3*d'
   · exact jh _ _ _ _ _ h₆ h₈ (by omega) (by clear * - h₁ h₄ h₇ h₉; omega)
   exact ih (w+1) _ _ _ _ _ h₆ h₈ (by omega) (by clear * - h₅ h₆; omega)
end Aster71.Tickets
end
end
/- AsterRees71 -/
section
/-! A finitely generated coefficient filtration and its algebra of homogeneous pieces. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial Finset
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F][Algebra E F]{s:Set F}
 {V:Submodule E F}{n m i j:ℕ}{x y:F}
theorem power_mul(hx:x∈V^m)(hy:y∈V^n):x*y∈V^(m+n):=by
 rw[pow_add]
 exact Submodule.mul_mem_mul hx hy
theorem power_mono(h:1∈V)(hm:m≤n):V^m≤V^n:=by
 induction hm with
 | refl=>exact le_rfl
 | @step l h' ih=>
  rw[pow_succ]
  exact fun x hx=>by simpa using Submodule.mul_mem_mul (ih hx) h
def gradedSpan(E:Type)[Field E][Algebra E F](s:Set F):Subalgebra E (Polynomial F):=
 Algebra.adjoin E (monomial 1 '' s)
theorem graded_noetherian(E:Type)[Field E][Algebra E F](hs:s.Finite):
  IsNoetherianRing (gradedSpan E s):=
 isNoetherianRing_of_fg (Subalgebra.fg_def.mpr ⟨_,hs.image (monomial 1),rfl⟩)
theorem graded_coeff{p:Polynomial F}(hp:p∈gradedSpan E s)(i:ℕ):
  p.coeff i∈(Submodule.span E s)^i:=by
 induction hp using Algebra.adjoin_induction generalizing i with
 | mem p hp=>
  obtain⟨y,hy,rfl⟩:=hp
  rw[coeff_monomial,Finsupp.single_apply]
  split_ifs with h
  · subst i
    rw[pow_one]
    exact Submodule.subset_span hy
  · exact Submodule.zero_mem _
 | algebraMap a=>
  rw[Polynomial.algebraMap_apply,coeff_C]
  split_ifs with h
  · subst i
    rw[pow_zero]
    exact Submodule.mem_one.mpr ⟨a,rfl⟩
  · exact Submodule.zero_mem _
 | add p q _ _ hp hq=>
  rw[coeff_add]
  exact Submodule.add_mem _ (hp i) (hq i)
 | mul p q _ _ hp hq=>
  rw[coeff_mul]
  apply Submodule.sum_mem
  rintro ⟨a,b⟩ h
  rw[←mem_antidiagonal.mp h]
  exact power_mul (hp a) (hq b)
theorem graded_monomial(hx:x∈(Submodule.span E s)^n):
  monomial n x∈gradedSpan E s:=by
 induction n generalizing x with
 | zero=>
  rw[pow_zero] at hx
  obtain⟨a,rfl⟩:=Submodule.mem_one.mp hx
  exact(gradedSpan E s).algebraMap_mem a
 | succ n ih=>
  rw[pow_succ] at hx
  refine Submodule.mul_induction_on (C:=fun z=>monomial (n+1) z∈gradedSpan E s) hx ?_ ?_
  · intro x hx y hy
    rw[←monomial_mul_monomial]
    refine Subalgebra.mul_mem _ (ih hx) ?_
    induction hy using Submodule.span_induction with
    | mem y hy=>exact Algebra.subset_adjoin ⟨y,hy,rfl⟩
    | zero=>rw[map_zero];exact Subalgebra.zero_mem _
    | add _ _ _ _ hu hv=>rw[map_add];exact Subalgebra.add_mem _ hu hv
    | smul r y _ hy=>
     rw[Algebra.smul_def,←C_mul_monomial]
     exact Subalgebra.mul_mem _ ((gradedSpan E s).algebraMap_mem r) hy
  · intro _ _ hx hy;rw[map_add];exact Subalgebra.add_mem _ hx hy
end Aster71
end
end
/- AsterDrop71 -/
section
/-! In large degree the coefficient filtration has no classes killed by every generator. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial Finset
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F][Algebra E F]{s:Set F}
 {V:Submodule E F}{n m i j:ℕ}{x y:F}
theorem power_drop_mul(h:∀z∈V,z*x∈V^m)
  (hy:y∈V^(n+1)):y*x∈V^(n+m):=by
 rw[pow_succ] at hy
 refine Submodule.mul_induction_on (C:=fun z=>z*x∈V^(n+m)) hy ?_ ?_
 · intro a ha b hb
   rw[mul_assoc]
   exact power_mul ha (h b hb)
 · intro _ _ ha hb;rw[add_mul];exact add_mem ha hb
def stuck(E:Type)[Field E][Algebra E F](s:Set F):Set (gradedSpan E s):=
 {p | ∃m x,x≠0∧p.val=monomial m x ∧
  ∀z∈Submodule.span E s,z*x∈(Submodule.span E s)^m}
theorem stuck_product{p q:gradedSpan E s}(hp:p∈stuck E s)
  (hn:p.val.natDegree≤n):
  (q.val*p.val).coeff (n+1)∈(Submodule.span E s)^n:=by
 obtain⟨m,x,hx,he,hg⟩:=hp
 rw[he,natDegree_monomial_eq _ hx] at hn
 have ha:=power_drop_mul hg (graded_coeff q.property (n-m+1))
 rw[Nat.sub_add_cancel hn] at ha
 change (q.val*p.val).coeff (n+1)∈_
 rw[he,show n+1=n-m+1+m by omega,coeff_mul_monomial]
 exact ha
theorem power_drop(E:Type)[Field E][Algebra E F](hs:s.Finite):
  ∃l:ℕ, ∀n≥l, ∀x∈(Submodule.span E s)^(n+1),
   (∀z∈Submodule.span E s,z*x∈(Submodule.span E s)^(n+1)) →
   x∈(Submodule.span E s)^n:=by
 letI:=graded_noetherian E hs
 let R:=gradedSpan E s
 obtain⟨t,ht,he⟩:=(Submodule.fg_span_iff_fg_span_finset_subset (R:=R) (stuck E s)).mp
  (Ideal.fg_of_isNoetherianRing _)
 refine⟨t.sup (fun p=>p.val.natDegree),fun n hn x hx hz=> ?_⟩
 by_cases h:x=0
 · rw[h];exact zero_mem _
 let p:R:=⟨_,graded_monomial hx⟩
 have hh:p∈Submodule.span R (t:Set R):=by
  rw[←he]
  exact Submodule.subset_span (show p∈stuck E s from ⟨n+1,x,h,rfl,hz⟩)
 have aux (g:R) (hg:g∈Submodule.span R (t:Set R)):
   ∀q:R,(q.val*g.val).coeff (n+1)∈(Submodule.span E s)^n:=by
  induction hg using Submodule.span_induction with
  | mem g hg=>exact fun q=>stuck_product (ht hg) ((le_sup hg).trans hn)
  | zero=>
   intro q
   rw[Subalgebra.coe_zero,mul_zero,coeff_zero]
   exact zero_mem _
  | add g f _ _ hg hf=>
   intro q
   rw[Subalgebra.coe_add,mul_add,coeff_add]
   exact add_mem (hg q) (hf q)
  | smul r g _ hg=>
   intro q
   rw[smul_eq_mul,Subalgebra.coe_mul,←mul_assoc]
   exact hg (q*r)
 have hh':=aux p hh 1
 change (1*monomial (n+1) x).coeff (n+1)∈_ at hh'
 rwa[one_mul,coeff_monomial,Finsupp.single_eq_same] at hh'
end Aster71
end
end
/- AsterMcCoy71 -/
section
/-! A filtered version of the polynomial annihilator lemma. High layers
lose exactly one step when a primitive linear factor is divided out. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial Finset
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F][Algebra E F]{s:Set F}
 {V:Submodule E F}{n m i j:ℕ}{x y:F}
variable{G H:Polynomial F}{l:ℕ}
theorem diagonal_mem(hg:∀i,G.coeff i∈V)
  (hp:∀i,(G*H).coeff i∈V^(n+1))
  (hh:∀b,j<b→H.coeff b∈V^n)
  (hi:∀a,i<a→ ∀b,G.coeff a*H.coeff b∈V^(n+1)):
  G.coeff i*H.coeff j∈V^(n+1):=by
 have hb:=hp (i+j)
 rw[coeff_mul,←sum_erase_add _ _ (show(i,j)∈antidiagonal (i+j) from mem_antidiagonal.mpr rfl)] at hb
 suffices ∑p∈(antidiagonal (i+j)).erase (i,j),G.coeff p.1*H.coeff p.2∈V^(n+1) by
  simpa only[add_sub_cancel_left] using sub_mem hb this
 apply Submodule.sum_mem
 rintro ⟨a,b⟩ h
 obtain⟨hne,hab⟩:=mem_erase.mp h
 have he:a+b=i+j:=mem_antidiagonal.mp hab
 rcases lt_or_ge i a with ha|ha
 · exact hi a ha b
 have hj:j<b:=by
  by_contra! h
  exact hne (Prod.ext (by change a=i;omega) (by change b=j;omega))
 rw[mul_comm]
 have:=power_mul (hh _ hj) (show G.coeff a∈V^1 by rw[pow_one];exact hg a)
 exact this
theorem filtration_divide(hg:∀i,G.coeff i∈V)
  (hd:∀n≥l, ∀z:F,(∀i,G.coeff i*z∈V^(n+1))→z∈V^n)
  (hn:l≤n)(hp:∀i,(G*H).coeff i∈V^(n+1))(j:ℕ):
  H.coeff j∈V^n:=by
 suffices h:∀t m,l≤ m→ ∀P:Polynomial F,
   (∀i,(G*P).coeff i∈V^(m+1)) →
   (∀i≥t,P.coeff i∈V^m)→ ∀i,P.coeff i∈V^m by
  exact h (H.natDegree+1) n hn H hp
   (fun i hi=>by rw[coeff_eq_zero_of_natDegree_lt hi];exact zero_mem _) j
 intro t
 induction t with
 | zero=>exact fun _ _ _ _ h i=>h i (Nat.zero_le i)
 | succ t ih=>
  intro m hm P hp hh
  refine ih m hm P hp ?_
  intro j hj
  rcases eq_or_lt_of_le hj with rfl|hj'
  · by_contra hne
    have hex:∃i,G.coeff i*P.coeff t∉V^(m+1):=by
     by_contra! h
     exact hne (hd _ hm _ h)
    let s:=G.support.filter (fun a=> ∃b,G.coeff a*P.coeff b∉V^(m+1))
    have hs:s.Nonempty:=by
     obtain⟨i,hi⟩:=hex
     exact⟨i,mem_filter.mpr ⟨mem_support_iff.mpr fun h=>
      hi (by rw[h,zero_mul];exact zero_mem _),t,hi⟩⟩
    let i:=s.max' hs
    have hi (a:ℕ) (ha:i<a) (b:ℕ):G.coeff a*P.coeff b∈V^(m+1):=by
     by_contra hn
     exact ha.not_ge (le_max' s _ (mem_filter.mpr ⟨mem_support_iff.mpr fun h=>
      hn (by rw[h,zero_mul];exact zero_mem _),b,hn⟩))
    have ht:=diagonal_mem (i:=i) (j:=t) hg hp hh hi
    have hm' {b:F} {r:ℕ} (hb:b∈V^r):G.coeff i*b∈V^(r+1):=by
     rw[pow_succ']
     exact Submodule.mul_mem_mul (hg i) hb
    have hp' (a:ℕ):(G*(C (G.coeff i)*P)).coeff a∈V^(m+1+1):=by
     rw[mul_left_comm,coeff_C_mul]
     exact hm' (hp a)
    have hh' (a:ℕ) (ha:t≤a):(C (G.coeff i)*P).coeff a∈V^(m+1):=by
     rw[coeff_C_mul]
     rcases eq_or_lt_of_le ha with rfl|ha'
     · exact ht
     exact hm' (hh _ ha')
    obtain⟨b,hb⟩:=(mem_filter.mp (max'_mem s hs)).2
    have h':=ih (m+1) (Nat.le.step hm) _ hp' hh' b
    rw[coeff_C_mul] at h'
    exact hb h'
  · exact hh _ hj'
end Aster71
end
end
/- AsterFold71 -/
section
/-! Separate two independent polynomial coordinates using distant powers of one indeterminate. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial Finset
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F][Algebra E F]{s:Set F}
 {V:Submodule E F}{n m i j:ℕ}{x y:F}
variable{P:Polynomial (Polynomial F)}{J:ℕ}
def folded(J:ℕ):Polynomial (Polynomial F) →+* Polynomial F:=
 evalRingHom (Polynomial.X^J)
theorem folded_sum(J:ℕ)(hn:P.natDegree<n):
  folded J P= ∑i∈range n,P.coeff i*Polynomial.X^(J*i):=by
 change eval _ _=_
 rw[eval_eq_sum_range' hn]
 simp_rw [pow_mul]
theorem folded_keep(J:ℕ)(h:∀i j,(P.coeff i).coeff j∈V)(l:ℕ):
  (folded J P).coeff l∈V:=by
 rw[folded_sum J (Nat.lt_succ_self _),finsetSum_coeff]
 apply Submodule.sum_mem
 intro i _
 rw[coeff_mul_X_pow']
 split_ifs
 · exact h i _
 · exact zero_mem _
theorem folded_read(h:∀i,(P.coeff i).natDegree<J)(i j:ℕ)(hj:j<J):
  (folded J P).coeff (j+J*i)=(P.coeff i).coeff j:=by
 rw[folded_sum J (show P.natDegree<P.natDegree+i+1 by omega),finsetSum_coeff,
  sum_eq_single i,coeff_mul_X_pow]
 · intro l _ hne
   rw[coeff_mul_X_pow']
   split_ifs with hl
   · have hlt:l< i:=by
      by_contra! hn
      have h':=Nat.mul_le_mul_left J (show i+1≤l by omega)
      rw[Nat.mul_succ] at h'
      omega
     have h':=Nat.mul_le_mul_left J hlt
     rw[Nat.mul_succ] at h'
     exact coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le (h l) (by omega))
   · rfl
 · exact fun h'=>(h' (mem_range.mpr (by omega))).elim
theorem folded_bound(P:Polynomial (Polynomial F)):
  ∃J:ℕ, ∀i,(P.coeff i).natDegree<J:=by
 refine⟨(P.support.sup fun i=>(P.coeff i).natDegree)+1,fun i=> ?_⟩
 by_cases hi:i∈P.support
 · exact Nat.lt_succ_of_le (le_sup (f:=fun i=>(P.coeff i).natDegree) hi)
 rw[notMem_support_iff.mp hi,natDegree_zero]
 omega
end Aster71
end
end
/- AsterFiberLine71 -/
section
/-! The linear equation of the rational evaluation has the original coefficient generators. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial Finset
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F][Algebra E F]{s:Set F}
 {V:Submodule E F}{n m i j:ℕ}{x y:F}
variable{A B:Polynomial F}{J:ℕ}
def entries(A B:Polynomial F):Set F:=
 Set.range A.coeff ∪ Set.range B.coeff
def tableSpace(E:Type)[Field E][Algebra E F](A B:Polynomial F):=
 Submodule.span E (entries A B)
theorem finite_entries(A B:Polynomial F):(entries A B).Finite:=by
 have h (P:Polynomial F):(Set.range P.coeff).Finite:=by
  apply(Set.finite_singleton (0:F) |>.union (P.support.finite_toSet.image P.coeff)).subset
  rintro _ ⟨i,rfl⟩
  by_cases hi:i∈P.support
  · exact Or.inr ⟨i,hi,rfl⟩
  exact Or.inl (notMem_support_iff.mp hi)
 exact(h A).union (h B)
def fiberLine(A B:Polynomial F):Polynomial (Polynomial F):=
 C A-C B*Polynomial.X
theorem fold_line(A B:Polynomial F)(J:ℕ):
  folded J (fiberLine A B)=A-B*Polynomial.X^J:=by
 change eval _ _=_
 rw[fiberLine,eval_sub,eval_C,eval_mul,eval_C,eval_X]
theorem fold_line_cap(E:Type)[Field E][Algebra E F](A B:Polynomial F)(J i:ℕ):
  (folded J (fiberLine A B)).coeff i∈tableSpace E A B:=by
 rw[fold_line,coeff_sub,coeff_mul_X_pow']
 refine sub_mem (Submodule.subset_span (Or.inl ⟨i,rfl⟩:A.coeff i∈entries A B)) ?_
 split_ifs
 · exact Submodule.subset_span (Or.inr ⟨_,rfl⟩)
 · exact zero_mem _
theorem fold_line_generate(h:A.natDegree<J)(x:F)
  (hx:∀i,(folded J (fiberLine A B)).coeff i*x∈V):
  ∀z∈tableSpace E A B,z*x∈V:=by
 intro z hz
 rw[fold_line] at hx
 induction hz using Submodule.span_induction with
 | mem z hz=>
  rcases hz with ⟨i,rfl⟩|⟨i,rfl⟩
  · rcases lt_or_ge i J with hi|hi
    · have hg:=hx i
      rwa[coeff_sub,coeff_mul_X_pow',ite_eq_right (not_le.mpr hi),sub_zero] at hg
    rw[coeff_eq_zero_of_natDegree_lt (h.trans_le hi),zero_mul]
    exact zero_mem _
  · have hg:=hx (i+J)
    rw[coeff_sub,coeff_mul_X_pow,coeff_eq_zero_of_natDegree_lt (h.trans_le (by omega)),
     zero_sub,neg_mul] at hg
    simpa using neg_mem hg
 | zero=>rw[zero_mul];exact zero_mem _
 | add _ _ _ _ hu hv=>rw[add_mul];exact add_mem hu hv
 | smul r u _ hu=>
  rw[smul_mul_assoc]
  exact V.smul_mem r hu
theorem fiber_divide(h1:1∈tableSpace E A B):
  ∃l:ℕ, ∀n≥l, ∀P:Polynomial (Polynomial F),
  (∀i j,((fiberLine A B*P).coeff i).coeff j∈(tableSpace E A B)^(n+1)) →
   ∀i j,(P.coeff i).coeff j∈(tableSpace E A B)^n:=by
 obtain⟨l,hl⟩:=power_drop E (finite_entries A B)
 refine⟨l,fun n hn P hp i j=> ?_⟩
 obtain⟨L,hL⟩:=folded_bound P
 let J:=L+A.natDegree+j+1
 have hJ:A.natDegree<J:=by unfold J;omega
 rw[←folded_read (J:=J) (P:=P) (fun i=>by unfold J;have:=hL i;omega) i j
  (by unfold J;omega)]
 refine filtration_divide (fold_line_cap E A B J) ?_ hn ?_ _
 · intro n hn x hx
   have hh:=fold_line_generate (V:=(tableSpace E A B)^(n+1)) hJ _ hx
   apply hl n hn _ _ hh
   simpa[tableSpace] using hh _ h1
 · rw[←map_mul]
   exact folded_keep _ hp
end Aster71
end
end
/- AsterFiberRoot71 -/
section
/-! Primitive evaluation relation and the leading coefficient after division. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial Finset
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F][Algebra E F]{s:Set F}
 {V:Submodule E F}{n m i j:ℕ}{x y:F}
variable{A B:Polynomial F}{P:Polynomial (Polynomial F)}
theorem line_primitive(h:IsCoprime A B):(fiberLine A B).IsPrimitive:=by
 intro r hr
 have ha:=(C_dvd_iff_dvd_coeff _ _).mp hr 0
 have hb:=(C_dvd_iff_dvd_coeff _ _).mp hr 1
 apply h.isUnit_of_dvd'
 · simpa[fiberLine] using ha
 · simpa[fiberLine] using hb
theorem line_factor{H:Type} [Field H][Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H]{u:H}
  (h:IsCoprime A B)(hb:B≠0)
  (hu:algebraMap (Polynomial F) H B*u=algebraMap (Polynomial F) H A)
  (hp:P.eval₂ (algebraMap (Polynomial F) H) u=0):
  fiberLine A B∣P:=by
 let κ:=algebraMap (Polynomial F) H
 have hz:κ B≠0:=(map_ne_zero_iff κ (IsFractionRing.injective ..)).mpr hb
 have he:(fiberLine A B).map κ=C (-(κ B))*(Polynomial.X-C u):=by
  rw[fiberLine,Polynomial.map_sub,map_C,Polynomial.map_mul,map_C,map_X,mul_sub,
   ←map_mul,neg_mul,hu,map_neg,map_neg]
  ring
 have hh:(Polynomial.X-C u)∣P.map κ:=
  dvd_iff_isRoot.mpr (show IsRoot (P.map κ) u by rw[eval₂_eq_eval_map] at hp;exact hp)
 apply(line_primitive h).dvd_of_fraction_map_dvd_fraction_map (K:=H)
 rw[he]
 obtain⟨w,hw⟩:=(show C (-κ B)∣1 from ((isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr hz)).map (C (R:=H))).dvd)
 apply dvd_trans _ hh
 exact⟨w,by rw[mul_right_comm,←hw,one_mul]⟩
theorem line_lead(hb:B≠0)(hm:(fiberLine A B*P).natDegree≤ m)
  (h:∀i j,(P.coeff i).coeff j∈V):
  ∃Q:Polynomial F,(∀j,Q.coeff j∈V) ∧
   (fiberLine A B*P).coeff m=B*Q:=by
 by_cases hp:P=0
 · exact⟨0,fun _=>by rw[coeff_zero];exact zero_mem _,by simp[hp]⟩
 have hB:(fiberLine A B).coeff 1= -B:=by simp[fiberLine]
 have he:1≤(fiberLine A B).natDegree:=
  le_natDegree_of_ne_zero (hB ▸ neg_ne_zero.mpr hb)
 have hg:fiberLine A B≠0:=by
  intro hg
  exact(neg_ne_zero.mpr hb) (by rw[←hB,hg,coeff_zero])
 rw[natDegree_mul hg hp] at hm
 cases m with
 | zero=>omega
 | succ m=>
  refine⟨-P.coeff m,fun j=>by rw[coeff_neg];exact neg_mem (h _ _),?_⟩
  rw[fiberLine,sub_mul,mul_right_comm (C B),coeff_sub,coeff_C_mul,coeff_mul_X,
   coeff_C_mul,coeff_eq_zero_of_natDegree_lt (by omega:P.natDegree< m+1),
   mul_zero,zero_sub,mul_neg]
end Aster71
end
end
/- AsterFresh71 -/
section
/-! Changing to an independent center preserves all ranks of constant tuples. -/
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
abbrev lifted(H:Type) [Field H] [Algebra (Polynomial F) H]:F →+* H:=
 (algebraMap (Polynomial F) H).comp C
def Fresh(E F L H:Type)[Field E][Field F][Field L][Field H]
  [Algebra E F][Algebra (Polynomial E) L][Algebra (Polynomial F) H]
  [Algebra L H]:Prop:=
 ∀p:Polynomial E,
  algebraMap L H (algebraMap (Polynomial E) L p) =
   algebraMap (Polynomial F) H (p.map (algebraMap E F))
def stretch(L H:Type)[Field L][Field H][Algebra (Polynomial F) H][Algebra L H]
  (V:Submodule E F):Submodule L H:=
 Submodule.span L (lifted H '' (V:Set F))
local notation "ν" => algebraMap (Polynomial E) L
local notation "κ" => algebraMap (Polynomial F) H
local notation "λ₀" => algebraMap L H
theorem clear_scalar[Finite I](f:I→ L):
  ∃d:Polynomial E,ν d≠0∧ ∃p:I→ Polynomial E, ∀i,ν (p i)=ν d*f i:=by
 obtain⟨d,hd⟩:=IsLocalization.exist_integer_multiples_of_finite
  (nonZeroDivisors (Polynomial E)) f
 have h (i:I):∃p:Polynomial E,ν p=ν d*f i:=by
  obtain⟨p,hp⟩:=hd i
  exact⟨p,hp.trans (Algebra.smul_def ..)⟩
 choose p hp using h
 exact⟨d,(map_ne_zero_iff _ (IsFractionRing.injective ..)).mpr
  (nonZeroDivisors.ne_zero d.property),p,hp⟩
namespace Fresh
variable(h:Fresh E F L H)
include h in
theorem independent[Fintype I]{v:I→F}(hv:LinearIndependent E v):
  LinearIndependent L (lifted H ∘ v):=by
 rw[Fintype.linearIndependent_iff] at hv ⊢
 intro c hc i
 obtain⟨d,hd,p,hp⟩:=clear_scalar (E:=E) c
 have hh: ∑j,(p j).map (algebraMap E F)*C (v j)=0:=by
  apply(IsFractionRing.injective (Polynomial F) H)
  rw[map_sum,map_zero]
  have he:=congrArg (fun a:H=>λ₀ (ν d)*a) hc
  simp only[mul_sum,mul_zero,Algebra.smul_def,Function.comp_apply] at he
  refine Eq.trans (sum_congr rfl fun j _=> ?_) he
  rw[map_mul,←h,hp,map_mul,mul_assoc]
  rfl
 have hp0:p i=0:=by
  ext l
  rw[coeff_zero]
  apply hv (fun i=>(p i).coeff l) _ i
  have hs:=congrArg (fun P:Polynomial F=>P.coeff l) hh
  simp only[finsetSum_coeff,coeff_mul_C,coeff_map,coeff_zero] at hs
  simpa only[Algebra.smul_def] using hs
 exact(mul_eq_zero.mp ((hp i).symm.trans (by rw[hp0,map_zero]))).resolve_left hd
end Fresh
end Aster71
end
end
/- AsterFraction71 -/
section
/-! Extending a tangent derivation along a map to the fraction field
of the quotient. Use explicit quotient-rule witnesses. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open scoped Classical
variable{R E F:Type} [CommRing R][Field E][Field F]
 {φ:R →+* F}{D:Derivation ℤ R R}
def Fractions(φ:R →+* F):Prop:=
 ∀x, ∃a b,φ b≠0∧φ a=x*φ b
def DifferentialAt(φ:R →+* F)(D:Derivation ℤ R R)(x y:F):=
 ∃a b,φ b≠0∧φ a=x*φ b∧φ (D a)=y*φ b+x*φ (D b)
namespace DifferentialAt
variable{x y z w:F}
theorem mapped(φ:R →+* F)(D:Derivation ℤ R R)(a:R):
  DifferentialAt φ D (φ a) (φ (D a)):=
 ⟨a,1,by simp,by simp,by simp⟩
theorem exists_value(h:Fractions φ)(D:Derivation ℤ R R)(x:F):
  ∃y,DifferentialAt φ D x y:=by
 obtain⟨a,b,hb,he⟩:=h x
 refine⟨(φ (D a)-x*φ (D b))/φ b,a,b,hb,he,?_⟩
 rw[div_mul_cancel₀ _ hb,sub_add_cancel]
theorem unique(ht:Tangent D (RingHom.ker φ))
  (h:DifferentialAt φ D x y)(h':DifferentialAt φ D x z):y=z:=by
 obtain⟨a,b,hb,ha,h₁⟩:=h
 obtain⟨c,d,hd,hc,h₂⟩:=h'
 have h₀:a*d-c*b∈RingHom.ker φ:=by
  rw[RingHom.mem_ker,map_sub,map_mul,map_mul,ha,hc]
  ring
 have he:=RingHom.mem_ker.mp (ht _ h₀)
 rw[map_sub,Derivation.leibniz,Derivation.leibniz] at he
 simp only[smul_eq_mul,map_sub,map_add,map_mul,ha,hc,h₁,h₂] at he
 apply mul_left_cancel₀ hb
 apply mul_left_cancel₀ hd
 linear_combination he
theorem add(h:DifferentialAt φ D x y)(h':DifferentialAt φ D z w):
  DifferentialAt φ D (x+z) (y+w):=by
 obtain⟨a,b,hb,ha,h₁⟩:=h
 obtain⟨c,d,hd,hc,h₂⟩:=h'
 refine⟨a*d+c*b,b*d,by rw[map_mul];exact mul_ne_zero hb hd,?_,?_⟩
 · rw[map_add,map_mul,map_mul,map_mul,ha,hc];ring
 simp only[map_add,Derivation.leibniz,smul_eq_mul,map_mul,ha,hc,h₁,h₂]
 ring
theorem mul(h:DifferentialAt φ D x y)(h':DifferentialAt φ D z w):
  DifferentialAt φ D (x*z) (x*w+z*y):=by
 obtain⟨a,b,hb,ha,h₁⟩:=h
 obtain⟨c,d,hd,hc,h₂⟩:=h'
 refine⟨a*c,b*d,by rw[map_mul];exact mul_ne_zero hb hd,?_,?_⟩
 · rw[map_mul,map_mul,ha,hc];ring
 simp only[map_add,Derivation.leibniz,smul_eq_mul,map_mul,ha,hc,h₁,h₂]
 ring
end DifferentialAt
theorem Fractions.extend(h:Fractions φ)(ht:Tangent D (RingHom.ker φ)):
  ∃d:Derivation ℤ F F, ∀a,d (φ a)=φ (D a):=by
 choose g hg using DifferentialAt.exists_value h D
 let f:F →+ F:=
  { toFun:=g
    map_zero':=(hg 0).unique ht (by simpa using DifferentialAt.mapped φ D 0)
    map_add':=fun x y=>(hg _).unique ht ((hg x).add (hg y)) }
 let d:Derivation ℤ F F:=Derivation.mk' f.toIntLinearMap (fun x y=>
  (hg _).unique ht ((hg x).mul (hg y)))
 exact⟨d,fun a=>(hg _).unique ht (DifferentialAt.mapped φ D a)⟩
theorem fraction_point(P:Ideal R)(hp:P.IsPrime):
  ∃(F:Type) (_:Field F) (φ:R →+* F),P=RingHom.ker φ∧Fractions φ:=by
 let _:=hp
 let A:=R ⧸ P
 let F:=FractionRing A
 let ρ:=algebraMap A F
 refine⟨F,inferInstance,ρ.comp (Ideal.Quotient.mk P),?_,?_⟩
 · ext a
   rw[RingHom.mem_ker,RingHom.comp_apply,map_eq_zero_iff ρ (IsFractionRing.injective A F),
    Ideal.Quotient.eq_zero_iff_mem]
 intro x
 obtain⟨a,b,hb,he⟩:=IsFractionRing.div_surjective (A:=A) x
 obtain⟨u,rfl⟩:=Ideal.Quotient.mk_surjective a
 obtain⟨v,rfl⟩:=Ideal.Quotient.mk_surjective b
 have hv:ρ (Ideal.Quotient.mk P v)≠0:=
  (map_ne_zero_iff ρ (IsFractionRing.injective A F)).mpr (nonZeroDivisors.ne_zero hb)
 exact⟨u,v,hv,(div_eq_iff hv).mp he⟩
end Aster71
end
end
/- AsterSweep71 -/
section
/-! Differentiation in a moving Taylor coordinate. A polynomial is
horizontal exactly when its coefficients solve the Taylor recurrence. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial
open scoped Classical
variable{E F:Type} [Field E][Field F]{d:Derivation ℤ E E}
 {a b k m n x:ℕ}{A B P Q V W:Polynomial E}
def sweep(d:Derivation ℤ E E):Derivation ℤ (Polynomial E) (Polynomial E):=
 PolynomialModule.equivPolynomialSelf.compDer d.mapCoeffs-derivative'.restrictScalars ℤ
theorem sweep_coeff(d:Derivation ℤ E E)(P:Polynomial E)(i:ℕ):
  (sweep d P).coeff i=d (P.coeff i)-(i+1:E)*P.coeff (i+1):=by
 change (PolynomialModule.equivPolynomialSelf (d.mapCoeffs P)-derivative P).coeff i=_
 rw[coeff_sub,coeff_derivative,mul_comm]
 rfl
theorem sweep_C(d:Derivation ℤ E E)(a:E):sweep d (C a)=C (d a):=by
 ext i
 rw[sweep_coeff,coeff_C,coeff_C,coeff_C]
 split_ifs<;>simp_all
theorem sweep_X(d:Derivation ℤ E E):sweep d Polynomial.X= -1:=by
 ext i
 rw[sweep_coeff]
 cases i<;>simp[coeff_X,coeff_one]
 split<;>simp
theorem sweep_degree(d:Derivation ℤ E E)(A:Polynomial E):
  (sweep d A).natDegree≤A.natDegree:=by
 apply natDegree_le_iff_coeff_eq_zero.mpr
 intro i hi
 rw[sweep_coeff,coeff_eq_zero_of_natDegree_lt hi,
  coeff_eq_zero_of_natDegree_lt (show A.natDegree< i+1 by omega),map_zero,mul_zero,sub_zero]
theorem sweep_last(d:Derivation ℤ E E)(A:Polynomial E):
  (sweep d A).coeff A.natDegree=d A.leadingCoeff:=by
 rw[sweep_coeff,coeff_eq_zero_of_natDegree_lt (lt_add_one A.natDegree),mul_zero,sub_zero]
 rfl
def Horizontal(d:Derivation ℤ E E)(n:ℕ)(A:Polynomial E):=
 Polynomial.X^n∣sweep d A
namespace Horizontal
theorem of_zero(h:sweep d A=0):Horizontal d n A:=by rw[Horizontal,h];exact dvd_zero _
theorem mono(h:Horizontal d n A)(hm:m≤n):Horizontal d m A:=
 (pow_dvd_pow _ hm).trans h
theorem add(h:Horizontal d n A)(h':Horizontal d n B):Horizontal d n (A+B):=by
 rw[Horizontal,map_add];exact dvd_add h h'
theorem sub(h:Horizontal d n A)(h':Horizontal d n B):Horizontal d n (A-B):=by
 rw[Horizontal,map_sub];exact dvd_sub h h'
theorem mul(h:Horizontal d n A)(h':Horizontal d n B):Horizontal d n (A*B):=by
 rw[Horizontal,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
 exact dvd_add (dvd_mul_of_dvd_right h' _) (dvd_mul_of_dvd_right h _)
theorem drop(h:Polynomial.X^(n+1)∣A):Horizontal d n A:=by
 rw[Horizontal,Polynomial.X_pow_dvd_iff]
 rw[Polynomial.X_pow_dvd_iff] at h
 intro i hi
 rw[sweep_coeff,h i (by omega),h (i+1) (by omega),map_zero,mul_zero,sub_zero]
theorem recurrence:Horizontal d n A↔
  ∀i<n,d (A.coeff i)=(i+1:E)*A.coeff (i+1):=by
 simp only[Horizontal,Polynomial.X_pow_dvd_iff,sweep_coeff,sub_eq_zero]
theorem extend_order(h:Horizontal d n A)(h₀:A.coeff 0=0)
  (hc:∀i<n,(i+1:E)≠0):Polynomial.X^(n+1)∣A:=by
 apply Polynomial.X_pow_dvd_iff.mpr
 intro i hi
 induction i with
 | zero=>exact h₀
 | succ i ih=>
  exact(mul_eq_zero.mp (((recurrence.mp h _ (by omega)).symm).trans
   (by rw[ih (by omega),map_zero]))).resolve_left (hc i (by omega))
end Horizontal
end Aster71
end
end
/- AsterHorizontal71 -/
section
/-! A single singular shifted determinant on an invariant component
already produces a coprime rational trajectory. Differentiating the
rectangular kernel replaces a separate Wronskian criterion. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial
open scoped Classical
variable{E F:Type} [Field E][Field F]{d:Derivation ℤ E E}
 {a b k m n x:ℕ}{A B P Q V W:Polynomial E}
theorem square_primitive(h:Approx V W k b A B)
  (hv:¬ Polynomial.X∣V)(hw:¬ Polynomial.X∣W):
  ∃x,k≤x∧x<b∧Nonempty (Primitive V W k x (2*x+2)):=by
 obtain⟨hl,hm⟩:=h.nonzero hv hw
 obtain⟨L,P,Q,hL,hP,hQ,hcop,rfl,rfl⟩:=coprime_pair hl hm
 obtain⟨_,ha,hb,hc⟩:=h
 rw[natDegree_mul hL hP] at ha
 rw[natDegree_mul hL hQ] at hb
 let x:=max (P.natDegree-k) (Q.natDegree+k)
 have hx:x=max (P.natDegree-k) (Q.natDegree+k):=rfl
 refine⟨x,by omega,by omega,⟨⟨P,Q,hP,hQ,hcop,by omega,by omega,by omega,?_⟩⟩⟩
 apply order_cancel_degree hL (by clear * - ha hb; omega:L.natDegree+(2*x+2)≤2*b)
 rwa[show L*(V*P+W*Q)=V*(L*P)+W*(L*Q) by ring]
namespace Primitive
variable(p:Primitive V W k x (2*x+2))
theorem scalar_sweep(hv:¬ Polynomial.X∣V)
  (h₁:Horizontal d (2*x+1) V)(h₂:Horizontal d (2*x+1) W):
  ∃z:E,sweep d p.A=C z*p.A∧sweep d p.B=C z*p.B:=by
 obtain⟨L,hL,hA,hB⟩:=(p.kernel (L:=sweep d p.A) (M:=sweep d p.B) (k:=1)
  hv (by omega) Dp).mp (by
   refine⟨(sweep_degree _ _).trans_lt (Nat.lt_succ_of_le p.capA),
    (Nat.add_le_add_right (sweep_degree _ _) _).trans_lt (Nat.lt_succ_of_le p.capB),?_⟩
   have hh:=Horizontal.drop (d:=d) (n:=2*x+1) p.contact
   have hh':=dvd_add (dvd_mul_of_dvd_right h₁ p.A) (dvd_mul_of_dvd_right h₂ p.B)
   have ht:=dvd_sub hh hh'
   rw[map_add,Derivation.leibniz,Derivation.leibniz] at ht
   simp only[smul_eq_mul] at ht
   convert ht using 1
   ring)
 have he:=eq_C_of_natDegree_eq_zero (show L.natDegree=0 by omega)
 exact⟨L.coeff 0,by rw[←he,hA],by rw[←he,hB]⟩
include p in
theorem normalized(hv:¬ Polynomial.X∣V)
  (h₁:Horizontal d (2*x+1) V)(h₂:Horizontal d (2*x+1) W):
  ∃q:Primitive V W k x (2*x+2),sweep d q.A=0∧sweep d q.B=0:=by
 obtain⟨z,hA,hB⟩:=p.scalar_sweep hv h₁ h₂
 let a:=p.A.leadingCoeff
 have ha:a≠0:=leadingCoeff_ne_zero.mpr p.nonzeroA
 have h₀:d a=z*a:=by
  rw[show a=p.A.leadingCoeff from rfl,←sweep_last,hA,coeff_C_mul]
  rfl
 have hi:d a⁻¹+a⁻¹*z=0:=by
  have ht:=d.leibniz a a⁻¹
  rw[mul_inv_cancel₀ ha,Derivation.map_one_eq_zero,h₀,smul_eq_mul,smul_eq_mul] at ht
  apply mul_left_cancel₀ ha
  rw[mul_zero]
  linear_combination -ht
 have norm {T:Polynomial E} (hT:sweep d T=C z*T):
   sweep d (C a⁻¹*T)=0:=by
  rw[Derivation.leibniz,hT,sweep_C,smul_eq_mul,smul_eq_mul]
  calc
   _=C (d a⁻¹+a⁻¹*z)*T:=by rw[map_add,map_mul];ring
   _=0:=by rw[hi,map_zero,zero_mul]
 have he:C a⁻¹*C a=1:=by rw[←map_mul,inv_mul_cancel₀ ha,map_one]
 have hu:C a⁻¹≠(0:Polynomial E):=left_ne_zero_of_mul_eq_one he
 have hcop:IsCoprime (C a⁻¹*p.A) (C a⁻¹*p.B):=by
  obtain⟨L,M,h⟩:=p.gcd
  refine⟨C a*L,C a*M,?_⟩
  calc
   _=(C a⁻¹*C a)*(L*p.A+M*p.B):=by ring
   _=1:=by rw[he,h,one_mul]
 have hd (T:Polynomial E):(C a⁻¹*T).natDegree=T.natDegree:=
  natDegree_C_mul (inv_ne_zero ha)
 refine⟨⟨_,_,mul_ne_zero hu p.nonzeroA,mul_ne_zero hu p.nonzeroB,hcop,
  (hd _).trans_le p.capA,by rw[hd];exact p.capB,by rw[hd,hd];exact p.full,?_⟩,
  norm hA,norm hB⟩
 rw[show V*(C a⁻¹*p.A)+W*(C a⁻¹*p.B)=C a⁻¹*(V*p.A+W*p.B) by ring]
 exact dvd_mul_of_dvd_right p.contact _
end Primitive
end Aster71
end
end
/- AsterCenter71 -/
section
/-! Horizontal Taylor polynomials are translates of polynomials over the
constant field. In degree below the characteristic, specialization at
the moving center is injective on such polynomials. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial
open scoped Classical
variable{E F:Type} [Field E][Field F]{d:Derivation ℤ E E}
 {a b k m n x:ℕ}{A B P Q V W:Polynomial E}
variable{u:E}
def coeffDer(d:Derivation ℤ E E):Derivation ℤ (Polynomial E) (Polynomial E):=
 PolynomialModule.equivPolynomialSelf.compDer d.mapCoeffs
theorem coeffDer_coeff(d:Derivation ℤ E E)(P:Polynomial E)(i:ℕ):
  (coeffDer d P).coeff i=d (P.coeff i):=rfl
theorem coeffDer_C(d:Derivation ℤ E E)(a:E):
  coeffDer d (C a)=C (d a):=by
 ext i;rw[coeffDer_coeff,coeff_C,coeff_C];split<;>simp
theorem translate_sweep(hu:d u=1)(P:Polynomial E):
  sweep d (taylor u P)=taylor u (coeffDer d P):=by
 induction P using Polynomial.induction_on' with
 | add p q hp hq=>rw[map_add _ p q,map_add,hp,hq,map_add,map_add]
 | monomial n a=>
  induction n with
  | zero=>
   rw[←C_mul_X_pow_eq_monomial,pow_zero,mul_one,taylor_C,sweep_C,coeffDer_C,taylor_C]
  | succ n ih=>
   have hX:coeffDer d Polynomial.X=0:=by
    ext i;rw[coeffDer_coeff,coeff_X];split<;>simp
   rw[mono_next,taylor_mul,Derivation.leibniz,Derivation.leibniz,
    smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,ih,hX,
    taylor_X,map_add _ Polynomial.X,sweep_X,sweep_C,hu,map_one,neg_add_cancel,
    mul_zero,zero_add,mul_zero,zero_add,taylor_mul,taylor_X]
theorem sweep_back(hu:d u=1)(hp:sweep d P=0):
  coeffDer d (taylor (-u) P)=0:=by
 have hh:=translate_sweep hu (taylor (-u) P)
 rw[taylor_taylor,add_neg_cancel,taylor_zero,hp] at hh
 have he:=congrArg (taylor (-u)) hh.symm
 rwa[taylor_taylor,neg_add_cancel,taylor_zero,map_zero] at he
theorem const_zero(hu:d u=1)(hp:coeffDer d P=0)
  (hc:∀i<P.natDegree,(i+1:E)≠0)(he:eval u P=0):P=0:=by
 have hh:Horizontal d P.natDegree (taylor u P):=
  Horizontal.of_zero (by rw[translate_sweep hu,hp,map_zero])
 have h0:(taylor u P).coeff 0=0:=by rw[coeff_zero_eq_eval_zero,taylor_eval,zero_add,he]
 have hs:(taylor u P).natDegree<P.natDegree+1:=by rw[natDegree_taylor];omega
 have h:=small_power hs (hh.extend_order h0 hc)
 have he:=congrArg (taylor (-u)) h
 rwa[taylor_taylor,neg_add_cancel,taylor_zero,map_zero] at he
theorem coeffDer_map(φ:F →+* E)(hd:∀x,d (φ x)=0)(p:Polynomial F):
  coeffDer d (p.map φ)=0:=by
 ext i;rw[coeffDer_coeff,coeff_map,hd,coeff_zero]
end Aster71
end
end
/- AsterFreshBase71 -/
section
/-! Derivations in the two rational function fields. -/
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
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
def NaturalDeriv(k:Type)[Field k][Algebra (Polynomial k) E]
  (d:Derivation ℤ E E):=
 ∀p:Polynomial k,d (algebraMap (Polynomial k) E p)=algebraMap (Polynomial k) E (derivative p)
theorem fractions_field(k E:Type)[Field k][Field E][Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E]:Fractions (algebraMap (Polynomial k) E):=by
 intro z
 obtain⟨p,q,hq,h⟩:=IsFractionRing.div_surjective (Polynomial k) z
 have hn:algebraMap (Polynomial k) E q≠0:=
  (map_ne_zero_iff _ (IsFractionRing.injective ..)).mpr (nonZeroDivisors.ne_zero hq)
 exact⟨p,q,hn,(div_eq_iff hn).mp h⟩
theorem natural_exists(k E:Type)[Field k][Field E][Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E]:∃d:Derivation ℤ E E,NaturalDeriv k d:=by
 let D:Derivation ℤ (Polynomial k) (Polynomial k):=derivative'.restrictScalars ℤ
 apply(fractions_field k E).extend (D:=D)
 intro f hf
 have h0:=IsFractionRing.injective (Polynomial k) E
  ((RingHom.mem_ker.mp hf).trans (map_zero _).symm)
 rw[h0,map_zero]
 exact zero_mem _
theorem NaturalDeriv.var(h:NaturalDeriv k d):d (ν Polynomial.X)=1:=by
 rw[h,derivative_X,map_one]
theorem NaturalDeriv.constant(h:NaturalDeriv k d)(a:k):
  d (lifted E a)=0:=by
 change d (ν (C a))=0
 rw[h,derivative_C,map_zero]
variable[Algebra k F]
def freshMap(k E F H:Type)[Field k][Field E][Field F][Field H]
  [Algebra k F][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
  [Algebra (Polynomial F) H][IsFractionRing (Polynomial F) H]:E →+* H:=
 IsFractionRing.lift (g:=(algebraMap (Polynomial F) H).comp (mapRingHom (algebraMap k F)))
  ((IsFractionRing.injective ..).comp (Polynomial.map_injective _ (algebraMap k F).injective))
theorem freshMap_apply(p:Polynomial k):
  freshMap k E F H (ν p)=κ (p.map (algebraMap k F)):=
 IsFractionRing.lift_algebraMap _ p
variable[Algebra E H]
theorem Fresh.deriv(h:Fresh k F E H)
  (he:NaturalDeriv k d)(hf:NaturalDeriv F δ)(a:E):
  δ (algebraMap E H a)=algebraMap E H (d a):=by
 let f:=algebraMap E H
 have hp (p:Polynomial k):δ (f (ν p))=f (d (ν p)):=by
  unfold f
  rw[he,h,h,hf,derivative_map]
 obtain⟨p,q,hq,h'⟩:=fractions_field k E a
 apply mul_left_cancel₀ ((map_ne_zero_iff f f.injective).mpr hq)
 have hh:=hp p
 rw[h',map_mul,Derivation.leibniz,Derivation.leibniz,hp q,map_add,
  smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,map_mul,map_mul] at hh
 exact add_left_cancel hh
end Aster71
end
end
/- AsterSpecial71 -/
section
/-! Specialization of regular rational functions from the independent center. -/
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
def Same(v x:F)(a:H):=
 ∃p q:Polynomial F,eval v q≠0∧eval v p=x*eval v q∧κ p=a*κ q
theorem Same.add(h:Same v x a)(g:Same v y b):Same v (x+y) (a+b):=by
 obtain⟨p,q,hq,hp,hp'⟩:=h
 obtain⟨r,s,hs,hr,hr'⟩:=g
 refine⟨p*s+q*r,q*s,by rw[eval_mul];exact mul_ne_zero hq hs,?_,?_⟩
 · rw[eval_add,eval_mul,eval_mul,eval_mul,hp,hr];ring
 · rw[map_add,map_mul,map_mul,map_mul,hp',hr'];ring
theorem Same.mul(h:Same v x a)(g:Same v y b):Same v (x*y) (a*b):=by
 obtain⟨p,q,hq,hp,hp'⟩:=h
 obtain⟨r,s,hs,hr,hr'⟩:=g
 refine⟨p*r,q*s,by rw[eval_mul];exact mul_ne_zero hq hs,?_,?_⟩
 · rw[eval_mul,eval_mul,hp,hr];ring
 · rw[map_mul,map_mul,hp',hr'];ring
theorem Same.zero(h:Same v x a)(ha:a=0):x=0:=by
 subst a
 obtain⟨p,q,hq,hp,hp'⟩:=h
 rw[zero_mul] at hp'
 have he:=(map_eq_zero_iff κ (IsFractionRing.injective ..)).mp hp'
 rw[he,eval_zero] at hp
 exact(mul_eq_zero.mp hp.symm).resolve_right hq
theorem same_map(ρ:E →+* F)[Algebra k F]
  (hc:∀a:k,ρ (lifted E a)=algebraMap k F a)
  (p:Polynomial k):
  eval (ρ (ν Polynomial.X)) (p.map (algebraMap k F))=ρ (ν p):=by
 induction p using Polynomial.induction_on' with
 | add p q hp hq=>
  rw[Polynomial.map_add,eval_add,hp,hq,map_add,map_add]
 | monomial n a=>
  rw[←C_mul_X_pow_eq_monomial,Polynomial.map_mul,map_C,Polynomial.map_pow,
   map_X,eval_mul,eval_C,eval_X_pow,map_mul,map_mul,map_pow,map_pow,←hc]
  rfl
variable[Algebra k F][Algebra E H]
theorem Fresh.same(h:Fresh k F E H)(ρ:E →+* F)
  (hc:∀a:k,ρ (lifted E a)=algebraMap k F a)(w:E):
  Same (ρ (ν Polynomial.X)) (ρ w) (algebraMap E H w):=by
 obtain⟨p,q,hq,he⟩:=fractions_field k E w
 refine⟨p.map (algebraMap k F),q.map (algebraMap k F),?_,?_,?_⟩
 · rw[same_map ρ hc]
   exact(map_ne_zero_iff _ ρ.injective).mpr hq
 · rw[same_map ρ hc,same_map ρ hc,he,map_mul]
 · rw[←h,←h,he,map_mul]
theorem same_polynomial(hc:∀a,Same v (φ (MvPolynomial.C a)) (ψ (MvPolynomial.C a)))
  (hv:∀i,Same v (φ (MvPolynomial.X i)) (ψ (MvPolynomial.X i)))(p:MvPolynomial σ E):
  Same v (φ p) (ψ p):=by
 induction p using MvPolynomial.induction_on with
 | C a=>exact hc a
 | add _ _ h g=>rw[map_add,map_add];exact h.add g
 | mul_X _ i h=>rw[map_mul,map_mul];exact h.mul (hv i)
theorem same_prime(hc:∀a,Same v (φ (MvPolynomial.C a)) (ψ (MvPolynomial.C a)))
  (hv:∀i,Same v (φ (MvPolynomial.X i)) (ψ (MvPolynomial.X i))):
  RingHom.ker ψ≤RingHom.ker φ:=
 fun p hp=>(same_polynomial hc hv p).zero hp
end Aster71
end
end
/- AsterMinor71 -/
section
/-! A common multiplier for all complementary minors of a shifted pair. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Matrix Polynomial Finset Koala73.Geometry
open scoped Classical
variable{E F σ:Type} [Field E][Field F]{D:MvPolynomial σ E}
 {P Q:Polynomial (MvPolynomial σ E)}{V W A B:Polynomial F}
 {d x k a b m n t r c s:ℕ}{w:σ→ℕ}
 {φ:MvPolynomial σ E →+* F}{ρ:E →+* F}
 {e:(Fin m ⊕ Fin k) ≃ Col a b}
theorem price_pad{I:Type} [Fintype I][DecidableEq I]
  {M:Matrix I I (MvPolynomial σ E)}{l q:ℕ}
  (u v h:I→ℕ)
  (hh:∀i j,Priced w c (h i) (u i) (v j) (M i j))
  (hu:l+(∑i,u i)≤r + ∑i,v i)(ht:(∑i,h i)≤q)
  (hD:WeightCap w c D):
  WeightCap w (r*c+q) (D^l*M.det):=by
 rw[det_apply',mul_sum]
 refine WeightCap.sum fun π _=> ?_
 rw[←map_intCast (MvPolynomial.C (σ:=σ) (R:=E)),mul_left_comm]
 refine WeightCap.scal ?_ _
 by_cases he: ∏i,M (π i) i=0
 · rw[he,mul_zero]
   exact WeightCap.zero
 have hc (i:I):=hh (π i) i (prod_ne_zero_iff.mp he i (mem_univ i))
 apply((hD.pow l).mul (WeightCap.prod (fun i _=>(hc i).2))).mono
 rw[sum_add_distrib,←sum_mul,Equiv.sum_comp π h,←add_assoc,←add_mul]
 refine Nat.add_le_add (Nat.mul_le_mul_right c ?_) ht
 have hu':l+((∑i,(u (π i)-v i))+(∑i,v i))≤r + ∑i,v i:=by
  rw[←sum_add_distrib]
  simp_rw [fun i=>Nat.sub_add_cancel (hc i).1]
  rwa[Equiv.sum_comp π u]
 omega
def chooseRows(E:Type)[CommRing E](f:Fin k→ Col a b):=
 (1:Matrix (Col a b) (Col a b) E).submatrix f id
theorem chooseRows_map{R S:Type} [CommRing R][CommRing S]
  (η:R →+* S)(f:Fin k→ Col a b):
  (chooseRows R f).map η=chooseRows S f:=by
 ext i j:1
 simp[chooseRows,Matrix.one_apply]
theorem chooseRows_mul{R:Type} [CommRing R]
  (f:Fin k→ Col a b)(M:Matrix (Col a b) (Fin k) R):
  (chooseRows R f)*M=M.submatrix f id:=by
 ext i j:1
 change ((1:Matrix (Col a b) (Col a b) R)*M) (f i) j=M (f i) j
 exact congrArg (fun N:Matrix (Col a b) (Fin k) R=>N (f i) j) (Matrix.one_mul M)
theorem chooseRows_scale{R:Type} [CommRing R](e:(Fin m ⊕ Fin k) ≃ Col a b)
  (D:R)(P Q:Polynomial R)(f:Fin k→ Col a b):
  D^baseWeight a b*stackDet e (tableau P Q a b m) (chooseRows R f) =
  D^(∑i,index (f i))*stackDet e (panel D P Q a b m) (chooseRows R f):=by
 let g:Fin m ⊕ Fin k→R:=Sum.elim (fun _=>1) (fun i=>D^index (f i))
 let h:Fin m ⊕ Fin k→R:=fun i=>D^index (e i)
 have hg:D^(∑i,index (f i))= ∏i,g i:=by
  simp[g,Fintype.prod_sum_type,prod_pow_eq_pow_sum]
 have hh:D^baseWeight a b= ∏i,h i:=by
  unfold h baseWeight
  rw[prod_pow_eq_pow_sum,Equiv.sum_comp e index]
 rw[hh,hg,stackDet,stackDet,←det_mul_row,←det_mul_column]
 congr 1
 ext i j
 cases i with
 | inl i=>
  change D^index (e j)*shiftRow P Q i (e j)=1*(D^index (e j)*shiftRow P Q i (e j))
  rw[one_mul]
 | inr i=>
  change D^index (e j)*chooseRows R f i (e j)=D^index (f i)*chooseRows R f i (e j)
  simp only[chooseRows,submatrix_apply,id_eq,Matrix.one_apply]
  split_ifs with he
  · rw[he]
  · rw[mul_zero,mul_zero]
theorem Budget.minor(h:Budget w c s n P Q)(hD:WeightCap w c D)
  (e:(Fin m ⊕ Fin k) ≃ Col a b)(f:Fin k→ Col a b)
  (ha:a=x+d+k)(hb:b+d=x+k)(hm:m=2*x+k)(hd:d≤x)(hn:m≤n)
  (hf:(∑i,index (f i))≤tailWeight t k):
  WeightCap w (tariff d x k t*c+m*s)
   (D^(tailWeight t k - ∑i,index (f i)) *
    stackDet e (tableau P Q a b m) (chooseRows _ f)):=by
 let L:Fin m ⊕ Fin k→ℕ:=Sum.elim Fin.val (fun i=>index (f i))
 let J:Fin m ⊕ Fin k→ℕ:=Sum.elim (fun _=>s) (fun _=>0)
 refine price_pad L (fun i=>index (e i)) J ?_ ?_ ?_ hD
 · rintro (i|i) j
   · exact h.row (i.isLt.trans_le hn) (e j)
   · change Priced w c 0 (index (f i)) (index (e j)) (chooseRows _ f i (e j))
     simp only[chooseRows,submatrix_apply,id_eq,Matrix.one_apply]
     split_ifs with he
     · rw[he]
       exact fun _=>⟨le_rfl,WeightCap.one.mono (Nat.zero_le _)⟩
     · exact fun h=>(h rfl).elim
 · rw[Equiv.sum_comp e index,Fintype.sum_sum_type]
   change _+(ladder m+(∑i,index (f i)))≤_+baseWeight a b
   have:=price_identity ha hb hm hd t
   omega
 · simp[J,Fintype.sum_sum_type]
end Aster71
end
end
/- AsterPlate71 -/
section
/-! All rectangular completions share the same normalization of their output. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Matrix Polynomial Finset Koala73.Geometry
open scoped Classical
variable{E F σ:Type} [Field E][Field F]{D:MvPolynomial σ E}
 {P Q:Polynomial (MvPolynomial σ E)}{V W A B:Polynomial F}
 {d x k a b m n t r c s:ℕ}{w:σ→ℕ}
 {φ:MvPolynomial σ E →+* F}{ρ:E →+* F}
 {e:(Fin m ⊕ Fin k) ≃ Col a b}
theorem shift_limit(ha:A.natDegree≤t)(hb:B.natDegree≤t)
  {f:Fin k→ Col a b}(hf:tailWeight t k<(∑i,index (f i))):
  (chooseRows F f*shifts A B a b k).det=0:=by
 rw[chooseRows_mul,det_apply']
 refine sum_eq_zero fun π _=> ?_
 suffices H: ∏i,(shifts A B a b k) (f (π i)) i=0 from (mul_eq_zero_of_right _ H)
 by_contra he
 have hi (i:Fin k):index (f (π i))≤t+i.val:=by
  have hn:=prod_ne_zero_iff.mp he i (mem_univ i)
  by_contra! h
  apply hn
  cases hj:f (π i) with
  | inl j=>
   rw[hj] at h
   change (A*Polynomial.X^i.val).coeff j=0
   exact coeff_eq_zero_of_natDegree_lt (natDegree_mul_le.trans_lt
    (by rw[natDegree_X_pow];exact(Nat.add_le_add_right ha _).trans_lt h))
  | inr j=>
   rw[hj] at h
   change (B*Polynomial.X^i.val).coeff j=0
   exact coeff_eq_zero_of_natDegree_lt (natDegree_mul_le.trans_lt
    (by rw[natDegree_X_pow];exact(Nat.add_le_add_right hb _).trans_lt h))
 apply hf.not_ge
 have h:=sum_le_sum (s:=univ) (fun i _=>hi i)
 rw[Equiv.sum_comp π (fun i=>index (f i)),sum_add_distrib] at h
 simpa only[sum_const,card_univ,Fintype.card_fin,smul_eq_mul,tailWeight,ladder] using h
def Fits(φ:MvPolynomial σ E →+* F)(w:σ→ℕ)(m:ℕ)(v:F):=
 ∃g,WeightCap w m g∧φ g=v
theorem Fits.zero:Fits φ w m 0:=⟨0,WeightCap.zero,map_zero _⟩
theorem Fits.sum{ι:Type}{S:Finset ι}{v:ι→F}
  (h:∀i∈S,Fits φ w m (v i)):Fits φ w m (∑i∈S,v i):=by
 choose! g hc he using h
 exact⟨_,WeightCap.sum hc,by rw[map_sum];exact sum_congr rfl he⟩
theorem Fits.scal{v:F}(h:Fits φ w m v)(hc:∀y,φ (MvPolynomial.C y)=ρ y)
  (z:E):Fits φ w m (ρ z*v):=by
 obtain⟨g,hg,rfl⟩:=h
 exact⟨_,hg.scal z,by rw[map_mul,hc]⟩
namespace Common
variable(H:Common φ ρ e D P Q A B)
include H
theorem minor(h:Budget w c s n P Q)(hD:WeightCap w c D)
  (ha:a=x+d+k)(hb:b+d=x+k)(hm:m=2*x+k)(hd:d≤x)(hn:m≤n)
  (f:Fin k→ Col a b):
  Fits φ w (tariff d x k (x+d)*c+m*s)
   (((φ D)^baseWeight a b)⁻¹*((φ D)^tailWeight (x+d) k *
    φ (stackDet e (panel D P Q a b m) (chooseRows _ f)))):=by
 rcases le_or_gt (∑i,index (f i)) (tailWeight (x+d) k) with hf|hf
 · refine⟨_,h.minor hD e f ha hb hm hd hn hf,?_⟩
   apply mul_left_cancel₀ (pow_ne_zero (baseWeight a b) H.unit)
   rw[mul_inv_cancel_left₀ (pow_ne_zero _ H.unit)]
   rw[←map_pow,←map_mul,←map_pow,←map_mul]
   apply congrArg φ
   rw[mul_left_comm,chooseRows_scale,←mul_assoc,←pow_add,Nat.sub_add_cancel hf]
 have hc:=H.mul (chooseRows E f)
 rw[chooseRows_map,chooseRows_map,shift_limit (A:=A) (B:=B)
  (by have:=H.capA;omega) (by have:=H.capB;omega) hf,mul_zero] at hc
 rw[hc,mul_zero,mul_zero]
 exact Fits.zero
theorem all(h:Budget w c s n P Q)(hD:WeightCap w c D)
  (ha:a=x+d+k)(hb:b+d=x+k)(hm:m=2*x+k)(hd:d≤x)(hn:m≤n)
  (N:Matrix (Fin k) (Col a b) E):
  Fits φ w (tariff d x k (x+d)*c+m*s)
   ((((φ D)^baseWeight a b)⁻¹*(φ D)^tailWeight (x+d) k*H.c) *
    (N.map ρ*shifts A B a b k).det):=by
 rw[mul_assoc,mul_assoc,←H.mul,←Matrix.mul_one (N.map MvPolynomial.C),
  stack_sum,map_sum,mul_sum,mul_sum]
 refine Fits.sum fun f _=> ?_
 have hh:=(H.minor h hD ha hb hm hd hn f).scal H.coeff (∏i,N i (f i))
 rw[map_mul,map_prod]
 simp_rw [Matrix.map_apply,H.coeff]
 rw[map_prod] at hh
 rw[mul_left_comm ((φ D)^tailWeight (x+d) k),mul_left_comm (((φ D)^baseWeight a b)⁻¹)]
 exact hh
end Common
end Aster71
end
end
/- AsterVander71 -/
section
/-! Distinct evaluations recover degree-k products in the two blocks independently. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Matrix Polynomial Finset Koala73.Geometry
open scoped Classical
variable{E F σ:Type} [Field E][Field F]{D:MvPolynomial σ E}
 {P Q:Polynomial (MvPolynomial σ E)}{V W A B:Polynomial F}
 {d x k a b m n t r c s:ℕ}{w:σ→ℕ}
 {φ:MvPolynomial σ E →+* F}{ρ:E →+* F}
 {e:(Fin m ⊕ Fin k) ≃ Col a b}
def readRow(u:Fin k→E)(y:Fin k→Bool)(a b:ℕ):Matrix (Fin k) (Col a b) E:=
 Matrix.of fun i j=>eval (u i) (pairColumns (if y i then 1 else 0) (if y i then 0 else 1) j)
theorem readRow_mul(ha:A.natDegree+k≤a)(hb:B.natDegree+k≤b)
  (u:Fin k→E)(y:Fin k→Bool)(ρ:E →+* F)(i j:Fin k):
  ((readRow u y a b).map ρ*shifts A B a b k) i j =
   eval (ρ (u i)) (if y i then A else B)*ρ (u i^j.val):=by
 let U:Polynomial F:=if y i then 1 else 0
 let V:Polynomial F:=if y i then 0 else 1
 let L:=fun i:Fin k=>leval (ρ (u i))
 have hrow (l:Col a b):
   (readRow u y a b).map ρ i l=completion U V L a b i l:=by
  change ρ (eval (u i) (pairColumns _ _ l))=eval (ρ (u i)) (pairColumns U V l)
  cases l<;>cases hy:y i<;>simp[pairColumns,U,V,hy]
 rw[Matrix.mul_apply]
 simp_rw [hrow]
 rw[←Matrix.mul_apply,completion_mul A B U V L ha hb i j]
 change eval _ _=_
 cases hy:y i<;>simp[U,V,hy]
theorem readRow_det(ha:A.natDegree+k≤a)(hb:B.natDegree+k≤b)
  (u:Fin k→E)(y:Fin k→Bool)(ρ:E →+* F):
  ((readRow u y a b).map ρ*shifts A B a b k).det =
   (∏i,eval (ρ (u i)) (if y i then A else B))*ρ (vandermonde u).det:=by
 rw[RingHom.map_det,←det_mul_column]
 congr 1
 ext i j
 exact readRow_mul ha hb u y ρ i j
theorem Common.evals(H:Common φ ρ e D P Q A B)
  (h:Budget w c s n P Q)(hD:WeightCap w c D)
  (ha:a=x+d+k)(hb:b+d=x+k)(hm:m=2*x+k)(hd:d≤x)(hn:m≤n)
  (u:Fin k→E)(hu:Function.Injective u)(y:Fin k→Bool):
  Fits φ w (tariff d x k (x+d)*c+m*s)
   ((((φ D)^baseWeight a b)⁻¹*(φ D)^tailWeight (x+d) k*H.c) *
    ∏i,eval (ρ (u i)) (if y i then A else B)):=by
 have hh:=(H.all h hD ha hb hm hd hn (readRow u y a b)).scal H.coeff
  (vandermonde u).det⁻¹
 rw[readRow_det H.capA H.capB,map_inv₀,←mul_assoc _ _ (ρ (vandermonde u).det),
  mul_left_comm,inv_mul_cancel₀
   ((map_ne_zero_iff _ ρ.injective).mpr (det_vandermonde_ne_zero_iff.mpr hu)),mul_one] at hh
 exact hh
end Aster71
end
end
end
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace Aster71.Tickets
variable{a b c s e f k:ℕ}
/-- The extra cap is on the sum of the two highest jet exponents.
Only a double or a triple can require one unit of this cap. -/
def pairedGain(a b c s e f:ℕ):=
 let r:=min e f
 min (gain a b c s r)
  (min (min (a+f+r) (s+f+r)) ((2*s+b+f+r)/2))
theorem paired_slots(h:Fits a b c s (min e f) k)
  (hA:k≤a+f+min e f)(hS:k≤ s+f+min e f)
  (hB:2*k≤2*s+b+f+min e f):
  ∃j n l u,j≤e∧j+n≤f∧Reserve a b c s k j n l u:=by
 obtain⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩:=h
 let j:=min (min e f) (k/3)
 have hj:j≤e:=by unfold j;omega
 have hf:j≤f:=by unfold j;omega
 have hg:3*j≤k:=by unfold j;omega
 have ha:k≤2*a+j:=by unfold j;omega
 have hs:k≤2*s+j:=by unfold j;omega
 have hb:k≤ s+b+j:=by unfold j;clear * - h₆ h₇ hg; omega
 have hc:3*k≤4*s+2*b+j:=by unfold j;omega
 have hx:k≤a+f+j:=by unfold j;omega
 have hy:k≤ s+f+j:=by unfold j;omega
 have hz:2*k≤2*s+b+f+j:=by unfold j;clear * - hB h₈ hg hc; omega
 let n:=min ((k-3*j)/2) (f-j)
 let l:=k-3*j-2*n
 let u:=k-s
 refine⟨j,n,l,u,hj,by unfold n;omega,?_⟩
 constructor<;>simp only[u,l,n]<;>omega
theorem paired_gain_ok(a b c s e f:ℕ):
  ∃j n l u,j≤e∧j+n≤f∧Reserve a b c s (pairedGain a b c s e f) j n l u:=by
 apply paired_slots
 · have ho:pairedGain a b c s e f≤gain a b c s (min e f):=min_le_left ..
   obtain⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩:=gain_fits a b c s (min e f)
   constructor<;>omega
 all_goals unfold pairedGain;dsimp only;omega
end Aster71.Tickets
end
section
set_option linter.all false
set_option Elab.async false
section JetPrelude
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000
noncomputable section
namespace Koala73.Pivot7101
open Finset
variable{m W a b c d i j h k s:ℕ}
variable{R:Type*} [CommRing R]
namespace Jet
variable(J:Jet R)
inductive JointNarrow(l r e H extraCap:ℕ):R→ Prop where
 | base (h a b c d:ℕ) (hl:l≤b+2*c+3*d) (hr:b+2*c+3*d≤r)
   (he:l=b+2*c+3*d→e≤c)(hz:d≤H)(hp:c+d≤extraCap):JointNarrow l r e H extraCap (J.raw h a b c d)
 | zero:JointNarrow l r e H extraCap 0
 | add {x y:R}:JointNarrow l r e H extraCap x→JointNarrow l r e H extraCap y→JointNarrow l r e H extraCap (x+y)
 | sub {x y:R}:JointNarrow l r e H extraCap x→JointNarrow l r e H extraCap y→JointNarrow l r e H extraCap (x-y)
variable{J}{l r e l' r' e' H H' extraCap extraCap':ℕ}{x y:R}
theorem JointNarrow.mul(hx:J.JointNarrow l r e H extraCap x)(hy:J.JointNarrow l' r' e' H' extraCap' y):
  J.JointNarrow (l+l') (r+r') (e+e') (H+H') (extraCap+extraCap') (x*y):=by
 induction hx with
 | zero=>rw[zero_mul];exact .zero
 | add _ _ hx hy=>rw[add_mul];exact .add hx hy
 | sub _ _ hx hy=>rw[sub_mul];exact .sub hx hy
 | base h a b c d h₁ h₂ h₃ h₇ h₉=>
  induction hy with
  | zero=>rw[mul_zero];exact .zero
  | add _ _ hx hy=>rw[mul_add];exact .add hx hy
  | sub _ _ hx hy=>rw[mul_sub];exact .sub hx hy
  | base k p q s u h₄ h₅ h₆ h₈ h₀=>
   rw[raw_mul]
   exact .base _ _ _ _ _ (by omega) (by omega) (by clear * - h₁ h₃ h₄ h₆; omega) (by omega) (by omega)
theorem JointNarrow.expand(hx:J.JointNarrow l r e H extraCap x)(hr:r≤r')(he:e'≤e)(hh:H≤H')(hp:extraCap≤extraCap'):
  J.JointNarrow l r' e' H' extraCap' x:=by
 induction hx with
 | zero=>exact .zero
 | add _ _ hx hy=>exact .add hx hy
 | sub _ _ hx hy=>exact .sub hx hy
 | base h a b c d h₁ h₂ h₃ h₇ h₉=>
  exact .base _ _ _ _ _ h₁ (h₂.trans hr) (fun h=>he.trans (h₃ h)) (h₇.trans hh) (h₉.trans hp)
def JointTicket(J:Jet R)(a b c s k H extraCap:ℕ):Prop:=
 ∃x,J.t^(a+k)∣x∧J.JointNarrow (b+2*c) (b+2*c+s) (c+1) H (c+extraCap) (x-J.raw 0 a b c 0)
theorem JointTicket.mul{p q v w f:ℕ}(hu:J.JointTicket a b c s k H extraCap)(hv:J.JointTicket p q v w f H' extraCap'):
  J.JointTicket (a+p) (b+q) (c+v) (s+w) (k+f) (H+H') (extraCap+extraCap'):=by
 obtain⟨x,hd,hx⟩:=hu
 obtain⟨y,hg,hy⟩:=hv
 refine⟨x*y,?_,?_⟩
 · rw[show a+p+(k+f)=a+k+(p+f) by omega,pow_add]
   exact mul_dvd_mul hd hg
 have hr:J.JointNarrow (b+2*c) (b+2*c+s) c H (c+extraCap) (J.raw 0 a b c 0):=
  .base _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
 have hq:J.JointNarrow (q+2*v) (q+2*v+w) v H' (v+extraCap') y:=by
  have ht:J.JointNarrow (q+2*v) (q+2*v+w) v H' (v+extraCap') (J.raw 0 p q v 0):=
   .base _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
  simpa only[sub_add_cancel] using (hy.expand le_rfl (Nat.le_succ _) le_rfl le_rfl).add ht
 have h₁:=hx.mul hq
 have h₂:=hr.mul hy
 rw[show c+1+v=c+(v+1) by omega] at h₁
 have h₃:=h₁.add h₂
 rw[sub_mul,mul_sub,sub_add_sub_cancel,raw_mul] at h₃
 rw[show b+q+2*(c+v)=b+2*c+(q+2*v) by omega,
  show b+2*c+(q+2*v)+(s+w)=b+2*c+s+(q+2*v+w) by omega,add_assoc c v 1,show c+v+(extraCap+extraCap')=c+extraCap+(v+extraCap') by omega]
 exact h₃
theorem JointTicket.spare(hu:J.JointTicket a b c s k H extraCap)(hs:s≤ i)(hh:H≤H')(hp:extraCap≤extraCap'):J.JointTicket a b c i k H' extraCap':=by
 obtain⟨x,hd,hx⟩:=hu
 exact⟨x,hd,hx.expand (by omega) le_rfl hh (by omega)⟩
end Jet
end Koala73.Pivot7101
end
end JetPrelude
/- SlimSteps71 -/
noncomputable section
namespace Koala73.Pivot7101
set_option autoImplicit false
open Finset
variable{m W a b c d i j h k s:ℕ}
variable{R:Type*} [CommRing R]
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000
namespace Jet
variable{J:Jet R}
theorem Hit.joint_one(hp:J.Hit):J.JointTicket 1 0 0 1 1 0 0:=by
 refine⟨J.L,?_,?_⟩
 · exact hp.next
 rw[show(J.L)-J.raw 0 1 0 0 0 =
   0-J.raw 1 0 1 0 0 by
  unfold L raw
  ring]
 exact .sub (.zero) (.base 1 0 1 0 0 Dp Dp Dp Dp Dp)
theorem Hit.joint_two(hp:J.Hit):J.JointTicket 1 0 0 2 2 0 1:=by
 refine⟨J.M,?_,?_⟩
 · exact hp.third
 rw[show(J.M)-J.raw 0 1 0 0 0 =
   0-J.raw 1 0 1 0 0+J.raw 2 0 0 1 0 by
  unfold M L raw
  ring]
 exact .add (.sub (.zero) (.base 1 0 1 0 0 Dp Dp Dp Dp Dp)) (.base 2 0 0 1 0 Dp Dp Dp Dp Dp)
theorem Hit.joint_three(hp:J.Hit):J.JointTicket 1 0 0 3 3 1 1:=by
 refine⟨J.N,?_,?_⟩
 · exact hp.fourth
 rw[show(J.N)-J.raw 0 1 0 0 0 =
   0-J.raw 1 0 1 0 0+J.raw 2 0 0 1 0-J.raw 3 0 0 0 1 by
  unfold N M L raw
  ring]
 exact .sub (.add (.sub (.zero) (.base 1 0 1 0 0 Dp Dp Dp Dp Dp)) (.base 2 0 0 1 0 Dp Dp Dp Dp Dp)) (.base 3 0 0 0 1 Dp Dp Dp Dp Dp)
theorem Hit.joint_cross(hp:J.Hit):J.JointTicket 1 1 0 1 2 0 1:=by
 refine⟨J.v*J.M+J.t*J.L*J.w,?_,?_⟩
 · exact dvd_add (dvd_mul_of_dvd_right hp.third _) (dvd_mul_of_dvd_left (by rw[pow_add,pow_one];exact mul_dvd_mul dvd_rfl hp.next) _)
 rw[show(J.v*J.M+J.t*J.L*J.w)-J.raw 0 1 1 0 0 =
   0-J.raw 1 0 2 0 0+J.raw 1 1 0 1 0 by
  unfold M L raw
  ring]
 exact .add (.sub (.zero) (.base 1 0 2 0 0 Dp Dp Dp Dp Dp)) (.base 1 1 0 1 0 Dp Dp Dp Dp Dp)
theorem Hit.joint_tall(hp:J.Hit):J.JointTicket 1 1 0 2 3 1 1:=by
 refine⟨J.v*J.N-J.t^2*J.L*J.z,?_,?_⟩
 · exact dvd_sub (dvd_mul_of_dvd_right hp.fourth _) (dvd_mul_of_dvd_left (by rw[show 1+3=2+2 by rfl,pow_add];exact mul_dvd_mul dvd_rfl hp.next) _)
 rw[show(J.v*J.N-J.t^2*J.L*J.z)-J.raw 0 1 1 0 0 =
   0-J.raw 1 0 2 0 0+J.raw 2 0 1 1 0-J.raw 2 1 0 0 1 by
  unfold N M L raw
  ring]
 exact .sub (.add (.sub (.zero) (.base 1 0 2 0 0 Dp Dp Dp Dp Dp)) (.base 2 0 1 1 0 Dp Dp Dp Dp Dp)) (.base 2 1 0 0 1 Dp Dp Dp Dp Dp)
theorem Hit.joint_high(hp:J.Hit):J.JointTicket 1 0 1 2 3 1 1:=by
 refine⟨J.w*J.N+J.t*J.M*J.z,?_,?_⟩
 · exact dvd_add (dvd_mul_of_dvd_right hp.fourth _) (dvd_mul_of_dvd_left (by rw[pow_add,pow_one];exact mul_dvd_mul dvd_rfl hp.third) _)
 rw[show(J.w*J.N+J.t*J.M*J.z)-J.raw 0 1 0 1 0 =
   0-J.raw 1 0 1 1 0+J.raw 2 0 0 2 0+J.raw 1 1 0 0 1-J.raw 2 0 1 0 1 by
  unfold N M L raw
  ring]
 exact .sub (.add (.add (.sub (.zero) (.base 1 0 1 1 0 Dp Dp Dp Dp Dp)) (.base 2 0 0 2 0 Dp Dp Dp Dp Dp)) (.base 1 1 0 0 1 Dp Dp Dp Dp Dp)) (.base 2 0 1 0 1 Dp Dp Dp Dp Dp)
theorem Hit.joint_cubic(hp:J.Hit):J.JointTicket 1 2 0 1 3 1 1:=by
 refine⟨J.v^2*J.N-J.w*J.L^2-J.t*J.z*J.L*(J.u+J.t*J.v),?_,?_⟩
 · exact dvd_sub (dvd_sub (dvd_mul_of_dvd_right hp.fourth _) (dvd_mul_of_dvd_right (by rw[show 1+3=2*2 by rfl,pow_mul];exact pow_dvd_pow_of_dvd hp.next 2) _)) (by rw[show 1+3=1+2+1 by rfl,pow_add,pow_add,pow_one];exact mul_dvd_mul (mul_dvd_mul (dvd_mul_right _ _) hp.next) (dvd_add hp.first (dvd_mul_right _ _)))
 rw[show(J.v^2*J.N-J.w*J.L^2-J.t*J.z*J.L*(J.u+J.t*J.v))-J.raw 0 1 2 0 0 =
   0-J.raw 1 0 3 0 0-J.raw 0 2 0 1 0+J.raw 1 1 1 1 0+J.raw 1 1 1 1 0-J.raw 1 2 0 0 1 by
  unfold N M L raw
  ring]
 exact .sub (.add (.add (.sub (.sub (.zero) (.base 1 0 3 0 0 Dp Dp Dp Dp Dp)) (.base 0 2 0 1 0 Dp Dp Dp Dp Dp)) (.base 1 1 1 1 0 Dp Dp Dp Dp Dp)) (.base 1 1 1 1 0 Dp Dp Dp Dp Dp)) (.base 1 2 0 0 1 Dp Dp Dp Dp Dp)
end Jet
end Koala73.Pivot7101
end
section
set_option autoImplicit false
set_option linter.unusedSectionVars false
/- AsterPackTicket71 -/
section
/-! Multiply the selected identities and the unused factors to obtain a triangular replacement. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Tickets.Joint
open Koala73.Pivot7101 Finset
variable{a b c d e f h i j l k m n p q r s t u w x y z:ℕ}
 {R:Type*} [CommRing R]{J:Jet R}
theorem plain(h:J.Hit)(a b c:ℕ):J.JointTicket a b c 0 0 0 0:=by
 refine⟨J.raw 0 a b c 0,?_,by rw[sub_self];exact .zero⟩
 simp only[Jet.raw,pow_zero,one_mul,mul_one,Nat.add_zero]
 exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd h.first _) _) _
theorem multiple(ht:J.Hit)(h:J.JointTicket 1 b c s k e f)(i:ℕ):
  J.JointTicket i (i*b) (i*c) (i*s) (i*k) (i*e) (i*f):=by
 induction i with
 | zero=>simpa using plain ht 0 0 0
 | succ i ih=>
  simp only[Nat.succ_mul]
  exact ih.mul h
theorem pad(ht:J.Hit)(h:J.JointTicket i j l t k r p)
  (ha:i≤a)(hb:j≤b)(hc:l≤c)(hs:t≤ s)(he:r≤e)(hf:p≤f):
  J.JointTicket a b c s k e f:=by
 have hm:=h.mul (plain ht (a-i) (b-j) (c-l))
 rw[Nat.add_sub_of_le ha,Nat.add_sub_of_le hb,Nat.add_sub_of_le hc,
  Nat.add_zero,Nat.add_zero,Nat.add_zero,Nat.add_zero] at hm
 exact hm.spare hs he hf
theorem allocate(ht:J.Hit)(he:k=pairedGain a b c s e f):
  J.JointTicket a b c s k e f:=by
 obtain⟨j,n,l,u,hj,hf,hp⟩:=(show ∃j n l u,j≤e∧j+n≤f∧Reserve a b c s k j n l u by rw[he];exact paired_gain_ok ..)
 obtain⟨r,x,y,g,z,hr,he,hb,hg,hu⟩:=distribute hp
 obtain⟨hval,ha,hk,hs,_⟩:=hp
 have hp₁:=(multiple ht ht.joint_one l).mul (multiple ht ht.joint_two (n-r))
 have hp₂:=(multiple ht ht.joint_cross r).mul (multiple ht ht.joint_cubic x)
 have hp₃:=(multiple ht ht.joint_tall y).mul (multiple ht ht.joint_high g)
 have hp₄:=((hp₁.mul hp₂).mul hp₃).mul (multiple ht ht.joint_three z)
 simp only[Nat.mul_one,Nat.mul_zero,Nat.add_zero,Nat.zero_add] at hp₄
 rw[show l+(n-r)*2+(r*2+x*3)+(y*3+g*3)+z*3=k by omega] at hp₄
 exact pad ht hp₄ (by clear * - hr he hu ha; omega) (by omega) (by omega) (by omega) (by omega) (by omega)
end Aster71.Tickets.Joint
end
end
/- AsterTicketRows71 -/
section
/-! Eliminate the later rows in derivative-index order, breaking ties by the second-derivative exponent. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Tickets.Joint
open Koala73.Pivot7101 Finset
variable{a b c d e f h i j l k m n p q r s t u w x y z:ℕ}
 {R:Type*} [CommRing R]{J:Jet R}
variable{F:Type*} [Field F][Algebra F R]{S:Submodule F R}
def saved(w l p a b c d:ℕ):=
 a+pairedGain a b c (w-(b+2*c+3*d)) (l-d) (p-(c+d))
def fee(w l p m a b c d:ℕ):=m-saved w l p a b c d
theorem narrow_mem{v:R}(h:J.JointNarrow i w j l p v)
  (hs:∀h a b c d,i≤b+2*c+3*d→ b+2*c+3*d≤w →
   (i=b+2*c+3*d→j≤c)→d≤l→c+d≤p→J.raw h a b c d∈S):v∈S:=by
 induction h with
 | zero=>exact S.zero_mem
 | add _ _ hx hy=>exact S.add_mem hx hy
 | sub _ _ hx hy=>exact S.sub_mem hx hy
 | base h a b c d h₁ h₂ h₃ h₄ h₅=>exact hs h a b c d h₁ h₂ h₃ h₄ h₅
theorem exchange(hp:J.Hit)(hw:b+2*c+3*d≤w)(hd:d≤l)(hc:c+d≤p)
  (hh:fee w l p m a b c d≤h)
  (hz:∀v,J.t^m∣v→v∈S)
  (hs:∀h' a' b' c' d',b+2*c+3*d≤b'+2*c'+3*d'→ b'+2*c'+3*d'≤w →
   (b+2*c+3*d=b'+2*c'+3*d'→c<c')→d'≤l→c'+d'≤p→J.raw h' a' b' c' d'∈S):
  J.raw h a b c d∈S:=by
 let s:=w-(b+2*c+3*d)
 obtain⟨v,hv,he⟩:=allocate hp (show pairedGain a b c s (l-d) (p-(c+d))=_ from rfl)
 have ht:J.JointNarrow (3*d) (3*d) 0 d d (J.raw h 0 0 0 d):=
  .base _ _ _ _ _ (by omega) (by omega) (by omega) le_rfl (by omega)
 have hm:=he.mul ht
 rw[sub_mul,Jet.raw_mul,zero_add,zero_add] at hm
 have hx:v*J.raw h 0 0 0 d∈S:=by
  apply hz
  have hu:m≤a+pairedGain a b c s (l-d) (p-(c+d))+h:=by
   unfold fee saved at hh
   unfold s
   omega
  refine(pow_dvd_pow _ hu).trans ?_
  rw[pow_add,Jet.raw]
  exact mul_dvd_mul hv (by simp)
 have hn:=narrow_mem (S:=S) hm (fun _ _ _ _ _ h₁ h₂ h₃ h₄ h₅=>
  hs _ _ _ _ _ h₁ (by unfold s at h₂;clear * - hw hd hc h₁ h₂ h₃; omega) h₃ (by omega) (by omega))
 simpa only[sub_sub_cancel,Nat.add_zero] using S.sub_mem hx hn
theorem reduce(hp:J.Hit)
  (hz:∀v,J.t^m∣v→v∈S)
  (hs:∀h a b c d,b+2*c+3*d≤w→d≤l→c+d≤p→h<fee w l p m a b c d →
   J.raw h a b c d∈S)
  (hw:b+2*c+3*d≤w)(hd:d≤l)(hc:c+d≤p):J.raw h a b c d∈S:=by
 suffices ∀i j h a b c d,b+2*c+3*d≤w→d≤l→c+d≤p→w-(b+2*c+3*d)< i→w-c<j →
   J.raw h a b c d∈S from this (w+1) (w+1) _ _ _ _ _ hw hd hc (by omega) (by omega)
 intro i
 induction i with
 | zero=>intros;omega
 | succ i ih=>
  intro j
  induction j with
  | zero=>intros;omega
  | succ j jh=>
   intro h a b c d h₁ h₂ hct h₃ h₄
   by_cases hh:h<fee w l p m a b c d
   · exact hs _ _ _ _ _ h₁ h₂ hct hh
   apply exchange hp h₁ h₂ hct (le_of_not_gt hh) hz
   intro h' a' b' c' d' h₅ h₆ h₇ h₈ hct2
   by_cases h₉:b+2*c+3*d=b'+2*c'+3*d'
   · exact jh _ _ _ _ _ h₆ h₈ hct2 (by omega) (by clear * - h₄ h₆ h₇ h₉; omega)
   exact ih (w+1) _ _ _ _ _ h₆ h₈ hct2 (by omega) (by clear * - h₅ h₆; omega)
end Aster71.Tickets.Joint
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
/- AsterInterpolate71 -/
section
/-! Finite exceptional sets do not affect coefficient extraction over an infinite field. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Matrix Polynomial Finset Koala73.Geometry
open scoped Classical
variable{E F σ:Type} [Field E][Field F]{D:MvPolynomial σ E}
 {P Q:Polynomial (MvPolynomial σ E)}{V W A B:Polynomial F}
 {d x k a b m n t r c s:ℕ}{w:σ→ℕ}
 {φ:MvPolynomial σ E →+* F}{ρ:E →+* F}
 {e:(Fin m ⊕ Fin k) ≃ Col a b}
theorem vander_eval(ρ:E →+* F)(u:Fin k→E)(h:A.natDegree<k):
  (vandermonde u).map ρ *ᵥ toFn k A=fun i=>eval (ρ (u i)) A:=by
 funext i
 have he:=functional_sum (leval (ρ (u i))) 1 (toFn k A)
 rw[ofFn_comp_toFn_eq_id_of_natDegree_lt h,one_mul] at he
 refine Eq.trans ?_ he
 unfold mulVec dotProduct
 refine sum_congr rfl fun j _=> ?_
 change ρ (u i^j.val)*_=eval _ _*_
 rw[one_mul,eval_X_pow,map_pow]
theorem Fits.coeff_of_eval[Infinite E](hc:∀y,φ (MvPolynomial.C y)=ρ y)
  (S:Set E)(hS:S.Finite)(v:F)(w:σ→ℕ)(m:ℕ)
  (h:∀z∉S,Fits φ w m (v*eval (ρ z) A))(l:ℕ):
  Fits φ w m (v*A.coeff l):=by
 let k:=A.natDegree+1
 let e:=hS.infinite_compl.natEmbedding _
 let u:=fun i:Fin k=>(e i.val).val
 have hu:Function.Injective u:=
  fun _ _ h=>Fin.ext (e.injective (Subtype.ext h))
 have hv:=nonsing_inv_mul (vandermonde u)
  (isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr hu))
 have hI:=congrArg (fun M:Matrix (Fin k) (Fin k) E=>M.map ρ) hv
 rw[Matrix.map_mul,Matrix.map_one] at hI<;>try simp
 have he:((vandermonde u)⁻¹).map ρ *ᵥ (fun i=>eval (ρ (u i)) A)=toFn k A:=by
  rw[←vander_eval ρ u (show A.natDegree<k from Nat.lt_succ_self _),
   mulVec_mulVec,hI,one_mulVec]
 by_cases hl:l<k
 · change Fits φ w m (v*toFn k A ⟨l,hl⟩)
   rw[←he,mulVec,dotProduct,mul_sum]
   refine Fits.sum fun i _=> ?_
   rw[Matrix.map_apply,mul_left_comm]
   exact(h (u i) (e i.val).property).scal hc _
 rw[coeff_eq_zero_of_natDegree_lt (by unfold k at hl;omega),mul_zero]
 exact Fits.zero
end Aster71
end
end
/- AsterBlock71 -/
section
/-! Independent extraction across all columns gives one multiplier for all degree-k products. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Matrix Polynomial Finset Koala73.Geometry
open scoped Classical
variable{E F σ:Type} [Field E][Field F]{D:MvPolynomial σ E}
 {P Q:Polynomial (MvPolynomial σ E)}{V W A B:Polynomial F}
 {d x k a b m n t r c s:ℕ}{w:σ→ℕ}
 {φ:MvPolynomial σ E →+* F}{ρ:E →+* F}
 {e:(Fin m ⊕ Fin k) ≃ Col a b}
theorem Fits.prod_coeff[Infinite E](hc:∀y,φ (MvPolynomial.C y)=ρ y)
  (p:Fin k→ Polynomial F)(v:F)
  (h:∀u:Fin k→E,Function.Injective u →
   Fits φ w m (v * ∏i,eval (ρ (u i)) (p i))) (l:Fin k→ℕ):
  Fits φ w m (v * ∏i,(p i).coeff (l i)):=by
 let g:=fun (s:Finset (Fin k)) (u:Fin k→E) (i:Fin k)=>
  if i∈s then (p i).coeff (l i) else eval (ρ (u i)) (p i)
 have hS (s:Finset (Fin k)) (u:Fin k→E) (hu:∀i∉s, ∀j∉s,u i=u j→i=j):
   Fits φ w m (v * ∏i,g s u i):=by
  induction s using Finset.induction_on generalizing u with
  | empty=>
   simpa[g] using h u (fun i j hh=>hu i (by simp) j (by simp) hh)
  | @insert i s hi ih=>
   rw[←prod_erase_mul _ _ (mem_univ i),←mul_assoc,show g (insert i s) u i=_ from
    if_pos (mem_insert_self i s)]
   refine Fits.coeff_of_eval hc (Set.range u) (Set.finite_range _) _ _ _ ?_ _
   intro z hz
   let u':=Function.update u i z
   have hu':∀a∉s, ∀b∉s,u' a=u' b→a=b:=by
    intro a ha b hb he
    by_cases ha':a=i
    · subst a
      by_contra hb'
      simp only[u',Function.update_self,Function.update_of_ne (Ne.symm hb')] at he
      exact hz ⟨b,he.symm⟩
    by_cases hb':b=i
    · subst b
      simp only[u',Function.update_self,Function.update_of_ne ha'] at he
      exact(hz ⟨a,he⟩).elim
    apply hu a (by simp[ha,ha']) b (by simp[hb,hb'])
    simpa[u',ha',hb'] using he
   have hv:=ih u' hu'
   have he:(∏j∈univ.erase i,g s u' j) =
     ∏j∈univ.erase i,g (insert i s) u j:=by
    apply prod_congr rfl
    intro j hj
    simp[g,u',(mem_erase.mp hj).1]
   rw[←prod_erase_mul _ _ (mem_univ i),he,←mul_assoc] at hv
   simpa only[g,u',if_neg hi,Function.update_self] using hv
 simpa[g] using hS univ (fun _=>0) (by simp)
theorem Common.block[Infinite E](H:Common φ ρ e D P Q A B)
  (h:Budget w c s n P Q)(hD:WeightCap w c D)
  (ha:a=x+d+k)(hb:b+d=x+k)(hm:m=2*x+k)(hd:d≤x)(hn:m≤n):
  ∃v:F,v≠0∧ ∀(y:Fin k→Bool) (l:Fin k→ℕ),
   Fits φ w (tariff d x k (x+d)*c+m*s)
    (v * ∏i,(if y i then A else B).coeff (l i)):=by
 refine⟨(((φ D)^baseWeight a b)⁻¹*(φ D)^tailWeight (x+d) k*H.c),
  mul_ne_zero (mul_ne_zero (inv_ne_zero (pow_ne_zero _ H.unit))
   (pow_ne_zero _ H.unit)) H.ne,fun y l=> ?_⟩
 exact Fits.prod_coeff H.coeff (fun i=>if y i then A else B) _
  (fun u hu=>H.evals h hD ha hb hm hd hn u hu y) l
end Aster71
end
end
/- AsterTangent71 -/
section
/-! Effective tests for invariance of a surface on a regular branch. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{n p:ℕ}
 {P:Ideal (MvPolynomial Coord E)}{H F Q:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
theorem Still.divide{R:Type} [CommRing R]{P:Ideal R}{D:Derivation ℤ R R}
  {f g:R}(hp:P.IsPrime)(h:Still D P n (f*g))(hg:g∉P):
  Still D P n f:=by
 intro i hi
 induction i using Nat.strong_induction_on with
 | ind i ih=>
  have hh:Still D P i f:=fun j hj=>ih j hj (hj.trans hi)
  have h₁:=P.sub_mem (h i hi) (hh.leading g)
  rw[sub_sub_cancel] at h₁
  exact(hp.mem_or_mem h₁).resolve_right hg
open UniqueFactorizationMonoid in
theorem prime_at{R:Type} [CommRing R][UniqueFactorizationMonoid R]
  {P:Ideal R}(hp:P.IsPrime){f:R}(hf:f∈P)(hne:f≠0):
  ∃g∈P,Prime g∧g∣f:=by
 have ha:(factors f).prod∈P:=by
  obtain⟨u:Rˣ,hu:(factors f).prod*u=f⟩:=factors_prod hne
  rwa[←hu,Ideal.mul_unit_mem_iff_mem _ u.isUnit] at hf
 obtain⟨q,h₁,h₂⟩:=(hp.multiset_prod_mem_iff_exists_mem _).mp ha
 exact⟨q,h₂,prime_of_factor _ h₁,dvd_of_mem_factors h₁⟩
theorem regular_factor(hp:P.IsPrime)(h:H∈P)
  (h':pderiv 3 H∉P)(he:Still D P n H):
  ∃Q∈P,Prime Q∧Q∣H∧pderiv 3 Q∉P∧Still D P n Q:=by
 have hz:H≠0:=by rintro rfl;exact h' (by simp)
 obtain⟨Q,hQ,hq,g,rfl⟩:=prime_at hp h hz
 rw[Derivation.leibniz,smul_eq_mul,smul_eq_mul] at h'
 have he':g*pderiv 3 Q∉P:=fun hm=>h' (P.add_mem (Ideal.mul_mem_right _ _ hQ) hm)
 exact⟨Q,hQ,hq,dvd_mul_right _ _,fun hm=>he' (Ideal.mul_mem_left _ _ hm),
  Still.divide hp he (fun hg=>he' (Ideal.mul_mem_right _ _ hg))⟩
def ordinary(E σ:Type)[Field E]:Embedding E σ σ where
 tile:=AlgHom.id _ _
 slot:=id
 unit:=fun _=>rfl
theorem ordinary_coeff{σ:Type} [Finite σ]{I:Ideal (MvPolynomial σ E)}
  (hd:dim I=n):
  affineDegree I=n.factorial*coeff (ordinary E σ) I n:=by
 have h:(ordinary E σ).pull I=I:=rfl
 rw[affineDegree,Polynomial.leadingCoeff,
  show(affineHilbertPolynomial I).natDegree=n from hd,coeff,h]
theorem Tangent.test[CharP E p](hp:P.IsPrime)(hd:dim P=2)
  (hq:Prime Q)(hf:F∉Ideal.span {Q})
  (h₁:Still D P n Q)(h₂:Still D P n F)
  (hn:n<p)(hc:(Q.totalDegree:ℚ)*F.totalDegree<n*affineDegree P):
  Tangent D P:=by
 let I:=Ideal.span {Q}
 have hI:=Ideal.isPrime_span_singleton_of_prime hq
 have hi:dim I=3:=by
  have he:=natDegree_affineHilbertPolynomial_span_singleton_add_one hq.ne_zero hI.ne_top
  rw[Nat.card_eq_fintype_card,Fintype.card_fin] at he
  exact Nat.succ.inj he
 have he:dim (I⊔Ideal.span {F})≤2:=(cut_drop hI hf).trans_eq (by rw[hi])
 have h:=coeff_principal (B:=ordinary E Coord) hI hi hf
  (show(ordinary E Coord).lifts F F.totalDegree from ⟨F,le_rfl,rfl⟩)
 have he':I⊔Ideal.span {F}≤Still.ideal D P n:=
  sup_le ((Ideal.span_singleton_le_iff_mem _).mpr h₁) ((Ideal.span_singleton_le_iff_mem _).mpr h₂)
 apply Tangent.of_budget (B:=ordinary E Coord) hp hn he he'
 apply lt_of_le_of_lt h
 rw[←affineDegree_span_singleton hq.ne_zero,ordinary_coeff hi,ordinary_coeff hd] at hc
 norm_num[Nat.factorial] at hc ⊢
 linarith only[hc]
end Aster71
end
end
/- AsterPreserve71 -/
section
/-! Keeping a transverse derivative at any prescribed order near each
sample point. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{n p:ℕ}
 {P:Ideal (MvPolynomial Coord E)}{H F Q:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
namespace Tangent
section
variable{R:Type} [CommRing R]{δ:Derivation ℤ R R}{I J:Ideal R}
theorem multiply(h:Tangent δ I)(h':Tangent δ J):Tangent δ (I*J):=by
 intro x hx
 refine Submodule.mul_induction_on hx (fun a ha b hb=> ?_) (fun a b ha hb=> ?_)
 · rw[Derivation.leibniz,smul_eq_mul,smul_eq_mul,mul_comm b]
   exact(I*J).add_mem (Ideal.mul_mem_mul ha (h' _ hb)) (Ideal.mul_mem_mul (h _ ha) hb)
 rw[map_add]
 exact(I*J).add_mem ha hb
theorem power(h:Tangent δ I)(n:ℕ):Tangent δ (I^n):=by
 induction n with
 | zero=>intro _ _;simp
 | succ n ih=>rw[pow_succ];exact ih.multiply h
theorem principal{Q:R}(h:δ Q∈Ideal.span {Q}):Tangent δ (Ideal.span {Q}):=by
 intro f hf
 obtain⟨g,rfl⟩:=Ideal.mem_span_singleton.mp hf
 rw[Derivation.leibniz,smul_eq_mul,smul_eq_mul]
 exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self Q))
  (Ideal.mul_mem_left _ _ h)
theorem inside(h:Tangent δ I)(hI:I≤J){f:R}(hf:f∈I)(n:ℕ):
  Still δ J n f:=fun i hi=>hI (h.still hf n i hi)
end
theorem thickened{σ:Type} [Fintype σ]{d:Derivation ℤ E E}
  {x:σ→E}{V:σ→MvPolynomial σ E}{A:MvPolynomial σ E}
  (hv:∀i,eval x (V i)=eval x A*d (x i))(n:ℕ):
  Tangent (dr d A V) (thick x n):=by
 rw[thick_eq_pow]
 apply Tangent.power
 intro Q hQ
 rw[thick_one,aeval_eq_eval] at hQ ⊢
 rw[dr_eval _ _ _ _ hv,hQ,map_zero,mul_zero]
theorem low[CharP E p][Infinite E](hp:P.IsPrime)(hd:dim P=2)
  (hq:Prime Q)(h:Q∈P)(h':pderiv 3 Q∉P)
  (h₁:Still D P n Q)(hn:n<p)(hl:Q.totalDegree<n)
  (h₂:∀F∈P,(F.totalDegree:ℚ)≤affineDegree P→ Still D P n F):
  Tangent D P:=by
 obtain⟨F,hf,hf₀,hf₁,hf₂⟩:=Projection.projected_equation hp hd h h'
 have hq':=Projection.independent hf₀ hf₁
  (show pderiv 3 Q≠0 by rintro he;exact h' (he.symm ▸ P.zero_mem))
 refine Tangent.test hp hd hq hq' h₁ (h₂ F hf hf₂) hn ?_
 exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hf₂ (by positivity))
  (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hl) (affineDegree_pos hp.ne_top))
end Tangent
end Aster71
end
end
/- AsterHeavy71 -/
section
/-! Heavy surfaces force differential invariance. Costs are recorded
in units of the two speed caps s and v, with l units to an affine tile. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical
variable{E σ J:Type} [Field E][Fintype σ]{s v l k n p t:ℕ}
 {P:Ideal (MvPolynomial σ E)}{H F g:MvPolynomial σ E}
 {T:Finset J}{u:J→σ→E}{B:Box σ}{c:ℚ}{r:ℕ}
 {D:Derivation ℤ (MvPolynomial σ E) (MvPolynomial σ E)}
structure Tariff(B:Box σ) (s v:ℕ) (g:MvPolynomial σ E) (k:ℕ):Prop where
 first:WeightCap B.S (k*s) g
 second:WeightCap B.T (k*v) g
omit [Fintype σ] in
theorem Tariff.mono(h:Tariff B s v g k)(hn:k≤n):Tariff B s v g n:=
 ⟨h.first.mono (Nat.mul_le_mul_right _ hn),h.second.mono (Nat.mul_le_mul_right _ hn)⟩
theorem Tariff.allowed(h:Tariff B s v g k)(hl:0<l)
  (ha:l*s≤B.a)(hb:l*v≤B.b):
  Allowed (B.chart E) g ((k:ℚ)/l):=
 ⟨l,k,hl,B.power h.first h.second ha hb,by rw[mul_div_cancel₀ _ (by positivity)]⟩
theorem weight_ordinary{W:σ→ℕ}(hw:∀i,W i≤k)(g:MvPolynomial σ E):
  WeightCap W (g.totalDegree*k) g:=by
 have he:=(WeightCap.of_total (le_refl g.totalDegree)).scale k
 rw[mul_comm]
 exact he.decrease W (by simpa using hw)
structure Heavy(B:Box σ) (P:Ideal (MvPolynomial σ E)) (T:Finset J) (u:J→σ→E)
  (s v l:ℕ)(c:ℚ)(r:ℕ):Prop where
 prime:P.IsPrime
 dim_eq:dim P=2
 sites:∀z∈T,u z∈zeroLocus E P
 scale:0<l
 left:l*s≤B.a
 right:l*v≤B.b
 pos:0≤c
 curves:RateCap (B.chart E) P T u (fun _=>1) 1 c
 excess:¬ Cap (load P T u (fun _=>1)) 2
  (c*((r:ℚ)/l)*coeff (B.chart E) P 2)
namespace Heavy
variable(h:Heavy B P T u s v l c r)
include h
theorem contains(hg:Tariff B s v g k)
  (ht:0<t)(hk:k≤t*r)(hv:∀z∈T,g∈thick (u z) t):
  g∈P:=by
 by_contra hm
 apply h.excess
 refine h.curves.uniform (d:=2) h.pos Dp le_rfl h.prime h.dim_eq hm
  (hg.allowed h.scale h.left h.right) (fun z hz=>Ideal.mem_sup_right (hv z hz)) ht ?_
 rw[mul_left_comm (t:ℚ) c,←mul_div_assoc (t:ℚ),←Nat.cast_mul]
 exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (Nat.cast_le.mpr hk)
  (by positivity)) h.pos
theorem still(hg:Tariff B s v g k)
  (ht:0<t)(hk:k+n≤t*r)(hv:∀z∈T,g∈thick (u z) t)
  (hd:∀z∈T,Tangent D (thick (u z) t))
  (hstep:∀{a f},Tariff B s v f a→Tariff B s v (D f) (a+1)):
  Still D P n g:=by
 intro i hi
 have hi':Tariff B s v (D^[i] g) (k+i):=by
  clear hi
  induction i with
  | zero=>exact hg
  | succ i ih=>rw[Function.iterate_succ_apply'];exact hstep ih
 exact h.contains hi' ht (by omega) (fun z hz=>(hd z hz).still (hv z hz) n i hi)
end Heavy
end Aster71
end
end
/- AsterScalarTest71 -/
section
/-! Uniform invariance threshold for the scalar chart. For small ordinary
degree a projected equation is used. At larger degree the independent
short interpolation equation leaves at most 18700 relevant derivatives. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{n p:ℕ}
 {P:Ideal (MvPolynomial Coord E)}{H F Q:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{B:Box Coord}{s v l r:ℕ}{c:ℚ}{J:Type}
 {T:Finset J}{u:J→ Coord→E}
structure Controlled(B:Box Coord) (D:Derivation ℤ (MvPolynomial Coord E)
  (MvPolynomial Coord E))(T:Finset J)(u:J→ Coord→E)(s v:ℕ):Prop where
 deriv:∀{a f},Tariff B s v f a→Tariff B s v (D f) (a+1)
 samples:∀z∈T,Tangent D (thick (u z) 1)
theorem Speeds.ordinary_charge(h:Speeds B l s v)(F:MvPolynomial Coord E):
  Tariff B s v F (3*F.totalDegree):=by
 have hs:=h.ordinary
 have hv:=h.index
 constructor
 · rw[h.first,mul_comm 3,mul_assoc]
   exact weight_ordinary (by intro i;omega) _
 rw[h.second,mul_comm 3,mul_assoc]
 exact weight_ordinary (by intro i;omega) _
theorem Heavy.impose(h:Heavy B P T u s v l c r)(hs:Speeds B l s v)
  (hc:Controlled B D T u s v)(hf:∀z∈T,eval (u z) F=0)
  (hn:3*F.totalDegree+n≤r):Still D P n F:=by
 exact h.still (hs.ordinary_charge F) (t:=1) Dp (by simpa using hn)
  (fun z hz=>thick_one.mpr (by rw[aeval_eq_eval];exact hf z hz))
  hc.samples hc.deriv
theorem Heavy.scalar_tangent[CharP E p][Infinite E]
  (h:Heavy B P T u s v l c r)(hs:Speeds B l s v)(hc:Controlled B D T u s v)
  (hp:18700<p)(hr:49584≤r)
  (hH:H∈P)(hH':pderiv 3 H∉P)(hb:H.totalDegree≤251)
  (hD:D H∈Ideal.span {H})
  (haux:∀Q∈P,Prime Q→Q∣H→pderiv 3 Q∉P →
   ∃F,F∉Ideal.span {Q}∧F.totalDegree≤7652∧ ∀z∈T,eval (u z) F=0):
  Tangent D P:=by
 have ht:=(Tangent.principal hD).inside ((Ideal.span_singleton_le_iff_mem _).mpr hH)
  (Ideal.mem_span_singleton_self H) 18700
 obtain⟨Q,hq,hq',hd,hq₁,hq₂⟩:=regular_factor h.prime hH hH' ht
 have h₀:H≠0:=by rintro rfl;exact hH' (by simp)
 have hb':=(totalDegree_le_of_dvd_of_isDomain hd h₀).trans hb
 by_cases he:affineDegree P≤107
 · apply Tangent.low h.prime h.dim_eq hq' hq hq₁ hq₂ hp (by omega)
   intro F hf hf'
   have hl:F.totalDegree≤107:=by exact_mod_cast hf'.trans he
   exact h.impose hs hc (fun z hz=>by rw[←aeval_eq_eval];exact h.sites z hz F hf) (by omega)
 obtain⟨F,hf,hf',hfv⟩:=haux Q hq hq' hd hq₁
 have t:=h.impose hs hc hfv (n:=18700) (by omega)
 apply Tangent.test h.prime h.dim_eq hq' hf hq₂ t hp
 have h₁:(Q.totalDegree:ℚ)≤251:=by exact_mod_cast hb'
 have h₂:(F.totalDegree:ℚ)≤7652:=by exact_mod_cast hf'
 have h₃:=mul_le_mul h₁ h₂ (by positivity) (by positivity)
 norm_num
 linarith only[h₃,he]
end Aster71
end
end
/- AsterProlong71 -/
section
/-! Restoring the last jet after descending through a singular leading
coefficient. Each prolongation either gives a cheap proper cut or replaces
the equation with one that is linear in the next derivative. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {n b s v l w p:ℕ}{Q:MvPolynomial Coord E}{x:Coord→E}{i:Coord}
 {f:Family}{ι:K →+* E}{u:E}{j:K→ Coord→E}
 {T S:Finset K}{B:Box Coord}{r:Rate}{basis:f.Basis}
 {P:Ideal (MvPolynomial Coord E)}
inductive Derived(d:Derivation ℤ E E) (H:MvPolynomial Coord E):
  MvPolynomial Coord E→ Prop
 | base:Derived d H H
 | pd {F} (h:Derived d H F) (a:Coord):Derived d H (pderiv a F)
 | up {F} (h:Derived d H F) (a:Coord):Derived d H (dr d 1 (after a) F)
variable{a:Coord}
theorem follows(h:i.val+1=a.val):i<a:=by omega
theorem active.weaken(h:active Q i)(ha:i≤a):active Q a:=
 fun _ hj=>(h _ hj).trans ha
theorem active.shifted(h:active Q i):active (dr d 1 (after i) Q) i:=
 kept_iff.mp (dr_cap d _ _ WeightCap.one (mask_after i) (kept_iff.mpr h))
theorem active.silent(h:active Q i)(ha:i<a):pderiv a Q=0:=
 pderiv_eq_zero_of_notMem_vars fun hv=>(h _ hv).not_gt ha
theorem next_after(h:i.val+1=a.val)(k:Coord):
  (after a k:MvPolynomial Coord E) =
   after i k+if k=i then MvPolynomial.X a else 0:=by
 by_cases hk:k=i
 · subst k
   have h':(⟨i.val+1,by omega⟩:Coord)=a:=Fin.ext h
   simp[after,follows h,h']
 unfold after
 rw[ite_eq_right hk,add_zero]
 split_ifs<;>first | rfl | omega
theorem prolong(d:Derivation ℤ E E)(Q:MvPolynomial Coord E)
  (h:i.val+1=a.val):
  dr d 1 (after a) Q=dr d 1 (after i) Q+MvPolynomial.X a*pderiv i Q:=by
 rw[dr_apply,dr_apply]
 simp only[next_after h,add_mul,ite_mul,zero_mul,sum_add_distrib,
  sum_ite_eq',mem_univ,ite_true,add_assoc]
theorem prolong_pd(d:Derivation ℤ E E)(h:active Q i)(ha:i.val+1=a.val):
  pderiv a (dr d 1 (after a) Q)=pderiv i Q:=by
 have h₁:=(active.shifted (d:=d) h).silent (follows ha)
 have h₂:=(active_pd (j:=i) h).silent (follows ha)
 rw[prolong _ _ ha,map_add,h₁,Derivation.leibniz,h₂]
 simp[pderiv_X]
theorem prolong_value(h:active Q i)(ha:i<a)(hx:Aligned d x a)
  (hQ:eval x Q=0):eval x (dr d 1 (after a) Q)=0:=by
 have hh:=h.weaken ha.le
 have he:=Implicit.correction d (after a) Q a (freeze a x) hx.trimmed
  ((kept_value (kept_iff.mpr hh) x).trans hQ)
 rw[kept_value (kept_iff.mpr hh.shifted),h.silent ha,map_zero,mul_zero] at he
 exact he
theorem Law.next(h:Law Q i b w)(ha:i<a):
  Law (dr d 1 (after a) Q) a b (w+1):=
 ⟨total_of_cap (dr_cap _ _ _ WeightCap.one (after_one a)
  (WeightCap.of_total h.ordinary)),
  dr_cap _ _ _ (WeightCap.one.mono Dp) (after_index a) h.index,
  (h.upper.weaken ha.le).shifted⟩
end Aster71
end
end
/- AsterFull71 -/
section
/-! Reaching a law with nonvanishing separant for every heavy surface
over the original equation. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {n b s v l w p:ℕ}{Q:MvPolynomial Coord E}{x:Coord→E}{i:Coord}
 {f:Family}{ι:K →+* E}{u:E}{j:K→ Coord→E}
 {T S:Finset K}{B:Box Coord}{r:Rate}{basis:f.Basis}
 {P:Ideal (MvPolynomial Coord E)}
variable{R:MvPolynomial Coord E}{c:ℚ}{m:ℕ}
theorem Law.trace[CharP E p](h:Law Q i b w)(hi:i∈Q.vars)
  (hder:Derived d R Q)(hp:b<p)(hP:P≠ ⊤)(hq:Q∈P):
  ∃F k a,Law F k b a∧k≤ i∧a-k.val≤w-i.val∧Derived d R F∧F∈P∧pderiv k F∉P:=by
 induction b using Nat.strong_induction_on generalizing Q i w with
 | ind b ih=>
  by_cases hd:pderiv i Q∈P
  · have hz:=active_partial (h.ordinary.trans_lt hp) hi
    have hv:=has_variable hP hd hz
    let k:=(pderiv i Q).vars.max' hv
    have hk:k∈(pderiv i Q).vars:=max'_mem _ _
    have hl:Law (pderiv i Q) k (b-1) (w-i.val):=
     ⟨total_of_cap ((WeightCap.of_total h.ordinary).pd i),h.index.pd i,
      fun _ ha=>le_max' _ _ ha⟩
    have hb:0<b:=by
     have hi':Q.degreeOf i≠0:=mem_vars_iff_degreeOf_ne_zero.mp hi
     exact(Nat.pos_of_ne_zero hi').trans_le ((degreeOf_le_totalDegree Q _).trans h.ordinary)
    obtain⟨F,m,t,hf,hm,ht,hf',h₁,h₂⟩:=ih (b-1) (by omega) hl hk (hder.pd i) (by omega) hd
    exact⟨F,m,t,⟨hf.ordinary.trans (by omega),hf.index,hf.upper⟩,
     hm.trans (active_pd h.upper _ hk),ht.trans (Nat.sub_le _ _),hf',h₁,h₂⟩
  exact⟨Q,i,w,h,le_rfl,le_rfl,hder,hq,hd⟩
theorem Heavy.prolonged
  (h:Heavy B P T j s v l c m)(hc:Speeds B l s v)
  (hx:∀z∈T,Aligned d (j z) 3)(hb:3*b≤ m)(hQ:Law Q i b w)
  (hder:Derived d R Q)(hq:Q∈P)(h₁:pderiv i Q∉P):
  ∃F a,Law F 3 b a∧a-3≤w-i.val∧Derived d R F∧F∈P∧pderiv 3 F∉P:=by
 generalize he:3-i.val=k
 induction k using Nat.strong_induction_on generalizing i w Q with
 | ind k ih=>
  by_cases hi:i=3
  · subst i
    exact⟨Q,w,hQ,le_rfl,hder,hq,h₁⟩
  let a:Coord:=⟨i.val+1,by omega⟩
  have ha:i.val+1=a.val:=rfl
  let F:=dr d 1 (after a) Q
  have hF:Law F a b (w+1):=hQ.next (follows ha)
  have hf:F∈P:=by
   apply h.contains (hc.ordinary_charge F) (t:=1) Dp
    (by have:=hF.ordinary;omega)
   intro z hz
   rw[thick_one,aeval_eq_eval]
   exact prolong_value hQ.upper (follows ha) ((hx z hz).sub (by omega))
    (by rw[←aeval_eq_eval];exact h.sites z hz Q hq)
  have hf':pderiv a F∉P:=by
   unfold F
   rwa[prolong_pd d hQ.upper ha]
  obtain⟨G,t,hg,h₂,h₃,h₄,h₅⟩:=
   ih (3-a.val) (by omega) hF (hder.up a) hf hf' rfl
  exact⟨G,t,hg,by omega,h₃,h₄,h₅⟩
theorem Heavy.full[CharP E p]
  (h:Heavy B P T j s v l c m)(hc:Speeds B l s v)
  (hx:∀z∈T,Aligned d (j z) 3)(hb:3*b≤ m)(hQ:Law Q 3 b w)
  (hi:3∈Q.vars)(hp:b<p)(hq:Q∈P):
  ∃F a,Law F 3 b a∧a-3≤w-3∧Derived d Q F∧F∈P∧pderiv 3 F∉P:=by
 obtain⟨F,k,t,hF,_,h₁,h₂,h₃,h₄⟩:=
  hQ.trace hi (Derived.base (d:=d) (H:=Q)) hp h.prime.ne_top hq
 obtain⟨G,a,hG,h₅,h₆,h₇,h₈⟩:=h.prolonged hc hx hb hF h₂ h₃ h₄
 exact⟨G,a,hG,h₅.trans h₁,h₆,h₇,h₈⟩
end Aster71
end
end
/- AsterDriven71 -/
section
/-! The implicit motion on a full regular branch controls weighted
orders, both speeds, and the distinguished equation itself. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {n b s v l w p:ℕ}{Q:MvPolynomial Coord E}{x:Coord→E}{i:Coord}
 {f:Family}{ι:K →+* E}{u:E}{j:K→ Coord→E}
 {T S:Finset K}{B:Box Coord}{r:Rate}{basis:f.Basis}
 {P:Ideal (MvPolynomial Coord E)}
variable{M:Motion E Coord}{R:MvPolynomial Coord E}{c:ℚ}{m:ℕ}
def Motion.differential(M:Motion E Coord)(d:Derivation ℤ E E):=dr d M.D M.v
theorem Motion.Small.growth{W:Coord→ℕ}{k:ℕ}(h:M.Small W s)
  (hQ:WeightCap W (k*s) Q):
  WeightCap W ((k+1)*s) (M.differential d Q):=by
 rw[Nat.succ_mul]
 exact dr_cap _ _ _ h.denom h.velocity hQ
theorem Motion.controlled(h₁:M.Small B.S s)(h₂:M.Small B.T v)
  (h:∀z∈T,M.Regular d (j z)):Controlled B (M.differential d) T j s v:=
 ⟨fun {_ _} hf=>⟨h₁.growth hf.first,h₂.growth hf.second⟩,
  fun z hz=>Tangent.thickened (h z hz).velocity 1⟩
theorem freeze_full(x:Coord→E):freeze 3 x=x:=by
 funext k
 rw[freeze,ite_eq_left (by omega)]
def scalarMotion(d:Derivation ℤ E E)(Q:MvPolynomial Coord E):=
 Implicit.motion d (after 3) Q 3 0
theorem scalar_fixed(d:Derivation ℤ E E)(Q:MvPolynomial Coord E):
  (scalarMotion d Q).differential d Q=0:=by
 have h:=Implicit.delta_Q d (after 3) Q 3
 rw[Implicit.delta,dr_apply] at h
 unfold scalarMotion Motion.differential
 rw[dr_apply]
 simp only[Implicit.motion,mul_assoc]
 rw[←mul_sum,←mul_add,h,mul_zero]
theorem Aligned.full_regular(ha:Aligned d x 3)
  (hQ:eval x Q=0)(hA:eval x (pderiv 3 Q)≠0):
  (scalarMotion d Q).Regular d x:=
 by simpa only[freeze_full,scalarMotion] using ha.regular (fun _ _=>by omega) hQ hA
theorem Law.controlled(hQ:Law Q 3 b w)(hc:Speeds B l s v)
  (hb:2*(b-1)≤ s)(hw:2*(w-3)+1≤v)
  (hx:∀z∈T,Aligned d (j z) 3)
  (hq:∀z∈T,eval (j z) Q=0)
  (ha:∀z∈T,eval (j z) (pderiv 3 Q)≠0):
  Controlled B ((scalarMotion d Q).differential d) T j s v:=
 Motion.controlled (by rw[hc.first];exact hQ.first hc.ordinary hb)
  (by rw[hc.second];exact hQ.second hw)
  (fun z hz=>(hx z hz).full_regular (hq z hz) (ha z hz))
theorem Heavy.implies_tangent[CharP E p][Infinite E]
  (h:Heavy B P T j s v l c m)(hs:Speeds B l s v)(hp:18700<p)
  (hr:49584≤ m)
  (hQ:Law Q 3 b w)(hb:2*(b-1)≤ s)(hw:2*(w-3)+1≤v)
  (hx:∀z∈T,Aligned d (j z) 3)
  (ha:∀z∈T,eval (j z) (pderiv 3 Q)≠0)
  (hH:Q∈P)(hH':pderiv 3 Q∉P)(bmax:b≤251)
  (hR:R∈P)(hR':Prime R)(hR'':R.totalDegree≤251)
  (haux:∃F,F∉Ideal.span {R}∧F.totalDegree≤7652 ∧
   ∀z∈T,eval (j z) F=0):
  Tangent ((scalarMotion d Q).differential d) P:=by
 have hv (z:K) (hz:z∈T):eval (j z) Q=0:=by
  rw[←aeval_eq_eval];exact h.sites z hz Q hH
 refine h.scalar_tangent hs (hQ.controlled hs hb hw hx hv ha) hp hr hH hH'
  (hQ.ordinary.trans bmax) (by rw[scalar_fixed];exact Ideal.zero_mem _) ?_
 intro F _ hF _ _
 by_cases hd:F∣R
 · obtain⟨L,hL,hL',hs⟩:=haux
   have hd':R∣F:=(hF.irreducible.associated_of_dvd hR'.irreducible hd).symm.dvd
   exact⟨L,fun he=>hL (Ideal.mem_span_singleton.mpr (hd'.trans
    (Ideal.mem_span_singleton.mp he))),hL',hs⟩
 exact⟨R,fun he=>hd (Ideal.mem_span_singleton.mp he),hR''.trans Dp,
  fun z hz=>by rw[←aeval_eq_eval];exact h.sites z hz R hR⟩
end Aster71
end
end
/- AsterCheck71 -/
section
/-! The shifted determinant vanishes on every surface above its target
price. On the regular graph there is margin for two million derivatives. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {n b s v l w p:ℕ}{Q:MvPolynomial Coord E}{x:Coord→E}{i:Coord}
 {f:Family}{ι:K →+* E}{u:E}{j:K→ Coord→E}
 {T S:Finset K}{B:Box Coord}{r:Rate}{basis:f.Basis}
 {P:Ideal (MvPolynomial Coord E)}
variable{M:Motion E Coord}{c:ℚ}
def Motion.check(M:Motion E Coord)(d:Derivation ℤ E E)
  {f:Family}(basis:f.Basis)(ι:K →+* E)(u:E)(n y:ℕ):=
 (square (basis.sourceL ι u M.D (M.flow d) n) (basis.sourceR ι u M.D (M.flow d) n)
  (y+basis.d) (y-basis.d)).det
theorem Motion.Small.check{W:Coord→ℕ}(h:M.Small W s)(d:Derivation ℤ E E)
  (basis:f.Basis)(ι:K →+* E)(u:E){y:ℕ}
  (hy:basis.d≤y)(hn:2*y≤n):
  WeightCap W ((y*y+2*y-basis.d*basis.d)*s) (M.check d basis ι u n y):=by
 have hh:=(basis.source_budget (G:=M.flow d) (n:=n) ι u h.denom
  (fun _ _=>h.flow d _)).square hy hn
 have he:y*y+2*y-basis.d*basis.d=y*y-basis.d*basis.d+2*y:=by
  have:=Nat.mul_le_mul hy hy
  omega
 rw[he,add_mul]
 exact hh
theorem JetData.check(h:JetData f ι u d j T i n)
  (hm:∀z∈T,M.Regular d (j z))(h₀:M.value=0)
  (basis:f.Basis){y δ:ℕ}(hδ:18817=δ)(hy:δ≤y)(hn:2*y≤n):
  ∀z∈T,M.check d basis ι u n y∈thick (j z) (y-δ):=by
 intro z hz
 have hc:∀a∈T,j a M.value=(translate ι u (f.g a)).coeff 0:=
  by rw[h₀];exact h.init
 have hh:=M.sample_stream hm hc h.constant h.unit h.char z hz
 exact(basis.source_sample ι u z (hm _ hz).unit hh).square (h.inside hz) hδ hy hn
theorem Heavy.singular(h:Heavy B P T j s v l c r.surface)
  (hr:r.Valid basis.d)(hn:2*r.x≤n)
  (hJ:JetData f ι u d j T i n)
  (hm:∀z∈T,M.Regular d (j z))(h₀:M.value=0)
  (hs:M.Small B.S s)(hv:M.Small B.T v):
  M.check d basis ι u n r.x∈P:=by
 obtain⟨hd,hx,_⟩:=hr.bounds
 have h':basis.d≤r.x:=hd.trans (le_trans Dp hx)
 have hfee:Tariff B s v (M.check d basis ι u n r.x) (r.wt basis.d):=
  ⟨hs.check _ _ _ _ h' hn,hv.check _ _ _ _ h' hn⟩
 have ht:=hr.charges.1
 have hw:18817<r.x:=by omega
 generalize hδ:(18817:ℕ)=δ at hw ht
 exact h.contains hfee (t:=r.x-δ) (by omega)
  (ht.le.trans_eq (mul_comm _ _)) (hJ.check hm h₀ basis hδ hw.le hn)
theorem Heavy.singular_graph(h:Heavy B P T j s v l c r.graph)
  (hr:r.Valid basis.d)(hn:2*r.x≤n)
  (hJ:JetData f ι u d j T i n)
  (hm:∀z∈T,M.Regular d (j z))(h₀:M.value=0)
  (hs:M.Small B.S s)(hv:M.Small B.T v):
  Still (M.differential d) P 1600000 (M.check d basis ι u n r.x):=by
 obtain⟨hd,hx,_⟩:=hr.bounds
 have h':basis.d≤r.x:=hd.trans (le_trans Dp hx)
 have hfee:Tariff B s v (M.check d basis ι u n r.x) (r.wt basis.d):=
  ⟨hs.check _ _ _ _ h' hn,hv.check _ _ _ _ h' hn⟩
 have ht:=hr.charges.2.1
 have hw:18817<r.x:=by omega
 generalize hδ:(18817:ℕ)=δ at hw ht
 exact h.still hfee (t:=r.x-δ) (by omega)
  (by rw[mul_comm _ r.graph];omega)
  (hJ.check hm h₀ basis hδ hw.le hn)
  (fun z hz=>Tangent.thickened (hm z hz).velocity _) (Motion.controlled hs hv hm).deriv
end Aster71
end
end
/- AsterInvariant71 -/
section
/-! Reduction of the strong surface estimate to the singular determinant
on an invariant surface. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {n b s v l w p:ℕ}{Q:MvPolynomial Coord E}{x:Coord→E}{i:Coord}
 {f:Family}{ι:K →+* E}{u:E}{j:K→ Coord→E}
 {T S:Finset K}{B:Box Coord}{r:Rate}{basis:f.Basis}
 {P:Ideal (MvPolynomial Coord E)}
variable{R:MvPolynomial Coord E}{c:ℚ}
structure Invariant(P:Ideal (MvPolynomial Coord E)) (S:Finset K)
  (basis:f.Basis)(ι:K →+* E)(u:E)(d:Derivation ℤ E E)
  (j:K→ Coord→E)(n:ℕ)(r:Rate)(B:Box Coord)(l s v:ℕ)
  (Q:MvPolynomial Coord E):Prop where
 heavy:Heavy B P S j s v l ((r.c+1:ℚ)/l) r.surface
 jets:JetData f ι u d j S 3 n
 law:Q∈P
 sep:pderiv 3 Q∉P
 regular:∀z∈S,(scalarMotion d Q).Regular d (j z)
 speed₁:(scalarMotion d Q).Small B.S s
 speed₂:(scalarMotion d Q).Small B.T v
 tangent:Tangent ((scalarMotion d Q).differential d) P
 singular:(scalarMotion d Q).check d basis ι u n r.x∈P
theorem JetData.toInvariant[CharP E p][Infinite E]
  (h:JetData f ι u d j T 3 n)(hs:Speeds B l s v)
  (hr:r.Valid basis.d)(hn:2*r.x≤n)(hp:18700<p)
  (hQ:Law Q 3 b w)(hb:2*(b-1)≤ s)(hw:2*(w-3)+1≤v)
  (ha:∀z∈T,eval (j z) (pderiv 3 Q)≠0)
  (hH:Q∈P)(hH':pderiv 3 Q∉P)(bmax:b≤251)
  (hR:R∈P)(hR':Prime R)(hR'':R.totalDegree≤251)
  (haux:∃F,F∉Ideal.span {R}∧F.totalDegree≤7652 ∧
   ∀z∈T,eval (j z) F=0)
  (ht:Heavy B P T j s v l ((r.c+1:ℚ)/l) r.surface):
  Invariant P T basis ι u d j n r B l s v Q:=by
 have h₁:(scalarMotion d Q).Small B.S s:=by rw[hs.first];exact hQ.first hs.ordinary hb
 have h₂:(scalarMotion d Q).Small B.T v:=by rw[hs.second];exact hQ.second hw
 have hv (z:K) (hz:z∈T):(scalarMotion d Q).Regular d (j z):=
  (h.aligned z hz).full_regular (by rw[←aeval_eq_eval];exact ht.sites z hz Q hH) (ha z hz)
 exact⟨ht,h,hH,hH',hv,h₁,h₂,ht.implies_tangent hs hp hr.bounds.2.2.2.2.2.1
  hQ hb hw h.aligned ha hH hH' bmax hR hR' hR'' haux,
  ht.singular hr hn h hv rfl h₁ h₂⟩
end Aster71
end
end
/- AsterThreshold71 -/
section
/-! Numerical endpoint after discarding the zero separant. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {n b s v l w p:ℕ}{Q:MvPolynomial Coord E}{x:Coord→E}{i:Coord}
 {f:Family}{ι:K →+* E}{u:E}{j:K→ Coord→E}
 {T S:Finset K}{B:Box Coord}{r:Rate}{basis:f.Basis}
 {P:Ideal (MvPolynomial Coord E)}
theorem Rate.Valid.scalar_end{m:ℕ}(h:r.Valid m):
  ((r.c+1:ℚ)/l)*(r.surface/l)+((r.c+1:ℚ)/l)*(1/l) ≤
   7717500000/(l:ℚ)^2:=by
 rw[div_mul_div_comm,div_mul_div_comm,←add_div,pow_two]
 apply div_le_div_of_nonneg_right _ (by positivity)
 have hh:=h.charges.2.2.1
 have hk:=h.tight
 have ht:(r.c+1)*r.surface+(r.c+1)*1≤7717500000:=by omega
 exact_mod_cast ht
theorem Rate.Valid.scalar_direct{m:ℕ}(h:r.Valid m):
  ((r.c+1:ℚ)/l)*(r.surface/l)≤7717500000/(l:ℚ)^2:=
 by
  have hk:0≤((r.c+1:ℚ)/l)*(1/l):=by positivity
  exact(le_add_of_nonneg_right hk).trans h.scalar_end
end Aster71
end
end
/- AsterStrong71 -/
section
/-! A conditional surface estimate with only the regular invariant
determinant obstruction remaining. The auxiliary equation can have any
degree up to the stated physical cap. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {n b s v l w p:ℕ}{Q:MvPolynomial Coord E}{x:Coord→E}{i:Coord}
 {f:Family}{ι:K →+* E}{u:E}{j:K→ Coord→E}
 {T S:Finset K}{B:Box Coord}{r:Rate}{basis:f.Basis}
 {P:Ideal (MvPolynomial Coord E)}
theorem JetData.strong[CharP E p][Infinite E]
  (h:JetData f ι u d j T 3 n)(hs:Speeds B l s v)
  (hr:r.Valid basis.d)(hn:2*r.x≤n)(hn':2*r.beta≤n)
  (hl:l≤r.c)(hp:18700<p)
  (hQ:Law Q 3 b w)(hb:2*(b-1)≤ s)(hw:2*(w-3)+1≤v)
  (hi:3∈Q.vars)(bmax:b≤251)(hq:Prime Q)
  (haux:∃F,F∉Ideal.span {Q}∧F.totalDegree≤7652∧ ∀z∈T,eval (j z) F=0)
  (hex:∀P,Q∈P→ ∀S⊆T, ∀F,Derived d Q F →
   Invariant P S basis ι u d j n r B l s v F→False):
  RateCap (B.chart E) (Ideal.span {Q}) T j (fun _=>1) 2 (7717500000/(l:ℚ)^2):=by
 intro P hP hprime hdim
 let U:=incident P T j
 let C:=(r.c+1:ℚ)/l
 let A:=C*((r.surface:ℚ)/l)
 let M:=coeff (B.chart E) P 2
 have hm:0≤M:=coeff_nonneg hdim.le
 have hC:0≤C:=by unfold C;positivity
 have hU:U⊆T:=incident_sub
 have hv (z:K) (hz:z∈U):j z∈zeroLocus E P:=(mem_incident.mp hz).2
 have hj:=h.sub hU (le_refl 3)
 have hc:=((hj.curve hQ hi (by omega:b<p) hs hb hw hr hn' hl).restrict hP)
 have hbase:=hP (Ideal.mem_span_singleton_self Q)
 rw[←load_incident]
 by_cases hh:Cap (load P U j (fun _=>1)) 2 (A*M)
 · exact cap_mono hh (fun _=>le_rfl) (mul_le_mul_of_nonneg_right hr.scalar_direct hm)
 have he:Heavy B P U j s v l C r.surface:=
  ⟨hprime,hdim,hv,hs.pos,hs.horizontal,hs.vertical,hC,hc,hh⟩
 have hR:49584≤r.surface:=hr.bounds.2.2.2.2.2.1
 obtain⟨F,a,hf,hf',hder,hmem,hunk⟩:=
  he.full hs hj.aligned (by omega) hQ hi (by omega:b<p) hbase
 let S:=U.filter (fun z=>eval (j z) (pderiv 3 F)≠0)
 have hS:S⊆U:=filter_subset _ _
 have hwt:2*(a-3)+1≤v:=by omega
 have ha:Cap (load P S j (fun _=>1)) 2 (A*M):=by
  by_contra h'
  have he':Heavy B P S j s v l C r.surface:=
   ⟨hprime,hdim,fun z hz=>hv z (hS hz),hs.pos,hs.horizontal,hs.vertical,
    hC,hc.sub hS,h'⟩
  obtain⟨G,hg,hg',hg''⟩:=haux
  apply hex P hbase S (Subset.trans hS hU) F hder
  exact(hj.sub hS (le_refl 3)).toInvariant hs hr hn hp hf hb hwt
   (fun z hz=>(mem_filter.mp hz).2) hmem hunk bmax hbase hq (hQ.ordinary.trans bmax)
   ⟨G,hg,hg',fun z hz=>hg'' z (hU (hS hz))⟩ he'
 have ht:=hc.discard (d:=2) hC Dp le_rfl hprime hdim hunk
  (hf.allowed hs hb hwt) (a:=A) ha
 exact cap_mono ht (fun _=>le_rfl) (mul_le_mul_of_nonneg_right hr.scalar_end hm)
end Aster71
end
end
/- AsterOrbit71 -/
section
/-! The coordinate field of an invariant component inherits a derivation.
Its translated stream satisfies the full coefficient recurrence, as soon
as the velocity denominator has its prescribed derivative. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical
variable{E F:Type} [Field E][Field F]{d:Derivation ℤ E E}
 {φ:MvPolynomial (Fin 4) E →+* F}{δ:Derivation ℤ F F}{M:Motion E (Fin 4)}
 {n a b k x:ℕ}{u:E}{ι:K →+* E}
structure Orbit(φ:MvPolynomial (Fin 4) E →+* F) (M:Motion E (Fin 4))
  (d:Derivation ℤ E E)(δ:Derivation ℤ F F):Prop where
 coeff:∀P,φ (M.differential d P)=φ M.D*δ (φ P)
 denom:φ M.D≠0
 rate:φ M.R=δ (φ M.D)
namespace Orbit
theorem exists_orbit(h:Fractions φ)(ht:Tangent (M.differential d) (RingHom.ker φ))
  (hu:φ M.D≠0)(hr:φ (M.differential d M.D)=φ M.D*φ M.R):
  ∃δ,Orbit φ M d δ:=by
 obtain⟨D,hD⟩:=h.extend ht
 let δ:Derivation ℤ F F:=(φ M.D)⁻¹•D
 have he (P:MvPolynomial (Fin 4) E):φ (M.differential d P)=φ M.D*δ (φ P):=by
  change _=φ M.D*((φ M.D)⁻¹*D (φ P))
  rw[←mul_assoc,mul_inv_cancel₀ hu,one_mul,hD]
 exact⟨δ,he,hu,mul_left_cancel₀ hu (hr.symm.trans (he _))⟩
theorem base(h:Orbit φ M d δ)(c:E):
  δ (φ (C c))=φ (C (d c)):=by
 apply mul_left_cancel₀ h.denom
 rw[←h.coeff,Motion.differential,dr_C,map_mul]
theorem recurrence_aux(δ:Derivation ℤ F F)(a z y:F)(i:ℕ)
  (ha:a≠0)
  (h:a^(i+1)*y=(i+1:F)⁻¹*(a*δ (a^i*z)-(i:F)*(δ a*(a^i*z))))
  (hi:(i+1:F)≠0):
  δ z=(i+1:F)*y:=by
 have h₀:=advance δ a z (δ z/(i+1:F)) i hi (by rw[mul_div_cancel₀ _ hi])
 rw[mul_assoc (i:F)] at h₀
 have he:=mul_left_cancel₀ (pow_ne_zero (i+1) ha) (h.trans h₀)
 rw[he,mul_div_cancel₀ _ hi]
theorem horizontal(h:Orbit φ M d δ)(hc:∀i,i+1<n→(i+1:E)≠0):
  Horizontal δ (n-1) (unwind φ M.D (M.flow d) n):=by
 rw[Horizontal.recurrence]
 intro i hi
 have hi':i+1<n:=by omega
 have hi₀:(i+1:F)≠0:=by
  have he:=(map_ne_zero_iff (φ.comp MvPolynomial.C)
   (RingHom.injective _)).mpr (hc i hi')
  simpa using he
 apply recurrence_aux _ (φ M.D) _ _ _ h.denom _ hi₀
 have hh:=unwind_coeff h.denom (M.flow d) _ hi'
 rw[Motion.flow,Motion.step,←Motion.differential,map_mul,map_sub,map_mul,map_mul,h.coeff,
  h.rate,unwind_coeff h.denom _ i (by omega:i<n)] at hh
 have he:φ (C (i+1:E)⁻¹)=(i+1:F)⁻¹:=by
  change (φ.comp C) _=_
  rw[map_inv₀,map_add,map_natCast,map_one]
 rw[he] at hh
 simpa only[map_natCast,map_add,map_one] using hh.symm
end Orbit
end Aster71
end
end
/- AsterContinuation71 -/
section
/-! A short singular interpolation window on an invariant component
continues all the way through any Taylor prefix below the characteristic. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial
open scoped Classical
variable{E F:Type} [Field E][Field F]{d:Derivation ℤ E E}
 {a b k m n x:ℕ}{A B P Q V W:Polynomial E}
theorem continuation
  (hc:∀i<n,(i+1:E)≠0)
  (hv:¬ Polynomial.X∣V)(hw:¬ Polynomial.X∣W)
  (h₁:Horizontal d n V)(h₂:Horizontal d n W)
  (hx:k<x)(hn:2*x≤n+1)
  (hs:(square V W (x+k) (x-k)).det=0):
  ∃y,k≤y∧y<x∧ ∃q:Primitive V W k y (n+1),
   sweep d q.A=0∧sweep d q.B=0:=by
 obtain⟨A,B,ha⟩:=approx_of_singular hx hs
 obtain⟨y,hy,hxy,⟨p⟩⟩:=square_primitive ha hv hw
 have hd:2*y+1≤n:=by omega
 obtain⟨q,hA,hB⟩:=p.normalized hv (h₁.mono hd) (h₂.mono hd)
 have H:=(h₁.mul (Horizontal.of_zero hA)).add (h₂.mul (Horizontal.of_zero hB))
 have hcontact:=H.extend_order (X_pow_dvd_iff.mp q.contact 0 (by omega)) hc
 exact⟨y,hy,hxy,⟨q.A,q.B,q.nonzeroA,q.nonzeroB,q.gcd,
  q.capA,q.capB,q.full,hcontact⟩,hA,hB⟩
theorem continue_n(hn:2*x≤n)(hc:∀i,i+1<n→(i+1:E)≠0)
  (hv:¬ Polynomial.X∣V)(hw:¬ Polynomial.X∣W)
  (h₁:Horizontal d (n-1) V)(h₂:Horizontal d (n-1) W)
  (hx:k<x)(hs:(square V W (x+k) (x-k)).det=0):
  ∃y,k≤y∧y<x∧ ∃q:Primitive V W k y n,
   sweep d q.A=0∧sweep d q.B=0:=by
 have hh:=continuation (n:=n-1) (fun i hi=>hc i (by omega)) hv hw h₁ h₂ hx (by omega) hs
 rwa[Nat.sub_add_cancel (by omega:1≤n)] at hh
end Aster71
end
end
/- AsterPair71 -/
section
/-! The reconstructed pair over the differential field of a prime. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical
variable{E F:Type} [Field E][Field F]{d:Derivation ℤ E E}
 {φ:MvPolynomial (Fin 4) E →+* F}{δ:Derivation ℤ F F}{M:Motion E (Fin 4)}
 {n a b k x:ℕ}{u:E}{ι:K →+* E}
variable{f:Family}{b:f.Basis}
def baseMap(φ:MvPolynomial (Fin 4) E →+* F):E →+* F:=
 φ.comp MvPolynomial.C
def row(φ:MvPolynomial (Fin 4) E →+* F)(ι:K →+* E)(u:E)
  (G:Polynomial F)(P Q:Polynomial K):=
 (translate ι u P).map (baseMap φ)-(translate ι u Q).map (baseMap φ)*G
abbrev ProjectivePair(φ:MvPolynomial (Fin 4) E →+* F) (b:f.Basis)
  (ι:K →+* E)(u:E)(G:Polynomial F)(x n:ℕ):=
 Primitive (row φ ι u G b.P b.Q) (row φ ι u G b.R b.S) b.d x n
namespace Orbit
variable(h:Orbit φ M d δ)
include h
theorem translate_fixed(hc:∀a,d (ι a)=0)(hu:d u=1)(P:Polynomial K):
  sweep δ ((translate ι u P).map (baseMap φ))=0:=by
 have hρ (a:E):δ (baseMap φ a)=baseMap φ (d a):=h.base a
 ext i
 rw[sweep_coeff,coeff_map,coeff_map,hρ,translated_derivative hc hu,
  map_mul,map_add,map_natCast,map_one,sub_self,coeff_zero]
theorem horizontal_row(hc:∀a,d (ι a)=0)(hu:d u=1)
  (hchar:∀i,i+1<n→(i+1:E)≠0)(P Q:Polynomial K):
  Horizontal δ (n-1) (row φ ι u (unwind φ M.D (M.flow d) n) P Q):=
 (Horizontal.of_zero (n:=n-1) (h.translate_fixed hc hu P)).sub
  ((Horizontal.of_zero (n:=n-1) (h.translate_fixed hc hu Q)).mul (h.horizontal hchar))
theorem pair (hc : ∀ a, d (ι a) = 0) (hu : d u = 1)
    (hchar : ∀ i, i+1 < n → (i+1:E) ≠ 0)
    (hf : ∀ i, nodeAt ι u i ≠ 0)
    (hm : ∀ c, φ (MvPolynomial.X M.value) ≠ baseMap φ c)
    (hx : b.d < x) (hn : 2*x ≤ n) (hs : φ (M.check d b ι u n x) = 0) :
    ∃ y, b.d ≤ y ∧ y < x ∧
      ∃ q : ProjectivePair φ b ι u (unwind φ M.D (M.flow d) n) y n,
        sweep δ q.A = 0 ∧ sweep δ q.B = 0 := by
  have hh := b.source_generic ι u hf (φ:=φ) (ρ:=baseMap φ) (G:=M.flow d)
    (fun _ => rfl) h.denom (by rw [Motion.flow];exact hm) (by omega : 0<n)
  have hv := (hh.presents.square_zero (by omega : x+b.d+(x-b.d) ≤ n)).mp hs
  have hc' (i : ℕ) (hi : i+1 < n) : (i+1:F) ≠ 0 := by
    simpa only [map_add,map_natCast,map_one] using
      (map_ne_zero_iff (baseMap φ) (baseMap φ).injective).mpr (hchar i hi)
  have hm₁ := h.horizontal_row hc hu hchar b.P b.Q
  have hm₂ := h.horizontal_row hc hu hchar b.R b.S
  exact continue_n (d:=δ) (E:=F) (k:=b.d) (x:=x) hn hc' hh.liveL hh.liveR hm₁ hm₂ hx hv
end Orbit
end Aster71
end
end
/- AsterRecon71 -/
section
/-! Applying the reconstructed pair to a moving scalar surface. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {n b s v l w p:ℕ}{Q:MvPolynomial Coord E}{x:Coord→E}{i:Coord}
 {f:Family}{ι:K →+* E}{u:E}{j:K→ Coord→E}
 {T S:Finset K}{B:Box Coord}{r:Rate}{basis:f.Basis}
 {P:Ideal (MvPolynomial Coord E)}
variable{F:Type} [Field F]{φ:MvPolynomial Coord E →+* F}{c:ℚ}{m:ℕ}
theorem Heavy.moving (h : Heavy B (RingHom.ker φ) T j s v l c m)
    (h₁ : 1 ≤ c*((m:ℚ)/l)) (hi : Set.InjOn (fun z => j z 0) (T : Set K)) :
    ∀ a, φ (MvPolynomial.X 0) ≠ baseMap φ a := by
  intro a ha
  have hx : MvPolynomial.X 0 - C a ∈ RingHom.ker φ := by
    rw [RingHom.mem_ker,map_sub]
    exact sub_eq_zero.mpr ha
  have he (z : K) (hz : z ∈ T) : j z 0 = a := by
    have h' := h.sites z hz _ hx
    rwa [aeval_eq_eval,eval_sub,eval_X,eval_C,sub_eq_zero] at h'
  have ht : T.card ≤ 1 := card_le_one.mpr fun z hz y hy => hi hz hy
    ((he z hz).trans (he y hy).symm)
  exact h.excess (load_unit h.dim_eq (le_trans (by exact_mod_cast ht) h₁))
theorem scalar_rate(d:Derivation ℤ E E)(Q:MvPolynomial Coord E):
  (scalarMotion d Q).differential d (scalarMotion d Q).D =
   (scalarMotion d Q).D*(scalarMotion d Q).R:=by
 have he (P:MvPolynomial Coord E):
   (scalarMotion d Q).differential d P =
    pderiv 3 Q*(Implicit.delta d (after 3) Q 3 P):=by
  unfold scalarMotion Motion.differential Implicit.delta
  rw[dr_apply,dr_apply]
  simp only[Implicit.motion,mul_add,mul_sum,mul_assoc]
 rw[he]
 simp only[scalarMotion,Implicit.motion,Derivation.leibniz,smul_eq_mul]
 ring
structure Reconstruction(φ:MvPolynomial Coord E →+* F) (basis:f.Basis)
  (ι:K →+* E)(u:E)(M:Motion E Coord)(d:Derivation ℤ E E)
  (n x:ℕ) where
 deriv:Derivation ℤ F F
 orbit:Orbit φ M d deriv
 moving:∀a,φ (MvPolynomial.X M.value)≠baseMap φ a
 clear:Fractions φ
 size:ℕ
 lower:basis.d≤ size
 upper:size<x
 pair:ProjectivePair φ basis ι u (unwind φ M.D (M.flow d) n) size n
 left:sweep deriv pair.A=0
 right:sweep deriv pair.B=0
theorem Invariant.reconstruct(h:Invariant P T basis ι u d j n r B l s v Q)
  (hr:r.Valid basis.d)(hn:2*r.x≤n)(hl:l≤r.c)(ht:l≤r.surface):
  ∃(F:Type) (_:Field F) (φ:MvPolynomial Coord E →+* F),P=RingHom.ker φ ∧
   Nonempty (Reconstruction φ basis ι u (scalarMotion d Q) d n r.x):=by
 obtain⟨F,inst,φ,rfl,hh⟩:=fraction_point P h.heavy.prime
 have hD:φ (scalarMotion d Q).D≠0:=by
  have h₀:φ (pderiv 3 Q)≠0:=h.sep
  simpa only[scalarMotion,Implicit.motion,map_mul,mul_ne_zero_iff,and_self] using h₀
 obtain⟨δ,hδ⟩:=Orbit.exists_orbit hh h.tangent hD (by rw[scalar_rate,map_mul])
 have hl':=h.heavy.scale
 have h₁:1≤(r.c+1:ℚ)/l:=by
  rw[le_div_iff₀ (by positivity),one_mul]
  exact_mod_cast (show l≤r.c+1 by omega)
 have h₂:1≤(r.surface:ℚ)/l:=by rw[le_div_iff₀ (by positivity),one_mul];exact_mod_cast ht
 have hm:=h.heavy.moving (one_le_mul_of_one_le_of_one_le h₁ h₂) h.jets.values
 obtain⟨hd,hx,_⟩:=hr.bounds
 obtain⟨y,hy,hy',q,hq,hq'⟩:=hδ.pair (b:=basis) h.jets.constant h.jets.unit
  h.jets.char h.jets.fresh hm (by omega:basis.d<r.x) hn (RingHom.mem_ker.mp h.singular)
 exact⟨F,inst,φ,rfl,⟨⟨δ,hδ,hm,hh,y,hy,hy',q,hq,hq'⟩⟩⟩
end Aster71
end
end
/- AsterBack71 -/
section
/-! Normalization at infinity and translation back to the independent physical variable. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Matrix Polynomial Finset Koala73.Geometry
open scoped Classical
variable{E F σ:Type} [Field E][Field F]{D:MvPolynomial σ E}
 {P Q:Polynomial (MvPolynomial σ E)}{V W A B:Polynomial F}
 {d x k a b m n t r c s:ℕ}{w:σ→ℕ}
 {φ:MvPolynomial σ E →+* F}{ρ:E →+* F}
 {e:(Fin m ⊕ Fin k) ≃ Col a b}
def back(ρ:E →+* F)(u:E)(z:F)(A:Polynomial F):=
 C z*taylor (-(ρ u)) A
theorem back_eval(u y:E)(z:F):
  eval (ρ y) (back ρ u z A)=z*eval (ρ (y-u)) A:=by
 rw[back,eval_mul,eval_C,taylor_eval,map_sub,sub_eq_add_neg]
theorem back_degree(ρ:E →+* F)(u:E){z:F}(hz:z≠0)(A:Polynomial F):
  (back ρ u z A).natDegree=A.natDegree:=by
 rw[back,natDegree_C_mul hz,natDegree_taylor]
theorem back_fixed{δ:Derivation ℤ F F}{u:E}
  (hu:δ (ρ u)=1)(hA:sweep δ A=0){z:F}(hz:δ z=0):
  coeffDer δ (back ρ u z A)=0:=by
 rw[back,Derivation.leibniz,sweep_back hu hA,coeffDer_C,hz,map_zero,smul_zero,smul_zero,zero_add]
theorem back_unit(ρ:E →+* F)(u:E)(hA:A≠0):
  (back ρ u A.leadingCoeff⁻¹ A).coeff A.natDegree=1:=by
 rw[back,coeff_C_mul,coeff_taylor_natDegree,
  inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hA)]
theorem back_scale_fixed{δ:Derivation ℤ F F}{v:F}
  (hv:δ v=1)(hA:sweep δ A=0):δ A.leadingCoeff⁻¹=0:=by
 have h:=congrArg (fun p:Polynomial F=>p.coeff A.natDegree) (sweep_back hv hA)
 rw[coeffDer_coeff,coeff_taylor_natDegree,coeff_zero] at h
 rw[Derivation.leibniz_inv,h]
 simp
theorem Common.back[Infinite E](H:Common φ ρ e D P Q A B)
  (h:Budget w c s n P Q)(hD:WeightCap w c D)
  (ha:a=x+d+k)(hb:b+d=x+k)(hm:m=2*x+k)(hd:d≤x)(hn:m≤n)
  (u:E){z:F}(hz:z≠0):
  ∃v:F,v≠0∧ ∀(y:Fin k→Bool) (l:Fin k→ℕ),
   Fits φ w (tariff d x k (x+d)*c+m*s)
    (v * ∏i,(if y i then Aster71.back ρ u z A else Aster71.back ρ u z B).coeff (l i)):=by
 let g:=((φ D)^baseWeight a b)⁻¹*(φ D)^tailWeight (x+d) k*H.c
 have hg:g≠0:=mul_ne_zero (mul_ne_zero (inv_ne_zero (pow_ne_zero _ H.unit))
   (pow_ne_zero _ H.unit)) H.ne
 refine⟨g*(z^k)⁻¹,mul_ne_zero hg (inv_ne_zero (pow_ne_zero _ hz)),fun y l=> ?_⟩
 refine Fits.prod_coeff H.coeff
  (fun i=>if y i then Aster71.back ρ u z A else Aster71.back ρ u z B) _ ?_ l
 intro p hp
 have he (i:Fin k):
   eval (ρ (p i)) (if y i then Aster71.back ρ u z A else Aster71.back ρ u z B) =
   z*eval (ρ (p i-u)) (if y i then A else B):=by
  cases hy:y i<;>exact back_eval _ _ _
 simp_rw [he]
 rw[prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,mul_assoc g,
  inv_mul_cancel_left₀ (pow_ne_zero _ hz)]
 exact H.evals h hD ha hb hm hd hn (fun i=>p i-u)
  (fun _ _ h=>hp (sub_left_inj.mp h)) y
end Aster71
end
end
/- AsterBlockBound71 -/
section
/-! Block degree bound with the same constants for scalar and graph motions. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical
variable{E F:Type} [Field E][Field F]{d:Derivation ℤ E E}
 {φ:MvPolynomial (Fin 4) E →+* F}{δ:Derivation ℤ F F}{M:Motion E (Fin 4)}
 {n a k x s:ℕ}{w:Fin 4→ℕ}{r:Rate}{u:E}{ι:K →+* E}
variable{f:Family}{b:f.Basis}
theorem Rate.Valid.block(h:r.Valid a)(hk:k=1000000)
  (hd:a≤x)(hx:x<r.x)(s:ℕ):
  tariff a x k (x+a)*s+(2*x+k)*s≤k*(51000*s):=by
 rw[←add_mul,←mul_assoc]
 apply Nat.mul_le_mul_right
 obtain⟨_,_,_,_,hh⟩:=h.charges
 have h1:=Nat.mul_le_mul hd hd
 have h2:=Nat.mul_le_mul hx.le hx.le
 unfold Rate.wt at hh
 unfold tariff
 rw[←hk] at hh
 have he:k*51000=51000000000:=by rw[hk]
 rw[he]
 have h3:=Nat.mul_le_mul_right k (Nat.add_le_add_right hx.le a)
 rw[mul_comm k (x+a)]
 rw[show r.x+a+2=(r.x+a)+2 from rfl,add_mul] at hh
 clear * - hk hx hh h1 h2 h3; omega
namespace Reconstruction
variable(h:Reconstruction φ b ι u M d n x)
def A:=back (baseMap φ) u h.pair.A.leadingCoeff⁻¹ h.pair.A
def B:=back (baseMap φ) u h.pair.A.leadingCoeff⁻¹ h.pair.B
include h in
theorem center(hu:d u=1):h.deriv (baseMap φ u)=1:=by
 have he:h.deriv (baseMap φ u)=baseMap φ (d u):=h.orbit.base _
 rw[he,hu,map_one]
include h in
theorem fixed(hu:d u=1):coeffDer h.deriv h.A=0∧coeffDer h.deriv h.B=0:=
 let hf:=back_scale_fixed (h.center hu) h.left
 ⟨back_fixed (h.center hu) h.left hf,back_fixed (h.center hu) h.right hf⟩
include h in
theorem normalized:h.A.coeff h.pair.A.natDegree=1:=
 back_unit _ _ h.pair.nonzeroA
end Reconstruction
end Aster71
end
end
end
end
section
-- SweepScalar
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{n p:ℕ}
 {P:Ideal (MvPolynomial Coord E)}{H F Q:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{B:Box Coord}{s v l r:ℕ}{c:ℚ}{J:Type}
 {T:Finset J}{u:J→ Coord→E}
theorem Heavy.wide_scalar_tangent[CharP E p][Infinite E]
  (h:Heavy B P T u s v l c r)(hs:Speeds B l s v)(hc:Controlled B D T u s v)
  (hp:17000<p)(hr:49000≤r)
  (hH:H∈P)(hH':pderiv 3 H∉P)(hb:H.totalDegree≤229)
  (hD:D H∈Ideal.span {H})
  (haux:∀Q∈P,Prime Q→Q∣H→pderiv 3 Q∉P →
   ∃F,F∉Ideal.span {Q}∧F.totalDegree≤7652∧ ∀z∈T,eval (u z) F=0):
  Tangent D P:=by
 have ht:=(Tangent.principal hD).inside ((Ideal.span_singleton_le_iff_mem _).mpr hH)
  (Ideal.mem_span_singleton_self H) 17000
 obtain⟨Q,hq,hq',hd,hq₁,hq₂⟩:=regular_factor h.prime hH hH' ht
 have h₀:H≠0:=by rintro rfl;exact hH' (by simp)
 have hb':=(totalDegree_le_of_dvd_of_isDomain hd h₀).trans hb
 by_cases he:affineDegree P≤106
 · apply Tangent.low h.prime h.dim_eq hq' hq hq₁ hq₂ hp (by omega)
   intro F hf hf'
   have hl:F.totalDegree≤106:=by exact_mod_cast hf'.trans he
   exact h.impose hs hc (fun z hz=>by rw[←aeval_eq_eval];exact h.sites z hz F hf) (by omega)
 obtain⟨F,hf,hf',hfv⟩:=haux Q hq hq' hd hq₁
 have t:=h.impose hs hc hfv (n:=17000) (by omega)
 apply Tangent.test h.prime h.dim_eq hq' hf hq₂ t hp
 have h₁:(Q.totalDegree:ℚ)≤229:=by exact_mod_cast hb'
 have h₂:(F.totalDegree:ℚ)≤7652:=by exact_mod_cast hf'
 have h₃:=mul_le_mul h₁ h₂ (by positivity) (by positivity)
 norm_num
 linarith only[h₃,he]
end Aster71
end
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {n b s v l w p:ℕ}{Q:MvPolynomial Coord E}{x:Coord→E}{i:Coord}
 {f:Family}{ι:K →+* E}{u:E}{j:K→ Coord→E}
 {T S:Finset K}{B:Box Coord}{r:Rate}{basis:f.Basis}
 {P:Ideal (MvPolynomial Coord E)}
variable{M:Motion E Coord}{R:MvPolynomial Coord E}{c:ℚ}{m:ℕ}
theorem Heavy.wide_implies_tangent[CharP E p][Infinite E]
  (h:Heavy B P T j s v l c m)(hs:Speeds B l s v)(hp:17000<p)
  (hr:49000≤ m)
  (hQ:Law Q 3 b w)(hb:2*(b-1)≤ s)(hw:2*(w-3)+1≤v)
  (hx:∀z∈T,Aligned d (j z) 3)
  (ha:∀z∈T,eval (j z) (pderiv 3 Q)≠0)
  (hH:Q∈P)(hH':pderiv 3 Q∉P)(bmax:b≤229)
  (hR:R∈P)(hR':Prime R)(hR'':R.totalDegree≤229)
  (haux:∃F,F∉Ideal.span {R}∧F.totalDegree≤7652 ∧
   ∀z∈T,eval (j z) F=0):
  Tangent ((scalarMotion d Q).differential d) P:=by
 have hv (z:K) (hz:z∈T):eval (j z) Q=0:=by
  rw[←aeval_eq_eval];exact h.sites z hz Q hH
 refine h.wide_scalar_tangent hs (hQ.controlled hs hb hw hx hv ha) hp hr hH hH'
  (hQ.ordinary.trans bmax) (by rw[scalar_fixed];exact Ideal.zero_mem _) ?_
 intro F _ hF _ _
 by_cases hd:F∣R
 · obtain⟨L,hL,hL',hs⟩:=haux
   have hd':R∣F:=(hF.irreducible.associated_of_dvd hR'.irreducible hd).symm.dvd
   exact⟨L,fun he=>hL (Ideal.mem_span_singleton.mpr (hd'.trans
    (Ideal.mem_span_singleton.mp he))),hL',hs⟩
 exact⟨R,fun he=>hd (Ideal.mem_span_singleton.mp he),hR''.trans (by decide),
  fun z hz=>by rw[←aeval_eq_eval];exact h.sites z hz R hR⟩
end Aster71
end
end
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
  · exact(natDegree_mul_le ..).trans (by clear * - hq ih hd; omega)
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
theorem Continued.singular (g : Continued ψ b ι u M d A B y n)
    (hy : y < s) (hn : 2*s ≤ n) :
    ψ (M.check d b ι u n s) = 0 := by
  obtain ⟨p,hA,hB⟩ := g.pair
  have hd := p.capB
  have hh := b.source_generic ι u g.fresh (φ:=ψ) (ρ:=baseMap ψ) (G:=M.flow d)
    (fun _ => rfl) g.denom (by rw [Motion.flow];exact g.moving) (by omega : 0<n)
  exact (hh.presents.square_zero (by omega : s+b.d+(s-b.d) ≤ n)).mpr (p.singular hy hn)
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
  (fun n=>by unfold U;rw[Nat.add_sub_cancel];omega) ?_ (by decide) (by omega) (by simpa using hb)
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
  (hp:p.natDegree≤234368)(hq:q.natDegree≤102332)(hw':w.natDegree≤132023)
  (hn:234441<n):
  LocalData (RingHom.ker π) x p q w (M.D^n) (rawError M d w n) n:=by
 refine⟨hq,?_,by omega,?_,rawError_zero hw,hc.enough,fun i hi=>
  cleared_convolution hd w i hi (h i hi)⟩
 · have h':(w.map (MvPolynomial.C (σ:=σ))).natDegree≤132023:=(natDegree_map_le ..).trans hw'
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
 have hw':(translate ρ v (f.g z)).natDegree≤132023:=by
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
theorem PolyBox.short(h:PolyBox k w₀ R)
  (hw:w₀≤1100000000)(ht:R.totalDegree≤251):ShortEq k R:=by
 obtain⟨F,rfl,hF⟩:=h.descent
 have hf:F.support=(MvPolynomial.map ν F).support:=
  (support_map_of_injective _ (IsFractionRing.injective ..)).symm
 have hm (i) (hi:i∈F.support):Finsupp.degree i≤251:=
  (le_totalDegree (hf ▸ hi)).trans ht
 refine⟨F,1044,1135000000,⟨?_,?_⟩,by decide,rfl⟩
 · intro i hi
   have he:=hm i hi
   have hw':=hF i
   omega
 · intro i hi
   have ht':WeightCap Fin.val (251*3) (MvPolynomial.map ν F):=
    (weight_ordinary (k:=3) (fun j:Coord=>by omega) _).mono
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
  RateCap (B₀.chart E) (Ideal.span {R}) T j₀ (fun _=>1) 2 (7717500000/(l:ℚ)^2):=by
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
 clear * - ha; omega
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
 clear * - hg hdeg hmax; omega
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
section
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
theorem PolyBox.wide_short(h:PolyBox k w₀ R)
  (hw:w₀≤1100000000)(ht:R.totalDegree≤229):ShortEq k R:=by
 obtain⟨F,rfl,hF⟩:=h.descent
 have hf:F.support=(MvPolynomial.map ν F).support:=
  (support_map_of_injective _ (IsFractionRing.injective ..)).symm
 have hm (i) (hi:i∈F.support):Finsupp.degree i≤229:=
  (le_totalDegree (hf ▸ hi)).trans ht
 refine⟨F,932,1133000000,⟨?_,?_⟩,by decide,rfl⟩
 · intro i hi
   have he:=hm i hi
   have hw':=hF i
   omega
 · intro i hi
   have ht':WeightCap Fin.val (229*3) (MvPolynomial.map ν F):=
    (weight_ordinary (k:=3) (fun j:Coord=>by omega) _).mono
     (Nat.mul_le_mul_right _ ht)
   have hx:=ht' i (hf ▸ hi)
   have hdeg:=hm i hi
   omega
theorem Derived.wide_short(h:Derived d R S)(hd:NaturalDeriv k d)
  (hR:PolyBox k w₀ R)(hw:w₀≤1100000000)(ht:R.totalDegree≤229):
  ShortEq k S:=(h.polyBox hd hR).wide_short hw (h.total ht)
end Aster71
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{b s v l k n r t:ℕ}
 {G:MvPolynomial Coord E}{P I:Ideal (MvPolynomial Coord E)}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
 {B:Box Coord}{j:K→ Coord→E}{T:Finset K}
structure Trace(B:Box Coord) (P:Ideal (MvPolynomial Coord E))
  (T:Finset K)(j:K→ Coord→E)(l s v r:ℕ):Prop where
 prime:P.IsPrime
 dim_eq:dim P=1
 speeds:Speeds B l s v
 inj:Set.InjOn j (T:Set K)
 sites:∀z∈T,j z∈zeroLocus E P
 excess:¬ Cap (load P T j (fun _=>1)) 1 ((r:ℚ)/l*coeff (B.chart E) P 1)
theorem Trace.contains(h:Trace B P T j l s v r)
  (hg:Tariff B s v G k)(ht:0<t)(hk:k≤t*r)
  (hv:∀z∈T,G∈thick (j z) t):G∈P:=by
 by_contra hne
 apply h.excess
 have ha:=hg.allowed h.speeds.pos h.speeds.horizontal h.speeds.vertical
 have hc:=curve_cut (v:=fun _=>t*1) h.inj h.prime h.dim_eq hne ha
  (fun z hz=>Ideal.mem_sup_right (by simpa using hv z hz))
 rw[load_scale (w:=fun _=>1)] at hc
 refine cap_cancel hc ht ?_
 rw[←mul_assoc,←mul_div_assoc,←Nat.cast_mul]
 exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
  (Nat.cast_le.mpr hk) (by positivity)) (coeff_nonneg h.dim_eq.le)
theorem Trace.still(h:Trace B P T j l s v r)
  (hg:Tariff B s v G k)(ht:0<t)(hk:k+n≤t*r)
  (hv:∀z∈T,G∈thick (j z) t)(hd:∀z∈T,Tangent D (thick (j z) t))
  (step:∀{a f},Tariff B s v f a→Tariff B s v (D f) (a+1)):
  Still D P n G:=by
 intro i hi
 have hu:Tariff B s v (D^[i] G) (k+i):=by
  clear hi
  induction i with
  | zero=>exact hg
  | succ i ih=>rw[Function.iterate_succ_apply'];exact step ih
 exact h.contains hu ht (by omega) (fun z hz=>(hd z hz).still (hv z hz) n i hi)
theorem Trace.impose(h:Trace B P T j l s v r)(hc:Controlled B D T j s v)
  (hg:G∈P)(he:G.totalDegree≤k*s)(hv:3*G.totalDegree≤k*v)
  (hn:k+n≤r):Still D P n G:=by
 have ha:Tariff B s v G k:=by
  constructor
  · rw[h.speeds.first]
    exact WeightCap.of_total he
  rw[h.speeds.second]
  apply(weight_ordinary (k:=3) (by intro i;omega) G).mono
  rwa[mul_comm]
 exact h.still ha (t:=1) (by decide) (by simpa using hn)
  (fun z hz=>thick_one.mpr (h.sites z hz G hg)) hc.samples hc.deriv
theorem trace_tangent[CharP E 2130706433]
  (hi:I.IsPrime)(hd:dim I=2)(hip:I≤P)
  (hp:P.IsPrime)(he:dim P=1)(ht:Tangent D I)
  (hg:G∉I)(hs:Still D P n G)(hn:n<2130706433)
  (hc:(G.totalDegree:ℚ)*affineDegree I<n*affineDegree P):Tangent D P:=by
 have ha:I⊔Ideal.span {G}≤Still.ideal D P n:=
  sup_le (fun _ h=>ht.inside hip h n) ((Ideal.span_singleton_le_iff_mem _).mpr hs)
 have hu:dim (I⊔Ideal.span {G})≤1:=(cut_drop hi hg).trans_eq (by rw[hd])
 apply Tangent.of_budget (B:=ordinary E Coord) hp hn hu ha
 refine(coeff_principal hi hd hg (show(ordinary E Coord).lifts G G.totalDegree
  from ⟨G,le_rfl,rfl⟩)).trans_lt ?_
 rw[ordinary_coeff hd,ordinary_coeff he] at hc
 norm_num[Nat.factorial] at hc ⊢
 linarith only[hc]
end Aster71
end
end
section
set_option linter.all false
set_option Elab.async false
section SurfaceGuardProof
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {n b s v l w p:ℕ}{Q:MvPolynomial Coord E}{x:Coord→E}{i:Coord}
 {f:Family}{ι:K →+* E}{u:E}{j:K→ Coord→E}
 {T S:Finset K}{B:Box Coord}{r:Rate}{basis:f.Basis}
 {P:Ideal (MvPolynomial Coord E)}
variable{F:Type} [Field F]{φ:MvPolynomial Coord E →+* F}{c:ℚ}{m:ℕ}
structure Stable(P:Ideal (MvPolynomial Coord E)) (S:Finset K)
  (basis:f.Basis)(ι:K →+* E)(u:E)(d:Derivation ℤ E E)
  (j:K→ Coord→E)(n:ℕ)(r:Rate)(B:Box Coord)(l s v:ℕ)
  (Q:MvPolynomial Coord E)(limit:ℕ:=50000):Prop where
 heavy:Heavy B P S j s v l ((r.c+1:ℚ)/l) limit
 jets:JetData f ι u d j S 3 n
 law:Q∈P
 sep:pderiv 3 Q∉P
 regular:∀z∈S,(scalarMotion d Q).Regular d (j z)
 speed₁:(scalarMotion d Q).Small B.S s
 speed₂:(scalarMotion d Q).Small B.T v
 tangent:Tangent ((scalarMotion d Q).differential d) P
 singular:(scalarMotion d Q).check d basis ι u n r.x∈P
theorem Stable.reconstruct{limit:ℕ}(h:Stable P T basis ι u d j n r B l s v Q limit)
  (hr:r.Valid basis.d)(hn:2*r.x≤n)(hl:l≤r.c)(ht:l≤49584)(hn₀:49000≤limit):
  ∃(F:Type) (_:Field F) (φ:MvPolynomial Coord E →+* F),P=RingHom.ker φ ∧
   Nonempty (Reconstruction φ basis ι u (scalarMotion d Q) d n r.x):=by
 obtain⟨F,inst,φ,rfl,hh⟩:=fraction_point P h.heavy.prime
 have hD:φ (scalarMotion d Q).D≠0:=by
  have h₀:φ (pderiv 3 Q)≠0:=h.sep
  simpa only[scalarMotion,Implicit.motion,map_mul,mul_ne_zero_iff,and_self] using h₀
 obtain⟨δ,hδ⟩:=Orbit.exists_orbit hh h.tangent hD (by rw[scalar_rate,map_mul])
 have hl':=h.heavy.scale
 have h₀:1≤((r.c+1:ℚ)/l)*((limit:ℚ)/l):=by
  rw[div_mul_div_comm,le_div_iff₀ (by positivity),one_mul]
  have hc:=hr.bounds.2.2.2.1
  exact_mod_cast (Nat.mul_le_mul ht ht).trans ((by decide:49584*49584≤95000*49000).trans
   (Nat.mul_le_mul (by omega) hn₀))
 have hm:=h.heavy.moving h₀ h.jets.values
 obtain⟨hd,hx,_⟩:=hr.bounds
 obtain⟨y,hy,hy',q,hq,hq'⟩:=hδ.pair (b:=basis) h.jets.constant h.jets.unit
  h.jets.char h.jets.fresh hm (by omega:basis.d<r.x) hn (RingHom.mem_ker.mp h.singular)
 exact⟨F,inst,φ,rfl,⟨⟨δ,hδ,hm,hh,y,hy,hy',q,hq,hq'⟩⟩⟩
end Aster71
end
end SurfaceGuardProof
noncomputable section
namespace Aster71
set_option backward.isDefEq.respectTransparency false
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
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
theorem scale_short(c r l q v:ℕ)(L C₀:ℚ)
  (hc:95000≤c)(hr:49000≤r)(hl:0<l)
  (hs:l=3*q)(hv:0<v)(hp:0<L)(he:L*((q*v:ℕ):ℚ)^2≤C₀):
  30000000*v*L≤((c+1:ℚ)/l)*(r/l)*C₀:=by
 apply le_trans _ (mul_le_mul_of_nonneg_left he (by positivity:
   0≤((c+1:ℚ)/l)*(r/l)))
 rw[div_mul_div_comm,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
 rw[hs]
 push_cast
 have hc':(95000:ℚ)≤c:=by exact_mod_cast hc
 have hr':(49000:ℚ)≤r:=by exact_mod_cast hr
 have hv':(1:ℚ)≤v:=by exact_mod_cast (show 1≤v from hv)
 have hh:(270000000:ℚ)≤(c+1:ℚ)*r*v:=
  calc
   _≤(95000:ℚ)*49000*1:=by norm_num
   _≤_:=mul_le_mul (mul_le_mul (by linarith only[hc']) hr'
     (by norm_num) (by positivity)) hv' (by norm_num) (by positivity)
 calc
  _=270000000*(L*q^2*v):=by ring
  _≤((c+1:ℚ)*r*v)*(L*q^2*v):=mul_le_mul_of_nonneg_right hh (by positivity)
  _=_:=by ring
theorem Stable.closed{limit:ℕ}(h:Stable D T b ι (ν Polynomial.X) d j₀ n r B₀ l s v₀ R limit)
  (ht:49000≤limit)
  (hι:ι=(lifted E).comp κ₀)(hd:NaturalDeriv k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hv:0<v₀)(hl:l≤49584)(h3:3∣l)(hi:B₀.T=Fin.val)
  (ha:∀i,l*v₀*B₀.S i≤B₀.a)(hb:l*v₀≤B₀.b)
  (hR:ShortEq k R)
  (hcut:ChartBound k D ((scalarMotion d R).check d b ι (ν Polynomial.X) n r.x) 1):
  False:=by
 have hc:=hr.bounds.2.2.2.1
 obtain⟨F,inst,φ,rfl,⟨g⟩⟩:=h.reconstruct hr (by omega) (by omega) hl ht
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
 have hm:=hg.mass h.heavy.prime h.heavy.dim_eq (by decide) he hu
  (b:=30000000*v₀*L) (by
   norm_num[Nat.factorial]
   linarith only[show 0<(v₀:ℚ)*L by positivity])
 apply h.heavy.excess
 refine cap_mono hm (fun _=>le_rfl) ?_
 have hl':=h.heavy.scale
 obtain⟨q,hq⟩:=h3
 have hq':0<q:=by omega
 apply scale_short _ _ _ q _ _ _ hc ht hl' hq hv hp
 apply Box.grow_coeff (by positivity) _ _ h.heavy.dim_eq
 · exact fun i=>(Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega:q≤l))).trans (ha i)
 · intro i
   rw[hi,mul_comm (q*v₀)]
   refine(Nat.mul_le_mul_right _ (show i.val≤3 by omega)).trans ?_
   rwa[←mul_assoc,←hq]
end Aster71
end
end
section
set_option linter.all false
set_option Elab.async false
-- The point-product argument follows Dew71.curve_section_bound.
/- AtlasDewExpand71 -/
section SurfaceSectionProof
set_option maxHeartbeats 1250000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Trace
open Module Submodule
open scoped Classical Pointwise
variable{E L:Type} [Field E][CommRing L][IsDomain L][Algebra E L]
variable{A B D:Submodule E L}{f:L →ₐ[E] E}
theorem stable_constants(f:L →ₐ[E] E)[Module.Finite E A][Module.Finite E B]
  (ha:1∈A)(h:∀x∈A, ∀y∈B,x*y∈A):
  finrank E B≤1:=by
 have hg:Function.Injective (f.toLinearMap.domRestrict B):=by
  apply(injective_iff_map_eq_zero _).mpr
  rintro ⟨x,hx⟩ hx₀
  change f x=0 at hx₀
  apply Subtype.ext
  change x=0
  by_contra hn
  let g:=LinearMap.mulLeft E x
  have hi:Function.Injective g:=fun _ _ he=>mul_left_cancel₀ hn he
  have hl:A.map g≤A:=by
   rintro _ ⟨z,hz,rfl⟩
   change x*z∈A
   rw[mul_comm];exact h z hz x hx
  have he:=Submodule.eq_of_le_of_finrank_le hl
   (Submodule.equivMapOfInjective g hi A).finrank_eq.le
  obtain⟨u,_,hu⟩:=show(1:L)∈A.map g from he.symm ▸ ha
  change x*u=1 at hu
  have hh:=congrArg f hu
  rw[map_mul,hx₀,zero_mul,map_one] at hh
  exact zero_ne_one hh
 simpa using LinearMap.finrank_le_finrank_of_injective hg
theorem rank_exchange(z:L)(hz:z≠0)[Module.Finite E A][Module.Finite E B]:
  finrank E ↥(A⊔B.map (LinearMap.mulLeft E z)) +
    finrank E ↥(B⊓A.comap (LinearMap.mulLeft E z))=finrank E A+finrank E B:=by
 let g:=LinearMap.mulLeft E z
 have hi:Function.Injective g:=fun _ _ he=>mul_left_cancel₀ hz he
 have he:(B⊓A.comap g).map g=A⊓B.map g:=by
  ext x
  constructor
  · rintro ⟨y,⟨hy,hy'⟩,rfl⟩
    exact⟨hy',_,hy,rfl⟩
  rintro ⟨hx,y,hy,rfl⟩
  exact⟨y,⟨hy,hx⟩,rfl⟩
 rw[(Submodule.equivMapOfInjective g hi (B⊓A.comap g)).finrank_eq,he,
  Submodule.finrank_sup_add_finrank_inf_eq,(Submodule.equivMapOfInjective g hi B).finrank_eq]
end Aster71.Trace
end
end SurfaceSectionProof
/- AtlasDewKemperman71 -/
noncomputable section
namespace Aster71.Trace
set_option backward.isDefEq.respectTransparency false
open Module Submodule
open scoped Classical Pointwise
variable{E L:Type} [Field E][CommRing L][IsDomain L][Algebra E L]
variable{A B D:Submodule E L}{f:L →ₐ[E] E}
set_option maxHeartbeats 1250000
set_option maxRecDepth 16000
theorem point_product(f:L →ₐ[E] E)[Module.Finite E D]
  [Module.Finite E A][Module.Finite E B](ha:(1:L)∈A)(hb:(1:L)∈B)
  (h:∀x∈A, ∀y∈B,x*y∈D):
  finrank E A+finrank E B≤finrank E D+1:=by
 generalize hn:finrank E B=n
 induction n using Nat.strong_induction_on generalizing A B with
 | ind n ih=>
  have ht:A≤D:=fun x hx=>by simpa only[mul_one] using h x hx 1 hb
  by_cases he:∀x∈A, ∀y∈B,x*y∈A
  · rw[←hn]
    exact Nat.add_le_add (Submodule.finrank_mono ht) (stable_constants f ha he)
  push Not at he
  obtain⟨z,hz,b,hb',hzb⟩:=he
  have hz':z≠0:=by rintro rfl;simp at hzb
  let g:=LinearMap.mulLeft E z
  let U:=A⊔B.map g
  let V:=B⊓A.comap g
  have hv:V≤B:=inf_le_left
  have hs:finrank E V<n:=by
   rw[←hn]
   by_contra! hh
   have hx:b∈V:=(Submodule.eq_of_le_of_finrank_le hv hh).symm ▸ hb'
   exact hzb hx.2
  have hw:(1:L)∈U:=(show A≤U from le_sup_left) ha
  have hw':(1:L)∈V:=⟨hb,by change z*1∈A;simpa using hz⟩
  have hh (x) (hx:x∈U) (y) (hy:y∈V):x*y∈D:=by
   obtain⟨p,hp,_,⟨q,hq,rfl⟩,rfl⟩:=Submodule.mem_sup.mp hx
   change (p+z*q)*y∈D
   rw[add_mul,mul_right_comm z q y]
   exact D.add_mem (h p hp y hy.1) (h (z*y) hy.2 q hq)
  have h₁:=ih _ hs hw hw' hh rfl
  have h₂:finrank E U+finrank E V=finrank E A+finrank E B:=rank_exchange z hz'
  omega
open MvPolynomial Koala73.Geometry Filter
variable{σ:Type} [Finite σ]{P:Ideal (MvPolynomial σ E)}{x:σ→E}
theorem curve_section(hp:P.IsPrime)(hx:x∈zeroLocus E P)(n m:ℕ):
  affineHilbertFunction P n+affineHilbertFunction P m≤affineHilbertFunction P (n+m)+1:=by
 let f:=Ideal.Quotient.liftₐ P (aeval x) (fun _ h=>hx _ h)
 have hu (q:ℕ):(1:MvPolynomial σ E ⧸ P)∈quotientDegreeLE P q:=
  mem_quotientDegreeLE.mpr ⟨1,by simp,map_one _⟩
 change finrank E (quotientDegreeLE P n)+finrank E (quotientDegreeLE P m) ≤
  finrank E (quotientDegreeLE P (n+m))+1
 apply point_product f (hu n) (hu m)
 intro a ha b hb
 obtain⟨a,ha',rfl⟩:=mem_quotientDegreeLE.mp ha
 obtain⟨b,hb',rfl⟩:=mem_quotientDegreeLE.mp hb
 rw[←map_mul]
 exact mk_mem_quotientDegreeLE ((totalDegree_mul ..).trans (Nat.add_le_add ha' hb'))
theorem curve_section_bound(hp:P.IsPrime)(hd:dim P=1)(hx:x∈zeroLocus E P)(n:ℕ):
  (affineHilbertFunction P n:ℚ)≤n*(affineHilbertPolynomial P).leadingCoeff+1:=by
 obtain⟨q,hq⟩:=eventually_atTop.mp (eventually_eval_affineHilbertPolynomial P)
 have h:(affineHilbertFunction P n:ℚ)+affineHilbertFunction P q ≤
   affineHilbertFunction P (n+q)+1:=by exact_mod_cast curve_section hp hx n q
 have hd':(affineHilbertPolynomial P).natDegree=1:=hd
 have he (m:ℕ) (hm:q≤ m):
   (affineHilbertFunction P m:ℚ) =
    (affineHilbertPolynomial P).leadingCoeff*m+(affineHilbertPolynomial P).coeff 0:=by
  rw[←hq m hm,Polynomial.leadingCoeff,hd']
  conv_lhs=>rhs;rw[Polynomial.eq_X_add_C_of_natDegree_le_one hd'.le]
  simp only[Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
 rw[he q le_rfl,he (n+q) (by omega),Nat.cast_add] at h
 linarith only[h]
end Aster71.Trace
end
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Trace
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
open Module
variable{E:Type} [Field E]{P I:Ideal (MvPolynomial (Fin 3) E)}
 {n m c:ℕ}{x:Fin 3→E}{R:MvPolynomial (Fin 3) E}
theorem shrink_section(h:I≤P)
  (hc:affineHilbertFunction P n<affineHilbertFunction I n):
  ∃g:MvPolynomial (Fin 3) E,g∈P∧g∉I∧g.totalDegree≤n:=by
 let f:=((Ideal.Quotient.factorₐ E h).toLinearMap.domRestrict
  (quotientDegreeLE I n)).codRestrict (quotientDegreeLE P n) (fun x=>by
   obtain⟨p,hp,hpx⟩:=mem_quotientDegreeLE.mp x.property
   rw[LinearMap.domRestrict_apply,←hpx]
   exact mk_mem_quotientDegreeLE hp)
 have hn:¬ Function.Injective f:=
  fun hi=>(not_le_of_gt hc) (LinearMap.finrank_le_finrank_of_injective hi)
 rw[injective_iff_map_eq_zero] at hn
 push Not at hn
 obtain⟨⟨x,hx⟩,he,hn⟩:=hn
 obtain⟨g,hg,rfl⟩:=mem_quotientDegreeLE.mp hx
 refine⟨g,Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Subtype.val he),?_,hg⟩
 exact fun hm=>hn (Subtype.ext (Ideal.Quotient.eq_zero_iff_mem.mpr hm))
theorem choose3(m:ℕ):
  (((m+3).choose 3:ℕ):ℚ)=((m:ℚ)+1)*(m+2)*(m+3)/6:=by
 have h:=congrArg (fun n:ℕ=>(n:ℚ)) (Nat.descFactorial_eq_factorial_mul_choose (m+3) 3)
 norm_num[Nat.descFactorial,Nat.factorial] at h
 linarith only[h]
theorem section_full(_hr:R≠0)(hb:n<R.totalDegree):
  (n+3).choose 3≤affineHilbertFunction (Ideal.span {R}) n:=by
 have he:=affineHilbertFunction_bot (σ:=Fin 3) (k:=E) n
 rw[Nat.card_fin] at he
 rw[←he]
 by_contra! hc
 let f:=((Ideal.Quotient.factorₐ E (show ⊥ ≤ Ideal.span {R} from bot_le)).toLinearMap.domRestrict
  (quotientDegreeLE ⊥ n)).codRestrict (quotientDegreeLE (Ideal.span {R}) n) (fun x=>by
   obtain⟨p,hp,hpx⟩:=mem_quotientDegreeLE.mp x.property
   rw[LinearMap.domRestrict_apply,←hpx]
   exact mk_mem_quotientDegreeLE hp)
 have hn:¬ Function.Injective f:=
  fun hi=>(not_le_of_gt hc) (LinearMap.finrank_le_finrank_of_injective hi)
 rw[injective_iff_map_eq_zero] at hn
 push Not at hn
 obtain⟨⟨x,hx⟩,he',hn⟩:=hn
 obtain⟨g,hg,rfl⟩:=mem_quotientDegreeLE.mp hx
 have hg₀:g≠0:=by rintro rfl;apply hn;exact Subtype.ext (map_zero _)
 have hgr:g∈Ideal.span {R}:=Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Subtype.val he')
 exact hb.not_ge ((totalDegree_le_of_dvd_of_isDomain (Ideal.mem_span_singleton.mp hgr) hg₀).trans hg)
theorem section_deep(hr:R≠0)(hc:(c:ℚ)≤R.totalDegree)(hc':c≤n/20):
  19*c*(n:ℚ)^2/40≤(affineHilbertFunction (Ideal.span {R}) n:ℚ):=by
 have h₁:(20:ℚ)*c≤n:=by exact_mod_cast (show 20*c≤n by omega)
 have h₀:=Nat.cast_nonneg (α:=ℚ) c
 by_cases hh:n<R.totalDegree
 · refine le_trans ?_ (Nat.cast_le.mpr (section_full hr hh))
   rw[choose3]
   linarith only[mul_le_mul_of_nonneg_right h₁ (sq_nonneg (n:ℚ)),sq_nonneg (n:ℚ),Nat.cast_nonneg (α:=ℚ) n,pow_nonneg (Nat.cast_nonneg (α:=ℚ) n) 3]
 rw[affineHilbertFunction_span_singleton hr (by omega:R.totalDegree≤n),
  Nat.card_fin,choose3,choose3,Nat.cast_sub (by omega:R.totalDegree≤n)]
 have h₂:(R.totalDegree:ℚ)≤n:=by exact_mod_cast le_of_not_gt hh
 have he:((n:ℚ)-R.totalDegree+1)*(n-R.totalDegree+2)*(n-R.totalDegree+3)
   ≤ ((n:ℚ)-c+1)*(n-c+2)*(n-c+3):=by
  gcongr<;>first | apply mul_nonneg<;>linarith | linarith
 have ha:0≤(n:ℚ)-20*c:=by linarith
 have hn:=Nat.cast_nonneg (α:=ℚ) n
 linarith only[he,mul_nonneg (mul_nonneg h₀ hn) ha,mul_nonneg h₀ ha,
  sq_nonneg (c:ℚ),pow_nonneg h₀ 3,h₀]
theorem section_min(hr:R≠0)(hc:(c:ℚ)≤R.totalDegree)(hc':c≤n/4):
  c*(n:ℚ)^2/3≤(affineHilbertFunction (Ideal.span {R}) n:ℚ):=by
 have h₁:(4:ℚ)*c≤n:=by exact_mod_cast (show 4*c≤n by omega)
 have h₀:=Nat.cast_nonneg (α:=ℚ) c
 by_cases hh:n<R.totalDegree
 · refine le_trans ?_ (Nat.cast_le.mpr (section_full hr hh))
   rw[choose3]
   linarith only[mul_le_mul_of_nonneg_right h₁ (sq_nonneg (n:ℚ)),sq_nonneg (n:ℚ),Nat.cast_nonneg (α:=ℚ) n,pow_nonneg (Nat.cast_nonneg (α:=ℚ) n) 3]
 rw[affineHilbertFunction_span_singleton hr (by omega:R.totalDegree≤n),
  Nat.card_fin,choose3,choose3,Nat.cast_sub (by omega:R.totalDegree≤n)]
 have h₂:(R.totalDegree:ℚ)≤n:=by exact_mod_cast le_of_not_gt hh
 have he:((n:ℚ)-R.totalDegree+1)*(n-R.totalDegree+2)*(n-R.totalDegree+3)
   ≤ ((n:ℚ)-c+1)*(n-c+2)*(n-c+3):=by
  gcongr<;>first | apply mul_nonneg<;>linarith | linarith
 have ha:0≤(n:ℚ)-4*c:=by linarith
 linarith only[he,mul_nonneg h₀ (sq_nonneg ((n:ℚ)-4*c)),
  mul_nonneg (sq_nonneg (c:ℚ)) ha,mul_nonneg h₀ ha,
  sq_nonneg (c:ℚ),pow_nonneg h₀ 3,h₀]
end Aster71.Trace
end
end
