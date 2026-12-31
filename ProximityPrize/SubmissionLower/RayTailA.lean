import ProximityPrize.SubmissionLower.Arc006
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Data.Nat.Choose.Sum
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
 simp only[V,e,mark,show(f x+80*g x)%80=f x by omega,show(f x+80*g x)/80=g x by omega]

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
   rw[show mark (f i+p j) (g i+q j)=mark (f i) (g i)+mark (p j) (q j) by unfold mark;omega,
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
 omega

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
  omega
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
    w+m-a-(1+(c+2*d+s+discount (b,c,d,s))) by omega]
 simp only[third,discount]
 omega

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
 have hj:j≤e:=by unfold j;omega
 have hg:3*j≤k:=by unfold j;omega
 have ha:k≤2*a+j:=by unfold j;omega
 have hs:k≤2*s+j:=by unfold j;omega
 have hb:k≤ s+b+j:=by unfold j;omega
 have hc:3*k≤4*s+2*b+j:=by unfold j;omega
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
 have hx:2*x≤b-r:=by unfold x v r;omega
 let d:=min c (v-2*x)
 let y:=v-2*x-d
 let z:=j-x-d-y
 refine⟨r,x,y,d,z,hr.1,?_⟩
 have he:r+v=u:=by unfold v;omega
 simp only[z,y,d]
 have hx':x=v-j:=rfl
 omega

end Aster71.Tickets
end
end

end
end
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 13000
noncomputable section
namespace Aster71.Biv
private theorem rf_dvd3(a:ℕ):6∣a*(a+1)*(a+2):=by
 have h:6∣a.ascFactorial 3:=Nat.factorial_dvd_ascFactorial a 3
 rwa[show a.ascFactorial 3=a*(a+1)*(a+2) by simp[Nat.ascFactorial];ring] at h

private theorem rf_dvd4(a:ℕ):24∣a*(a+1)*(a+2)*(a+3):=by
 have h:24∣a.ascFactorial 4:=Nat.factorial_dvd_ascFactorial a 4
 rwa[show a.ascFactorial 4=a*(a+1)*(a+2)*(a+3) by simp[Nat.ascFactorial];ring] at h

private theorem rf_dvd5(a:ℕ):120∣a*(a+1)*(a+2)*(a+3)*(a+4):=by
 have h:120∣a.ascFactorial 5:=Nat.factorial_dvd_ascFactorial a 5
 rwa[show a.ascFactorial 5=a*(a+1)*(a+2)*(a+3)*(a+4) by simp[Nat.ascFactorial];ring] at h

private theorem rf_step{D a c rest:ℕ}(h:D∣a):
  D*(a/D*c+rest)=a*c+D*rest:=by
 rw[Nat.mul_add, ←Nat.mul_assoc,Nat.mul_div_cancel' h]

private theorem rf_finish{g rD num rhs:ℕ}(hg:0<g)(hr:0<rD)
  (h:g*rD*rhs=g*num):Nat.div num rD=rhs:=by
 have h1:rD*rhs=num:=Nat.eq_of_mul_eq_mul_left hg (by rwa[←Nat.mul_assoc])
 change num/rD=rhs
 rw[←h1,Nat.mul_div_cancel_left _ hr]

private theorem rf_finish1{g num rhs:ℕ}(hg:0<g)
  (h:g*rhs=g*num):num=rhs:=
 (Nat.eq_of_mul_eq_mul_left hg h).symm

private theorem rf_ble_B(q:ℕ):Nat.ble 7 (q+7)=true:=
 Nat.ble_eq.mpr (by omega)

private theorem rf_sub_B(q:ℕ):Nat.sub (q+7) 7=q:=by
 change (q+7)-7=q;omega

private theorem rf_add_def(a b:ℕ):Nat.add a b=a+b:=rfl
private theorem rf_mul_def(a b:ℕ):Nat.mul a b=a*b:=rfl
private theorem rf_sub_def(a b:ℕ):Nat.sub a b=a-b:=rfl
private theorem rf_div_def(a b:ℕ):Nat.div a b=a/b:=rfl
private theorem rf_mod_def(a b:ℕ):Nat.mod a b=a%b:=rfl

private theorem rf_s5_2(q c rest:ℕ):120*((q+2)*(q+3)*(q+4)*(q+5)*(q+6)/120*c+rest)=(q+2)*(q+3)*(q+4)*(q+5)*(q+6)*c+120*rest:=rf_step (by simpa only[Nat.add_assoc] using rf_dvd5 (q+2))
private theorem rf_s5_3(q c rest:ℕ):120*((q+3)*(q+4)*(q+5)*(q+6)*(q+7)/120*c+rest)=(q+3)*(q+4)*(q+5)*(q+6)*(q+7)*c+120*rest:=rf_step (by simpa only[Nat.add_assoc] using rf_dvd5 (q+3))
private theorem rf_s5_4(q c rest:ℕ):120*((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120*c+rest)=(q+4)*(q+5)*(q+6)*(q+7)*(q+8)*c+120*rest:=rf_step (by simpa only[Nat.add_assoc] using rf_dvd5 (q+4))
private theorem rf_s5_5(q c rest:ℕ):120*((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120*c+rest)=(q+5)*(q+6)*(q+7)*(q+8)*(q+9)*c+120*rest:=rf_step (by simpa only[Nat.add_assoc] using rf_dvd5 (q+5))
private theorem rf_s5_6(q c rest:ℕ):120*((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120*c+rest)=(q+6)*(q+7)*(q+8)*(q+9)*(q+10)*c+120*rest:=rf_step (by simpa only[Nat.add_assoc] using rf_dvd5 (q+6))
private theorem rf_s5_7(q c rest:ℕ):120*((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120*c+rest)=(q+7)*(q+8)*(q+9)*(q+10)*(q+11)*c+120*rest:=rf_step (by simpa only[Nat.add_assoc] using rf_dvd5 (q+7))
private theorem rf_s5_8(q c rest:ℕ):120*((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120*c+rest)=(q+8)*(q+9)*(q+10)*(q+11)*(q+12)*c+120*rest:=rf_step (by simpa only[Nat.add_assoc] using rf_dvd5 (q+8))
private theorem rf_u5(c0 c1 c2 c3 c4 c5 c6 g rD a0 a1 a2 a3 a4 a5 q:ℕ)
  (hg:0<g)(hr:0<rD)(hD:g*rD=120)
  (h0:95040*c0+55440*c1+30240*c2+15120*c3+6720*c4+2520*c5+720*c6=g*a0)
  (h1:48504*c0+31594*c1+19524*c2+11274*c3+5944*c4+2754*c5+1044*c6=g*a1)
  (h2:9850*c0+7155*c1+5000*c2+3325*c3+2070*c4+1175*c5+580*c6=g*a2)
  (h3:995*c0+805*c1+635*c2+485*c3+355*c4+245*c5+155*c6=g*a3)
  (h4:50*c0+45*c1+40*c2+35*c3+30*c4+25*c5+20*c6=g*a4)
  (h5:c0+c1+c2+c3+c4+c5+c6=g*a5)
  : Nat.div (Nat.add a0 (Nat.mul (Nat.add a1 (Nat.mul (Nat.add a2 (Nat.mul (Nat.add a3 (Nat.mul (Nat.add a4 (Nat.mul (a5) q)) q)) q)) q)) q)) rD=(chooseFast 5 (q+7)*c0+(chooseFast 5 (q+6)*c1+(chooseFast 5 (q+5)*c2+(chooseFast 5 (q+4)*c3+(chooseFast 5 (q+3)*c4+(chooseFast 5 (q+2)*c5+(chooseFast 5 (q+1)*c6+0))))))):=by
 apply rf_finish hg hr
 rw[hD]
 dsimp only[chooseFast]
 simp only[rf_s5_2,rf_s5_3,rf_s5_4,rf_s5_5,rf_s5_6,rf_s5_7,rf_s5_8]
 simp only[Nat.mul_zero,Nat.add_zero,rf_add_def,rf_mul_def]
 calc _=(95040*c0+55440*c1+30240*c2+15120*c3+6720*c4+2520*c5+720*c6)+(48504*c0+31594*c1+19524*c2+11274*c3+5944*c4+2754*c5+1044*c6)*q+(9850*c0+7155*c1+5000*c2+3325*c3+2070*c4+1175*c5+580*c6)*q^2+(995*c0+805*c1+635*c2+485*c3+355*c4+245*c5+155*c6)*q^3+(50*c0+45*c1+40*c2+35*c3+30*c4+25*c5+20*c6)*q^4+(c0+c1+c2+c3+c4+c5+c6)*q^5:=by ring
    _=(g*a0)+(g*a1)*q+(g*a2)*q^2+(g*a3)*q^3+(g*a4)*q^4+(g*a5)*q^5:=by rw[h0,h1,h2,h3,h4,h5]
    _=_:=by ring



private def tabTail0x0N(n i:ℕ):ℕ:=
 match Nat.ble 7 n with
 | true=>
  let q:=Nat.sub n 7
  match i with
  | 0=>Nat.div (Nat.add 876120 (Nat.mul (Nat.add 570003 (Nat.mul (Nat.add 148025 (Nat.mul (Nat.add 19180 (Nat.mul (Nat.add 1240 (Nat.mul (32) q)) q)) q)) q)) q)) 30
  | 1=>Nat.div (Nat.add 514080 (Nat.mul (Nat.add 323844 (Nat.mul (Nat.add 81440 (Nat.mul (Nat.add 10220 (Nat.mul (Nat.add 640 (Nat.mul (16) q)) q)) q)) q)) q)) 15
  | 2=>Nat.div (Nat.add 1200600 (Nat.mul (Nat.add 733043 (Nat.mul (Nat.add 178695 (Nat.mul (Nat.add 21740 (Nat.mul (Nat.add 1320 (Nat.mul (32) q)) q)) q)) q)) q)) 30
  | 3=>Nat.div (Nat.add 697680 (Nat.mul (Nat.add 413274 (Nat.mul (Nat.add 97750 (Nat.mul (Nat.add 11540 (Nat.mul (Nat.add 680 (Nat.mul (16) q)) q)) q)) q)) q)) 15
  | _=>0
 | false=>
  match i with
  | 0=>match n with | 0=>0 | 1=>11 | 2=>141 | 3=>722 | 4=>2438 | 5=>6453 | 6=>14539 | _=>0
  | 1=>match n with | 0=>0 | 1=>24 | 2=>224 | 3=>1008 | 4=>3168 | 5=>8008 | 6=>17472 | _=>0
  | 2=>match n with | 0=>1 | 1=>47 | 2=>342 | 3=>1378 | 4=>4063 | 5=>9849 | 6=>20860 | _=>0
  | 3=>match n with | 0=>4 | 1=>84 | 2=>504 | 3=>1848 | 4=>5148 | 5=>12012 | 6=>24752 | _=>0
  | _=>0

private theorem tabTail0x0N_eq(n i:ℕ):(tabTail0x0N n i,0)=toneAt 5 n [[(0,0),(11,0),(75,0),(41,0),(1,0)],[(0,0),(24,0),(80,0),(24,0)],[(1,0),(41,0),(75,0),(11,0)],[(4,0),(60,0),(60,0),(4,0)]] i:=by
 rcases n with _|_|_|_|_|_|_|q
 · rcases i with _|_|_|_|i<;>rfl
 · rcases i with _|_|_|_|i<;>rfl
 · rcases i with _|_|_|_|i<;>rfl
 · rcases i with _|_|_|_|i<;>rfl
 · rcases i with _|_|_|_|i<;>rfl
 · rcases i with _|_|_|_|i<;>rfl
 · rcases i with _|_|_|_|i<;>rfl
 · dsimp only[tabTail0x0N]
   rw[rf_ble_B,rf_sub_B];dsimp only
   rcases i with _|_|_|_|i
   · exact Prod.ext (rf_u5 0 11 75 41 1 0 0 4 30 876120 570003 148025 19180 1240 32 q (Nat.succ_pos 3) (Nat.succ_pos 29) rfl rfl rfl rfl rfl rfl rfl) rfl
   · exact Prod.ext (rf_u5 0 24 80 24 0 0 0 8 15 514080 323844 81440 10220 640 16 q (Nat.succ_pos 7) (Nat.succ_pos 14) rfl rfl rfl rfl rfl rfl rfl) rfl
   · exact Prod.ext (rf_u5 1 41 75 11 0 0 0 4 30 1200600 733043 178695 21740 1320 32 q (Nat.succ_pos 3) (Nat.succ_pos 29) rfl rfl rfl rfl rfl rfl rfl) rfl
   · exact Prod.ext (rf_u5 4 60 60 4 0 0 0 8 15 697680 413274 97750 11540 680 16 q (Nat.succ_pos 7) (Nat.succ_pos 14) rfl rfl rfl rfl rfl rfl rfl) rfl
   · rfl

private def tabTail0x1N(n i:ℕ):ℕ:=
 match Nat.ble 7 n with
 | true=>
  let q:=Nat.sub n 7
  match i with
  | 0=>Nat.div (Nat.add 18323529 (Nat.mul (Nat.add 12869497 (Nat.mul (Nat.add 3614775 (Nat.mul (Nat.add 507550 (Nat.mul (Nat.add 35625 (Nat.mul (1000) q)) q)) q)) q)) q)) 3
  | 1=>Nat.div (Nat.add 39294276 (Nat.mul (Nat.add 27215643 (Nat.mul (Nat.add 7538375 (Nat.mul (Nat.add 1043800 (Nat.mul (Nat.add 72250 (Nat.mul (2000) q)) q)) q)) q)) q)) 6
  | 2=>Nat.div (Nat.add 21046137 (Nat.mul (Nat.add 14377461 (Nat.mul (Nat.add 3927935 (Nat.mul (Nat.add 536450 (Nat.mul (Nat.add 36625 (Nat.mul (1000) q)) q)) q)) q)) q)) 3
  | 3=>Nat.div (Nat.add 45047406 (Nat.mul (Nat.add 30358577 (Nat.mul (Nat.add 8182155 (Nat.mul (Nat.add 1102400 (Nat.mul (Nat.add 74250 (Nat.mul (2000) q)) q)) q)) q)) q)) 6
  | 4=>Nat.div (Nat.add 24083097 (Nat.mul (Nat.add 16014189 (Nat.mul (Nat.add 4258675 (Nat.mul (Nat.add 566150 (Nat.mul (Nat.add 37625 (Nat.mul (1000) q)) q)) q)) q)) q)) 3
  | 5=>Nat.div (Nat.add 51455346 (Nat.mul (Nat.add 33766119 (Nat.mul (Nat.add 8861575 (Nat.mul (Nat.add 1162600 (Nat.mul (Nat.add 76250 (Nat.mul (2000) q)) q)) q)) q)) q)) 6
  | 6=>Nat.div (Nat.add 27460872 (Nat.mul (Nat.add 17786809 (Nat.mul (Nat.add 4607475 (Nat.mul (Nat.add 596650 (Nat.mul (Nat.add 38625 (Nat.mul (1000) q)) q)) q)) q)) q)) 3
  | 7=>Nat.div (Nat.add 58572456 (Nat.mul (Nat.add 37452717 (Nat.mul (Nat.add 9577595 (Nat.mul (Nat.add 1224400 (Nat.mul (Nat.add 78250 (Nat.mul (2000) q)) q)) q)) q)) q)) 6
  | 8=>Nat.div (Nat.add 31207368 (Nat.mul (Nat.add 19702641 (Nat.mul (Nat.add 4974815 (Nat.mul (Nat.add 627950 (Nat.mul (Nat.add 39625 (Nat.mul (1000) q)) q)) q)) q)) q)) 3
  | 9=>Nat.div (Nat.add 66456024 (Nat.mul (Nat.add 41433203 (Nat.mul (Nat.add 10331175 (Nat.mul (Nat.add 1287800 (Nat.mul (Nat.add 80250 (Nat.mul (2000) q)) q)) q)) q)) q)) 6
  | _=>0
 | false=>
  match i with
  | 0=>match n with | 0=>0 | 1=>549 | 2=>14098 | 3=>98247 | 4=>395596 | 5=>1173745 | 6=>2865294 | _=>0
  | 1=>match n with | 0=>0 | 1=>853 | 2=>17781 | 3=>115084 | 4=>446062 | 5=>1293015 | 6=>3107243 | _=>0
  | 2=>match n with | 0=>0 | 1=>1277 | 2=>22194 | 3=>134151 | 4=>501548 | 5=>1421785 | 6=>3365262 | _=>0
  | 3=>match n with | 0=>2 | 1=>1854 | 2=>27441 | 3=>155663 | 4=>562420 | 5=>1560612 | 6=>3640139 | _=>0
  | 4=>match n with | 0=>8 | 1=>2621 | 2=>33634 | 3=>179847 | 4=>629060 | 5=>1710073 | 6=>3932686 | _=>0
  | 5=>match n with | 0=>23 | 1=>3622 | 2=>40896 | 3=>206945 | 4=>701869 | 5=>1870768 | 6=>4243742 | _=>0
  | 6=>match n with | 0=>53 | 1=>4906 | 2=>49359 | 3=>237212 | 4=>781265 | 5=>2043318 | 6=>4574171 | _=>0
  | 7=>match n with | 0=>107 | 1=>6529 | 2=>59166 | 3=>270918 | 4=>867685 | 5=>2228367 | 6=>4924864 | _=>0
  | 8=>match n with | 0=>197 | 1=>8554 | 2=>70471 | 3=>308348 | 4=>961585 | 5=>2426582 | 6=>5296739 | _=>0
  | 9=>match n with | 0=>338 | 1=>11051 | 2=>83439 | 3=>349802 | 4=>1063440 | 5=>2638653 | 6=>5690741 | _=>0
  | _=>0

private theorem tabTail0x1N_eq(n i:ℕ):(0,tabTail0x1N n i)=toneAt 5 n [[(0,0),(0,549),(0,10804),(0,21894),(0,6604),(0,149)],[(0,0),(0,853),(0,12663),(0,21193),(0,5213),(0,78)],[(0,0),(0,1277),(0,14532),(0,20142),(0,4012),(0,37)],[(0,2),(0,1842),(0,16347),(0,18787),(0,3007),(0,15)],[(0,8),(0,2573),(0,18028),(0,17198),(0,2188),(0,5)],[(0,23),(0,3484),(0,19509),(0,15439),(0,1544),(0,1)],[(0,53),(0,4588),(0,20718),(0,13588),(0,1053)],[(0,107),(0,5887),(0,21597),(0,11717),(0,692)],[(0,197),(0,7372),(0,22102),(0,9892),(0,437)],[(0,338),(0,9023),(0,22203),(0,8173),(0,263)]] i:=by
 rcases n with _|_|_|_|_|_|_|q
 · rcases i with _|_|_|_|_|_|_|_|_|_|i<;>rfl
 · rcases i with _|_|_|_|_|_|_|_|_|_|i<;>rfl
 · rcases i with _|_|_|_|_|_|_|_|_|_|i<;>rfl
 · rcases i with _|_|_|_|_|_|_|_|_|_|i<;>rfl
 · rcases i with _|_|_|_|_|_|_|_|_|_|i<;>rfl
 · rcases i with _|_|_|_|_|_|_|_|_|_|i<;>rfl
 · rcases i with _|_|_|_|_|_|_|_|_|_|i<;>rfl
 · dsimp only[tabTail0x1N]
   rw[rf_ble_B,rf_sub_B];dsimp only
   rcases i with _|_|_|_|_|_|_|_|_|_|i
   · exact Prod.ext rfl (rf_u5 0 549 10804 21894 6604 149 0 40 3 18323529 12869497 3614775 507550 35625 1000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
   · exact Prod.ext rfl (rf_u5 0 853 12663 21193 5213 78 0 20 6 39294276 27215643 7538375 1043800 72250 2000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
   · exact Prod.ext rfl (rf_u5 0 1277 14532 20142 4012 37 0 40 3 21046137 14377461 3927935 536450 36625 1000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
   · exact Prod.ext rfl (rf_u5 2 1842 16347 18787 3007 15 0 20 6 45047406 30358577 8182155 1102400 74250 2000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
   · exact Prod.ext rfl (rf_u5 8 2573 18028 17198 2188 5 0 40 3 24083097 16014189 4258675 566150 37625 1000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
   · exact Prod.ext rfl (rf_u5 23 3484 19509 15439 1544 1 0 20 6 51455346 33766119 8861575 1162600 76250 2000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
   · exact Prod.ext rfl (rf_u5 53 4588 20718 13588 1053 0 0 40 3 27460872 17786809 4607475 596650 38625 1000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
   · exact Prod.ext rfl (rf_u5 107 5887 21597 11717 692 0 0 20 6 58572456 37452717 9577595 1224400 78250 2000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
   · exact Prod.ext rfl (rf_u5 197 7372 22102 9892 437 0 0 40 3 31207368 19702641 4974815 627950 39625 1000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
   · exact Prod.ext rfl (rf_u5 338 9023 22203 8173 263 0 0 20 6 66456024 41433203 10331175 1287800 80250 2000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
   · rfl

private def tabTail0x2N(n i:ℕ):ℕ:=
 match Nat.ble 7 n with
 | true=>
  let q:=Nat.sub n 7
  match i with
  | 0=>Nat.div (Nat.add 309660414 (Nat.mul (Nat.add 220176602 (Nat.mul (Nat.add 62617800 (Nat.mul (Nat.add 8903800 (Nat.mul (Nat.add 633000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
  | 1=>Nat.div (Nat.add 641653824 (Nat.mul (Nat.add 453010957 (Nat.mul (Nat.add 127925775 (Nat.mul (Nat.add 18061700 (Nat.mul (Nat.add 1275000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
  | 2=>Nat.div (Nat.add 332313219 (Nat.mul (Nat.add 232969817 (Nat.mul (Nat.add 65327100 (Nat.mul (Nat.add 9158800 (Nat.mul (Nat.add 642000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
  | 3=>Nat.div (Nat.add 688252368 (Nat.mul (Nat.add 479143081 (Nat.mul (Nat.add 133421145 (Nat.mul (Nat.add 18575300 (Nat.mul (Nat.add 1293000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
  | 4=>Nat.div (Nat.add 356272695 (Nat.mul (Nat.add 246312578 (Nat.mul (Nat.add 68113440 (Nat.mul (Nat.add 9417400 (Nat.mul (Nat.add 651000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
  | 5=>Nat.div (Nat.add 737519592 (Nat.mul (Nat.add 506389759 (Nat.mul (Nat.add 139071675 (Nat.mul (Nat.add 19096100 (Nat.mul (Nat.add 1311000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
  | 6=>Nat.div (Nat.add 381594570 (Nat.mul (Nat.add 260220401 (Nat.mul (Nat.add 70977900 (Nat.mul (Nat.add 9679600 (Nat.mul (Nat.add 660000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
  | 7=>Nat.div (Nat.add 789568512 (Nat.mul (Nat.add 534782239 (Nat.mul (Nat.add 144879525 (Nat.mul (Nat.add 19624100 (Nat.mul (Nat.add 1329000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
  | 8=>Nat.div (Nat.add 408336135 (Nat.mul (Nat.add 274709018 (Nat.mul (Nat.add 73921560 (Nat.mul (Nat.add 9945400 (Nat.mul (Nat.add 669000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
  | 9=>Nat.div (Nat.add 844515288 (Nat.mul (Nat.add 564352201 (Nat.mul (Nat.add 150846855 (Nat.mul (Nat.add 20159300 (Nat.mul (Nat.add 1347000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
  | 10=>Nat.div (Nat.add 436556265 (Nat.mul (Nat.add 289794377 (Nat.mul (Nat.add 76945500 (Nat.mul (Nat.add 10214800 (Nat.mul (Nat.add 678000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
  | 11=>Nat.div (Nat.add 902479272 (Nat.mul (Nat.add 595131757 (Nat.mul (Nat.add 156975825 (Nat.mul (Nat.add 20701700 (Nat.mul (Nat.add 1365000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
  | 12=>Nat.div (Nat.add 466315440 (Nat.mul (Nat.add 305492642 (Nat.mul (Nat.add 80050800 (Nat.mul (Nat.add 10487800 (Nat.mul (Nat.add 687000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
  | 13=>Nat.div (Nat.add 963583044 (Nat.mul (Nat.add 627153451 (Nat.mul (Nat.add 163268595 (Nat.mul (Nat.add 21251300 (Nat.mul (Nat.add 1383000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
  | 14=>Nat.div (Nat.add 497675769 (Nat.mul (Nat.add 321820193 (Nat.mul (Nat.add 83238540 (Nat.mul (Nat.add 10764400 (Nat.mul (Nat.add 696000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
  | 15=>Nat.div (Nat.add 1027952466 (Nat.mul (Nat.add 660450259 (Nat.mul (Nat.add 169727325 (Nat.mul (Nat.add 21808100 (Nat.mul (Nat.add 1401000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
  | 16=>Nat.div (Nat.add 530701008 (Nat.mul (Nat.add 338793626 (Nat.mul (Nat.add 86509800 (Nat.mul (Nat.add 11044600 (Nat.mul (Nat.add 705000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
  | 17=>Nat.div (Nat.add 1095716712 (Nat.mul (Nat.add 695055589 (Nat.mul (Nat.add 176354175 (Nat.mul (Nat.add 22372100 (Nat.mul (Nat.add 1419000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
  | 18=>Nat.div (Nat.add 565456584 (Nat.mul (Nat.add 356429753 (Nat.mul (Nat.add 89865660 (Nat.mul (Nat.add 11328400 (Nat.mul (Nat.add 714000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
  | 19=>Nat.div (Nat.add 1167008328 (Nat.mul (Nat.add 731003281 (Nat.mul (Nat.add 183151305 (Nat.mul (Nat.add 22943300 (Nat.mul (Nat.add 1437000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
  | _=>0
 | false=>
  match i with
  | 0=>match n with | 0=>0 | 1=>6934 | 2=>207468 | 3=>1537202 | 4=>6395736 | 5=>19366670 | 6=>47937604 | _=>0
  | 1=>match n with | 0=>0 | 1=>8797 | 2=>234319 | 3=>1668266 | 4=>6802338 | 5=>20348235 | 6=>49957657 | _=>0
  | 2=>match n with | 0=>0 | 1=>11039 | 2=>263878 | 3=>1808117 | 4=>7229356 | 5=>21369195 | 6=>52045234 | _=>0
  | 3=>match n with | 0=>1 | 1=>13717 | 2=>296348 | 3=>1957194 | 4=>7677555 | 5=>22430731 | 6=>54202022 | _=>0
  | 4=>match n with | 0=>3 | 1=>16889 | 2=>331935 | 3=>2115941 | 4=>8147707 | 5=>23534033 | 6=>56429719 | _=>0
  | 5=>match n with | 0=>9 | 1=>20623 | 2=>370862 | 3=>2284826 | 4=>8640615 | 5=>24680329 | 6=>58730068 | _=>0
  | 6=>match n with | 0=>21 | 1=>24988 | 2=>413355 | 3=>2464322 | 4=>9157089 | 5=>25870856 | 6=>61104823 | _=>0
  | 7=>match n with | 0=>44 | 1=>30063 | 2=>459657 | 3=>2654926 | 4=>9697970 | 5=>27106889 | 6=>63555783 | _=>0
  | 8=>match n with | 0=>83 | 1=>35929 | 2=>510015 | 3=>2857141 | 4=>10264107 | 5=>28389713 | 6=>66084759 | _=>0
  | 9=>match n with | 0=>146 | 1=>42677 | 2=>564693 | 3=>3071494 | 4=>10856380 | 5=>29720651 | 6=>68693607 | _=>0
  | 10=>match n with | 0=>242 | 1=>50401 | 2=>623960 | 3=>3298519 | 4=>11475678 | 5=>31101037 | 6=>71384196 | _=>0
  | 11=>match n with | 0=>383 | 1=>59205 | 2=>688102 | 3=>3538774 | 4=>12122921 | 5=>32532243 | 6=>74158440 | _=>0
  | 12=>match n with | 0=>582 | 1=>69196 | 2=>757410 | 3=>3792824 | 4=>12799038 | 5=>34015652 | 6=>77018266 | _=>0
  | 13=>match n with | 0=>857 | 1=>80493 | 2=>832194 | 3=>4061260 | 4=>13504991 | 5=>35552687 | 6=>79965648 | _=>0
  | 14=>match n with | 0=>1226 | 1=>93217 | 2=>912768 | 3=>4344679 | 4=>14241750 | 5=>37144781 | 6=>83002572 | _=>0
  | 15=>match n with | 0=>1713 | 1=>107502 | 2=>999466 | 3=>4643705 | 4=>15010319 | 5=>38793408 | 6=>86131072 | _=>0
  | 16=>match n with | 0=>2342 | 1=>123484 | 2=>1092626 | 3=>4958968 | 4=>15811710 | 5=>40500052 | 6=>89353194 | _=>0
  | 17=>match n with | 0=>3144 | 1=>141313 | 2=>1192607 | 3=>5291126 | 4=>16646970 | 5=>42266239 | 6=>92671033 | _=>0
  | 18=>match n with | 0=>4151 | 1=>161142 | 2=>1299773 | 3=>5640844 | 4=>17517155 | 5=>44093506 | 6=>96086697 | _=>0
  | 19=>match n with | 0=>5401 | 1=>183137 | 2=>1414508 | 3=>6008814 | 4=>18423355 | 5=>45983431 | 6=>99602342 | _=>0
  | _=>0

private theorem tabTail0x2N_eq(n i:ℕ):(tabTail0x2N n i,0)=toneAt 5 n [[(0,0),(6934,0),(165864,0),(396404,0),(145864,0),(4934,0)],[(0,0),(8797,0),(181537,0),(394307,0),(131587,0),(3772,0)],[(0,0),(11039,0),(197644,0),(390434,0),(118044,0),(2839,0)],[(1,0),(13711,0),(214061,0),(384841,0),(105286,0),(2100,0)],[(3,0),(16871,0),(230646,0),(377606,0),(93351,0),(1523,0)],[(9,0),(20569,0),(247259,0),(368819,0),(82264,0),(1080,0)],[(21,0),(24862,0),(263742,0),(358592,0),(72037,0),(746,0)],[(44,0),(29799,0),(279939,0),(347049,0),(62669,0),(500,0)],[(83,0),(35431,0),(295686,0),(334326,0),(54151,0),(323,0)],[(146,0),(41801,0),(310821,0),(320571,0),(46461,0),(200,0)],[(242,0),(48949,0),(325184,0),(305934,0),(39574,0),(117,0)],[(383,0),(56907,0),(338617,0),(290577,0),(33452,0),(64,0)],[(582,0),(65704,0),(350964,0),(274664,0),(28054,0),(32,0)],[(857,0),(75351,0),(362091,0),(258351,0),(23336,0),(14,0)],[(1226,0),(85861,0),(371856,0),(241806,0),(19246,0),(5,0)],[(1713,0),(97224,0),(380149,0),(225179,0),(15734,0),(1,0)],[(2342,0),(109432,0),(386852,0),(208632,0),(12742,0)],[(3144,0),(122449,0),(391889,0),(192299,0),(10219,0)],[(4151,0),(136236,0),(395186,0),(176316,0),(8111,0)],[(5401,0),(150731,0),(396701,0),(160801,0),(6366,0)]] i:=by
 rcases n with _|_|_|_|_|_|_|q
 · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i<;>rfl
 · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i<;>rfl
 · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i<;>rfl
 · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i<;>rfl
 · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i<;>rfl
 · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i<;>rfl
 · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i<;>rfl
 · dsimp only[tabTail0x2N]
   rw[rf_ble_B,rf_sub_B];dsimp only
   rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i
   · exact Prod.ext (rf_u5 0 6934 165864 396404 145864 4934 0 40 3 309660414 220176602 62617800 8903800 633000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
   · exact Prod.ext (rf_u5 0 8797 181537 394307 131587 3772 0 20 6 641653824 453010957 127925775 18061700 1275000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
   · exact Prod.ext (rf_u5 0 11039 197644 390434 118044 2839 0 40 3 332313219 232969817 65327100 9158800 642000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
   · exact Prod.ext (rf_u5 1 13711 214061 384841 105286 2100 0 20 6 688252368 479143081 133421145 18575300 1293000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
   · exact Prod.ext (rf_u5 3 16871 230646 377606 93351 1523 0 40 3 356272695 246312578 68113440 9417400 651000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
   · exact Prod.ext (rf_u5 9 20569 247259 368819 82264 1080 0 20 6 737519592 506389759 139071675 19096100 1311000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
   · exact Prod.ext (rf_u5 21 24862 263742 358592 72037 746 0 40 3 381594570 260220401 70977900 9679600 660000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
   · exact Prod.ext (rf_u5 44 29799 279939 347049 62669 500 0 20 6 789568512 534782239 144879525 19624100 1329000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
   · exact Prod.ext (rf_u5 83 35431 295686 334326 54151 323 0 40 3 408336135 274709018 73921560 9945400 669000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
   · exact Prod.ext (rf_u5 146 41801 310821 320571 46461 200 0 20 6 844515288 564352201 150846855 20159300 1347000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
   · exact Prod.ext (rf_u5 242 48949 325184 305934 39574 117 0 40 3 436556265 289794377 76945500 10214800 678000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
   · exact Prod.ext (rf_u5 383 56907 338617 290577 33452 64 0 20 6 902479272 595131757 156975825 20701700 1365000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
   · exact Prod.ext (rf_u5 582 65704 350964 274664 28054 32 0 40 3 466315440 305492642 80050800 10487800 687000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
   · exact Prod.ext (rf_u5 857 75351 362091 258351 23336 14 0 20 6 963583044 627153451 163268595 21251300 1383000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
   · exact Prod.ext (rf_u5 1226 85861 371856 241806 19246 5 0 40 3 497675769 321820193 83238540 10764400 696000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
   · exact Prod.ext (rf_u5 1713 97224 380149 225179 15734 1 0 20 6 1027952466 660450259 169727325 21808100 1401000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
   · exact Prod.ext (rf_u5 2342 109432 386852 208632 12742 0 0 40 3 530701008 338793626 86509800 11044600 705000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
   · exact Prod.ext (rf_u5 3144 122449 391889 192299 10219 0 0 20 6 1095716712 695055589 176354175 22372100 1419000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
   · exact Prod.ext (rf_u5 4151 136236 395186 176316 8111 0 0 40 3 565456584 356429753 89865660 11328400 714000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
   · exact Prod.ext (rf_u5 5401 150731 396701 160801 6366 0 0 20 6 1167008328 731003281 183151305 22943300 1437000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
   · rfl

private def tabTail0x3N(n i:ℕ):ℕ:=
 match Nat.ble 7 n with
 | true=>
  let q:=Nat.sub n 7
  match i with
  | 0=>Nat.div (Nat.add 569616474 (Nat.mul (Nat.add 411848857 (Nat.mul (Nat.add 119105625 (Nat.mul (Nat.add 17221700 (Nat.mul (Nat.add 1245000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
  | 1=>Nat.div (Nat.add 295254414 (Nat.mul (Nat.add 211944602 (Nat.mul (Nat.add 60853800 (Nat.mul (Nat.add 8735800 (Nat.mul (Nat.add 627000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
  | 2=>Nat.div (Nat.add 612009762 (Nat.mul (Nat.add 436191631 (Nat.mul (Nat.add 124347195 (Nat.mul (Nat.add 17723300 (Nat.mul (Nat.add 1263000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
  | 3=>Nat.div (Nat.add 317066211 (Nat.mul (Nat.add 224379953 (Nat.mul (Nat.add 63512340 (Nat.mul (Nat.add 8988400 (Nat.mul (Nat.add 636000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
  | 4=>Nat.div (Nat.add 656890248 (Nat.mul (Nat.add 461597839 (Nat.mul (Nat.add 129740325 (Nat.mul (Nat.add 18232100 (Nat.mul (Nat.add 1281000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
  | 5=>Nat.div (Nat.add 340148382 (Nat.mul (Nat.add 237354626 (Nat.mul (Nat.add 66247200 (Nat.mul (Nat.add 9244600 (Nat.mul (Nat.add 645000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
  | 6=>Nat.div (Nat.add 704365794 (Nat.mul (Nat.add 488098009 (Nat.mul (Nat.add 135287175 (Nat.mul (Nat.add 18748100 (Nat.mul (Nat.add 1299000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
  | 7=>Nat.div (Nat.add 364555626 (Nat.mul (Nat.add 250883993 (Nat.mul (Nat.add 69059460 (Nat.mul (Nat.add 9504400 (Nat.mul (Nat.add 654000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
  | 8=>Nat.div (Nat.add 754547346 (Nat.mul (Nat.add 515723101 (Nat.mul (Nat.add 140989905 (Nat.mul (Nat.add 19271300 (Nat.mul (Nat.add 1317000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
  | 9=>Nat.div (Nat.add 390344190 (Nat.mul (Nat.add 264983642 (Nat.mul (Nat.add 71950200 (Nat.mul (Nat.add 9767800 (Nat.mul (Nat.add 663000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
  | 10=>Nat.div (Nat.add 807548958 (Nat.mul (Nat.add 544504507 (Nat.mul (Nat.add 146850675 (Nat.mul (Nat.add 19801700 (Nat.mul (Nat.add 1335000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
  | 11=>Nat.div (Nat.add 417571890 (Nat.mul (Nat.add 279669377 (Nat.mul (Nat.add 74920500 (Nat.mul (Nat.add 10034800 (Nat.mul (Nat.add 672000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
  | 12=>Nat.div (Nat.add 863487852 (Nat.mul (Nat.add 574474051 (Nat.mul (Nat.add 152871645 (Nat.mul (Nat.add 20339300 (Nat.mul (Nat.add 1353000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
  | 13=>Nat.div (Nat.add 446298135 (Nat.mul (Nat.add 294957218 (Nat.mul (Nat.add 77971440 (Nat.mul (Nat.add 10305400 (Nat.mul (Nat.add 681000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
  | 14=>Nat.div (Nat.add 922484448 (Nat.mul (Nat.add 605663989 (Nat.mul (Nat.add 159054975 (Nat.mul (Nat.add 20884100 (Nat.mul (Nat.add 1371000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
  | 15=>Nat.div (Nat.add 476583945 (Nat.mul (Nat.add 310863401 (Nat.mul (Nat.add 81104100 (Nat.mul (Nat.add 10579600 (Nat.mul (Nat.add 690000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
  | 16=>Nat.div (Nat.add 984662418 (Nat.mul (Nat.add 638107009 (Nat.mul (Nat.add 165402825 (Nat.mul (Nat.add 21436100 (Nat.mul (Nat.add 1389000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
  | 17=>Nat.div (Nat.add 508491975 (Nat.mul (Nat.add 327404378 (Nat.mul (Nat.add 84319560 (Nat.mul (Nat.add 10857400 (Nat.mul (Nat.add 699000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
  | 18=>Nat.div (Nat.add 1050148722 (Nat.mul (Nat.add 671836231 (Nat.mul (Nat.add 171917355 (Nat.mul (Nat.add 21995300 (Nat.mul (Nat.add 1407000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
  | 19=>Nat.div (Nat.add 542086536 (Nat.mul (Nat.add 344596817 (Nat.mul (Nat.add 87618900 (Nat.mul (Nat.add 11138800 (Nat.mul (Nat.add 708000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
  | _=>0
 | false=>
  match i with
  | 0=>match n with | 0=>0 | 1=>3772 | 2=>154219 | 3=>1263041 | 4=>5521938 | 5=>17222610 | 6=>43476757 | _=>0
  | 1=>match n with | 0=>0 | 1=>4934 | 2=>175468 | 3=>1375202 | 4=>5883736 | 5=>18116670 | 6=>45345604 | _=>0
  | 2=>match n with | 0=>0 | 1=>6366 | 2=>198997 | 3=>1495193 | 4=>6264254 | 5=>19047480 | 6=>47278171 | _=>0
  | 3=>match n with | 0=>0 | 1=>8111 | 2=>224982 | 3=>1623413 | 4=>6664204 | 5=>20016155 | 6=>49276066 | _=>0
  | 4=>match n with | 0=>0 | 1=>10219 | 2=>253613 | 3=>1760282 | 4=>7084326 | 5=>21023845 | 6=>51340939 | _=>0
  | 5=>match n with | 0=>0 | 1=>12742 | 2=>285084 | 3=>1906226 | 4=>7525368 | 5=>22071710 | 6=>53474452 | _=>0
  | 6=>match n with | 0=>1 | 1=>15740 | 2=>319604 | 3=>2061693 | 4=>7988107 | 5=>23160946 | 6=>55678310 | _=>0
  | 7=>match n with | 0=>5 | 1=>19276 | 2=>357387 | 3=>2227138 | 4=>8473329 | 5=>24292760 | 6=>57954231 | _=>0
  | 8=>match n with | 0=>14 | 1=>23420 | 2=>398661 | 3=>2403037 | 4=>8981848 | 5=>25468394 | 6=>60303975 | _=>0
  | 9=>match n with | 0=>32 | 1=>28246 | 2=>443660 | 3=>2589874 | 4=>9514488 | 5=>26689102 | 6=>62729316 | _=>0
  | 10=>match n with | 0=>64 | 1=>33836 | 2=>492633 | 3=>2788155 | 4=>10072102 | 5=>27956174 | 6=>65232071 | _=>0
  | 11=>match n with | 0=>117 | 1=>40276 | 2=>545835 | 3=>2998394 | 4=>10655553 | 5=>29270912 | 6=>67814071 | _=>0
  | 12=>match n with | 0=>200 | 1=>47661 | 2=>603537 | 3=>3221128 | 4=>11265734 | 5=>30634655 | 6=>70477191 | _=>0
  | 13=>match n with | 0=>323 | 1=>56089 | 2=>666015 | 3=>3456901 | 4=>11903547 | 5=>32048753 | 6=>73223319 | _=>0
  | 14=>match n with | 0=>500 | 1=>65669 | 2=>733563 | 3=>3706282 | 4=>12569926 | 5=>33514595 | 6=>76054389 | _=>0
  | 15=>match n with | 0=>746 | 1=>76513 | 2=>806480 | 3=>3969847 | 4=>13265814 | 5=>35033581 | 6=>78972348 | _=>0
  | 16=>match n with | 0=>1080 | 1=>88744 | 2=>885083 | 3=>4248197 | 4=>13992186 | 5=>36607150 | 6=>81979189 | _=>0
  | 17=>match n with | 0=>1523 | 1=>102489 | 2=>969695 | 3=>4541941 | 4=>14750027 | 5=>38236753 | 6=>85076919 | _=>0
  | 18=>match n with | 0=>2100 | 1=>117886 | 2=>1060657 | 3=>4851713 | 4=>15540354 | 5=>39923880 | 6=>88267591 | _=>0
  | 19=>match n with | 0=>2839 | 1=>135078 | 2=>1158317 | 3=>5178156 | 4=>16364195 | 5=>41670034 | 6=>91553273 | _=>0
  | _=>0

private theorem tabTail0x3N_eq(n i:ℕ):(0,tabTail0x3N n i)=toneAt 5 n [[(0,0),(0,3772),(0,131587),(0,394307),(0,181537),(0,8797)],[(0,0),(0,4934),(0,145864),(0,396404),(0,165864),(0,6934)],[(0,0),(0,6366),(0,160801),(0,396701),(0,150731),(0,5401)],[(0,0),(0,8111),(0,176316),(0,395186),(0,136236),(0,4151)],[(0,0),(0,10219),(0,192299),(0,391889),(0,122449),(0,3144)],[(0,0),(0,12742),(0,208632),(0,386852),(0,109432),(0,2342)],[(0,1),(0,15734),(0,225179),(0,380149),(0,97224),(0,1713)],[(0,5),(0,19246),(0,241806),(0,371856),(0,85861),(0,1226)],[(0,14),(0,23336),(0,258351),(0,362091),(0,75351),(0,857)],[(0,32),(0,28054),(0,274664),(0,350964),(0,65704),(0,582)],[(0,64),(0,33452),(0,290577),(0,338617),(0,56907),(0,383)],[(0,117),(0,39574),(0,305934),(0,325184),(0,48949),(0,242)],[(0,200),(0,46461),(0,320571),(0,310821),(0,41801),(0,146)],[(0,323),(0,54151),(0,334326),(0,295686),(0,35431),(0,83)],[(0,500),(0,62669),(0,347049),(0,279939),(0,29799),(0,44)],[(0,746),(0,72037),(0,358592),(0,263742),(0,24862),(0,21)],[(0,1080),(0,82264),(0,368819),(0,247259),(0,20569),(0,9)],[(0,1523),(0,93351),(0,377606),(0,230646),(0,16871),(0,3)],[(0,2100),(0,105286),(0,384841),(0,214061),(0,13711),(0,1)],[(0,2839),(0,118044),(0,390434),(0,197644),(0,11039)]] i:=by
 rcases n with _|_|_|_|_|_|_|q
 · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i<;>rfl
 · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i<;>rfl
 · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i<;>rfl
 · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i<;>rfl
 · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i<;>rfl
 · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i<;>rfl
 · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i<;>rfl
 · dsimp only[tabTail0x3N]
   rw[rf_ble_B,rf_sub_B];dsimp only
   rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i
   · exact Prod.ext rfl (rf_u5 0 3772 131587 394307 181537 8797 0 20 6 569616474 411848857 119105625 17221700 1245000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
   · exact Prod.ext rfl (rf_u5 0 4934 145864 396404 165864 6934 0 40 3 295254414 211944602 60853800 8735800 627000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
   · exact Prod.ext rfl (rf_u5 0 6366 160801 396701 150731 5401 0 20 6 612009762 436191631 124347195 17723300 1263000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
   · exact Prod.ext rfl (rf_u5 0 8111 176316 395186 136236 4151 0 40 3 317066211 224379953 63512340 8988400 636000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
   · exact Prod.ext rfl (rf_u5 0 10219 192299 391889 122449 3144 0 20 6 656890248 461597839 129740325 18232100 1281000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
   · exact Prod.ext rfl (rf_u5 0 12742 208632 386852 109432 2342 0 40 3 340148382 237354626 66247200 9244600 645000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
   · exact Prod.ext rfl (rf_u5 1 15734 225179 380149 97224 1713 0 20 6 704365794 488098009 135287175 18748100 1299000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
   · exact Prod.ext rfl (rf_u5 5 19246 241806 371856 85861 1226 0 40 3 364555626 250883993 69059460 9504400 654000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
   · exact Prod.ext rfl (rf_u5 14 23336 258351 362091 75351 857 0 20 6 754547346 515723101 140989905 19271300 1317000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
   · exact Prod.ext rfl (rf_u5 32 28054 274664 350964 65704 582 0 40 3 390344190 264983642 71950200 9767800 663000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
   · exact Prod.ext rfl (rf_u5 64 33452 290577 338617 56907 383 0 20 6 807548958 544504507 146850675 19801700 1335000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
   · exact Prod.ext rfl (rf_u5 117 39574 305934 325184 48949 242 0 40 3 417571890 279669377 74920500 10034800 672000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
   · exact Prod.ext rfl (rf_u5 200 46461 320571 310821 41801 146 0 20 6 863487852 574474051 152871645 20339300 1353000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
   · exact Prod.ext rfl (rf_u5 323 54151 334326 295686 35431 83 0 40 3 446298135 294957218 77971440 10305400 681000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
   · exact Prod.ext rfl (rf_u5 500 62669 347049 279939 29799 44 0 20 6 922484448 605663989 159054975 20884100 1371000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
   · exact Prod.ext rfl (rf_u5 746 72037 358592 263742 24862 21 0 40 3 476583945 310863401 81104100 10579600 690000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
   · exact Prod.ext rfl (rf_u5 1080 82264 368819 247259 20569 9 0 20 6 984662418 638107009 165402825 21436100 1389000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
   · exact Prod.ext rfl (rf_u5 1523 93351 377606 230646 16871 3 0 40 3 508491975 327404378 84319560 10857400 699000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
   · exact Prod.ext rfl (rf_u5 2100 105286 384841 214061 13711 1 0 20 6 1050148722 671836231 171917355 21995300 1407000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
   · exact Prod.ext rfl (rf_u5 2839 118044 390434 197644 11039 0 0 40 3 542086536 344596817 87618900 11138800 708000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
   · rfl

private def tabTail0x4N(n i:ℕ):ℕ:=
 match Nat.ble 7 n with
 | true=>
  let q:=Nat.sub n 7
  match i with
  | 0=>Nat.div (Nat.add 28482426 (Nat.mul (Nat.add 21039543 (Nat.mul (Nat.add 6215225 (Nat.mul (Nat.add 917800 (Nat.mul (Nat.add 67750 (Nat.mul (2000) q)) q)) q)) q)) q)) 6
  | 1=>Nat.div (Nat.add 15324729 (Nat.mul (Nat.add 11155197 (Nat.mul (Nat.add 3247325 (Nat.mul (Nat.add 472550 (Nat.mul (Nat.add 34375 (Nat.mul (1000) q)) q)) q)) q)) q)) 3
  | 2=>Nat.div (Nat.add 32946396 (Nat.mul (Nat.add 23637953 (Nat.mul (Nat.add 6782325 (Nat.mul (Nat.add 972800 (Nat.mul (Nat.add 69750 (Nat.mul (2000) q)) q)) q)) q)) q)) 6
  | 3=>Nat.div (Nat.add 17689497 (Nat.mul (Nat.add 12511941 (Nat.mul (Nat.add 3539185 (Nat.mul (Nat.add 500450 (Nat.mul (Nat.add 35375 (Nat.mul (1000) q)) q)) q)) q)) q)) 3
  | 4=>Nat.div (Nat.add 37953174 (Nat.mul (Nat.add 26469867 (Nat.mul (Nat.add 7382905 (Nat.mul (Nat.add 1029400 (Nat.mul (Nat.add 71750 (Nat.mul (2000) q)) q)) q)) q)) q)) 6
  | 5=>Nat.div (Nat.add 20337513 (Nat.mul (Nat.add 13988809 (Nat.mul (Nat.add 3848025 (Nat.mul (Nat.add 529150 (Nat.mul (Nat.add 36375 (Nat.mul (1000) q)) q)) q)) q)) q)) 3
  | 6=>Nat.div (Nat.add 43550814 (Nat.mul (Nat.add 29548869 (Nat.mul (Nat.add 8017925 (Nat.mul (Nat.add 1087600 (Nat.mul (Nat.add 73750 (Nat.mul (2000) q)) q)) q)) q)) q)) 6
  | 7=>Nat.div (Nat.add 23293488 (Nat.mul (Nat.add 15592689 (Nat.mul (Nat.add 4174325 (Nat.mul (Nat.add 558650 (Nat.mul (Nat.add 37375 (Nat.mul (1000) q)) q)) q)) q)) q)) 3
  | 8=>Nat.div (Nat.add 49790124 (Nat.mul (Nat.add 32888927 (Nat.mul (Nat.add 8688345 (Nat.mul (Nat.add 1147400 (Nat.mul (Nat.add 75750 (Nat.mul (2000) q)) q)) q)) q)) q)) 6
  | 9=>Nat.div (Nat.add 26583528 (Nat.mul (Nat.add 17330661 (Nat.mul (Nat.add 4518565 (Nat.mul (Nat.add 588950 (Nat.mul (Nat.add 38375 (Nat.mul (1000) q)) q)) q)) q)) q)) 3
  | _=>0
 | false=>
  match i with
  | 0=>match n with | 0=>0 | 1=>78 | 2=>5681 | 3=>54109 | 4=>253662 | 5=>823640 | 6=>2134343 | _=>0
  | 1=>match n with | 0=>0 | 1=>149 | 2=>7498 | 3=>64647 | 4=>289196 | 5=>913745 | 6=>2325894 | _=>0
  | 2=>match n with | 0=>0 | 1=>263 | 2=>9751 | 3=>76764 | 4=>328602 | 5=>1011565 | 6=>2530953 | _=>0
  | 3=>match n with | 0=>0 | 1=>437 | 2=>12514 | 3=>90631 | 4=>372188 | 5=>1117585 | 6=>2750222 | _=>0
  | 4=>match n with | 0=>0 | 1=>692 | 2=>15869 | 3=>106431 | 4=>420278 | 5=>1232310 | 6=>2984427 | _=>0
  | 5=>match n with | 0=>0 | 1=>1053 | 2=>19906 | 3=>124359 | 4=>473212 | 5=>1356265 | 6=>3234318 | _=>0
  | 6=>match n with | 0=>1 | 1=>1550 | 2=>24724 | 3=>144623 | 4=>531347 | 5=>1489996 | 6=>3500670 | _=>0
  | 7=>match n with | 0=>5 | 1=>2218 | 2=>30431 | 3=>167444 | 4=>595057 | 5=>1634070 | 6=>3784283 | _=>0
  | 8=>match n with | 0=>15 | 1=>3097 | 2=>37144 | 3=>193056 | 4=>664733 | 5=>1789075 | 6=>4085982 | _=>0
  | 9=>match n with | 0=>37 | 1=>4234 | 2=>44991 | 3=>221708 | 4=>740785 | 5=>1955622 | 6=>4406619 | _=>0
  | _=>0

private theorem tabTail0x4N_eq(n i:ℕ):(tabTail0x4N n i,0)=toneAt 5 n [[(0,0),(78,0),(5213,0),(21193,0),(12663,0),(853,0)],[(0,0),(149,0),(6604,0),(21894,0),(10804,0),(549,0)],[(0,0),(263,0),(8173,0),(22203,0),(9023,0),(338,0)],[(0,0),(437,0),(9892,0),(22102,0),(7372,0),(197,0)],[(0,0),(692,0),(11717,0),(21597,0),(5887,0),(107,0)],[(0,0),(1053,0),(13588,0),(20718,0),(4588,0),(53,0)],[(1,0),(1544,0),(15439,0),(19509,0),(3484,0),(23,0)],[(5,0),(2188,0),(17198,0),(18028,0),(2573,0),(8,0)],[(15,0),(3007,0),(18787,0),(16347,0),(1842,0),(2,0)],[(37,0),(4012,0),(20142,0),(14532,0),(1277,0)]] i:=by
 rcases n with _|_|_|_|_|_|_|q
 · rcases i with _|_|_|_|_|_|_|_|_|_|i<;>rfl
 · rcases i with _|_|_|_|_|_|_|_|_|_|i<;>rfl
 · rcases i with _|_|_|_|_|_|_|_|_|_|i<;>rfl
 · rcases i with _|_|_|_|_|_|_|_|_|_|i<;>rfl
 · rcases i with _|_|_|_|_|_|_|_|_|_|i<;>rfl
 · rcases i with _|_|_|_|_|_|_|_|_|_|i<;>rfl
 · rcases i with _|_|_|_|_|_|_|_|_|_|i<;>rfl
 · dsimp only[tabTail0x4N]
   rw[rf_ble_B,rf_sub_B];dsimp only
   rcases i with _|_|_|_|_|_|_|_|_|_|i
   · exact Prod.ext (rf_u5 0 78 5213 21193 12663 853 0 20 6 28482426 21039543 6215225 917800 67750 2000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
   · exact Prod.ext (rf_u5 0 149 6604 21894 10804 549 0 40 3 15324729 11155197 3247325 472550 34375 1000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
   · exact Prod.ext (rf_u5 0 263 8173 22203 9023 338 0 20 6 32946396 23637953 6782325 972800 69750 2000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
   · exact Prod.ext (rf_u5 0 437 9892 22102 7372 197 0 40 3 17689497 12511941 3539185 500450 35375 1000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
   · exact Prod.ext (rf_u5 0 692 11717 21597 5887 107 0 20 6 37953174 26469867 7382905 1029400 71750 2000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
   · exact Prod.ext (rf_u5 0 1053 13588 20718 4588 53 0 40 3 20337513 13988809 3848025 529150 36375 1000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
   · exact Prod.ext (rf_u5 1 1544 15439 19509 3484 23 0 20 6 43550814 29548869 8017925 1087600 73750 2000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
   · exact Prod.ext (rf_u5 5 2188 17198 18028 2573 8 0 40 3 23293488 15592689 4174325 558650 37375 1000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
   · exact Prod.ext (rf_u5 15 3007 18787 16347 1842 2 0 20 6 49790124 32888927 8688345 1147400 75750 2000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
   · exact Prod.ext (rf_u5 37 4012 20142 14532 1277 0 0 40 3 26583528 17330661 4518565 588950 38375 1000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
   · rfl

private def tabTail0x5N(n i:ℕ):ℕ:=
 match Nat.ble 7 n with
 | true=>
  let q:=Nat.sub n 7
  match i with
  | 0=>Nat.div (Nat.add 120120 (Nat.mul (Nat.add 101524 (Nat.mul (Nat.add 34200 (Nat.mul (Nat.add 5740 (Nat.mul (Nat.add 480 (Nat.mul (16) q)) q)) q)) q)) q)) 15
  | 1=>Nat.div (Nat.add 295470 (Nat.mul (Nat.add 239463 (Nat.mul (Nat.add 77375 (Nat.mul (Nat.add 12460 (Nat.mul (Nat.add 1000 (Nat.mul (32) q)) q)) q)) q)) q)) 30
  | 2=>Nat.div (Nat.add 180180 (Nat.mul (Nat.add 140274 (Nat.mul (Nat.add 43550 (Nat.mul (Nat.add 6740 (Nat.mul (Nat.add 520 (Nat.mul (16) q)) q)) q)) q)) q)) 15
  | 3=>Nat.div (Nat.add 436170 (Nat.mul (Nat.add 326693 (Nat.mul (Nat.add 97605 (Nat.mul (Nat.add 14540 (Nat.mul (Nat.add 1080 (Nat.mul (32) q)) q)) q)) q)) q)) 30
  | _=>0
 | false=>
  match i with
  | 0=>match n with | 0=>0 | 1=>0 | 2=>0 | 3=>24 | 4=>224 | 5=>1008 | 6=>3168 | _=>0
  | 1=>match n with | 0=>0 | 1=>0 | 2=>1 | 3=>47 | 4=>342 | 5=>1378 | 6=>4063 | _=>0
  | 2=>match n with | 0=>0 | 1=>0 | 2=>4 | 3=>84 | 4=>504 | 5=>1848 | 6=>5148 | _=>0
  | 3=>match n with | 0=>0 | 1=>0 | 2=>11 | 3=>141 | 4=>722 | 5=>2438 | 6=>6453 | _=>0
  | _=>0

private theorem tabTail0x5N_eq(n i:ℕ):(0,tabTail0x5N n i)=toneAt 5 n [[(0,0),(0,0),(0,0),(0,24),(0,80),(0,24)],[(0,0),(0,0),(0,1),(0,41),(0,75),(0,11)],[(0,0),(0,0),(0,4),(0,60),(0,60),(0,4)],[(0,0),(0,0),(0,11),(0,75),(0,41),(0,1)]] i:=by
 rcases n with _|_|_|_|_|_|_|q
 · rcases i with _|_|_|_|i<;>rfl
 · rcases i with _|_|_|_|i<;>rfl
 · rcases i with _|_|_|_|i<;>rfl
 · rcases i with _|_|_|_|i<;>rfl
 · rcases i with _|_|_|_|i<;>rfl
 · rcases i with _|_|_|_|i<;>rfl
 · rcases i with _|_|_|_|i<;>rfl
 · dsimp only[tabTail0x5N]
   rw[rf_ble_B,rf_sub_B];dsimp only
   rcases i with _|_|_|_|i
   · exact Prod.ext rfl (rf_u5 0 0 0 24 80 24 0 8 15 120120 101524 34200 5740 480 16 q (Nat.succ_pos 7) (Nat.succ_pos 14) rfl rfl rfl rfl rfl rfl rfl)
   · exact Prod.ext rfl (rf_u5 0 0 1 41 75 11 0 4 30 295470 239463 77375 12460 1000 32 q (Nat.succ_pos 3) (Nat.succ_pos 29) rfl rfl rfl rfl rfl rfl rfl)
   · exact Prod.ext rfl (rf_u5 0 0 4 60 60 4 0 8 15 180180 140274 43550 6740 520 16 q (Nat.succ_pos 7) (Nat.succ_pos 14) rfl rfl rfl rfl rfl rfl rfl)
   · exact Prod.ext rfl (rf_u5 0 0 11 75 41 1 0 4 30 436170 326693 97605 14540 1080 32 q (Nat.succ_pos 3) (Nat.succ_pos 29) rfl rfl rfl rfl rfl rfl rfl)
   · rfl

def evalTail0(n m:ℕ):Note:=
 let p0:=tabTail0x0N (Nat.div m 4) (Nat.mod m 4)
 match Nat.ble (Nat.mul 3 n) m with
 | false=>(p0,0)
 | true=>
  let d1:=Nat.sub m (Nat.mul 3 n)
  let n1:=tabTail0x1N (Nat.div d1 10) (Nat.mod d1 10)
  match Nat.ble (Nat.mul 4 n) m with
  | false=>(p0,n1)
  | true=>
   let d2:=Nat.sub m (Nat.mul 4 n)
   let p2:=tabTail0x2N (Nat.div d2 20) (Nat.mod d2 20)
   match Nat.ble (Nat.mul 8 n) m with
   | false=>(Nat.add p0 p2,n1)
   | true=>
    let d3:=Nat.sub m (Nat.mul 8 n)
    let n3:=tabTail0x3N (Nat.div d3 20) (Nat.mod d3 20)
    match Nat.ble (Nat.mul 9 n) m with
    | false=>(Nat.add p0 p2,Nat.add n1 n3)
    | true=>
     let d4:=Nat.sub m (Nat.mul 9 n)
     let p4:=tabTail0x4N (Nat.div d4 10) (Nat.mod d4 10)
     match Nat.ble (Nat.mul 12 n) m with
     | false=>(Nat.add (Nat.add p0 p2) p4,Nat.add n1 n3)
     | true=>
      let d5:=Nat.sub m (Nat.mul 12 n)
      let n5:=tabTail0x5N (Nat.div d5 4) (Nat.mod d5 4)
      (Nat.add (Nat.add p0 p2) p4,Nat.add (Nat.add n1 n3) n5)

theorem evalTail0_eq(n m:ℕ):evalTail0 n m=applyChannels n m tailLane0:=by
 have h0:=tabTail0x0N_eq (m/4) (m%4)
 have h1:=tabTail0x1N_eq ((m-3*n)/10) ((m-3*n)%10)
 have h2:=tabTail0x2N_eq ((m-4*n)/20) ((m-4*n)%20)
 have h3:=tabTail0x3N_eq ((m-8*n)/20) ((m-8*n)%20)
 have h4:=tabTail0x4N_eq ((m-9*n)/10) ((m-9*n)%10)
 have h5:=tabTail0x5N_eq ((m-12*n)/4) ((m-12*n)%4)
 dsimp only[evalTail0,applyChannels,tailLane0,Channel.calcAt,chooseFast]
 simp only[Nat.zero_mul,Nat.sub_zero,Nat.zero_le,ite_true,rf_add_def,rf_mul_def,rf_sub_def,rf_div_def,rf_mod_def, ←h0, ←h1, ←h2, ←h3, ←h4, ←h5]
 cases hb1:Nat.ble (3*n) m
 · have hlt:¬ 3*n≤ m:=fun h=>by rw[Nat.ble_eq.mpr h] at hb1;contradiction
   simp[show ¬ 3*n≤ m by omega,show ¬ 4*n≤ m by omega,show ¬ 8*n≤ m by omega,show ¬ 9*n≤ m by omega,show ¬ 12*n≤ m by omega,blend,amplify,quiet]
 · have hle1:3*n≤ m:=Nat.ble_eq.mp hb1
   cases hb2:Nat.ble (4*n) m
   · have hlt:¬ 4*n≤ m:=fun h=>by rw[Nat.ble_eq.mpr h] at hb2;contradiction
     simp[hle1,show ¬ 4*n≤ m by omega,show ¬ 8*n≤ m by omega,show ¬ 9*n≤ m by omega,show ¬ 12*n≤ m by omega,blend,amplify,quiet]
   · have hle2:4*n≤ m:=Nat.ble_eq.mp hb2
     cases hb3:Nat.ble (8*n) m
     · have hlt:¬ 8*n≤ m:=fun h=>by rw[Nat.ble_eq.mpr h] at hb3;contradiction
       simp[hle1,hle2,show ¬ 8*n≤ m by omega,show ¬ 9*n≤ m by omega,show ¬ 12*n≤ m by omega,blend,amplify,quiet]
     · have hle3:8*n≤ m:=Nat.ble_eq.mp hb3
       cases hb4:Nat.ble (9*n) m
       · have hlt:¬ 9*n≤ m:=fun h=>by rw[Nat.ble_eq.mpr h] at hb4;contradiction
         simp[hle1,hle2,hle3,show ¬ 9*n≤ m by omega,show ¬ 12*n≤ m by omega,blend,amplify,quiet]
       · have hle4:9*n≤ m:=Nat.ble_eq.mp hb4
         cases hb5:Nat.ble (12*n) m
         · have hlt:¬ 12*n≤ m:=fun h=>by rw[Nat.ble_eq.mpr h] at hb5;contradiction
           simp[hle1,hle2,hle3,hle4,show ¬ 12*n≤ m by omega,blend,amplify,quiet,Nat.add_assoc]
         · have hle5:12*n≤ m:=Nat.ble_eq.mp hb5
           simp[hle1,hle2,hle3,hle4,hle5,blend,amplify,quiet,Nat.add_assoc]

private def tabTail1x0N(n i:ℕ):ℕ:=
 match Nat.ble 7 n with
 | true=>
  let q:=Nat.sub n 7
  match i with
  | 0=>Nat.div (Nat.add 876120 (Nat.mul (Nat.add 570003 (Nat.mul (Nat.add 148025 (Nat.mul (Nat.add 19180 (Nat.mul (Nat.add 1240 (Nat.mul (32) q)) q)) q)) q)) q)) 30
  | 1=>Nat.div (Nat.add 514080 (Nat.mul (Nat.add 323844 (Nat.mul (Nat.add 81440 (Nat.mul (Nat.add 10220 (Nat.mul (Nat.add 640 (Nat.mul (16) q)) q)) q)) q)) q)) 15
  | 2=>Nat.div (Nat.add 1200600 (Nat.mul (Nat.add 733043 (Nat.mul (Nat.add 178695 (Nat.mul (Nat.add 21740 (Nat.mul (Nat.add 1320 (Nat.mul (32) q)) q)) q)) q)) q)) 30
  | 3=>Nat.div (Nat.add 697680 (Nat.mul (Nat.add 413274 (Nat.mul (Nat.add 97750 (Nat.mul (Nat.add 11540 (Nat.mul (Nat.add 680 (Nat.mul (16) q)) q)) q)) q)) q)) 15
  | _=>0
 | false=>
  match i with
  | 0=>match n with | 0=>0 | 1=>11 | 2=>141 | 3=>722 | 4=>2438 | 5=>6453 | 6=>14539 | _=>0
  | 1=>match n with | 0=>0 | 1=>24 | 2=>224 | 3=>1008 | 4=>3168 | 5=>8008 | 6=>17472 | _=>0
  | 2=>match n with | 0=>1 | 1=>47 | 2=>342 | 3=>1378 | 4=>4063 | 5=>9849 | 6=>20860 | _=>0
  | 3=>match n with | 0=>4 | 1=>84 | 2=>504 | 3=>1848 | 4=>5148 | 5=>12012 | 6=>24752 | _=>0
  | _=>0

private theorem tabTail1x0N_eq(n i:ℕ):(tabTail1x0N n i,0)=toneAt 5 n [[(0,0),(11,0),(75,0),(41,0),(1,0)],[(0,0),(24,0),(80,0),(24,0)],[(1,0),(41,0),(75,0),(11,0)],[(4,0),(60,0),(60,0),(4,0)]] i:=by
 rcases n with _|_|_|_|_|_|_|q
 · rcases i with _|_|_|_|i<;>rfl
 · rcases i with _|_|_|_|i<;>rfl
 · rcases i with _|_|_|_|i<;>rfl
 · rcases i with _|_|_|_|i<;>rfl
 · rcases i with _|_|_|_|i<;>rfl
 · rcases i with _|_|_|_|i<;>rfl
 · rcases i with _|_|_|_|i<;>rfl
 · dsimp only[tabTail1x0N]
   rw[rf_ble_B,rf_sub_B];dsimp only
   rcases i with _|_|_|_|i
   · exact Prod.ext (rf_u5 0 11 75 41 1 0 0 4 30 876120 570003 148025 19180 1240 32 q (Nat.succ_pos 3) (Nat.succ_pos 29) rfl rfl rfl rfl rfl rfl rfl) rfl
   · exact Prod.ext (rf_u5 0 24 80 24 0 0 0 8 15 514080 323844 81440 10220 640 16 q (Nat.succ_pos 7) (Nat.succ_pos 14) rfl rfl rfl rfl rfl rfl rfl) rfl
   · exact Prod.ext (rf_u5 1 41 75 11 0 0 0 4 30 1200600 733043 178695 21740 1320 32 q (Nat.succ_pos 3) (Nat.succ_pos 29) rfl rfl rfl rfl rfl rfl rfl) rfl
   · exact Prod.ext (rf_u5 4 60 60 4 0 0 0 8 15 697680 413274 97750 11540 680 16 q (Nat.succ_pos 7) (Nat.succ_pos 14) rfl rfl rfl rfl rfl rfl rfl) rfl
   · rfl

private def tabTail1x1N(n i:ℕ):ℕ:=
 match Nat.ble 7 n with
 | true=>
  let q:=Nat.sub n 7
  match i with
  | 0=>Nat.div (Nat.add 17689497 (Nat.mul (Nat.add 12511941 (Nat.mul (Nat.add 3539185 (Nat.mul (Nat.add 500450 (Nat.mul (Nat.add 35375 (Nat.mul (1000) q)) q)) q)) q)) q)) 3
  | 1=>Nat.div (Nat.add 37953174 (Nat.mul (Nat.add 26469867 (Nat.mul (Nat.add 7382905 (Nat.mul (Nat.add 1029400 (Nat.mul (Nat.add 71750 (Nat.mul (2000) q)) q)) q)) q)) q)) 6
  | 2=>Nat.div (Nat.add 20337513 (Nat.mul (Nat.add 13988809 (Nat.mul (Nat.add 3848025 (Nat.mul (Nat.add 529150 (Nat.mul (Nat.add 36375 (Nat.mul (1000) q)) q)) q)) q)) q)) 3
  | 3=>Nat.div (Nat.add 43550814 (Nat.mul (Nat.add 29548869 (Nat.mul (Nat.add 8017925 (Nat.mul (Nat.add 1087600 (Nat.mul (Nat.add 73750 (Nat.mul (2000) q)) q)) q)) q)) q)) 6
  | 4=>Nat.div (Nat.add 23293488 (Nat.mul (Nat.add 15592689 (Nat.mul (Nat.add 4174325 (Nat.mul (Nat.add 558650 (Nat.mul (Nat.add 37375 (Nat.mul (1000) q)) q)) q)) q)) q)) 3
  | 5=>Nat.div (Nat.add 49790124 (Nat.mul (Nat.add 32888927 (Nat.mul (Nat.add 8688345 (Nat.mul (Nat.add 1147400 (Nat.mul (Nat.add 75750 (Nat.mul (2000) q)) q)) q)) q)) q)) 6
  | 6=>Nat.div (Nat.add 26583528 (Nat.mul (Nat.add 17330661 (Nat.mul (Nat.add 4518565 (Nat.mul (Nat.add 588950 (Nat.mul (Nat.add 38375 (Nat.mul (1000) q)) q)) q)) q)) q)) 3
  | 7=>Nat.div (Nat.add 56724744 (Nat.mul (Nat.add 36504393 (Nat.mul (Nat.add 9395125 (Nat.mul (Nat.add 1208800 (Nat.mul (Nat.add 77750 (Nat.mul (2000) q)) q)) q)) q)) q)) 6
  | 8=>Nat.div (Nat.add 30235176 (Nat.mul (Nat.add 19209997 (Nat.mul (Nat.add 4881225 (Nat.mul (Nat.add 620050 (Nat.mul (Nat.add 39375 (Nat.mul (1000) q)) q)) q)) q)) q)) 3
  | 9=>Nat.div (Nat.add 64411224 (Nat.mul (Nat.add 40410003 (Nat.mul (Nat.add 10139225 (Nat.mul (Nat.add 1271800 (Nat.mul (Nat.add 79750 (Nat.mul (2000) q)) q)) q)) q)) q)) 6
  | _=>0
 | false=>
  match i with
  | 0=>match n with | 0=>0 | 1=>437 | 2=>12514 | 3=>90631 | 4=>372188 | 5=>1117585 | 6=>2750222 | _=>0
  | 1=>match n with | 0=>0 | 1=>692 | 2=>15869 | 3=>106431 | 4=>420278 | 5=>1232310 | 6=>2984427 | _=>0
  | 2=>match n with | 0=>0 | 1=>1053 | 2=>19906 | 3=>124359 | 4=>473212 | 5=>1356265 | 6=>3234318 | _=>0
  | 3=>match n with | 0=>1 | 1=>1550 | 2=>24724 | 3=>144623 | 4=>531347 | 5=>1489996 | 6=>3500670 | _=>0
  | 4=>match n with | 0=>5 | 1=>2218 | 2=>30431 | 3=>167444 | 4=>595057 | 5=>1634070 | 6=>3784283 | _=>0
  | 5=>match n with | 0=>15 | 1=>3097 | 2=>37144 | 3=>193056 | 4=>664733 | 5=>1789075 | 6=>4085982 | _=>0
  | 6=>match n with | 0=>37 | 1=>4234 | 2=>44991 | 3=>221708 | 4=>740785 | 5=>1955622 | 6=>4406619 | _=>0
  | 7=>match n with | 0=>78 | 1=>5681 | 2=>54109 | 3=>253662 | 4=>823640 | 5=>2134343 | 6=>4747071 | _=>0
  | 8=>match n with | 0=>149 | 1=>7498 | 2=>64647 | 3=>289196 | 4=>913745 | 5=>2325894 | 6=>5108243 | _=>0
  | 9=>match n with | 0=>263 | 1=>9751 | 2=>76764 | 3=>328602 | 4=>1011565 | 5=>2530953 | 6=>5491066 | _=>0
  | _=>0

private theorem tabTail1x1N_eq(n i:ℕ):(0,tabTail1x1N n i)=toneAt 5 n [[(0,0),(0,437),(0,9892),(0,22102),(0,7372),(0,197)],[(0,0),(0,692),(0,11717),(0,21597),(0,5887),(0,107)],[(0,0),(0,1053),(0,13588),(0,20718),(0,4588),(0,53)],[(0,1),(0,1544),(0,15439),(0,19509),(0,3484),(0,23)],[(0,5),(0,2188),(0,17198),(0,18028),(0,2573),(0,8)],[(0,15),(0,3007),(0,18787),(0,16347),(0,1842),(0,2)],[(0,37),(0,4012),(0,20142),(0,14532),(0,1277)],[(0,78),(0,5213),(0,21193),(0,12663),(0,853)],[(0,149),(0,6604),(0,21894),(0,10804),(0,549)],[(0,263),(0,8173),(0,22203),(0,9023),(0,338)]] i:=by
 rcases n with _|_|_|_|_|_|_|q
 · rcases i with _|_|_|_|_|_|_|_|_|_|i<;>rfl
 · rcases i with _|_|_|_|_|_|_|_|_|_|i<;>rfl
 · rcases i with _|_|_|_|_|_|_|_|_|_|i<;>rfl
 · rcases i with _|_|_|_|_|_|_|_|_|_|i<;>rfl
 · rcases i with _|_|_|_|_|_|_|_|_|_|i<;>rfl
 · rcases i with _|_|_|_|_|_|_|_|_|_|i<;>rfl
 · rcases i with _|_|_|_|_|_|_|_|_|_|i<;>rfl
 · dsimp only[tabTail1x1N]
   rw[rf_ble_B,rf_sub_B];dsimp only
   rcases i with _|_|_|_|_|_|_|_|_|_|i
   · exact Prod.ext rfl (rf_u5 0 437 9892 22102 7372 197 0 40 3 17689497 12511941 3539185 500450 35375 1000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
   · exact Prod.ext rfl (rf_u5 0 692 11717 21597 5887 107 0 20 6 37953174 26469867 7382905 1029400 71750 2000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
   · exact Prod.ext rfl (rf_u5 0 1053 13588 20718 4588 53 0 40 3 20337513 13988809 3848025 529150 36375 1000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
   · exact Prod.ext rfl (rf_u5 1 1544 15439 19509 3484 23 0 20 6 43550814 29548869 8017925 1087600 73750 2000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
   · exact Prod.ext rfl (rf_u5 5 2188 17198 18028 2573 8 0 40 3 23293488 15592689 4174325 558650 37375 1000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
   · exact Prod.ext rfl (rf_u5 15 3007 18787 16347 1842 2 0 20 6 49790124 32888927 8688345 1147400 75750 2000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
   · exact Prod.ext rfl (rf_u5 37 4012 20142 14532 1277 0 0 40 3 26583528 17330661 4518565 588950 38375 1000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
   · exact Prod.ext rfl (rf_u5 78 5213 21193 12663 853 0 0 20 6 56724744 36504393 9395125 1208800 77750 2000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
   · exact Prod.ext rfl (rf_u5 149 6604 21894 10804 549 0 0 40 3 30235176 19209997 4881225 620050 39375 1000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
   · exact Prod.ext rfl (rf_u5 263 8173 22203 9023 338 0 0 20 6 64411224 40410003 10139225 1271800 79750 2000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
   · rfl

private def tabTail1x2N(n i:ℕ):ℕ:=
 match Nat.ble 7 n with
 | true=>
  let q:=Nat.sub n 7
  match i with
  | 0=>Nat.div (Nat.add 302388807 (Nat.mul (Nat.add 216031201 (Nat.mul (Nat.add 61731600 (Nat.mul (Nat.add 8819600 (Nat.mul (Nat.add 630000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
  | 1=>Nat.div (Nat.add 626691618 (Nat.mul (Nat.add 444541649 (Nat.mul (Nat.add 126128025 (Nat.mul (Nat.add 17892100 (Nat.mul (Nat.add 1269000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
  | 2=>Nat.div (Nat.add 324618126 (Nat.mul (Nat.add 228644638 (Nat.mul (Nat.add 64415460 (Nat.mul (Nat.add 9073400 (Nat.mul (Nat.add 639000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
  | 3=>Nat.div (Nat.add 672425082 (Nat.mul (Nat.add 470309111 (Nat.mul (Nat.add 131572155 (Nat.mul (Nat.add 18403300 (Nat.mul (Nat.add 1287000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
  | 4=>Nat.div (Nat.add 348135882 (Nat.mul (Nat.add 241802497 (Nat.mul (Nat.add 67176000 (Nat.mul (Nat.add 9330800 (Nat.mul (Nat.add 648000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
  | 5=>Nat.div (Nat.add 720790248 (Nat.mul (Nat.add 497180807 (Nat.mul (Nat.add 137170725 (Nat.mul (Nat.add 18921700 (Nat.mul (Nat.add 1305000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
  | 6=>Nat.div (Nat.add 372997287 (Nat.mul (Nat.add 255520222 (Nat.mul (Nat.add 70014300 (Nat.mul (Nat.add 9591800 (Nat.mul (Nat.add 657000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
  | 7=>Nat.div (Nat.add 771899088 (Nat.mul (Nat.add 525187841 (Nat.mul (Nat.add 142925895 (Nat.mul (Nat.add 19447300 (Nat.mul (Nat.add 1323000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
  | 8=>Nat.div (Nat.add 399259110 (Nat.mul (Nat.add 269813473 (Nat.mul (Nat.add 72931440 (Nat.mul (Nat.add 9856400 (Nat.mul (Nat.add 666000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
  | 9=>Nat.div (Nat.add 825866712 (Nat.mul (Nat.add 554361749 (Nat.mul (Nat.add 148839825 (Nat.mul (Nat.add 19980100 (Nat.mul (Nat.add 1341000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
  | 10=>Nat.div (Nat.add 426979695 (Nat.mul (Nat.add 284698126 (Nat.mul (Nat.add 75928500 (Nat.mul (Nat.add 10124600 (Nat.mul (Nat.add 675000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
  | 11=>Nat.div (Nat.add 882811398 (Nat.mul (Nat.add 584734499 (Nat.mul (Nat.add 154914675 (Nat.mul (Nat.add 20520100 (Nat.mul (Nat.add 1359000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
  | 12=>Nat.div (Nat.add 456218985 (Nat.mul (Nat.add 300190273 (Nat.mul (Nat.add 79006560 (Nat.mul (Nat.add 10396400 (Nat.mul (Nat.add 684000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
  | 13=>Nat.div (Nat.add 942854652 (Nat.mul (Nat.add 616338491 (Nat.mul (Nat.add 161152605 (Nat.mul (Nat.add 21067300 (Nat.mul (Nat.add 1377000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
  | 14=>Nat.div (Nat.add 487038543 (Nat.mul (Nat.add 316306222 (Nat.mul (Nat.add 82166700 (Nat.mul (Nat.add 10671800 (Nat.mul (Nat.add 693000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
  | 15=>Nat.div (Nat.add 1006121232 (Nat.mul (Nat.add 649206557 (Nat.mul (Nat.add 167555775 (Nat.mul (Nat.add 21621700 (Nat.mul (Nat.add 1395000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
  | 16=>Nat.div (Nat.add 519501573 (Nat.mul (Nat.add 333062497 (Nat.mul (Nat.add 85410000 (Nat.mul (Nat.add 10950800 (Nat.mul (Nat.add 702000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
  | 17=>Nat.div (Nat.add 1072739208 (Nat.mul (Nat.add 683371961 (Nat.mul (Nat.add 174126345 (Nat.mul (Nat.add 22183300 (Nat.mul (Nat.add 1413000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
  | 18=>Nat.div (Nat.add 553672944 (Nat.mul (Nat.add 350475838 (Nat.mul (Nat.add 88737540 (Nat.mul (Nat.add 11233400 (Nat.mul (Nat.add 711000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
  | 19=>Nat.div (Nat.add 1142839992 (Nat.mul (Nat.add 718868399 (Nat.mul (Nat.add 180866475 (Nat.mul (Nat.add 22752100 (Nat.mul (Nat.add 1431000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
  | _=>0
 | false=>
  match i with
  | 0=>match n with | 0=>0 | 1=>5867 | 2=>190934 | 3=>1454401 | 4=>6135468 | 5=>18733335 | 6=>46627202 | _=>0
  | 1=>match n with | 0=>0 | 1=>7504 | 2=>216083 | 3=>1579837 | 4=>6528866 | 5=>19689270 | 6=>48603149 | _=>0
  | 2=>match n with | 0=>0 | 1=>9486 | 2=>243812 | 3=>1713778 | 4=>6942184 | 5=>20683830 | 6=>50645516 | _=>0
  | 3=>match n with | 0=>0 | 1=>11866 | 2=>274317 | 3=>1856653 | 4=>7376174 | 5=>21718180 | 6=>52755971 | _=>0
  | 4=>match n with | 0=>1 | 1=>14700 | 2=>307799 | 3=>2008898 | 4=>7831597 | 5=>22793496 | 6=>54936195 | _=>0
  | 5=>match n with | 0=>4 | 1=>18051 | 2=>344473 | 3=>2170970 | 4=>8309242 | 5=>23910989 | 6=>57187911 | _=>0
  | 6=>match n with | 0=>11 | 1=>21985 | 2=>384559 | 3=>2343333 | 4=>8809907 | 5=>25071881 | 6=>59512855 | _=>0
  | 7=>match n with | 0=>26 | 1=>26577 | 2=>428293 | 3=>2526474 | 4=>9334420 | 5=>26277431 | 6=>61912807 | _=>0
  | 8=>match n with | 0=>53 | 1=>31904 | 2=>475915 | 3=>2720886 | 4=>9883617 | 5=>27528908 | 6=>64389559 | _=>0
  | 9=>match n with | 0=>99 | 1=>38053 | 2=>527682 | 3=>2927086 | 4=>10458365 | 5=>28827619 | 6=>66944948 | _=>0
  | 10=>match n with | 0=>171 | 1=>45113 | 2=>583855 | 3=>3145597 | 4=>11059539 | 5=>30174881 | 6=>69580823 | _=>0
  | 11=>match n with | 0=>280 | 1=>53184 | 2=>644713 | 3=>3376967 | 4=>11688046 | 5=>31572050 | 6=>72299079 | _=>0
  | 12=>match n with | 0=>438 | 1=>62369 | 2=>710540 | 3=>3621751 | 4=>12344802 | 5=>33020493 | 6=>75101624 | _=>0
  | 13=>match n with | 0=>660 | 1=>72781 | 2=>781637 | 3=>3880528 | 4=>13030754 | 5=>34521615 | 6=>77990411 | _=>0
  | 14=>match n with | 0=>963 | 1=>84537 | 2=>858311 | 3=>4153885 | 4=>13746859 | 5=>36076833 | 6=>80967407 | _=>0
  | 15=>match n with | 0=>1368 | 1=>97765 | 2=>940887 | 3=>4442434 | 4=>14494106 | 5=>37687603 | 6=>84034625 | _=>0
  | 16=>match n with | 0=>1898 | 1=>112597 | 2=>1029696 | 3=>4746795 | 4=>15273494 | 5=>39355393 | 6=>87194092 | _=>0
  | 17=>match n with | 0=>2581 | 1=>129177 | 2=>1125088 | 3=>5067614 | 4=>16086055 | 5=>41081711 | 6=>90447882 | _=>0
  | 18=>match n with | 0=>3446 | 1=>147652 | 2=>1227418 | 3=>5405544 | 4=>16932830 | 5=>42868076 | 6=>93798082 | _=>0
  | 19=>match n with | 0=>4529 | 1=>168183 | 2=>1337062 | 3=>5761266 | 4=>17814895 | 5=>44716049 | 6=>97246828 | _=>0
  | _=>0

private theorem tabTail1x2N_eq(n i:ℕ):(tabTail1x2N n i,0)=toneAt 5 n [[(0,0),(5867,0),(155732,0),(396802,0),(155732,0),(5867,0)],[(0,0),(7504,0),(171059,0),(395899,0),(141009,0),(4529,0)],[(0,0),(9486,0),(186896,0),(393196,0),(126976,0),(3446,0)],[(0,0),(11866,0),(203121,0),(388741,0),(113691,0),(2581,0)],[(1,0),(14694,0),(219614,0),(382584,0),(101209,0),(1898,0)],[(4,0),(18027,0),(236227,0),(374817,0),(89557,0),(1368,0)],[(11,0),(21919,0),(252814,0),(365534,0),(78759,0),(963,0)],[(26,0),(26421,0),(269221,0),(354851,0),(68821,0),(660,0)],[(53,0),(31586,0),(285286,0),(342896,0),(59741,0),(438,0)],[(99,0),(37459,0),(300849,0),(329809,0),(51504,0),(280,0)],[(171,0),(44087,0),(315742,0),(315742,0),(44087,0),(171,0)],[(280,0),(51504,0),(329809,0),(300849,0),(37459,0),(99,0)],[(438,0),(59741,0),(342896,0),(285286,0),(31586,0),(53,0)],[(660,0),(68821,0),(354851,0),(269221,0),(26421,0),(26,0)],[(963,0),(78759,0),(365534,0),(252814,0),(21919,0),(11,0)],[(1368,0),(89557,0),(374817,0),(236227,0),(18027,0),(4,0)],[(1898,0),(101209,0),(382584,0),(219614,0),(14694,0),(1,0)],[(2581,0),(113691,0),(388741,0),(203121,0),(11866,0)],[(3446,0),(126976,0),(393196,0),(186896,0),(9486,0)],[(4529,0),(141009,0),(395899,0),(171059,0),(7504,0)]] i:=by
 rcases n with _|_|_|_|_|_|_|q
 · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i<;>rfl
 · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i<;>rfl
 · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i<;>rfl
 · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i<;>rfl
 · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i<;>rfl
 · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i<;>rfl
 · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i<;>rfl
 · dsimp only[tabTail1x2N]
   rw[rf_ble_B,rf_sub_B];dsimp only
   rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i
   · exact Prod.ext (rf_u5 0 5867 155732 396802 155732 5867 0 40 3 302388807 216031201 61731600 8819600 630000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
   · exact Prod.ext (rf_u5 0 7504 171059 395899 141009 4529 0 20 6 626691618 444541649 126128025 17892100 1269000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
   · exact Prod.ext (rf_u5 0 9486 186896 393196 126976 3446 0 40 3 324618126 228644638 64415460 9073400 639000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
   · exact Prod.ext (rf_u5 0 11866 203121 388741 113691 2581 0 20 6 672425082 470309111 131572155 18403300 1287000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
   · exact Prod.ext (rf_u5 1 14694 219614 382584 101209 1898 0 40 3 348135882 241802497 67176000 9330800 648000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
   · exact Prod.ext (rf_u5 4 18027 236227 374817 89557 1368 0 20 6 720790248 497180807 137170725 18921700 1305000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
   · exact Prod.ext (rf_u5 11 21919 252814 365534 78759 963 0 40 3 372997287 255520222 70014300 9591800 657000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
   · exact Prod.ext (rf_u5 26 26421 269221 354851 68821 660 0 20 6 771899088 525187841 142925895 19447300 1323000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
   · exact Prod.ext (rf_u5 53 31586 285286 342896 59741 438 0 40 3 399259110 269813473 72931440 9856400 666000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
   · exact Prod.ext (rf_u5 99 37459 300849 329809 51504 280 0 20 6 825866712 554361749 148839825 19980100 1341000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
   · exact Prod.ext (rf_u5 171 44087 315742 315742 44087 171 0 40 3 426979695 284698126 75928500 10124600 675000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
   · exact Prod.ext (rf_u5 280 51504 329809 300849 37459 99 0 20 6 882811398 584734499 154914675 20520100 1359000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
   · exact Prod.ext (rf_u5 438 59741 342896 285286 31586 53 0 40 3 456218985 300190273 79006560 10396400 684000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
   · exact Prod.ext (rf_u5 660 68821 354851 269221 26421 26 0 20 6 942854652 616338491 161152605 21067300 1377000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
   · exact Prod.ext (rf_u5 963 78759 365534 252814 21919 11 0 40 3 487038543 316306222 82166700 10671800 693000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
   · exact Prod.ext (rf_u5 1368 89557 374817 236227 18027 4 0 20 6 1006121232 649206557 167555775 21621700 1395000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
   · exact Prod.ext (rf_u5 1898 101209 382584 219614 14694 1 0 40 3 519501573 333062497 85410000 10950800 702000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
   · exact Prod.ext (rf_u5 2581 113691 388741 203121 11866 0 0 20 6 1072739208 683371961 174126345 22183300 1413000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
   · exact Prod.ext (rf_u5 3446 126976 393196 186896 9486 0 0 40 3 553672944 350475838 88737540 11233400 711000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
   · exact Prod.ext (rf_u5 4529 141009 395899 171059 7504 0 0 20 6 1142839992 718868399 180866475 22752100 1431000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
   · rfl

private def tabTail1x3N(n i:ℕ):ℕ:=
 match Nat.ble 7 n with
 | true=>
  let q:=Nat.sub n 7
  match i with
  | 0=>Nat.div (Nat.add 542687292 (Nat.mul (Nat.add 396197171 (Nat.mul (Nat.add 115694445 (Nat.mul (Nat.add 16891300 (Nat.mul (Nat.add 1233000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
  | 1=>Nat.div (Nat.add 281394246 (Nat.mul (Nat.add 203946958 (Nat.mul (Nat.add 59123340 (Nat.mul (Nat.add 8569400 (Nat.mul (Nat.add 621000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
  | 2=>Nat.div (Nat.add 583480968 (Nat.mul (Nat.add 419847749 (Nat.mul (Nat.add 120836175 (Nat.mul (Nat.add 17388100 (Nat.mul (Nat.add 1251000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
  | 3=>Nat.div (Nat.add 302388807 (Nat.mul (Nat.add 216031201 (Nat.mul (Nat.add 61731600 (Nat.mul (Nat.add 8819600 (Nat.mul (Nat.add 630000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
  | 4=>Nat.div (Nat.add 626691618 (Nat.mul (Nat.add 444541649 (Nat.mul (Nat.add 126128025 (Nat.mul (Nat.add 17892100 (Nat.mul (Nat.add 1269000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
  | 5=>Nat.div (Nat.add 324618126 (Nat.mul (Nat.add 228644638 (Nat.mul (Nat.add 64415460 (Nat.mul (Nat.add 9073400 (Nat.mul (Nat.add 639000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
  | 6=>Nat.div (Nat.add 672425082 (Nat.mul (Nat.add 470309111 (Nat.mul (Nat.add 131572155 (Nat.mul (Nat.add 18403300 (Nat.mul (Nat.add 1287000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
  | 7=>Nat.div (Nat.add 348135882 (Nat.mul (Nat.add 241802497 (Nat.mul (Nat.add 67176000 (Nat.mul (Nat.add 9330800 (Nat.mul (Nat.add 648000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
  | 8=>Nat.div (Nat.add 720790248 (Nat.mul (Nat.add 497180807 (Nat.mul (Nat.add 137170725 (Nat.mul (Nat.add 18921700 (Nat.mul (Nat.add 1305000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
  | 9=>Nat.div (Nat.add 372997287 (Nat.mul (Nat.add 255520222 (Nat.mul (Nat.add 70014300 (Nat.mul (Nat.add 9591800 (Nat.mul (Nat.add 657000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
  | 10=>Nat.div (Nat.add 771899088 (Nat.mul (Nat.add 525187841 (Nat.mul (Nat.add 142925895 (Nat.mul (Nat.add 19447300 (Nat.mul (Nat.add 1323000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
  | 11=>Nat.div (Nat.add 399259110 (Nat.mul (Nat.add 269813473 (Nat.mul (Nat.add 72931440 (Nat.mul (Nat.add 9856400 (Nat.mul (Nat.add 666000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
  | 12=>Nat.div (Nat.add 825866712 (Nat.mul (Nat.add 554361749 (Nat.mul (Nat.add 148839825 (Nat.mul (Nat.add 19980100 (Nat.mul (Nat.add 1341000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
  | 13=>Nat.div (Nat.add 426979695 (Nat.mul (Nat.add 284698126 (Nat.mul (Nat.add 75928500 (Nat.mul (Nat.add 10124600 (Nat.mul (Nat.add 675000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
  | 14=>Nat.div (Nat.add 882811398 (Nat.mul (Nat.add 584734499 (Nat.mul (Nat.add 154914675 (Nat.mul (Nat.add 20520100 (Nat.mul (Nat.add 1359000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
  | 15=>Nat.div (Nat.add 456218985 (Nat.mul (Nat.add 300190273 (Nat.mul (Nat.add 79006560 (Nat.mul (Nat.add 10396400 (Nat.mul (Nat.add 684000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
  | 16=>Nat.div (Nat.add 942854652 (Nat.mul (Nat.add 616338491 (Nat.mul (Nat.add 161152605 (Nat.mul (Nat.add 21067300 (Nat.mul (Nat.add 1377000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
  | 17=>Nat.div (Nat.add 487038543 (Nat.mul (Nat.add 316306222 (Nat.mul (Nat.add 82166700 (Nat.mul (Nat.add 10671800 (Nat.mul (Nat.add 693000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
  | 18=>Nat.div (Nat.add 1006121232 (Nat.mul (Nat.add 649206557 (Nat.mul (Nat.add 167555775 (Nat.mul (Nat.add 21621700 (Nat.mul (Nat.add 1395000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
  | 19=>Nat.div (Nat.add 519501573 (Nat.mul (Nat.add 333062497 (Nat.mul (Nat.add 85410000 (Nat.mul (Nat.add 10950800 (Nat.mul (Nat.add 702000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
  | _=>0
 | false=>
  match i with
  | 0=>match n with | 0=>0 | 1=>2581 | 2=>129177 | 3=>1125088 | 4=>5067614 | 5=>16086055 | 6=>41081711 | _=>0
  | 1=>match n with | 0=>0 | 1=>3446 | 2=>147652 | 3=>1227418 | 4=>5405544 | 5=>16932830 | 6=>42868076 | _=>0
  | 2=>match n with | 0=>0 | 1=>4529 | 2=>168183 | 3=>1337062 | 4=>5761266 | 5=>17814895 | 6=>44716049 | _=>0
  | 3=>match n with | 0=>0 | 1=>5867 | 2=>190934 | 3=>1454401 | 4=>6135468 | 5=>18733335 | 6=>46627202 | _=>0
  | 4=>match n with | 0=>0 | 1=>7504 | 2=>216083 | 3=>1579837 | 4=>6528866 | 5=>19689270 | 6=>48603149 | _=>0
  | 5=>match n with | 0=>0 | 1=>9486 | 2=>243812 | 3=>1713778 | 4=>6942184 | 5=>20683830 | 6=>50645516 | _=>0
  | 6=>match n with | 0=>0 | 1=>11866 | 2=>274317 | 3=>1856653 | 4=>7376174 | 5=>21718180 | 6=>52755971 | _=>0
  | 7=>match n with | 0=>1 | 1=>14700 | 2=>307799 | 3=>2008898 | 4=>7831597 | 5=>22793496 | 6=>54936195 | _=>0
  | 8=>match n with | 0=>4 | 1=>18051 | 2=>344473 | 3=>2170970 | 4=>8309242 | 5=>23910989 | 6=>57187911 | _=>0
  | 9=>match n with | 0=>11 | 1=>21985 | 2=>384559 | 3=>2343333 | 4=>8809907 | 5=>25071881 | 6=>59512855 | _=>0
  | 10=>match n with | 0=>26 | 1=>26577 | 2=>428293 | 3=>2526474 | 4=>9334420 | 5=>26277431 | 6=>61912807 | _=>0
  | 11=>match n with | 0=>53 | 1=>31904 | 2=>475915 | 3=>2720886 | 4=>9883617 | 5=>27528908 | 6=>64389559 | _=>0
  | 12=>match n with | 0=>99 | 1=>38053 | 2=>527682 | 3=>2927086 | 4=>10458365 | 5=>28827619 | 6=>66944948 | _=>0
  | 13=>match n with | 0=>171 | 1=>45113 | 2=>583855 | 3=>3145597 | 4=>11059539 | 5=>30174881 | 6=>69580823 | _=>0
  | 14=>match n with | 0=>280 | 1=>53184 | 2=>644713 | 3=>3376967 | 4=>11688046 | 5=>31572050 | 6=>72299079 | _=>0
  | 15=>match n with | 0=>438 | 1=>62369 | 2=>710540 | 3=>3621751 | 4=>12344802 | 5=>33020493 | 6=>75101624 | _=>0
  | 16=>match n with | 0=>660 | 1=>72781 | 2=>781637 | 3=>3880528 | 4=>13030754 | 5=>34521615 | 6=>77990411 | _=>0
  | 17=>match n with | 0=>963 | 1=>84537 | 2=>858311 | 3=>4153885 | 4=>13746859 | 5=>36076833 | 6=>80967407 | _=>0
  | 18=>match n with | 0=>1368 | 1=>97765 | 2=>940887 | 3=>4442434 | 4=>14494106 | 5=>37687603 | 6=>84034625 | _=>0
  | 19=>match n with | 0=>1898 | 1=>112597 | 2=>1029696 | 3=>4746795 | 4=>15273494 | 5=>39355393 | 6=>87194092 | _=>0
  | _=>0

private theorem tabTail1x3N_eq(n i:ℕ):(0,tabTail1x3N n i)=toneAt 5 n [[(0,0),(0,2581),(0,113691),(0,388741),(0,203121),(0,11866)],[(0,0),(0,3446),(0,126976),(0,393196),(0,186896),(0,9486)],[(0,0),(0,4529),(0,141009),(0,395899),(0,171059),(0,7504)],[(0,0),(0,5867),(0,155732),(0,396802),(0,155732),(0,5867)],[(0,0),(0,7504),(0,171059),(0,395899),(0,141009),(0,4529)],[(0,0),(0,9486),(0,186896),(0,393196),(0,126976),(0,3446)],[(0,0),(0,11866),(0,203121),(0,388741),(0,113691),(0,2581)],[(0,1),(0,14694),(0,219614),(0,382584),(0,101209),(0,1898)],[(0,4),(0,18027),(0,236227),(0,374817),(0,89557),(0,1368)],[(0,11),(0,21919),(0,252814),(0,365534),(0,78759),(0,963)],[(0,26),(0,26421),(0,269221),(0,354851),(0,68821),(0,660)],[(0,53),(0,31586),(0,285286),(0,342896),(0,59741),(0,438)],[(0,99),(0,37459),(0,300849),(0,329809),(0,51504),(0,280)],[(0,171),(0,44087),(0,315742),(0,315742),(0,44087),(0,171)],[(0,280),(0,51504),(0,329809),(0,300849),(0,37459),(0,99)],[(0,438),(0,59741),(0,342896),(0,285286),(0,31586),(0,53)],[(0,660),(0,68821),(0,354851),(0,269221),(0,26421),(0,26)],[(0,963),(0,78759),(0,365534),(0,252814),(0,21919),(0,11)],[(0,1368),(0,89557),(0,374817),(0,236227),(0,18027),(0,4)],[(0,1898),(0,101209),(0,382584),(0,219614),(0,14694),(0,1)]] i:=by
 rcases n with _|_|_|_|_|_|_|q
 · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i<;>rfl
 · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i<;>rfl
 · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i<;>rfl
 · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i<;>rfl
 · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i<;>rfl
 · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i<;>rfl
 · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i<;>rfl
 · dsimp only[tabTail1x3N]
   rw[rf_ble_B,rf_sub_B];dsimp only
   rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i
   · exact Prod.ext rfl (rf_u5 0 2581 113691 388741 203121 11866 0 20 6 542687292 396197171 115694445 16891300 1233000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
   · exact Prod.ext rfl (rf_u5 0 3446 126976 393196 186896 9486 0 40 3 281394246 203946958 59123340 8569400 621000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
   · exact Prod.ext rfl (rf_u5 0 4529 141009 395899 171059 7504 0 20 6 583480968 419847749 120836175 17388100 1251000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
   · exact Prod.ext rfl (rf_u5 0 5867 155732 396802 155732 5867 0 40 3 302388807 216031201 61731600 8819600 630000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
   · exact Prod.ext rfl (rf_u5 0 7504 171059 395899 141009 4529 0 20 6 626691618 444541649 126128025 17892100 1269000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
   · exact Prod.ext rfl (rf_u5 0 9486 186896 393196 126976 3446 0 40 3 324618126 228644638 64415460 9073400 639000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
   · exact Prod.ext rfl (rf_u5 0 11866 203121 388741 113691 2581 0 20 6 672425082 470309111 131572155 18403300 1287000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
   · exact Prod.ext rfl (rf_u5 1 14694 219614 382584 101209 1898 0 40 3 348135882 241802497 67176000 9330800 648000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
   · exact Prod.ext rfl (rf_u5 4 18027 236227 374817 89557 1368 0 20 6 720790248 497180807 137170725 18921700 1305000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
   · exact Prod.ext rfl (rf_u5 11 21919 252814 365534 78759 963 0 40 3 372997287 255520222 70014300 9591800 657000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
   · exact Prod.ext rfl (rf_u5 26 26421 269221 354851 68821 660 0 20 6 771899088 525187841 142925895 19447300 1323000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
   · exact Prod.ext rfl (rf_u5 53 31586 285286 342896 59741 438 0 40 3 399259110 269813473 72931440 9856400 666000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
   · exact Prod.ext rfl (rf_u5 99 37459 300849 329809 51504 280 0 20 6 825866712 554361749 148839825 19980100 1341000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
   · exact Prod.ext rfl (rf_u5 171 44087 315742 315742 44087 171 0 40 3 426979695 284698126 75928500 10124600 675000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
   · exact Prod.ext rfl (rf_u5 280 51504 329809 300849 37459 99 0 20 6 882811398 584734499 154914675 20520100 1359000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
   · exact Prod.ext rfl (rf_u5 438 59741 342896 285286 31586 53 0 40 3 456218985 300190273 79006560 10396400 684000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
   · exact Prod.ext rfl (rf_u5 660 68821 354851 269221 26421 26 0 20 6 942854652 616338491 161152605 21067300 1377000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
   · exact Prod.ext rfl (rf_u5 963 78759 365534 252814 21919 11 0 40 3 487038543 316306222 82166700 10671800 693000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
   · exact Prod.ext rfl (rf_u5 1368 89557 374817 236227 18027 4 0 20 6 1006121232 649206557 167555775 21621700 1395000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
   · exact Prod.ext rfl (rf_u5 1898 101209 382584 219614 14694 1 0 40 3 519501573 333062497 85410000 10950800 702000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
   · rfl

private def tabTail1x4N(n i:ℕ):ℕ:=
 match Nat.ble 7 n with
 | true=>
  let q:=Nat.sub n 7
  match i with
  | 0=>Nat.div (Nat.add 25462452 (Nat.mul (Nat.add 19235769 (Nat.mul (Nat.add 5811275 (Nat.mul (Nat.add 877600 (Nat.mul (Nat.add 66250 (Nat.mul (2000) q)) q)) q)) q)) q)) 6
  | 1=>Nat.div (Nat.add 13722513 (Nat.mul (Nat.add 10212309 (Nat.mul (Nat.add 3039275 (Nat.mul (Nat.add 452150 (Nat.mul (Nat.add 33625 (Nat.mul (1000) q)) q)) q)) q)) q)) 3
  | 2=>Nat.div (Nat.add 29549184 (Nat.mul (Nat.add 21667727 (Nat.mul (Nat.add 6353895 (Nat.mul (Nat.add 931400 (Nat.mul (Nat.add 68250 (Nat.mul (2000) q)) q)) q)) q)) q)) 6
  | 3=>Nat.div (Nat.add 15890217 (Nat.mul (Nat.add 11483361 (Nat.mul (Nat.add 3318715 (Nat.mul (Nat.add 479450 (Nat.mul (Nat.add 34625 (Nat.mul (1000) q)) q)) q)) q)) q)) 3
  | 4=>Nat.div (Nat.add 34144446 (Nat.mul (Nat.add 24323253 (Nat.mul (Nat.add 6929275 (Nat.mul (Nat.add 986800 (Nat.mul (Nat.add 70250 (Nat.mul (2000) q)) q)) q)) q)) q)) 6
  | 5=>Nat.div (Nat.add 18323529 (Nat.mul (Nat.add 12869497 (Nat.mul (Nat.add 3614775 (Nat.mul (Nat.add 507550 (Nat.mul (Nat.add 35625 (Nat.mul (1000) q)) q)) q)) q)) q)) 3
  | 6=>Nat.div (Nat.add 39294276 (Nat.mul (Nat.add 27215643 (Nat.mul (Nat.add 7538375 (Nat.mul (Nat.add 1043800 (Nat.mul (Nat.add 72250 (Nat.mul (2000) q)) q)) q)) q)) q)) 6
  | 7=>Nat.div (Nat.add 21046137 (Nat.mul (Nat.add 14377461 (Nat.mul (Nat.add 3927935 (Nat.mul (Nat.add 536450 (Nat.mul (Nat.add 36625 (Nat.mul (1000) q)) q)) q)) q)) q)) 3
  | 8=>Nat.div (Nat.add 45047406 (Nat.mul (Nat.add 30358577 (Nat.mul (Nat.add 8182155 (Nat.mul (Nat.add 1102400 (Nat.mul (Nat.add 74250 (Nat.mul (2000) q)) q)) q)) q)) q)) 6
  | 9=>Nat.div (Nat.add 24083097 (Nat.mul (Nat.add 16014189 (Nat.mul (Nat.add 4258675 (Nat.mul (Nat.add 566150 (Nat.mul (Nat.add 37625 (Nat.mul (1000) q)) q)) q)) q)) q)) 3
  | _=>0
 | false=>
  match i with
  | 0=>match n with | 0=>0 | 1=>23 | 2=>3622 | 3=>40896 | 4=>206945 | 5=>701869 | 6=>1870768 | _=>0
  | 1=>match n with | 0=>0 | 1=>53 | 2=>4906 | 3=>49359 | 4=>237212 | 5=>781265 | 6=>2043318 | _=>0
  | 2=>match n with | 0=>0 | 1=>107 | 2=>6529 | 3=>59166 | 4=>270918 | 5=>867685 | 6=>2228367 | _=>0
  | 3=>match n with | 0=>0 | 1=>197 | 2=>8554 | 3=>70471 | 4=>308348 | 5=>961585 | 6=>2426582 | _=>0
  | 4=>match n with | 0=>0 | 1=>338 | 2=>11051 | 3=>83439 | 4=>349802 | 5=>1063440 | 6=>2638653 | _=>0
  | 5=>match n with | 0=>0 | 1=>549 | 2=>14098 | 3=>98247 | 4=>395596 | 5=>1173745 | 6=>2865294 | _=>0
  | 6=>match n with | 0=>0 | 1=>853 | 2=>17781 | 3=>115084 | 4=>446062 | 5=>1293015 | 6=>3107243 | _=>0
  | 7=>match n with | 0=>0 | 1=>1277 | 2=>22194 | 3=>134151 | 4=>501548 | 5=>1421785 | 6=>3365262 | _=>0
  | 8=>match n with | 0=>2 | 1=>1854 | 2=>27441 | 3=>155663 | 4=>562420 | 5=>1560612 | 6=>3640139 | _=>0
  | 9=>match n with | 0=>8 | 1=>2621 | 2=>33634 | 3=>179847 | 4=>629060 | 5=>1710073 | 6=>3932686 | _=>0
  | _=>0

private theorem tabTail1x4N_eq(n i:ℕ):(tabTail1x4N n i,0)=toneAt 5 n [[(0,0),(23,0),(3484,0),(19509,0),(15439,0),(1544,0),(1,0)],[(0,0),(53,0),(4588,0),(20718,0),(13588,0),(1053,0)],[(0,0),(107,0),(5887,0),(21597,0),(11717,0),(692,0)],[(0,0),(197,0),(7372,0),(22102,0),(9892,0),(437,0)],[(0,0),(338,0),(9023,0),(22203,0),(8173,0),(263,0)],[(0,0),(549,0),(10804,0),(21894,0),(6604,0),(149,0)],[(0,0),(853,0),(12663,0),(21193,0),(5213,0),(78,0)],[(0,0),(1277,0),(14532,0),(20142,0),(4012,0),(37,0)],[(2,0),(1842,0),(16347,0),(18787,0),(3007,0),(15,0)],[(8,0),(2573,0),(18028,0),(17198,0),(2188,0),(5,0)]] i:=by
 rcases n with _|_|_|_|_|_|_|q
 · rcases i with _|_|_|_|_|_|_|_|_|_|i<;>rfl
 · rcases i with _|_|_|_|_|_|_|_|_|_|i<;>rfl
 · rcases i with _|_|_|_|_|_|_|_|_|_|i<;>rfl
 · rcases i with _|_|_|_|_|_|_|_|_|_|i<;>rfl
 · rcases i with _|_|_|_|_|_|_|_|_|_|i<;>rfl
 · rcases i with _|_|_|_|_|_|_|_|_|_|i<;>rfl
 · rcases i with _|_|_|_|_|_|_|_|_|_|i<;>rfl
 · dsimp only[tabTail1x4N]
   rw[rf_ble_B,rf_sub_B];dsimp only
   rcases i with _|_|_|_|_|_|_|_|_|_|i
   · exact Prod.ext (rf_u5 0 23 3484 19509 15439 1544 1 20 6 25462452 19235769 5811275 877600 66250 2000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
   · exact Prod.ext (rf_u5 0 53 4588 20718 13588 1053 0 40 3 13722513 10212309 3039275 452150 33625 1000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
   · exact Prod.ext (rf_u5 0 107 5887 21597 11717 692 0 20 6 29549184 21667727 6353895 931400 68250 2000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
   · exact Prod.ext (rf_u5 0 197 7372 22102 9892 437 0 40 3 15890217 11483361 3318715 479450 34625 1000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
   · exact Prod.ext (rf_u5 0 338 9023 22203 8173 263 0 20 6 34144446 24323253 6929275 986800 70250 2000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
   · exact Prod.ext (rf_u5 0 549 10804 21894 6604 149 0 40 3 18323529 12869497 3614775 507550 35625 1000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
   · exact Prod.ext (rf_u5 0 853 12663 21193 5213 78 0 20 6 39294276 27215643 7538375 1043800 72250 2000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
   · exact Prod.ext (rf_u5 0 1277 14532 20142 4012 37 0 40 3 21046137 14377461 3927935 536450 36625 1000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
   · exact Prod.ext (rf_u5 2 1842 16347 18787 3007 15 0 20 6 45047406 30358577 8182155 1102400 74250 2000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
   · exact Prod.ext (rf_u5 8 2573 18028 17198 2188 5 0 40 3 24083097 16014189 4258675 566150 37625 1000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
   · rfl

private def tabTail1x5N(n i:ℕ):ℕ:=
 match Nat.ble 7 n with
 | true=>
  let q:=Nat.sub n 7
  match i with
  | 0=>Nat.div (Nat.add 77220 (Nat.mul (Nat.add 71394 (Nat.mul (Nat.add 26290 (Nat.mul (Nat.add 4820 (Nat.mul (Nat.add 440 (Nat.mul (16) q)) q)) q)) q)) q)) 15
  | 1=>Nat.div (Nat.add 193590 (Nat.mul (Nat.add 170943 (Nat.mul (Nat.add 60145 (Nat.mul (Nat.add 10540 (Nat.mul (Nat.add 920 (Nat.mul (32) q)) q)) q)) q)) q)) 30
  | 2=>Nat.div (Nat.add 120120 (Nat.mul (Nat.add 101524 (Nat.mul (Nat.add 34200 (Nat.mul (Nat.add 5740 (Nat.mul (Nat.add 480 (Nat.mul (16) q)) q)) q)) q)) q)) 15
  | 3=>Nat.div (Nat.add 295470 (Nat.mul (Nat.add 239463 (Nat.mul (Nat.add 77375 (Nat.mul (Nat.add 12460 (Nat.mul (Nat.add 1000 (Nat.mul (32) q)) q)) q)) q)) q)) 30
  | _=>0
 | false=>
  match i with
  | 0=>match n with | 0=>0 | 1=>0 | 2=>0 | 3=>4 | 4=>84 | 5=>504 | 6=>1848 | _=>0
  | 1=>match n with | 0=>0 | 1=>0 | 2=>0 | 3=>11 | 4=>141 | 5=>722 | 6=>2438 | _=>0
  | 2=>match n with | 0=>0 | 1=>0 | 2=>0 | 3=>24 | 4=>224 | 5=>1008 | 6=>3168 | _=>0
  | 3=>match n with | 0=>0 | 1=>0 | 2=>1 | 3=>47 | 4=>342 | 5=>1378 | 6=>4063 | _=>0
  | _=>0

private theorem tabTail1x5N_eq(n i:ℕ):(0,tabTail1x5N n i)=toneAt 5 n [[(0,0),(0,0),(0,0),(0,4),(0,60),(0,60),(0,4)],[(0,0),(0,0),(0,0),(0,11),(0,75),(0,41),(0,1)],[(0,0),(0,0),(0,0),(0,24),(0,80),(0,24)],[(0,0),(0,0),(0,1),(0,41),(0,75),(0,11)]] i:=by
 rcases n with _|_|_|_|_|_|_|q
 · rcases i with _|_|_|_|i<;>rfl
 · rcases i with _|_|_|_|i<;>rfl
 · rcases i with _|_|_|_|i<;>rfl
 · rcases i with _|_|_|_|i<;>rfl
 · rcases i with _|_|_|_|i<;>rfl
 · rcases i with _|_|_|_|i<;>rfl
 · rcases i with _|_|_|_|i<;>rfl
 · dsimp only[tabTail1x5N]
   rw[rf_ble_B,rf_sub_B];dsimp only
   rcases i with _|_|_|_|i
   · exact Prod.ext rfl (rf_u5 0 0 0 4 60 60 4 8 15 77220 71394 26290 4820 440 16 q (Nat.succ_pos 7) (Nat.succ_pos 14) rfl rfl rfl rfl rfl rfl rfl)
   · exact Prod.ext rfl (rf_u5 0 0 0 11 75 41 1 4 30 193590 170943 60145 10540 920 32 q (Nat.succ_pos 3) (Nat.succ_pos 29) rfl rfl rfl rfl rfl rfl rfl)
   · exact Prod.ext rfl (rf_u5 0 0 0 24 80 24 0 8 15 120120 101524 34200 5740 480 16 q (Nat.succ_pos 7) (Nat.succ_pos 14) rfl rfl rfl rfl rfl rfl rfl)
   · exact Prod.ext rfl (rf_u5 0 0 1 41 75 11 0 4 30 295470 239463 77375 12460 1000 32 q (Nat.succ_pos 3) (Nat.succ_pos 29) rfl rfl rfl rfl rfl rfl rfl)
   · rfl

def evalTail1(n m:ℕ):Note:=
 let p0:=tabTail1x0N (Nat.div m 4) (Nat.mod m 4)
 match Nat.ble (Nat.mul 3 n) m with
 | false=>(p0,0)
 | true=>
  let d1:=Nat.sub m (Nat.mul 3 n)
  let n1:=tabTail1x1N (Nat.div d1 10) (Nat.mod d1 10)
  match Nat.ble (Nat.mul 4 n) m with
  | false=>(p0,n1)
  | true=>
   let d2:=Nat.sub m (Nat.mul 4 n)
   let p2:=tabTail1x2N (Nat.div d2 20) (Nat.mod d2 20)
   match Nat.ble (Nat.mul 8 n) m with
   | false=>(Nat.add p0 p2,n1)
   | true=>
    let d3:=Nat.sub m (Nat.mul 8 n)
    let n3:=tabTail1x3N (Nat.div d3 20) (Nat.mod d3 20)
    match Nat.ble (Nat.mul 9 n) m with
    | false=>(Nat.add p0 p2,Nat.add n1 n3)
    | true=>
     let d4:=Nat.sub m (Nat.mul 9 n)
     let p4:=tabTail1x4N (Nat.div d4 10) (Nat.mod d4 10)
     match Nat.ble (Nat.mul 12 n) m with
     | false=>(Nat.add (Nat.add p0 p2) p4,Nat.add n1 n3)
     | true=>
      let d5:=Nat.sub m (Nat.mul 12 n)
      let n5:=tabTail1x5N (Nat.div d5 4) (Nat.mod d5 4)
      (Nat.add (Nat.add p0 p2) p4,Nat.add (Nat.add n1 n3) n5)

theorem evalTail1_eq(n m:ℕ):evalTail1 n m=applyChannels n m tailLane1:=by
 have h0:=tabTail1x0N_eq (m/4) (m%4)
 have h1:=tabTail1x1N_eq ((m-3*n)/10) ((m-3*n)%10)
 have h2:=tabTail1x2N_eq ((m-4*n)/20) ((m-4*n)%20)
 have h3:=tabTail1x3N_eq ((m-8*n)/20) ((m-8*n)%20)
 have h4:=tabTail1x4N_eq ((m-9*n)/10) ((m-9*n)%10)
 have h5:=tabTail1x5N_eq ((m-12*n)/4) ((m-12*n)%4)
 dsimp only[evalTail1,applyChannels,tailLane1,Channel.calcAt,chooseFast]
 simp only[Nat.zero_mul,Nat.sub_zero,Nat.zero_le,ite_true,rf_add_def,rf_mul_def,rf_sub_def,rf_div_def,rf_mod_def, ←h0, ←h1, ←h2, ←h3, ←h4, ←h5]
 cases hb1:Nat.ble (3*n) m
 · have hlt:¬ 3*n≤ m:=fun h=>by rw[Nat.ble_eq.mpr h] at hb1;contradiction
   simp[show ¬ 3*n≤ m by omega,show ¬ 4*n≤ m by omega,show ¬ 8*n≤ m by omega,show ¬ 9*n≤ m by omega,show ¬ 12*n≤ m by omega,blend,amplify,quiet]
 · have hle1:3*n≤ m:=Nat.ble_eq.mp hb1
   cases hb2:Nat.ble (4*n) m
   · have hlt:¬ 4*n≤ m:=fun h=>by rw[Nat.ble_eq.mpr h] at hb2;contradiction
     simp[hle1,show ¬ 4*n≤ m by omega,show ¬ 8*n≤ m by omega,show ¬ 9*n≤ m by omega,show ¬ 12*n≤ m by omega,blend,amplify,quiet]
   · have hle2:4*n≤ m:=Nat.ble_eq.mp hb2
     cases hb3:Nat.ble (8*n) m
     · have hlt:¬ 8*n≤ m:=fun h=>by rw[Nat.ble_eq.mpr h] at hb3;contradiction
       simp[hle1,hle2,show ¬ 8*n≤ m by omega,show ¬ 9*n≤ m by omega,show ¬ 12*n≤ m by omega,blend,amplify,quiet]
     · have hle3:8*n≤ m:=Nat.ble_eq.mp hb3
       cases hb4:Nat.ble (9*n) m
       · have hlt:¬ 9*n≤ m:=fun h=>by rw[Nat.ble_eq.mpr h] at hb4;contradiction
         simp[hle1,hle2,hle3,show ¬ 9*n≤ m by omega,show ¬ 12*n≤ m by omega,blend,amplify,quiet]
       · have hle4:9*n≤ m:=Nat.ble_eq.mp hb4
         cases hb5:Nat.ble (12*n) m
         · have hlt:¬ 12*n≤ m:=fun h=>by rw[Nat.ble_eq.mpr h] at hb5;contradiction
           simp[hle1,hle2,hle3,hle4,show ¬ 12*n≤ m by omega,blend,amplify,quiet,Nat.add_assoc]
         · have hle5:12*n≤ m:=Nat.ble_eq.mp hb5
           simp[hle1,hle2,hle3,hle4,hle5,blend,amplify,quiet,Nat.add_assoc]

private def tabTail2x0N(n i:ℕ):ℕ:=
 match Nat.ble 7 n with
 | true=>
  let q:=Nat.sub n 7
  match i with
  | 0=>Nat.div (Nat.add 876120 (Nat.mul (Nat.add 570003 (Nat.mul (Nat.add 148025 (Nat.mul (Nat.add 19180 (Nat.mul (Nat.add 1240 (Nat.mul (32) q)) q)) q)) q)) q)) 30
  | 1=>Nat.div (Nat.add 514080 (Nat.mul (Nat.add 323844 (Nat.mul (Nat.add 81440 (Nat.mul (Nat.add 10220 (Nat.mul (Nat.add 640 (Nat.mul (16) q)) q)) q)) q)) q)) 15
  | 2=>Nat.div (Nat.add 1200600 (Nat.mul (Nat.add 733043 (Nat.mul (Nat.add 178695 (Nat.mul (Nat.add 21740 (Nat.mul (Nat.add 1320 (Nat.mul (32) q)) q)) q)) q)) q)) 30
  | 3=>Nat.div (Nat.add 697680 (Nat.mul (Nat.add 413274 (Nat.mul (Nat.add 97750 (Nat.mul (Nat.add 11540 (Nat.mul (Nat.add 680 (Nat.mul (16) q)) q)) q)) q)) q)) 15
  | _=>0
 | false=>
  match i with
  | 0=>match n with | 0=>0 | 1=>11 | 2=>141 | 3=>722 | 4=>2438 | 5=>6453 | 6=>14539 | _=>0
  | 1=>match n with | 0=>0 | 1=>24 | 2=>224 | 3=>1008 | 4=>3168 | 5=>8008 | 6=>17472 | _=>0
  | 2=>match n with | 0=>1 | 1=>47 | 2=>342 | 3=>1378 | 4=>4063 | 5=>9849 | 6=>20860 | _=>0
  | 3=>match n with | 0=>4 | 1=>84 | 2=>504 | 3=>1848 | 4=>5148 | 5=>12012 | 6=>24752 | _=>0
  | _=>0

private theorem tabTail2x0N_eq(n i:ℕ):(tabTail2x0N n i,0)=toneAt 5 n [[(0,0),(11,0),(75,0),(41,0),(1,0)],[(0,0),(24,0),(80,0),(24,0)],[(1,0),(41,0),(75,0),(11,0)],[(4,0),(60,0),(60,0),(4,0)]] i:=by
 rcases n with _|_|_|_|_|_|_|q
 · rcases i with _|_|_|_|i<;>rfl
 · rcases i with _|_|_|_|i<;>rfl
 · rcases i with _|_|_|_|i<;>rfl
 · rcases i with _|_|_|_|i<;>rfl
 · rcases i with _|_|_|_|i<;>rfl
 · rcases i with _|_|_|_|i<;>rfl
 · rcases i with _|_|_|_|i<;>rfl
 · dsimp only[tabTail2x0N]
   rw[rf_ble_B,rf_sub_B];dsimp only
   rcases i with _|_|_|_|i
   · exact Prod.ext (rf_u5 0 11 75 41 1 0 0 4 30 876120 570003 148025 19180 1240 32 q (Nat.succ_pos 3) (Nat.succ_pos 29) rfl rfl rfl rfl rfl rfl rfl) rfl
   · exact Prod.ext (rf_u5 0 24 80 24 0 0 0 8 15 514080 323844 81440 10220 640 16 q (Nat.succ_pos 7) (Nat.succ_pos 14) rfl rfl rfl rfl rfl rfl rfl) rfl
   · exact Prod.ext (rf_u5 1 41 75 11 0 0 0 4 30 1200600 733043 178695 21740 1320 32 q (Nat.succ_pos 3) (Nat.succ_pos 29) rfl rfl rfl rfl rfl rfl rfl) rfl
   · exact Prod.ext (rf_u5 4 60 60 4 0 0 0 8 15 697680 413274 97750 11540 680 16 q (Nat.succ_pos 7) (Nat.succ_pos 14) rfl rfl rfl rfl rfl rfl rfl) rfl
   · rfl

private def tabTail2x1N(n i:ℕ):ℕ:=
 match Nat.ble 7 n with
 | true=>
  let q:=Nat.sub n 7
  match i with
  | 0=>Nat.div (Nat.add 34144446 (Nat.mul (Nat.add 24323253 (Nat.mul (Nat.add 6929275 (Nat.mul (Nat.add 986800 (Nat.mul (Nat.add 70250 (Nat.mul (2000) q)) q)) q)) q)) q)) 6
  | 1=>Nat.div (Nat.add 18323529 (Nat.mul (Nat.add 12869497 (Nat.mul (Nat.add 3614775 (Nat.mul (Nat.add 507550 (Nat.mul (Nat.add 35625 (Nat.mul (1000) q)) q)) q)) q)) q)) 3
  | 2=>Nat.div (Nat.add 39294276 (Nat.mul (Nat.add 27215643 (Nat.mul (Nat.add 7538375 (Nat.mul (Nat.add 1043800 (Nat.mul (Nat.add 72250 (Nat.mul (2000) q)) q)) q)) q)) q)) 6
  | 3=>Nat.div (Nat.add 21046137 (Nat.mul (Nat.add 14377461 (Nat.mul (Nat.add 3927935 (Nat.mul (Nat.add 536450 (Nat.mul (Nat.add 36625 (Nat.mul (1000) q)) q)) q)) q)) q)) 3
  | 4=>Nat.div (Nat.add 45047406 (Nat.mul (Nat.add 30358577 (Nat.mul (Nat.add 8182155 (Nat.mul (Nat.add 1102400 (Nat.mul (Nat.add 74250 (Nat.mul (2000) q)) q)) q)) q)) q)) 6
  | 5=>Nat.div (Nat.add 24083097 (Nat.mul (Nat.add 16014189 (Nat.mul (Nat.add 4258675 (Nat.mul (Nat.add 566150 (Nat.mul (Nat.add 37625 (Nat.mul (1000) q)) q)) q)) q)) q)) 3
  | 6=>Nat.div (Nat.add 51455346 (Nat.mul (Nat.add 33766119 (Nat.mul (Nat.add 8861575 (Nat.mul (Nat.add 1162600 (Nat.mul (Nat.add 76250 (Nat.mul (2000) q)) q)) q)) q)) q)) 6
  | 7=>Nat.div (Nat.add 27460872 (Nat.mul (Nat.add 17786809 (Nat.mul (Nat.add 4607475 (Nat.mul (Nat.add 596650 (Nat.mul (Nat.add 38625 (Nat.mul (1000) q)) q)) q)) q)) q)) 3
  | 8=>Nat.div (Nat.add 58572456 (Nat.mul (Nat.add 37452717 (Nat.mul (Nat.add 9577595 (Nat.mul (Nat.add 1224400 (Nat.mul (Nat.add 78250 (Nat.mul (2000) q)) q)) q)) q)) q)) 6
  | 9=>Nat.div (Nat.add 31207368 (Nat.mul (Nat.add 19702641 (Nat.mul (Nat.add 4974815 (Nat.mul (Nat.add 627950 (Nat.mul (Nat.add 39625 (Nat.mul (1000) q)) q)) q)) q)) q)) 3
  | _=>0
 | false=>
  match i with
  | 0=>match n with | 0=>0 | 1=>338 | 2=>11051 | 3=>83439 | 4=>349802 | 5=>1063440 | 6=>2638653 | _=>0
  | 1=>match n with | 0=>0 | 1=>549 | 2=>14098 | 3=>98247 | 4=>395596 | 5=>1173745 | 6=>2865294 | _=>0
  | 2=>match n with | 0=>0 | 1=>853 | 2=>17781 | 3=>115084 | 4=>446062 | 5=>1293015 | 6=>3107243 | _=>0
  | 3=>match n with | 0=>0 | 1=>1277 | 2=>22194 | 3=>134151 | 4=>501548 | 5=>1421785 | 6=>3365262 | _=>0
  | 4=>match n with | 0=>2 | 1=>1854 | 2=>27441 | 3=>155663 | 4=>562420 | 5=>1560612 | 6=>3640139 | _=>0
  | 5=>match n with | 0=>8 | 1=>2621 | 2=>33634 | 3=>179847 | 4=>629060 | 5=>1710073 | 6=>3932686 | _=>0
  | 6=>match n with | 0=>23 | 1=>3622 | 2=>40896 | 3=>206945 | 4=>701869 | 5=>1870768 | 6=>4243742 | _=>0
  | 7=>match n with | 0=>53 | 1=>4906 | 2=>49359 | 3=>237212 | 4=>781265 | 5=>2043318 | 6=>4574171 | _=>0
  | 8=>match n with | 0=>107 | 1=>6529 | 2=>59166 | 3=>270918 | 4=>867685 | 5=>2228367 | 6=>4924864 | _=>0
  | 9=>match n with | 0=>197 | 1=>8554 | 2=>70471 | 3=>308348 | 4=>961585 | 5=>2426582 | 6=>5296739 | _=>0
  | _=>0

private theorem tabTail2x1N_eq(n i:ℕ):(0,tabTail2x1N n i)=toneAt 5 n [[(0,0),(0,338),(0,9023),(0,22203),(0,8173),(0,263)],[(0,0),(0,549),(0,10804),(0,21894),(0,6604),(0,149)],[(0,0),(0,853),(0,12663),(0,21193),(0,5213),(0,78)],[(0,0),(0,1277),(0,14532),(0,20142),(0,4012),(0,37)],[(0,2),(0,1842),(0,16347),(0,18787),(0,3007),(0,15)],[(0,8),(0,2573),(0,18028),(0,17198),(0,2188),(0,5)],[(0,23),(0,3484),(0,19509),(0,15439),(0,1544),(0,1)],[(0,53),(0,4588),(0,20718),(0,13588),(0,1053)],[(0,107),(0,5887),(0,21597),(0,11717),(0,692)],[(0,197),(0,7372),(0,22102),(0,9892),(0,437)]] i:=by
 rcases n with _|_|_|_|_|_|_|q
 · rcases i with _|_|_|_|_|_|_|_|_|_|i<;>rfl
 · rcases i with _|_|_|_|_|_|_|_|_|_|i<;>rfl
 · rcases i with _|_|_|_|_|_|_|_|_|_|i<;>rfl
 · rcases i with _|_|_|_|_|_|_|_|_|_|i<;>rfl
 · rcases i with _|_|_|_|_|_|_|_|_|_|i<;>rfl
 · rcases i with _|_|_|_|_|_|_|_|_|_|i<;>rfl
 · rcases i with _|_|_|_|_|_|_|_|_|_|i<;>rfl
 · dsimp only[tabTail2x1N]
   rw[rf_ble_B,rf_sub_B];dsimp only
   rcases i with _|_|_|_|_|_|_|_|_|_|i
   · exact Prod.ext rfl (rf_u5 0 338 9023 22203 8173 263 0 20 6 34144446 24323253 6929275 986800 70250 2000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
   · exact Prod.ext rfl (rf_u5 0 549 10804 21894 6604 149 0 40 3 18323529 12869497 3614775 507550 35625 1000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
   · exact Prod.ext rfl (rf_u5 0 853 12663 21193 5213 78 0 20 6 39294276 27215643 7538375 1043800 72250 2000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
   · exact Prod.ext rfl (rf_u5 0 1277 14532 20142 4012 37 0 40 3 21046137 14377461 3927935 536450 36625 1000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
   · exact Prod.ext rfl (rf_u5 2 1842 16347 18787 3007 15 0 20 6 45047406 30358577 8182155 1102400 74250 2000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
   · exact Prod.ext rfl (rf_u5 8 2573 18028 17198 2188 5 0 40 3 24083097 16014189 4258675 566150 37625 1000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
   · exact Prod.ext rfl (rf_u5 23 3484 19509 15439 1544 1 0 20 6 51455346 33766119 8861575 1162600 76250 2000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
   · exact Prod.ext rfl (rf_u5 53 4588 20718 13588 1053 0 0 40 3 27460872 17786809 4607475 596650 38625 1000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
   · exact Prod.ext rfl (rf_u5 107 5887 21597 11717 692 0 0 20 6 58572456 37452717 9577595 1224400 78250 2000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
   · exact Prod.ext rfl (rf_u5 197 7372 22102 9892 437 0 0 40 3 31207368 19702641 4974815 627950 39625 1000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
   · rfl

private def tabTail2x2N(n i:ℕ):ℕ:=
 match Nat.ble 7 n with
 | true=>
  let q:=Nat.sub n 7
  match i with
  | 0=>Nat.div (Nat.add 295254414 (Nat.mul (Nat.add 211944602 (Nat.mul (Nat.add 60853800 (Nat.mul (Nat.add 8735800 (Nat.mul (Nat.add 627000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
  | 1=>Nat.div (Nat.add 612009762 (Nat.mul (Nat.add 436191631 (Nat.mul (Nat.add 124347195 (Nat.mul (Nat.add 17723300 (Nat.mul (Nat.add 1263000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
  | 2=>Nat.div (Nat.add 317066211 (Nat.mul (Nat.add 224379953 (Nat.mul (Nat.add 63512340 (Nat.mul (Nat.add 8988400 (Nat.mul (Nat.add 636000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
  | 3=>Nat.div (Nat.add 656890248 (Nat.mul (Nat.add 461597839 (Nat.mul (Nat.add 129740325 (Nat.mul (Nat.add 18232100 (Nat.mul (Nat.add 1281000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
  | 4=>Nat.div (Nat.add 340148382 (Nat.mul (Nat.add 237354626 (Nat.mul (Nat.add 66247200 (Nat.mul (Nat.add 9244600 (Nat.mul (Nat.add 645000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
  | 5=>Nat.div (Nat.add 704365794 (Nat.mul (Nat.add 488098009 (Nat.mul (Nat.add 135287175 (Nat.mul (Nat.add 18748100 (Nat.mul (Nat.add 1299000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
  | 6=>Nat.div (Nat.add 364555626 (Nat.mul (Nat.add 250883993 (Nat.mul (Nat.add 69059460 (Nat.mul (Nat.add 9504400 (Nat.mul (Nat.add 654000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
  | 7=>Nat.div (Nat.add 754547346 (Nat.mul (Nat.add 515723101 (Nat.mul (Nat.add 140989905 (Nat.mul (Nat.add 19271300 (Nat.mul (Nat.add 1317000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
  | 8=>Nat.div (Nat.add 390344190 (Nat.mul (Nat.add 264983642 (Nat.mul (Nat.add 71950200 (Nat.mul (Nat.add 9767800 (Nat.mul (Nat.add 663000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
  | 9=>Nat.div (Nat.add 807548958 (Nat.mul (Nat.add 544504507 (Nat.mul (Nat.add 146850675 (Nat.mul (Nat.add 19801700 (Nat.mul (Nat.add 1335000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
  | 10=>Nat.div (Nat.add 417571890 (Nat.mul (Nat.add 279669377 (Nat.mul (Nat.add 74920500 (Nat.mul (Nat.add 10034800 (Nat.mul (Nat.add 672000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
  | 11=>Nat.div (Nat.add 863487852 (Nat.mul (Nat.add 574474051 (Nat.mul (Nat.add 152871645 (Nat.mul (Nat.add 20339300 (Nat.mul (Nat.add 1353000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
  | 12=>Nat.div (Nat.add 446298135 (Nat.mul (Nat.add 294957218 (Nat.mul (Nat.add 77971440 (Nat.mul (Nat.add 10305400 (Nat.mul (Nat.add 681000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
  | 13=>Nat.div (Nat.add 922484448 (Nat.mul (Nat.add 605663989 (Nat.mul (Nat.add 159054975 (Nat.mul (Nat.add 20884100 (Nat.mul (Nat.add 1371000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
  | 14=>Nat.div (Nat.add 476583945 (Nat.mul (Nat.add 310863401 (Nat.mul (Nat.add 81104100 (Nat.mul (Nat.add 10579600 (Nat.mul (Nat.add 690000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
  | 15=>Nat.div (Nat.add 984662418 (Nat.mul (Nat.add 638107009 (Nat.mul (Nat.add 165402825 (Nat.mul (Nat.add 21436100 (Nat.mul (Nat.add 1389000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
  | 16=>Nat.div (Nat.add 508491975 (Nat.mul (Nat.add 327404378 (Nat.mul (Nat.add 84319560 (Nat.mul (Nat.add 10857400 (Nat.mul (Nat.add 699000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
  | 17=>Nat.div (Nat.add 1050148722 (Nat.mul (Nat.add 671836231 (Nat.mul (Nat.add 171917355 (Nat.mul (Nat.add 21995300 (Nat.mul (Nat.add 1407000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
  | 18=>Nat.div (Nat.add 542086536 (Nat.mul (Nat.add 344596817 (Nat.mul (Nat.add 87618900 (Nat.mul (Nat.add 11138800 (Nat.mul (Nat.add 708000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
  | 19=>Nat.div (Nat.add 1119073656 (Nat.mul (Nat.add 706885207 (Nat.mul (Nat.add 178600725 (Nat.mul (Nat.add 22561700 (Nat.mul (Nat.add 1425000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
  | _=>0
 | false=>
  match i with
  | 0=>match n with | 0=>0 | 1=>4934 | 2=>175468 | 3=>1375202 | 4=>5883736 | 5=>18116670 | 6=>45345604 | _=>0
  | 1=>match n with | 0=>0 | 1=>6366 | 2=>198997 | 3=>1495193 | 4=>6264254 | 5=>19047480 | 6=>47278171 | _=>0
  | 2=>match n with | 0=>0 | 1=>8111 | 2=>224982 | 3=>1623413 | 4=>6664204 | 5=>20016155 | 6=>49276066 | _=>0
  | 3=>match n with | 0=>0 | 1=>10219 | 2=>253613 | 3=>1760282 | 4=>7084326 | 5=>21023845 | 6=>51340939 | _=>0
  | 4=>match n with | 0=>0 | 1=>12742 | 2=>285084 | 3=>1906226 | 4=>7525368 | 5=>22071710 | 6=>53474452 | _=>0
  | 5=>match n with | 0=>1 | 1=>15740 | 2=>319604 | 3=>2061693 | 4=>7988107 | 5=>23160946 | 6=>55678310 | _=>0
  | 6=>match n with | 0=>5 | 1=>19276 | 2=>357387 | 3=>2227138 | 4=>8473329 | 5=>24292760 | 6=>57954231 | _=>0
  | 7=>match n with | 0=>14 | 1=>23420 | 2=>398661 | 3=>2403037 | 4=>8981848 | 5=>25468394 | 6=>60303975 | _=>0
  | 8=>match n with | 0=>32 | 1=>28246 | 2=>443660 | 3=>2589874 | 4=>9514488 | 5=>26689102 | 6=>62729316 | _=>0
  | 9=>match n with | 0=>64 | 1=>33836 | 2=>492633 | 3=>2788155 | 4=>10072102 | 5=>27956174 | 6=>65232071 | _=>0
  | 10=>match n with | 0=>117 | 1=>40276 | 2=>545835 | 3=>2998394 | 4=>10655553 | 5=>29270912 | 6=>67814071 | _=>0
  | 11=>match n with | 0=>200 | 1=>47661 | 2=>603537 | 3=>3221128 | 4=>11265734 | 5=>30634655 | 6=>70477191 | _=>0
  | 12=>match n with | 0=>323 | 1=>56089 | 2=>666015 | 3=>3456901 | 4=>11903547 | 5=>32048753 | 6=>73223319 | _=>0
  | 13=>match n with | 0=>500 | 1=>65669 | 2=>733563 | 3=>3706282 | 4=>12569926 | 5=>33514595 | 6=>76054389 | _=>0
  | 14=>match n with | 0=>746 | 1=>76513 | 2=>806480 | 3=>3969847 | 4=>13265814 | 5=>35033581 | 6=>78972348 | _=>0
  | 15=>match n with | 0=>1080 | 1=>88744 | 2=>885083 | 3=>4248197 | 4=>13992186 | 5=>36607150 | 6=>81979189 | _=>0
  | 16=>match n with | 0=>1523 | 1=>102489 | 2=>969695 | 3=>4541941 | 4=>14750027 | 5=>38236753 | 6=>85076919 | _=>0
  | 17=>match n with | 0=>2100 | 1=>117886 | 2=>1060657 | 3=>4851713 | 4=>15540354 | 5=>39923880 | 6=>88267591 | _=>0
  | 18=>match n with | 0=>2839 | 1=>135078 | 2=>1158317 | 3=>5178156 | 4=>16364195 | 5=>41670034 | 6=>91553273 | _=>0
  | 19=>match n with | 0=>3772 | 1=>154219 | 2=>1263041 | 3=>5521938 | 4=>17222610 | 5=>43476757 | 6=>94936079 | _=>0
  | _=>0

private theorem tabTail2x2N_eq(n i:ℕ):(tabTail2x2N n i,0)=toneAt 5 n [[(0,0),(4934,0),(145864,0),(396404,0),(165864,0),(6934,0)],[(0,0),(6366,0),(160801,0),(396701,0),(150731,0),(5401,0)],[(0,0),(8111,0),(176316,0),(395186,0),(136236,0),(4151,0)],[(0,0),(10219,0),(192299,0),(391889,0),(122449,0),(3144,0)],[(0,0),(12742,0),(208632,0),(386852,0),(109432,0),(2342,0)],[(1,0),(15734,0),(225179,0),(380149,0),(97224,0),(1713,0)],[(5,0),(19246,0),(241806,0),(371856,0),(85861,0),(1226,0)],[(14,0),(23336,0),(258351,0),(362091,0),(75351,0),(857,0)],[(32,0),(28054,0),(274664,0),(350964,0),(65704,0),(582,0)],[(64,0),(33452,0),(290577,0),(338617,0),(56907,0),(383,0)],[(117,0),(39574,0),(305934,0),(325184,0),(48949,0),(242,0)],[(200,0),(46461,0),(320571,0),(310821,0),(41801,0),(146,0)],[(323,0),(54151,0),(334326,0),(295686,0),(35431,0),(83,0)],[(500,0),(62669,0),(347049,0),(279939,0),(29799,0),(44,0)],[(746,0),(72037,0),(358592,0),(263742,0),(24862,0),(21,0)],[(1080,0),(82264,0),(368819,0),(247259,0),(20569,0),(9,0)],[(1523,0),(93351,0),(377606,0),(230646,0),(16871,0),(3,0)],[(2100,0),(105286,0),(384841,0),(214061,0),(13711,0),(1,0)],[(2839,0),(118044,0),(390434,0),(197644,0),(11039,0)],[(3772,0),(131587,0),(394307,0),(181537,0),(8797,0)]] i:=by
 rcases n with _|_|_|_|_|_|_|q
 · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i<;>rfl
 · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i<;>rfl
 · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i<;>rfl
 · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i<;>rfl
 · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i<;>rfl
 · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i<;>rfl
 · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i<;>rfl
 · dsimp only[tabTail2x2N]
   rw[rf_ble_B,rf_sub_B];dsimp only
   rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i
   · exact Prod.ext (rf_u5 0 4934 145864 396404 165864 6934 0 40 3 295254414 211944602 60853800 8735800 627000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
   · exact Prod.ext (rf_u5 0 6366 160801 396701 150731 5401 0 20 6 612009762 436191631 124347195 17723300 1263000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
   · exact Prod.ext (rf_u5 0 8111 176316 395186 136236 4151 0 40 3 317066211 224379953 63512340 8988400 636000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
   · exact Prod.ext (rf_u5 0 10219 192299 391889 122449 3144 0 20 6 656890248 461597839 129740325 18232100 1281000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
   · exact Prod.ext (rf_u5 0 12742 208632 386852 109432 2342 0 40 3 340148382 237354626 66247200 9244600 645000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
   · exact Prod.ext (rf_u5 1 15734 225179 380149 97224 1713 0 20 6 704365794 488098009 135287175 18748100 1299000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
   · exact Prod.ext (rf_u5 5 19246 241806 371856 85861 1226 0 40 3 364555626 250883993 69059460 9504400 654000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
   · exact Prod.ext (rf_u5 14 23336 258351 362091 75351 857 0 20 6 754547346 515723101 140989905 19271300 1317000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
   · exact Prod.ext (rf_u5 32 28054 274664 350964 65704 582 0 40 3 390344190 264983642 71950200 9767800 663000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
   · exact Prod.ext (rf_u5 64 33452 290577 338617 56907 383 0 20 6 807548958 544504507 146850675 19801700 1335000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
   · exact Prod.ext (rf_u5 117 39574 305934 325184 48949 242 0 40 3 417571890 279669377 74920500 10034800 672000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
   · exact Prod.ext (rf_u5 200 46461 320571 310821 41801 146 0 20 6 863487852 574474051 152871645 20339300 1353000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
   · exact Prod.ext (rf_u5 323 54151 334326 295686 35431 83 0 40 3 446298135 294957218 77971440 10305400 681000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
   · exact Prod.ext (rf_u5 500 62669 347049 279939 29799 44 0 20 6 922484448 605663989 159054975 20884100 1371000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
   · exact Prod.ext (rf_u5 746 72037 358592 263742 24862 21 0 40 3 476583945 310863401 81104100 10579600 690000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
   · exact Prod.ext (rf_u5 1080 82264 368819 247259 20569 9 0 20 6 984662418 638107009 165402825 21436100 1389000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
   · exact Prod.ext (rf_u5 1523 93351 377606 230646 16871 3 0 40 3 508491975 327404378 84319560 10857400 699000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
   · exact Prod.ext (rf_u5 2100 105286 384841 214061 13711 1 0 20 6 1050148722 671836231 171917355 21995300 1407000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
   · exact Prod.ext (rf_u5 2839 118044 390434 197644 11039 0 0 40 3 542086536 344596817 87618900 11138800 708000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
   · exact Prod.ext (rf_u5 3772 131587 394307 181537 8797 0 0 20 6 1119073656 706885207 178600725 22561700 1425000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
   · rfl

private def tabTail2x3N(n i:ℕ):ℕ:=
 match Nat.ble 7 n with
 | true=>
  let q:=Nat.sub n 7
  match i with
  | 0=>Nat.div (Nat.add 516786432 (Nat.mul (Nat.add 380995909 (Nat.mul (Nat.add 112349025 (Nat.mul (Nat.add 16564100 (Nat.mul (Nat.add 1221000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
  | 1=>Nat.div (Nat.add 268059582 (Nat.mul (Nat.add 196177826 (Nat.mul (Nat.add 57426000 (Nat.mul (Nat.add 8404600 (Nat.mul (Nat.add 615000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
  | 2=>Nat.div (Nat.add 556026198 (Nat.mul (Nat.add 403967539 (Nat.mul (Nat.add 117391875 (Nat.mul (Nat.add 17056100 (Nat.mul (Nat.add 1239000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
  | 3=>Nat.div (Nat.add 288260091 (Nat.mul (Nat.add 207917633 (Nat.mul (Nat.add 59984460 (Nat.mul (Nat.add 8652400 (Nat.mul (Nat.add 624000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
  | 4=>Nat.div (Nat.add 597614052 (Nat.mul (Nat.add 427962571 (Nat.mul (Nat.add 122583405 (Nat.mul (Nat.add 17555300 (Nat.mul (Nat.add 1257000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
  | 5=>Nat.div (Nat.add 309660414 (Nat.mul (Nat.add 220176602 (Nat.mul (Nat.add 62617800 (Nat.mul (Nat.add 8903800 (Nat.mul (Nat.add 633000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
  | 6=>Nat.div (Nat.add 641653824 (Nat.mul (Nat.add 453010957 (Nat.mul (Nat.add 127925775 (Nat.mul (Nat.add 18061700 (Nat.mul (Nat.add 1275000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
  | 7=>Nat.div (Nat.add 332313219 (Nat.mul (Nat.add 232969817 (Nat.mul (Nat.add 65327100 (Nat.mul (Nat.add 9158800 (Nat.mul (Nat.add 642000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
  | 8=>Nat.div (Nat.add 688252368 (Nat.mul (Nat.add 479143081 (Nat.mul (Nat.add 133421145 (Nat.mul (Nat.add 18575300 (Nat.mul (Nat.add 1293000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
  | 9=>Nat.div (Nat.add 356272695 (Nat.mul (Nat.add 246312578 (Nat.mul (Nat.add 68113440 (Nat.mul (Nat.add 9417400 (Nat.mul (Nat.add 651000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
  | 10=>Nat.div (Nat.add 737519592 (Nat.mul (Nat.add 506389759 (Nat.mul (Nat.add 139071675 (Nat.mul (Nat.add 19096100 (Nat.mul (Nat.add 1311000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
  | 11=>Nat.div (Nat.add 381594570 (Nat.mul (Nat.add 260220401 (Nat.mul (Nat.add 70977900 (Nat.mul (Nat.add 9679600 (Nat.mul (Nat.add 660000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
  | 12=>Nat.div (Nat.add 789568512 (Nat.mul (Nat.add 534782239 (Nat.mul (Nat.add 144879525 (Nat.mul (Nat.add 19624100 (Nat.mul (Nat.add 1329000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
  | 13=>Nat.div (Nat.add 408336135 (Nat.mul (Nat.add 274709018 (Nat.mul (Nat.add 73921560 (Nat.mul (Nat.add 9945400 (Nat.mul (Nat.add 669000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
  | 14=>Nat.div (Nat.add 844515288 (Nat.mul (Nat.add 564352201 (Nat.mul (Nat.add 150846855 (Nat.mul (Nat.add 20159300 (Nat.mul (Nat.add 1347000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
  | 15=>Nat.div (Nat.add 436556265 (Nat.mul (Nat.add 289794377 (Nat.mul (Nat.add 76945500 (Nat.mul (Nat.add 10214800 (Nat.mul (Nat.add 678000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
  | 16=>Nat.div (Nat.add 902479272 (Nat.mul (Nat.add 595131757 (Nat.mul (Nat.add 156975825 (Nat.mul (Nat.add 20701700 (Nat.mul (Nat.add 1365000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
  | 17=>Nat.div (Nat.add 466315440 (Nat.mul (Nat.add 305492642 (Nat.mul (Nat.add 80050800 (Nat.mul (Nat.add 10487800 (Nat.mul (Nat.add 687000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
  | 18=>Nat.div (Nat.add 963583044 (Nat.mul (Nat.add 627153451 (Nat.mul (Nat.add 163268595 (Nat.mul (Nat.add 21251300 (Nat.mul (Nat.add 1383000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
  | 19=>Nat.div (Nat.add 497675769 (Nat.mul (Nat.add 321820193 (Nat.mul (Nat.add 83238540 (Nat.mul (Nat.add 10764400 (Nat.mul (Nat.add 696000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
  | _=>0
 | false=>
  match i with
  | 0=>match n with | 0=>0 | 1=>1713 | 2=>107502 | 3=>999466 | 4=>4643705 | 5=>15010319 | 6=>38793408 | _=>0
  | 1=>match n with | 0=>0 | 1=>2342 | 2=>123484 | 3=>1092626 | 4=>4958968 | 5=>15811710 | 6=>40500052 | _=>0
  | 2=>match n with | 0=>0 | 1=>3144 | 2=>141313 | 3=>1192607 | 4=>5291126 | 5=>16646970 | 6=>42266239 | _=>0
  | 3=>match n with | 0=>0 | 1=>4151 | 2=>161142 | 3=>1299773 | 4=>5640844 | 5=>17517155 | 6=>44093506 | _=>0
  | 4=>match n with | 0=>0 | 1=>5401 | 2=>183137 | 3=>1414508 | 4=>6008814 | 5=>18423355 | 6=>45983431 | _=>0
  | 5=>match n with | 0=>0 | 1=>6934 | 2=>207468 | 3=>1537202 | 4=>6395736 | 5=>19366670 | 6=>47937604 | _=>0
  | 6=>match n with | 0=>0 | 1=>8797 | 2=>234319 | 3=>1668266 | 4=>6802338 | 5=>20348235 | 6=>49957657 | _=>0
  | 7=>match n with | 0=>0 | 1=>11039 | 2=>263878 | 3=>1808117 | 4=>7229356 | 5=>21369195 | 6=>52045234 | _=>0
  | 8=>match n with | 0=>1 | 1=>13717 | 2=>296348 | 3=>1957194 | 4=>7677555 | 5=>22430731 | 6=>54202022 | _=>0
  | 9=>match n with | 0=>3 | 1=>16889 | 2=>331935 | 3=>2115941 | 4=>8147707 | 5=>23534033 | 6=>56429719 | _=>0
  | 10=>match n with | 0=>9 | 1=>20623 | 2=>370862 | 3=>2284826 | 4=>8640615 | 5=>24680329 | 6=>58730068 | _=>0
  | 11=>match n with | 0=>21 | 1=>24988 | 2=>413355 | 3=>2464322 | 4=>9157089 | 5=>25870856 | 6=>61104823 | _=>0
  | 12=>match n with | 0=>44 | 1=>30063 | 2=>459657 | 3=>2654926 | 4=>9697970 | 5=>27106889 | 6=>63555783 | _=>0
  | 13=>match n with | 0=>83 | 1=>35929 | 2=>510015 | 3=>2857141 | 4=>10264107 | 5=>28389713 | 6=>66084759 | _=>0
  | 14=>match n with | 0=>146 | 1=>42677 | 2=>564693 | 3=>3071494 | 4=>10856380 | 5=>29720651 | 6=>68693607 | _=>0
  | 15=>match n with | 0=>242 | 1=>50401 | 2=>623960 | 3=>3298519 | 4=>11475678 | 5=>31101037 | 6=>71384196 | _=>0
  | 16=>match n with | 0=>383 | 1=>59205 | 2=>688102 | 3=>3538774 | 4=>12122921 | 5=>32532243 | 6=>74158440 | _=>0
  | 17=>match n with | 0=>582 | 1=>69196 | 2=>757410 | 3=>3792824 | 4=>12799038 | 5=>34015652 | 6=>77018266 | _=>0
  | 18=>match n with | 0=>857 | 1=>80493 | 2=>832194 | 3=>4061260 | 4=>13504991 | 5=>35552687 | 6=>79965648 | _=>0
  | 19=>match n with | 0=>1226 | 1=>93217 | 2=>912768 | 3=>4344679 | 4=>14241750 | 5=>37144781 | 6=>83002572 | _=>0
  | _=>0

private theorem tabTail2x3N_eq(n i:ℕ):(0,tabTail2x3N n i)=toneAt 5 n [[(0,0),(0,1713),(0,97224),(0,380149),(0,225179),(0,15734),(0,1)],[(0,0),(0,2342),(0,109432),(0,386852),(0,208632),(0,12742)],[(0,0),(0,3144),(0,122449),(0,391889),(0,192299),(0,10219)],[(0,0),(0,4151),(0,136236),(0,395186),(0,176316),(0,8111)],[(0,0),(0,5401),(0,150731),(0,396701),(0,160801),(0,6366)],[(0,0),(0,6934),(0,165864),(0,396404),(0,145864),(0,4934)],[(0,0),(0,8797),(0,181537),(0,394307),(0,131587),(0,3772)],[(0,0),(0,11039),(0,197644),(0,390434),(0,118044),(0,2839)],[(0,1),(0,13711),(0,214061),(0,384841),(0,105286),(0,2100)],[(0,3),(0,16871),(0,230646),(0,377606),(0,93351),(0,1523)],[(0,9),(0,20569),(0,247259),(0,368819),(0,82264),(0,1080)],[(0,21),(0,24862),(0,263742),(0,358592),(0,72037),(0,746)],[(0,44),(0,29799),(0,279939),(0,347049),(0,62669),(0,500)],[(0,83),(0,35431),(0,295686),(0,334326),(0,54151),(0,323)],[(0,146),(0,41801),(0,310821),(0,320571),(0,46461),(0,200)],[(0,242),(0,48949),(0,325184),(0,305934),(0,39574),(0,117)],[(0,383),(0,56907),(0,338617),(0,290577),(0,33452),(0,64)],[(0,582),(0,65704),(0,350964),(0,274664),(0,28054),(0,32)],[(0,857),(0,75351),(0,362091),(0,258351),(0,23336),(0,14)],[(0,1226),(0,85861),(0,371856),(0,241806),(0,19246),(0,5)]] i:=by
 rcases n with _|_|_|_|_|_|_|q
 · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i<;>rfl
 · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i<;>rfl
 · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i<;>rfl
 · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i<;>rfl
 · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i<;>rfl
 · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i<;>rfl
 · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i<;>rfl
 · dsimp only[tabTail2x3N]
   rw[rf_ble_B,rf_sub_B];dsimp only
   rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i
   · exact Prod.ext rfl (rf_u5 0 1713 97224 380149 225179 15734 1 20 6 516786432 380995909 112349025 16564100 1221000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
   · exact Prod.ext rfl (rf_u5 0 2342 109432 386852 208632 12742 0 40 3 268059582 196177826 57426000 8404600 615000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
   · exact Prod.ext rfl (rf_u5 0 3144 122449 391889 192299 10219 0 20 6 556026198 403967539 117391875 17056100 1239000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
   · exact Prod.ext rfl (rf_u5 0 4151 136236 395186 176316 8111 0 40 3 288260091 207917633 59984460 8652400 624000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
   · exact Prod.ext rfl (rf_u5 0 5401 150731 396701 160801 6366 0 20 6 597614052 427962571 122583405 17555300 1257000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
   · exact Prod.ext rfl (rf_u5 0 6934 165864 396404 145864 4934 0 40 3 309660414 220176602 62617800 8903800 633000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
   · exact Prod.ext rfl (rf_u5 0 8797 181537 394307 131587 3772 0 20 6 641653824 453010957 127925775 18061700 1275000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
   · exact Prod.ext rfl (rf_u5 0 11039 197644 390434 118044 2839 0 40 3 332313219 232969817 65327100 9158800 642000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
   · exact Prod.ext rfl (rf_u5 1 13711 214061 384841 105286 2100 0 20 6 688252368 479143081 133421145 18575300 1293000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
   · exact Prod.ext rfl (rf_u5 3 16871 230646 377606 93351 1523 0 40 3 356272695 246312578 68113440 9417400 651000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
   · exact Prod.ext rfl (rf_u5 9 20569 247259 368819 82264 1080 0 20 6 737519592 506389759 139071675 19096100 1311000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
   · exact Prod.ext rfl (rf_u5 21 24862 263742 358592 72037 746 0 40 3 381594570 260220401 70977900 9679600 660000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
   · exact Prod.ext rfl (rf_u5 44 29799 279939 347049 62669 500 0 20 6 789568512 534782239 144879525 19624100 1329000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
   · exact Prod.ext rfl (rf_u5 83 35431 295686 334326 54151 323 0 40 3 408336135 274709018 73921560 9945400 669000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
   · exact Prod.ext rfl (rf_u5 146 41801 310821 320571 46461 200 0 20 6 844515288 564352201 150846855 20159300 1347000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
   · exact Prod.ext rfl (rf_u5 242 48949 325184 305934 39574 117 0 40 3 436556265 289794377 76945500 10214800 678000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
   · exact Prod.ext rfl (rf_u5 383 56907 338617 290577 33452 64 0 20 6 902479272 595131757 156975825 20701700 1365000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
   · exact Prod.ext rfl (rf_u5 582 65704 350964 274664 28054 32 0 40 3 466315440 305492642 80050800 10487800 687000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
   · exact Prod.ext rfl (rf_u5 857 75351 362091 258351 23336 14 0 20 6 963583044 627153451 163268595 21251300 1383000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
   · exact Prod.ext rfl (rf_u5 1226 85861 371856 241806 19246 5 0 40 3 497675769 321820193 83238540 10764400 696000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
   · rfl

private def tabTail2x4N(n i:ℕ):ℕ:=
 match Nat.ble 7 n with
 | true=>
  let q:=Nat.sub n 7
  match i with
  | 0=>Nat.div (Nat.add 11352849 (Nat.mul (Nat.add 8775489 (Nat.mul (Nat.add 2712625 (Nat.mul (Nat.add 419150 (Nat.mul (Nat.add 32375 (Nat.mul (1000) q)) q)) q)) q)) q)) 3
  | 1=>Nat.div (Nat.add 24515892 (Nat.mul (Nat.add 18661437 (Nat.mul (Nat.add 5680645 (Nat.mul (Nat.add 864400 (Nat.mul (Nat.add 65750 (Nat.mul (2000) q)) q)) q)) q)) q)) 6
  | 2=>Nat.div (Nat.add 13219857 (Nat.mul (Nat.add 9911881 (Nat.mul (Nat.add 2971965 (Nat.mul (Nat.add 445450 (Nat.mul (Nat.add 33375 (Nat.mul (1000) q)) q)) q)) q)) q)) 3
  | 3=>Nat.div (Nat.add 28482426 (Nat.mul (Nat.add 21039543 (Nat.mul (Nat.add 6215225 (Nat.mul (Nat.add 917800 (Nat.mul (Nat.add 67750 (Nat.mul (2000) q)) q)) q)) q)) q)) 6
  | 4=>Nat.div (Nat.add 15324729 (Nat.mul (Nat.add 11155197 (Nat.mul (Nat.add 3247325 (Nat.mul (Nat.add 472550 (Nat.mul (Nat.add 34375 (Nat.mul (1000) q)) q)) q)) q)) q)) 3
  | 5=>Nat.div (Nat.add 32946396 (Nat.mul (Nat.add 23637953 (Nat.mul (Nat.add 6782325 (Nat.mul (Nat.add 972800 (Nat.mul (Nat.add 69750 (Nat.mul (2000) q)) q)) q)) q)) q)) 6
  | 6=>Nat.div (Nat.add 17689497 (Nat.mul (Nat.add 12511941 (Nat.mul (Nat.add 3539185 (Nat.mul (Nat.add 500450 (Nat.mul (Nat.add 35375 (Nat.mul (1000) q)) q)) q)) q)) q)) 3
  | 7=>Nat.div (Nat.add 37953174 (Nat.mul (Nat.add 26469867 (Nat.mul (Nat.add 7382905 (Nat.mul (Nat.add 1029400 (Nat.mul (Nat.add 71750 (Nat.mul (2000) q)) q)) q)) q)) q)) 6
  | 8=>Nat.div (Nat.add 20337513 (Nat.mul (Nat.add 13988809 (Nat.mul (Nat.add 3848025 (Nat.mul (Nat.add 529150 (Nat.mul (Nat.add 36375 (Nat.mul (1000) q)) q)) q)) q)) q)) 3
  | 9=>Nat.div (Nat.add 43550814 (Nat.mul (Nat.add 29548869 (Nat.mul (Nat.add 8017925 (Nat.mul (Nat.add 1087600 (Nat.mul (Nat.add 73750 (Nat.mul (2000) q)) q)) q)) q)) q)) 6
  | _=>0
 | false=>
  match i with
  | 0=>match n with | 0=>0 | 1=>5 | 2=>2218 | 3=>30431 | 4=>167444 | 5=>595057 | 6=>1634070 | _=>0
  | 1=>match n with | 0=>0 | 1=>15 | 2=>3097 | 3=>37144 | 4=>193056 | 5=>664733 | 6=>1789075 | _=>0
  | 2=>match n with | 0=>0 | 1=>37 | 2=>4234 | 3=>44991 | 4=>221708 | 5=>740785 | 6=>1955622 | _=>0
  | 3=>match n with | 0=>0 | 1=>78 | 2=>5681 | 3=>54109 | 4=>253662 | 5=>823640 | 6=>2134343 | _=>0
  | 4=>match n with | 0=>0 | 1=>149 | 2=>7498 | 3=>64647 | 4=>289196 | 5=>913745 | 6=>2325894 | _=>0
  | 5=>match n with | 0=>0 | 1=>263 | 2=>9751 | 3=>76764 | 4=>328602 | 5=>1011565 | 6=>2530953 | _=>0
  | 6=>match n with | 0=>0 | 1=>437 | 2=>12514 | 3=>90631 | 4=>372188 | 5=>1117585 | 6=>2750222 | _=>0
  | 7=>match n with | 0=>0 | 1=>692 | 2=>15869 | 3=>106431 | 4=>420278 | 5=>1232310 | 6=>2984427 | _=>0
  | 8=>match n with | 0=>0 | 1=>1053 | 2=>19906 | 3=>124359 | 4=>473212 | 5=>1356265 | 6=>3234318 | _=>0
  | 9=>match n with | 0=>1 | 1=>1550 | 2=>24724 | 3=>144623 | 4=>531347 | 5=>1489996 | 6=>3500670 | _=>0
  | _=>0

private theorem tabTail2x4N_eq(n i:ℕ):(tabTail2x4N n i,0)=toneAt 5 n [[(0,0),(5,0),(2188,0),(17198,0),(18028,0),(2573,0),(8,0)],[(0,0),(15,0),(3007,0),(18787,0),(16347,0),(1842,0),(2,0)],[(0,0),(37,0),(4012,0),(20142,0),(14532,0),(1277,0)],[(0,0),(78,0),(5213,0),(21193,0),(12663,0),(853,0)],[(0,0),(149,0),(6604,0),(21894,0),(10804,0),(549,0)],[(0,0),(263,0),(8173,0),(22203,0),(9023,0),(338,0)],[(0,0),(437,0),(9892,0),(22102,0),(7372,0),(197,0)],[(0,0),(692,0),(11717,0),(21597,0),(5887,0),(107,0)],[(0,0),(1053,0),(13588,0),(20718,0),(4588,0),(53,0)],[(1,0),(1544,0),(15439,0),(19509,0),(3484,0),(23,0)]] i:=by
 rcases n with _|_|_|_|_|_|_|q
 · rcases i with _|_|_|_|_|_|_|_|_|_|i<;>rfl
 · rcases i with _|_|_|_|_|_|_|_|_|_|i<;>rfl
 · rcases i with _|_|_|_|_|_|_|_|_|_|i<;>rfl
 · rcases i with _|_|_|_|_|_|_|_|_|_|i<;>rfl
 · rcases i with _|_|_|_|_|_|_|_|_|_|i<;>rfl
 · rcases i with _|_|_|_|_|_|_|_|_|_|i<;>rfl
 · rcases i with _|_|_|_|_|_|_|_|_|_|i<;>rfl
 · dsimp only[tabTail2x4N]
   rw[rf_ble_B,rf_sub_B];dsimp only
   rcases i with _|_|_|_|_|_|_|_|_|_|i
   · exact Prod.ext (rf_u5 0 5 2188 17198 18028 2573 8 40 3 11352849 8775489 2712625 419150 32375 1000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
   · exact Prod.ext (rf_u5 0 15 3007 18787 16347 1842 2 20 6 24515892 18661437 5680645 864400 65750 2000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
   · exact Prod.ext (rf_u5 0 37 4012 20142 14532 1277 0 40 3 13219857 9911881 2971965 445450 33375 1000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
   · exact Prod.ext (rf_u5 0 78 5213 21193 12663 853 0 20 6 28482426 21039543 6215225 917800 67750 2000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
   · exact Prod.ext (rf_u5 0 149 6604 21894 10804 549 0 40 3 15324729 11155197 3247325 472550 34375 1000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
   · exact Prod.ext (rf_u5 0 263 8173 22203 9023 338 0 20 6 32946396 23637953 6782325 972800 69750 2000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
   · exact Prod.ext (rf_u5 0 437 9892 22102 7372 197 0 40 3 17689497 12511941 3539185 500450 35375 1000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
   · exact Prod.ext (rf_u5 0 692 11717 21597 5887 107 0 20 6 37953174 26469867 7382905 1029400 71750 2000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
   · exact Prod.ext (rf_u5 0 1053 13588 20718 4588 53 0 40 3 20337513 13988809 3848025 529150 36375 1000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
   · exact Prod.ext (rf_u5 1 1544 15439 19509 3484 23 0 20 6 43550814 29548869 8017925 1087600 73750 2000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
   · rfl

private def tabTail2x5N(n i:ℕ):ℕ:=
 match Nat.ble 7 n with
 | true=>
  let q:=Nat.sub n 7
  match i with
  | 0=>Nat.div (Nat.add 47520 (Nat.mul (Nat.add 48504 (Nat.mul (Nat.add 19700 (Nat.mul (Nat.add 3980 (Nat.mul (Nat.add 400 (Nat.mul (16) q)) q)) q)) q)) q)) 15
  | 1=>Nat.div (Nat.add 121890 (Nat.mul (Nat.add 118253 (Nat.mul (Nat.add 45675 (Nat.mul (Nat.add 8780 (Nat.mul (Nat.add 840 (Nat.mul (32) q)) q)) q)) q)) q)) 30
  | 2=>Nat.div (Nat.add 77220 (Nat.mul (Nat.add 71394 (Nat.mul (Nat.add 26290 (Nat.mul (Nat.add 4820 (Nat.mul (Nat.add 440 (Nat.mul (16) q)) q)) q)) q)) q)) 15
  | 3=>Nat.div (Nat.add 193590 (Nat.mul (Nat.add 170943 (Nat.mul (Nat.add 60145 (Nat.mul (Nat.add 10540 (Nat.mul (Nat.add 920 (Nat.mul (32) q)) q)) q)) q)) q)) 30
  | _=>0
 | false=>
  match i with
  | 0=>match n with | 0=>0 | 1=>0 | 2=>0 | 3=>0 | 4=>24 | 5=>224 | 6=>1008 | _=>0
  | 1=>match n with | 0=>0 | 1=>0 | 2=>0 | 3=>1 | 4=>47 | 5=>342 | 6=>1378 | _=>0
  | 2=>match n with | 0=>0 | 1=>0 | 2=>0 | 3=>4 | 4=>84 | 5=>504 | 6=>1848 | _=>0
  | 3=>match n with | 0=>0 | 1=>0 | 2=>0 | 3=>11 | 4=>141 | 5=>722 | 6=>2438 | _=>0
  | _=>0

private theorem tabTail2x5N_eq(n i:ℕ):(0,tabTail2x5N n i)=toneAt 5 n [[(0,0),(0,0),(0,0),(0,0),(0,24),(0,80),(0,24)],[(0,0),(0,0),(0,0),(0,1),(0,41),(0,75),(0,11)],[(0,0),(0,0),(0,0),(0,4),(0,60),(0,60),(0,4)],[(0,0),(0,0),(0,0),(0,11),(0,75),(0,41),(0,1)]] i:=by
 rcases n with _|_|_|_|_|_|_|q
 · rcases i with _|_|_|_|i<;>rfl
 · rcases i with _|_|_|_|i<;>rfl
 · rcases i with _|_|_|_|i<;>rfl
 · rcases i with _|_|_|_|i<;>rfl
 · rcases i with _|_|_|_|i<;>rfl
 · rcases i with _|_|_|_|i<;>rfl
 · rcases i with _|_|_|_|i<;>rfl
 · dsimp only[tabTail2x5N]
   rw[rf_ble_B,rf_sub_B];dsimp only
   rcases i with _|_|_|_|i
   · exact Prod.ext rfl (rf_u5 0 0 0 0 24 80 24 8 15 47520 48504 19700 3980 400 16 q (Nat.succ_pos 7) (Nat.succ_pos 14) rfl rfl rfl rfl rfl rfl rfl)
   · exact Prod.ext rfl (rf_u5 0 0 0 1 41 75 11 4 30 121890 118253 45675 8780 840 32 q (Nat.succ_pos 3) (Nat.succ_pos 29) rfl rfl rfl rfl rfl rfl rfl)
   · exact Prod.ext rfl (rf_u5 0 0 0 4 60 60 4 8 15 77220 71394 26290 4820 440 16 q (Nat.succ_pos 7) (Nat.succ_pos 14) rfl rfl rfl rfl rfl rfl rfl)
   · exact Prod.ext rfl (rf_u5 0 0 0 11 75 41 1 4 30 193590 170943 60145 10540 920 32 q (Nat.succ_pos 3) (Nat.succ_pos 29) rfl rfl rfl rfl rfl rfl rfl)
   · rfl

def evalTail2(n m:ℕ):Note:=
 let p0:=tabTail2x0N (Nat.div m 4) (Nat.mod m 4)
 match Nat.ble (Nat.mul 3 n) m with
 | false=>(p0,0)
 | true=>
  let d1:=Nat.sub m (Nat.mul 3 n)
  let n1:=tabTail2x1N (Nat.div d1 10) (Nat.mod d1 10)
  match Nat.ble (Nat.mul 4 n) m with
  | false=>(p0,n1)
  | true=>
   let d2:=Nat.sub m (Nat.mul 4 n)
   let p2:=tabTail2x2N (Nat.div d2 20) (Nat.mod d2 20)
   match Nat.ble (Nat.mul 8 n) m with
   | false=>(Nat.add p0 p2,n1)
   | true=>
    let d3:=Nat.sub m (Nat.mul 8 n)
    let n3:=tabTail2x3N (Nat.div d3 20) (Nat.mod d3 20)
    match Nat.ble (Nat.mul 9 n) m with
    | false=>(Nat.add p0 p2,Nat.add n1 n3)
    | true=>
     let d4:=Nat.sub m (Nat.mul 9 n)
     let p4:=tabTail2x4N (Nat.div d4 10) (Nat.mod d4 10)
     match Nat.ble (Nat.mul 12 n) m with
     | false=>(Nat.add (Nat.add p0 p2) p4,Nat.add n1 n3)
     | true=>
      let d5:=Nat.sub m (Nat.mul 12 n)
      let n5:=tabTail2x5N (Nat.div d5 4) (Nat.mod d5 4)
      (Nat.add (Nat.add p0 p2) p4,Nat.add (Nat.add n1 n3) n5)

theorem evalTail2_eq(n m:ℕ):evalTail2 n m=applyChannels n m tailLane2:=by
 have h0:=tabTail2x0N_eq (m/4) (m%4)
 have h1:=tabTail2x1N_eq ((m-3*n)/10) ((m-3*n)%10)
 have h2:=tabTail2x2N_eq ((m-4*n)/20) ((m-4*n)%20)
 have h3:=tabTail2x3N_eq ((m-8*n)/20) ((m-8*n)%20)
 have h4:=tabTail2x4N_eq ((m-9*n)/10) ((m-9*n)%10)
 have h5:=tabTail2x5N_eq ((m-12*n)/4) ((m-12*n)%4)
 dsimp only[evalTail2,applyChannels,tailLane2,Channel.calcAt,chooseFast]
 simp only[Nat.zero_mul,Nat.sub_zero,Nat.zero_le,ite_true,rf_add_def,rf_mul_def,rf_sub_def,rf_div_def,rf_mod_def, ←h0, ←h1, ←h2, ←h3, ←h4, ←h5]
 cases hb1:Nat.ble (3*n) m
 · have hlt:¬ 3*n≤ m:=fun h=>by rw[Nat.ble_eq.mpr h] at hb1;contradiction
   simp[show ¬ 3*n≤ m by omega,show ¬ 4*n≤ m by omega,show ¬ 8*n≤ m by omega,show ¬ 9*n≤ m by omega,show ¬ 12*n≤ m by omega,blend,amplify,quiet]
 · have hle1:3*n≤ m:=Nat.ble_eq.mp hb1
   cases hb2:Nat.ble (4*n) m
   · have hlt:¬ 4*n≤ m:=fun h=>by rw[Nat.ble_eq.mpr h] at hb2;contradiction
     simp[hle1,show ¬ 4*n≤ m by omega,show ¬ 8*n≤ m by omega,show ¬ 9*n≤ m by omega,show ¬ 12*n≤ m by omega,blend,amplify,quiet]
   · have hle2:4*n≤ m:=Nat.ble_eq.mp hb2
     cases hb3:Nat.ble (8*n) m
     · have hlt:¬ 8*n≤ m:=fun h=>by rw[Nat.ble_eq.mpr h] at hb3;contradiction
       simp[hle1,hle2,show ¬ 8*n≤ m by omega,show ¬ 9*n≤ m by omega,show ¬ 12*n≤ m by omega,blend,amplify,quiet]
     · have hle3:8*n≤ m:=Nat.ble_eq.mp hb3
       cases hb4:Nat.ble (9*n) m
       · have hlt:¬ 9*n≤ m:=fun h=>by rw[Nat.ble_eq.mpr h] at hb4;contradiction
         simp[hle1,hle2,hle3,show ¬ 9*n≤ m by omega,show ¬ 12*n≤ m by omega,blend,amplify,quiet]
       · have hle4:9*n≤ m:=Nat.ble_eq.mp hb4
         cases hb5:Nat.ble (12*n) m
         · have hlt:¬ 12*n≤ m:=fun h=>by rw[Nat.ble_eq.mpr h] at hb5;contradiction
           simp[hle1,hle2,hle3,hle4,show ¬ 12*n≤ m by omega,blend,amplify,quiet,Nat.add_assoc]
         · have hle5:12*n≤ m:=Nat.ble_eq.mp hb5
           simp[hle1,hle2,hle3,hle4,hle5,blend,amplify,quiet,Nat.add_assoc]

end Aster71.Biv
end
