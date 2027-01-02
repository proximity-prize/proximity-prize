import ProximityPrize.SubmissionLower.RevisedStone
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Data.Nat.Choose.Sum
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
set_option maxHeartbeats 1000000
set_option maxRecDepth 18000
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
section
/-! Two formal variables for width and local precision. -/
noncomputable section
namespace aaa.Biv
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
theorem aqW(i j:ℕ)(f:ℕ→ℕ→ℤ):pick i j (build f)=f i j:=by
 simp[build,pick]
theorem aq5(i j:ℕ):pick i j 1=if i=0∧j=0 then 1 else 0:=by
 simp only[pick,AddMonoidHom.comp_apply,LinearMap.toAddMonoidHom_coe,
  PowerSeries.coeff_one]
 split_ifs<;>simp_all[PowerSeries.coeff_one]
def arl(i j:ℕ):Series:=
 (PowerSeries.X:Series)^i*PowerSeries.C ((PowerSeries.X:PowerSeries ℤ)^j)
@[simp] theorem arq:arl 0 0=1:=by simp[arl]
theorem aro(i j n m:ℕ):
  arl i j*arl n m=arl (i+n) (j+m):=by
 simp only[arl,pow_add,map_mul]
 ring
theorem arp(i j n:ℕ):arl i j^n=arl (i*n) (j*n):=by
 simp only[arl,mul_pow,map_pow,pow_mul]
theorem aq4(i j n m:ℕ)(A:Series):
  pick n m (arl i j*A)=if i≤n∧j≤m then pick (n-i) (m-j) A else 0:=by
 change PowerSeries.coeff m (PowerSeries.coeff n (arl i j*A))=_
 rw[arl,mul_assoc,PowerSeries.coeff_X_pow_mul']
 split
 · rw[PowerSeries.coeff_C_mul,PowerSeries.coeff_X_pow_mul']
   split_ifs<;>first | rfl | omega
 rw[map_zero,if_neg (by omega)]
theorem aq9(i j n m:ℕ):
  pick n m (arl i j)=if i=n∧j=m then 1 else 0:=by
 rw[←mul_one (arl i j),aq4,aq5]
 split_ifs<;>first | rfl | omega
theorem aq1(i j:ℕ)(x:ℤ)(A:Series):
  pick i j (x*A)=x*pick i j A:=by
 change PowerSeries.coeff j (PowerSeries.coeff i ((x:Series)*A))=_
 rw[PowerSeries.coeff_intCast_mul,PowerSeries.coeff_intCast_mul]
 rfl
end aaa.Biv
end
end
section
/-! Vanishing at a base larger than the coefficient mass implies every linear interpretation vanishes. -/
noncomputable section
namespace aaa.Biv
open Finset
open scoped Classical
variable{a b c d e f g h i j l m n p q r s t u v w:ℕ}
variable{ι:Type}
theorem aql(S:Finset ι)(f:ι→ℕ)(v:ι→ℤ)(V:ℕ→ Series)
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
end aaa.Biv
end
end
section
/-! Pack two-variable polynomials into integers with explicit width and mass bounds. -/
noncomputable section
namespace aaa.Biv
open Finset
open scoped Classical
variable{a b c d e f g h i j l m n p q r s t u v w:ℕ}
structure apY where
 p:ℕ
 q:ℕ
 deg:ℕ
 weight:ℕ
def are:ℕ:=2^48
def aqL(i j:ℕ):=i+80*j
def apY.code(s:apY):ℤ:=(s.p:ℤ)-s.q
def apY.atom(i j p q:ℕ):apY:=
 ⟨p*are^aqL i j,q*are^aqL i j,i,p+q⟩
def apY.add(s t:apY):apY:=
 ⟨s.p+t.p,s.q+t.q,max s.deg t.deg,s.weight+t.weight⟩
def apY.mul(s t:apY):apY:=
 ⟨s.p*t.p+s.q*t.q,s.p*t.q+s.q*t.p,s.deg+t.deg,s.weight*t.weight⟩
def apY.neg(s:apY):apY:=⟨s.q,s.p,s.deg,s.weight⟩
def apY.good(s:apY):Bool:=s.p==s.q && s.deg<80 && s.weight<are
def apV(s:apY)(A:Series):Prop:=
 ∃(ι:Type) (_:Fintype ι) (v:ι→ℤ) (f g:ι→ℕ),
  (∀x,f x≤ s.deg)∧(∑x,(v x).natAbs≤ s.weight) ∧
  (∑x,v x*(are:ℤ)^aqL (f x) (g x)=s.code) ∧
  (∑x,(v x:Series)*arl (f x) (g x)=A)
theorem apV.sound{s:apY}{A:Series}(h:apV s A)(hs:s.good=true):A=0:=by
 obtain⟨ι,I,v,f,g,hd,hw,hv,ha⟩:=h
 let:Fintype ι:=I
 simp only[apY.good,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hs
 obtain⟨⟨hp,hd'⟩,hw'⟩:=hs
 rw[apY.code,hp,sub_self] at hv
 let e (x:ι):=aqL (f x) (g x)
 let V (n:ℕ):=arl (n%80) (n/80)
 have hh (x:ι) (_:x∈univ):e x<univ.sup e+1:=
  Nat.lt_succ_of_le (le_sup (f:=e) (mem_univ x))
 have ht:=aql univ e v V hh (hw.trans_lt hw') hv
 rw[←ha]
 apply Eq.trans _ ht
 refine sum_congr rfl fun x _=> ?_
 have:=hd x
 simp only[V,e,aqL,show(f x+80*g x)%80=f x by omega,show(f x+80*g x)/80=g x by omega]
theorem apV.atom(i j p q:ℕ):
  apV (apY.atom i j p q) (((p:Series)-q)*arl i j):=by
 refine⟨Unit,inferInstance,fun _=>(p:ℤ)-q,fun _=>i,fun _=>j,fun _=>le_rfl,?_,?_,?_⟩
 · simp only[Fintype.sum_unique,apY.atom];omega
 · simp only[Fintype.sum_unique,apY.atom,apY.code,Nat.cast_mul,Nat.cast_pow]
   ring
 simp
end aaa.Biv
end
end
section
/-! Addition, negation and multiplication preserve the numerical certificate. -/
noncomputable section
namespace aaa.Biv
open Finset
open scoped Classical
variable{a b c d e f g h i j l m n p q r s t u v w:ℕ}
variable{x y:apY}{A B:Series}
theorem apV.add(h:apV x A)(k:apV y B):apV (x.add y) (A+B):=by
 obtain⟨I,_,a,f,g,ha,wa,ca,ea⟩:=h
 obtain⟨J,_,b,p,q,hb,wb,cb,eb⟩:=k
 refine⟨I ⊕ J,inferInstance,Sum.elim a b,Sum.elim f p,Sum.elim g q,?_,?_,?_,?_⟩
 · intro i
   cases i with
   | inl i=>exact le_max_of_le_left (ha i)
   | inr i=>exact le_max_of_le_right (hb i)
 · rw[Fintype.sum_sum_type]
   exact Nat.add_le_add wa wb
 · simp only[Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,ca,cb,apY.code,apY.add,
    Nat.cast_add]
   ring
 simp only[Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,ea,eb]
theorem apV.neg(h:apV x A):apV x.neg (-A):=by
 obtain⟨I,_,a,f,g,ha,wa,ca,ea⟩:=h
 refine⟨I,inferInstance,fun i=> -a i,f,g,ha,?_,?_,?_⟩
 · simpa only[Int.natAbs_neg,apY.neg] using wa
 · simp only[neg_mul,sum_neg_distrib,ca,apY.code,apY.neg]
   ring
 simp only[Int.cast_neg,neg_mul,sum_neg_distrib,ea]
theorem apV.mul(h:apV x A)(k:apV y B):apV (x.mul y) (A*B):=by
 obtain⟨I,_,a,f,g,ha,wa,ca,ea⟩:=h
 obtain⟨J,_,b,p,q,hb,wb,cb,eb⟩:=k
 refine⟨I×J,inferInstance,fun z=>a z.1*b z.2,fun z=>f z.1+p z.2,fun z=>g z.1+q z.2,
  fun _=>Nat.add_le_add (ha _) (hb _),?_,?_,?_⟩
 · simp only[Fintype.sum_prod_type,Int.natAbs_mul,←mul_sum,←sum_mul]
   exact Nat.mul_le_mul wa wb
 · have hp:(x.mul y).code=x.code*y.code:=by
    simp only[apY.mul,apY.code,Nat.cast_add,Nat.cast_mul]
    ring
   rw[hp,←ca,←cb,sum_mul_sum,Fintype.sum_prod_type]
   refine sum_congr rfl fun i _=>sum_congr rfl fun j _=> ?_
   rw[show aqL (f i+p j) (g i+q j)=aqL (f i) (g i)+aqL (p j) (q j) by unfold aqL;omega,
    pow_add]
   ring
 rw[←ea,←eb,sum_mul_sum,Fintype.sum_prod_type]
 refine sum_congr rfl fun i _=>sum_congr rfl fun j _=> ?_
 rw[Int.cast_mul,←aro]
 ring
end aaa.Biv
end
end
section
/-! Polynomial arithmetic whose evaluated certificate is sound in the power series ring. -/
noncomputable section
namespace aaa.Biv
open Finset
open scoped Classical
variable{a b c d e f g h i j l m n p q r s t u v w:ℕ}
structure apZ where
 arx:apY
 val:Series
 checked:apV arx val
namespace apZ
def raw(i j p q:ℕ):apZ:=⟨_,_,apV.atom i j p q⟩
def aqH(i j:ℕ):apZ:=
 ⟨apY.atom i j 1 0,arl i j,by simpa using apV.atom i j 1 0⟩
def zero:apZ:=
 ⟨apY.atom 0 0 0 0,0,by simpa using apV.atom 0 0 0 0⟩
def one:apZ:=
 ⟨apY.atom 0 0 1 0,1,by simpa using apV.atom 0 0 1 0⟩
def add(x y:apZ):apZ:=⟨_,_,x.checked.add y.checked⟩
def mul(x y:apZ):apZ:=⟨_,_,x.checked.mul y.checked⟩
def neg(x:apZ):apZ:=⟨_,_,x.checked.neg⟩
def sub(x y:apZ):apZ:=x.add y.neg
def pow(x:apZ):ℕ→apZ
 | 0=>one
 | n+1=>(x.pow n).mul x
@[simp] theorem ar3 (i j p q:ℕ):
  (raw i j p q).val=((p:Series)-q)*arl i j:=rfl
@[simp] theorem ar2 (i j:ℕ):(aqH i j).val=arl i j:=rfl
@[simp] theorem val_zero:zero.val=0:=rfl
@[simp] theorem val_one:one.val=1:=rfl
@[simp] theorem val_add (x y:apZ):(x.add y).val=x.val+y.val:=rfl
@[simp] theorem val_mul (x y:apZ):(x.mul y).val=x.val*y.val:=rfl
@[simp] theorem val_neg (x:apZ):x.neg.val= -x.val:=rfl
@[simp] theorem val_sub (x y:apZ):(x.sub y).val=x.val-y.val:=by
 rw[sub,val_add,val_neg,sub_eq_add_neg]
@[simp] theorem val_pow (x:apZ) (n:ℕ):(x.pow n).val=x.val^n:=by
 induction n with
 | zero=>rw[pow,val_one,pow_zero]
 | succ n ih=>rw[pow,val_mul,ih,pow_succ]
theorem eq{x y:apZ}(h:(x.sub y).arx.good=true):x.val=y.val:=
 sub_eq_zero.mp ((val_sub x y).symm.trans ((x.sub y).checked.sound h))
def total{ι:Type}(f:ι→apZ):List ι→apZ
 | []=>zero
 | i::is=>(f i).add (total f is)
def group{ι:Type}(f:ι→apZ):List ι→apZ
 | []=>one
 | i::is=>(f i).mul (group f is)
def diff(i j:ℕ):apZ:=one.sub (aqH i j)
@[simp] theorem ar1 (i j:ℕ):(diff i j).val=1-arl i j:=val_sub _ _
end apZ
end aaa.Biv
end
end
section
/-! Finite sections of geometric series suffice for coefficient extraction. -/
noncomputable section
namespace aaa.Biv
open Finset
open scoped Classical
variable{a b c d e f g h i j l m n p q r s t u v w:ℕ}
def arA(i j:ℕ)(v:ℕ→ℤ):Series:=
 build fun n m=> ∑t∈range (n+m+1),v t*pick n m (arl (i*t) (j*t))
def apX(i j n m T:ℕ):Prop:=n< i*T∨m<j*T
theorem apX.bound(h:apX i j n m t)(hu:t≤u):apX i j n m u:=
 h.imp (fun h=>lt_of_lt_of_le h (Nat.mul_le_mul_left i hu))
  (fun h=>lt_of_lt_of_le h (Nat.mul_le_mul_left j hu))
theorem apX.smaller(h:apX i j n m t)(ha:a≤n)(hb:b≤ m):apX i j a b t:=
 h.imp (fun h=>lt_of_le_of_lt ha h) (fun h=>lt_of_le_of_lt hb h)
theorem apX.edge(h:0< i+j)(n m:ℕ):apX i j n m (n+m+1):=by
 rcases (show 1≤ i∨1≤j by omega) with hi|hj
 · exact Or.inl (lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_left _ hi))
 exact Or.inr (lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_left _ hj))
theorem ard(hp:apX i j n m t)(v:ℕ→ℤ):
  pick n m (arA i j v) =
   ∑u∈range t,v u*pick n m (arl (i*u) (j*u)):=by
 rw[arA,aqW]
 have he (a b:ℕ) (ha:apX i j n m a) (hab:a≤b):
   ∑u∈range a,v u*pick n m (arl (i*u) (j*u)) =
    ∑u∈range b,v u*pick n m (arl (i*u) (j*u)):=by
  refine sum_subset (range_mono hab) fun u _ hu=> ?_
  rw[mem_range] at hu
  have hz:=ha.bound (le_of_not_gt hu)
  rw[aq9,ite_eq_right (by unfold apX at hz;omega),mul_zero]
 rcases le_total (n+m+1) t with hh|hh
 · apply he _ _ _ hh
   refine apX.edge ?_ _ _
   by_contra! hu
   obtain⟨rfl,rfl⟩:i=0∧j=0:=by omega
   simp[apX] at hp
 exact(he _ _ hp hh).symm
theorem aq7(n m:ℕ)(A B:Series):
  pick n m (A*B)= ∑p∈antidiagonal n,∑q∈antidiagonal m,
   pick p.1 q.1 A*pick p.2 q.2 B:=by
 simp only[pick,AddMonoidHom.comp_apply,LinearMap.toAddMonoidHom_coe,PowerSeries.coeff_mul,map_sum]
theorem aqT{A B:Series}(h:∀a≤n,∀b≤ m,pick a b A=pick a b B)(C:Series):
  pick n m (A*C)=pick n m (B*C):=by
 rw[aq7,aq7]
 refine sum_congr rfl fun p hp=>sum_congr rfl fun q hq=> ?_
 rw[h _ (Nat.le.intro (mem_antidiagonal.mp hp)) _ (Nat.le.intro (mem_antidiagonal.mp hq))]
theorem ara(hp:apX i j n m t)(v:ℕ→ℤ)(A:Series):
  pick n m (arA i j v*A) =
   ∑u∈range t,v u*pick n m (arl (i*u) (j*u)*A):=by
 let B:= ∑u∈range t,(v u:Series)*arl (i*u) (j*u)
 have he:∀a≤n,∀b≤ m,pick a b (arA i j v)=pick a b B:=by
  intro a ha b hb
  rw[ard (hp.smaller ha hb)]
  simp only[B,map_sum,aq1]
 rw[aqT he]
 simp only[B,sum_mul,map_sum,mul_assoc,aq1]
end aaa.Biv
end
end
section
/-! Geometric denominators along rays, with exact finite extraction. -/
noncomputable section
namespace aaa.Biv
open Finset
open scoped Classical
variable{a b c d e f g h i j l m n p q r s t u v w:ℕ}
def geo(i j:ℕ):Series:=arA i j (fun _=>1)
theorem arE(h:0< i+j)(v:ℕ→ℤ):
  arA i j v=(v 0:Series)+arA i j (fun t=>v (t+1))*arl i j:=by
 apply separate
 intro n m
 have hp:=apX.edge h n m
 rw[ard (hp.bound (Nat.le_succ _)),map_add,ara hp,sum_range_succ',add_comm]
 simp only[Nat.mul_add,mul_one,mul_zero,arq,aro]
 rw[←mul_one (v 0:Series),aq1]
theorem arC(i j:ℕ)(v w:ℕ→ℤ):
  arA i j (fun t=>v t+w t)=arA i j v+arA i j w:=by
 apply separate
 intro n m
 simp only[map_add,arA,aqW,add_mul,sum_add_distrib]
theorem arD(i j:ℕ)(v:ℕ→ℤ)(x:ℤ):
  arA i j (fun t=>x*v t)=(x:Series)*arA i j v:=by
 apply separate
 intro n m
 simp only[aq1,arA,aqW,mul_assoc,mul_sum]
theorem aqz(h:0< i+j):geo i j*(1-arl i j)=1:=by
 have he:=arE h (fun _=>1)
 rw[Int.cast_one] at he
 rw[mul_sub,mul_one]
 exact sub_eq_iff_eq_add.mpr he
end aaa.Biv
end
end
section
/-! Clear a list of geometric factors from an explicitly supplied common denominator. -/
noncomputable section
namespace aaa.Biv
open Finset
open scoped Classical
variable{a b c d e f g h i j l m n p q r s t u v w:ℕ}
abbrev Ray:=ℕ×ℕ
def denominator(D:List Ray):=apZ.group (fun p=>apZ.diff p.1 p.2) D
def ap5:List Ray→ Series
 | []=>1
 | t :: ts=>geo t.1 t.2*ap5 ts
def cover(D:List Ray):List Ray→Bool
 | []=>true
 | t::ts=>0<t.1+t.2 && decide (t∈D) && cover (D.erase t) ts
def aqE(D:List Ray):List Ray→ List Ray
 | []=>D
 | t::ts=>aqE (D.erase t) ts
theorem aqj(p:Ray)(D:List Ray):
  (denominator (p::D)).val=(1-arl p.1 p.2)*(denominator D).val:=by
 simp[denominator,apZ.group]
theorem aqk{D:List Ray}{p:Ray}(h:p∈D):
  (denominator D).val=(1-arl p.1 p.2)*(denominator (D.erase p)).val:=by
 induction D with
 | nil=>contradiction
 | cons q D ih=>
  by_cases hp:p=q
  · subst q
    rw[List.erase_cons_head,aqj]
  rw[List.erase_cons_tail (by simpa using Ne.symm hp),aqj,aqj q,
   ih ((List.mem_cons.mp h).resolve_left hp)]
  ring
theorem aqe{D T:List Ray}(h:cover D T=true):
  ap5 T*(denominator D).val=(denominator (aqE D T)).val:=by
 induction T generalizing D with
 | nil=>rw[ap5,one_mul,aqE]
 | cons p T ih=>
  simp only[cover,Bool.and_eq_true,decide_eq_true_eq] at h
  rw[ap5,aqE,aqk h.1.2,←ih h.2]
  calc
   _=geo p.1 p.2*(1-arl p.1 p.2) *
     (ap5 T*(denominator (D.erase p)).val):=by ring
   _=_:=by rw[aqz h.1.1,one_mul]
theorem ap6{D:List Ray}(h:D.all (fun p=>decide (0<p.1+p.2))=true):
  ap5 D*(denominator D).val=1:=by
 induction D with
 | nil=>rw[ap5,denominator,apZ.group,apZ.val_one,one_mul]
 | cons p D ih=>
  simp only[List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
  rw[ap5,aqj,mul_mul_mul_comm,aqz h.1,ih h.2,mul_one]
end aaa.Biv
end
end
section
/-! Pascal recurrence for powers of the geometric series. -/
noncomputable section
namespace aaa.Biv
open Finset
open scoped Classical
variable{a b c d e f g h i j l m n p q r s t u v w:ℕ}
def arh(p n:ℕ):ℤ:=(n+p).choose p
theorem arj(p:ℕ):arh p 0=1:=by simp[arh]
theorem ark(p n:ℕ):arh (p+1) (n+1)=arh (p+1) n+arh p (n+1):=by
 unfold arh
 rw[←Nat.add_assoc,Nat.choose_succ_succ',show n+(p+1)=n+1+p by omega,Nat.cast_add]
 ring
theorem arB(h:0< i+j)(p:ℕ):
  arA i j (arh (p+1))*(1-arl i j)=arA i j (arh p):=by
 have ha:=arE h (arh (p+1))
 have hb:=arE h (arh p)
 rw[arj,Int.cast_one] at ha hb
 simp only[ark,arC] at ha
 rw[mul_sub,mul_one,hb]
 rw[sub_eq_iff_eq_add]
 exact ha.trans (by ring)
theorem aqA(h:0< i+j)(p:ℕ):
  geo i j^(p+1)=arA i j (arh p):=by
 induction p with
 | zero=>
  rw[pow_one,geo]
  simp[show arh 0=fun _=>(1:ℤ) by ext n;simp[arh]]
 | succ p ih=>
  rw[pow_succ,ih,←arB h p,mul_assoc,mul_comm (1-arl i j),aqz h,mul_one]
theorem aq8(hp:0<p)(n m d:ℕ):
  pick n m (geo 0 p^(d+1)) =
   if n=0∧m%p=0 then arh d (m/p) else 0:=by
 have ht:apX 0 p n m (m+1):=Or.inr
  (lt_of_lt_of_le (Nat.lt_succ_self m) (Nat.le_mul_of_pos_left _ hp))
 rw[aqA (by omega),ard ht,sum_eq_single_of_mem (m/p) (mem_range.mpr
  (Nat.lt_succ_of_le (Nat.div_le_self _ _)))]
 · rw[aq9,zero_mul]
   have he:p*(m/p)=m↔m%p=0:=by
    have hm:=Nat.mod_add_div m p
    omega
   simp only[he,show 0=n↔n=0 from eq_comm]
   split<;>simp
 intro u _ hu
 rw[aq9,ite_eq_right,mul_zero]
 rintro ⟨_,rfl⟩
 exact hu (Nat.mul_div_cancel_left _ hp).symm
end aaa.Biv
end
end
section
/-! Rectangular truncation on rays whose first coordinate is positive. -/
noncomputable section
namespace aaa.Biv
open Finset
open scoped Classical
variable{a b c d e f g h i j l m n p q r s t u v w:ℕ}
def Agree(w:ℕ)(A B:Series):= ∀n≤w,∀m,pick n m A=pick n m B
theorem Agree.mul{A B C D:Series}(h:Agree w A B)(g:Agree w C D):
  Agree w (A*C) (B*D):=by
 intro n hn m
 rw[aqT (fun a ha b _=>h a (ha.trans hn) b),mul_comm B,mul_comm B D]
 exact aqT (fun a ha b _=>g a (ha.trans hn) b) B
theorem Agree.self(w:ℕ)(A:Series):Agree w A A:=by
 intro _ _ _
 rfl
def aqS(w i j:ℕ):= ∑u∈range (w+1),arl (i*u) (j*u)
theorem ap1(hi:0< i)(w j:ℕ):Agree w (geo i j) (aqS w i j):=by
 intro n hn m
 have hp:apX i j n m (w+1):=
  Or.inl (lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_left (w+1) hi))
 simp only[geo,ard hp,one_mul,aqS,map_sum]
abbrev Cell:=ℕ×ℕ×ℕ×ℕ
def high(x:Cell)(i j k l:ℕ):=i*x.1+j*x.2.1+k*x.2.2.1+l*x.2.2.2
def aqf(w:ℕ):Finset Cell:=
 let A:=range (w+1)
 A ×ˢ A ×ˢ A ×ˢ A
def face(w a i j k l:ℕ):=(aqf w).filter fun x=>a+high x i j k l=w
variable{k:ℕ}
theorem aqM(hi:0< i)(hj:0<j)(hk:0<k)(hl:0<l){x:Cell}:
  x∈face w a i j k l↔a+high x i j k l=w:=by
 simp only[face,mem_filter,aqf,mem_product,mem_range,high]
 have h₁:=Nat.le_mul_of_pos_left x.1 hi
 have h₂:=Nat.le_mul_of_pos_left x.2.1 hj
 have h₃:=Nat.le_mul_of_pos_left x.2.2.1 hk
 have h₄:=Nat.le_mul_of_pos_left x.2.2.2 hl
 omega
def ap7(i j k l a r s t u b:ℕ)(A:Series):=
 geo i r*geo j s*geo k t*geo l u*arl a b*A
theorem aqV(hi:0< i)(hj:0<j)(hk:0<k)(hl:0<l)
  (w m a b r s t u:ℕ)(A:Series):
  pick w m (ap7 i j k l a r s t u b A) =
   ∑x∈aqf w,pick w m (arl (high x i j k l+a) (high x r s t u+b)*A):=by
 have hh:=(((((ap1 hi w r).mul (ap1 hj w s)).mul
  (ap1 hk w t)).mul (ap1 hl w u)).mul (Agree.self w (arl a b))).mul
   (Agree.self w A)
 rw[ap7,hh w le_rfl]
 have rev (a b c d:Series):a*b*c*d=d*c*b*a:=by ring
 rw[rev (aqS w i r) (aqS w j s) (aqS w k t) (aqS w l u)]
 simp only[aqS,sum_mul,mul_sum,map_sum,aqf,sum_product,high,aro]
 refine sum_congr rfl fun _ _=>sum_congr rfl fun _ _=>sum_congr rfl fun _ _=>sum_congr rfl fun _ _=> ?_
 apply congrArg (pick w m)
 apply congrArg (· * A)
 apply congrArg₂ arl<;>ac_rfl
end aaa.Biv
end
end
section
/-! Coefficient extraction along a bounded face at the specified width. -/
noncomputable section
namespace aaa.Biv
open Finset
open scoped Classical
variable{a b c d e f g h i j l m n p q r s t u v w:ℕ}
def ap0(A:Series):= ∀n m,n≠0→pick n m A=0
theorem ap0.arn(j:ℕ):ap0 (arl 0 j):=by
 intro n m hn
 rw[aq9,ite_eq_right (by omega)]
theorem ap0.aqx(j:ℕ):ap0 (geo 0 j):=by
 intro n m hn
 rw[geo,arA,aqW]
 refine sum_eq_zero fun t _=> ?_
 rw[Nat.zero_mul,arn _ n m hn,mul_zero]
theorem ap0.mul{A B:Series}(h:ap0 A)(g:ap0 B):ap0 (A*B):=by
 intro n m hn
 rw[aq7]
 refine sum_eq_zero fun p hp=>sum_eq_zero fun q _=> ?_
 by_cases he:p.1=0
 · have hh:=mem_antidiagonal.mp hp
   rw[g _ _ (by omega),mul_zero]
 rw[h _ _ he,zero_mul]
theorem ap0.pow{A:Series}(h:ap0 A)(t:ℕ):ap0 (A^t):=by
 induction t with
 | zero=>rw[pow_zero,←arq];exact arn _
 | succ t ih=>rw[pow_succ];exact ih.mul h
def aqB(m:ℕ)(A:Series)(u:ℕ):=pick 0 m (arl 0 u*A)
theorem ap0.read{A:Series}(h:ap0 A)(w m i j:ℕ):
  pick w m (arl i j*A)=if i=w then aqB m A j else 0:=by
 rw[aqB,aq4,aq4]
 split_ifs<;>first | rfl | omega | rw[h _ _ (by omega)] | simp_all
variable{k:ℕ}
theorem aqX(hi:0< i)(hj:0<j)(hk:0<k)(hl:0<l)
  (w m a b r s t u:ℕ){A:Series}(h:ap0 A):
  pick w m (ap7 i j k l a r s t u b A) =
   ∑x∈face w a i j k l,aqB m A (b+high x r s t u):=by
 rw[aqV hi hj hk hl,face,sum_filter]
 refine sum_congr rfl fun x _=> ?_
 rw[h.read,add_comm (high x i j k l),add_comm (high x r s t u)]
end aaa.Biv
end
end
section
/-! Represent a descending arithmetic sum by two translates. -/
noncomputable section
namespace aaa.Biv
open Finset
open scoped Classical
variable{a b c d e f g h i j l m n p q r s t u v w:ℕ}
def arZ:=arl 0 1*geo 0 1^2
def arL(s:ℕ):=geo 0 s*arZ
theorem arO(s:ℕ):ap0 (arL s):=
 (ap0.aqx _).mul ((ap0.arn _).mul ((ap0.aqx _).pow _))
theorem ar0(m:ℕ):pick 0 m arZ=(m:ℤ):=by
 rw[arZ,aq4]
 split
 · rw[aq8 (d:=1) Dp]
   simp only[Nat.sub_self,Nat.mod_one,and_self,ite_true,Nat.div_one,arh,Nat.choose_one_right]
   omega
 omega
theorem aqD(m u:ℕ):aqB m arZ u=((m-u:ℕ):ℤ):=by
 rw[aqB,aq4]
 split
 · exact ar0 _
 omega
theorem aqC(m u s:ℕ):aqB m (arL s) u=pick 0 (m-u) (arL s):=by
 rw[aqB,aq4]
 split
 · rfl
 rw[show m-u=0 by omega]
 unfold arL arZ
 rw[mul_left_comm,aq4,ite_eq_right Dp]
theorem arM(hs:0<s)(m u:ℕ):
  aqB m (arL s) u=((m-u:ℕ):ℤ)+aqB m (arL s) (u+s):=by
 have he:arl 0 u*arL s=arl 0 u*arZ+arl 0 (u+s)*arL s:=by
  rw[show arl 0 (u+s)=arl 0 u*arl 0 s by rw[aro],arL]
  have h:=aqz (show 0<0+s by omega)
  calc
   _=arl 0 u*(geo 0 s*(1-arl 0 s))*arZ+
     arl 0 u*arl 0 s*(geo 0 s*arZ):=by ring
   _=_:=by rw[h,mul_one]
 rw[←aqD,aqB,aqB,aqB,he,map_add]
theorem arN(hs:0<s)(m u n:ℕ):
  ∑a∈range n,((m-(u+s*a):ℕ):ℤ) =
   aqB m (arL s) u-aqB m (arL s) (u+s*n):=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[sum_range_succ,ih,Nat.mul_succ,←Nat.add_assoc,arM hs m (u+s*n)]
  ring
end aaa.Biv
end
end
section
/-! Split the width plane into three disjoint regions indexed by the active minimum. -/
noncomputable section
namespace aaa.Biv
open Finset
open scoped Classical
variable{a b c d e f g h i j l m n p q r s t u v w:ℕ}
def aru(w:ℕ):=face w 0 1 2 3 1
theorem art:(b,c,d,s)∈aru w↔b+2*c+3*d+s=w:=by
 rw[aru,aqM Dp Dp Dp Dp]
 simp[high]
def aqm(x:Cell):=
 let b:=x.1
 let c:=x.2.1
 let s:=x.2.2.2
 min (3*s) (min (s+b+c) ((6*s+3*b)/4))
def lag(x:Cell):=x.2.1+2*x.2.2.1+x.2.2.2+aqm x
def ar4(w:ℕ):=(aru w).filter fun x=>2*x.2.2.2≤x.1
def ar5(w:ℕ):=(aru w).filter fun x=>x.1+4*x.2.1<2*x.2.2.2
def ar6(w:ℕ):=(aru w).filter fun x=>x.1<2*x.2.2.2∧2*x.2.2.2≤x.1+4*x.2.1
def arH(x:Cell):=(2*x.2.2.2-x.1-4*x.2.1-1)/2%3
def arI(x:Cell):=(2*x.2.2.2-x.1-1)%4
def aqn(w t r:ℕ):=((ar5 w).filter fun x=>x.1%2=t).filter fun x=>arH x=r
def aqo(w t:ℕ):=(ar6 w).filter fun x=>arI x=t
theorem arJ(A:Finset Cell)(f:Cell→ℤ)(tag:Cell→ℕ)
  (h:∀x,tag x<n):
  ∑x∈A,f x= ∑i∈range n,∑x∈A.filter (fun x=>tag x=i),f x:=by
 simp only[sum_filter]
 rw[sum_comm (s:=range n)]
 refine sum_congr rfl fun x _=> ?_
 rw[sum_ite_eq,ite_eq_left (mem_range.mpr (h x))]
theorem arz(w:ℕ)(F:Cell→ℤ):
  ∑x∈aru w,F x=(∑x∈ar4 w,F x) +
   (∑t∈range 2,∑r∈range 3,∑x∈aqn w t r,F x) +
   ∑t∈range 4,∑x∈aqo w t,F x:=by
 have hb: ∑x∈ar5 w,F x =
   ∑t∈range 2,∑r∈range 3,∑x∈aqn w t r,F x:=by
  rw[arJ (ar5 w) F (fun x=>x.1%2) (show ∀x:Cell,x.1%2<2 by intros;omega)]
  refine sum_congr rfl fun t _=> ?_
  exact arJ _ _ arH (show ∀x,arH x<3 by intro x;unfold arH;omega)
 have hc: ∑x∈ar6 w,F x= ∑t∈range 4,∑x∈aqo w t,F x:=
  arJ _ _ arI (show ∀x,arI x<4 by intro x;unfold arI;omega)
 rw[←hb,←hc,ar4,ar5,ar6,sum_filter,sum_filter,sum_filter,←sum_add_distrib,
  ←sum_add_distrib]
 refine sum_congr rfl fun x _=> ?_
 split_ifs<;>first | omega | simp
end aaa.Biv
end
end
section
/-! Explicit coordinates on the first two regions. -/
noncomputable section
namespace aaa.Biv
open Finset
open scoped Classical
variable{a b c d e f g h i j l m n p q r s t u v w:ℕ}
def aqO(x:Cell):Cell:=(x.1+2*x.2.2.2,x.2.1,x.2.2.1,x.2.2.2)
def inA(x:Cell):Cell:=(x.1-2*x.2.2.2,x.2.1,x.2.2.1,x.2.2.2)
theorem sum_A(w:ℕ)(F:ℕ→ℕ→ℤ):
  ∑x∈ar4 w,F (aqm x) (lag x) =
   ∑x∈face w 0 1 2 3 3,F (high x 0 0 0 3) (high x 0 1 2 4):=by
 symm
 refine sum_nbij' aqO inA ?_ ?_ ?_ ?_ ?_
 all_goals
  rintro ⟨i,c,d,s⟩ h
  simp only[aqO,inA,ar4,lag,aqm,mem_filter,art,
   aqM (by decide:0<1) (by decide:0<2) (by decide:0<3) (by decide:0<3),
   high,Prod.mk.injEq,and_true,true_and] at *
  first | omega | apply congrArg₂ F<;>omega
def aqP(t r:ℕ)(x:Cell):Cell:=
 (2*x.2.2.2+t,x.2.1,x.2.2.1,2*x.2.1+3*x.1+r+1+x.2.2.2)
def inB(x:Cell):Cell:=
 ((2*x.2.2.2-x.1-4*x.2.1-1)/2/3,x.2.1,x.2.2.1,x.1/2)
theorem arF(ht:t<2)(hr:r<3)(w:ℕ)(F:ℕ→ℕ→ℤ):
  ∑x∈aqn w t r,F (aqm x) (lag x) =
   ∑x∈face w (1+t+r) 3 4 3 3,
    F (1+t+r+high x 3 3 0 3) (2+t+2*r+high x 6 6 2 4):=by
 symm
 refine sum_nbij' (aqP t r) inB ?_ ?_ ?_ ?_ ?_
 all_goals
  rintro ⟨i,c,d,s⟩ h
  simp only[aqP,inB,aqn,ar5,arH,lag,aqm,mem_filter,art,
   aqM (by decide:0<3) (by decide:0<4) (by decide:0<3) (by decide:0<3),
   high,Prod.mk.injEq,and_true,true_and] at *
  first | omega | apply congrArg₂ F<;>omega
end aaa.Biv
end
end
section
/-! Coordinates on the middle region including its upper boundary. -/
noncomputable section
namespace aaa.Biv
open Finset
open scoped Classical
variable{a b c d e f g h i j l m n p q r s t u v w:ℕ}
def ar8(t:ℕ):=(t+1)%2
def ary(t:ℕ):=t/2+1
def ar7(t:ℕ):=ar8 t+2+ary t
def aqg(t:ℕ):=(6*ary t+3*ar8 t)/4
def aqN(t:ℕ):=1+ary t+aqg t
def aqQ(t:ℕ)(x:Cell):Cell:=
 (2*x.2.2.2+ar8 t,x.2.1+1+x.1,x.2.2.1,2*x.2.1+ary t+x.2.2.2)
def inC(x:Cell):Cell:=
 let j:=(2*x.2.2.2-x.1-1)/4
 (x.2.1-j-1,j,x.2.2.1,x.1/2)
theorem sum_C(ht:t<4)(w:ℕ)(F:ℕ→ℕ→ℤ):
  ∑x∈aqo w t,F (aqm x) (lag x) =
   ∑x∈face w (ar7 t) 2 4 3 3,
    F (aqg t+high x 0 3 0 3) (aqN t+high x 1 6 2 4):=by
 symm
 refine sum_nbij' (aqQ t) inC ?_ ?_ ?_ ?_ ?_
 all_goals
  rintro ⟨i,c,d,s⟩ h
  simp only[aqQ,inC,aqo,ar6,arI,aqN,aqg,ar7,ary,ar8,lag,aqm,
   mem_filter,art,
   aqM (by decide:0<2) (by decide:0<4) (by decide:0<3) (by decide:0<3),
   high,Prod.mk.injEq,true_and] at *
  first | omega | apply congrArg₂ F<;>omega
theorem arG(w:ℕ)(F:ℕ→ℕ→ℤ):
  ∑x∈aru w,F (aqm x) (lag x) =
   (∑x∈face w 0 1 2 3 3,F (high x 0 0 0 3) (high x 0 1 2 4)) +
   (∑t∈range 2,∑r∈range 3,∑x∈face w (1+t+r) 3 4 3 3,
    F (1+t+r+high x 3 3 0 3) (2+t+2*r+high x 6 6 2 4)) +
   ∑t∈range 4,∑x∈face w (ar7 t) 2 4 3 3,
    F (aqg t+high x 0 3 0 3) (aqN t+high x 1 6 2 4):=by
 rw[arz,sum_A]
 refine congrArg₂ Int.add (congrArg₂ Int.add rfl ?_) ?_
 · refine sum_congr rfl fun t ht=>sum_congr rfl fun r hr=> ?_
   exact arF (mem_range.mp ht) (mem_range.mp hr) _ _
 exact sum_congr rfl fun _ ht=>sum_C (mem_range.mp ht) _ _
end aaa.Biv
end
end
section
/-! Separate the local fee into an infinite first part and a tail independent of the active slope. -/
noncomputable section
namespace aaa.Biv
open Finset
open scoped Classical
variable{a b c d e f g h i j l m n p q r s t u v w:ℕ}
def arP(l:ℕ):=(l+2)/3
def ap9(m l:ℕ):=
 aqB m (arL 1) (l+arP l)-aqB m (arL 4) (4*arP l)
theorem aqp(hl:arP l≤n)(m:ℕ):
  ∑a∈range n,((m-(a+min (3*a) l):ℕ):ℤ) =
   aqB m (arL 4) 0+ap9 m l-aqB m (arL 1) (l+n):=by
 have hs (f:ℕ→ℤ): ∑a∈range n,f a =
   (∑a∈range (arP l),f a) + ∑a∈range (n-arP l),f (arP l+a):=by
  rw[←sum_range_add,Nat.add_sub_of_le hl]
 rw[hs]
 have ha: ∑a∈range (arP l),((m-(a+min (3*a) l):ℕ):ℤ) =
   aqB m (arL 4) 0-aqB m (arL 4) (4*arP l):=by
  simpa only[zero_add] using
   (show ∑a∈range (arP l),((m-(a+min (3*a) l):ℕ):ℤ) =
    aqB m (arL 4) 0-aqB m (arL 4) (0+4*arP l) by
     rw[←arN Dp]
     refine sum_congr rfl fun a h=> ?_
     rw[mem_range,arP] at h
     omega)
 have hb: ∑a∈range (n-arP l),
   ((m-(arP l+a+min (3*(arP l+a)) l):ℕ):ℤ) =
   aqB m (arL 1) (l+arP l)-aqB m (arL 1) (l+n):=by
  rw[show l+n=l+arP l+1*(n-arP l) by omega,←arN Dp]
  refine sum_congr rfl fun a _=> ?_
  unfold arP
  omega
 rw[ha,hb,ap9]
 ring
def charge(m a:ℕ)(x:Cell):=
 ∑i∈range (a+1-(x.1+x.2.1+x.2.2.1)),((m-(i+min (3*i) (aqm x)):ℕ):ℤ)
theorem aqa(ha:w≤a){x:Cell}(hx:x∈aru w)(m:ℕ):
  charge m a x=aqB m (arL 4) 0+ap9 m (aqm x)-
   aqB (w+m-a) (arL 1) (1+lag x):=by
 rcases x with ⟨b,c,d,s⟩
 rw[art] at hx
 rw[charge,aqp,aqC (u:=1+lag _),aqC (s:=1)]
 · simp only[lag]
   rw[show m-(aqm (b,c,d,s)+(a+1-(b+c+d))) =
    w+m-a-(1+(c+2*d+s+aqm (b,c,d,s))) by omega]
 simp only[arP,aqm]
 omega
end aaa.Biv
end
end
section
/-! The first part of the local rank has this fixed rational generating series. -/
noncomputable section
namespace aaa.Biv
open Finset
open scoped Classical
variable{a b c d e f g h i j l m n p q r s t u v w:ℕ}
def aqR(i j a r s b:ℕ):=
 ap7 i j 3 3 a (4*r) (4*s) 0 4 (b+arP b) (arL 1) -
  ap7 i j 3 3 a (4*r) (4*s) 0 4 (4*arP b) (arL 4)
def aqK:=
 ap7 1 2 3 1 0 0 0 0 0 0 (arL 4)+aqR 1 2 0 0 0 0 +
  (∑t∈range 2,∑r∈range 3,aqR 3 4 (1+t+r) 1 1 (1+t+r)) +
  ∑t∈range 4,aqR 2 4 (ar7 t) 0 1 (aqg t)
theorem aqU(w m:ℕ):
  pick w m (ap7 1 2 3 1 0 0 0 0 0 0 (arL 4)) =
   ∑_∈aru w,aqB m (arL 4) 0:=by
 rw[aqX Dp Dp Dp Dp _ _ _ _ _ _ _ _ (arO _)]
 simp[aru,high]
theorem aq6(hi:0< i)(hj:0<j)(w m a r s b:ℕ):
  pick w m (aqR i j a r s b) =
   ∑x∈face w a i j 3 3,ap9 m (b+high x (3*r) (3*s) 0 3):=by
 rw[aqR,map_sub,aqX hi hj Dp Dp _ _ _ _ _ _ _ _ (arO _),
  aqX hi hj Dp Dp _ _ _ _ _ _ _ _ (arO _),←sum_sub_distrib]
 refine sum_congr rfl fun x _=> ?_
 unfold ap9
 refine congrArg₂ Int.sub (congrArg _ ?_) (congrArg _ ?_)
 all_goals simp only[arP,high,Nat.mul_assoc];omega
theorem aq3(w m:ℕ):
  pick w m aqK= ∑x∈aru w,(aqB m (arL 4) 0+ap9 m (aqm x)):=by
 rw[aqK,map_add,map_add,map_add,aqU,sum_add_distrib,
  arG w (fun l _=>ap9 m l)]
 simp only[map_sum,aq6 (by decide:0<1) (by decide:0<2),
  aq6 (by decide:0<3) (by decide:0<4),aq6 (by decide:0<2) (by decide:0<4),
  Nat.mul_zero,Nat.mul_one,zero_add,add_assoc]
end aaa.Biv
end
end
section
/-! The complementary tail and the final two-coefficient formula. -/
noncomputable section
namespace aaa.Biv
open Finset
open scoped Classical
variable{a b c d e f g h i j l m n p q r s t u v w:ℕ}
def arK:=
 ap7 1 2 3 3 0 0 1 2 4 1 (arL 1) +
  (∑t∈range 2,∑r∈range 3,ap7 3 4 3 3 (1+t+r) 6 6 2 4 (1+(2+t+2*r)) (arL 1)) +
  ∑t∈range 4,ap7 2 4 3 3 (ar7 t) 1 6 2 4 (1+aqN t) (arL 1)
theorem arb(w m:ℕ):
  pick w m arK= ∑x∈aru w,aqB m (arL 1) (1+lag x):=by
 rw[arK,map_add,map_add,arG w (fun _ l=>aqB m (arL 1) (1+l))]
 have h (i j:ℕ) (hi:0< i) (hj:0<j) (a r s b:ℕ):=
  aqX hi hj (by decide:0<3) (by decide:0<3) w m a b r s 2 4 (arO 1)
 simp only[map_sum,h 1 2 Dp Dp,h 3 4 Dp Dp,
  h 2 4 Dp Dp,add_assoc]
theorem ae4(ha:w≤a)(m:ℕ):
  ∑x∈aru w,charge m a x=pick w m aqK-pick w (w+m-a) arK:=by
 rw[aq3,arb,←sum_sub_distrib]
 exact sum_congr rfl fun x hx=>aqa ha hx m
end aaa.Biv
end
end
section
/-! Numerators certified relative to a common denominator. -/
noncomputable section
namespace aaa.Biv
open Finset
open scoped Classical
variable{a b c d e f g h i j l m n p q r s t u v w:ℕ}
structure Lot(D:List Ray) (A:Series) where
 num:apZ
 valid:num.val=A*(denominator D).val
namespace Lot
variable{D:List Ray}{A B:Series}
def add(x:Lot D A)(y:Lot D B):Lot D (A+B):=
 ⟨x.num.add y.num,by rw[apZ.val_add,x.valid,y.valid,add_mul]⟩
def sub(x:Lot D A)(y:Lot D B):Lot D (A-B):=
 ⟨x.num.sub y.num,by rw[apZ.val_sub,x.valid,y.valid,sub_mul]⟩
def aqd{f:ℕ→ Series}(F:∀i,Lot D (f i))(n:ℕ):Lot D (∑i∈range n,f i):=
 match n with
 | 0=>⟨apZ.zero,by rw[apZ.val_zero,sum_range_zero,zero_mul]⟩
 | n+1=>
  let G:=(aqd F n).add (F n)
  ⟨G.num,by rw[sum_range_succ];exact G.valid⟩
def ap8{i j k l r s t u v:ℕ}(a b:ℕ)
  (h:cover D [(i,r),(j,s),(k,t),(l,u),(0,v),(0,1),(0,1)]=true):
  Lot D (ap7 i j k l a r s t u b (arL v)):=by
 let T:List Ray:=[(i,r),(j,s),(k,t),(l,u),(0,v),(0,1),(0,1)]
 refine⟨(apZ.aqH a (b+1)).mul (denominator (aqE D T)),?_⟩
 rw[apZ.val_mul,apZ.ar2,←aqe (T:=T) h,
  show arl a (b+1)=arl a b*arl 0 1 by simp only[aro,Nat.add_zero]]
 simp only[T,ap5,ap7,arL,arZ]
 ring
end Lot
end aaa.Biv
end
end
section
/-! Certified numerators of the two parts of the rank. -/
noncomputable section
namespace aaa.Biv
open Finset
open scoped Classical
variable{a b c d e f g h i j l m n p q r s t u v w:ℕ}
def aqh:List Ray:=
 [(1,0),(1,0),(2,0),(3,0),(0,4),(0,1),(0,1),(0,1),(3,4),(3,4),(4,4)]
def aqi:List Ray:=
 [(3,2),(3,4),(0,1),(0,1),(0,1),(2,1),(1,0),(4,6),(3,6)]
def aqI:Lot aqh aqK:=
 let a:Lot aqh (ap7 1 2 3 1 0 0 0 0 0 0 (arL 4)):=Lot.ap8 _ _ Dp
 let b:Lot aqh (aqR 1 2 0 0 0 0):=
  (Lot.ap8 _ _ Dp).sub (Lot.ap8 _ _ Dp)
 let c (t r:ℕ):Lot aqh (aqR 3 4 (1+t+r) 1 1 (1+t+r)):=
  (Lot.ap8 _ _ Dp).sub (Lot.ap8 _ _ Dp)
 let d (t:ℕ):Lot aqh (aqR 2 4 (ar7 t) 0 1 (aqg t)):=
  (Lot.ap8 _ _ Dp).sub (Lot.ap8 _ _ Dp)
 ((a.add b).add (Lot.aqd (fun t=>Lot.aqd (c t) 3) 2)).add (Lot.aqd d 4)
def aqJ:Lot aqi arK:=
 let a:Lot aqi (ap7 1 2 3 3 0 0 1 2 4 1 (arL 1)):=Lot.ap8 _ _ Dp
 let b (t r:ℕ):Lot aqi (ap7 3 4 3 3 (1+t+r) 6 6 2 4 (1+(2+t+2*r)) (arL 1)):=
  Lot.ap8 _ _ Dp
 let c (t:ℕ):Lot aqi (ap7 2 4 3 3 (ar7 t) 1 6 2 4 (1+aqN t) (arL 1)):=
  Lot.ap8 _ _ Dp
 (a.add (Lot.aqd (fun t=>Lot.aqd (b t) 3) 2)).add (Lot.aqd c 4)
end aaa.Biv
end
end
section
/-! Choose which coordinate is evaluated before extracting a residue class. -/
noncomputable section
namespace aaa.Biv
open Finset
open scoped Classical
variable{a b c d e f g h i j l m n p q r s t u v w:ℕ}
variable(δ:Bool)
def pt(i j:ℕ):Ray:=if δ then (j,i) else (i,j)
def aqq(n m:ℕ):=pick (pt δ n m).1 (pt δ n m).2
def move(i j:ℕ):=arl (pt δ i j).1 (pt δ i j).2
def arc(i j:ℕ):=geo (pt δ i j).1 (pt δ i j).2
def token(i j:ℕ):=apZ.aqH (pt δ i j).1 (pt δ i j).2
@[simp] theorem arQ (i j:ℕ):(token δ i j).val=move δ i j:=rfl
theorem aqu(n m i j:ℕ)(A:Series):
  aqq δ n m (move δ i j*A) =
   if i≤n∧j≤ m then aqq δ (n-i) (m-j) A else 0:=by
 cases δ<;>simp only[aqq,pt,move,Bool.false_eq_true,ite_false,ite_true,aq4,and_comm]
theorem ap4(h:0< i+j):arc δ i j*(1-move δ i j)=1:=
 aqz (by cases δ<;>simp[pt]<;>omega)
theorem aq2(hp:0<p)(n m d:ℕ):
  pick m n (geo p 0^(d+1)) =
   if n=0∧m%p=0 then arh d (m/p) else 0:=by
 have ht:apX p 0 m n (m+1):=Or.inl
  (lt_of_lt_of_le (Nat.lt_succ_self m) (Nat.le_mul_of_pos_left _ hp))
 rw[aqA (by omega),ard ht,sum_eq_single_of_mem (m/p) (mem_range.mpr
  (Nat.lt_succ_of_le (Nat.div_le_self _ _)))]
 · rw[aq9,zero_mul]
   have he:p*(m/p)=m↔m%p=0:=by
    have hm:=Nat.mod_add_div m p
    omega
   simp only[he,show 0=n↔n=0 from eq_comm,and_comm]
   split<;>simp
 intro u _ hu
 rw[aq9,ite_eq_right,mul_zero]
 rintro ⟨rfl,_⟩
 exact hu (Nat.mul_div_cancel_left _ hp).symm
theorem aqr(hp:0<p)(n m d:ℕ):
  aqq δ n m (arc δ 0 p^(d+1)) =
   if n=0∧m%p=0 then arh d (m/p) else 0:=by
 cases δ
 · exact aq8 hp _ _ _
 exact aq2 hp _ _ _
theorem aqs(n m:ℕ)(c:ℤ)(A:Series):
  aqq δ n m (c*A)=c*aqq δ n m A:=aq1 _ _ _ _
theorem ap3(hi:0< i)(j d n m:ℕ)(A:Series):
  aqq δ n m (arc δ i j^(d+1)*A) =
   ∑u∈range (n+1),arh d u*aqq δ n m (move δ (i*u) (j*u)*A):=by
 have hh:=Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (Nat.le_mul_of_pos_left (n+1) hi)
 cases δ
 · change pick n m (geo i j^(d+1)*A)=_
   rw[aqA (by omega)]
   exact ara (Or.inl hh) _ _
 change pick m n (geo j i^(d+1)*A)=_
 rw[aqA (by omega)]
 exact ara (Or.inr hh) _ _
end aaa.Biv
end
end
section
/-! Integer coefficients as pairs of naturals and a short convolution kernel. -/
noncomputable section
namespace aaa.Biv
open Finset
open scoped Classical
variable{a b c d e f g h i j l m n p q r s t u v w:ℕ}
abbrev apW:=ℕ×ℕ
def arR(c:apW):ℤ:=(c.1:ℤ)-c.2
def quiet:apW:=(0,0)
def aax(a b:apW):apW:=(a.1+b.1,a.2+b.2)
def invert(a:apW):apW:=(a.2,a.1)
def ap2(n:ℕ)(a:apW):apW:=(n*a.1,n*a.2)
@[simp] theorem arX:arR quiet=0:=rfl
@[simp] theorem arV (a b:apW):arR (aax a b)=arR a+arR b:=by
 simp only[arR,aax,Nat.cast_add]
 ring
@[simp] theorem arW (a:apW):arR (invert a)= -arR a:=by
 simp only[arR,invert]
 ring
@[simp] theorem arU (n:ℕ) (a:apW):arR (ap2 n a)=n*arR a:=by
 simp only[arR,ap2,Nat.cast_mul]
 ring
def aqb(d n:ℕ):ℕ:=
 match d with
 | 0=>1
 | 1=>n+1
 | 2=>(n+1)*(n+2)/2
 | 3=>(n+1)*(n+2)*(n+3)/6
 | 4=>(n+1)*(n+2)*(n+3)*(n+4)/24
 | 5=>(n+1)*(n+2)*(n+3)*(n+4)*(n+5)/120
 | _=>(n+1).ascFactorial d/d.factorial
theorem aqc(d n:ℕ):
  aqb d n=(n+1).ascFactorial d/d.factorial:=by
 by_cases h:d≤5
 · interval_cases d<;>norm_num[aqb,Nat.ascFactorial,Nat.factorial]<;>ring_nf
 · obtain⟨j,rfl⟩:=Nat.exists_eq_add_of_le' (show 6≤d by omega)
   rfl
theorem ari(d n:ℕ):(aqb d n:ℤ)=arh d n:=by
 rw[aqc]
 exact congrArg Nat.cast (Nat.choose_eq_asc_factorial_div_factorial n d).symm
def aqF(δ:Bool)(p:ℕ):List apW→apZ
 | []=>apZ.zero
 | x::xs=>(apZ.raw 0 0 x.1 x.2).add ((token δ 0 p).mul (aqF δ p xs))
def arY(d:ℕ):List apW→ℕ→apW
 | [],_=>quiet
 | x::xs,n=>aax (ap2 (aqb d n) x) (if n=0 then quiet else arY d xs (n-1))
theorem aqG(δ:Bool)(p:ℕ)(x:apW)(xs:List apW):
  (aqF δ p (x::xs)).val=(arR x:Series)+move δ 0 p*(aqF δ p xs).val:=by
 simp[aqF,arR]
end aaa.Biv
end
end
section
/-! Extract a coefficient from one residue class of a power of a geometric series. -/
noncomputable section
namespace aaa.Biv
open Finset
open scoped Classical
variable{a b c d e f g h i j l m n p q r s t u v w:ℕ}
theorem aqt(δ:Bool)(hp:0<p)(d n m:ℕ)(xs:List apW):
  aqq δ n m ((aqF δ p xs).val*arc δ 0 p^(d+1)) =
   if n=0∧m%p=0 then arR (arY d xs (m/p)) else 0:=by
 induction xs generalizing m with
 | nil=>
  simp only[aqF,apZ.val_zero,zero_mul,map_zero,arY,arX,ite_self]
 | cons x xs ih=>
  rw[aqG,add_mul,mul_assoc,map_add,aqs,aqr _ hp,aqu]
  by_cases hm:p≤ m
  · rw[ite_eq_left (show 0≤n∧p≤ m from ⟨Nat.zero_le _,hm⟩),Nat.sub_zero,ih]
    obtain⟨k,rfl⟩:=Nat.exists_eq_add_of_le hm
    rw[Nat.add_sub_cancel_left,Nat.add_mod_left,Nat.add_div_left _ hp]
    split
    · rw[arY,ite_eq_right (Nat.succ_ne_zero _),Nat.add_sub_cancel,arV,arU,ari]
      ring
    ring
  rw[ite_eq_right (show ¬(0≤n∧p≤m) by omega),Nat.div_eq_of_lt (by omega)]
  split
  · rw[arY,ite_eq_left rfl,arV,arX,arU,ari]
    ring
  ring
def arf(δ:Bool)(p:ℕ):List (List apW)→apZ
 | []=>apZ.zero
 | x::xs=>(aqF δ p x).add ((token δ 0 1).mul (arf δ p xs))
def arv(k:ℕ)(xs:List apW)(n:ℕ):apW:=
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
 | _,_,_=>arY k xs n
set_option maxHeartbeats 10000000 in
theorem arw(d n:ℕ)(xs:List apW):
  arv d xs n=arY d xs n:=by
 unfold arv
 split<;>rfl
def arS(d n:ℕ):List (List apW)→ℕ→apW
 | [],_=>quiet
 | x::_,0=>arv d x n
 | _::xs,t+1=>arS d n xs t
theorem arT(d n:ℕ){xs:List (List apW)}(h:xs.length≤t):
  arS d n xs t=quiet:=by
 induction xs generalizing t with
 | nil=>rw[arS]
 | cons x xs ih=>
  rw[List.length_cons] at h
  cases t with
  | zero=>omega
  | succ t=>rw[arS,ih (by omega)]
end aaa.Biv
end
end
section
/-! Select one residue bucket before evaluating the convolution. -/
noncomputable section
namespace aaa.Biv
open Finset
open scoped Classical
variable{a b c d e f g h i j l m n p q r s t u v w:ℕ}
variable{k:ℕ}
theorem aqw(δ:Bool)(hp:0<p)(d n:ℕ){xs:List (List apW)}
  (hx:xs.length≤p)(k:ℕ)(hr:r<p):
  aqq δ n (r+p*k) ((arf δ p xs).val*arc δ 0 p^(d+1)) =
   if n=0 then arR (arS d k xs r) else 0:=by
 induction xs generalizing r k with
 | nil=>
  simp only[arf,apZ.val_zero,zero_mul,map_zero,arS,arX,ite_self]
 | cons x xs ih=>
  rw[List.length_cons] at hx
  rw[arf,apZ.val_add,apZ.val_mul,arQ,add_mul,mul_assoc,map_add,aqt δ hp,
   aqu,Nat.sub_zero,Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt hr,Nat.zero_add,
   Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr]
  have hl:xs.length≤p:=by omega
  cases r with
  | zero=>
   rw[arS,arw]
   simp only[and_true,zero_add]
   cases k with
   | zero=>
    simp
   | succ k=>
    have hh:1≤p*(k+1):=by rw[Nat.mul_succ];omega
    rw[ite_eq_left (show 0≤n∧1≤p*(k+1) from ⟨Nat.zero_le _,hh⟩),
     show p*(k+1)-1=p-1+p*k by rw[Nat.mul_succ];omega,
     ih hl k (show p-1<p by omega),arT _ _ (show xs.length≤p-1 by omega),
     arX,ite_self,add_zero]
  | succ r=>
   rw[ite_eq_right (show ¬(n=0∧r+1=0) by omega),zero_add,
    ite_eq_left (show 0≤n∧1≤r+1+p*k by omega),
    show r+1+p*k-1=r+p*k by omega,ih hl k (by omega),arS]
theorem aqv(δ:Bool)(hp:0<p)(d n m:ℕ){xs:List (List apW)}
  (hx:xs.length≤p):
  aqq δ n m ((arf δ p xs).val*arc δ 0 p^(d+1)) =
   if n=0 then arR (arS d (m/p) xs (m%p)) else 0:=by
 have hh:=aqw δ hp d n hx (m/p) (Nat.mod_lt m hp)
 rw[Nat.mod_add_div] at hh
 exact hh
end aaa.Biv
end
end
end
