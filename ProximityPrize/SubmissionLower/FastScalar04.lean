import Mathlib.Data.Nat.Choose.Sum
import Mathlib.RingTheory.PowerSeries.Basic
import ProximityPrize.SubmissionLower.Arc006
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 60000
section
section
set_option autoImplicit false
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w:ℕ}
abbrev Series:=PowerSeries (PowerSeries ℤ)
def pick (i j:ℕ):Series →+ℤ:=
  (PowerSeries.coeff (R:=ℤ) j).toAddMonoidHom.comp
    (PowerSeries.coeff (R:=PowerSeries ℤ) i).toAddMonoidHom
theorem separate {A B:Series} (h: ∀ i j,pick i j A=pick i j B):A=B:=
  PowerSeries.ext fun i=> PowerSeries.ext fun j=> h i j
def build (f:ℕ→ℕ→ℤ):Series:=PowerSeries.mk fun i=> PowerSeries.mk (f i)
theorem q177 (i j:ℕ) (f:ℕ→ℕ→ℤ):pick i j (build f)=f i j:=by
  simp [build,pick]
theorem q675 (i j:ℕ):pick i j 1=if i=0∧j=0 then 1 else 0:=by
  simp only [pick,AddMonoidHom.comp_apply,LinearMap.toAddMonoidHom_coe,
    PowerSeries.coeff_one]
  split_ifs <;> simp_all [PowerSeries.coeff_one]
def rune (i j:ℕ):Series:=
  (PowerSeries.X:Series)^i*PowerSeries.C ((PowerSeries.X:PowerSeries ℤ)^j)
@[simp] theorem rune_zero:rune 0 0=1:=by simp [rune]
theorem q36 (i j n m:ℕ) :
    rune i j*rune n m=rune (i+n) (j+m):=by
  simp only [rune,pow_add,map_mul]
  ring
theorem q372 (i j n:ℕ):rune i j ^ n=rune (i*n) (j*n):=by
  simp only [rune,mul_pow,map_pow,pow_mul]
theorem q52 (i j n m:ℕ) (A:Series) :
    pick n m (rune i j*A)=if i≤n∧j≤m then pick (n-i) (m-j) A else 0:=by
  change PowerSeries.coeff m (PowerSeries.coeff n (rune i j*A))=_
  rw [rune,mul_assoc,PowerSeries.coeff_X_pow_mul']
  split
  · rw [PowerSeries.coeff_C_mul,PowerSeries.coeff_X_pow_mul']
    split_ifs <;> first | rfl | omega
  rw [map_zero,if_neg (by omega)]
theorem q53 (i j n m:ℕ) :
    pick n m (rune i j)=if i=n∧j=m then 1 else 0:=by
  rw [←mul_one (rune i j),q52,q675]
  split_ifs <;> first | rfl | omega
theorem q25 (i j:ℕ) (x:ℤ) (A:Series) :
    pick i j (x*A)=x*pick i j A:=by
  change PowerSeries.coeff j (PowerSeries.coeff i ((x:Series)*A))=_
  rw [PowerSeries.coeff_intCast_mul,PowerSeries.coeff_intCast_mul]
  rfl
end Aster71.Biv
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w:ℕ}
variable {ι:Type}
theorem q645 (S:Finset ι) (f:ι→ℕ) (v:ι→ℤ) (V:ℕ→Series)
    (hh: ∀ x∈S,f x< n)
    (hw: ∑ x∈S,(v x).natAbs< b)
    (hz: ∑ x∈S,v x*(b:ℤ)^f x=0) :
    ∑ x∈S,(v x:Series)*V (f x)=0:=by
  induction n generalizing S f V with
  | zero =>
    exact sum_eq_zero fun x hx=> (Nat.not_lt_zero _ (hh x hx)).elim
  | succ n ih =>
    let A:=S.filter fun x=> f x=0
    let B:=S.filter fun x=> ¬f x=0
    have hs {G:Type} [AddCommMonoid G] (g:ι→G) :
        ∑ x∈S,g x=(∑ x∈A,g x)+ ∑ x∈B,g x:=
      (sum_filter_add_sum_filter_not _ (fun x=> f x=0) _).symm
    have hw':=hw
    rw [hs] at hw'
    have he: ∑ x∈A,v x*(b:ℤ)^f x= ∑ x∈A,v x:=by
      refine sum_congr rfl fun x hx=> ?_
      rw [(mem_filter.mp hx).2,pow_zero,mul_one]
    have hn: ∑ x∈B,v x*(b:ℤ)^f x =
        (∑ x∈B,v x*(b:ℤ)^(f x-1))*b:=by
      rw [sum_mul]
      refine sum_congr rfl fun x hx=> ?_
      rw [mul_assoc,←pow_succ,Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (mem_filter.mp hx).2)]
    rw [hs,he,hn] at hz
    have ha: ∑ x∈A,v x=0:=by
      apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (d:=(b:ℤ))
      · rw [eq_neg_of_add_eq_zero_left hz]
        exact dvd_neg.mpr (dvd_mul_left _ _)
      exact lt_of_le_of_lt (Int.natAbs_sum_le A v) (show ∑ x∈A,(v x).natAbs< b by omega)
    rw [ha,zero_add,mul_eq_zero] at hz
    have hb:=hz.resolve_right (by omega)
    have ha': ∑ x∈A,(v x:Series)*V (f x)=0:=by
      calc
        _=((∑ x∈A,v x:ℤ):Series)*V 0:=by
          rw [Int.cast_sum,sum_mul]
          refine sum_congr rfl fun x hx=> ?_
          rw [(mem_filter.mp hx).2]
        _=0:=by rw [ha,Int.cast_zero,zero_mul]
    rw [hs,ha',zero_add]
    have hb':=ih B (fun x=> f x-1) (fun t=> V (t+1))
      (fun x hx=> by
        obtain ⟨hs,hf⟩:=mem_filter.mp hx
        have:=hh x hs
        omega) (by omega) hb
    apply Eq.trans _ hb'
    refine sum_congr rfl fun x hx=> ?_
    rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (mem_filter.mp hx).2)]
end Aster71.Biv
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w:ℕ}
structure Seal where
  p:ℕ
  q:ℕ
  deg:ℕ
  weight:ℕ
def radix:ℕ:=2^48
def mark (i j:ℕ):=i+80*j
def Seal.code (s:Seal):ℤ:=(s.p:ℤ)-s.q
def Seal.atom (i j p q:ℕ):Seal:=
  ⟨p*radix^mark i j,q*radix^mark i j,i,p+q⟩
def Seal.add (s t:Seal):Seal:=
  ⟨s.p+t.p,s.q+t.q,max s.deg t.deg,s.weight+t.weight⟩
def Seal.mul (s t:Seal):Seal:=
  ⟨s.p*t.p+s.q*t.q,s.p*t.q+s.q*t.p,s.deg+t.deg,s.weight*t.weight⟩
def Seal.neg (s:Seal):Seal:=⟨s.q,s.p,s.deg,s.weight⟩
def Seal.good (s:Seal):Bool:=s.p==s.q && s.deg<80 && s.weight<radix
def Models (s:Seal) (A:Series):Prop:=
  ∃ (ι:Type) (_:Fintype ι) (v:ι→ℤ) (f g:ι→ℕ),
    (∀ x,f x≤s.deg)∧(∑ x,(v x).natAbs≤s.weight) ∧
    (∑ x,v x*(radix:ℤ)^mark (f x) (g x)=s.code) ∧
    (∑ x,(v x:Series)*rune (f x) (g x)=A)
theorem Models.sound {s:Seal} {A:Series} (h:Models s A) (hs:s.good=true):A=0:=by
  obtain ⟨ι,I,v,f,g,hd,hw,hv,ha⟩:=h
  let:Fintype ι:=I
  simp only [Seal.good,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hs
  obtain ⟨⟨hp,hd'⟩,hw'⟩:=hs
  rw [Seal.code,hp,sub_self] at hv
  let e (x:ι):=mark (f x) (g x)
  let V (n:ℕ):=rune (n%80) (n/80)
  have hh (x:ι) (_:x∈univ):e x< univ.sup e+1:=
    Nat.lt_succ_of_le (le_sup (f:=e) (mem_univ x))
  have ht:=q645 univ e v V hh (hw.trans_lt hw') hv
  rw [←ha]
  apply Eq.trans _ ht
  refine sum_congr rfl fun x _=> ?_
  have:=hd x
  simp only [V,e,mark,show (f x+80*g x)%80=f x by omega,show (f x+80*g x)/80=g x by omega]
theorem Models.atom (i j p q:ℕ) :
    Models (Seal.atom i j p q) (((p:Series)-q)*rune i j):=by
  refine ⟨Unit,inferInstance,fun _=> (p:ℤ)-q,fun _=> i,fun _=> j,fun _=> le_rfl,?_,?_,?_⟩
  · simp only [Fintype.sum_unique,Seal.atom];omega
  · simp only [Fintype.sum_unique,Seal.atom,Seal.code,Nat.cast_mul,Nat.cast_pow]
    ring
  simp
end Aster71.Biv
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w:ℕ}
variable {x y:Seal} {A B:Series}
theorem Models.add (h:Models x A) (k:Models y B):Models (x.add y) (A+B):=by
  obtain ⟨I,_,a,f,g,ha,wa,ca,ea⟩:=h
  obtain ⟨J,_,b,p,q,hb,wb,cb,eb⟩:=k
  refine ⟨I ⊕ J,inferInstance,Sum.elim a b,Sum.elim f p,Sum.elim g q,?_,?_,?_,?_⟩
  · intro i
    cases i with
    | inl i=> exact le_max_of_le_left (ha i)
    | inr i=> exact le_max_of_le_right (hb i)
  · rw [Fintype.sum_sum_type]
    exact Nat.add_le_add wa wb
  · simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,ca,cb,Seal.code,Seal.add,
      Nat.cast_add]
    ring
  simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,ea,eb]
theorem Models.neg (h:Models x A):Models x.neg (-A):=by
  obtain ⟨I,_,a,f,g,ha,wa,ca,ea⟩:=h
  refine ⟨I,inferInstance,fun i=> -a i,f,g,ha,?_,?_,?_⟩
  · simpa only [Int.natAbs_neg,Seal.neg] using wa
  · simp only [neg_mul,sum_neg_distrib,ca,Seal.code,Seal.neg]
    ring
  simp only [Int.cast_neg,neg_mul,sum_neg_distrib,ea]
theorem Models.mul (h:Models x A) (k:Models y B):Models (x.mul y) (A*B):=by
  obtain ⟨I,_,a,f,g,ha,wa,ca,ea⟩:=h
  obtain ⟨J,_,b,p,q,hb,wb,cb,eb⟩:=k
  refine ⟨I × J,inferInstance,fun z=> a z.1*b z.2,fun z=> f z.1+p z.2,fun z=> g z.1+q z.2,
    fun _=> Nat.add_le_add (ha _) (hb _),?_,?_,?_⟩
  · simp only [Fintype.sum_prod_type,Int.natAbs_mul,←mul_sum,←sum_mul]
    exact Nat.mul_le_mul wa wb
  · have hp:(x.mul y).code=x.code*y.code:=by
      simp only [Seal.mul,Seal.code,Nat.cast_add,Nat.cast_mul]
      ring
    rw [hp,←ca,←cb,sum_mul_sum,Fintype.sum_prod_type]
    refine sum_congr rfl fun i _=> sum_congr rfl fun j _=> ?_
    rw [show mark (f i+p j) (g i+q j)=mark (f i) (g i)+mark (p j) (q j) by unfold mark;omega,
      pow_add]
    ring
  rw [←ea,←eb,sum_mul_sum,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _=> sum_congr rfl fun j _=> ?_
  rw [Int.cast_mul,←q36]
  ring
end Aster71.Biv
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w:ℕ}
structure Stamp where
  sigil:Seal
  val:Series
  checked:Models sigil val
namespace Stamp
def raw (i j p q:ℕ):Stamp:=⟨_,_,Models.atom i j p q⟩
def lone (i j:ℕ):Stamp:=
  ⟨Seal.atom i j 1 0,rune i j,by simpa using Models.atom i j 1 0⟩
def zero:Stamp:=
  ⟨Seal.atom 0 0 0 0,0,by simpa using Models.atom 0 0 0 0⟩
def one:Stamp:=
  ⟨Seal.atom 0 0 1 0,1,by simpa using Models.atom 0 0 1 0⟩
def add (x y:Stamp):Stamp:=⟨_,_,x.checked.add y.checked⟩
def mul (x y:Stamp):Stamp:=⟨_,_,x.checked.mul y.checked⟩
def neg (x:Stamp):Stamp:=⟨_,_,x.checked.neg⟩
def sub (x y:Stamp):Stamp:=x.add y.neg
def pow (x:Stamp):ℕ→Stamp
  | 0=> one
  | n+1=> (x.pow n).mul x
@[simp] theorem val_raw (i j p q:ℕ) :
    (raw i j p q).val=((p:Series)-q)*rune i j:=rfl
@[simp] theorem val_lone (i j:ℕ):(lone i j).val=rune i j:=rfl
@[simp] theorem val_zero:zero.val=0:=rfl
@[simp] theorem val_one:one.val=1:=rfl
@[simp] theorem val_add (x y:Stamp):(x.add y).val=x.val+y.val:=rfl
@[simp] theorem val_mul (x y:Stamp):(x.mul y).val=x.val*y.val:=rfl
@[simp] theorem val_neg (x:Stamp):x.neg.val= -x.val:=rfl
@[simp] theorem val_sub (x y:Stamp):(x.sub y).val=x.val-y.val:=by
  rw [sub,val_add,val_neg,sub_eq_add_neg]
@[simp] theorem val_pow (x:Stamp) (n:ℕ):(x.pow n).val=x.val^n:=by
  induction n with
  | zero=> rw [pow,val_one,pow_zero]
  | succ n ih=> rw [pow,val_mul,ih,pow_succ]
theorem eq {x y:Stamp} (h:(x.sub y).sigil.good=true):x.val=y.val:=
  sub_eq_zero.mp ((val_sub x y).symm.trans ((x.sub y).checked.sound h))
def total {ι:Type} (f:ι→Stamp):List ι→Stamp
  | []=> zero
  | i::is=> (f i).add (total f is)
def group {ι:Type} (f:ι→Stamp):List ι→Stamp
  | []=> one
  | i::is=> (f i).mul (group f is)
def diff (i j:ℕ):Stamp:=one.sub (lone i j)
@[simp] theorem val_diff (i j:ℕ):(diff i j).val=1-rune i j:=val_sub _ _
end Stamp
end Aster71.Biv
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w:ℕ}
def strand (i j:ℕ) (v:ℕ→ℤ):Series:=
  build fun n m=> ∑ t∈range (n+m+1),v t*pick n m (rune (i*t) (j*t))
def Past (i j n m T:ℕ):Prop:=n< i*T∨m< j*T
theorem Past.bound (h:Past i j n m t) (hu:t≤u):Past i j n m u:=
  h.imp (fun h=> lt_of_lt_of_le h (Nat.mul_le_mul_left i hu))
    (fun h=> lt_of_lt_of_le h (Nat.mul_le_mul_left j hu))
theorem Past.smaller (h:Past i j n m t) (ha:a≤n) (hb:b≤m):Past i j a b t:=
  h.imp (fun h=> lt_of_le_of_lt ha h) (fun h=> lt_of_le_of_lt hb h)
theorem Past.edge (h:0< i+j) (n m:ℕ):Past i j n m (n+m+1):=by
  rcases (show 1≤ i∨1≤j by omega) with hi|hj
  · exact Or.inl (lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_left _ hi))
  exact Or.inr (lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_left _ hj))
theorem picked (hp:Past i j n m t) (v:ℕ→ℤ) :
    pick n m (strand i j v) =
      ∑ u∈range t,v u*pick n m (rune (i*u) (j*u)):=by
  rw [strand,q177]
  have he (a b:ℕ) (ha:Past i j n m a) (hab:a≤b) :
      ∑ u∈range a,v u*pick n m (rune (i*u) (j*u)) =
        ∑ u∈range b,v u*pick n m (rune (i*u) (j*u)):=by
    refine sum_subset (range_mono hab) fun u _ hu=> ?_
    rw [mem_range] at hu
    have hz:=ha.bound (le_of_not_gt hu)
    rw [q53,ite_eq_right (by unfold Past at hz;omega),mul_zero]
  rcases le_total (n+m+1) t with hh|hh
  · apply he _ _ _ hh
    refine Past.edge ?_ _ _
    by_contra! hu
    obtain ⟨rfl,rfl⟩:i=0∧j=0:=by omega
    simp [Past] at hp
  exact (he _ _ hp hh).symm
theorem q267 (n m:ℕ) (A B:Series) :
    pick n m (A*B)= ∑ p∈antidiagonal n,∑ q∈antidiagonal m,
      pick p.1 q.1 A*pick p.2 q.2 B:=by
  simp only [pick,AddMonoidHom.comp_apply,LinearMap.toAddMonoidHom_coe,PowerSeries.coeff_mul,map_sum]
theorem q265 {A B:Series} (h: ∀ a≤n,∀ b≤m,pick a b A=pick a b B) (C:Series) :
    pick n m (A*C)=pick n m (B*C):=by
  rw [q267,q267]
  refine sum_congr rfl fun p hp=> sum_congr rfl fun q hq=> ?_
  rw [h _ (Nat.le.intro (mem_antidiagonal.mp hp)) _ (Nat.le.intro (mem_antidiagonal.mp hq))]
theorem q179 (hp:Past i j n m t) (v:ℕ→ℤ) (A:Series) :
    pick n m (strand i j v*A) =
      ∑ u∈range t,v u*pick n m (rune (i*u) (j*u)*A):=by
  let B:= ∑ u∈range t,(v u:Series)*rune (i*u) (j*u)
  have he: ∀ a≤n,∀ b≤m,pick a b (strand i j v)=pick a b B:=by
    intro a ha b hb
    rw [picked (hp.smaller ha hb)]
    simp only [B,map_sum,q25]
  rw [q265 he]
  simp only [B,sum_mul,map_sum,mul_assoc,q25]
end Aster71.Biv
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w:ℕ}
def geo (i j:ℕ):Series:=strand i j (fun _=> 1)
theorem q39 (h:0< i+j) (v:ℕ→ℤ) :
    strand i j v=(v 0:Series)+strand i j (fun t=> v (t+1))*rune i j:=by
  apply separate
  intro n m
  have hp:=Past.edge h n m
  rw [picked (hp.bound (Nat.le_succ _)),map_add,q179 hp,sum_range_succ',add_comm]
  simp only [Nat.mul_add,mul_one,mul_zero,rune_zero,q36]
  rw [←mul_one (v 0:Series),q25]
theorem q54 (i j:ℕ) (v w:ℕ→ℤ) :
    strand i j (fun t=> v t+w t)=strand i j v+strand i j w:=by
  apply separate
  intro n m
  simp only [map_add,strand,q177,add_mul,sum_add_distrib]
theorem q139 (i j:ℕ) (v:ℕ→ℤ) (x:ℤ) :
    strand i j (fun t=> x*v t)=(x:Series)*strand i j v:=by
  apply separate
  intro n m
  simp only [q25,strand,q177,mul_assoc,mul_sum]
theorem geo_inv (h:0< i+j):geo i j*(1-rune i j)=1:=by
  have he:=q39 h (fun _=> 1)
  rw [Int.cast_one] at he
  rw [mul_sub,mul_one]
  exact sub_eq_iff_eq_add.mpr he
end Aster71.Biv
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w:ℕ}
abbrev Ray:=ℕ × ℕ
def denominator (D:List Ray):=Stamp.group (fun p=> Stamp.diff p.1 p.2) D
def basket:List Ray→Series
  | []=> 1
  | t ::ts=> geo t.1 t.2*basket ts
def cover (D:List Ray):List Ray→Bool
  | []=> true
  | t::ts=> 0<t.1+t.2 && decide (t∈D) && cover (D.erase t) ts
def leftover (D:List Ray):List Ray→List Ray
  | []=> D
  | t::ts=> leftover (D.erase t) ts
theorem q175 (p:Ray) (D:List Ray) :
    (denominator (p::D)).val=(1-rune p.1 p.2)*(denominator D).val:=by
  simp [denominator,Stamp.group]
theorem q644 {D:List Ray} {p:Ray} (h:p∈D) :
    (denominator D).val=(1-rune p.1 p.2)*(denominator (D.erase p)).val:=by
  induction D with
  | nil=> contradiction
  | cons q D ih =>
    by_cases hp:p=q
    · subst q
      rw [List.erase_cons_head,q175]
    rw [List.erase_cons_tail (by simpa using Ne.symm hp),q175,q175 q,
      ih ((List.mem_cons.mp h).resolve_left hp)]
    ring
theorem q367 {D T:List Ray} (h:cover D T=true) :
    basket T*(denominator D).val=(denominator (leftover D T)).val:=by
  induction T generalizing D with
  | nil=> rw [basket,one_mul,leftover]
  | cons p T ih =>
    simp only [cover,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [basket,leftover,q644 h.1.2,←ih h.2]
    calc
      _=geo p.1 p.2*(1-rune p.1 p.2) *
          (basket T*(denominator (D.erase p)).val):=by ring
      _=_:=by rw [geo_inv h.1.1,one_mul]
theorem q366 {D:List Ray} (h:D.all (fun p=> decide (0<p.1+p.2))=true) :
    basket D*(denominator D).val=1:=by
  induction D with
  | nil=> rw [basket,denominator,Stamp.group,Stamp.val_one,one_mul]
  | cons p D ih =>
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [basket,q175,mul_mul_mul_comm,geo_inv h.1,ih h.2,mul_one]
end Aster71.Biv
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w:ℕ}
def rise (p n:ℕ):ℤ:=(n+p).choose p
theorem q679 (p:ℕ):rise p 0=1:=by simp [rise]
theorem q680 (p n:ℕ):rise (p+1) (n+1)=rise (p+1) n+rise p (n+1):=by
  unfold rise
  rw [←Nat.add_assoc,Nat.choose_succ_succ',show n+(p+1)=n+1+p by omega,Nat.cast_add]
  ring
theorem q683 (h:0< i+j) (p:ℕ) :
    strand i j (rise (p+1))*(1-rune i j)=strand i j (rise p):=by
  have ha:=q39 h (rise (p+1))
  have hb:=q39 h (rise p)
  rw [q679,Int.cast_one] at ha hb
  simp only [q680,q54] at ha
  rw [mul_sub,mul_one,hb]
  rw [sub_eq_iff_eq_add]
  exact ha.trans (by ring)
theorem geo_pow (h:0< i+j) (p:ℕ) :
    geo i j ^ (p+1)=strand i j (rise p):=by
  induction p with
  | zero =>
    rw [pow_one,geo]
    simp [show rise 0=fun _=> (1:ℤ) by ext n;simp [rise]]
  | succ p ih =>
    rw [pow_succ,ih,←q683 h p,mul_assoc,mul_comm (1-rune i j),geo_inv h,mul_one]
theorem q371 (hp:0< p) (n m d:ℕ) :
    pick n m (geo 0 p ^ (d+1)) =
      if n=0∧m%p=0 then rise d (m/p) else 0:=by
  have ht:Past 0 p n m (m+1):=Or.inr
    (lt_of_lt_of_le (Nat.lt_succ_self m) (Nat.le_mul_of_pos_left _ hp))
  rw [geo_pow (by omega),picked ht,sum_eq_single_of_mem (m/p) (mem_range.mpr
    (Nat.lt_succ_of_le (Nat.div_le_self _ _)))]
  · rw [q53,zero_mul]
    have he:p*(m/p)=m↔m%p=0:=by
      have hm:=Nat.mod_add_div m p
      omega
    simp only [he,show 0=n↔n=0 from eq_comm]
    split <;> simp
  intro u _ hu
  rw [q53,ite_eq_right,mul_zero]
  rintro ⟨_,rfl⟩
  exact hu (Nat.mul_div_cancel_left _ hp).symm
end Aster71.Biv
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w:ℕ}
def Agree (w:ℕ) (A B:Series):= ∀ n≤w,∀ m,pick n m A=pick n m B
theorem Agree.mul {A B C D:Series} (h:Agree w A B) (g:Agree w C D) :
    Agree w (A*C) (B*D):=by
  intro n hn m
  rw [q265 (fun a ha b _=> h a (ha.trans hn) b),mul_comm B,mul_comm B D]
  exact q265 (fun a ha b _=> g a (ha.trans hn) b) B
theorem Agree.self (w:ℕ) (A:Series):Agree w A A:=by
  intro _ _ _
  rfl
def partialGeo (w i j:ℕ):= ∑ u∈range (w+1),rune (i*u) (j*u)
theorem q137 (hi:0< i) (w j:ℕ):Agree w (geo i j) (partialGeo w i j):=by
  intro n hn m
  have hp:Past i j n m (w+1):=
    Or.inl (lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_left (w+1) hi))
  simp only [geo,picked hp,one_mul,partialGeo,map_sum]
abbrev Cell:=ℕ × ℕ × ℕ × ℕ
def high (x:Cell) (i j k l:ℕ):=i*x.1+j*x.2.1+k*x.2.2.1+l*x.2.2.2
def cube (w:ℕ):Finset Cell:=
  let A:=range (w+1)
  A ×ˢ A ×ˢ A ×ˢ A
def face (w a i j k l:ℕ):=(cube w).filter fun x=> a+high x i j k l=w
variable {k:ℕ}
theorem q98 (hi:0< i) (hj:0<j) (hk:0<k) (hl:0<l) {x:Cell} :
    x∈face w a i j k l↔a+high x i j k l=w:=by
  simp only [face,mem_filter,cube,mem_product,mem_range,high]
  have h₁:=Nat.le_mul_of_pos_left x.1 hi
  have h₂:=Nat.le_mul_of_pos_left x.2.1 hj
  have h₃:=Nat.le_mul_of_pos_left x.2.2.1 hk
  have h₄:=Nat.le_mul_of_pos_left x.2.2.2 hl
  omega
def beam (i j k l a r s t u b:ℕ) (A:Series):=
  geo i r*geo j s*geo k t*geo l u*rune a b*A
theorem q669 (hi:0< i) (hj:0<j) (hk:0<k) (hl:0<l)
    (w m a b r s t u:ℕ) (A:Series) :
    pick w m (beam i j k l a r s t u b A) =
      ∑ x∈cube w,pick w m (rune (high x i j k l+a) (high x r s t u+b)*A):=by
  have hh:=(((((q137 hi w r).mul (q137 hj w s)).mul
    (q137 hk w t)).mul (q137 hl w u)).mul (Agree.self w (rune a b))).mul
      (Agree.self w A)
  rw [beam,hh w le_rfl]
  have rev (a b c d:Series):a*b*c*d=d*c*b*a:=by ring
  rw [rev (partialGeo w i r) (partialGeo w j s) (partialGeo w k t) (partialGeo w l u)]
  simp only [partialGeo,sum_mul,mul_sum,map_sum,cube,sum_product,high,q36]
  refine sum_congr rfl fun _ _=> sum_congr rfl fun _ _=> sum_congr rfl fun _ _=> sum_congr rfl fun _ _=> ?_
  apply congrArg (pick w m)
  apply congrArg (·*A)
  apply congrArg₂ rune <;> ac_rfl
end Aster71.Biv
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w:ℕ}
def Thin (A:Series):= ∀ n m,n≠0→pick n m A=0
theorem Thin.rune0 (j:ℕ):Thin (rune 0 j):=by
  intro n m hn
  rw [q53,ite_eq_right (by omega)]
theorem Thin.geo0 (j:ℕ):Thin (geo 0 j):=by
  intro n m hn
  rw [geo,strand,q177]
  refine sum_eq_zero fun t _=> ?_
  rw [Nat.zero_mul,rune0 _ n m hn,mul_zero]
theorem Thin.mul {A B:Series} (h:Thin A) (g:Thin B):Thin (A*B):=by
  intro n m hn
  rw [q267]
  refine sum_eq_zero fun p hp=> sum_eq_zero fun q _=> ?_
  by_cases he:p.1=0
  · have hh:=mem_antidiagonal.mp hp
    rw [g _ _ (by omega),mul_zero]
  rw [h _ _ he,zero_mul]
theorem Thin.pow {A:Series} (h:Thin A) (t:ℕ):Thin (A^t):=by
  induction t with
  | zero=> rw [pow_zero,←rune_zero]; exact rune0 _
  | succ t ih=> rw [pow_succ]; exact ih.mul h
def grab (m:ℕ) (A:Series) (u:ℕ):=pick 0 m (rune 0 u*A)
theorem Thin.read {A:Series} (h:Thin A) (w m i j:ℕ) :
    pick w m (rune i j*A)=if i=w then grab m A j else 0:=by
  rw [grab,q52,q52]
  split_ifs <;> first | rfl | omega | rw [h _ _ (by omega)] | simp_all
variable {k:ℕ}
theorem q178 (hi:0< i) (hj:0<j) (hk:0<k) (hl:0<l)
    (w m a b r s t u:ℕ) {A:Series} (h:Thin A) :
    pick w m (beam i j k l a r s t u b A) =
      ∑ x∈face w a i j k l,grab m A (b+high x r s t u):=by
  rw [q669 hi hj hk hl,face,sum_filter]
  refine sum_congr rfl fun x _=> ?_
  rw [h.read,add_comm (high x i j k l),add_comm (high x r s t u)]
end Aster71.Biv
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w:ℕ}
def unitFee:=rune 0 1*geo 0 1^2
def tent (s:ℕ):=geo 0 s*unitFee
theorem q180 (s:ℕ):Thin (tent s):=
  (Thin.geo0 _).mul ((Thin.rune0 _).mul ((Thin.geo0 _).pow _))
theorem q688 (m:ℕ):pick 0 m unitFee=(m:ℤ):=by
  rw [unitFee,q52]
  split
  · rw [q371 (d:=1) (by decide)]
    simp only [Nat.sub_self,Nat.mod_one,and_self,ite_true,Nat.div_one,rise,Nat.choose_one_right]
    omega
  omega
theorem q655 (m u:ℕ):grab m unitFee u=((m-u:ℕ):ℤ):=by
  rw [grab,q52]
  split
  · exact q688 _
  omega
theorem q370 (m u s:ℕ):grab m (tent s) u=pick 0 (m-u) (tent s):=by
  rw [grab,q52]
  split
  · rfl
  rw [show m-u=0 by omega]
  unfold tent unitFee
  rw [mul_left_comm,q52,ite_eq_right (by decide)]
theorem q686 (hs:0<s) (m u:ℕ) :
    grab m (tent s) u=((m-u:ℕ):ℤ)+grab m (tent s) (u+s):=by
  have he:rune 0 u*tent s=rune 0 u*unitFee+rune 0 (u+s)*tent s:=by
    rw [show rune 0 (u+s)=rune 0 u*rune 0 s by rw [q36],tent]
    have h:=geo_inv (show 0<0+s by omega)
    calc
      _=rune 0 u*(geo 0 s*(1-rune 0 s))*unitFee+
          rune 0 u*rune 0 s*(geo 0 s*unitFee):=by ring
      _=_:=by rw [h,mul_one]
  rw [←q655,grab,grab,grab,he,map_add]
theorem q374 (hs:0<s) (m u n:ℕ) :
    ∑ a∈range n,((m-(u+s*a):ℕ):ℤ) =
      grab m (tent s) u - grab m (tent s) (u+s*n):=by
  induction n with
  | zero=> simp
  | succ n ih =>
    rw [sum_range_succ,ih,Nat.mul_succ,←Nat.add_assoc,q686 hs m (u+s*n)]
    ring
end Aster71.Biv
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w:ℕ}
def sheets (w:ℕ):=face w 0 1 2 3 1
theorem q29:(b,c,d,s)∈sheets w↔b+2*c+3*d+s=w:=by
  rw [sheets,q98 (by decide) (by decide) (by decide) (by decide)]
  simp [high]
def discount (x:Cell):=
  let b:=x.1
  let c:=x.2.1
  let s:=x.2.2.2
  min (3*s) (min (s+b+c) ((6*s+3*b)/4))
def lag (x:Cell):=x.2.1+2*x.2.2.1+x.2.2.2+discount x
def wedgeA (w:ℕ):=(sheets w).filter fun x=> 2*x.2.2.2≤x.1
def wedgeB (w:ℕ):=(sheets w).filter fun x=> x.1+4*x.2.1< 2*x.2.2.2
def wedgeC (w:ℕ):=(sheets w).filter fun x=> x.1< 2*x.2.2.2∧2*x.2.2.2≤x.1+4*x.2.1
def tagB (x:Cell):=(2*x.2.2.2-x.1-4*x.2.1-1)/2%3
def tagC (x:Cell):=(2*x.2.2.2-x.1-1)%4
def edgeB (w t r:ℕ):=((wedgeB w).filter fun x=> x.1%2=t).filter fun x=> tagB x=r
def edgeC (w t:ℕ):=(wedgeC w).filter fun x=> tagC x=t
theorem q269 (A:Finset Cell) (f:Cell→ℤ) (tag:Cell→ℕ)
    (h: ∀ x,tag x< n) :
    ∑ x∈A,f x= ∑ i∈range n,∑ x∈A.filter (fun x=> tag x=i),f x:=by
  simp only [sum_filter]
  rw [sum_comm (s:=range n)]
  refine sum_congr rfl fun x _=> ?_
  rw [sum_ite_eq,ite_eq_left (mem_range.mpr (h x))]
theorem q682 (w:ℕ) (F:Cell→ℤ) :
    ∑ x∈sheets w,F x=(∑ x∈wedgeA w,F x) +
      (∑ t∈range 2,∑ r∈range 3,∑ x∈edgeB w t r,F x) +
      ∑ t∈range 4,∑ x∈edgeC w t,F x:=by
  have hb: ∑ x∈wedgeB w,F x =
      ∑ t∈range 2,∑ r∈range 3,∑ x∈edgeB w t r,F x:=by
    rw [q269 (wedgeB w) F (fun x=> x.1%2) (show ∀ x:Cell,x.1%2<2 by intros;omega)]
    refine sum_congr rfl fun t _=> ?_
    exact q269 _ _ tagB (show ∀ x,tagB x<3 by intro x;unfold tagB;omega)
  have hc: ∑ x∈wedgeC w,F x= ∑ t∈range 4,∑ x∈edgeC w t,F x:=
    q269 _ _ tagC (show ∀ x,tagC x<4 by intro x;unfold tagC;omega)
  rw [←hb,←hc,wedgeA,wedgeB,wedgeC,sum_filter,sum_filter,sum_filter,←sum_add_distrib,
    ←sum_add_distrib]
  refine sum_congr rfl fun x _=> ?_
  split_ifs <;> first | omega | simp
end Aster71.Biv
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w:ℕ}
def outA (x:Cell):Cell:=(x.1+2*x.2.2.2,x.2.1,x.2.2.1,x.2.2.2)
def inA (x:Cell):Cell:=(x.1-2*x.2.2.2,x.2.1,x.2.2.1,x.2.2.2)
theorem sum_A (w:ℕ) (F:ℕ→ℕ→ℤ) :
    ∑ x∈wedgeA w,F (discount x) (lag x) =
      ∑ x∈face w 0 1 2 3 3,F (high x 0 0 0 3) (high x 0 1 2 4):=by
  symm
  refine sum_nbij' outA inA ?_ ?_ ?_ ?_ ?_
  all_goals
    rintro ⟨i,c,d,s⟩ h
    simp only [outA,inA,wedgeA,lag,discount,mem_filter,q29,
      q98 (by decide:0< 1) (by decide:0< 2) (by decide:0< 3) (by decide:0< 3),
      high,Prod.mk.injEq,and_true,true_and] at *
    first | omega | apply congrArg₂ F <;> omega
def outB (t r:ℕ) (x:Cell):Cell:=
  (2*x.2.2.2+t,x.2.1,x.2.2.1,2*x.2.1+3*x.1+r+1+x.2.2.2)
def inB (x:Cell):Cell:=
  ((2*x.2.2.2-x.1-4*x.2.1-1)/2/3,x.2.1,x.2.2.1,x.1/2)
theorem sum_B (ht:t< 2) (hr:r< 3) (w:ℕ) (F:ℕ→ℕ→ℤ) :
    ∑ x∈edgeB w t r,F (discount x) (lag x) =
      ∑ x∈face w (1+t+r) 3 4 3 3,
        F (1+t+r+high x 3 3 0 3) (2+t+2*r+high x 6 6 2 4):=by
  symm
  refine sum_nbij' (outB t r) inB ?_ ?_ ?_ ?_ ?_
  all_goals
    rintro ⟨i,c,d,s⟩ h
    simp only [outB,inB,edgeB,wedgeB,tagB,lag,discount,mem_filter,q29,
      q98 (by decide:0< 3) (by decide:0< 4) (by decide:0< 3) (by decide:0< 3),
      high,Prod.mk.injEq,and_true,true_and] at *
    first | omega | apply congrArg₂ F <;> omega
end Aster71.Biv
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w:ℕ}
def zeroC (t:ℕ):=(t+1)%2
def slackC (t:ℕ):=t/2+1
def widthC (t:ℕ):=zeroC t+2+slackC t
def cutC (t:ℕ):=(6*slackC t+3*zeroC t)/4
def offC (t:ℕ):=1+slackC t+cutC t
def outC (t:ℕ) (x:Cell):Cell:=
  (2*x.2.2.2+zeroC t,x.2.1+1+x.1,x.2.2.1,2*x.2.1+slackC t+x.2.2.2)
def inC (x:Cell):Cell:=
  let j:=(2*x.2.2.2-x.1-1)/4
  (x.2.1-j-1,j,x.2.2.1,x.1/2)
theorem sum_C (ht:t< 4) (w:ℕ) (F:ℕ→ℕ→ℤ) :
    ∑ x∈edgeC w t,F (discount x) (lag x) =
      ∑ x∈face w (widthC t) 2 4 3 3,
        F (cutC t+high x 0 3 0 3) (offC t+high x 1 6 2 4):=by
  symm
  refine sum_nbij' (outC t) inC ?_ ?_ ?_ ?_ ?_
  all_goals
    rintro ⟨i,c,d,s⟩ h
    simp only [outC,inC,edgeC,wedgeC,tagC,offC,cutC,widthC,slackC,zeroC,lag,discount,
      mem_filter,q29,
      q98 (by decide:0< 2) (by decide:0< 4) (by decide:0< 3) (by decide:0< 3),
      high,Prod.mk.injEq,true_and] at *
    first | omega | apply congrArg₂ F <;> omega
theorem q373 (w:ℕ) (F:ℕ→ℕ→ℤ) :
    ∑ x∈sheets w,F (discount x) (lag x) =
      (∑ x∈face w 0 1 2 3 3,F (high x 0 0 0 3) (high x 0 1 2 4)) +
      (∑ t∈range 2,∑ r∈range 3,∑ x∈face w (1+t+r) 3 4 3 3,
        F (1+t+r+high x 3 3 0 3) (2+t+2*r+high x 6 6 2 4)) +
      ∑ t∈range 4,∑ x∈face w (widthC t) 2 4 3 3,
        F (cutC t+high x 0 3 0 3) (offC t+high x 1 6 2 4):=by
  rw [q682,sum_A]
  refine congrArg₂ Int.add (congrArg₂ Int.add rfl ?_) ?_
  · refine sum_congr rfl fun t ht=> sum_congr rfl fun r hr=> ?_
    exact sum_B (mem_range.mp ht) (mem_range.mp hr) _ _
  exact sum_congr rfl fun _ ht=> sum_C (mem_range.mp ht) _ _
end Aster71.Biv
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w:ℕ}
def third (l:ℕ):=(l+2)/3
def bonus (m l:ℕ):=
  grab m (tent 1) (l+third l) - grab m (tent 4) (4*third l)
theorem fee_row (hl:third l≤n) (m:ℕ) :
    ∑ a∈range n,((m-(a+min (3*a) l):ℕ):ℤ) =
      grab m (tent 4) 0+bonus m l - grab m (tent 1) (l+n):=by
  have hs (f:ℕ→ℤ): ∑ a∈range n,f a =
      (∑ a∈range (third l),f a)+ ∑ a∈range (n-third l),f (third l+a):=by
    rw [←sum_range_add,Nat.add_sub_of_le hl]
  rw [hs]
  have ha: ∑ a∈range (third l),((m-(a+min (3*a) l):ℕ):ℤ) =
      grab m (tent 4) 0 - grab m (tent 4) (4*third l):=by
    simpa only [zero_add] using
      (show ∑ a∈range (third l),((m-(a+min (3*a) l):ℕ):ℤ) =
        grab m (tent 4) 0 - grab m (tent 4) (0+4*third l) by
          rw [←q374 (by decide)]
          refine sum_congr rfl fun a h=> ?_
          rw [mem_range,third] at h
          omega)
  have hb: ∑ a∈range (n-third l),
      ((m-(third l+a+min (3*(third l+a)) l):ℕ):ℤ) =
      grab m (tent 1) (l+third l) - grab m (tent 1) (l+n):=by
    rw [show l+n=l+third l+1*(n-third l) by omega,←q374 (by decide)]
    refine sum_congr rfl fun a _=> ?_
    unfold third
    omega
  rw [ha,hb,bonus]
  ring
def charge (m a:ℕ) (x:Cell):=
  ∑ i∈range (a+1-(x.1+x.2.1+x.2.2.1)),((m-(i+min (3*i) (discount x)):ℕ):ℤ)
theorem q642 (ha:w≤a) {x:Cell} (hx:x∈sheets w) (m:ℕ) :
    charge m a x=grab m (tent 4) 0+bonus m (discount x)-
      grab (w+m-a) (tent 1) (1+lag x):=by
  rcases x with ⟨b,c,d,s⟩
  rw [q29] at hx
  rw [charge,fee_row,q370 (u:=1+lag _),q370 (s:=1)]
  · simp only [lag]
    rw [show m-(discount (b,c,d,s)+(a+1-(b+c+d))) =
      w+m-a-(1+(c+2*d+s+discount (b,c,d,s))) by omega]
  simp only [third,discount]
  omega
end Aster71.Biv
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w:ℕ}
def packet (i j a r s b:ℕ):=
  beam i j 3 3 a (4*r) (4*s) 0 4 (b+third b) (tent 1) -
    beam i j 3 3 a (4*r) (4*s) 0 4 (4*third b) (tent 4)
def mainCap:=
  beam 1 2 3 1 0 0 0 0 0 0 (tent 4)+packet 1 2 0 0 0 0 +
    (∑ t∈range 2,∑ r∈range 3,packet 3 4 (1+t+r) 1 1 (1+t+r)) +
    ∑ t∈range 4,packet 2 4 (widthC t) 0 1 (cutC t)
theorem q668 (w m:ℕ) :
    pick w m (beam 1 2 3 1 0 0 0 0 0 0 (tent 4)) =
      ∑ _∈sheets w,grab m (tent 4) 0:=by
  rw [q178 (by decide) (by decide) (by decide) (by decide) _ _ _ _ _ _ _ _ (q180 _)]
  simp [sheets,high]
theorem q266 (hi:0< i) (hj:0<j) (w m a r s b:ℕ) :
    pick w m (packet i j a r s b) =
      ∑ x∈face w a i j 3 3,bonus m (b+high x (3*r) (3*s) 0 3):=by
  rw [packet,map_sub,q178 hi hj (by decide) (by decide) _ _ _ _ _ _ _ _ (q180 _),
    q178 hi hj (by decide) (by decide) _ _ _ _ _ _ _ _ (q180 _),←sum_sub_distrib]
  refine sum_congr rfl fun x _=> ?_
  unfold bonus
  refine congrArg₂ Int.sub (congrArg _ ?_) (congrArg _ ?_)
  all_goals simp only [third,high,Nat.mul_assoc];omega
theorem q672 (w m:ℕ) :
    pick w m mainCap= ∑ x∈sheets w,(grab m (tent 4) 0+bonus m (discount x)):=by
  rw [mainCap,map_add,map_add,map_add,q668,sum_add_distrib,
    q373 w (fun l _=> bonus m l)]
  simp only [map_sum,q266 (by decide:0<1) (by decide:0<2),
    q266 (by decide:0<3) (by decide:0<4),q266 (by decide:0<2) (by decide:0<4),
    Nat.mul_zero,Nat.mul_one,zero_add,add_assoc]
end Aster71.Biv
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w:ℕ}
def tailCap:=
  beam 1 2 3 3 0 0 1 2 4 1 (tent 1) +
    (∑ t∈range 2,∑ r∈range 3,beam 3 4 3 3 (1+t+r) 6 6 2 4 (1+(2+t+2*r)) (tent 1)) +
    ∑ t∈range 4,beam 2 4 3 3 (widthC t) 1 6 2 4 (1+offC t) (tent 1)
theorem q676 (w m:ℕ) :
    pick w m tailCap= ∑ x∈sheets w,grab m (tent 1) (1+lag x):=by
  rw [tailCap,map_add,map_add,q373 w (fun _ l=> grab m (tent 1) (1+l))]
  have h (i j:ℕ) (hi:0< i) (hj:0<j) (a r s b:ℕ):=
    q178 hi hj (by decide:0<3) (by decide:0<3) w m a b r s 2 4 (q180 1)
  simp only [map_sum,h 1 2 (by decide) (by decide),h 3 4 (by decide) (by decide),
    h 2 4 (by decide) (by decide),add_assoc]
theorem fee_eq (ha:w≤a) (m:ℕ) :
    ∑ x∈sheets w,charge m a x=pick w m mainCap - pick w (w+m-a) tailCap:=by
  rw [q672,q676,←sum_sub_distrib]
  exact sum_congr rfl fun x hx=> q642 ha hx m
end Aster71.Biv
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w:ℕ}
structure Lot (D:List Ray) (A:Series) where
  num:Stamp
  valid:num.val=A*(denominator D).val
namespace Lot
variable {D:List Ray} {A B:Series}
def add (x:Lot D A) (y:Lot D B):Lot D (A+B):=
  ⟨x.num.add y.num,by rw [Stamp.val_add,x.valid,y.valid,add_mul]⟩
def sub (x:Lot D A) (y:Lot D B):Lot D (A-B):=
  ⟨x.num.sub y.num,by rw [Stamp.val_sub,x.valid,y.valid,sub_mul]⟩
def collate {f:ℕ→Series} (F: ∀ i,Lot D (f i)) (n:ℕ):Lot D (∑ i∈range n,f i):=
  match n with
  | 0=> ⟨Stamp.zero,by rw [Stamp.val_zero,sum_range_zero,zero_mul]⟩
  | n+1 =>
    let G:=(collate F n).add (F n)
    ⟨G.num,by rw [sum_range_succ];exact G.valid⟩
def beams {i j k l r s t u v:ℕ} (a b:ℕ)
    (h:cover D [(i,r),(j,s),(k,t),(l,u),(0,v),(0,1),(0,1)]=true) :
    Lot D (beam i j k l a r s t u b (tent v)):=by
  let T:List Ray:=[(i,r),(j,s),(k,t),(l,u),(0,v),(0,1),(0,1)]
  refine ⟨(Stamp.lone a (b+1)).mul (denominator (leftover D T)),?_⟩
  rw [Stamp.val_mul,Stamp.val_lone,←q367 (T:=T) h,
    show rune a (b+1)=rune a b*rune 0 1 by simp only [q36,Nat.add_zero]]
  simp only [T,basket,beam,tent,unitFee]
  ring
end Lot
end Aster71.Biv
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w:ℕ}
def dMain:List Ray:=
  [(1,0),(1,0),(2,0),(3,0),(0,4),(0,1),(0,1),(0,1),(3,4),(3,4),(4,4)]
def dTail:List Ray:=
  [(3,2),(3,4),(0,1),(0,1),(0,1),(2,1),(1,0),(4,6),(3,6)]
def lotMain:Lot dMain mainCap:=
  let a:Lot dMain (beam 1 2 3 1 0 0 0 0 0 0 (tent 4)):=Lot.beams _ _ (by decide)
  let b:Lot dMain (packet 1 2 0 0 0 0):=
    (Lot.beams _ _ (by decide)).sub (Lot.beams _ _ (by decide))
  let c (t r:ℕ):Lot dMain (packet 3 4 (1+t+r) 1 1 (1+t+r)):=
    (Lot.beams _ _ (by decide)).sub (Lot.beams _ _ (by decide))
  let d (t:ℕ):Lot dMain (packet 2 4 (widthC t) 0 1 (cutC t)):=
    (Lot.beams _ _ (by decide)).sub (Lot.beams _ _ (by decide))
  ((a.add b).add (Lot.collate (fun t=> Lot.collate (c t) 3) 2)).add (Lot.collate d 4)
def lotTail:Lot dTail tailCap:=
  let a:Lot dTail (beam 1 2 3 3 0 0 1 2 4 1 (tent 1)):=Lot.beams _ _ (by decide)
  let b (t r:ℕ):Lot dTail (beam 3 4 3 3 (1+t+r) 6 6 2 4 (1+(2+t+2*r)) (tent 1)):=
    Lot.beams _ _ (by decide)
  let c (t:ℕ):Lot dTail (beam 2 4 3 3 (widthC t) 1 6 2 4 (1+offC t) (tent 1)):=
    Lot.beams _ _ (by decide)
  (a.add (Lot.collate (fun t=> Lot.collate (b t) 3) 2)).add (Lot.collate c 4)
end Aster71.Biv
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w:ℕ}
variable (δ:Bool)
def pt (i j:ℕ):Ray:=if δ then (j,i) else (i,j)
def fetch (n m:ℕ):=pick (pt δ n m).1 (pt δ n m).2
def move (i j:ℕ):=rune (pt δ i j).1 (pt δ i j).2
def arc (i j:ℕ):=geo (pt δ i j).1 (pt δ i j).2
def token (i j:ℕ):=Stamp.lone (pt δ i j).1 (pt δ i j).2
@[simp] theorem token_val (i j:ℕ):(token δ i j).val=move δ i j:=rfl
theorem q138 (n m i j:ℕ) (A:Series) :
    fetch δ n m (move δ i j*A) =
      if i≤n∧j≤m then fetch δ (n-i) (m-j) A else 0:=by
  cases δ <;> simp only [fetch,pt,move,Bool.false_eq_true,ite_false,ite_true,q52,and_comm]
theorem arc_inv (h:0< i+j):arc δ i j*(1-move δ i j)=1:=
  geo_inv (by cases δ <;> simp [pt] <;> omega)
theorem q671 (hp:0< p) (n m d:ℕ) :
    pick m n (geo p 0 ^ (d+1)) =
      if n=0∧m%p=0 then rise d (m/p) else 0:=by
  have ht:Past p 0 m n (m+1):=Or.inl
    (lt_of_lt_of_le (Nat.lt_succ_self m) (Nat.le_mul_of_pos_left _ hp))
  rw [geo_pow (by omega),picked ht,sum_eq_single_of_mem (m/p) (mem_range.mpr
    (Nat.lt_succ_of_le (Nat.div_le_self _ _)))]
  · rw [q53,zero_mul]
    have he:p*(m/p)=m↔m%p=0:=by
      have hm:=Nat.mod_add_div m p
      omega
    simp only [he,show 0=n↔n=0 from eq_comm,and_comm]
    split <;> simp
  intro u _ hu
  rw [q53,ite_eq_right,mul_zero]
  rintro ⟨rfl,_⟩
  exact hu (Nat.mul_div_cancel_left _ hp).symm
theorem q648 (hp:0<p) (n m d:ℕ) :
    fetch δ n m (arc δ 0 p^(d+1)) =
      if n=0∧m%p=0 then rise d (m/p) else 0:=by
  cases δ
  · exact q371 hp _ _ _
  exact q671 hp _ _ _
theorem q652 (n m:ℕ) (c:ℤ) (A:Series) :
    fetch δ n m (c*A)=c*fetch δ n m A:=q25 _ _ _ _
theorem q640 (hi:0< i) (j d n m:ℕ) (A:Series) :
    fetch δ n m (arc δ i j ^ (d+1)*A) =
      ∑ u∈range (n+1),rise d u*fetch δ n m (move δ (i*u) (j*u)*A):=by
  have hh:=Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (Nat.le_mul_of_pos_left (n+1) hi)
  cases δ
  · change pick n m (geo i j ^ (d+1)*A)=_
    rw [geo_pow (by omega)]
    exact q179 (Or.inl hh) _ _
  change pick m n (geo j i ^ (d+1)*A)=_
  rw [geo_pow (by omega)]
  exact q179 (Or.inr hh) _ _
end Aster71.Biv
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w:ℕ}
abbrev Note:=ℕ × ℕ
def tone (c:Note):ℤ:=(c.1:ℤ)-c.2
def quiet:Note:=(0,0)
def blend (a b:Note):Note:=(a.1+b.1,a.2+b.2)
def invert (a:Note):Note:=(a.2,a.1)
def amplify (n:ℕ) (a:Note):Note:=(n*a.1,n*a.2)
@[simp] theorem tone_zero:tone quiet=0:=rfl
@[simp] theorem tone_blend (a b:Note):tone (blend a b)=tone a+tone b:=by
  simp only [tone,blend,Nat.cast_add]
  ring
@[simp] theorem tone_invert (a:Note):tone (invert a)= -tone a:=by
  simp only [tone,invert]
  ring
@[simp] theorem tone_amplify (n:ℕ) (a:Note):tone (amplify n a)=n*tone a:=by
  simp only [tone,amplify,Nat.cast_mul]
  ring
def chooseFast (d n:ℕ):ℕ:=
  match d with
  | 0=> 1
  | 1=> n+1
  | 2=> (n+1)*(n+2)/2
  | 3=> (n+1)*(n+2)*(n+3)/6
  | 4=> (n+1)*(n+2)*(n+3)*(n+4)/24
  | 5=> (n+1)*(n+2)*(n+3)*(n+4)*(n+5)/120
  | _=> (n+1).ascFactorial d/d.factorial
theorem q643 (d n:ℕ) :
    chooseFast d n=(n+1).ascFactorial d/d.factorial:=by
  by_cases h:d≤5
  · interval_cases d <;> norm_num [chooseFast,Nat.ascFactorial,Nat.factorial] <;> ring_nf
  · obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le' (show 6≤d by omega)
    rfl
theorem q268 (d n:ℕ):(chooseFast d n:ℤ)=rise d n:=by
  rw [q643]
  exact congrArg Nat.cast (Nat.choose_eq_asc_factorial_div_factorial n d).symm
def linePoly (δ:Bool) (p:ℕ):List Note→Stamp
  | []=> Stamp.zero
  | x::xs=> (Stamp.raw 0 0 x.1 x.2).add ((token δ 0 p).mul (linePoly δ p xs))
def tune (d:ℕ):List Note→ℕ→Note
  | [],_=> quiet
  | x::xs,n=> blend (amplify (chooseFast d n) x) (if n=0 then quiet else tune d xs (n-1))
theorem q658 (δ:Bool) (p:ℕ) (x:Note) (xs:List Note) :
    (linePoly δ p (x::xs)).val=(tone x:Series)+move δ 0 p*(linePoly δ p xs).val:=by
  simp [linePoly,tone]
end Aster71.Biv
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w:ℕ}
theorem q653 (δ:Bool) (hp:0<p) (d n m:ℕ) (xs:List Note) :
    fetch δ n m ((linePoly δ p xs).val*arc δ 0 p ^ (d+1)) =
      if n=0∧m%p=0 then tone (tune d xs (m/p)) else 0:=by
  induction xs generalizing m with
  | nil =>
    simp only [linePoly,Stamp.val_zero,zero_mul,map_zero,tune,tone_zero,ite_self]
  | cons x xs ih =>
    rw [q658,add_mul,mul_assoc,map_add,q652,q648 _ hp,q138]
    by_cases hm:p≤m
    · rw [ite_eq_left (show 0≤n∧p≤m from ⟨Nat.zero_le _,hm⟩),Nat.sub_zero,ih]
      obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le hm
      rw [Nat.add_sub_cancel_left,Nat.add_mod_left,Nat.add_div_left _ hp]
      split
      · rw [tune,ite_eq_right (Nat.succ_ne_zero _),Nat.add_sub_cancel,tone_blend,tone_amplify,q268]
        ring
      ring
    rw [ite_eq_right (show ¬(0≤n∧p≤m) by omega),Nat.div_eq_of_lt (by omega)]
    split
    · rw [tune,ite_eq_left rfl,tone_blend,tone_zero,tone_amplify,q268]
      ring
    ring
def ridge (δ:Bool) (p:ℕ):List (List Note)→Stamp
  | []=> Stamp.zero
  | x::xs=> (linePoly δ p x).add ((token δ 0 1).mul (ridge δ p xs))
def shortTune (k:ℕ) (xs:List Note) (n:ℕ):Note:=
  match k,xs,n with
  | 3,[a,b,c],q+3 =>
      (((q+4)*(q+5)*(q+6)/6)*a.1+(((q+3)*(q+4)*(q+5)/6)*b.1+(((q+2)*(q+3)*(q+4)/6)*c.1+(0))),
       ((q+4)*(q+5)*(q+6)/6)*a.2+(((q+3)*(q+4)*(q+5)/6)*b.2+(((q+2)*(q+3)*(q+4)/6)*c.2+(0))))
  | 4,[a,b,c,d],q+4 =>
      (((q+5)*(q+6)*(q+7)*(q+8)/24)*a.1+(((q+4)*(q+5)*(q+6)*(q+7)/24)*b.1+(((q+3)*(q+4)*(q+5)*(q+6)/24)*c.1+(((q+2)*(q+3)*(q+4)*(q+5)/24)*d.1+(0)))),
       ((q+5)*(q+6)*(q+7)*(q+8)/24)*a.2+(((q+4)*(q+5)*(q+6)*(q+7)/24)*b.2+(((q+3)*(q+4)*(q+5)*(q+6)/24)*c.2+(((q+2)*(q+3)*(q+4)*(q+5)/24)*d.2+(0)))))
  | 5,[a,b,c,d],q+4 =>
      (((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*a.1+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*b.1+(((q+3)*(q+4)*(q+5)*(q+6)*(q+7)/120)*c.1+(((q+2)*(q+3)*(q+4)*(q+5)*(q+6)/120)*d.1+(0)))),
       ((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*a.2+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*b.2+(((q+3)*(q+4)*(q+5)*(q+6)*(q+7)/120)*c.2+(((q+2)*(q+3)*(q+4)*(q+5)*(q+6)/120)*d.2+(0)))))
  | 5,[a,b,c,d,e],q+5 =>
      (((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*a.1+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*b.1+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*c.1+(((q+3)*(q+4)*(q+5)*(q+6)*(q+7)/120)*d.1+(((q+2)*(q+3)*(q+4)*(q+5)*(q+6)/120)*e.1+(0))))),
       ((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*a.2+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*b.2+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*c.2+(((q+3)*(q+4)*(q+5)*(q+6)*(q+7)/120)*d.2+(((q+2)*(q+3)*(q+4)*(q+5)*(q+6)/120)*e.2+(0))))))
  | 5,[a,b,c,d,e,f],q+6 =>
      (((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*a.1+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*b.1+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*c.1+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*d.1+(((q+3)*(q+4)*(q+5)*(q+6)*(q+7)/120)*e.1+(((q+2)*(q+3)*(q+4)*(q+5)*(q+6)/120)*f.1+(0)))))),
       ((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*a.2+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*b.2+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*c.2+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*d.2+(((q+3)*(q+4)*(q+5)*(q+6)*(q+7)/120)*e.2+(((q+2)*(q+3)*(q+4)*(q+5)*(q+6)/120)*f.2+(0)))))))
  | 5,[a,b,c,d,e,f,g],q+7 =>
      (((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*a.1+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*b.1+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*c.1+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*d.1+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*e.1+(((q+3)*(q+4)*(q+5)*(q+6)*(q+7)/120)*f.1+(((q+2)*(q+3)*(q+4)*(q+5)*(q+6)/120)*g.1+(0))))))),
       ((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*a.2+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*b.2+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*c.2+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*d.2+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*e.2+(((q+3)*(q+4)*(q+5)*(q+6)*(q+7)/120)*f.2+(((q+2)*(q+3)*(q+4)*(q+5)*(q+6)/120)*g.2+(0))))))))
  | 4,[a,b,c],q+3 =>
      (((q+4)*(q+5)*(q+6)*(q+7)/24)*a.1+(((q+3)*(q+4)*(q+5)*(q+6)/24)*b.1+(((q+2)*(q+3)*(q+4)*(q+5)/24)*c.1+(0))),
       ((q+4)*(q+5)*(q+6)*(q+7)/24)*a.2+(((q+3)*(q+4)*(q+5)*(q+6)/24)*b.2+(((q+2)*(q+3)*(q+4)*(q+5)/24)*c.2+(0))))
  | 4,[a,b,c,d,e],q+5 =>
      (((q+6)*(q+7)*(q+8)*(q+9)/24)*a.1+(((q+5)*(q+6)*(q+7)*(q+8)/24)*b.1+(((q+4)*(q+5)*(q+6)*(q+7)/24)*c.1+(((q+3)*(q+4)*(q+5)*(q+6)/24)*d.1+(((q+2)*(q+3)*(q+4)*(q+5)/24)*e.1+(0))))),
       ((q+6)*(q+7)*(q+8)*(q+9)/24)*a.2+(((q+5)*(q+6)*(q+7)*(q+8)/24)*b.2+(((q+4)*(q+5)*(q+6)*(q+7)/24)*c.2+(((q+3)*(q+4)*(q+5)*(q+6)/24)*d.2+(((q+2)*(q+3)*(q+4)*(q+5)/24)*e.2+(0))))))
  | 5,[a,b,c,d,e,f,g,h],q+8 =>
      (((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*a.1+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*b.1+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*c.1+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*d.1+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*e.1+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*f.1+(((q+3)*(q+4)*(q+5)*(q+6)*(q+7)/120)*g.1+(((q+2)*(q+3)*(q+4)*(q+5)*(q+6)/120)*h.1+(0)))))))),
       ((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*a.2+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*b.2+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*c.2+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*d.2+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*e.2+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*f.2+(((q+3)*(q+4)*(q+5)*(q+6)*(q+7)/120)*g.2+(((q+2)*(q+3)*(q+4)*(q+5)*(q+6)/120)*h.2+(0)))))))))
  | 5,[a,b,c,d,e,f,g,h,i],q+9 =>
      (((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*a.1+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*b.1+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*c.1+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*d.1+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*e.1+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*f.1+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*g.1+(((q+3)*(q+4)*(q+5)*(q+6)*(q+7)/120)*h.1+(((q+2)*(q+3)*(q+4)*(q+5)*(q+6)/120)*i.1+(0))))))))),
       ((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*a.2+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*b.2+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*c.2+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*d.2+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*e.2+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*f.2+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*g.2+(((q+3)*(q+4)*(q+5)*(q+6)*(q+7)/120)*h.2+(((q+2)*(q+3)*(q+4)*(q+5)*(q+6)/120)*i.2+(0))))))))))
  | _,_,_=> tune k xs n
theorem q681 (d n:ℕ) (xs:List Note) :
    shortTune d xs n=tune d xs n:=by
  unfold shortTune
  split <;> rfl
def toneAt (d n:ℕ):List (List Note)→ℕ→Note
  | [],_=> quiet
  | x::_,0=> shortTune d x n
  | _::xs,t+1=> toneAt d n xs t
theorem q687 (d n:ℕ) {xs:List (List Note)} (h:xs.length≤t) :
    toneAt d n xs t=quiet:=by
  induction xs generalizing t with
  | nil=> rw [toneAt]
  | cons x xs ih =>
    rw [List.length_cons] at h
    cases t with
    | zero=> omega
    | succ t=> rw [toneAt,ih (by omega)]
end Aster71.Biv
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w:ℕ}
variable {k:ℕ}
theorem q654 (δ:Bool) (hp:0<p) (d n:ℕ) {xs:List (List Note)}
    (hx:xs.length≤p) (k:ℕ) (hr:r<p) :
    fetch δ n (r+p*k) ((ridge δ p xs).val*arc δ 0 p ^ (d+1)) =
      if n=0 then tone (toneAt d k xs r) else 0:=by
  induction xs generalizing r k with
  | nil =>
    simp only [ridge,Stamp.val_zero,zero_mul,map_zero,toneAt,tone_zero,ite_self]
  | cons x xs ih =>
    rw [List.length_cons] at hx
    rw [ridge,Stamp.val_add,Stamp.val_mul,token_val,add_mul,mul_assoc,map_add,q653 δ hp,
      q138,Nat.sub_zero,Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt hr,Nat.zero_add,
      Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr]
    have hl:xs.length≤p:=by omega
    cases r with
    | zero =>
      rw [toneAt,q681]
      simp only [and_true,zero_add]
      cases k with
      | zero =>
        simp
      | succ k =>
        have hh:1≤p*(k+1):=by rw [Nat.mul_succ];omega
        rw [ite_eq_left (show 0≤n∧1≤p*(k+1) from ⟨Nat.zero_le _,hh⟩),
          show p*(k+1)-1=p-1+p*k by rw [Nat.mul_succ];omega,
          ih hl k (show p-1<p by omega),q687 _ _ (show xs.length≤p-1 by omega),
          tone_zero,ite_self,add_zero]
    | succ r =>
      rw [ite_eq_right (show ¬(n=0∧r+1=0) by omega),zero_add,
        ite_eq_left (show 0≤n∧1≤r+1+p*k by omega),
        show r+1+p*k-1=r+p*k by omega,ih hl k (by omega),toneAt]
theorem q264 (δ:Bool) (hp:0<p) (d n m:ℕ) {xs:List (List Note)}
    (hx:xs.length≤p) :
    fetch δ n m ((ridge δ p xs).val*arc δ 0 p ^ (d+1)) =
      if n=0 then tone (toneAt d (m/p) xs (m%p)) else 0:=by
  have hh:=q654 δ hp d n hx (m/p) (Nat.mod_lt m hp)
  rw [Nat.mod_add_div] at hh
  exact hh
end Aster71.Biv
end
end
end
end
section
section
set_option autoImplicit false
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w:ℕ}
variable {k:ℕ}
theorem q649 (δ:Bool) (hl:0<l) (hp:0<p) (d k n m c:ℕ)
    {xs:List (List Note)} (hx:xs.length≤p) :
    fetch δ n m (arc δ l c ^ (d+1)*((ridge δ p xs).val*arc δ 0 p ^ (k+1))) =
      if n%l=0∧c*(n/l)≤m then
        tone (amplify (chooseFast d (n/l))
          (toneAt k ((m-c*(n/l))/p) xs ((m-c*(n/l))%p))) else 0:=by
  rw [q640 δ hl,sum_eq_single_of_mem (n/l)
    (mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_self _ _)))]
  · rw [q138,q264 δ hp _ _ _ hx,tone_amplify,q268]
    have hh:=Nat.mod_add_div n l
    split_ifs <;> first | omega | rfl | rw [mul_zero]
  intro u _ hu
  have he:l*u≠n:=by
    rintro rfl
    exact hu (Nat.mul_div_cancel_left _ hl).symm
  rw [q138,q264 δ hp _ _ _ hx]
  split_ifs <;> first | omega | rw [mul_zero]
structure Channel where
  slope:ℕ
  order:ℕ
  period:ℕ
  power:ℕ
  table:List (List Note)
namespace Channel
def valid (x:Channel):=0<x.period∧x.table.length≤x.period
def value (δ:Bool) (l:ℕ) (x:Channel):=
  arc δ l x.slope^(x.order+1) *
    ((ridge δ x.period x.table).val*arc δ 0 x.period^(x.power+1))
def calcAt (n m:ℕ) (x:Channel):=
  let s:=x.slope*n
  let b:=m-s
  if s≤m then amplify (chooseFast x.order n)
    (toneAt x.power (b/x.period) x.table (b%x.period)) else quiet
theorem tap (δ:Bool) (hl:0<l) (n m:ℕ) {x:Channel} (hx:x.valid) :
    fetch δ n m (value δ l x) =
      if n%l=0 then tone (calcAt (n/l) m x) else 0:=by
  rw [value,q649 δ hl hx.1 _ _ _ _ _ hx.2]
  unfold calcAt
  dsimp only
  split_ifs <;> first | rfl | omega
end Channel
end Aster71.Biv
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w:ℕ}
def openChannels (δ:Bool) (l:ℕ):List Channel→Series
  | []=> 0
  | x::xs=> x.value δ l+openChannels δ l xs
def applyChannels (n m:ℕ):List Channel→Note
  | []=> quiet
  | x::xs=> blend (x.calcAt n m) (applyChannels n m xs)
def clean (xs:List Channel):Bool:=
  xs.all fun x=> decide (0<x.period) && decide (x.table.length≤x.period)
theorem q650 (δ:Bool) (hl:0<l) (n m:ℕ) {xs:List Channel}
    (h:clean xs=true) :
    fetch δ n m (openChannels δ l xs) =
      if n%l=0 then tone (applyChannels (n/l) m xs) else 0:=by
  induction xs with
  | nil=> simp only [openChannels,map_zero,applyChannels,tone_zero,ite_self]
  | cons x xs ih =>
    simp only [clean,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [openChannels,map_add,Channel.tap δ hl _ _ h.1,ih h.2,applyChannels,tone_blend]
    split <;> simp
theorem q369 (δ:Bool) (hl:0<l) (hr:r<l) (n m:ℕ) {xs:List Channel}
    (h:clean xs=true) :
    fetch δ n m (move δ r 0*openChannels δ l xs) =
      if n%l=r then tone (applyChannels (n/l) m xs) else 0:=by
  rw [q138,Nat.sub_zero,q650 δ hl _ _ h]
  by_cases he:n%l=r
  · subst r
    have hz:n-n%l=l*(n/l):=by have:=Nat.mod_add_div n l;omega
    rw [ite_eq_left (And.intro (Nat.mod_le n l) (Nat.zero_le m)),hz,Nat.mul_mod_right,
      Nat.mul_div_cancel_left _ hl,ite_eq_left rfl,ite_eq_left rfl]
  rw [ite_eq_right he]
  split
  · rename_i hh
    apply ite_eq_right
    intro hh'
    have heq:r+l*((n-r)/l)=n:=by have:=Nat.mod_add_div (n-r) l;omega
    apply he
    conv_lhs=> rw [←heq]
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr]
  rfl
abbrev Network:=ℕ→List Channel
def flow (δ:Bool) (l:ℕ) (T:Network):=
  ∑ r∈range l,move δ r 0*openChannels δ l (T r)
def report (l:ℕ) (T:Network) (n m:ℕ):=
  applyChannels (n/l) m (T (n%l))
theorem q651 (δ:Bool) (hl:0<l) (n m:ℕ) {T:Network}
    (h: ∀ r<l,clean (T r)=true) :
    fetch δ n m (flow δ l T)=tone (report l T n m):=by
  rw [flow,map_sum,report,sum_eq_single_of_mem (n%l) (mem_range.mpr (Nat.mod_lt n hl))]
  · rw [q369 δ hl (Nat.mod_lt n hl) _ _ (h _ (Nat.mod_lt n hl)),ite_eq_left rfl]
  intro r hr he
  rw [q369 δ hl (mem_range.mp hr) _ _ (h _ (mem_range.mp hr)),ite_eq_right (Ne.symm he)]
end Aster71.Biv
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w:ℕ}
variable {δ:Bool}
def axis (δ:Bool) (i j:ℕ):=Stamp.one.sub (token δ i j)
theorem q365 (δ:Bool) (i j:ℕ):(axis δ i j).val=1-move δ i j:=by
  rw [axis,Stamp.val_sub,Stamp.val_one,token_val]
theorem q662 (δ:Bool) (i j n:ℕ) :
    move δ i j ^ n=move δ (i*n) (j*n):=by
  cases δ <;> exact q372 _ _ _
def ratio (δ:Bool) (p:ℕ):ℕ→Stamp
  | 0=> Stamp.one
  | n+1=> Stamp.one.add ((token δ 0 p).mul (ratio δ p n))
theorem q678 (δ:Bool) (p n:ℕ) :
    (ratio δ p n).val*(1-move δ 0 p)=1-move δ 0 p^(n+1):=by
  induction n with
  | zero=> rw [ratio,Stamp.val_one,one_mul,pow_one]
  | succ n ih =>
    rw [ratio,Stamp.val_add,Stamp.val_one,Stamp.val_mul,token_val,add_mul,
      mul_assoc,ih,pow_succ _ (n+1)]
    ring
theorem grow (δ:Bool) (hp:0<p) (hq:p*(n+1)=q) :
    arc δ 0 p*(axis δ 0 q).val=(ratio δ p n).val:=by
  have hh:=q678 δ p n
  rw [q662,Nat.zero_mul,hq] at hh
  rw [q365,←hh,mul_left_comm,arc_inv δ (by omega),mul_one]
def promote (δ:Bool) (q p j:ℕ):=
  ((ratio δ p (q/p-1)).pow (j+1)).mul ((axis δ 0 q).pow (5-j))
theorem q656 (δ:Bool) (hp:0<p) (hq:p*(q/p-1+1)=q) (hj:j≤5) :
    arc δ 0 p ^ (j+1)*(axis δ 0 q).val^6=(promote δ q p j).val:=by
  rw [promote,Stamp.val_mul,Stamp.val_pow,Stamp.val_pow,←grow δ hp hq,mul_pow,
    mul_assoc,←pow_add,show j+1+(5-j)=6 by omega]
def repeatPoint (δ:Bool) (l c n:ℕ):=List.replicate n (pt δ l c)
theorem q641 (δ:Bool) (l c n:ℕ) :
    basket (repeatPoint δ l c n)=arc δ l c ^ n:=by
  induction n with
  | zero=> rw [repeatPoint,List.replicate_zero,basket,pow_zero]
  | succ n ih =>
    rw [pow_succ',←ih,repeatPoint,List.replicate_succ,basket]
    rfl
end Aster71.Biv
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w:ℕ}
structure Frame where
  rev:Bool
  period:ℕ
  base:ℕ
  rays:List Ray
namespace Frame
def divisor (F:Frame):=
  ((axis F.rev 0 F.base).pow 6).mul (denominator F.rays)
def points (F:Frame) (x:Channel):=
  repeatPoint F.rev F.period x.slope (x.order+1)
def numerator (F:Frame) (x:Channel):=
  ((ridge F.rev x.period x.table).mul (promote F.rev F.base x.period x.power)).mul
    (denominator (leftover F.rays (F.points x)))
def okay (F:Frame) (x:Channel):Bool:=
  (0<x.period && x.table.length≤x.period) &&
    (x.period*(F.base/x.period-1+1)==F.base && x.power≤5) && cover F.rays (F.points x)
theorem cleared (F:Frame) {x:Channel} (h:F.okay x=true) :
    (F.numerator x).val=x.value F.rev F.period*F.divisor.val:=by
  simp only [okay,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  rw [numerator,Stamp.val_mul,Stamp.val_mul,←q367 h.2,points,q641,divisor,
    Stamp.val_mul,Stamp.val_pow,←q656 F.rev h.1.1.1 h.1.2.1 h.1.2.2,Channel.value]
  ring
theorem q636 (F:Frame) {xs:List Channel} (h:xs.all F.okay=true):clean xs=true:=by
  simp only [clean,List.all_eq_true] at *
  intro x hx
  have hh:=h x hx
  simp only [okay,Bool.and_eq_true] at hh ⊢
  exact hh.1.1
theorem q637 (F:Frame) {xs:List Channel} (h:xs.all F.okay=true) :
    (Stamp.total F.numerator xs).val=openChannels F.rev F.period xs*F.divisor.val:=by
  induction xs with
  | nil=> rw [Stamp.total,Stamp.val_zero,openChannels,zero_mul]
  | cons x xs ih =>
    simp only [List.all_cons,Bool.and_eq_true] at h
    rw [Stamp.total,Stamp.val_add,F.cleared h.1,ih h.2,openChannels,add_mul]
def expand (F:Frame) (T:Network):ℕ→Stamp
  | 0=> Stamp.zero
  | n+1=> (expand F T n).add ((token F.rev n 0).mul (Stamp.total F.numerator (T n)))
theorem q639 (F:Frame) {T:Network} (h: ∀ r<n,(T r).all F.okay=true) :
    (F.expand T n).val =
      (∑ r∈range n,move F.rev r 0*openChannels F.rev F.period (T r))*F.divisor.val:=by
  induction n with
  | zero=> rw [expand,Stamp.val_zero,sum_range_zero,zero_mul]
  | succ n ih =>
    rw [expand,Stamp.val_add,Stamp.val_mul,token_val,F.q637 (h n (by omega)),
      ih (fun r hr=> h r (by omega)),sum_range_succ,add_mul,mul_assoc]
end Frame
end Aster71.Biv
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w:ℕ}
namespace Frame
variable {F:Frame} {A:Series} {D:List Ray}
def valid (F:Frame) (T:Network) (D:List Ray):Bool:=
  (0<F.period && 0<F.base) &&
    (D.all (fun p=> decide (0<p.1+p.2)) && F.rays.all (fun p=> decide (0<p.1+p.2))) &&
    (List.range F.period).all (fun r=> (T r).all F.okay)
def passes (F:Frame) (T:Network) (L:Lot D A):Bool:=
  (((F.expand T F.period).mul (denominator D)).sub (L.num.mul F.divisor)).sigil.good
theorem q638 (hq:0<F.base) (hd:F.rays.all (fun p=> decide (0<p.1+p.2))=true) :
    (arc F.rev 0 F.base^6*basket F.rays)*F.divisor.val=1:=by
  rw [divisor,Stamp.val_mul,Stamp.val_pow,q365,mul_mul_mul_comm,q366 hd,mul_one,
    ←mul_pow,arc_inv _ (by omega),one_pow]
theorem q260 {X₀ Y₀ P Q:Series} (h:P*Q=1) (he:X₀*Q=Y₀*Q):X₀=Y₀:=by
  calc
    _=X₀*(P*Q):=by rw [h,mul_one]
    _=Y₀*(P*Q):=by rw [mul_left_comm,he,mul_left_comm]
    _=_:=by rw [h,mul_one]
theorem read {T:Network} {L:Lot D A} (h:F.valid T D=true) (he:F.passes T L=true)
    (n m:ℕ) :
    fetch F.rev n m A=tone (report F.period T n m):=by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hl,hq⟩,hd,hf⟩,ha⟩:=h
  have hv: ∀ r<F.period,(T r).all F.okay=true:=
    fun _ hr=> List.all_eq_true.mp ha _ (List.mem_range.mpr hr)
  have hp:=Stamp.eq (x:=(F.expand T F.period).mul (denominator D))
    (y:=L.num.mul F.divisor) he
  rw [Stamp.val_mul,F.q639 hv,Stamp.val_mul,L.valid,mul_right_comm A] at hp
  have hh:flow F.rev F.period T=A:=
    q260 (q638 hq hf) (q260 (q366 hd) hp)
  rw [←hh,q651 F.rev hl n m (fun _ hr=> F.q636 (hv _ hr))]
end Frame
def mainGrid:Frame:=⟨true,4,6,[(0,4),(0,4),(0,4),(3,4),(3,4),(4,4)]⟩
def tailGrid:Frame:=⟨false,6,20,[(6,0),(6,3),(6,4),(6,8),(6,9),(6,12)]⟩
end Aster71.Biv
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w:ℕ}
def partialStrand (w i:ℕ) (v:ℕ→ℤ):=
  ∑ t∈range (w+1),(v t:Series)*rune (i*t) 0
theorem q261 (hi:0< i) (w:ℕ) (v:ℕ→ℤ) :
    Agree w (strand i 0 v) (partialStrand w i v):=by
  intro n hn m
  have hp:Past i 0 n m (w+1):=
    Or.inl (lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_left (w+1) hi))
  simp only [picked hp,partialStrand,map_sum,q25,Nat.zero_mul]
def weighted (f g h:ℕ→ℤ):=
  geo 1 0*strand 3 0 h*strand 2 0 g*strand 1 0 f
theorem q677 (w:ℕ) (f g h:ℕ→ℤ) :
    pick w 0 (weighted f g h) =
      ∑ x∈sheets w,f x.1*g x.2.1*h x.2.2.1:=by
  have he:=(((q137 (by decide:0<1) w 0).mul
    (q261 (by decide:0<3) w h)).mul (q261 (by decide:0<2) w g)).mul
      (q261 (by decide:0<1) w f)
  rw [weighted,he w le_rfl,sheets,face,sum_filter]
  simp only [partialStrand,partialGeo,sum_mul,mul_sum,map_sum,cube,sum_product,high,zero_mul]
  refine sum_congr rfl fun b _=> sum_congr rfl fun c _ =>
    sum_congr rfl fun d _=> sum_congr rfl fun s _=> ?_
  have hh (a b c d:Series) (e f g:ℤ) :
      d*((g:Series)*c)*((f:Series)*b)*((e:Series)*a)=((e*f*g:ℤ):Series)*(a*b*c*d):=by
    rw [Int.cast_mul,Int.cast_mul]
    ring
  rw [hh,q25,q36,q36,q36,q53]
  simp
def weight (a:ℕ) (v:ℕ):=(v:ℤ)^a
def mixed (a b c:ℕ):=weighted (weight a) (weight b) (weight c)
theorem q673 (w a b c:ℕ) :
    pick w 0 (mixed a b c) =
      ∑ x∈sheets w,(x.1:ℤ)^a*(x.2.1:ℤ)^b*(x.2.2.1:ℤ)^c:=q677 _ _ _ _
end Aster71.Biv
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w:ℕ}
def orderSum (i d:ℕ):=strand i 0 (weight d)
theorem q666 (i:ℕ):orderSum i 0=geo i 0:=by
  rw [orderSum,geo,show weight 0=fun _=> 1 by ext;simp [weight]]
theorem increment (hi:0< i) (v w:ℕ→ℤ) (h: ∀ t,v (t+1)=v t+w t) :
    strand i 0 v*(1-rune i 0)=(v 0:Series)+rune i 0*strand i 0 w:=by
  have hv:=q39 (show 0< i+0 by omega) v
  simp only [h,q54] at hv
  rw [mul_sub,mul_one,sub_eq_iff_eq_add]
  exact hv.trans (by ring)
theorem q663 (hi:0< i) :
    orderSum i 1*(1-rune i 0)=rune i 0*orderSum i 0:=by
  rw [orderSum,increment hi _ (weight 0) (by intro t;simp [weight]),orderSum]
  simp [weight]
theorem q665 (hi:0< i) :
    orderSum i 2*(1-rune i 0)=rune i 0*(2*orderSum i 1+orderSum i 0):=by
  have he (t:ℕ):weight 2 (t+1)=weight 2 t+(2*weight 1 t+weight 0 t):=by
    simp [weight]
    ring
  rw [orderSum,increment hi _ _ he,q54,q139,orderSum,orderSum]
  simp [weight]
theorem q664 (hi:0< i) :
    orderSum i 3*(1-rune i 0) =
      rune i 0*(3*orderSum i 2+3*orderSum i 1+orderSum i 0):=by
  have he (t:ℕ) :
      weight 3 (t+1)=weight 3 t+(3*weight 2 t+3*weight 1 t+weight 0 t):=by
    simp [weight]
    ring
  rw [orderSum,increment hi _ _ he,q54,q54,q139,q139,
    orderSum,orderSum,orderSum]
  simp [weight]
end Aster71.Biv
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w:ℕ}
def euler (i:ℕ):ℕ→Stamp
  | 0=> Stamp.one
  | 1=> Stamp.lone i 0
  | 2=> (Stamp.lone i 0).add ((Stamp.lone i 0).pow 2)
  | _ =>
    let x:=Stamp.lone i 0
    (x.add ((Stamp.raw 0 0 4 0).mul (x.pow 2))).add (x.pow 3)
theorem q176 (hi:0< i):orderSum i 0*(1-rune i 0)=1:=by
  rw [q666,geo_inv (by omega)]
theorem q263 (hi:0< i) :
    orderSum i 1*(1-rune i 0)^2=rune i 0:=by
  rw [sq,←mul_assoc,q663 hi,mul_assoc,q176 hi,mul_one]
theorem q368 (hi:0< i) :
    orderSum i 2*(1-rune i 0)^3=rune i 0+rune i 0^2:=by
  rw [pow_succ',←mul_assoc,q665 hi,mul_assoc,add_mul,mul_assoc (2:Series),
    q263 hi,show orderSum i 0*(1-rune i 0)^2=1-rune i 0 by
      rw [sq,←mul_assoc,q176 hi,one_mul]]
  ring
theorem q647 (hi:0< i) :
    orderSum i 3*(1-rune i 0)^4=rune i 0+4*rune i 0^2+rune i 0^3:=by
  rw [pow_succ',←mul_assoc,q664 hi,mul_assoc,add_mul,add_mul,
    mul_assoc (3:Series),q368 hi,mul_assoc (3:Series),
    show orderSum i 1*(1-rune i 0)^3=rune i 0*(1-rune i 0) by
      rw [pow_succ,←mul_assoc,q263 hi],
    show orderSum i 0*(1-rune i 0)^3=(1-rune i 0)^2 by
      rw [pow_succ',←mul_assoc,q176 hi,one_mul]]
  ring
theorem q646 (hi:0< i) (ha:a≤3) :
    orderSum i a*(1-rune i 0)^(a+1)=(euler i a).val:=by
  rcases (show a=0∨a=1∨a=2∨a=3 by omega) with rfl|rfl|rfl|rfl
  · rw [pow_one,q176 hi,euler,Stamp.val_one]
  · exact q263 hi
  · rw [euler,Stamp.val_add,Stamp.val_lone,Stamp.val_pow,Stamp.val_lone];exact q368 hi
  simp only [euler,Stamp.val_add,Stamp.val_mul,Stamp.val_raw,Stamp.val_lone,Stamp.val_pow,
    Nat.cast_ofNat,Nat.cast_zero,sub_zero,rune_zero,mul_one]
  exact q647 hi
end Aster71.Biv
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w:ℕ}
def kernelM (d:ℕ):=
  (((Stamp.diff 1 0).pow (d+1)).mul ((Stamp.diff 2 0).pow (d+1))).mul
    (((Stamp.diff 3 0).pow (d+1)).mul (Stamp.diff 1 0))
def inverseM (d:ℕ):=
  (geo 1 0^(d+1)*geo 2 0^(d+1))*(geo 3 0^(d+1)*geo 1 0)
theorem q657 (d:ℕ):inverseM d*(kernelM d).val=1:=by
  have he (i:ℕ) (h:0< i):geo i 0^(d+1)*(1-rune i 0)^(d+1)=1:=by
    rw [←mul_pow,geo_inv (by omega),one_pow]
  simp only [inverseM,kernelM,Stamp.val_mul,Stamp.val_pow,Stamp.val_diff]
  rw [mul_mul_mul_comm,mul_mul_mul_comm (geo 1 0^_),mul_mul_mul_comm (geo 3 0^_),
    he 1 (by decide),he 2 (by decide),he 3 (by decide),geo_inv (by decide),mul_one,mul_one]
def chunk (i a d:ℕ):=(euler i a).mul ((Stamp.diff i 0).pow (d-a))
theorem q262 (hi:0< i) (ha:a≤d) (hd:d≤3) :
    (chunk i a d).val=orderSum i a*(1-rune i 0)^(d+1):=by
  rw [chunk,Stamp.val_mul,Stamp.val_pow,Stamp.val_diff,←q646 hi (ha.trans hd),
    mul_assoc,←pow_add,show a+1+(d-a)=d+1 by omega]
def mixNum (d a b c:ℕ):=
  ((chunk 1 a d).mul (chunk 2 b d)).mul (chunk 3 c d)
theorem mix_num (hd:d≤3) (ha:a≤d) (hb:b≤d) (hc:c≤d) :
    (mixNum d a b c).val=mixed a b c*(kernelM d).val:=by
  rw [mixNum,Stamp.val_mul,Stamp.val_mul,q262 (by decide) ha hd,q262 (by decide) hb hd,
    q262 (by decide) hc hd]
  change _=geo 1 0*orderSum 3 c*orderSum 2 b*orderSum 1 a*_
  simp only [kernelM,Stamp.val_mul,Stamp.val_pow,Stamp.val_diff]
  have hh:geo 1 0*(1-rune 1 0)=1:=geo_inv (by decide)
  calc
    _=(geo 1 0*(1-rune 1 0))*((orderSum 1 a*(1-rune 1 0)^(d+1))*
          (orderSum 2 b*(1-rune 2 0)^(d+1))*(orderSum 3 c*(1-rune 3 0)^(d+1))):=by
            rw [hh,one_mul]
    _=_:=by ring
end Aster71.Biv
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w:ℕ}
structure Moment (d:ℕ) where
  val:Series
  num:Stamp
  valid:num.val=val*(kernelM d).val
def Moment.add (x y:Moment d):Moment d:=
  ⟨x.val+y.val,x.num.add y.num,by rw [Stamp.val_add,x.valid,y.valid,add_mul]⟩
theorem q667 (x y:Moment d) (w:ℕ) :
    pick w 0 (x.add y).val=pick w 0 x.val+pick w 0 y.val:=map_add _ _ _
def dot (d a b c n:ℕ) (h:d≤3∧a≤d∧b≤d∧c≤d):Moment d:=
  ⟨(n:Series)*mixed a b c,(Stamp.raw 0 0 n 0).mul (mixNum d a b c),by
    rw [Stamp.val_mul,Stamp.val_raw,mix_num h.1 h.2.1 h.2.2.1 h.2.2.2,
      Nat.cast_zero,sub_zero,rune_zero,mul_one,mul_assoc]⟩
theorem q670 (w d a b c n:ℕ) (h:d≤3∧a≤d∧b≤d∧c≤d) :
    pick w 0 (dot d a b c n h).val =
      ∑ x∈sheets w,(n:ℤ)*((x.1:ℤ)^a*(x.2.1:ℤ)^b*(x.2.2.1:ℤ)^c):=by
  have hh:=q25 w 0 (n:ℤ) (mixed a b c)
  rw [Int.cast_natCast,q673,mul_sum] at hh
  exact hh
def moment:(d:ℕ)→Moment d
  | 0=> (dot 0 0 0 0 1 (by decide))
  | 1=> (((dot 1 1 0 0 1 (by decide)).add
      (dot 1 0 1 0 1 (by decide))).add
      (dot 1 0 0 1 1 (by decide)))
  | 2=> ((((((dot 2 2 0 0 1 (by decide)).add
      (dot 2 1 1 0 2 (by decide))).add
      (dot 2 1 0 1 2 (by decide))).add
      (dot 2 0 2 0 1 (by decide))).add
      (dot 2 0 1 1 2 (by decide))).add
      (dot 2 0 0 2 1 (by decide)))
  | 3=> ((((((((((dot 3 3 0 0 1 (by decide)).add
      (dot 3 2 1 0 3 (by decide))).add
      (dot 3 2 0 1 3 (by decide))).add
      (dot 3 1 2 0 3 (by decide))).add
      (dot 3 1 1 1 6 (by decide))).add
      (dot 3 1 0 2 3 (by decide))).add
      (dot 3 0 3 0 1 (by decide))).add
      (dot 3 0 2 1 3 (by decide))).add
      (dot 3 0 1 2 3 (by decide))).add
      (dot 3 0 0 3 1 (by decide)))
  | _=> ⟨0,Stamp.zero,by rw [Stamp.val_zero,zero_mul]⟩
def prefixDegree (x:Cell):=x.1+x.2.1+x.2.2.1
theorem q674 (hd:d≤3) (w:ℕ) :
    pick w 0 (moment d).val= ∑ x∈sheets w,(prefixDegree x:ℤ)^d:=by
  rcases (show d=0∨d=1∨d=2∨d=3 by omega) with rfl|rfl|rfl|rfl
  all_goals
    simp only [moment,q667,q670,←sum_add_distrib]
    refine sum_congr rfl fun x _=> ?_
    simp only [prefixDegree,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
    ring
end Aster71.Biv
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w:ℕ}
def powerTable:ℕ→List (List Note)
  | 0=> [
      [(1,0),(19,0),(16,0)],
      [(2,0),(23,0),(11,0)],
      [(4,0),(25,0),(7,0)],
      [(7,0),(25,0),(4,0)],
      [(11,0),(23,0),(2,0)],
      [(16,0),(19,0),(1,0)]]
  | 1=> [
      [(0,0),(65,0),(245,0),(86,0)],
      [(1,0),(97,0),(244,0),(54,0)],
      [(4,0),(134,0),(227,0),(31,0)],
      [(10,0),(173,0),(197,0),(16,0)],
      [(21,0),(208,0),(160,0),(7,0)],
      [(38,0),(236,0),(119,0),(3,0)]]
  | 2=> [
      [(0,0),(231,0),(2408,0),(2993,0),(488,0)],
      [(1,0),(410,0),(2857,0),(2574,0),(278,0)],
      [(6,0),(672,0),(3203,0),(2096,0),(143,0)],
      [(20,0),(1019,0),(3410,0),(1605,0),(66,0)],
      [(53,0),(1443,0),(3442,0),(1157,0),(25,0)],
      [(116,0),(1922,0),(3299,0),(774,0),(9,0)]]
  | 3=> [
      [(0,0),(935,0),(21805,0),(63501,0),(35053,0),(2906,0)],
      [(1,0),(1919,0),(29469,0),(64505,0),(26812,0),(1494,0)],
      [(10,0),(3612,0),(37805,0),(62609,0),(19479,0),(685,0)],
      [(46,0),(6249,0),(46193,0),(58073,0),(13359,0),(280,0)],
      [(153,0),(10090,0),(53777,0),(51465,0),(8624,0),(91,0)],
      [(404,0),(15262,0),(59829,0),(43477,0),(5201,0),(27,0)]]
  | _=> []
def rightM (d:ℕ):=ridge true 6 (powerTable d)
def passesM (d:ℕ):=
  (((rightM d).mul (kernelM d)).sub
    ((moment d).num.mul ((Stamp.diff 6 0).pow (d+3+1)))).sigil.good
theorem checkedM (hd:d≤3):passesM d=true∧(powerTable d).length≤6:=by
  rcases (show d=0∨d=1∨d=2∨d=3 by omega) with rfl|rfl|rfl|rfl <;> decide +kernel
theorem q661 (hd:d≤3) :
    (rightM d).val*geo 6 0^(d+3+1)=(moment d).val:=by
  have he:=Stamp.eq (x:=(rightM d).mul (kernelM d))
    (y:=(moment d).num.mul ((Stamp.diff 6 0).pow (d+3+1))) (checkedM hd).1
  rw [Stamp.val_mul,Stamp.val_mul,(moment d).valid,Stamp.val_pow,Stamp.val_diff,
    mul_right_comm (moment d).val] at he
  have hh:=Frame.q260 (q657 d) he
  rw [hh,mul_assoc,←mul_pow,mul_comm (1-rune 6 0),geo_inv (by decide),one_pow,mul_one]
def unsigned (x:Note):=x.1-x.2
theorem q689 {x:Note} (h:tone x=(n:ℤ)):unsigned x=n:=by
  unfold unsigned
  unfold tone at h
  omega
def momentN (d w:ℕ):=unsigned (toneAt (d+3) (w/6) (powerTable d) (w%6))
theorem q21 (hd:d≤3) (w:ℕ) :
    (∑ x∈sheets w,prefixDegree x ^ d)=momentN d w:=by
  symm
  apply q689
  have hg:=q264 true (by decide:0<6) (d+3) 0 w (checkedM hd).2
  rw [ite_eq_left rfl] at hg
  change pick w 0 ((rightM d).val*geo 6 0^(d+3+1))=_ at hg
  rw [q661 hd,q674 hd] at hg
  rw [←hg,Nat.cast_sum]
  simp only [Nat.cast_pow]
end Aster71.Biv
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w:ℕ}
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
  | 0=> mainLane0
  | 1=> mainLane1
  | 2=> mainLane2
  | 3=> mainLane3
  | _=> []
theorem q660:mainGrid.valid mainNet dMain=true:=by decide +kernel
theorem q659:mainGrid.passes mainNet lotMain=true:=by decide +kernel
end Aster71.Biv
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w:ℕ}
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
  | 0=> tailLane0
  | 1=> tailLane1
  | 2=> tailLane2
  | 3=> tailLane3
  | 4=> tailLane4
  | 5=> tailLane5
  | _=> []
theorem q685:tailGrid.valid tailNet dTail=true:=by decide +kernel
theorem q684:tailGrid.passes tailNet lotTail=true:=by decide +kernel
end Aster71.Biv
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Tickets
open Koala73.Pivot7101 Finset
variable {a b c d e f h i j l k m n p q r s t u w x y z:ℕ}
  {R:Type*} [CommRing R] {J:Jet R}
structure Fits (a b c s e k:ℕ):Prop where
  gain:k≤3*a
  third:k≤2*a+e
  slack:k≤3*s
  pair:k≤2*s+e
  space:k≤s+b+c
  stock:k≤s+b+e
  light:4*k≤6*s+3*b
  tight:3*k≤4*s+2*b+e
structure Reserve (a b c s k j n l u:ℕ):Prop where
  value:k=3*j+2*n+l
  used:j+n+l≤a
  need:u≤k
  saving:k≤s+u
  singles:u≤2*j+n
  plain:u≤b+c
  doubles:u≤b+j
  joint:2*u≤2*j+b+n
theorem slots (h:Fits a b c s e k) :
    ∃ j n l u,j≤e∧Reserve a b c s k j n l u:=by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩:=h
  let j:=max (max (k-2*a) (k-2*s)) (max (k-s-b) (3*k-4*s-2*b))
  have hj:j≤e:=by unfold j;omega
  have hg:3*j≤k:=by unfold j;omega
  have ha:k≤2*a+j:=by unfold j;omega
  have hs:k≤2*s+j:=by unfold j;omega
  have hb:k≤s+b+j:=by unfold j;omega
  have hc:3*k≤4*s+2*b+j:=by unfold j;omega
  let n:=(k-3*j)/2
  let l:=k-3*j-2*n
  let u:=k-s
  refine ⟨j,n,l,u,hj,?_⟩
  constructor <;> simp only [u,l,n] <;> omega
theorem distribute (h:Reserve a b c s k j n l u) :
    ∃ r x y h z,r≤n∧x+y+h+z=j∧r+2*x+y≤b∧h≤c∧r+2*x+y+h=u:=by
  obtain ⟨_,_,_,_,h₁,h₂,h₃,h₄⟩:=h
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
  refine ⟨r,x,y,d,z,hr.1,?_⟩
  have he:r+v=u:=by unfold v;omega
  simp only [z,y,d]
  have hx':x=v-j:=rfl
  omega
end Aster71.Tickets
end
end
end
end
