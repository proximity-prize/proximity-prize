import ProximityPrize.SubmissionLower.SevenFlow0
set_option linter.all false

set_option Elab.async false

private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
set_option Elab.async false
set_option linter.all false

-- Each item records a mixed partial, a power of lineX and an integer coefficient.
-- Equal monomials are collected before the next differentiation.
-- carry keeps the terms relevant modulo z^m under the stated weight bound.
namespace Aster71.SparseJet
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 4000000
set_option maxRecDepth 60000
section
structure Key where
 a : ℕ
 b : ℕ
 c : ℕ
 d : ℕ
structure Item where
 k : Key
 exp : ℕ
 val : ℤ
abbrev Tape := List Item
local infixl:65 " +ₙ " => Nat.add
local infixl:70 " *ₙ " => Nat.mul
def Key.same (x y : Key) :=
 Nat.beq x.a y.a && Nat.beq x.b y.b && Nat.beq x.c y.c && Nat.beq x.d y.d
def Key.under (x y : Key) :=
 Nat.ble x.a y.a && Nat.ble x.b y.b && Nat.ble x.c y.c && Nat.ble x.d y.d
def Key.mass (x : Key) := x.b +ₙ 2 *ₙ x.c +ₙ 3 *ₙ x.d
def Key.next (i : Fin 4) (k:Key): Key :=
 match i with
 | 0 => {k with a:=k.a +ₙ 1}
 | 1 => {k with b:=k.b +ₙ 1}
 | 2 => {k with c:=k.c +ₙ 1}
 | 3 => {k with d:=k.d +ₙ 1}
def insert (x : Item) : Tape → Tape
 | []=>[x]
 | y::ys=>bif Nat.beq x.exp y.exp && x.k.same y.k then
      {x with val:=Int.add x.val y.val}::ys
   else y::insert x ys
def push (x : Item) : Tape → Tape
 | []=>[x]
 | y::ys=>bif Nat.beq x.exp y.exp && x.k.same y.k then
      {x with val:=Int.add x.val y.val}::ys
   else x::y::ys
def pair (i : Fin 4) (x : Item) (xs:Tape) :=
 let ys:=push ⟨x.k.next 0,x.exp +ₙ (i.val +ₙ 1), x.val⟩ xs
 match i with
 | 0=>push ⟨x.k.next 1,x.exp,x.val⟩ ys
 | 1=>push ⟨x.k.next 2,x.exp,Int.mul (-2) x.val⟩ ys
 | 2=>push ⟨x.k.next 3,x.exp,Int.mul 6 x.val⟩ ys
 | 3=>ys
def one (i : Fin 4) : Tape → Tape
 | []=>[]
 | y::ys=>pair i y (one i ys)
def many (i:Fin 4): ℕ→Tape→Tape
 | 0,xs=>xs
 | n+1,xs=>one i (many i n xs)
def expose (x:Item) :=
 many 0 x.k.a (many 1 x.k.b (many 2 x.k.c (many 3 x.k.d [⟨⟨0,0,0,0⟩,x.exp,x.val⟩])))
def carry (m n:ℕ)(kills:List Key)(xs:Tape) : Tape→Tape
 | []=>xs
 | y::ys=> let rs:=carry m n kills xs ys
           bif Nat.ble m y.exp || Nat.ble (n +ₙ 1) y.k.mass || kills.any (fun p=>p.under y.k)
           then rs else insert y rs
def expand (m n:ℕ)(kills:List Key) : Tape → Tape → Tape
 | [],target=>target
 | y::ys,target=>carry m n kills (expand m n kills ys target) (expose y)
def test (m n:ℕ)(kills:List Key)(rows target : Tape) := (expand m n kills rows target).all (fun x=>decide (x.val=0))
end
section
noncomputable section

structure Frame (R:Type) [CommRing R] where
 z : R
 T : R →+* R
 p : Fin 4 → R →+ R
 wt : R→ℕ
 price : ∀ (i:Fin 4) F, p i F ≠ 0 → wt (p i F) + i.val ≤ wt F
 flip : ∀ i j F, p i (p j F) = p j (p i F)
 keep : ∀ i (n:ℕ) (v:ℤ) F, p i (v*z^n*F) = v*z^n*p i F
 dvd : ∀ i (n:ℕ) F, z^n ∣ F → z^n ∣ p i F
 jet0 : ∀ F, p 0 (T F) = z^1*T (p 0 F) + T (p 1 F)
 jet1 : ∀ F, p 1 (T F) = z^2*T (p 0 F) + (-2)*T (p 2 F)
 jet2 : ∀ F, p 2 (T F) = z^3*T (p 0 F) + 6*T (p 3 F)
 jet3 : ∀ F, p 3 (T F) = z^4*T (p 0 F)

namespace Frame
variable {R:Type} [CommRing R] (f:Frame R) {H:R} {m n:ℕ}

def rep (i:Fin 4) : ℕ→R→R
 | 0,F=>F
 | a+1,F=>f.p i (rep i a F)

def act (k:Key) (F:R) : R :=
 f.rep 0 k.a (f.rep 1 k.b (f.rep 2 k.c (f.rep 3 k.d F)))

theorem rep_zero (i:Fin 4) (a:ℕ) : f.rep i a 0=0:=by
 induction a with
 | zero=>rfl
 | succ a ih=>rw[rep,ih,map_zero]

theorem rep_dvd (i:Fin 4) (a:ℕ) (h:f.z^m ∣ H) : f.z^m ∣ f.rep i a H:=by
 induction a with
 | zero=>exact h
 | succ a ih=>exact f.dvd i m _ ih

theorem rep_flip (i j:Fin 4) (a:ℕ) (F:R) :
 f.p i (f.rep j a F) = f.rep j a (f.p i F):=by
 induction a with
 | zero=>rfl
 | succ a ih=>rw[rep,rep,f.flip,ih]

theorem act_next (i:Fin 4) (k:Key) (F:R) :
 f.act (k.next i) F=f.p i (f.act k F):=by
 fin_cases i
 · rfl
 · unfold act
   rw[f.rep_flip]
   rfl
 · unfold act
   rw[f.rep_flip,f.rep_flip]
   rfl
 · unfold act
   rw[f.rep_flip,f.rep_flip,f.rep_flip]
   rfl

theorem rep_rev (i:Fin 4) (a:ℕ) {F:R} (h:f.rep i a F ≠ 0) :
 F ≠ 0 ∧ f.wt (f.rep i a F) + a*i.val ≤ f.wt F:=by
 induction a with
 | zero=>exact ⟨h,by simp[rep]⟩
 | succ a ih=>
   rw[rep] at h ⊢
   have h' := f.price i _ h
   have he : f.rep i a F ≠ 0 := fun h''=>h (by rw[h'',map_zero])
   obtain ⟨h₁,h₂⟩:=ih he
   refine ⟨h₁,?_⟩
   rw[add_mul,one_mul]
   omega

theorem too_high (hw:f.wt H ≤ n) (k:Key) (hk:n < k.mass) : f.act k H=0:=by
 by_contra he
 unfold act at he
 obtain ⟨ha,ga⟩:= f.rep_rev _ _ he
 obtain ⟨hb,gb⟩:= f.rep_rev _ _ ha
 obtain ⟨hc,gc⟩:= f.rep_rev _ _ hb
 obtain ⟨hd,gd⟩:= f.rep_rev _ _ hc
 change n<k.b+2*k.c+3*k.d at hk
 simp only [Fin.val_zero, Fin.val_one, show ((2:Fin 4).val)=2 from rfl,
   show ((3:Fin 4).val)=3 from rfl] at ga gb gc gd
 omega

theorem beyond {x y:Key} (h:x.under y=true) (hx:f.act x H=0) : f.act y H=0:=by
 rcases x with ⟨a,b,c,d⟩
 rcases y with ⟨i,j,l,r⟩
 simp only [Key.under,Bool.and_eq_true,Nat.ble_eq] at h
 rcases h with ⟨⟨⟨ha,hb⟩,hc⟩,hd⟩
 induction i,ha using Nat.le_induction with
 | succ i _ ih=>exact (f.act_next 0 ⟨i,j,l,r⟩ H).trans (by rw[ih,map_zero])
 | base=>
   induction j,hb using Nat.le_induction with
   | succ j _ ih=>exact (f.act_next 1 ⟨a,j,l,r⟩ H).trans (by rw[ih,map_zero])
   | base=>
     induction l,hc using Nat.le_induction with
     | succ l _ ih=>exact (f.act_next 2 ⟨a,b,l,r⟩ H).trans (by rw[ih,map_zero])
     | base=>
       induction r,hd using Nat.le_induction with
       | succ r _ ih=>exact (f.act_next 3 ⟨a,b,c,r⟩ H).trans (by rw[ih,map_zero])
       | base=>exact hx

end Frame
end
end
section
noncomputable section

theorem Key.same_eq {x y:Key} (h:x.same y=true):x=y:=by
 cases x; cases y
 simp only [Key.same,Bool.and_eq_true,Nat.beq_eq] at h
 rcases h with ⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩
 rfl

namespace Frame
variable {R:Type} [CommRing R] (f:Frame R) (H:R)

def atom (x:Item):R := x.val*f.z^x.exp*f.T (f.act x.k H)

def sumRows : Tape→R
 | []=>0
 | y::ys=> f.atom H y + sumRows ys

theorem addOne (x:Item) (ys:Tape) :
 f.sumRows H (insert x ys)=f.atom H x+f.sumRows H ys:=by
 induction ys with
 | nil=>rfl
 | cons y ys ih=>
   rw[insert]
   by_cases h:(Nat.beq x.exp y.exp && x.k.same y.k)=true
   · rw[h]
     rcases Bool.and_eq_true _ _ |>.mp h with ⟨ha,hb⟩
     have ha':= Nat.beq_eq.mp ha
     have hb':= Key.same_eq hb
     simp only [cond_true,sumRows,atom,ha',hb',show Int.add x.val y.val = x.val + y.val from rfl,Int.cast_add]
     ring
   · rw[Bool.eq_false_iff.mpr h]
     change f.atom H y+f.sumRows H (insert x ys)=_
     rw[ih,sumRows,add_left_comm]

theorem addPush (x:Item) (ys:Tape) :
 f.sumRows H (push x ys)=f.atom H x+f.sumRows H ys:=by
 cases ys with
 | nil=>rfl
 | cons y ys=>
   rw[push]
   by_cases h:(Nat.beq x.exp y.exp && x.k.same y.k)=true
   · rw[h]
     rcases Bool.and_eq_true _ _ |>.mp h with ⟨ha,hb⟩
     have ha':= Nat.beq_eq.mp ha
     have hb':= Key.same_eq hb
     simp only [cond_true,sumRows,atom,ha',hb',show Int.add x.val y.val = x.val + y.val from rfl,Int.cast_add]
     ring
   · rw[Bool.eq_false_iff.mpr h]
     rfl

theorem addPair (i:Fin 4) (x:Item) (ys:Tape):
 f.sumRows H (pair i x ys)=f.p i (f.atom H x)+f.sumRows H ys:=by
 unfold atom
 rw[f.keep]
 fin_cases i
 · change f.sumRows H (push ⟨x.k.next 1,x.exp,x.val⟩
     (push ⟨x.k.next 0,x.exp+1,x.val⟩ ys))=x.val*f.z^x.exp*f.p 0 (f.T (f.act x.k H))+f.sumRows H ys
   rw[f.addPush,f.addPush,f.jet0]
   simp only[atom,act_next,pow_add]
   ring
 · change f.sumRows H (push ⟨x.k.next 2,x.exp,(-2)*x.val⟩
     (push ⟨x.k.next 0,x.exp+2,x.val⟩ ys))=x.val*f.z^x.exp*f.p 1 (f.T (f.act x.k H))+f.sumRows H ys
   rw[f.addPush,f.addPush,f.jet1]
   simp only[atom,act_next,pow_add,Int.cast_mul,Int.cast_neg,Int.cast_ofNat]
   ring
 · change f.sumRows H (push ⟨x.k.next 3,x.exp,6*x.val⟩
     (push ⟨x.k.next 0,x.exp+3,x.val⟩ ys))=x.val*f.z^x.exp*f.p 2 (f.T (f.act x.k H))+f.sumRows H ys
   rw[f.addPush,f.addPush,f.jet2]
   simp only[atom,act_next,pow_add,Int.cast_mul,Int.cast_ofNat]
   ring
 · change f.sumRows H (push ⟨x.k.next 0,x.exp+4,x.val⟩ ys)=x.val*f.z^x.exp*f.p 3 (f.T (f.act x.k H))+f.sumRows H ys
   rw[f.addPush,f.jet3]
   simp only[atom,act_next,pow_add]
   ring

theorem nextRow (i:Fin 4) (xs:Tape) :
 f.sumRows H (one i xs)=f.p i (f.sumRows H xs):=by
 induction xs with
 | nil=>exact (map_zero (f.p i)).symm
 | cons x xs ih=>rw[one,addPair,ih,sumRows,map_add]

theorem manyRows (i:Fin 4) (u:ℕ) (xs:Tape) :
 f.sumRows H (many i u xs)=f.rep i u (f.sumRows H xs):=by
 induction u with
 | zero=>rfl
 | succ u ih=>rw[many,nextRow,ih,rep]

theorem row_dvd {m:ℕ} (x:Item) (h:f.z^m ∣ f.T H) :
 f.z^m ∣ f.sumRows H (expose x):=by
 unfold expose
 rw[f.manyRows,f.manyRows,f.manyRows,f.manyRows]
 apply f.rep_dvd; apply f.rep_dvd; apply f.rep_dvd; apply f.rep_dvd
 rw[sumRows,sumRows,add_zero]
 exact dvd_mul_of_dvd_right h _

end Frame
end
end
section
noncomputable section
namespace Frame
variable {R:Type} [CommRing R] (f:Frame R) {H:R} {m l n:ℕ} {ks:List Key}

def kills (H:R) : List Key → Prop
 | []=>True
 | k::xs=>f.act k H=0 ∧ kills H xs

theorem applies (hc:f.kills H ks) (y:Key) (h:ks.any (fun q=>q.under y)=true):
    f.act y H=0:=by
 induction ks with
 | nil=>contradiction
 | cons x ks ih=>
   rw[kills] at hc
   rw[List.any_cons,Bool.or_eq_true] at h
   exact h.elim (fun hl=>f.beyond hl hc.1) (ih hc.2)

theorem discarded (hl:l≤m) (hw:f.wt H ≤ n) (hc:f.kills H ks)
    (x:Item) (h:Nat.ble m x.exp || Nat.ble (Nat.add n 1) x.k.mass ||
      ks.any (fun q=>q.under x.k) = true) :
    f.z^l ∣ f.atom H x:=by
 simp only [Bool.or_eq_true,Nat.ble_eq] at h
 rcases h with (h|h)|h
 · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow f.z (hl.trans h)) _) _
 · rw[atom,f.too_high hw x.k h,map_zero,mul_zero]
   exact dvd_zero _
 · rw[atom,f.applies hc x.k h,map_zero,mul_zero]
   exact dvd_zero _

theorem carry_dvd (hl:l≤m) (hw:f.wt H ≤ n) (hc:f.kills H ks) (xs ys:Tape):
 f.z^l ∣ f.sumRows H ys+f.sumRows H xs-f.sumRows H (carry m n ks xs ys):=by
 induction ys with
 | nil=>simp [sumRows,carry]
 | cons y ys ih=>
   rw[carry,sumRows]
   by_cases h:(Nat.ble m y.exp || Nat.ble (Nat.add n 1) y.k.mass ||
       ks.any (fun q=>q.under y.k)) = true
   · rw[h,cond_true,add_assoc,add_sub_assoc]
     exact dvd_add (f.discarded hl hw hc y h) ih
   · rw[Bool.eq_false_iff.mpr h,cond_false,f.addOne,add_assoc,add_sub_add_left_eq_sub]
     exact ih

theorem check_dvd (hl:l≤m) (hw:f.wt H ≤ n) (hc:f.kills H ks)
 (h:f.z^l ∣ f.T H) (xs ys:Tape)
 (he:f.z^l ∣ f.sumRows H (expand m n ks xs ys)) : f.z^l ∣ f.sumRows H ys:=by
 induction xs with
 | nil=>exact he
 | cons x xs ih=>
   rw[expand] at he
   have hm:=dvd_add (f.carry_dvd hl hw hc (expand m n ks xs ys) (expose x)) he
   rw[sub_add_cancel] at hm
   exact ih ((dvd_add_right (f.row_dvd H x h)).mp hm)

theorem all_zero (xs:Tape) (hh:xs.all (fun x=>decide (x.val=0))=true) :
 f.sumRows H xs=0:=by
 induction xs with
 | nil=>rfl
 | cons x xs ih=>
   rw[List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at hh
   rw[sumRows,ih hh.2,atom,hh.1]
   simp

theorem verify (hl:l≤m) (hw:f.wt H ≤ n) (hc:f.kills H ks)
 (h:f.z^l ∣ f.T H) (xs ys:Tape) (he:test m n ks xs ys=true) : f.z^l ∣ f.sumRows H ys:=by
 apply f.check_dvd hl hw hc h xs ys
 rw[f.all_zero _ he]
 exact dvd_zero _

end Frame
end
end
section
noncomputable section

structure Combination where
 first : Key
 extra : List (ℕ×Key)

structure FreeRow where
 val : ℤ
 exp : ℕ
 g : Combination

def build (v:ℤ) (e:ℕ) : List (ℕ×Key)→Tape→Tape
 | [],us=>us
 | (n,k)::ls,us=>build v e ls (⟨k,e,v*n⟩::us)

def weigh (v:ℤ) (e:ℕ) (g:Combination) (xs:Tape) :=
 build v e g.extra (⟨g.first,e,v⟩::xs)

def extend : List FreeRow→Tape
 | []=>[]
 | f::fs=>weigh f.val f.exp f.g (extend fs)

def pay (m n:ℕ) (ks:List Key) (rows:Tape) (u e:ℕ) (g:Combination) (rs:List FreeRow) :=
 test m n ks rows (carry m n ks [] (weigh (-(u:ℤ)) e g (extend rs)))

namespace Frame
variable {R:Type} [CommRing R] (f:Frame R) (H:R)

def finish : List (ℕ×Key)→R→R
 | [],V=>V
 | (n,k)::ls,V=>finish ls (V+n • f.act k H)

def target (g:Combination) : R := f.finish H g.extra (f.act g.first H)

def free : List FreeRow→Prop
 | []=>True
 | x::xs=>f.target H x.g=0 ∧ free xs

theorem build_eq (v:ℤ) (e:ℕ) (ls:List (ℕ×Key)) (V zrem:R) (ys:Tape)
 (hy:f.sumRows H ys=v*f.z^e*f.T V+zrem) :
 f.sumRows H (build v e ls ys)=v*f.z^e*f.T (f.finish H ls V)+zrem:=by
 induction ls generalizing V ys with
 | nil=>exact hy
 | cons y ls ih=>
   obtain ⟨n,k⟩:=y
   rw[build,finish]
   apply ih
   rw[sumRows,hy,atom,map_add,map_nsmul,nsmul_eq_mul]
   simp only [Int.cast_mul, Int.cast_natCast]
   ring

theorem weigh_eq (v:ℤ) (e:ℕ) (g:Combination) (ys:Tape):
 f.sumRows H (weigh v e g ys)=v*f.z^e*f.T (f.target H g)+f.sumRows H ys:=
 f.build_eq H _ _ _ _ _ _ rfl

theorem extend_eq (rs:List FreeRow) (hf:f.free H rs):f.sumRows H (extend rs)=0:=by
 induction rs with
 | nil=>rfl
 | cons r rs ih=>
   rw[free] at hf
   rw[extend,f.weigh_eq,hf.1,map_zero,mul_zero,ih hf.2,add_zero]

variable {H} {m n l:ℕ}
theorem gain (hw:f.wt H ≤ n) (hl:l ≤ m) (h:f.z^l ∣ f.T H)
 (ks:List Key) (hc:f.kills H ks) (xs:Tape) (u e:ℕ) (g:Combination)
 (rs:List FreeRow) (hf:f.free H rs) (he:pay m n ks xs u e g rs=true) :
 f.z^l ∣ (u:R)*(f.z^e*f.T (f.target H g)):=by
 have h₁:=f.verify hl hw hc h xs _ he
 have h₂:=dvd_add (f.carry_dvd hl hw hc [] (weigh (-(u:ℤ)) e g (extend rs))) h₁
 rw[sub_add_cancel,sumRows,add_zero,f.weigh_eq,f.extend_eq H rs hf,add_zero,Int.cast_neg,
     Int.cast_natCast,neg_mul,neg_mul,mul_assoc] at h₂
 exact dvd_neg.mp h₂

end Frame
end
end
end Aster71.SparseJet
noncomputable section
namespace Aster71.Contact.Triple.SevenTen
set_option autoImplicit false
set_option linter.all false
open MvPolynomial
variable {k:Type} [Field k]
set_option maxHeartbeats 4000000
set_option maxRecDepth 60000
def jetFrame (α β:k):Aster71.SparseJet.Frame (Form k) where
 z:=lineX α
 T:=(tube α β).toRingHom
 p:=fun i=> (pderiv (R:=Polynomial k) i).toLinearMap.toAddMonoidHom
 wt:=Raw.index
 price:=by
   intro i F hn
   change pderiv i F ≠ 0 at hn
   have hl:i.val ≤ weightedTotalDegree Fin.val F := le_of_not_gt (fun h=>hn (gone h))
   change weightedTotalDegree Fin.val (pderiv i F)+i.val ≤ weightedTotalDegree Fin.val F
   exact (Nat.add_le_add_right (weightedTotalDegree_pderiv_le_sub Fin.val i F) i.val).trans_eq
     (Nat.sub_add_cancel hl)
 flip:=pderiv_comm
 keep:=by
   intro i n v F
   change pderiv i ((v:Form k)*lineX α^n*F)=(v:Form k)*lineX α^n*pderiv i F
   rw[lineX,←map_pow,←map_intCast (MvPolynomial.C (σ:=Fin 4) (R:=Polynomial k)),
      ←map_mul,pderiv_C_mul]
 dvd:=fun i _ _ h=>partial_local i h
 jet0:=jet0
 jet1:=jet1
 jet2:=jet2
 jet3:=jet3

end Aster71.Contact.Triple.SevenTen
end
section
section
set_option linter.all false
section SlopeRows
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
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

namespace Triple
local notation "pd" => MvPolynomial.pderiv

variable[CharP k 2130706433]
open Aster71.Bevel
namespace SevenTen
set_option Elab.async false
variable(α β:k)
local notation "T" => tube α β
local notation "z" => lineX α
-- PD and PL record derivative indices from the outside in.
local notation "PD00" t:max => (pd 0 (pd 0 t))
local notation "PD000" t:max => (pd 0 (pd 0 (pd 0 t)))
local notation "PD0000" t:max => (pd 0 (pd 0 (pd 0 (pd 0 t))))
local notation "PD00000" t:max => (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 t)))))
local notation "PD000000" t:max => (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 t))))))
local notation "PD000001" t:max => (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 t))))))
local notation "PD00001" t:max => (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 t)))))
local notation "PD000011" t:max => (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 t))))))
local notation "PD0001" t:max => (pd 0 (pd 0 (pd 0 (pd 1 t))))
local notation "PD00011" t:max => (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 t)))))
local notation "PD000111" t:max => (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 t))))))
local notation "PD001" t:max => (pd 0 (pd 0 (pd 1 t)))
local notation "PD0011" t:max => (pd 0 (pd 0 (pd 1 (pd 1 t))))
local notation "PD00111" t:max => (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 t)))))
local notation "PD01" t:max => (pd 0 (pd 1 t))
local notation "PD011" t:max => (pd 0 (pd 1 (pd 1 t)))
local notation "PD11" t:max => (pd 1 (pd 1 t))
local notation "PD111" t:max => (pd 1 (pd 1 (pd 1 t)))
-- End of the local derivative notation.
theorem flip10(F:Form k):pd 1 (pd 0 F)=pd 0 (pd 1 F):=pderiv_comm _ _ _
theorem flip20(F:Form k):pd 2 (pd 0 F)=pd 0 (pd 2 F):=pderiv_comm _ _ _
theorem flip21(F:Form k):pd 2 (pd 1 F)=pd 1 (pd 2 F):=pderiv_comm _ _ _
theorem flip30(F:Form k):pd 3 (pd 0 F)=pd 0 (pd 3 F):=pderiv_comm _ _ _
theorem flip31(F:Form k):pd 3 (pd 1 F)=pd 1 (pd 3 F):=pderiv_comm _ _ _
theorem flip32(F:Form k):pd 3 (pd 2 F)=pd 2 (pd 3 F):=pderiv_comm _ _ _
theorem die11111111(hi:Raw.index H≤7):(PD11 (PD111 (PD111 H)))=0:=
 gone (lt_of_le_of_lt (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 1 hi))))))) Dp)
theorem die1111112(hi:Raw.index H≤7):(PD111 (PD111 (pd 2 H)))=0:=
 gone (lt_of_le_of_lt (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 2 hi)))))) Dp)
theorem die111113(hi:Raw.index H≤7):(PD11 (PD111 (pd 3 H)))=0:=
 gone (lt_of_le_of_lt (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 3 hi))))) Dp)
theorem die111122(hi:Raw.index H≤7):(PD11 (PD11 (pd 2 (pd 2 H))))=0:=
 gone (lt_of_le_of_lt (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 2 (index_lo 2 hi))))) Dp)
theorem die11123(hi:Raw.index H≤7):(PD111 (pd 2 (pd 3 H)))=0:=
 gone (lt_of_le_of_lt (index_lo 1 (index_lo 1 (index_lo 2 (index_lo 3 hi)))) Dp)
theorem die11222(hi:Raw.index H≤7):(PD11 (pd 2 (pd 2 (pd 2 H))))=0:=
 gone (lt_of_le_of_lt (index_lo 1 (index_lo 2 (index_lo 2 (index_lo 2 hi)))) Dp)
theorem die1133(hi:Raw.index H≤7):(PD11 (pd 3 (pd 3 H)))=0:=
 gone (lt_of_le_of_lt (index_lo 1 (index_lo 3 (index_lo 3 hi))) Dp)
theorem die1223(hi:Raw.index H≤7):(pd 1 (pd 2 (pd 2 (pd 3 H))))=0:=
 gone (lt_of_le_of_lt (index_lo 2 (index_lo 2 (index_lo 3 hi))) Dp)
theorem die2222(hi:Raw.index H≤7):(pd 2 (pd 2 (pd 2 (pd 2 H))))=0:=
 gone (lt_of_le_of_lt (index_lo 2 (index_lo 2 (index_lo 2 hi))) Dp)
theorem die2223(hi:Raw.index H≤7):(pd 2 (pd 2 (pd 2 (pd 3 H))))=0:=
 gone (lt_of_le_of_lt (index_lo 2 (index_lo 2 (index_lo 3 hi))) Dp)
theorem die233(hi:Raw.index H≤7):(pd 2 (pd 3 (pd 3 H)))=0:=
 gone (lt_of_le_of_lt (index_lo 3 (index_lo 3 hi)) Dp)
theorem die333(hi:Raw.index H≤7):(pd 3 (pd 3 (pd 3 H)))=0:=
 gone (lt_of_le_of_lt (index_lo 3 (index_lo 3 hi)) Dp)

end SevenTen
end Triple
end Aster71.Contact
end
end SlopeRows
end
end
section
set_option linter.all false
section SlopeRows
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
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

namespace Triple
local notation "pd" => MvPolynomial.pderiv

variable[CharP k 2130706433]
open Aster71.Bevel
namespace SevenTen
set_option Elab.async false
variable(α β:k)
local notation "T" => tube α β
local notation "z" => lineX α
-- PD and PL record derivative indices from the outside in.
local notation "PD000" t:max => (pd 0 (pd 0 (pd 0 t)))
local notation "PD00000" t:max => (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 t)))))
local notation "PD0000000" t:max => (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 t)))))))
local notation "PD00000000" t:max => (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 t))))))))
local notation "PD000000000" t:max => (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 t)))))))))
local notation "PD00000001" t:max => (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 t))))))))
local notation "PD0000001" t:max => (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 t)))))))
local notation "PD00000011" t:max => (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 t))))))))
local notation "PD00000111" t:max => (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 t))))))))
local notation "PD000011" t:max => (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 t))))))
local notation "PD0000111" t:max => (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 t)))))))
local notation "PD0001" t:max => (pd 0 (pd 0 (pd 0 (pd 1 t))))
local notation "PD00011" t:max => (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 t)))))
local notation "PL0000" t:max => (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 t))))
local notation "PL00000" t:max => (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 t)))))
local notation "PL000000001" t:max => (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 t)))))))))
local notation "PL0000001" t:max => (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 t)))))))
local notation "PL00000011" t:max => (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 t))))))))
local notation "PL11" t:max => (partial_local 1 (partial_local 1 t))
local notation "PL2" t:max => (partial_local 2 t)
local notation "PL3" t:max => (partial_local 3 t)
-- End of the local derivative notation.
theorem force0001111111(hi:Raw.index H≤7)
  (h:z^m∣T H):z^(min m 10-8)∣T (PD00011 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=8)
 apply strip_unit (small_unit (n:=60) Dp Dp)
 exact (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [] True.intro
  [⟨⟨9,0,0,1⟩,2,-5⟩,⟨⟨10,0,0,0⟩,5,2⟩] 60 8 ⟨⟨3,7,0,0⟩,[]⟩
  [] True.intro Kq

theorem force0000111112(hi:Raw.index H≤7)
  (h:z^m∣T H):z^(min m 10-8)∣T (PD0000111 (pd 1 (pd 1 (pd 2 H)))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=8)
 apply strip_unit (small_unit (n:=1260) Dp Dp)
 exact (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [] True.intro
  [⟨⟨8,1,0,1⟩,1,45⟩,⟨⟨9,0,0,1⟩,2,-5⟩,⟨⟨9,1,0,0⟩,4,-25⟩,⟨⟨10,0,0,0⟩,5,6⟩] 1260 8 ⟨⟨4,5,1,0⟩,[]⟩
  [] True.intro Kq

theorem force0000011122(hi:Raw.index H≤7)
  (h:z^m∣T H):z^(min m 10-8)∣T (PD00000111 (pd 2 (pd 2 H))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=8)
 apply strip_unit (small_unit (n:=5040) Dp Dp)
 exact (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [] True.intro
  [⟨⟨9,0,0,1⟩,2,-5⟩,⟨⟨10,0,0,0⟩,5,18⟩,⟨⟨8,1,0,1⟩,1,90⟩,⟨⟨9,1,0,0⟩,4,-100⟩,⟨⟨7,2,0,1⟩,0,-180⟩,⟨⟨8,2,0,0⟩,3,135⟩] 5040 8 ⟨⟨5,3,2,0⟩,[]⟩
  [] True.intro Kq

theorem force0000011113(hi:Raw.index H≤7)
  (h:z^m∣T H):z^(min m 10-8)∣T (PD00000111 (pd 1 (pd 3 H))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=8)
 apply strip_unit (small_unit (n:=1260) Dp Dp)
 exact (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [] True.intro
  [⟨⟨8,0,1,1⟩,0,-15⟩,⟨⟨9,0,1,0⟩,3,10⟩,⟨⟨10,0,0,0⟩,5,-2⟩] 1260 8 ⟨⟨5,4,0,1⟩,[]⟩
  [] True.intro Kq

theorem force0000001222(hi:Raw.index H≤7)
  (h:z^m∣T H):z^(min m 10-8)∣T (PD0000001 (pd 2 (pd 2 (pd 2 H)))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=8)
 apply strip_unit (small_unit (n:=20160) Dp Dp)
 exact (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [] True.intro
  [⟨⟨9,0,0,1⟩,2,440⟩,⟨⟨10,0,0,0⟩,5,-171⟩,⟨⟨8,1,0,1⟩,1,-1890⟩,⟨⟨9,1,0,0⟩,4,550⟩,⟨⟨7,2,0,1⟩,0,1800⟩,⟨⟨5,5,0,0⟩,0,252⟩,⟨⟨8,2,0,0⟩,3,-225⟩,⟨⟨6,4,0,0⟩,1,-630⟩] 20160 8 ⟨⟨6,1,3,0⟩,[]⟩
  [] True.intro Kq

theorem force0000001123(hi:Raw.index H≤7)
  (h:z^m∣T H):z^(min m 10-8)∣T (PD00000011 (pd 2 (pd 3 H))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=8)
 apply strip_unit (small_unit (n:=30240) Dp Dp)
 exact (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [] True.intro
  [⟨⟨9,0,0,1⟩,2,-620⟩,⟨⟨10,0,0,0⟩,5,-99⟩,⟨⟨8,0,1,1⟩,0,270⟩,⟨⟨9,0,1,0⟩,3,650⟩,⟨⟨8,1,0,1⟩,1,1350⟩,⟨⟨9,1,0,0⟩,4,600⟩,⟨⟨7,2,0,1⟩,0,-720⟩,⟨⟨8,2,0,0⟩,3,-675⟩,⟨⟨6,4,0,0⟩,1,210⟩,⟨⟨8,1,1,0⟩,2,-2520⟩,⟨⟨7,2,1,0⟩,1,2520⟩,⟨⟨6,3,1,0⟩,0,-840⟩] 30240 8 ⟨⟨6,2,1,1⟩,[]⟩
  [] True.intro Kq

theorem force0000000223(hi:Raw.index H≤7)
  (h:z^m∣T H):z^(min m 10-8)∣T (PD0000000 (pd 2 (pd 2 (pd 3 H)))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=8)
 apply strip_unit (small_unit (n:=8640) Dp Dp)
 exact (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [] True.intro
  [⟨⟨9,0,0,1⟩,2,350⟩,⟨⟨10,0,0,0⟩,5,123⟩,⟨⟨8,0,1,1⟩,0,-90⟩,⟨⟨9,0,1,0⟩,3,-500⟩,⟨⟨8,1,0,1⟩,1,-720⟩,⟨⟨9,1,0,0⟩,4,-600⟩,⟨⟨7,2,0,1⟩,0,360⟩,⟨⟨8,2,0,0⟩,3,675⟩,⟨⟨6,4,0,0⟩,1,-210⟩,⟨⟨8,1,1,0⟩,2,1890⟩,⟨⟨7,2,1,0⟩,1,-2160⟩,⟨⟨6,3,1,0⟩,0,840⟩] 8640 8 ⟨⟨7,0,2,1⟩,[]⟩
  [] True.intro Kq

theorem force0000000133(hi:Raw.index H≤7)
  (h:z^m∣T H):z^(min m 10-8)∣T (PD00000001 (pd 3 (pd 3 H))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=8)
 apply strip_unit (small_unit (n:=12960) Dp Dp)
 exact (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [] True.intro
  [⟨⟨9,0,0,1⟩,2,-310⟩,⟨⟨10,0,0,0⟩,5,-87⟩,⟨⟨8,0,1,1⟩,0,-180⟩,⟨⟨9,0,1,0⟩,3,350⟩,⟨⟨8,1,0,1⟩,1,1080⟩,⟨⟨9,1,0,0⟩,4,500⟩,⟨⟨8,0,2,0⟩,1,360⟩,⟨⟨7,2,0,1⟩,0,-720⟩,⟨⟨8,2,0,0⟩,3,-675⟩,⟨⟨6,4,0,0⟩,1,210⟩,⟨⟨8,1,1,0⟩,2,-1890⟩,⟨⟨7,1,2,0⟩,0,-360⟩,⟨⟨7,2,1,0⟩,1,2520⟩,⟨⟨6,3,1,0⟩,0,-840⟩] 12960 8 ⟨⟨7,1,0,2⟩,[]⟩
  [] True.intro Kq

theorem force000001111111(hi:Raw.index H≤7)
  (h:z^m∣T H):z^(min m 10-9)∣T (PD00000111 (pd 1 (pd 1 (pd 1 (pd 1 H))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=9)
 apply strip_unit (small_unit (n:=792) Dp Dp)
 exact (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [] True.intro
  [⟨⟨12,0,0,0⟩,4,1⟩] 792 9 ⟨⟨5,7,0,0⟩,[]⟩
  [] True.intro Kq

theorem force000000111112(hi:Raw.index H≤7)
  (h:z^m∣T H):z^(min m 10-9)∣T (pd 0 (PD00000111 (pd 1 (pd 1 (pd 2 H))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=9)
 apply strip_unit (small_unit (n:=11088) Dp Dp)
 exact (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [] True.intro
  [⟨⟨11,1,0,0⟩,3,-12⟩,⟨⟨12,0,0,0⟩,4,5⟩] 11088 9 ⟨⟨6,5,1,0⟩,[]⟩
  [] True.intro Kq

theorem force000000011122(hi:Raw.index H≤7)
  (h:z^m∣T H):z^(min m 10-9)∣T (PD000 (PD0000111 (pd 2 (pd 2 H)))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=9)
 apply strip_unit (small_unit (n:=15840) Dp Dp)
 exact (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [] True.intro
  [⟨⟨10,2,0,0⟩,2,33⟩,⟨⟨11,1,0,0⟩,3,-36⟩,⟨⟨12,0,0,0⟩,4,10⟩] 15840 9 ⟨⟨7,3,2,0⟩,[]⟩
  [] True.intro Kq

theorem force000000011113(hi:Raw.index H≤7)
  (h:z^m∣T H):z^(min m 10-9)∣T (PD000 (PD0000111 (pd 1 (pd 3 H)))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=9)
 apply strip_unit (small_unit (n:=23760) Dp Dp)
 exact (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [] True.intro
  [⟨⟨11,0,1,0⟩,2,12⟩,⟨⟨12,0,0,0⟩,4,-5⟩] 23760 9 ⟨⟨7,4,0,1⟩,[]⟩
  [] True.intro Kq

theorem force000000001222(hi:Raw.index H≤7)
  (h:z^m∣T H):z^(min m 10-9)∣T (PD00000 (PD0001 (pd 2 (pd 2 (pd 2 H))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=9)
 apply strip_unit (small_unit (n:=15840) Dp Dp)
 exact (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [] True.intro
  [⟨⟨9,3,0,0⟩,1,-220⟩,⟨⟨10,2,0,0⟩,2,462⟩,⟨⟨11,1,0,0⟩,3,-324⟩,⟨⟨12,0,0,0⟩,4,75⟩] 15840 9 ⟨⟨8,1,3,0⟩,[]⟩
  [] True.intro Kq

theorem force000000001123(hi:Raw.index H≤7)
  (h:z^m∣T H):z^(min m 10-9)∣T (PD00000 (PD00011 (pd 2 (pd 3 H)))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=9)
 apply strip_unit (small_unit (n:=23760) Dp Dp)
 exact (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [] True.intro
  [⟨⟨10,1,1,0⟩,1,-44⟩,⟨⟨11,0,1,0⟩,2,28⟩,⟨⟨11,1,0,0⟩,3,24⟩,⟨⟨12,0,0,0⟩,4,-15⟩] 23760 9 ⟨⟨8,2,1,1⟩,[]⟩
  [] True.intro Kq

theorem force000000000223(hi:Raw.index H≤7)
  (h:z^m∣T H):z^(min m 10-9)∣T (PD000000000 (pd 2 (pd 2 (pd 3 H)))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=9)
 apply strip_unit (small_unit (n:=15840) Dp Dp)
 exact (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [] True.intro
  [⟨⟨9,2,1,0⟩,0,660⟩,⟨⟨10,1,1,0⟩,1,-1056⟩,⟨⟨11,0,1,0⟩,2,420⟩,⟨⟨10,2,0,0⟩,2,-462⟩,⟨⟨11,1,0,0⟩,3,720⟩,⟨⟨12,0,0,0⟩,4,-275⟩] 15840 9 ⟨⟨9,0,2,1⟩,[]⟩
  [] True.intro Kq

theorem force000000000133(hi:Raw.index H≤7)
  (h:z^m∣T H):z^(min m 10-9)∣T (PD000 (PD0000001 (pd 3 (pd 3 H)))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=9)
 apply strip_unit (small_unit (n:=23760) Dp Dp)
 exact (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [] True.intro
  [⟨⟨10,0,2,0⟩,0,66⟩,⟨⟨11,0,1,0⟩,2,-84⟩,⟨⟨12,0,0,0⟩,4,25⟩] 23760 9 ⟨⟨9,1,0,2⟩,[]⟩
  [] True.intro Kq


end SevenTen
end Triple
end Aster71.Contact
end
end SlopeRows
end
