import ProximityPrize.SubmissionLower.HarvestFive18
set_option autoImplicit false
section
set_option Elab.async false
set_option linter.all false

-- Each item records a mixed partial, a power of lineX and an integer coefficient.
-- Equal monomials are collected before the next differentiation.
-- carry keeps the terms relevant modulo z^m under the stated weight bound.
section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 60000
set_option linter.all false
namespace Aster71.SparseJet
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
end Aster71.SparseJet

namespace Aster71.SparseJet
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
end Aster71.SparseJet

namespace Aster71.SparseJet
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
end Aster71.SparseJet

namespace Aster71.SparseJet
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
end Aster71.SparseJet

namespace Aster71.SparseJet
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
end Aster71.SparseJet

noncomputable section
namespace Aster71.Contact.Triple.SevenTen
open MvPolynomial
variable {k:Type} [Field k]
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

end
end
section
set_option Elab.async false
set_option linter.all false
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

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

namespace Triple
local notation "pd" => MvPolynomial.pderiv

variable [CharP k 2130706433]
open Aster71.Bevel
namespace SevenTen
set_option Elab.async false
variable (α β : k)
local notation "T" => tube α β
local notation "z" => lineX α
theorem flip10 (F : Form k) : pd 1 (pd 0 F) = pd 0 (pd 1 F) := pderiv_comm _ _ _
theorem flip20 (F : Form k) : pd 2 (pd 0 F) = pd 0 (pd 2 F) := pderiv_comm _ _ _
theorem flip21 (F : Form k) : pd 2 (pd 1 F) = pd 1 (pd 2 F) := pderiv_comm _ _ _
theorem flip30 (F : Form k) : pd 3 (pd 0 F) = pd 0 (pd 3 F) := pderiv_comm _ _ _
theorem flip31 (F : Form k) : pd 3 (pd 1 F) = pd 1 (pd 3 F) := pderiv_comm _ _ _
theorem flip32 (F : Form k) : pd 3 (pd 2 F) = pd 2 (pd 3 F) := pderiv_comm _ _ _
theorem nay0 (hi : Raw.index H≤7) : (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))=0 :=
  gone (lt_of_le_of_lt (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 1 hi))))))) (by decide))
theorem nau2 (hi : Raw.index H≤7) : (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))=0 :=
  gone (lt_of_le_of_lt (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 2 hi)))))) (by decide))
theorem naq7 (hi : Raw.index H≤7) : (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H))))))=0 :=
  gone (lt_of_le_of_lt (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 3 hi))))) (by decide))
theorem nav0 (hi : Raw.index H≤7) : (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H))))))=0 :=
  gone (lt_of_le_of_lt (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 2 (index_lo 2 hi))))) (by decide))
theorem naA2 (hi : Raw.index H≤7) : (pd 1 (pd 1 (pd 1 (pd 2 (pd 3 H)))))=0 :=
  gone (lt_of_le_of_lt (index_lo 1 (index_lo 1 (index_lo 2 (index_lo 3 hi)))) (by decide))
theorem naA3 (hi : Raw.index H≤7) : (pd 1 (pd 1 (pd 2 (pd 2 (pd 2 H)))))=0 :=
  gone (lt_of_le_of_lt (index_lo 1 (index_lo 2 (index_lo 2 (index_lo 2 hi)))) (by decide))
theorem naE8 (hi : Raw.index H≤7) : (pd 1 (pd 1 (pd 3 (pd 3 H))))=0 :=
  gone (lt_of_le_of_lt (index_lo 1 (index_lo 3 (index_lo 3 hi))) (by decide))
theorem naL5 (hi : Raw.index H≤7) : (pd 1 (pd 2 (pd 2 (pd 3 H))))=0 :=
  gone (lt_of_le_of_lt (index_lo 2 (index_lo 2 (index_lo 3 hi))) (by decide))
theorem die2222 (hi : Raw.index H≤7) : (pd 2 (pd 2 (pd 2 (pd 2 H))))=0 :=
  gone (lt_of_le_of_lt (index_lo 2 (index_lo 2 (index_lo 2 hi))) (by decide))
theorem nbF1 (hi : Raw.index H≤7) : (pd 2 (pd 2 (pd 2 (pd 3 H))))=0 :=
  gone (lt_of_le_of_lt (index_lo 2 (index_lo 2 (index_lo 3 hi))) (by decide))
theorem die233 (hi : Raw.index H≤7) : (pd 2 (pd 3 (pd 3 H)))=0 :=
  gone (lt_of_le_of_lt (index_lo 3 (index_lo 3 hi)) (by decide))
theorem die333 (hi : Raw.index H≤7) : (pd 3 (pd 3 (pd 3 H)))=0 :=
  gone (lt_of_le_of_lt (index_lo 3 (index_lo 3 hi)) (by decide))

end SevenTen
end Triple
end Aster71.Contact
end
end SlopeRows
end
end
section
set_option Elab.async false
set_option linter.all false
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

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

namespace Triple
local notation "pd" => MvPolynomial.pderiv

variable [CharP k 2130706433]
open Aster71.Bevel
namespace SevenTen
set_option Elab.async false
variable (α β : k)
open Aster71.SparseJet (Frame)
local notation "T" => tube α β
local notation "z" => lineX α

theorem nl3A (hi : Raw.index H≤7)
    (h : z^m ∣ T H) : z^(min m 10-8) ∣ T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=8)
 apply strip_unit (small_unit (n:=60) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [] True.intro
  [⟨⟨9,0,0,1⟩,2,-5⟩,⟨⟨10,0,0,0⟩,5,2⟩] 60 8 ⟨⟨3,7,0,0⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl3x (hi : Raw.index H≤7)
    (h : z^m ∣ T H) : z^(min m 10-8) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=8)
 apply strip_unit (small_unit (n:=1260) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [] True.intro
  [⟨⟨8,1,0,1⟩,1,45⟩,⟨⟨9,0,0,1⟩,2,-5⟩,⟨⟨9,1,0,0⟩,4,-25⟩,⟨⟨10,0,0,0⟩,5,6⟩] 1260 8 ⟨⟨4,5,1,0⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl3u (hi : Raw.index H≤7)
    (h : z^m ∣ T H) : z^(min m 10-8) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=8)
 apply strip_unit (small_unit (n:=5040) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [] True.intro
  [⟨⟨9,0,0,1⟩,2,-5⟩,⟨⟨10,0,0,0⟩,5,18⟩,⟨⟨8,1,0,1⟩,1,90⟩,⟨⟨9,1,0,0⟩,4,-100⟩,⟨⟨7,2,0,1⟩,0,-180⟩,⟨⟨8,2,0,0⟩,3,135⟩] 5040 8 ⟨⟨5,3,2,0⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl3t (hi : Raw.index H≤7)
    (h : z^m ∣ T H) : z^(min m 10-8) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=8)
 apply strip_unit (small_unit (n:=1260) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [] True.intro
  [⟨⟨8,0,1,1⟩,0,-15⟩,⟨⟨9,0,1,0⟩,3,10⟩,⟨⟨10,0,0,0⟩,5,-2⟩] 1260 8 ⟨⟨5,4,0,1⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl3r (hi : Raw.index H≤7)
    (h : z^m ∣ T H) : z^(min m 10-8) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 (pd 2 H)))))))))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=8)
 apply strip_unit (small_unit (n:=20160) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [] True.intro
  [⟨⟨9,0,0,1⟩,2,440⟩,⟨⟨10,0,0,0⟩,5,-171⟩,⟨⟨8,1,0,1⟩,1,-1890⟩,⟨⟨9,1,0,0⟩,4,550⟩,⟨⟨7,2,0,1⟩,0,1800⟩,⟨⟨5,5,0,0⟩,0,252⟩,⟨⟨8,2,0,0⟩,3,-225⟩,⟨⟨6,4,0,0⟩,1,-630⟩] 20160 8 ⟨⟨6,1,3,0⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl3q (hi : Raw.index H≤7)
    (h : z^m ∣ T H) : z^(min m 10-8) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 3 H)))))))))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=8)
 apply strip_unit (small_unit (n:=30240) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [] True.intro
  [⟨⟨9,0,0,1⟩,2,-620⟩,⟨⟨10,0,0,0⟩,5,-99⟩,⟨⟨8,0,1,1⟩,0,270⟩,⟨⟨9,0,1,0⟩,3,650⟩,⟨⟨8,1,0,1⟩,1,1350⟩,⟨⟨9,1,0,0⟩,4,600⟩,⟨⟨7,2,0,1⟩,0,-720⟩,⟨⟨8,2,0,0⟩,3,-675⟩,⟨⟨6,4,0,0⟩,1,210⟩,⟨⟨8,1,1,0⟩,2,-2520⟩,⟨⟨7,2,1,0⟩,1,2520⟩,⟨⟨6,3,1,0⟩,0,-840⟩] 30240 8 ⟨⟨6,2,1,1⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl3o (hi : Raw.index H≤7)
    (h : z^m ∣ T H) : z^(min m 10-8) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 3 H)))))))))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=8)
 apply strip_unit (small_unit (n:=8640) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [] True.intro
  [⟨⟨9,0,0,1⟩,2,350⟩,⟨⟨10,0,0,0⟩,5,123⟩,⟨⟨8,0,1,1⟩,0,-90⟩,⟨⟨9,0,1,0⟩,3,-500⟩,⟨⟨8,1,0,1⟩,1,-720⟩,⟨⟨9,1,0,0⟩,4,-600⟩,⟨⟨7,2,0,1⟩,0,360⟩,⟨⟨8,2,0,0⟩,3,675⟩,⟨⟨6,4,0,0⟩,1,-210⟩,⟨⟨8,1,1,0⟩,2,1890⟩,⟨⟨7,2,1,0⟩,1,-2160⟩,⟨⟨6,3,1,0⟩,0,840⟩] 8640 8 ⟨⟨7,0,2,1⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl3n (hi : Raw.index H≤7)
    (h : z^m ∣ T H) : z^(min m 10-8) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (pd 3 H)))))))))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=8)
 apply strip_unit (small_unit (n:=12960) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [] True.intro
  [⟨⟨9,0,0,1⟩,2,-310⟩,⟨⟨10,0,0,0⟩,5,-87⟩,⟨⟨8,0,1,1⟩,0,-180⟩,⟨⟨9,0,1,0⟩,3,350⟩,⟨⟨8,1,0,1⟩,1,1080⟩,⟨⟨9,1,0,0⟩,4,500⟩,⟨⟨8,0,2,0⟩,1,360⟩,⟨⟨7,2,0,1⟩,0,-720⟩,⟨⟨8,2,0,0⟩,3,-675⟩,⟨⟨6,4,0,0⟩,1,210⟩,⟨⟨8,1,1,0⟩,2,-1890⟩,⟨⟨7,1,2,0⟩,0,-360⟩,⟨⟨7,2,1,0⟩,1,2520⟩,⟨⟨6,3,1,0⟩,0,-840⟩] 12960 8 ⟨⟨7,1,0,2⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl3s (hi : Raw.index H≤7)
    (h : z^m ∣ T H) : z^(min m 10-9) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=9)
 apply strip_unit (small_unit (n:=792) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [] True.intro
  [⟨⟨12,0,0,0⟩,4,1⟩] 792 9 ⟨⟨5,7,0,0⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl3p (hi : Raw.index H≤7)
    (h : z^m ∣ T H) : z^(min m 10-9) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=9)
 apply strip_unit (small_unit (n:=11088) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [] True.intro
  [⟨⟨11,1,0,0⟩,3,-12⟩,⟨⟨12,0,0,0⟩,4,5⟩] 11088 9 ⟨⟨6,5,1,0⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl3m (hi : Raw.index H≤7)
    (h : z^m ∣ T H) : z^(min m 10-9) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=9)
 apply strip_unit (small_unit (n:=15840) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [] True.intro
  [⟨⟨10,2,0,0⟩,2,33⟩,⟨⟨11,1,0,0⟩,3,-36⟩,⟨⟨12,0,0,0⟩,4,10⟩] 15840 9 ⟨⟨7,3,2,0⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl3l (hi : Raw.index H≤7)
    (h : z^m ∣ T H) : z^(min m 10-9) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=9)
 apply strip_unit (small_unit (n:=23760) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [] True.intro
  [⟨⟨11,0,1,0⟩,2,12⟩,⟨⟨12,0,0,0⟩,4,-5⟩] 23760 9 ⟨⟨7,4,0,1⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl3k (hi : Raw.index H≤7)
    (h : z^m ∣ T H) : z^(min m 10-9) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 (pd 2 H)))))))))))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=9)
 apply strip_unit (small_unit (n:=15840) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [] True.intro
  [⟨⟨9,3,0,0⟩,1,-220⟩,⟨⟨10,2,0,0⟩,2,462⟩,⟨⟨11,1,0,0⟩,3,-324⟩,⟨⟨12,0,0,0⟩,4,75⟩] 15840 9 ⟨⟨8,1,3,0⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl3j (hi : Raw.index H≤7)
    (h : z^m ∣ T H) : z^(min m 10-9) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 3 H)))))))))))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=9)
 apply strip_unit (small_unit (n:=23760) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [] True.intro
  [⟨⟨10,1,1,0⟩,1,-44⟩,⟨⟨11,0,1,0⟩,2,28⟩,⟨⟨11,1,0,0⟩,3,24⟩,⟨⟨12,0,0,0⟩,4,-15⟩] 23760 9 ⟨⟨8,2,1,1⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl3i (hi : Raw.index H≤7)
    (h : z^m ∣ T H) : z^(min m 10-9) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 3 H)))))))))))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=9)
 apply strip_unit (small_unit (n:=15840) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [] True.intro
  [⟨⟨9,2,1,0⟩,0,660⟩,⟨⟨10,1,1,0⟩,1,-1056⟩,⟨⟨11,0,1,0⟩,2,420⟩,⟨⟨10,2,0,0⟩,2,-462⟩,⟨⟨11,1,0,0⟩,3,720⟩,⟨⟨12,0,0,0⟩,4,-275⟩] 15840 9 ⟨⟨9,0,2,1⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl3h (hi : Raw.index H≤7)
    (h : z^m ∣ T H) : z^(min m 10-9) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (pd 3 H)))))))))))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=9)
 apply strip_unit (small_unit (n:=23760) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [] True.intro
  [⟨⟨10,0,2,0⟩,0,66⟩,⟨⟨11,0,1,0⟩,2,-84⟩,⟨⟨12,0,0,0⟩,4,25⟩] 23760 9 ⟨⟨9,1,0,2⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

end SevenTen
end Triple
end Aster71.Contact
end
end SlopeRows
end
end
section
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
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

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

namespace Triple
local notation "pd" => MvPolynomial.pderiv

variable [CharP k 2130706433]
open Aster71.Bevel
namespace SevenTen
set_option Elab.async false
variable (α β : k)
open Aster71.SparseJet (Frame)
local notation "T" => tube α β
local notation "z" => lineX α

theorem nl3I (hi : Raw.index H≤7)
    (h : z^m ∣ T H) : z^(min m 10-7) ∣ T (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=7)
 apply strip_unit (small_unit (n:=8) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [] True.intro
  [⟨⟨6,0,0,2⟩,0,28⟩,⟨⟨7,0,0,1⟩,3,-16⟩,⟨⟨8,0,0,0⟩,6,3⟩] 8 7 ⟨⟨1,7,0,0⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl3F (hi : Raw.index H≤7)
    (h : z^m ∣ T H) : z^(min m 10-7) ∣ T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=7)
 apply strip_unit (small_unit (n:=336) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [] True.intro
  [⟨⟨6,0,0,2⟩,0,-154⟩,⟨⟨7,0,0,1⟩,3,40⟩,⟨⟨8,0,0,0⟩,6,6⟩,⟨⟨2,6,0,0⟩,0,14⟩,⟨⟨6,1,0,1⟩,2,252⟩,⟨⟨3,5,0,0⟩,1,-56⟩,⟨⟨7,1,0,0⟩,5,-88⟩,⟨⟨4,3,0,1⟩,0,140⟩,⟨⟨5,2,0,1⟩,1,-336⟩,⟨⟨4,4,0,0⟩,2,35⟩,⟨⟨6,2,0,0⟩,4,70⟩] 336 7 ⟨⟨2,5,1,0⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl3C (hi : Raw.index H≤7)
    (h : z^m ∣ T H) : z^(min m 10-7) ∣ T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=7)
 apply strip_unit (small_unit (n:=1120) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [] True.intro
  [⟨⟨6,0,0,2⟩,0,112⟩,⟨⟨8,0,0,0⟩,6,-6⟩,⟨⟨2,6,0,0⟩,0,-28⟩,⟨⟨6,1,0,1⟩,2,-280⟩,⟨⟨3,5,0,0⟩,1,112⟩,⟨⟨7,1,0,0⟩,5,48⟩,⟨⟨4,3,0,1⟩,0,-140⟩,⟨⟨5,2,0,1⟩,1,336⟩,⟨⟨4,4,0,0⟩,2,-105⟩] 1120 7 ⟨⟨3,3,2,0⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl3B (hi : Raw.index H≤7)
    (h : z^m ∣ T H) : z^(min m 10-7) ∣ T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=7)
 apply strip_unit (small_unit (n:=1680) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [] True.intro
  [⟨⟨6,0,0,2⟩,0,126⟩,⟨⟨7,0,0,1⟩,3,-56⟩,⟨⟨8,0,0,0⟩,6,2⟩,⟨⟨2,6,0,0⟩,0,14⟩,⟨⟨6,0,1,1⟩,1,-224⟩,⟨⟨5,0,3,0⟩,0,56⟩,⟨⟨6,1,0,1⟩,2,84⟩,⟨⟨7,0,1,0⟩,4,80⟩,⟨⟨3,5,0,0⟩,1,-56⟩,⟨⟨7,1,0,0⟩,5,-40⟩,⟨⟨4,3,0,1⟩,0,140⟩,⟨⟨5,2,0,1⟩,1,-336⟩,⟨⟨4,4,0,0⟩,2,35⟩,⟨⟨6,2,0,0⟩,4,70⟩,⟨⟨5,1,1,1⟩,0,336⟩,⟨⟨5,1,2,0⟩,1,-168⟩] 1680 7 ⟨⟨3,4,0,1⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl3z (hi : Raw.index H≤7)
    (h : z^m ∣ T H) : z^(min m 10-7) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 (pd 2 H)))))))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=7)
 apply strip_unit (small_unit (n:=4480) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [] True.intro
  [⟨⟨6,0,0,2⟩,0,-154⟩,⟨⟨8,0,0,0⟩,6,12⟩,⟨⟨2,6,0,0⟩,0,70⟩,⟨⟨6,1,0,1⟩,2,420⟩,⟨⟨3,5,0,0⟩,1,-224⟩,⟨⟨7,1,0,0⟩,5,-96⟩,⟨⟨4,3,0,1⟩,0,420⟩,⟨⟨5,2,0,1⟩,1,-672⟩,⟨⟨4,4,0,0⟩,2,105⟩,⟨⟨6,2,0,0⟩,4,70⟩] 4480 7 ⟨⟨4,1,3,0⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl3y (hi : Raw.index H≤7)
    (h : z^m ∣ T H) : z^(min m 10-7) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 3 H)))))))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=7)
 apply strip_unit (small_unit (n:=2520) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [] True.intro
  [⟨⟨4,3,0,1⟩,0,-490⟩,⟨⟨3,4,1,0⟩,0,-140⟩,⟨⟨2,6,0,0⟩,0,14⟩,⟨⟨6,0,1,1⟩,1,14⟩,⟨⟨5,2,0,1⟩,1,1134⟩,⟨⟨4,3,1,0⟩,1,490⟩,⟨⟨3,5,0,0⟩,1,-112⟩,⟨⟨6,1,0,1⟩,2,-826⟩,⟨⟨5,2,1,0⟩,2,-630⟩,⟨⟨4,4,0,0⟩,2,630⟩,⟨⟨7,0,0,1⟩,3,184⟩,⟨⟨6,1,1,0⟩,3,350⟩,⟨⟨5,3,0,0⟩,3,-1120⟩,⟨⟨7,0,1,0⟩,4,-80⟩,⟨⟨6,2,0,0⟩,4,770⟩,⟨⟨7,1,0,0⟩,5,-192⟩,⟨⟨8,0,0,0⟩,6,11⟩] 2520 7 ⟨⟨4,2,1,1⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl3w (hi : Raw.index H≤7)
    (h : z^m ∣ T H) : z^(min m 10-7) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 3 H)))))))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=7)
 apply strip_unit (small_unit (n:=40320) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [] True.intro
  [⟨⟨6,0,0,2⟩,0,518⟩,⟨⟨7,0,0,1⟩,3,160⟩,⟨⟨8,0,0,0⟩,6,-32⟩,⟨⟨2,6,0,0⟩,0,-154⟩,⟨⟨6,0,1,1⟩,1,-224⟩,⟨⟨5,0,3,0⟩,0,616⟩,⟨⟨6,1,0,1⟩,2,-1820⟩,⟨⟨7,0,1,0⟩,4,-200⟩,⟨⟨3,5,0,0⟩,1,728⟩,⟨⟨7,1,0,0⟩,5,296⟩,⟨⟨4,3,0,1⟩,0,-1820⟩,⟨⟨5,2,0,1⟩,1,2688⟩,⟨⟨4,4,0,0⟩,2,-595⟩,⟨⟨6,2,0,0⟩,4,-490⟩,⟨⟨5,1,1,1⟩,0,336⟩,⟨⟨6,1,1,0⟩,3,1120⟩,⟨⟨3,4,1,0⟩,0,-280⟩,⟨⟨5,1,2,0⟩,1,-1848⟩,⟨⟨4,3,1,0⟩,1,1120⟩] 40320 7 ⟨⟨5,0,2,1⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl3v (hi : Raw.index H≤7)
    (h : z^m ∣ T H) : z^(min m 10-7) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (pd 3 H)))))))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=7)
 apply strip_unit (small_unit (n:=6048) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [] True.intro
  [⟨⟨6,0,0,2⟩,0,98⟩,⟨⟨7,0,0,1⟩,3,16⟩,⟨⟨8,0,0,0⟩,6,3⟩,⟨⟨2,6,0,0⟩,0,14⟩,⟨⟨6,0,1,1⟩,1,-336⟩,⟨⟨6,1,0,1⟩,2,84⟩,⟨⟨3,5,0,0⟩,1,-56⟩,⟨⟨6,0,2,0⟩,2,168⟩,⟨⟨7,1,0,0⟩,5,-40⟩,⟨⟨4,3,0,1⟩,0,140⟩,⟨⟨5,2,0,1⟩,1,-336⟩,⟨⟨4,4,0,0⟩,2,35⟩,⟨⟨6,2,0,0⟩,4,70⟩,⟨⟨5,1,1,1⟩,0,336⟩,⟨⟨5,1,2,0⟩,1,-168⟩] 6048 7 ⟨⟨5,1,0,2⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

end SevenTen
end Triple
end Aster71.Contact
end
end SlopeRows
end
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

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

namespace Triple
local notation "pd" => MvPolynomial.pderiv

variable [CharP k 2130706433]
open Aster71.Bevel
namespace SevenTen
set_option Elab.async false
variable (α β : k)
open Aster71.SparseJet (Frame)
local notation "T" => tube α β
local notation "z" => lineX α

theorem nl3U (hi : Raw.index H≤7)
    (h : z^m ∣ T H) : z^(min m 10-3) ∣ T (pd 2 (pd 2 (pd 3 H))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=3)
 apply strip_unit (small_unit (n:=72) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [] True.intro
  [⟨⟨0,1,0,2⟩,0,3⟩,⟨⟨0,0,3,0⟩,1,1⟩,⟨⟨0,1,2,0⟩,2,-3⟩,⟨⟨0,2,0,1⟩,2,-3⟩,⟨⟨0,2,1,0⟩,3,3⟩] 72 3 ⟨⟨0,0,2,1⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl3T (hi : Raw.index H≤7)
    (h : z^m ∣ T H) : z^(min m 10-3) ∣ T (pd 1 (pd 3 (pd 3 H))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=3)
 apply strip_unit (small_unit (n:=108) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [] True.intro
  [⟨⟨1,0,0,2⟩,1,3⟩,⟨⟨0,0,2,1⟩,0,3⟩,⟨⟨0,0,3,0⟩,1,-2⟩,⟨⟨1,0,1,1⟩,2,-6⟩,⟨⟨1,0,2,0⟩,3,3⟩] 108 3 ⟨⟨0,1,0,2⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl3S (hi : Raw.index H≤7)
    (h : z^m ∣ T H) : z^(min m 10-4) ∣ T (pd 1 (pd 2 (pd 2 (pd 2 H)))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=4)
 apply strip_unit (small_unit (n:=32) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [] True.intro
  [⟨⟨2,0,0,2⟩,1,-6⟩,⟨⟨1,1,0,2⟩,0,-12⟩,⟨⟨0,3,0,1⟩,1,-8⟩,⟨⟨0,4,0,0⟩,3,3⟩,⟨⟨1,0,2,1⟩,0,-12⟩,⟨⟨0,2,1,1⟩,0,12⟩,⟨⟨1,0,3,0⟩,1,8⟩,⟨⟨2,0,1,1⟩,2,12⟩,⟨⟨1,2,0,1⟩,2,12⟩,⟨⟨0,2,2,0⟩,1,-6⟩,⟨⟨2,0,2,0⟩,3,-6⟩,⟨⟨1,3,0,0⟩,4,-4⟩] 32 4 ⟨⟨0,1,3,0⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl3R (hi : Raw.index H≤7)
    (h : z^m ∣ T H) : z^(min m 10-4) ∣ T (pd 1 (pd 1 (pd 2 (pd 3 H)))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=4)
 apply strip_unit (small_unit (n:=72) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [] True.intro
  [⟨⟨2,0,0,2⟩,1,-6⟩,⟨⟨1,1,0,2⟩,0,-12⟩,⟨⟨0,3,0,1⟩,1,-2⟩,⟨⟨0,4,0,0⟩,3,-1⟩,⟨⟨0,1,3,0⟩,0,4⟩,⟨⟨1,0,2,1⟩,0,-12⟩,⟨⟨0,2,1,1⟩,0,6⟩,⟨⟨1,0,3,0⟩,1,4⟩,⟨⟨2,0,1,1⟩,2,6⟩,⟨⟨2,1,0,1⟩,3,6⟩,⟨⟨0,2,2,0⟩,1,-12⟩,⟨⟨0,3,1,0⟩,2,6⟩,⟨⟨1,1,1,1⟩,1,12⟩,⟨⟨2,1,1,0⟩,4,-6⟩] 72 4 ⟨⟨0,2,1,1⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl3M (hi : Raw.index H≤7)
    (h : z^m ∣ T H) : z^(min m 10-4) ∣ T (pd 0 (pd 2 (pd 2 (pd 3 H)))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=4)
 apply strip_unit (small_unit (n:=72) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [] True.intro
  [⟨⟨1,1,0,2⟩,0,3⟩,⟨⟨1,0,3,0⟩,1,1⟩,⟨⟨1,1,2,0⟩,2,-3⟩,⟨⟨1,2,0,1⟩,2,-3⟩,⟨⟨1,2,1,0⟩,3,3⟩] 72 4 ⟨⟨1,0,2,1⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl3L (hi : Raw.index H≤7)
    (h : z^m ∣ T H) : z^(min m 10-4) ∣ T (pd 0 (pd 1 (pd 3 (pd 3 H)))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=4)
 apply strip_unit (small_unit (n:=108) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [] True.intro
  [⟨⟨2,0,0,2⟩,1,3⟩,⟨⟨1,0,2,1⟩,0,3⟩,⟨⟨1,0,3,0⟩,1,-2⟩,⟨⟨2,0,1,1⟩,2,-6⟩,⟨⟨2,0,2,0⟩,3,3⟩] 108 4 ⟨⟨1,1,0,2⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl3Q (hi : Raw.index H≤7)
    (h : z^m ∣ T H) : z^(min m 10-5) ∣ T (pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H))))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=5)
 apply strip_unit (small_unit (n:=40) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [] True.intro
  [⟨⟨0,4,0,1⟩,0,5⟩,⟨⟨3,0,0,2⟩,1,10⟩,⟨⟨1,3,0,1⟩,1,-20⟩,⟨⟨2,2,0,1⟩,2,30⟩,⟨⟨0,5,0,0⟩,2,-4⟩,⟨⟨3,1,0,1⟩,3,-20⟩,⟨⟨1,4,0,0⟩,3,15⟩,⟨⟨2,3,0,0⟩,4,-20⟩,⟨⟨3,2,0,0⟩,5,10⟩] 40 5 ⟨⟨0,3,2,0⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl3P (hi : Raw.index H≤7)
    (h : z^m ∣ T H) : z^(min m 10-5) ∣ T (pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H))))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=5)
 apply strip_unit (small_unit (n:=6) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [] True.intro
  [⟨⟨0,4,0,1⟩,0,-1⟩,⟨⟨1,3,0,1⟩,1,4⟩,⟨⟨0,4,1,0⟩,1,1⟩,⟨⟨2,2,0,1⟩,2,-6⟩,⟨⟨1,3,1,0⟩,2,-4⟩,⟨⟨3,1,0,1⟩,3,4⟩,⟨⟨2,2,1,0⟩,3,6⟩,⟨⟨4,0,0,1⟩,4,-1⟩,⟨⟨3,1,1,0⟩,4,-4⟩,⟨⟨4,0,1,0⟩,5,1⟩] 6 5 ⟨⟨0,4,0,1⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl3O (hi : Raw.index H≤7)
    (h : z^m ∣ T H) : z^(min m 10-6) ∣ T (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=6)
 apply strip_unit (small_unit (n:=4) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [] True.intro
  [⟨⟨4,0,0,2⟩,1,-10⟩,⟨⟨5,0,0,1⟩,4,2⟩,⟨⟨3,1,0,2⟩,0,10⟩,⟨⟨1,4,0,1⟩,0,-5⟩,⟨⟨1,5,0,0⟩,2,3⟩,⟨⟨4,1,0,1⟩,3,10⟩,⟨⟨2,3,0,1⟩,1,20⟩,⟨⟨2,4,0,0⟩,3,-10⟩,⟨⟨3,2,0,1⟩,2,-30⟩,⟨⟨5,1,0,0⟩,6,-2⟩,⟨⟨3,3,0,0⟩,4,10⟩] 4 6 ⟨⟨0,5,1,0⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl3K (hi : Raw.index H≤7)
    (h : z^m ∣ T H) : z^(min m 10-6) ∣ T (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=6)
 apply strip_unit (small_unit (n:=120) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [] True.intro
  [⟨⟨0,6,0,0⟩,1,-2⟩,⟨⟨3,1,0,2⟩,0,60⟩,⟨⟨1,4,0,1⟩,0,-15⟩,⟨⟨1,5,0,0⟩,2,18⟩,⟨⟨2,3,0,1⟩,1,60⟩,⟨⟨2,4,0,0⟩,3,-45⟩,⟨⟨3,2,0,1⟩,2,-90⟩,⟨⟨3,3,0,0⟩,4,40⟩] 120 6 ⟨⟨1,3,2,0⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl3J (hi : Raw.index H≤7)
    (h : z^m ∣ T H) : z^(min m 10-6) ∣ T (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=6)
 apply strip_unit (small_unit (n:=6) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [] True.intro
  [⟨⟨1,4,0,1⟩,0,-1⟩,⟨⟨2,3,0,1⟩,1,4⟩,⟨⟨1,4,1,0⟩,1,1⟩,⟨⟨3,2,0,1⟩,2,-6⟩,⟨⟨2,3,1,0⟩,2,-4⟩,⟨⟨4,1,0,1⟩,3,4⟩,⟨⟨3,2,1,0⟩,3,6⟩,⟨⟨5,0,0,1⟩,4,-1⟩,⟨⟨4,1,1,0⟩,4,-4⟩,⟨⟨5,0,1,0⟩,5,1⟩] 6 6 ⟨⟨1,4,0,1⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl3H (hi : Raw.index H≤7)
    (h : z^m ∣ T H) : z^(min m 10-6) ∣ T (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 (pd 2 H)))))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=6)
 apply strip_unit (small_unit (n:=160) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [] True.intro
  [⟨⟨3,1,0,2⟩,0,-30⟩,⟨⟨1,4,0,1⟩,0,-5⟩,⟨⟨1,5,0,0⟩,2,3⟩,⟨⟨3,2,0,1⟩,2,30⟩,⟨⟨3,3,0,0⟩,4,-10⟩] 160 6 ⟨⟨2,1,3,0⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl3G (hi : Raw.index H≤7)
    (h : z^m ∣ T H) : z^(min m 10-6) ∣ T (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 3 H)))))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=6)
 apply strip_unit (small_unit (n:=1440) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [] True.intro
  [⟨⟨0,6,0,0⟩,1,24⟩,⟨⟨4,0,0,2⟩,1,30⟩,⟨⟨5,0,0,1⟩,4,-30⟩,⟨⟨0,5,1,0⟩,0,-36⟩,⟨⟨3,1,0,2⟩,0,270⟩,⟨⟨1,4,0,1⟩,0,5⟩,⟨⟨1,5,0,0⟩,2,-12⟩,⟨⟨3,0,2,1⟩,0,-90⟩,⟨⟨3,0,3,0⟩,1,140⟩,⟨⟨4,0,1,1⟩,2,90⟩,⟨⟨2,3,0,1⟩,1,100⟩,⟨⟨2,4,0,0⟩,3,-50⟩,⟨⟨5,0,1,0⟩,5,30⟩,⟨⟨3,2,0,1⟩,2,-330⟩,⟨⟨4,0,2,0⟩,3,-120⟩,⟨⟨1,4,1,0⟩,1,-30⟩,⟨⟨2,1,3,0⟩,0,-100⟩,⟨⟨3,3,0,0⟩,4,110⟩,⟨⟨1,3,2,0⟩,0,90⟩,⟨⟨3,1,1,1⟩,1,60⟩] 1440 6 ⟨⟨2,2,1,1⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl3E (hi : Raw.index H≤7)
    (h : z^m ∣ T H) : z^(min m 10-6) ∣ T (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 3 H)))))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=6)
 apply strip_unit (small_unit (n:=2880) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [] True.intro
  [⟨⟨0,6,0,0⟩,1,-8⟩,⟨⟨4,0,0,2⟩,1,-90⟩,⟨⟨5,0,0,1⟩,4,18⟩,⟨⟨0,5,1,0⟩,0,12⟩,⟨⟨3,1,0,2⟩,0,-90⟩,⟨⟨1,4,0,1⟩,0,-15⟩,⟨⟨1,5,0,0⟩,2,-18⟩,⟨⟨3,0,2,1⟩,0,-30⟩,⟨⟨3,0,3,0⟩,1,-20⟩,⟨⟨4,0,1,1⟩,2,90⟩,⟨⟨2,3,0,1⟩,1,-60⟩,⟨⟨2,4,0,0⟩,3,30⟩,⟨⟨5,0,1,0⟩,5,-18⟩,⟨⟨3,2,0,1⟩,2,150⟩,⟨⟨1,4,1,0⟩,1,90⟩,⟨⟨2,1,3,0⟩,0,60⟩,⟨⟨3,3,0,0⟩,4,-50⟩,⟨⟨1,3,2,0⟩,0,-90⟩,⟨⟨3,1,1,1⟩,1,-60⟩] 2880 6 ⟨⟨3,0,2,1⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl3D (hi : Raw.index H≤7)
    (h : z^m ∣ T H) : z^(min m 10-6) ∣ T (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (pd 3 H)))))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=6)
 apply strip_unit (small_unit (n:=108) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [] True.intro
  [⟨⟨4,0,0,2⟩,1,3⟩,⟨⟨3,0,2,1⟩,0,3⟩,⟨⟨3,0,3,0⟩,1,-2⟩,⟨⟨4,0,1,1⟩,2,-6⟩,⟨⟨4,0,2,0⟩,3,3⟩] 108 6 ⟨⟨3,1,0,2⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl3N (hi : Raw.index H≤7)
    (h6 : ∀ (a b c d : ℕ), a+b+c+d=6 → b+2*c+3*d=7 →
      iter 0 a (iter 1 b (iter 2 c (iter 3 d H))) = 0)
    (h : z^m ∣ T H) : z^(min m 10-6) ∣ T (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=6)
 apply strip_unit (small_unit (n:=6) (by decide) (by decide))
 have h0001222:(pd 0 (pd 0 (pd 1 (pd 2 (pd 2 (pd 2 H))))))=0:=h6 2 1 3 0 (by decide) (by decide)
 have h0111112:(pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))=0:=h6 0 5 1 0 (by decide) (by decide)
 have h0011122:(pd 0 (pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H))))))=0:=h6 1 3 2 0 (by decide) (by decide)
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [⟨2,1,3,0⟩,⟨0,5,1,0⟩,⟨1,3,2,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h0001222,h0111112,h0011122,True.intro⟩)
  [⟨⟨5,0,0,2⟩,0,-63⟩,⟨⟨6,0,0,1⟩,3,-7⟩,⟨⟨1,6,0,0⟩,0,14⟩,⟨⟨7,0,0,0⟩,6,6⟩,⟨⟨2,5,0,0⟩,1,-63⟩,⟨⟨5,1,0,1⟩,2,189⟩,⟨⟨6,1,0,0⟩,5,-35⟩,⟨⟨3,3,0,1⟩,0,70⟩,⟨⟨4,2,0,1⟩,1,-210⟩,⟨⟨3,4,0,0⟩,2,70⟩] 6 6 ⟨⟨0,7,0,0⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

end SevenTen
end Triple
end Aster71.Contact
end
end SlopeRows
end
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

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

namespace Triple
local notation "pd" => MvPolynomial.pderiv

variable [CharP k 2130706433]
open Aster71.Bevel
namespace SevenTen
set_option Elab.async false
variable (α β : k)
local notation "T" => tube α β
local notation "z" => lineX α
open LineEight
theorem tenDrop (hi : Raw.index H≤7) (hx : ord x=7)
    (hn : x.degree≤12) (ht : x.degree%2=0 ∨ x 0=0)
    (h6 : x.degree=7 → ∀ (a b c d : ℕ), a+b+c+d=6 → b+2*c+3*d=7 →
      iter 0 a (iter 1 b (iter 2 c (iter 3 d H))) = 0)
    (h : z^m ∣ T H) :
    z^(min m 10 - (10-max (10-x.degree) ((15-x.degree)/2))) ∣ T (cut x H) := by
  rw [ord_eq] at hx
  rw [deg_eq] at hn ht h6 ⊢
  unfold cut
  have cases := Aster71.CardCases19.pick7 (x 1) (x 2) (x 3) hx
  rcases cases with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩
  · rw [a,b,c] at hn ht h6 ⊢
    have hu : x 0=0 ∨ x 0=1 ∨ x 0=3 ∨ x 0=5 ∨ x 0=7 ∨ x 0=9 := by omega
    rcases hu with hu|hu|hu|hu|hu|hu <;> rw [hu] at h6 ⊢
    · exact nl3U α β hi h
    · exact nl3M α β hi h
    · exact nl3E α β hi h
    · exact nl3w α β hi h
    · exact nl3o α β hi h
    · exact nl3i α β hi h
  · rw [a,b,c] at hn ht h6 ⊢
    have hu : x 0=0 ∨ x 0=1 ∨ x 0=3 ∨ x 0=5 ∨ x 0=7 ∨ x 0=9 := by omega
    rcases hu with hu|hu|hu|hu|hu|hu <;> rw [hu] at h6 ⊢
    · exact nl3T α β hi h
    · exact nl3L α β hi h
    · exact nl3D α β hi h
    · exact nl3v α β hi h
    · exact nl3n α β hi h
    · exact nl3h α β hi h
  · rw [a,b,c] at hn ht h6 ⊢
    have hu : x 0=0 ∨ x 0=2 ∨ x 0=4 ∨ x 0=6 ∨ x 0=8 := by omega
    rcases hu with hu|hu|hu|hu|hu <;> rw [hu] at h6 ⊢
    · exact nl3S α β hi h
    · exact nl3H α β hi h
    · exact nl3z α β hi h
    · exact nl3r α β hi h
    · exact nl3k α β hi h
  · rw [a,b,c] at hn ht h6 ⊢
    have hu : x 0=0 ∨ x 0=2 ∨ x 0=4 ∨ x 0=6 ∨ x 0=8 := by omega
    rcases hu with hu|hu|hu|hu|hu <;> rw [hu] at h6 ⊢
    · exact nl3R α β hi h
    · exact nl3G α β hi h
    · exact nl3y α β hi h
    · exact nl3q α β hi h
    · exact nl3j α β hi h
  · rw [a,b,c] at hn ht h6 ⊢
    have hu : x 0=0 ∨ x 0=1 ∨ x 0=3 ∨ x 0=5 ∨ x 0=7 := by omega
    rcases hu with hu|hu|hu|hu|hu <;> rw [hu] at h6 ⊢
    · exact nl3Q α β hi h
    · exact nl3K α β hi h
    · exact nl3C α β hi h
    · exact nl3u α β hi h
    · exact nl3m α β hi h
  · rw [a,b,c] at hn ht h6 ⊢
    have hu : x 0=0 ∨ x 0=1 ∨ x 0=3 ∨ x 0=5 ∨ x 0=7 := by omega
    rcases hu with hu|hu|hu|hu|hu <;> rw [hu] at h6 ⊢
    · exact nl3P α β hi h
    · exact nl3J α β hi h
    · exact nl3B α β hi h
    · exact nl3t α β hi h
    · exact nl3l α β hi h
  · rw [a,b,c] at hn ht h6 ⊢
    have hu : x 0=0 ∨ x 0=2 ∨ x 0=4 ∨ x 0=6 := by omega
    rcases hu with hu|hu|hu|hu <;> rw [hu] at h6 ⊢
    · exact nl3O α β hi h
    · exact nl3F α β hi h
    · exact nl3x α β hi h
    · exact nl3p α β hi h
  · rw [a,b,c] at hn ht h6 ⊢
    have hu : x 0=0 ∨ x 0=1 ∨ x 0=3 ∨ x 0=5 := by omega
    rcases hu with hu|hu|hu|hu <;> rw [hu] at h6 ⊢
    · exact nl3N α β hi (h6 (by decide)) h
    · exact nl3I α β hi h
    · exact nl3A α β hi h
    · exact nl3s α β hi h

theorem cut_affine7 (hu : ord x=7) (hm : ∀ y∈H.support, ord y=7 → y.degree≤x.degree+1)
    (hi : Raw.index H=7) : topSlope (cut x H)≤1 := by
  apply Finset.sup_le
  intro y hy
  unfold cut at hy
  have h := step_mem 3 _ (step_mem 2 _ (step_mem 1 _ (step_mem 0 _ hy)))
  rw [show y + Finsupp.single 0 (x 0) + Finsupp.single 1 (x 1) + Finsupp.single 2 (x 2)
      + Finsupp.single 3 (x 3) = y+x by ext i;fin_cases i <;> simp] at h
  have hl : ord (y+x) ≤ 7 := (Finset.le_sup (f:=ord) h).trans hi.le
  have he : ord (y+x)=7 := by
    rw [ord_eq] at hu hl ⊢
    simp only [Finsupp.add_apply] at hl ⊢
    omega
  have hd := hm _ h he
  rw [ord_eq] at he hu
  simp only [Finsupp.add_apply] at he
  rw [map_add Finsupp.degree,deg_eq] at hd
  rw [slope_eq,deg_eq]
  omega


end SevenTen
end Triple
end Aster71.Contact
end
end SlopeRows
end

set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell

open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam

open Aster71.Contact.Triple


local notation "pd" => MvPolynomial.pderiv



open Bevel
variable {F G : Form k}

open Contact.Triple.LineEight

theorem flat_jet_iter7 {F : Form k} {α β : k} (hr : Raw.index F ≤ 0)
    (h : lineX α^m ∣ tube α β F) (j : ℕ) :
    lineX α^(m-j) ∣ tube α β (iter 0 j F) := by
  induction j generalizing F m with
  | zero => simpa only [iter_zero,Nat.sub_zero] using h
  | succ j ih =>
    have step := partial_local 0 h
    rw [jet0,gone (i:=1) (lt_of_le_of_lt hr (by decide)),map_zero,add_zero] at step
    have hh := ih (index_lo 0 hr) (cancel_line step)
    rw [Nat.sub_sub,Nat.add_comm 1] at hh
    rw [iter_next]
    exact hh

theorem beyond7 {α β : k} (hs : topSlope F≤1)
    (hx : lineX α^m ∣ tube α β F) (j : ℕ) :
    lineX α^(m-1) ∣ tube α β (iter 0 j F) := by
  obtain ⟨hr,hb⟩ := linear_shape hs
  by_cases hj : j≤1
  · exact (pow_dvd_pow _ (Nat.sub_le_sub_left hj m)).trans (flat_jet_iter7 hr hx j)
  have hn : iter 0 j F = 0 := by
    by_contra hh
    obtain ⟨x,hx⟩ := support_nonempty.mpr hh
    have hd := (le_totalDegree (step_mem 0 j hx)).trans hb
    change (x + Finsupp.single (0:Fin 4) j).degree ≤ 1 at hd
    rw [map_add Finsupp.degree] at hd
    simp only [Finsupp.degree_single] at hd
    omega
  rw [hn,map_zero]
  exact dvd_zero _

structure QBase7 (H F : Form k) (n : ℕ) : Prop where
  mem : F∈box k 10 0 0
  cost : ∀ (P : Polynomial k) d, P.natDegree≤d → eval (state P) F≠0 →
      (eval (state P) F).natDegree+n*d≤altitude d H


theorem affineCost7 {x : Shape} (hn : cut x H≠0) (hs : topSlope (cut x H)≤1) :
    QBase7 H (cut x H) x.degree := by
  obtain ⟨hi,hb⟩ := linear_shape hs
  refine ⟨full_box.mpr ⟨hb.trans (by decide),hi⟩,?_⟩
  intro P d hp _
  exact (Nat.add_le_add_right (read_degree hp _) _).trans (cut_cost hn d)

theorem Trace.collectWide7 (τ : Trace ρ fam D S) (g : Nonempty (Concrete k fam jets))
    (hh : PrimeCase fam jets R H) (hu : Raw.index H=7)
    (hbase : QBase7 H F b) (hn : F≠0) (M κ n : ℕ) (hn₁ : n≤M-κ)

    (drop : ∀ i, lineX (grid ρ i)^(min (μ i) M - κ) ∣ tube (grid ρ i) (word ρ fam i) F)
    (extra : ∀ i, ∀ j≤10, lineX (grid ρ i)^(min (μ i) M - κ - n) ∣ tube (grid ρ i) (word ρ fam i) (iter 0 j F)) :
    (M-κ)*178286+(M-κ-n)*83858+b*(131071+D.natDegree) ≤
      (∑ i,(M-μ i)) + altitude (131071+D.natDegree) H := by
  obtain ⟨hdn,hw⟩ := full_box.mp hbase.mem
  have hb : F.totalDegree ≤251 := by omega
  have hd : ¬ H ∣ F := by
    intro h
    have := Raw.index_factor hn h
    omega
  obtain ⟨table⟩ := g
  have hex : ∃ z∈fam.labels, eval (state ((fam.g z).map ρ)) F ≠ 0 := by
    by_contra! he
    exact hh.high.not_ge (regular_section hh.toRich table.toSetup
      (full_box.mpr ⟨hb,hw.trans (by decide : 0≤109)⟩) hd (fun z hz _ _ => he z hz)).le
  obtain ⟨z,hz,hne⟩ := hex
  obtain ⟨J,hc,hs⟩ := chosen ρ fam hz
  have hdeg := hbase.cost ((fam.g z).map ρ) (131071+D.natDegree) ((Polynomial.natDegree_map_le ..).trans (τ.fits z hz)) hne
  let val := fun i => min (μ i) M - κ
  let v := fun i => if i∈J then val i else val i-n
  have hroot (i : I) : localX (grid ρ i)^v i ∣ eval (state ((fam.g z).map ρ)) F := by
    unfold v
    split
    next hi => exact read_order (hs i hi) (drop i)
    have hdiv : lineX (grid ρ i)^(val i-n) ∣ F := by
      refine lift_dvd (β:=word ρ fam i) hw hdn (by omega) ?_
      intro j hj
      exact extra i j hj
    obtain ⟨G,hG⟩ := hdiv
    rw [hG,map_mul,map_pow,lineX,eval_C]
    exact dvd_mul_right _ _
  have hr := (roots_bound (J:=univ) (μ:=v) (grid_inj ρ) hne (fun i _ => hroot i)).trans (Nat.le_refl _)
  have hsum : (M-κ)*178286+(M-κ-n)*83858 ≤ (∑ i,(M-μ i)) + ∑ i,v i := by
    have hi : (∑ _ : I,(M-κ-n)) = (M-κ-n)*262144 := by simp [IRSProfile.card_index,mul_comm]
    have hj : (∑ i : I, if i∈J then min (M-κ) n else (0:ℕ)) = min (M-κ) n *178286 := by
      rw [←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,hc,smul_eq_mul,mul_comm]
    rw [show (M-κ)*178286+(M-κ-n)*83858=(M-κ-n)*262144+min (M-κ) n*178286 by omega,
      ←hi,←hj,←sum_add_distrib,←sum_add_distrib]
    exact sum_le_sum (fun i _ => by unfold v val;split <;> omega)
  refine (Nat.add_le_add_right hsum _).trans ?_
  rw [Nat.add_assoc]
  exact Nat.add_le_add_left ((Nat.add_le_add_right hr _).trans hdeg) _


open Contact.Triple.SevenTen

private theorem ordinaryNumber (q n : ℕ) (hq : 620 < q) (hl : 3 ≤ n) (hn : n ≤ 12)
    (he : n%2=0 ∨ n≤7) :
    let κ := 10-max (10-n) ((15-n)/2)
    1754870 ≤ (10-κ)*178286+(10-κ-1)*83858+n*(131071+q) := by
  intro κ
  unfold κ
  interval_cases n <;> omega

theorem Trace.tenOrdinary (τ : Trace ρ fam D S) (g : Nonempty (Concrete k fam jets))
    (hh : PrimeCase fam jets R H) (hu : Raw.index H=7)
    (hb : H.totalDegree≤13)
    (hp : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i))
    (hD : 620 < D.natDegree) :
    1754870 ≤ (∑ i,(10-μ i)) + altitude (131071+D.natDegree) H := by
  have pay (x : Shape) (hx : ord x=7) (hl : x.degree≤12) (ht : x.degree%2=0 ∨ x 0=0)
      (hm : ∀ y∈H.support, ord y=7 → y.degree≤x.degree+1)
      (hn : cut x H≠0)
      (h6 : x.degree=7 → ∀ (a b c d : ℕ), a+b+c+d=6 → b+2*c+3*d=7 →
        iter 0 a (iter 1 b (iter 2 c (iter 3 d H))) = 0) :
      1754870 ≤ (∑ i,(10-μ i)) + altitude (131071+D.natDegree) H := by
    have hs := cut_affine7 hx hm hu
    have drop (i : I) := tenDrop _ _ hu.le hx hl ht h6 (hp i).divides
    have hr := τ.collectWide7 g hh hu (affineCost7 hn hs) hn 10
      (10-max (10-x.degree) ((15-x.degree)/2)) 1
      (by omega) drop (fun i j _ => beyond7 hs (drop i) j)
    refine (ordinaryNumber _ _ hD ?_ hl ?_).trans hr
    · rw [deg_eq]
      rw [ord_eq] at hx
      omega
    · rw [deg_eq] at ht ⊢
      rw [ord_eq] at hx
      omega
  have hn : H ≠ 0 := by intro hz;rw [hz] at hu; simp [Raw.index,weightedTotalDegree] at hu
  obtain ⟨x,hx,he⟩ := H.support.exists_mem_eq_sup (support_nonempty.mpr hn) (fun y => ord y)
  have hs : (H.support.filter fun y => ord y=7).Nonempty :=
    ⟨x,mem_filter.mpr ⟨hx,he.symm.trans hu⟩⟩
  obtain ⟨v,hv,hmax⟩ := exists_max_image _ (fun y => y.degree) hs
  obtain ⟨hv,hq⟩ := mem_filter.mp hv
  have hm (y : Shape) (hy : y∈H.support) (he : ord y=7) : y.degree ≤ v.degree :=
    hmax y (mem_filter.mpr ⟨hy,he⟩)
  have hd : v.degree ≤ 13 := (le_totalDegree hv).trans hb
  have hn' := cut_ne hv (by omega)
  by_cases hpar : v.degree%2=0
  · exact pay v hq (by omega) (Or.inl hpar)
      (fun y hy hz => Nat.le_succ_of_le (hm y hy hz)) hn' (by intro;omega)
  by_cases h₀ : 0<v 0
  · let w := v-Finsupp.single (0:Fin 4) 1
    have hw : w 0+1=v 0 ∧ w 1=v 1 ∧ w 2=v 2 ∧ w 3=v 3 := by
      simp [w,Finsupp.single_apply];omega
    have hd' : w.degree+1=v.degree := by rw [deg_eq,deg_eq];omega
    have hi : ord w=7 := by rw [ord_eq] at hq ⊢;omega
    have hdiff : pd 0 (cut w H)=cut v H := by
      unfold cut
      rw [←iter_more,hw.1,hw.2.1,hw.2.2.1,hw.2.2.2]
    have hn'' : cut w H≠0 := fun hz => hn' (by rw [←hdiff,hz,map_zero])
    exact pay w hi (by omega) (Or.inl (by omega))
      (fun y hy hz => (hm y hy hz).trans hd'.ge) hn'' (by intro;omega)
  have hsmall : v.degree≤7 := by rw [ord_eq] at hq;rw [deg_eq];omega
  by_cases h6 : ∃ y : Shape, ord y=7 ∧ y.degree=6 ∧ cut y H≠0
  · obtain ⟨y,hy,hd,hn⟩ := h6
    exact pay y hy (by omega) (Or.inl (by omega))
      (fun z hz ho => (hm z hz ho).trans (by omega)) hn (by intro;omega)
  refine pay v hq (by omega) (Or.inr (by omega))
    (fun y hy hz => Nat.le_succ_of_le (hm y hy hz)) hn' ?_
  intro _ a b c d hdeg hord
  by_contra hne
  let y : Shape := Finsupp.equivFunOnFinite.symm ![a,b,c,d]
  have hy : ord y=7 := by rw [ord_eq]; exact hord
  have hdy : y.degree=6 := by rw [deg_eq]; exact hdeg
  exact h6 ⟨y,hy,hdy,hne⟩

end Aster71.Swell
end
end
end
section
set_option autoImplicit false
section
section
set_option linter.all false
section
section SevenExtra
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

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

namespace Triple
local notation "pd" => MvPolynomial.pderiv

variable [CharP k 2130706433]
open Aster71.Bevel
namespace SevenTen
set_option Elab.async false
variable (α β : k)
local notation "T" => tube α β
local notation "z" => lineX α
private theorem nan3 (F : Form k) : pd 1 (pd 0 F) = pd 0 (pd 1 F) := pderiv_comm _ _ _
private theorem nan4 (F : Form k) : pd 2 (pd 0 F) = pd 0 (pd 2 F) := pderiv_comm _ _ _
private theorem nan5 (F : Form k) : pd 2 (pd 1 F) = pd 1 (pd 2 F) := pderiv_comm _ _ _
private theorem nan6 (F : Form k) : pd 3 (pd 0 F) = pd 0 (pd 3 F) := pderiv_comm _ _ _
private theorem nan7 (F : Form k) : pd 3 (pd 1 F) = pd 1 (pd 3 F) := pderiv_comm _ _ _
private theorem nan8 (F : Form k) : pd 3 (pd 2 F) = pd 2 (pd 3 F) := pderiv_comm _ _ _
private theorem na8o (hi : Raw.index H≤7) : (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))=0 :=
  gone (lt_of_le_of_lt (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 1 hi))))))) (by decide))
private theorem nbr0 (hi : Raw.index H≤7) : (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))=0 :=
  gone (lt_of_le_of_lt (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 2 hi)))))) (by decide))
private theorem ncd0 (hi : Raw.index H≤7) : (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H))))))=0 :=
  gone (lt_of_le_of_lt (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 3 hi))))) (by decide))
private theorem nc6s (hi : Raw.index H≤7) : (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H))))))=0 :=
  gone (lt_of_le_of_lt (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 2 (index_lo 2 hi))))) (by decide))
private theorem nl2z (hi : Raw.index H≤7) : (pd 1 (pd 1 (pd 1 (pd 2 (pd 3 H)))))=0 :=
  gone (lt_of_le_of_lt (index_lo 1 (index_lo 1 (index_lo 2 (index_lo 3 hi)))) (by decide))
private theorem nbH8 (hi : Raw.index H≤7) : (pd 1 (pd 1 (pd 2 (pd 2 (pd 2 H)))))=0 :=
  gone (lt_of_le_of_lt (index_lo 1 (index_lo 2 (index_lo 2 (index_lo 2 hi)))) (by decide))
private theorem ncd1 (hi : Raw.index H≤7) : (pd 1 (pd 1 (pd 3 (pd 3 H))))=0 :=
  gone (lt_of_le_of_lt (index_lo 1 (index_lo 3 (index_lo 3 hi))) (by decide))
private theorem ncd2 (hi : Raw.index H≤7) : (pd 1 (pd 2 (pd 2 (pd 3 H))))=0 :=
  gone (lt_of_le_of_lt (index_lo 2 (index_lo 2 (index_lo 3 hi))) (by decide))
private theorem nl2A (hi : Raw.index H≤7) : (pd 2 (pd 2 (pd 2 (pd 2 H))))=0 :=
  gone (lt_of_le_of_lt (index_lo 2 (index_lo 2 (index_lo 2 hi))) (by decide))
private theorem nc6t (hi : Raw.index H≤7) : (pd 2 (pd 2 (pd 2 (pd 3 H))))=0 :=
  gone (lt_of_le_of_lt (index_lo 2 (index_lo 2 (index_lo 3 hi))) (by decide))
private theorem ncd3 (hi : Raw.index H≤7) : (pd 2 (pd 3 (pd 3 H)))=0 :=
  gone (lt_of_le_of_lt (index_lo 3 (index_lo 3 hi)) (by decide))
private theorem nc6u (hi : Raw.index H≤7) : (pd 3 (pd 3 (pd 3 H)))=0 :=
  gone (lt_of_le_of_lt (index_lo 3 (index_lo 3 hi)) (by decide))

end SevenTen
end Triple
end Aster71.Contact
end
end SevenExtra
end

section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}

namespace Triple
local notation "pd" => MvPolynomial.pderiv
variable [CharP k 2130706433]
open Aster71.Bevel
namespace LineEight

variable (α β : k)
local notation "T" => tube α β
local notation "z" => lineX α
theorem nEz1 (F : Form k) : pd 1 (pd 0 F) = pd 0 (pd 1 F) := pderiv_comm _ _ _
theorem nEz2 (F : Form k) : pd 2 (pd 0 F) = pd 0 (pd 2 F) := pderiv_comm _ _ _
theorem nEz3 (F : Form k) : pd 2 (pd 1 F) = pd 1 (pd 2 F) := pderiv_comm _ _ _
theorem nEz4 (F : Form k) : pd 3 (pd 0 F) = pd 0 (pd 3 F) := pderiv_comm _ _ _
theorem nEz5 (F : Form k) : pd 3 (pd 1 F) = pd 1 (pd 3 F) := pderiv_comm _ _ _
theorem nEz6 (F : Form k) : pd 3 (pd 2 F) = pd 2 (pd 3 F) := pderiv_comm _ _ _
theorem nae4 (hi : Raw.index H≤6) : (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))=0 :=
  gone (lt_of_le_of_lt (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 1 hi)))))) (by decide))
theorem nae5 (hi : Raw.index H≤6) : (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))=0 :=
  gone (lt_of_le_of_lt (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 2 hi))))) (by decide))
theorem nae7 (hi : Raw.index H≤6) : (pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))=0 :=
  gone (lt_of_le_of_lt (index_lo 1 (index_lo 1 (index_lo 2 (index_lo 2 hi)))) (by decide))
theorem nae9 (hi : Raw.index H≤6) : (pd 1 (pd 2 (pd 2 (pd 2 H))))=0 :=
  gone (lt_of_le_of_lt (index_lo 2 (index_lo 2 (index_lo 2 hi))) (by decide))
theorem nEy8 (hi : Raw.index H≤6) : (pd 2 (pd 2 (pd 2 (pd 2 H))))=0 :=
  gone (lt_of_le_of_lt (index_lo 2 (index_lo 2 (index_lo 2 hi))) (by decide))
theorem nae6 (hi : Raw.index H≤6) : (pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0 :=
  gone (lt_of_le_of_lt (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 3 hi)))) (by decide))
theorem nae8 (hi : Raw.index H≤6) : (pd 1 (pd 1 (pd 2 (pd 3 H))))=0 :=
  gone (lt_of_le_of_lt (index_lo 1 (index_lo 2 (index_lo 3 hi))) (by decide))
theorem naf1 (hi : Raw.index H≤6) : (pd 2 (pd 2 (pd 3 H)))=0 :=
  gone (lt_of_le_of_lt (index_lo 2 (index_lo 3 hi)) (by decide))
theorem naf0 (hi : Raw.index H≤6) : (pd 1 (pd 3 (pd 3 H)))=0 :=
  gone (lt_of_le_of_lt (index_lo 3 (index_lo 3 hi)) (by decide))
theorem nEy9 (hi : Raw.index H≤6) : (pd 2 (pd 3 (pd 3 H)))=0 :=
  gone (lt_of_le_of_lt (index_lo 3 (index_lo 3 hi)) (by decide))
theorem nEz0 (hi : Raw.index H≤6) : (pd 3 (pd 3 (pd 3 H)))=0 :=
  gone (lt_of_le_of_lt (index_lo 3 (index_lo 3 hi)) (by decide))

end LineEight
end Triple
end Aster71.Contact
end
end
end
end
section
section
set_option linter.all false
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}

namespace Triple
local notation "pd" => MvPolynomial.pderiv
variable [CharP k 2130706433]
open Aster71.Bevel
namespace LineEight

variable (α β : k)
open Aster71.SparseJet (Frame)
local notation "T" => tube α β
local notation "z" => lineX α
theorem nl4G (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0)
    (h : z^m ∣ T H) : z^(min m 9-8) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=8)
 apply strip_unit (small_unit (n:=1080) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 9) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨9,1,1,0⟩,0,-10⟩,⟨⟨10,0,0,1⟩,0,-9⟩,⟨⟨10,0,1,0⟩,1,7⟩,⟨⟨10,1,0,0⟩,2,6⟩] 1080 8 ⟨⟨8,1,1,1⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl4K (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0)
    (h : z^m ∣ T H) : z^(min m 9-8) ∣ T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))) + (8 • (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))) + (8 • (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))) + (24 • (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=8)
 apply strip_unit (small_unit (n:=210) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 9) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨7,0,1,1⟩,0,68⟩,⟨⟨8,0,0,1⟩,2,-16⟩,⟨⟨7,1,0,1⟩,1,56⟩,⟨⟨4,5,0,0⟩,0,7⟩,⟨⟨7,1,1,0⟩,2,-60⟩] 210 8 ⟨⟨4,4,1,0⟩,[(8,⟨5,2,2,0⟩),(8,⟨5,3,0,1⟩),(24,⟨6,1,1,1⟩)]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl4L (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0)
    (h : z^m ∣ T H) : z^(min m 9-8) ∣ T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) + (8 • (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))) + (8 • (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))))) + (24 • (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=8)
 apply strip_unit (small_unit (n:=3780) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 9) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨9,0,1,0⟩,2,690⟩,⟨⟨9,0,0,1⟩,1,-658⟩,⟨⟨8,1,0,1⟩,0,846⟩,⟨⟨6,4,0,0⟩,0,84⟩,⟨⟨8,1,1,0⟩,1,-945⟩] 3780 8 ⟨⟨5,4,1,0⟩,[(8,⟨6,2,2,0⟩),(8,⟨6,3,0,1⟩),(24,⟨7,1,1,1⟩)]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl4M (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h0 : (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))))=0)
    (h : z^m ∣ T H) : z^(min m 9-8) ∣ T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))))) + (8 • (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))))) + (8 • (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))))) + (24 • (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 have he0:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))))=0:=by
    exact h0
 apply cancel_line (m:=min m 9) (w:=8)
 apply strip_unit (small_unit (n:=1260) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 9) h₀ [⟨0,0,3,0⟩,⟨8,1,1,1⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,h0,True.intro⟩)
  [⟨⟨10,0,1,0⟩,1,14⟩,⟨⟨10,0,0,1⟩,0,15⟩,⟨⟨10,1,0,0⟩,2,-33⟩,⟨⟨8,3,0,0⟩,0,30⟩] 1260 8 ⟨⟨6,4,1,0⟩,[(8,⟨7,2,2,0⟩),(8,⟨7,3,0,1⟩),(24,⟨8,1,1,1⟩)]⟩
  [⟨30240,8,⟨⟨8,1,1,1⟩,[]⟩⟩] (by simp only [Frame.free,Frame.target,Frame.finish,Frame.act,Frame.rep]; exact ⟨he0,True.intro⟩) (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl4N (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h0 : (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))))=0)
    (h : z^m ∣ T H) : z^(min m 9-8) ∣ T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))))) + (8 • (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))))) + (8 • (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))))))) + (24 • (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))))))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 have he0:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))))=0:=by
    simpa only [map_add,map_nsmul,map_zero] using congrArg (fun A:Form k => (pd 0 A)) h0
 apply cancel_line (m:=min m 9) (w:=8)
 apply strip_unit (small_unit (n:=3960) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 9) h₀ [⟨0,0,3,0⟩,⟨8,1,1,1⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,h0,True.intro⟩)
  [⟨⟨11,0,1,0⟩,0,32⟩,⟨⟨12,0,0,0⟩,2,59⟩,⟨⟨11,1,0,0⟩,1,-230⟩,⟨⟨10,2,0,0⟩,0,176⟩] 3960 8 ⟨⟨7,4,1,0⟩,[(8,⟨8,2,2,0⟩),(8,⟨8,3,0,1⟩),(24,⟨9,1,1,1⟩)]⟩
  [⟨95040,8,⟨⟨9,1,1,1⟩,[]⟩⟩] (by simp only [Frame.free,Frame.target,Frame.finish,Frame.act,Frame.rep]; exact ⟨he0,True.intro⟩) (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nc8e (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h1 : ((pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))) + (8 • (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))) + (8 • (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))) + (24 • (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))=0)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 have he1:((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))) + (8•(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))) + (8•(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))) + (24•(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))))=0:=by
    simpa only [map_add,map_nsmul,map_zero] using congrArg (fun A:Form k => (pd 0 (pd 0 (pd 0 (pd 0 A))))) h1
 apply cancel_line (m:=min m 9) (w:=7)
 apply strip_unit (small_unit (n:=60480) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 9) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨5,4,0,0⟩,0,504⟩,⟨⟨9,0,0,0⟩,4,248⟩,⟨⟨8,0,0,1⟩,1,432⟩,⟨⟨8,0,1,0⟩,2,-1215⟩,⟨⟨7,1,0,1⟩,0,-144⟩,⟨⟨8,1,0,0⟩,3,-495⟩,⟨⟨6,3,0,0⟩,1,-420⟩,⟨⟨7,1,1,0⟩,1,2520⟩,⟨⟨6,2,1,0⟩,0,-1260⟩] 60480 7 ⟨⟨6,1,1,1⟩,[]⟩
  [⟨3780,7,⟨⟨4,4,1,0⟩,[(8,⟨5,2,2,0⟩),(8,⟨5,3,0,1⟩),(24,⟨6,1,1,1⟩)]⟩⟩] (by simp only [Frame.free,Frame.target,Frame.finish,Frame.act,Frame.rep]; exact ⟨he1,True.intro⟩) (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl4O (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h1 : ((pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))) + (8 • (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))) + (8 • (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))) + (24 • (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))=0)
    (h : z^m ∣ T H) : z^(min m 9-8) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 have he1:((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) + (8•(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))) + (8•(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))))) + (24•(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))))=0:=by
    simpa only [map_add,map_nsmul,map_zero] using congrArg (fun A:Form k => (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 A)))))) h1
 apply cancel_line (m:=min m 9) (w:=8)
 apply strip_unit (small_unit (n:=90720) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 9) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨6,4,0,0⟩,0,-84⟩,⟨⟨9,0,0,1⟩,1,28⟩,⟨⟨9,0,1,0⟩,2,-60⟩,⟨⟨8,1,0,1⟩,0,99⟩] 90720 8 ⟨⟨7,1,1,1⟩,[]⟩
  [⟨3780,8,⟨⟨5,4,1,0⟩,[(8,⟨6,2,2,0⟩),(8,⟨6,3,0,1⟩),(24,⟨7,1,1,1⟩)]⟩⟩] (by simp only [Frame.free,Frame.target,Frame.finish,Frame.act,Frame.rep]; exact ⟨he1,True.intro⟩) (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl4P (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h0 : (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))))=0)
    (h : z^m ∣ T H) : z^(min m 9-8) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))) := by
  have he0:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))))=0:=by
    exact h0
  rw [he0,map_zero]
  exact dvd_zero _

theorem nl4Q (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h0 : (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))))=0)
    (h : z^m ∣ T H) : z^(min m 9-8) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))))) := by
  have he0:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))))=0:=by
    simpa only [map_add,map_nsmul,map_zero] using congrArg (fun A:Form k => (pd 0 A)) h0
  rw [he0,map_zero]
  exact dvd_zero _

theorem nl4W (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h2 : (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))=0)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))) := by
  have he2:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))=0:=by
    exact h2
  rw [he2,map_zero]
  exact dvd_zero _

theorem nl4X (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h2 : (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))=0)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))) := by
  have he2:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))=0:=by
    simpa only [map_add,map_nsmul,map_zero] using congrArg (fun A:Form k => (pd 0 A)) h2
  rw [he2,map_zero]
  exact dvd_zero _

theorem nl4Y (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h0 : (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))))=0)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))) := by
  have he0:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))))=0:=by
    exact h0
  rw [he0,map_zero]
  exact dvd_zero _

theorem nl4Z (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h0 : (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))))=0)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))))) := by
  have he0:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))))=0:=by
    simpa only [map_add,map_nsmul,map_zero] using congrArg (fun A:Form k => (pd 0 A)) h0
  rw [he0,map_zero]
  exact dvd_zero _

theorem nc8g (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h1 : ((pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))) + (8 • (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))) + (8 • (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))) + (24 • (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))=0) (h2 : (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))=0)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 have he1:((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))) + (8•(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))) + (8•(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))) + (24•(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))))=0:=by
    simpa only [map_add,map_nsmul,map_zero] using congrArg (fun A:Form k => (pd 0 (pd 0 (pd 0 (pd 0 A))))) h1
 have he2:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))=0:=by
    exact h2
 apply cancel_line (m:=min m 9) (w:=7)
 apply strip_unit (small_unit (n:=30240) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 9) h₀ [⟨0,0,3,0⟩,⟨6,1,1,1⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,h2,True.intro⟩)
  [⟨⟨8,0,0,1⟩,1,-423⟩,⟨⟨9,0,0,0⟩,4,88⟩,⟨⟨6,3,0,0⟩,1,-840⟩,⟨⟨7,1,0,1⟩,0,936⟩,⟨⟨8,1,0,0⟩,3,-45⟩,⟨⟨5,4,0,0⟩,0,504⟩] 30240 7 ⟨⟨5,3,0,1⟩,[]⟩
  [⟨3780,7,⟨⟨4,4,1,0⟩,[(8,⟨5,2,2,0⟩),(8,⟨5,3,0,1⟩),(24,⟨6,1,1,1⟩)]⟩⟩,⟨-90720,7,⟨⟨6,1,1,1⟩,[]⟩⟩] (by simp only [Frame.free,Frame.target,Frame.finish,Frame.act,Frame.rep]; exact ⟨he1,he2,True.intro⟩) (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl40 (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0)
    (h : z^m ∣ T H) : z^(min m 9-8) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=8)
 apply strip_unit (small_unit (n:=504) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 9) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨9,0,1,0⟩,2,1⟩,⟨⟨9,0,0,1⟩,1,-1⟩] 504 8 ⟨⟨6,3,0,1⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl41 (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0)
    (h : z^m ∣ T H) : z^(min m 9-8) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=8)
 apply strip_unit (small_unit (n:=720) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 9) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨10,0,1,0⟩,1,1⟩,⟨⟨10,0,0,1⟩,0,-1⟩] 720 8 ⟨⟨7,3,0,1⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl42 (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0)
    (h : z^m ∣ T H) : z^(min m 9-8) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=8)
 apply strip_unit (small_unit (n:=1980) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 9) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨11,0,1,0⟩,0,2⟩,⟨⟨12,0,0,0⟩,2,-1⟩] 1980 8 ⟨⟨8,3,0,1⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl44 (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h4 : (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))=0)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))) := by
  have he4:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))=0:=by
    exact h4
  rw [he4,map_zero]
  exact dvd_zero _

theorem nl45 (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h4 : (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))=0)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))) := by
  have he4:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))))=0:=by
    simpa only [map_add,map_nsmul,map_zero] using congrArg (fun A:Form k => (pd 0 A)) h4
  rw [he4,map_zero]
  exact dvd_zero _

theorem nl46 (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h4 : (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))=0)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))))) := by
  have he4:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))))=0:=by
    simpa only [map_add,map_nsmul,map_zero] using congrArg (fun A:Form k => (pd 0 (pd 0 A))) h4
  rw [he4,map_zero]
  exact dvd_zero _

theorem nl47 (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h4 : (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))=0)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))))) := by
  have he4:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))))))=0:=by
    simpa only [map_add,map_nsmul,map_zero] using congrArg (fun A:Form k => (pd 0 (pd 0 (pd 0 A)))) h4
  rw [he4,map_zero]
  exact dvd_zero _

theorem nl5c (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h4 : (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))=0)
    (h : z^m ∣ T H) : z^(min m 9-6) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))) := by
  have he4:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))=0:=by
    exact h4
  rw [he4,map_zero]
  exact dvd_zero _

theorem nl5d (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h4 : (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))=0)
    (h : z^m ∣ T H) : z^(min m 9-6) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))) := by
  have he4:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))))=0:=by
    simpa only [map_add,map_nsmul,map_zero] using congrArg (fun A:Form k => (pd 0 A)) h4
  rw [he4,map_zero]
  exact dvd_zero _

theorem nl5e (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h4 : (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))=0)
    (h : z^m ∣ T H) : z^(min m 9-6) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))))) := by
  have he4:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))))=0:=by
    simpa only [map_add,map_nsmul,map_zero] using congrArg (fun A:Form k => (pd 0 (pd 0 A))) h4
  rw [he4,map_zero]
  exact dvd_zero _

theorem nl5f (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h4 : (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))=0)
    (h : z^m ∣ T H) : z^(min m 9-6) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))))) := by
  have he4:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))))))=0:=by
    simpa only [map_add,map_nsmul,map_zero] using congrArg (fun A:Form k => (pd 0 (pd 0 (pd 0 A)))) h4
  rw [he4,map_zero]
  exact dvd_zero _

theorem nl4E (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h4 : (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))=0)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))))))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 have he4:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))=0:=by
    exact h4
 apply cancel_line (m:=min m 9) (w:=7)
 apply strip_unit (small_unit (n:=432) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 9) h₀ [⟨0,0,3,0⟩,⟨5,3,0,1⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,h4,True.intro⟩)
  [⟨⟨7,0,2,0⟩,0,12⟩,⟨⟨8,0,0,1⟩,1,9⟩,⟨⟨9,0,0,0⟩,4,2⟩,⟨⟨8,0,1,0⟩,2,-18⟩] 432 7 ⟨⟨7,0,0,2⟩,[]⟩
  [⟨1008,7,⟨⟨5,3,0,1⟩,[]⟩⟩] (by simp only [Frame.free,Frame.target,Frame.finish,Frame.act,Frame.rep]; exact ⟨he4,True.intro⟩) (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl4F (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h4 : (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))=0)
    (h : z^m ∣ T H) : z^(min m 9-8) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H)))))))))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 have he4:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))))=0:=by
    simpa only [map_add,map_nsmul,map_zero] using congrArg (fun A:Form k => (pd 0 A)) h4
 apply cancel_line (m:=min m 9) (w:=8)
 apply strip_unit (small_unit (n:=108) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 9) h₀ [⟨0,0,3,0⟩,⟨5,3,0,1⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,h4,True.intro⟩)
  [⟨⟨8,0,2,0⟩,0,3⟩,⟨⟨9,0,0,1⟩,1,-1⟩] 108 8 ⟨⟨8,0,0,2⟩,[]⟩
  [⟨-2016,8,⟨⟨6,3,0,1⟩,[]⟩⟩] (by simp only [Frame.free,Frame.target,Frame.finish,Frame.act,Frame.rep]; exact ⟨he4,True.intro⟩) (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl5B (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0)
    (h : z^m ∣ T H) : z^(min m 10-9) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=9)
 apply strip_unit (small_unit (n:=1320) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨10,1,1,0⟩,0,-11⟩,⟨⟨11,0,0,1⟩,0,-10⟩,⟨⟨11,0,1,0⟩,1,8⟩,⟨⟨11,1,0,0⟩,2,7⟩] 1320 9 ⟨⟨9,1,1,1⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl5E (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0)
    (h : z^m ∣ T H) : z^(min m 10-9) ∣ T ((pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) + (45 • (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) + (180 • (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))) + (180 • (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))) + (360 • (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=9)
 apply strip_unit (small_unit (n:=14) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨7,0,0,2⟩,0,-61⟩,⟨⟨3,6,0,0⟩,0,14⟩,⟨⟨7,0,1,1⟩,1,52⟩,⟨⟨7,1,0,1⟩,2,21⟩,⟨⟨6,1,1,1⟩,0,-70⟩] 14 9 ⟨⟨3,6,0,0⟩,[(45,⟨4,4,1,0⟩),(180,⟨5,2,2,0⟩),(180,⟨5,3,0,1⟩),(360,⟨6,1,1,1⟩)]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl5F (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0)
    (h : z^m ∣ T H) : z^(min m 10-9) ∣ T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))) + (45 • (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))))) + (180 • (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))) + (180 • (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))))) + (360 • (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=9)
 apply strip_unit (small_unit (n:=840) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨9,0,0,1⟩,2,-1055⟩,⟨⟨8,0,1,1⟩,0,3600⟩,⟨⟨8,1,0,1⟩,1,2745⟩,⟨⟨5,5,0,0⟩,0,378⟩,⟨⟨8,1,1,0⟩,2,-3150⟩] 840 9 ⟨⟨4,6,0,0⟩,[(45,⟨5,4,1,0⟩),(180,⟨6,2,2,0⟩),(180,⟨6,3,0,1⟩),(360,⟨7,1,1,1⟩)]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl5G (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0)
    (h : z^m ∣ T H) : z^(min m 10-9) ∣ T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))))) + (45 • (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))))) + (180 • (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))))) + (180 • (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))))) + (360 • (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=9)
 apply strip_unit (small_unit (n:=1260) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨10,0,0,1⟩,1,-2974⟩,⟨⟨10,0,1,0⟩,2,3255⟩,⟨⟨9,1,0,1⟩,0,3475⟩,⟨⟨7,4,0,0⟩,0,450⟩,⟨⟨9,1,1,0⟩,1,-4200⟩] 1260 9 ⟨⟨5,6,0,0⟩,[(45,⟨6,4,1,0⟩),(180,⟨7,2,2,0⟩),(180,⟨7,3,0,1⟩),(360,⟨8,1,1,1⟩)]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl5H (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h0 : (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))))=0)
    (h : z^m ∣ T H) : z^(min m 10-9) ∣ T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))))) + (45 • (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))))))) + (180 • (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))))) + (180 • (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))))))) + (360 • (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))))))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 have he0:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))))=0:=by
    exact h0
 apply cancel_line (m:=min m 10) (w:=9)
 apply strip_unit (small_unit (n:=924) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [⟨0,0,3,0⟩,⟨9,1,1,1⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,h0,True.intro⟩)
  [⟨⟨11,0,0,1⟩,0,268⟩,⟨⟨11,0,1,0⟩,1,168⟩,⟨⟨11,1,0,0⟩,2,-504⟩,⟨⟨9,3,0,0⟩,0,385⟩] 924 9 ⟨⟨6,6,0,0⟩,[(45,⟨7,4,1,0⟩),(180,⟨8,2,2,0⟩),(180,⟨8,3,0,1⟩),(360,⟨9,1,1,1⟩)]⟩
  [⟨332640,9,⟨⟨9,1,1,1⟩,[]⟩⟩] (by simp only [Frame.free,Frame.target,Frame.finish,Frame.act,Frame.rep]; exact ⟨he0,True.intro⟩) (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl5I (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h0 : (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))))=0)
    (h : z^m ∣ T H) : z^(min m 10-9) ∣ T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))))))) + (45 • (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))))))) + (180 • (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))))))) + (180 • (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))))))) + (360 • (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))))))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 have he0:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))))))=0:=by
    simpa only [map_add,map_nsmul,map_zero] using congrArg (fun A:Form k => (pd 0 A)) h0
 apply cancel_line (m:=min m 10) (w:=9)
 apply strip_unit (small_unit (n:=1716) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [⟨0,0,3,0⟩,⟨9,1,1,1⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,h0,True.intro⟩)
  [⟨⟨13,0,0,0⟩,2,547⟩,⟨⟨12,0,1,0⟩,0,234⟩,⟨⟨12,1,0,0⟩,1,-1950⟩,⟨⟨11,2,0,0⟩,0,1404⟩] 1716 9 ⟨⟨7,6,0,0⟩,[(45,⟨8,4,1,0⟩),(180,⟨9,2,2,0⟩),(180,⟨9,3,0,1⟩),(360,⟨10,1,1,1⟩)]⟩
  [⟨617760,9,⟨⟨10,1,1,1⟩,[]⟩⟩] (by simp only [Frame.free,Frame.target,Frame.finish,Frame.act,Frame.rep]; exact ⟨he0,True.intro⟩) (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nc8k (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h1 : ((pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) + (45 • (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) + (180 • (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))) + (180 • (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))) + (360 • (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))=0)
    (h : z^m ∣ T H) : z^(min m 10-8) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 have he1:((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))) + (45•(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))))) + (180•(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))) + (180•(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))))) + (360•(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))))=0:=by
    simpa only [map_add,map_nsmul,map_zero] using congrArg (fun A:Form k => (pd 0 (pd 0 (pd 0 (pd 0 A))))) h1
 apply cancel_line (m:=min m 10) (w:=8)
 apply strip_unit (small_unit (n:=17280) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨6,4,0,0⟩,0,210⟩,⟨⟨9,0,0,1⟩,1,154⟩,⟨⟨10,0,0,0⟩,4,113⟩,⟨⟨9,0,1,0⟩,2,-525⟩,⟨⟨8,1,0,1⟩,0,-90⟩,⟨⟨9,1,0,0⟩,3,-185⟩,⟨⟨7,3,0,0⟩,1,-180⟩,⟨⟨8,1,1,0⟩,1,1080⟩,⟨⟨7,2,1,0⟩,0,-540⟩] 17280 8 ⟨⟨7,1,1,1⟩,[]⟩
  [⟨84,8,⟨⟨4,6,0,0⟩,[(45,⟨5,4,1,0⟩),(180,⟨6,2,2,0⟩),(180,⟨6,3,0,1⟩),(360,⟨7,1,1,1⟩)]⟩⟩] (by simp only [Frame.free,Frame.target,Frame.finish,Frame.act,Frame.rep]; exact ⟨he1,True.intro⟩) (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl5J (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h1 : ((pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) + (45 • (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) + (180 • (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))) + (180 • (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))) + (360 • (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))=0)
    (h : z^m ∣ T H) : z^(min m 10-9) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 have he1:((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))))) + (45•(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))))) + (180•(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))))) + (180•(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))))) + (360•(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))))))=0:=by
    simpa only [map_add,map_nsmul,map_zero] using congrArg (fun A:Form k => (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 A)))))) h1
 apply cancel_line (m:=min m 10) (w:=9)
 apply strip_unit (small_unit (n:=453600) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨7,4,0,0⟩,0,-450⟩,⟨⟨10,0,0,1⟩,1,34⟩,⟨⟨10,0,1,0⟩,2,-315⟩,⟨⟨9,1,0,1⟩,0,725⟩] 453600 9 ⟨⟨8,1,1,1⟩,[]⟩
  [⟨1260,9,⟨⟨5,6,0,0⟩,[(45,⟨6,4,1,0⟩),(180,⟨7,2,2,0⟩),(180,⟨7,3,0,1⟩),(360,⟨8,1,1,1⟩)]⟩⟩] (by simp only [Frame.free,Frame.target,Frame.finish,Frame.act,Frame.rep]; exact ⟨he1,True.intro⟩) (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl5K (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h0 : (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))))=0)
    (h : z^m ∣ T H) : z^(min m 10-9) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))))) := by
  have he0:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))))=0:=by
    exact h0
  rw [he0,map_zero]
  exact dvd_zero _

theorem nl5L (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h0 : (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))))=0)
    (h : z^m ∣ T H) : z^(min m 10-9) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))))) := by
  have he0:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))))))=0:=by
    simpa only [map_add,map_nsmul,map_zero] using congrArg (fun A:Form k => (pd 0 A)) h0
  rw [he0,map_zero]
  exact dvd_zero _

theorem nl5S (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h1 : ((pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) + (45 • (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) + (180 • (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))) + (180 • (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))) + (360 • (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))=0)
    (h : z^m ∣ T H) : z^(min m 10-8) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 have he1:((pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) + (45•(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) + (180•(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))) + (180•(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))) + (360•(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))))=0:=by
    simpa only [map_add,map_nsmul,map_zero] using congrArg (fun A:Form k => (pd 0 (pd 0 (pd 0 A)))) h1
 apply cancel_line (m:=min m 10) (w:=8)
 apply strip_unit (small_unit (n:=60480) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨4,5,0,0⟩,0,378⟩,⟨⟨8,0,0,1⟩,2,-225⟩,⟨⟨9,0,0,0⟩,5,172⟩,⟨⟨7,0,1,1⟩,0,720⟩,⟨⟨8,0,1,0⟩,3,-540⟩,⟨⟨7,1,0,1⟩,1,432⟩,⟨⟨8,1,0,0⟩,4,-45⟩,⟨⟨5,4,0,0⟩,1,-504⟩] 60480 8 ⟨⟨6,1,1,1⟩,[]⟩
  [⟨168,8,⟨⟨3,6,0,0⟩,[(45,⟨4,4,1,0⟩),(180,⟨5,2,2,0⟩),(180,⟨5,3,0,1⟩),(360,⟨6,1,1,1⟩)]⟩⟩] (by simp only [Frame.free,Frame.target,Frame.finish,Frame.act,Frame.rep]; exact ⟨he1,True.intro⟩) (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl5T (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h2 : (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))=0)
    (h : z^m ∣ T H) : z^(min m 10-8) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))) := by
  have he2:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))=0:=by
    exact h2
  rw [he2,map_zero]
  exact dvd_zero _

theorem nl5U (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h2 : (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))=0)
    (h : z^m ∣ T H) : z^(min m 10-8) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))) := by
  have he2:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))))=0:=by
    simpa only [map_add,map_nsmul,map_zero] using congrArg (fun A:Form k => (pd 0 A)) h2
  rw [he2,map_zero]
  exact dvd_zero _

theorem nl5V (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h0 : (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))))=0)
    (h : z^m ∣ T H) : z^(min m 10-8) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))))) := by
  have he0:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))))=0:=by
    exact h0
  rw [he0,map_zero]
  exact dvd_zero _

theorem nl5N (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h0 : (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))))=0)
    (h : z^m ∣ T H) : z^(min m 10-8) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))))) := by
  have he0:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))))))=0:=by
    simpa only [map_add,map_nsmul,map_zero] using congrArg (fun A:Form k => (pd 0 A)) h0
  rw [he0,map_zero]
  exact dvd_zero _

theorem nc8m (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h1 : ((pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) + (45 • (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) + (180 • (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))) + (180 • (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))) + (360 • (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))=0) (h2 : (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))=0)
    (h : z^m ∣ T H) : z^(min m 10-8) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 have he1:((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))) + (45•(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))))) + (180•(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))) + (180•(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))))) + (360•(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))))=0:=by
    simpa only [map_add,map_nsmul,map_zero] using congrArg (fun A:Form k => (pd 0 (pd 0 (pd 0 (pd 0 A))))) h1
 have he2:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))=0:=by
    exact h2
 apply cancel_line (m:=min m 10) (w:=8)
 apply strip_unit (small_unit (n:=15120) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [⟨0,0,3,0⟩,⟨7,1,1,1⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,h2,True.intro⟩)
  [⟨⟨9,0,0,1⟩,1,-176⟩,⟨⟨10,0,0,0⟩,4,23⟩,⟨⟨7,3,0,0⟩,1,-360⟩,⟨⟨8,1,0,1⟩,0,315⟩,⟨⟨9,1,0,0⟩,3,40⟩,⟨⟨6,4,0,0⟩,0,210⟩] 15120 8 ⟨⟨6,3,0,1⟩,[]⟩
  [⟨84,8,⟨⟨4,6,0,0⟩,[(45,⟨5,4,1,0⟩),(180,⟨6,2,2,0⟩),(180,⟨6,3,0,1⟩),(360,⟨7,1,1,1⟩)]⟩⟩,⟨-30240,8,⟨⟨7,1,1,1⟩,[]⟩⟩] (by simp only [Frame.free,Frame.target,Frame.finish,Frame.act,Frame.rep]; exact ⟨he1,he2,True.intro⟩) (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl5W (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0)
    (h : z^m ∣ T H) : z^(min m 10-9) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=9)
 apply strip_unit (small_unit (n:=720) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨10,0,1,0⟩,2,1⟩,⟨⟨10,0,0,1⟩,1,-1⟩] 720 9 ⟨⟨7,3,0,1⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl5X (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0)
    (h : z^m ∣ T H) : z^(min m 10-9) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=9)
 apply strip_unit (small_unit (n:=990) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨11,0,1,0⟩,1,1⟩,⟨⟨11,0,0,1⟩,0,-1⟩] 990 9 ⟨⟨8,3,0,1⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl5Y (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0)
    (h : z^m ∣ T H) : z^(min m 10-9) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))))))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=9)
 apply strip_unit (small_unit (n:=17160) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨12,0,1,0⟩,0,13⟩,⟨⟨13,0,0,0⟩,2,-7⟩] 17160 9 ⟨⟨9,3,0,1⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl53 (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0)
    (h : z^m ∣ T H) : z^(min m 10-8) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=8)
 apply strip_unit (small_unit (n:=504) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨7,0,1,1⟩,0,-12⟩,⟨⟨9,0,0,0⟩,5,-2⟩,⟨⟨8,0,1,0⟩,3,9⟩] 504 8 ⟨⟨5,3,0,1⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl54 (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h4 : (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))))=0)
    (h : z^m ∣ T H) : z^(min m 10-8) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))) := by
  have he4:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))))=0:=by
    exact h4
  rw [he4,map_zero]
  exact dvd_zero _

theorem nl55 (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h4 : (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))))=0)
    (h : z^m ∣ T H) : z^(min m 10-8) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))))) := by
  have he4:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))))=0:=by
    simpa only [map_add,map_nsmul,map_zero] using congrArg (fun A:Form k => (pd 0 A)) h4
  rw [he4,map_zero]
  exact dvd_zero _

theorem nl56 (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h4 : (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))))=0)
    (h : z^m ∣ T H) : z^(min m 10-8) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))))) := by
  have he4:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))))))=0:=by
    simpa only [map_add,map_nsmul,map_zero] using congrArg (fun A:Form k => (pd 0 (pd 0 A))) h4
  rw [he4,map_zero]
  exact dvd_zero _

theorem nl57 (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h4 : (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))))=0)
    (h : z^m ∣ T H) : z^(min m 10-8) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))))))) := by
  have he4:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))))))=0:=by
    simpa only [map_add,map_nsmul,map_zero] using congrArg (fun A:Form k => (pd 0 (pd 0 (pd 0 A)))) h4
  rw [he4,map_zero]
  exact dvd_zero _

theorem nl5w (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0)
    (h : z^m ∣ T H) : z^(min m 10-8) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))))))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=8)
 apply strip_unit (small_unit (n:=432) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨7,0,2,0⟩,1,12⟩,⟨⟨8,0,0,1⟩,2,9⟩,⟨⟨9,0,0,0⟩,5,-2⟩,⟨⟨7,0,1,1⟩,0,-24⟩] 432 8 ⟨⟨7,0,0,2⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl5x (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h5 : (pd 1 (pd 1 (pd 1 (pd 3 H))))=0)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))))))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 have he5:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))=0:=by
    simpa only [map_add,map_nsmul,map_zero] using congrArg (fun A:Form k => (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 A)))))) h5
 apply cancel_line (m:=min m 9) (w:=7)
 apply strip_unit (small_unit (n:=432) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 9) h₀ [⟨0,0,3,0⟩,⟨0,3,0,1⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,h5,True.intro⟩)
  [⟨⟨7,0,2,0⟩,0,12⟩,⟨⟨8,0,0,1⟩,1,9⟩,⟨⟨9,0,0,0⟩,4,2⟩,⟨⟨8,0,1,0⟩,2,-18⟩] 432 7 ⟨⟨7,0,0,2⟩,[]⟩
  [⟨1008,7,⟨⟨5,3,0,1⟩,[]⟩⟩] (by simp only [Frame.free,Frame.target,Frame.finish,Frame.act,Frame.rep]; exact ⟨he5,True.intro⟩) (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl5y (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h4 : (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))))=0)
    (h : z^m ∣ T H) : z^(min m 10-8) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H)))))))))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 have he4:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))))=0:=by
    exact h4
 apply cancel_line (m:=min m 10) (w:=8)
 apply strip_unit (small_unit (n:=324) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [⟨0,0,3,0⟩,⟨6,3,0,1⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,h4,True.intro⟩)
  [⟨⟨8,0,2,0⟩,0,9⟩,⟨⟨9,0,0,1⟩,1,6⟩,⟨⟨10,0,0,0⟩,4,2⟩,⟨⟨9,0,1,0⟩,2,-14⟩] 324 8 ⟨⟨8,0,0,2⟩,[]⟩
  [⟨1008,8,⟨⟨6,3,0,1⟩,[]⟩⟩] (by simp only [Frame.free,Frame.target,Frame.finish,Frame.act,Frame.rep]; exact ⟨he4,True.intro⟩) (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl5z (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h4 : (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))))=0)
    (h : z^m ∣ T H) : z^(min m 10-9) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))))))))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 have he4:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))))=0:=by
    simpa only [map_add,map_nsmul,map_zero] using congrArg (fun A:Form k => (pd 0 A)) h4
 apply cancel_line (m:=min m 10) (w:=9)
 apply strip_unit (small_unit (n:=180) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [⟨0,0,3,0⟩,⟨6,3,0,1⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,h4,True.intro⟩)
  [⟨⟨9,0,2,0⟩,0,5⟩,⟨⟨10,0,0,1⟩,1,-2⟩] 180 9 ⟨⟨9,0,0,2⟩,[]⟩
  [⟨-5040,9,⟨⟨7,3,0,1⟩,[]⟩⟩] (by simp only [Frame.free,Frame.target,Frame.finish,Frame.act,Frame.rep]; exact ⟨he4,True.intro⟩) (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

end LineEight
end Triple
end Aster71.Contact
end
end
end
end
section
set_option autoImplicit false
section
section
set_option linter.all false
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}

namespace Triple
local notation "pd" => MvPolynomial.pderiv
variable [CharP k 2130706433]
open Aster71.Bevel
namespace LineEight

variable (α β : k)
open Aster71.SparseJet (Frame)
local notation "T" => tube α β
local notation "z" => lineX α
theorem nc8d (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0)
    (h : z^m ∣ T H) : z^(min m 9-4) ∣ T ((pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))) + (8 • (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))) + (8 • (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))) + (24 • (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=4)
 apply strip_unit (small_unit (n:=30) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 9) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨2,2,0,1⟩,0,-30⟩,⟨⟨0,5,0,0⟩,0,-3⟩,⟨⟨1,4,0,0⟩,1,45⟩,⟨⟨3,0,2,0⟩,1,30⟩,⟨⟨2,3,0,0⟩,2,-120⟩,⟨⟨4,0,1,0⟩,3,40⟩,⟨⟨4,0,0,1⟩,2,-25⟩,⟨⟨1,3,1,0⟩,0,-40⟩,⟨⟨4,1,0,0⟩,4,-15⟩,⟨⟨3,1,0,1⟩,1,60⟩,⟨⟨3,2,0,0⟩,3,90⟩,⟨⟨2,1,2,0⟩,0,-30⟩,⟨⟨2,2,1,0⟩,1,180⟩,⟨⟨3,1,1,0⟩,2,-180⟩] 30 4 ⟨⟨0,4,1,0⟩,[(8,⟨1,2,2,0⟩),(8,⟨1,3,0,1⟩),(24,⟨2,1,1,1⟩)]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl4H (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0)
    (h : z^m ∣ T H) : z^(min m 9-8) ∣ T ((pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))) + (8 • (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))) + (8 • (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))) + (24 • (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=8)
 apply strip_unit (small_unit (n:=6) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 9) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨3,0,1,2⟩,0,8⟩,⟨⟨2,2,0,2⟩,0,12⟩,⟨⟨1,3,1,1⟩,0,-4⟩,⟨⟨4,1,0,1⟩,4,-3⟩] 6 8 ⟨⟨1,4,1,0⟩,[(8,⟨2,2,2,0⟩),(8,⟨2,3,0,1⟩),(24,⟨3,1,1,1⟩)]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nc8f (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0)
    (h : z^m ∣ T H) : z^(min m 9-3) ∣ T (pd 1 (pd 2 (pd 3 H))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=3)
 apply strip_unit (small_unit (n:=36) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 9) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨1,1,1,0⟩,3,-3⟩,⟨⟨1,0,0,2⟩,0,-3⟩,⟨⟨0,1,1,1⟩,0,-3⟩,⟨⟨1,0,1,1⟩,1,3⟩,⟨⟨1,1,0,1⟩,2,3⟩,⟨⟨0,1,2,0⟩,1,3⟩,⟨⟨0,0,3,0⟩,0,-1⟩] 36 3 ⟨⟨0,1,1,1⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl4R (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T (pd 0 (pd 1 (pd 2 (pd 3 H)))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=7)
 apply strip_unit (small_unit (n:=12) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 9) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨1,1,1,1⟩,3,-1⟩,⟨⟨0,1,1,2⟩,0,1⟩] 12 7 ⟨⟨1,1,1,1⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl4S (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=7)
 apply strip_unit (small_unit (n:=144) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 9) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨1,1,2,1⟩,0,-6⟩,⟨⟨1,0,4,0⟩,0,1⟩,⟨⟨0,3,1,1⟩,0,4⟩] 144 7 ⟨⟨2,1,1,1⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl4T (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=7)
 apply strip_unit (small_unit (n:=240) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 9) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨1,4,1,0⟩,1,-5⟩,⟨⟨0,5,1,0⟩,0,4⟩,⟨⟨1,4,0,1⟩,0,5⟩] 240 7 ⟨⟨3,1,1,1⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nc8i (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0)
    (h : z^m ∣ T H) : z^(min m 9-4) ∣ T (pd 1 (pd 1 (pd 1 (pd 3 H)))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=4)
 apply strip_unit (small_unit (n:=24) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 9) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨3,0,1,0⟩,4,4⟩,⟨⟨2,0,0,2⟩,0,6⟩,⟨⟨3,0,0,1⟩,3,-4⟩,⟨⟨0,2,2,0⟩,0,-6⟩,⟨⟨0,4,0,0⟩,2,-3⟩,⟨⟨1,0,3,0⟩,0,4⟩,⟨⟨0,3,1,0⟩,1,8⟩,⟨⟨2,0,2,0⟩,2,-6⟩] 24 4 ⟨⟨0,3,0,1⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl48 (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h3 : (pd 1 (pd 2 (pd 3 H)))=0)
    (h : z^m ∣ T H) : z^(min m 9-6) ∣ T (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 have he3:(pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))=0:=by
    simpa only [map_add,map_nsmul,map_zero] using congrArg (fun A:Form k => (pd 0 (pd 0 A))) h3
 apply cancel_line (m:=min m 9) (w:=6)
 apply strip_unit (small_unit (n:=24) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 9) h₀ [⟨0,0,3,0⟩,⟨0,1,1,1⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,h3,True.intro⟩)
  [⟨⟨3,0,1,1⟩,2,4⟩,⟨⟨2,0,2,1⟩,0,-6⟩,⟨⟨0,3,2,0⟩,0,-6⟩,⟨⟨0,4,0,1⟩,0,-3⟩,⟨⟨0,4,1,0⟩,1,6⟩,⟨⟨1,1,3,0⟩,0,4⟩] 24 6 ⟨⟨1,3,0,1⟩,[]⟩
  [⟨144,6,⟨⟨2,1,1,1⟩,[]⟩⟩] (by simp only [Frame.free,Frame.target,Frame.finish,Frame.act,Frame.rep]; exact ⟨he3,True.intro⟩) (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl49 (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0)
    (h : z^m ∣ T H) : z^(min m 9-6) ∣ T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=6)
 apply strip_unit (small_unit (n:=180) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 9) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨3,0,3,0⟩,0,10⟩,⟨⟨4,0,1,1⟩,1,15⟩,⟨⟨4,0,0,2⟩,0,15⟩,⟨⟨4,0,2,0⟩,2,-30⟩,⟨⟨5,0,1,0⟩,4,18⟩,⟨⟨5,0,0,1⟩,3,-18⟩] 180 6 ⟨⟨2,3,0,1⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl4o (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0)
    (h : z^m ∣ T H) : z^(min m 9-2) ∣ T (pd 3 (pd 3 H)) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=2)
 apply strip_unit (small_unit (n:=36) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 9) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨0,0,2,0⟩,2,1⟩,⟨⟨0,0,0,2⟩,0,1⟩,⟨⟨0,0,1,1⟩,1,-2⟩] 36 2 ⟨⟨0,0,0,2⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl4n (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0)
    (h : z^m ∣ T H) : z^(min m 5-1) ∣ T (pd 3 (pd 3 H)) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 5)) h
 apply cancel_line (m:=min m 5) (w:=1)
 apply strip_unit (small_unit (n:=36) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 5) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨0,0,2,0⟩,1,1⟩,⟨⟨0,0,1,1⟩,0,-2⟩] 36 1 ⟨⟨0,0,0,2⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl4m (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0)
    (h : z^m ∣ T H) : z^(min m 2-0) ∣ T (pd 3 (pd 3 H)) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 2)) h
 apply cancel_line (m:=min m 2) (w:=0)
 apply strip_unit (small_unit (n:=36) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 2) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨0,0,2,0⟩,0,1⟩] 36 0 ⟨⟨0,0,0,2⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl4r (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0)
    (h : z^m ∣ T H) : z^(min m 9-3) ∣ T (pd 0 (pd 3 (pd 3 H))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=3)
 apply strip_unit (small_unit (n:=108) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 9) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨0,1,2,0⟩,1,3⟩,⟨⟨0,3,0,0⟩,3,-1⟩,⟨⟨0,2,0,1⟩,1,3⟩,⟨⟨0,1,1,1⟩,0,-6⟩] 108 3 ⟨⟨1,0,0,2⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl4q (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0)
    (h : z^m ∣ T H) : z^(min m 6-2) ∣ T (pd 0 (pd 3 (pd 3 H))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 6)) h
 apply cancel_line (m:=min m 6) (w:=2)
 apply strip_unit (small_unit (n:=36) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 6) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨1,0,2,0⟩,1,1⟩,⟨⟨1,0,1,1⟩,0,-2⟩] 36 2 ⟨⟨1,0,0,2⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl4p (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0)
    (h : z^m ∣ T H) : z^(min m 3-1) ∣ T (pd 0 (pd 3 (pd 3 H))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 3)) h
 apply cancel_line (m:=min m 3) (w:=1)
 apply strip_unit (small_unit (n:=36) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 3) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨1,0,2,0⟩,0,1⟩] 36 1 ⟨⟨1,0,0,2⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl4u (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0)
    (h : z^m ∣ T H) : z^(min m 9-4) ∣ T (pd 0 (pd 0 (pd 3 (pd 3 H)))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=4)
 apply strip_unit (small_unit (n:=36) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 9) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨2,0,2,0⟩,2,1⟩,⟨⟨2,0,0,2⟩,0,1⟩,⟨⟨2,0,1,1⟩,1,-2⟩] 36 4 ⟨⟨2,0,0,2⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl4t (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0)
    (h : z^m ∣ T H) : z^(min m 7-3) ∣ T (pd 0 (pd 0 (pd 3 (pd 3 H)))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 7)) h
 apply cancel_line (m:=min m 7) (w:=3)
 apply strip_unit (small_unit (n:=36) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 7) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨2,0,2,0⟩,1,1⟩,⟨⟨2,0,1,1⟩,0,-2⟩] 36 3 ⟨⟨2,0,0,2⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl4s (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h6 : (pd 1 (pd 1 (pd 1 (pd 3 H))))=0)
    (h : z^m ∣ T H) : z^(min m 4-2) ∣ T (pd 0 (pd 0 (pd 3 (pd 3 H)))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 4)) h
 have he6:(pd 1 (pd 1 (pd 1 (pd 3 H))))=0:=by
    exact h6
 apply cancel_line (m:=min m 4) (w:=2)
 apply strip_unit (small_unit (n:=108) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 4) h₀ [⟨0,0,3,0⟩,⟨0,3,0,1⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,h6,True.intro⟩)
  [⟨⟨3,0,1,0⟩,2,-2⟩,⟨⟨2,0,2,0⟩,0,3⟩] 108 2 ⟨⟨2,0,0,2⟩,[]⟩
  [⟨12,2,⟨⟨0,3,0,1⟩,[]⟩⟩] (by simp only [Frame.free,Frame.target,Frame.finish,Frame.act,Frame.rep]; exact ⟨he6,True.intro⟩) (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl4x (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0)
    (h : z^m ∣ T H) : z^(min m 9-5) ∣ T (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=5)
 apply strip_unit (small_unit (n:=36) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 9) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨3,0,1,1⟩,1,-2⟩,⟨⟨3,0,0,2⟩,0,1⟩,⟨⟨3,0,2,0⟩,2,1⟩] 36 5 ⟨⟨3,0,0,2⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl4w (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h6 : (pd 1 (pd 1 (pd 1 (pd 3 H))))=0) (h1 : ((pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))) + (8 • (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))) + (8 • (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))) + (24 • (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))=0) (h3 : (pd 1 (pd 2 (pd 3 H)))=0)
    (h : z^m ∣ T H) : z^(min m 8-4) ∣ T (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 8)) h
 have he6:(pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0:=by
    simpa only [map_add,map_nsmul,map_zero] using congrArg (fun A:Form k => (pd 0 A)) h6
 have he1:((pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))) + (8•(pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))) + (8•(pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))) + (24•(pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))=0:=by
    exact h1
 have he3:(pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))=0:=by
    simpa only [map_add,map_nsmul,map_zero] using congrArg (fun A:Form k => (pd 0 (pd 0 A))) h3
 apply cancel_line (m:=min m 8) (w:=4)
 apply strip_unit (small_unit (n:=360) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 8) h₀ [⟨0,0,3,0⟩,⟨0,3,0,1⟩,⟨0,1,1,1⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,h6,h3,True.intro⟩)
  [⟨⟨4,0,0,1⟩,2,-15⟩,⟨⟨3,0,1,1⟩,0,-20⟩,⟨⟨3,0,2,0⟩,1,10⟩,⟨⟨4,1,0,0⟩,4,15⟩,⟨⟨3,1,0,1⟩,1,80⟩,⟨⟨2,2,0,1⟩,0,-60⟩,⟨⟨0,5,0,0⟩,0,1⟩,⟨⟨1,4,0,0⟩,1,-15⟩,⟨⟨2,3,0,0⟩,2,70⟩,⟨⟨3,2,0,0⟩,3,-70⟩] 360 4 ⟨⟨3,0,0,2⟩,[]⟩
  [⟨-240,4,⟨⟨1,3,0,1⟩,[]⟩⟩,⟨30,4,⟨⟨0,4,1,0⟩,[(8,⟨1,2,2,0⟩),(8,⟨1,3,0,1⟩),(24,⟨2,1,1,1⟩)]⟩⟩,⟨-720,4,⟨⟨2,1,1,1⟩,[]⟩⟩] (by simp only [Frame.free,Frame.target,Frame.finish,Frame.act,Frame.rep]; exact ⟨he6,he1,he3,True.intro⟩) (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl4v (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h6 : (pd 1 (pd 1 (pd 1 (pd 3 H))))=0)
    (h : z^m ∣ T H) : z^(min m 5-3) ∣ T (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 5)) h
 have he6:(pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0:=by
    simpa only [map_add,map_nsmul,map_zero] using congrArg (fun A:Form k => (pd 0 A)) h6
 apply cancel_line (m:=min m 5) (w:=3)
 apply strip_unit (small_unit (n:=36) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 5) h₀ [⟨0,0,3,0⟩,⟨0,3,0,1⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,h6,True.intro⟩)
  [⟨⟨4,0,1,0⟩,2,-1⟩,⟨⟨3,0,2,0⟩,0,1⟩] 36 3 ⟨⟨3,0,0,2⟩,[]⟩
  [⟨12,3,⟨⟨1,3,0,1⟩,[]⟩⟩] (by simp only [Frame.free,Frame.target,Frame.finish,Frame.act,Frame.rep]; exact ⟨he6,True.intro⟩) (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl4z (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h6 : (pd 1 (pd 1 (pd 1 (pd 3 H))))=0) (h1 : ((pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))) + (8 • (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))) + (8 • (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))) + (24 • (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))=0) (h3 : (pd 1 (pd 2 (pd 3 H)))=0)
    (h : z^m ∣ T H) : z^(min m 9-5) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H)))))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 have he6:(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))=0:=by
    simpa only [map_add,map_nsmul,map_zero] using congrArg (fun A:Form k => (pd 0 (pd 0 A))) h6
 have he1:((pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))) + (8•(pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))) + (8•(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))) + (24•(pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))=0:=by
    simpa only [map_add,map_nsmul,map_zero] using congrArg (fun A:Form k => (pd 0 A)) h1
 have he3:(pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))=0:=by
    simpa only [map_add,map_nsmul,map_zero] using congrArg (fun A:Form k => (pd 0 (pd 0 (pd 0 A)))) h3
 apply cancel_line (m:=min m 9) (w:=5)
 apply strip_unit (small_unit (n:=3240) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 9) h₀ [⟨0,0,3,0⟩,⟨0,3,0,1⟩,⟨0,1,1,1⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,h6,h3,True.intro⟩)
  [⟨⟨5,0,1,0⟩,3,-20⟩,⟨⟨5,0,0,1⟩,2,-37⟩,⟨⟨4,0,2,0⟩,1,120⟩,⟨⟨4,0,1,1⟩,0,-180⟩,⟨⟨4,2,0,0⟩,3,-270⟩,⟨⟨1,5,0,0⟩,0,-3⟩,⟨⟨4,1,0,1⟩,1,330⟩,⟨⟨3,2,0,1⟩,0,-210⟩,⟨⟨3,3,0,0⟩,2,240⟩,⟨⟨5,1,0,0⟩,4,57⟩,⟨⟨3,1,2,0⟩,0,-30⟩,⟨⟨2,4,0,0⟩,1,-45⟩,⟨⟨2,3,1,0⟩,0,20⟩] 3240 5 ⟨⟨4,0,0,2⟩,[]⟩
  [⟨-1080,5,⟨⟨2,3,0,1⟩,[]⟩⟩,⟨150,5,⟨⟨1,4,1,0⟩,[(8,⟨2,2,2,0⟩),(8,⟨2,3,0,1⟩),(24,⟨3,1,1,1⟩)]⟩⟩,⟨-4320,5,⟨⟨3,1,1,1⟩,[]⟩⟩] (by simp only [Frame.free,Frame.target,Frame.finish,Frame.act,Frame.rep]; exact ⟨he6,he1,he3,True.intro⟩) (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl4y (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h6 : (pd 1 (pd 1 (pd 1 (pd 3 H))))=0)
    (h : z^m ∣ T H) : z^(min m 6-4) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H)))))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 6)) h
 have he6:(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))=0:=by
    simpa only [map_add,map_nsmul,map_zero] using congrArg (fun A:Form k => (pd 0 (pd 0 A))) h6
 apply cancel_line (m:=min m 6) (w:=4)
 apply strip_unit (small_unit (n:=180) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 6) h₀ [⟨0,0,3,0⟩,⟨0,3,0,1⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,h6,True.intro⟩)
  [⟨⟨5,0,1,0⟩,2,-6⟩,⟨⟨5,0,0,1⟩,1,6⟩,⟨⟨4,0,2,0⟩,0,5⟩] 180 4 ⟨⟨4,0,0,2⟩,[]⟩
  [⟨120,4,⟨⟨2,3,0,1⟩,[]⟩⟩] (by simp only [Frame.free,Frame.target,Frame.finish,Frame.act,Frame.rep]; exact ⟨he6,True.intro⟩) (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nc8j (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0)
    (h : z^m ∣ T H) : z^(min m 10-5) ∣ T ((pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) + (45 • (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) + (180 • (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))) + (180 • (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))) + (360 • (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=5)
 apply strip_unit (small_unit (n:=2) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨6,0,0,0⟩,5,2⟩,⟨⟨5,0,0,1⟩,2,-27⟩,⟨⟨2,4,0,0⟩,1,90⟩,⟨⟨1,5,0,0⟩,0,-9⟩,⟨⟨4,1,0,1⟩,1,60⟩,⟨⟨4,0,2,0⟩,1,30⟩,⟨⟨5,0,1,0⟩,3,60⟩,⟨⟨3,2,0,1⟩,0,-30⟩,⟨⟨3,3,0,0⟩,2,-220⟩,⟨⟨5,1,0,0⟩,4,-45⟩,⟨⟨2,3,1,0⟩,0,-60⟩,⟨⟨4,2,0,0⟩,3,180⟩,⟨⟨3,1,2,0⟩,0,-30⟩,⟨⟨4,1,1,0⟩,2,-240⟩,⟨⟨3,2,1,0⟩,1,240⟩] 2 5 ⟨⟨0,6,0,0⟩,[(45,⟨1,4,1,0⟩),(180,⟨2,2,2,0⟩),(180,⟨2,3,0,1⟩),(360,⟨3,1,1,1⟩)]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nc8l (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0)
    (h : z^m ∣ T H) : z^(min m 10-3) ∣ T (pd 1 (pd 2 (pd 3 H))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=3)
 apply strip_unit (small_unit (n:=36) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨1,1,1,0⟩,3,-3⟩,⟨⟨0,3,0,0⟩,3,1⟩,⟨⟨0,2,0,1⟩,1,-3⟩,⟨⟨0,1,1,1⟩,0,3⟩,⟨⟨1,0,1,1⟩,1,-3⟩,⟨⟨1,1,0,1⟩,2,3⟩,⟨⟨0,0,3,0⟩,0,-1⟩,⟨⟨1,0,2,0⟩,2,3⟩] 36 3 ⟨⟨0,1,1,1⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl5M (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0)
    (h : z^m ∣ T H) : z^(min m 10-8) ∣ T (pd 0 (pd 1 (pd 2 (pd 3 H)))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=8)
 apply strip_unit (small_unit (n:=12) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨1,1,1,1⟩,4,-1⟩,⟨⟨0,1,1,2⟩,1,1⟩] 12 8 ⟨⟨1,1,1,1⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl5O (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0)
    (h : z^m ∣ T H) : z^(min m 10-8) ∣ T (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=8)
 apply strip_unit (small_unit (n:=48) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨1,1,1,2⟩,0,-4⟩,⟨⟨0,1,4,0⟩,0,1⟩,⟨⟨1,0,3,1⟩,0,-2⟩] 48 8 ⟨⟨2,1,1,1⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl5P (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0)
    (h : z^m ∣ T H) : z^(min m 10-8) ∣ T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=8)
 apply strip_unit (small_unit (n:=360) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨1,3,1,1⟩,0,-10⟩,⟨⟨0,5,1,0⟩,1,6⟩,⟨⟨1,4,0,1⟩,1,5⟩] 360 8 ⟨⟨3,1,1,1⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nc8n (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h3 : (pd 1 (pd 2 (pd 3 H)))=0)
    (h : z^m ∣ T H) : z^(min m 10-4) ∣ T (pd 1 (pd 1 (pd 1 (pd 3 H)))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 have he3:(pd 0 (pd 1 (pd 2 (pd 3 H))))=0:=by
    simpa only [map_add,map_nsmul,map_zero] using congrArg (fun A:Form k => (pd 0 A)) h3
 apply cancel_line (m:=min m 10) (w:=4)
 apply strip_unit (small_unit (n:=24) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [⟨0,0,3,0⟩,⟨0,1,1,1⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,h3,True.intro⟩)
  [⟨⟨3,0,1,0⟩,4,4⟩,⟨⟨2,0,0,2⟩,0,6⟩,⟨⟨3,0,0,1⟩,3,-4⟩,⟨⟨0,2,2,0⟩,0,6⟩,⟨⟨0,4,0,0⟩,2,3⟩,⟨⟨1,0,3,0⟩,0,-4⟩,⟨⟨0,3,1,0⟩,1,-16⟩,⟨⟨2,0,2,0⟩,2,-6⟩,⟨⟨1,1,2,0⟩,1,12⟩,⟨⟨0,3,0,1⟩,0,8⟩,⟨⟨1,3,0,0⟩,3,4⟩,⟨⟨1,2,0,1⟩,1,-12⟩] 24 4 ⟨⟨0,3,0,1⟩,[]⟩
  [⟨288,4,⟨⟨1,1,1,1⟩,[]⟩⟩] (by simp only [Frame.free,Frame.target,Frame.finish,Frame.act,Frame.rep]; exact ⟨he3,True.intro⟩) (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl5Z (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0)
    (h : z^m ∣ T H) : z^(min m 10-8) ∣ T (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=8)
 apply strip_unit (small_unit (n:=6) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨3,0,1,1⟩,4,1⟩,⟨⟨2,0,1,2⟩,1,-3⟩] 6 8 ⟨⟨1,3,0,1⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl50 (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0)
    (h : z^m ∣ T H) : z^(min m 10-8) ∣ T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=8)
 apply strip_unit (small_unit (n:=120) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨3,0,1,2⟩,0,20⟩,⟨⟨2,0,4,0⟩,0,-15⟩,⟨⟨0,4,2,0⟩,0,90⟩,⟨⟨0,5,1,0⟩,1,-144⟩] 120 8 ⟨⟨2,3,0,1⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl5g (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0)
    (h : z^m ∣ T H) : z^(min m 10-3) ∣ T (pd 0 (pd 3 (pd 3 H))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=3)
 apply strip_unit (small_unit (n:=36) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨1,0,2,0⟩,2,1⟩,⟨⟨1,0,0,2⟩,0,1⟩,⟨⟨1,0,1,1⟩,1,-2⟩] 36 3 ⟨⟨1,0,0,2⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl5i (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0)
    (h : z^m ∣ T H) : z^(min m 6-2) ∣ T (pd 0 (pd 3 (pd 3 H))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 6)) h
 apply cancel_line (m:=min m 6) (w:=2)
 apply strip_unit (small_unit (n:=36) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 6) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨1,0,2,0⟩,1,1⟩,⟨⟨1,0,1,1⟩,0,-2⟩] 36 2 ⟨⟨1,0,0,2⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl5h (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0)
    (h : z^m ∣ T H) : z^(min m 3-1) ∣ T (pd 0 (pd 3 (pd 3 H))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 3)) h
 apply cancel_line (m:=min m 3) (w:=1)
 apply strip_unit (small_unit (n:=36) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 3) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨1,0,2,0⟩,0,1⟩] 36 1 ⟨⟨1,0,0,2⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl5j (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0)
    (h : z^m ∣ T H) : z^(min m 10-4) ∣ T (pd 0 (pd 0 (pd 3 (pd 3 H)))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=4)
 apply strip_unit (small_unit (n:=36) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨2,0,2,0⟩,2,1⟩,⟨⟨2,0,0,2⟩,0,1⟩,⟨⟨2,0,1,1⟩,1,-2⟩] 36 4 ⟨⟨2,0,0,2⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl5l (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0)
    (h : z^m ∣ T H) : z^(min m 7-3) ∣ T (pd 0 (pd 0 (pd 3 (pd 3 H)))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 7)) h
 apply cancel_line (m:=min m 7) (w:=3)
 apply strip_unit (small_unit (n:=36) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 7) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨2,0,2,0⟩,1,1⟩,⟨⟨2,0,1,1⟩,0,-2⟩] 36 3 ⟨⟨2,0,0,2⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl5k (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h5 : (pd 1 (pd 1 (pd 1 (pd 3 H))))=0)
    (h : z^m ∣ T H) : z^(min m 4-2) ∣ T (pd 0 (pd 0 (pd 3 (pd 3 H)))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 4)) h
 have he5:(pd 1 (pd 1 (pd 1 (pd 3 H))))=0:=by
    exact h5
 apply cancel_line (m:=min m 4) (w:=2)
 apply strip_unit (small_unit (n:=108) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 4) h₀ [⟨0,0,3,0⟩,⟨0,3,0,1⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,h5,True.intro⟩)
  [⟨⟨3,0,1,0⟩,2,-2⟩,⟨⟨2,0,2,0⟩,0,3⟩] 108 2 ⟨⟨2,0,0,2⟩,[]⟩
  [⟨12,2,⟨⟨0,3,0,1⟩,[]⟩⟩] (by simp only [Frame.free,Frame.target,Frame.finish,Frame.act,Frame.rep]; exact ⟨he5,True.intro⟩) (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl5m (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0)
    (h : z^m ∣ T H) : z^(min m 10-5) ∣ T (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=5)
 apply strip_unit (small_unit (n:=36) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨3,0,1,1⟩,1,-2⟩,⟨⟨3,0,0,2⟩,0,1⟩,⟨⟨3,0,2,0⟩,2,1⟩] 36 5 ⟨⟨3,0,0,2⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl5o (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h5 : (pd 1 (pd 1 (pd 1 (pd 3 H))))=0) (h3 : (pd 1 (pd 2 (pd 3 H)))=0)
    (h : z^m ∣ T H) : z^(min m 8-4) ∣ T (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 8)) h
 have he5:(pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0:=by
    simpa only [map_add,map_nsmul,map_zero] using congrArg (fun A:Form k => (pd 0 A)) h5
 have he3:(pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))=0:=by
    simpa only [map_add,map_nsmul,map_zero] using congrArg (fun A:Form k => (pd 0 (pd 0 A))) h3
 apply cancel_line (m:=min m 8) (w:=4)
 apply strip_unit (small_unit (n:=1440) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 8) h₀ [⟨0,0,3,0⟩,⟨0,3,0,1⟩,⟨0,1,1,1⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,h5,h3,True.intro⟩)
  [⟨⟨4,0,1,0⟩,3,-20⟩,⟨⟨4,0,0,1⟩,2,20⟩,⟨⟨3,0,1,1⟩,0,-80⟩,⟨⟨3,0,2,0⟩,1,70⟩,⟨⟨3,2,0,0⟩,3,-10⟩,⟨⟨0,5,0,0⟩,0,1⟩,⟨⟨1,4,0,0⟩,1,-15⟩,⟨⟨3,1,0,1⟩,1,20⟩,⟨⟨2,3,0,0⟩,2,10⟩,⟨⟨2,1,2,0⟩,0,-30⟩,⟨⟨1,3,1,0⟩,0,20⟩] 1440 4 ⟨⟨3,0,0,2⟩,[]⟩
  [⟨120,4,⟨⟨1,3,0,1⟩,[]⟩⟩,⟨-720,4,⟨⟨2,1,1,1⟩,[]⟩⟩] (by simp only [Frame.free,Frame.target,Frame.finish,Frame.act,Frame.rep]; exact ⟨he5,he3,True.intro⟩) (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl5n (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h5 : (pd 1 (pd 1 (pd 1 (pd 3 H))))=0)
    (h : z^m ∣ T H) : z^(min m 5-3) ∣ T (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 5)) h
 have he5:(pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0:=by
    simpa only [map_add,map_nsmul,map_zero] using congrArg (fun A:Form k => (pd 0 A)) h5
 apply cancel_line (m:=min m 5) (w:=3)
 apply strip_unit (small_unit (n:=36) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 5) h₀ [⟨0,0,3,0⟩,⟨0,3,0,1⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,h5,True.intro⟩)
  [⟨⟨4,0,1,0⟩,2,-1⟩,⟨⟨3,0,2,0⟩,0,1⟩] 36 3 ⟨⟨3,0,0,2⟩,[]⟩
  [⟨12,3,⟨⟨1,3,0,1⟩,[]⟩⟩] (by simp only [Frame.free,Frame.target,Frame.finish,Frame.act,Frame.rep]; exact ⟨he5,True.intro⟩) (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl5p (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0)
    (h : z^m ∣ T H) : z^(min m 10-6) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H)))))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=6)
 apply strip_unit (small_unit (n:=36) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨4,0,2,0⟩,2,1⟩,⟨⟨4,0,0,2⟩,0,1⟩,⟨⟨4,0,1,1⟩,1,-2⟩] 36 6 ⟨⟨4,0,0,2⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl5r (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h5 : (pd 1 (pd 1 (pd 1 (pd 3 H))))=0) (h3 : (pd 1 (pd 2 (pd 3 H)))=0) (h1 : ((pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) + (45 • (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) + (180 • (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))) + (180 • (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))) + (360 • (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))=0)
    (h : z^m ∣ T H) : z^(min m 9-5) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H)))))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 have he5:(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))=0:=by
    simpa only [map_add,map_nsmul,map_zero] using congrArg (fun A:Form k => (pd 0 (pd 0 A))) h5
 have he3:(pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))=0:=by
    simpa only [map_add,map_nsmul,map_zero] using congrArg (fun A:Form k => (pd 0 (pd 0 (pd 0 A)))) h3
 have he1:((pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) + (45•(pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) + (180•(pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))) + (180•(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))) + (360•(pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))=0:=by
    exact h1
 apply cancel_line (m:=min m 9) (w:=5)
 apply strip_unit (small_unit (n:=4320) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 9) h₀ [⟨0,0,3,0⟩,⟨0,3,0,1⟩,⟨0,1,1,1⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,h5,h3,True.intro⟩)
  [⟨⟨5,0,1,0⟩,3,-60⟩,⟨⟨5,0,0,1⟩,2,-81⟩,⟨⟨4,0,2,0⟩,1,210⟩,⟨⟨4,0,1,1⟩,0,-240⟩,⟨⟨3,1,2,0⟩,0,-90⟩,⟨⟨4,1,0,1⟩,1,540⟩,⟨⟨6,0,0,0⟩,5,-10⟩,⟨⟨2,4,0,0⟩,1,-210⟩,⟨⟨1,5,0,0⟩,0,21⟩,⟨⟨3,2,0,1⟩,0,-330⟩,⟨⟨3,3,0,0⟩,2,620⟩,⟨⟨5,1,0,0⟩,4,201⟩,⟨⟨4,2,0,0⟩,3,-660⟩,⟨⟨2,3,1,0⟩,0,60⟩] 4320 5 ⟨⟨4,0,0,2⟩,[]⟩
  [⟨-1440,5,⟨⟨2,3,0,1⟩,[]⟩⟩,⟨-5760,5,⟨⟨3,1,1,1⟩,[]⟩⟩,⟨10,5,⟨⟨0,6,0,0⟩,[(45,⟨1,4,1,0⟩),(180,⟨2,2,2,0⟩),(180,⟨2,3,0,1⟩),(360,⟨3,1,1,1⟩)]⟩⟩] (by simp only [Frame.free,Frame.target,Frame.finish,Frame.act,Frame.rep]; exact ⟨he5,he3,he1,True.intro⟩) (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl5q (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h5 : (pd 1 (pd 1 (pd 1 (pd 3 H))))=0)
    (h : z^m ∣ T H) : z^(min m 6-4) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H)))))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 6)) h
 have he5:(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))=0:=by
    simpa only [map_add,map_nsmul,map_zero] using congrArg (fun A:Form k => (pd 0 (pd 0 A))) h5
 apply cancel_line (m:=min m 6) (w:=4)
 apply strip_unit (small_unit (n:=180) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 6) h₀ [⟨0,0,3,0⟩,⟨0,3,0,1⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,h5,True.intro⟩)
  [⟨⟨5,0,1,0⟩,2,-6⟩,⟨⟨5,0,0,1⟩,1,6⟩,⟨⟨4,0,2,0⟩,0,5⟩] 180 4 ⟨⟨4,0,0,2⟩,[]⟩
  [⟨120,4,⟨⟨2,3,0,1⟩,[]⟩⟩] (by simp only [Frame.free,Frame.target,Frame.finish,Frame.act,Frame.rep]; exact ⟨he5,True.intro⟩) (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl5A (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0)
    (h : z^m ∣ T H) : z^(min m 10-2) ∣ T (pd 3 (pd 3 H)) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=2)
 apply strip_unit (small_unit (n:=36) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨0,0,2,0⟩,2,1⟩,⟨⟨0,0,0,2⟩,0,1⟩,⟨⟨0,0,1,1⟩,1,-2⟩] 36 2 ⟨⟨0,0,0,2⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

end LineEight
end Triple
end Aster71.Contact
end
end
end
section
section
set_option linter.all false
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}

namespace Triple
local notation "pd" => MvPolynomial.pderiv
variable [CharP k 2130706433]
open Aster71.Bevel
namespace LineEight

variable (α β : k)
open Aster71.SparseJet (Frame)
local notation "T" => tube α β
local notation "z" => lineX α
theorem nl4I (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0)
    (h : z^m ∣ T H) : z^(min m 9-8) ∣ T ((pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) + (8 • (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))) + (8 • (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))) + (24 • (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=8)
 apply strip_unit (small_unit (n:=90) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 9) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨2,4,0,1⟩,0,30⟩,⟨⟨4,1,0,2⟩,0,-45⟩,⟨⟨4,0,2,1⟩,0,30⟩,⟨⟨1,5,1,0⟩,0,-36⟩,⟨⟨4,0,3,0⟩,1,-10⟩] 90 8 ⟨⟨2,4,1,0⟩,[(8,⟨3,2,2,0⟩),(8,⟨3,3,0,1⟩),(24,⟨4,1,1,1⟩)]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl4J (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0)
    (h : z^m ∣ T H) : z^(min m 9-8) ∣ T ((pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) + (8 • (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))) + (8 • (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))) + (24 • (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=8)
 apply strip_unit (small_unit (n:=30) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 9) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨2,6,0,0⟩,0,4⟩,⟨⟨6,0,1,1⟩,1,8⟩,⟨⟨6,0,0,2⟩,0,-11⟩,⟨⟨6,1,0,1⟩,2,3⟩,⟨⟨5,1,1,1⟩,0,-12⟩] 30 8 ⟨⟨3,4,1,0⟩,[(8,⟨4,2,2,0⟩),(8,⟨4,3,0,1⟩),(24,⟨5,1,1,1⟩)]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl4U (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h1 : ((pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))) + (8 • (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))) + (8 • (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))) + (24 • (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))=0)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 have he1:((pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) + (8•(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))) + (8•(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))) + (24•(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))=0:=by
    simpa only [map_add,map_nsmul,map_zero] using congrArg (fun A:Form k => (pd 0 (pd 0 A))) h1
 apply cancel_line (m:=min m 9) (w:=7)
 apply strip_unit (small_unit (n:=2160) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 9) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨5,1,0,1⟩,2,9⟩,⟨⟨5,0,0,2⟩,0,-33⟩,⟨⟨2,5,0,0⟩,1,9⟩,⟨⟨1,6,0,0⟩,0,6⟩,⟨⟨4,0,3,0⟩,0,20⟩,⟨⟨5,0,1,1⟩,1,84⟩,⟨⟨3,3,0,1⟩,0,-30⟩,⟨⟨5,0,2,0⟩,2,-60⟩] 2160 7 ⟨⟨4,1,1,1⟩,[]⟩
  [⟨90,7,⟨⟨2,4,1,0⟩,[(8,⟨3,2,2,0⟩),(8,⟨3,3,0,1⟩),(24,⟨4,1,1,1⟩)]⟩⟩] (by simp only [Frame.free,Frame.target,Frame.finish,Frame.act,Frame.rep]; exact ⟨he1,True.intro⟩) (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl4V (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h1 : ((pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))) + (8 • (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))) + (8 • (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))) + (24 • (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))=0)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 have he1:((pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) + (8•(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))) + (8•(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))) + (24•(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))=0:=by
    simpa only [map_add,map_nsmul,map_zero] using congrArg (fun A:Form k => (pd 0 (pd 0 (pd 0 A)))) h1
 apply cancel_line (m:=min m 9) (w:=7)
 apply strip_unit (small_unit (n:=20160) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 9) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨7,1,0,0⟩,4,-32⟩,⟨⟨7,0,0,1⟩,2,-16⟩,⟨⟨6,0,1,1⟩,0,224⟩,⟨⟨8,0,0,0⟩,5,39⟩,⟨⟨3,5,0,0⟩,0,112⟩,⟨⟨7,0,1,0⟩,3,-160⟩,⟨⟨6,1,0,1⟩,1,140⟩,⟨⟨4,4,0,0⟩,1,-140⟩] 20160 7 ⟨⟨5,1,1,1⟩,[]⟩
  [⟨840,7,⟨⟨3,4,1,0⟩,[(8,⟨4,2,2,0⟩),(8,⟨4,3,0,1⟩),(24,⟨5,1,1,1⟩)]⟩⟩] (by simp only [Frame.free,Frame.target,Frame.finish,Frame.act,Frame.rep]; exact ⟨he1,True.intro⟩) (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nc8h (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h1 : ((pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))) + (8 • (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))) + (8 • (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))) + (24 • (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))=0) (h3 : (pd 1 (pd 2 (pd 3 H)))=0)
    (h : z^m ∣ T H) : z^(min m 9-6) ∣ T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 have he1:((pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) + (8•(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))) + (8•(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))) + (24•(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))=0:=by
    simpa only [map_add,map_nsmul,map_zero] using congrArg (fun A:Form k => (pd 0 (pd 0 A))) h1
 have he3:(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))=0:=by
    simpa only [map_add,map_nsmul,map_zero] using congrArg (fun A:Form k => (pd 0 (pd 0 (pd 0 (pd 0 A))))) h3
 apply cancel_line (m:=min m 9) (w:=6)
 apply strip_unit (small_unit (n:=10080) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 9) h₀ [⟨0,0,3,0⟩,⟨0,1,1,1⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,h3,True.intro⟩)
  [⟨⟨7,0,0,0⟩,5,18⟩,⟨⟨6,0,0,1⟩,2,-322⟩,⟨⟨5,0,2,0⟩,1,-420⟩,⟨⟨6,0,1,0⟩,3,280⟩,⟨⟨4,2,0,1⟩,0,-525⟩,⟨⟨2,5,0,0⟩,0,-210⟩,⟨⟨5,1,0,1⟩,1,798⟩,⟨⟨3,4,0,0⟩,1,840⟩,⟨⟨6,1,0,0⟩,4,-84⟩,⟨⟨4,3,0,0⟩,2,-525⟩,⟨⟨3,3,1,0⟩,0,-280⟩,⟨⟨4,1,2,0⟩,0,420⟩] 10080 6 ⟨⟨3,3,0,1⟩,[]⟩
  [⟨1050,6,⟨⟨2,4,1,0⟩,[(8,⟨3,2,2,0⟩),(8,⟨3,3,0,1⟩),(24,⟨4,1,1,1⟩)]⟩⟩,⟨-15120,6,⟨⟨4,1,1,1⟩,[]⟩⟩] (by simp only [Frame.free,Frame.target,Frame.finish,Frame.act,Frame.rep]; exact ⟨he1,he3,True.intro⟩) (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl43 (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=7)
 apply strip_unit (small_unit (n:=840) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 9) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨6,0,1,1⟩,0,-28⟩,⟨⟨7,0,0,1⟩,2,-4⟩,⟨⟨8,0,0,0⟩,5,-3⟩,⟨⟨7,0,1,0⟩,3,20⟩] 840 7 ⟨⟨4,3,0,1⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl5a (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h5 : (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))=0)
    (h : z^m ∣ T H) : z^(min m 9-6) ∣ T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))) := by
  have he5:(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))=0:=by
    exact h5
  rw [he5,map_zero]
  exact dvd_zero _

theorem nl5b (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h5 : (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))=0)
    (h : z^m ∣ T H) : z^(min m 9-6) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))) := by
  have he5:(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))=0:=by
    simpa only [map_add,map_nsmul,map_zero] using congrArg (fun A:Form k => (pd 0 A)) h5
  rw [he5,map_zero]
  exact dvd_zero _

theorem nl4B (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h5 : (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))=0) (h1 : ((pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))) + (8 • (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))) + (8 • (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))) + (24 • (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))=0) (h3 : (pd 1 (pd 2 (pd 3 H)))=0)
    (h : z^m ∣ T H) : z^(min m 9-6) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 have he5:(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))=0:=by
    exact h5
 have he1:((pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) + (8•(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))) + (8•(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))) + (24•(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))=0:=by
    simpa only [map_add,map_nsmul,map_zero] using congrArg (fun A:Form k => (pd 0 (pd 0 A))) h1
 have he3:(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))=0:=by
    simpa only [map_add,map_nsmul,map_zero] using congrArg (fun A:Form k => (pd 0 (pd 0 (pd 0 (pd 0 A))))) h3
 apply cancel_line (m:=min m 9) (w:=6)
 apply strip_unit (small_unit (n:=3024) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 9) h₀ [⟨0,0,3,0⟩,⟨3,3,0,1⟩,⟨0,1,1,1⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,h5,h3,True.intro⟩)
  [⟨⟨6,0,0,1⟩,2,-14⟩,⟨⟨5,0,2,0⟩,1,84⟩,⟨⟨5,0,1,1⟩,0,-168⟩,⟨⟨4,3,0,0⟩,2,-105⟩,⟨⟨2,5,0,0⟩,0,-42⟩,⟨⟨7,0,0,0⟩,5,6⟩,⟨⟨5,1,0,1⟩,1,210⟩,⟨⟨6,1,0,0⟩,4,-28⟩,⟨⟨3,4,0,0⟩,1,140⟩,⟨⟨4,2,0,1⟩,0,-105⟩] 3024 6 ⟨⟨5,0,0,2⟩,[]⟩
  [⟨-1680,6,⟨⟨3,3,0,1⟩,[]⟩⟩,⟨210,6,⟨⟨2,4,1,0⟩,[(8,⟨3,2,2,0⟩),(8,⟨3,3,0,1⟩),(24,⟨4,1,1,1⟩)]⟩⟩,⟨-5040,6,⟨⟨4,1,1,1⟩,[]⟩⟩] (by simp only [Frame.free,Frame.target,Frame.finish,Frame.act,Frame.rep]; exact ⟨he5,he1,he3,True.intro⟩) (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl4A (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h5 : (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))=0)
    (h : z^m ∣ T H) : z^(min m 7-5) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 7)) h
 have he5:(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))=0:=by
    exact h5
 apply cancel_line (m:=min m 7) (w:=5)
 apply strip_unit (small_unit (n:=756) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 7) h₀ [⟨0,0,3,0⟩,⟨3,3,0,1⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,h5,True.intro⟩)
  [⟨⟨6,0,1,0⟩,2,-28⟩,⟨⟨6,0,0,1⟩,1,21⟩,⟨⟨5,0,2,0⟩,0,21⟩,⟨⟨7,0,0,0⟩,4,1⟩] 756 5 ⟨⟨5,0,0,2⟩,[]⟩
  [⟨840,5,⟨⟨3,3,0,1⟩,[]⟩⟩] (by simp only [Frame.free,Frame.target,Frame.finish,Frame.act,Frame.rep]; exact ⟨he5,True.intro⟩) (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl4D (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H)))))))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=7)
 apply strip_unit (small_unit (n:=1008) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 9) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨6,0,2,0⟩,1,28⟩,⟨⟨7,0,0,1⟩,2,16⟩,⟨⟨8,0,0,0⟩,5,-3⟩,⟨⟨6,0,1,1⟩,0,-56⟩] 1008 7 ⟨⟨6,0,0,2⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl4C (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h5 : (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))=0)
    (h : z^m ∣ T H) : z^(min m 8-6) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H)))))))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 8)) h
 have he5:(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))=0:=by
    simpa only [map_add,map_nsmul,map_zero] using congrArg (fun A:Form k => (pd 0 A)) h5
 apply cancel_line (m:=min m 8) (w:=6)
 apply strip_unit (small_unit (n:=1008) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 8) h₀ [⟨0,0,3,0⟩,⟨3,3,0,1⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,h5,True.intro⟩)
  [⟨⟨6,0,2,0⟩,0,28⟩,⟨⟨7,0,0,1⟩,1,24⟩,⟨⟨8,0,0,0⟩,4,3⟩,⟨⟨7,0,1,0⟩,2,-40⟩] 1008 6 ⟨⟨6,0,0,2⟩,[]⟩
  [⟨1680,6,⟨⟨4,3,0,1⟩,[]⟩⟩] (by simp only [Frame.free,Frame.target,Frame.finish,Frame.act,Frame.rep]; exact ⟨he5,True.intro⟩) (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl5C (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0)
    (h : z^m ∣ T H) : z^(min m 10-9) ∣ T ((pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) + (45 • (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) + (180 • (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))) + (180 • (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))) + (360 • (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=9)
 apply strip_unit (small_unit (n:=2) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨6,0,0,1⟩,5,2⟩,⟨⟨4,0,1,2⟩,0,15⟩,⟨⟨2,4,0,1⟩,1,15⟩,⟨⟨4,1,0,2⟩,1,-45⟩,⟨⟨1,5,1,0⟩,1,-12⟩] 2 9 ⟨⟨1,6,0,0⟩,[(45,⟨2,4,1,0⟩),(180,⟨3,2,2,0⟩),(180,⟨3,3,0,1⟩),(360,⟨4,1,1,1⟩)]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl5D (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0)
    (h : z^m ∣ T H) : z^(min m 10-9) ∣ T ((pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) + (45 • (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))) + (180 • (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))) + (180 • (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))) + (360 • (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=9)
 apply strip_unit (small_unit (n:=2) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨6,0,0,2⟩,1,2⟩,⟨⟨2,6,0,0⟩,1,10⟩,⟨⟨5,1,0,2⟩,0,-9⟩,⟨⟨5,0,2,1⟩,0,6⟩,⟨⟨5,0,3,0⟩,1,-2⟩,⟨⟨2,5,1,0⟩,0,-6⟩] 2 9 ⟨⟨2,6,0,0⟩,[(45,⟨3,4,1,0⟩),(180,⟨4,2,2,0⟩),(180,⟨4,3,0,1⟩),(360,⟨5,1,1,1⟩)]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl5Q (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h1 : ((pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) + (45 • (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) + (180 • (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))) + (180 • (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))) + (360 • (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))=0)
    (h : z^m ∣ T H) : z^(min m 10-8) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 have he1:((pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) + (45•(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) + (180•(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))) + (180•(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))) + (360•(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))=0:=by
    simpa only [map_add,map_nsmul,map_zero] using congrArg (fun A:Form k => (pd 0 A)) h1
 apply cancel_line (m:=min m 10) (w:=8)
 apply strip_unit (small_unit (n:=720) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨1,6,0,0⟩,1,-24⟩,⟨⟨3,3,0,1⟩,1,-60⟩,⟨⟨2,4,0,1⟩,0,75⟩,⟨⟨4,0,2,1⟩,0,30⟩,⟨⟨4,1,0,2⟩,0,45⟩,⟨⟨6,0,0,1⟩,4,-2⟩,⟨⟨5,0,0,2⟩,1,30⟩,⟨⟨4,0,3,0⟩,1,-10⟩,⟨⟨5,0,1,1⟩,2,-18⟩] 720 8 ⟨⟨4,1,1,1⟩,[]⟩
  [⟨2,8,⟨⟨1,6,0,0⟩,[(45,⟨2,4,1,0⟩),(180,⟨3,2,2,0⟩),(180,⟨3,3,0,1⟩),(360,⟨4,1,1,1⟩)]⟩⟩] (by simp only [Frame.free,Frame.target,Frame.finish,Frame.act,Frame.rep]; exact ⟨he1,True.intro⟩) (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl5R (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h1 : ((pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) + (45 • (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) + (180 • (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))) + (180 • (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))) + (360 • (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))=0)
    (h : z^m ∣ T H) : z^(min m 10-8) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 have he1:((pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) + (45•(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))) + (180•(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))) + (180•(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))) + (360•(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))=0:=by
    simpa only [map_add,map_nsmul,map_zero] using congrArg (fun A:Form k => (pd 0 (pd 0 A))) h1
 apply cancel_line (m:=min m 10) (w:=8)
 apply strip_unit (small_unit (n:=5040) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨6,1,0,1⟩,2,-21⟩,⟨⟨6,0,0,2⟩,0,-49⟩,⟨⟨7,0,0,1⟩,3,38⟩,⟨⟨2,6,0,0⟩,0,42⟩,⟨⟨6,0,1,1⟩,1,84⟩,⟨⟨3,5,0,0⟩,1,-42⟩,⟨⟨7,0,1,0⟩,4,-60⟩,⟨⟨7,1,0,0⟩,5,18⟩] 5040 8 ⟨⟨5,1,1,1⟩,[]⟩
  [⟨14,8,⟨⟨2,6,0,0⟩,[(45,⟨3,4,1,0⟩),(180,⟨4,2,2,0⟩),(180,⟨4,3,0,1⟩),(360,⟨5,1,1,1⟩)]⟩⟩] (by simp only [Frame.free,Frame.target,Frame.finish,Frame.act,Frame.rep]; exact ⟨he1,True.intro⟩) (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl51 (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0)
    (h : z^m ∣ T H) : z^(min m 10-8) ∣ T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=8)
 apply strip_unit (small_unit (n:=180) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨5,0,0,2⟩,1,-9⟩,⟨⟨4,0,2,1⟩,0,-15⟩,⟨⟨4,0,3,0⟩,1,5⟩,⟨⟨5,0,1,1⟩,2,9⟩] 180 8 ⟨⟨3,3,0,1⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl52 (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0)
    (h : z^m ∣ T H) : z^(min m 10-8) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=8)
 apply strip_unit (small_unit (n:=210) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨7,0,0,1⟩,3,-5⟩,⟨⟨6,0,0,2⟩,0,7⟩,⟨⟨6,0,1,1⟩,1,-7⟩,⟨⟨7,0,1,0⟩,4,5⟩] 210 8 ⟨⟨4,3,0,1⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl5s (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h5 : (pd 1 (pd 1 (pd 1 (pd 3 H))))=0) (h1 : ((pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) + (45 • (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) + (180 • (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))) + (180 • (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))) + (360 • (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))=0) (h3 : (pd 1 (pd 2 (pd 3 H)))=0)
    (h : z^m ∣ T H) : z^(min m 10-6) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 have he5:(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))=0:=by
    simpa only [map_add,map_nsmul,map_zero] using congrArg (fun A:Form k => (pd 0 (pd 0 (pd 0 A)))) h5
 have he1:((pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) + (45•(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) + (180•(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))) + (180•(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))) + (360•(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))=0:=by
    simpa only [map_add,map_nsmul,map_zero] using congrArg (fun A:Form k => (pd 0 A)) h1
 have he3:(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))=0:=by
    simpa only [map_add,map_nsmul,map_zero] using congrArg (fun A:Form k => (pd 0 (pd 0 (pd 0 (pd 0 A))))) h3
 apply cancel_line (m:=min m 10) (w:=6)
 apply strip_unit (small_unit (n:=12096) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [⟨0,0,3,0⟩,⟨0,3,0,1⟩,⟨0,1,1,1⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,h5,h3,True.intro⟩)
  [⟨⟨6,0,1,0⟩,3,-140⟩,⟨⟨6,0,0,1⟩,2,-329⟩,⟨⟨5,0,2,0⟩,1,546⟩,⟨⟨5,0,1,1⟩,0,-672⟩,⟨⟨5,2,0,0⟩,3,-2100⟩,⟨⟨7,0,0,0⟩,5,-34⟩,⟨⟨2,5,0,0⟩,0,21⟩,⟨⟨5,1,0,1⟩,1,1764⟩,⟨⟨6,1,0,0⟩,4,665⟩,⟨⟨4,3,0,0⟩,2,1820⟩,⟨⟨4,2,0,1⟩,0,-1050⟩,⟨⟨3,3,1,0⟩,0,140⟩,⟨⟨3,4,0,0⟩,1,-490⟩,⟨⟨4,1,2,0⟩,0,-210⟩] 12096 6 ⟨⟨5,0,0,2⟩,[]⟩
  [⟨-6720,6,⟨⟨3,3,0,1⟩,[]⟩⟩,⟨42,6,⟨⟨1,6,0,0⟩,[(45,⟨2,4,1,0⟩),(180,⟨3,2,2,0⟩),(180,⟨3,3,0,1⟩),(360,⟨4,1,1,1⟩)]⟩⟩,⟨-20160,6,⟨⟨4,1,1,1⟩,[]⟩⟩] (by simp only [Frame.free,Frame.target,Frame.finish,Frame.act,Frame.rep]; exact ⟨he5,he1,he3,True.intro⟩) (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl5t (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h5 : (pd 1 (pd 1 (pd 1 (pd 3 H))))=0)
    (h : z^m ∣ T H) : z^(min m 7-5) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 7)) h
 have he5:(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))=0:=by
    simpa only [map_add,map_nsmul,map_zero] using congrArg (fun A:Form k => (pd 0 (pd 0 (pd 0 A)))) h5
 apply cancel_line (m:=min m 7) (w:=5)
 apply strip_unit (small_unit (n:=756) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 7) h₀ [⟨0,0,3,0⟩,⟨0,3,0,1⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,h5,True.intro⟩)
  [⟨⟨6,0,1,0⟩,2,-28⟩,⟨⟨6,0,0,1⟩,1,21⟩,⟨⟨5,0,2,0⟩,0,21⟩,⟨⟨7,0,0,0⟩,4,1⟩] 756 5 ⟨⟨5,0,0,2⟩,[]⟩
  [⟨840,5,⟨⟨3,3,0,1⟩,[]⟩⟩] (by simp only [Frame.free,Frame.target,Frame.finish,Frame.act,Frame.rep]; exact ⟨he5,True.intro⟩) (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl5u (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h5 : (pd 1 (pd 1 (pd 1 (pd 3 H))))=0) (h1 : ((pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) + (45 • (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) + (180 • (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))) + (180 • (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))) + (360 • (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))=0) (h3 : (pd 1 (pd 2 (pd 3 H)))=0)
    (h : z^m ∣ T H) : z^(min m 10-7) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H)))))))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 have he5:(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))=0:=by
    simpa only [map_add,map_nsmul,map_zero] using congrArg (fun A:Form k => (pd 0 (pd 0 (pd 0 (pd 0 A))))) h5
 have he1:((pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) + (45•(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))) + (180•(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))) + (180•(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))) + (360•(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))=0:=by
    simpa only [map_add,map_nsmul,map_zero] using congrArg (fun A:Form k => (pd 0 (pd 0 A))) h1
 have he3:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))=0:=by
    simpa only [map_add,map_nsmul,map_zero] using congrArg (fun A:Form k => (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 A)))))) h3
 apply cancel_line (m:=min m 10) (w:=7)
 apply strip_unit (small_unit (n:=2016) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [⟨0,0,3,0⟩,⟨0,3,0,1⟩,⟨0,1,1,1⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,h5,h3,True.intro⟩)
  [⟨⟨6,0,2,0⟩,1,56⟩,⟨⟨7,0,0,1⟩,2,-51⟩,⟨⟨6,0,1,1⟩,0,-112⟩,⟨⟨5,3,0,0⟩,2,-168⟩,⟨⟨8,0,0,0⟩,5,9⟩,⟨⟨3,5,0,0⟩,0,-63⟩,⟨⟨6,1,0,1⟩,1,252⟩,⟨⟨7,1,0,0⟩,4,-15⟩,⟨⟨4,4,0,0⟩,1,210⟩,⟨⟨5,2,0,1⟩,0,-126⟩] 2016 7 ⟨⟨6,0,0,2⟩,[]⟩
  [⟨-2520,7,⟨⟨4,3,0,1⟩,[]⟩⟩,⟨14,7,⟨⟨2,6,0,0⟩,[(45,⟨3,4,1,0⟩),(180,⟨4,2,2,0⟩),(180,⟨4,3,0,1⟩),(360,⟨5,1,1,1⟩)]⟩⟩,⟨-5040,7,⟨⟨5,1,1,1⟩,[]⟩⟩] (by simp only [Frame.free,Frame.target,Frame.finish,Frame.act,Frame.rep]; exact ⟨he5,he1,he3,True.intro⟩) (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem nl5v (hi : Raw.index H≤6) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h5 : (pd 1 (pd 1 (pd 1 (pd 3 H))))=0)
    (h : z^m ∣ T H) : z^(min m 8-6) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H)))))))) := by
 have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 8)) h
 have he5:(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))=0:=by
    simpa only [map_add,map_nsmul,map_zero] using congrArg (fun A:Form k => (pd 0 (pd 0 (pd 0 (pd 0 A))))) h5
 apply cancel_line (m:=min m 8) (w:=6)
 apply strip_unit (small_unit (n:=1008) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 8) h₀ [⟨0,0,3,0⟩,⟨0,3,0,1⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,h5,True.intro⟩)
  [⟨⟨6,0,2,0⟩,0,28⟩,⟨⟨7,0,0,1⟩,1,24⟩,⟨⟨8,0,0,0⟩,4,3⟩,⟨⟨7,0,1,0⟩,2,-40⟩] 1008 6 ⟨⟨6,0,0,2⟩,[]⟩
  [⟨1680,6,⟨⟨4,3,0,1⟩,[]⟩⟩] (by simp only [Frame.free,Frame.target,Frame.finish,Frame.act,Frame.rep]; exact ⟨he5,True.intro⟩) (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

end LineEight
end Triple
end Aster71.Contact
end
end
end
end
