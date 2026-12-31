import ProximityPrize.SubmissionLower.SevenFlow0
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
namespace Aster71.SixCards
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
end Aster71.SixCards

namespace Aster71.SixCards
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
end Aster71.SixCards

namespace Aster71.SixCards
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
end Aster71.SixCards

namespace Aster71.SixCards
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
end Aster71.SixCards

noncomputable section
namespace Aster71.Contact.Triple.LineEight
open MvPolynomial
variable {k:Type} [Field k]
def sixArray (α β:k):Aster71.SixCards.Frame (Form k) where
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

end Aster71.Contact.Triple.LineEight
end

end

noncomputable section
namespace Aster71.Contact.Triple.LineEight
open MvPolynomial Aster71.SixCards
variable {k:Type} [Field k] {H:Form k} {m:ℕ}

-- A mixed partial, in the same order as the four iterated pderiv operators.
def sixTouch (g:Key) (H:Form k):Form k :=
 iter 0 g.a (iter 1 g.b (iter 2 g.c (iter 3 g.d H)))

def sixInactive (H:Form k) : List Key→Prop
 | []=> True
 | k::ks=>sixTouch k H=0 ∧ sixInactive H ks

private theorem sixPower_eq (α β:k) (i:Fin 4) (n:ℕ) (F:Form k) :
  (sixArray α β).rep i n F=iter i n F:=by
 induction n with
 | zero=>rfl
 | succ n ih=>rw[Frame.rep,ih,iter_more];rfl

private theorem sixTouch_eq (α β:k) (g:Key) (F:Form k):
 (sixArray α β).act g F=sixTouch g F:=by
 simp only [Frame.act,sixTouch,sixPower_eq]

private theorem sixInactive_eq (α β:k) (gs:List Key) (h:sixInactive H gs):
 (sixArray α β).kills H gs:=by
 induction gs with
 | nil=>exact True.intro
 | cons g gs ih=>rw[Frame.kills,sixTouch_eq];exact ⟨h.1,ih h.2⟩

-- Low to high: the four multiplicities (5,5,3,3 bits), exponent (5), sign (1),
-- and absolute value. No bounds on this encoding enter the proof.
def sixItemof (w:ℕ) : Item :=
 let c:=Nat.div w 4194304
 ⟨⟨Nat.mod w 32,Nat.mod (Nat.div w 32) 32,Nat.mod (Nat.div w 1024) 8,
     Nat.mod (Nat.div w 8192) 8⟩,Nat.mod (Nat.div w 65536) 32,
     bif Nat.beq (Nat.mod (Nat.div w 2097152) 2) 0 then (c:ℤ) else -(c:ℤ)⟩

def sixGridok (ks:List Key) (n e u:ℕ) (q:Key) (xs:List ℕ) : Bool :=
 decide (0 < u ∧ u < 2130706433) && test n 6 ks (xs.map sixItemof) [⟨q,e,-(u:ℤ)⟩]

private theorem sixSwitchsign {R:Type} [CommRing R] {x y z:R} {u:ℕ}
 (h:x ∣ -(u:R)*y*z):x ∣ (u:R)*(y*z):=by
 rw[neg_mul,neg_mul,mul_assoc] at h
 exact dvd_neg.mp h

theorem sixEarned [CharP k 2130706433] (α β:k) (hi:Raw.index H ≤ 6)
 (h:lineX α^m ∣ tube α β H) (ks:List Key) (hc:sixInactive H ks)
 (n e u:ℕ) (q:Key) (xs:List ℕ) (hp:sixGridok ks n e u q xs=true):
 lineX α^(min m n-e) ∣ tube α β (sixTouch q H):=by
 rw[sixGridok,Bool.and_eq_true,decide_eq_true_eq] at hp
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m n)) h
 apply cancel_line (m:=min m n) (w:=e)
 apply strip_unit (small_unit hp.1.1 hp.1.2)
 have hv:=(sixArray α β).verify (H:=H) (min_le_right m n) hi
   (sixInactive_eq α β ks hc) h₀ (xs.map sixItemof) [⟨q,e,-(u:ℤ)⟩] hp.2
 rw[Frame.sumRows,Frame.sumRows,add_zero,Frame.atom,sixTouch_eq,Int.cast_neg,
   Int.cast_natCast] at hv
 exact sixSwitchsign hv

end Aster71.Contact.Triple.LineEight
end
section SlopeRows
set_option autoImplicit false
set_option maxHeartbeats 8000000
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
local notation "pd" => MvPolynomial.pderiv (R:=Polynomial k) (σ:=Fin 4)

variable[CharP k 2130706433]
open Aster71.Bevel
namespace LineEight
set_option Elab.async false
variable(α β:k)
local notation "T" => tube α β
local notation "z" => lineX α
-- Fix the types of the ring operations throughout these identities.
local infixl:65 (priority := high) " + " => @HAdd.hAdd (Form k) (Form k) (Form k) _
local infixl:70 (priority := high) " * " => @HMul.hMul (Form k) (Form k) (Form k) _
local infixr:80 (priority := high) " ^ " => @HPow.hPow (Form k) ℕ (Form k) _
local notation "D1" x:max => pd 1 x
local notation "D2" x:max => pd 2 x
local notation "D3" x:max => pd 3 x
local notation "D11" x:max => pd 1 (D1 x)
local notation "D12" x:max => pd 1 (D2 x)
local notation "D13" x:max => pd 1 (D3 x)
local notation "D22" x:max => pd 2 (D2 x)
local notation "D23" x:max => pd 2 (D3 x)
local notation "D111" x:max => pd 1 (D11 x)
local notation "D112" x:max => pd 1 (D12 x)
local notation "D113" x:max => pd 1 (D13 x)
local notation "D122" x:max => pd 1 (D22 x)
local notation "D123" x:max => pd 1 (D23 x)
local notation "D222" x:max => pd 2 (D22 x)
local notation "D0123" x:max => pd 0 (D123 x)
local notation "D0222" x:max => pd 0 (D222 x)
local notation "D1111" x:max => pd 1 (D111 x)
local notation "D1112" x:max => pd 1 (D112 x)
local notation "D1113" x:max => pd 1 (D113 x)
local notation "D1122" x:max => pd 1 (D122 x)
local notation "D00123" x:max => pd 0 (D0123 x)
local notation "D00222" x:max => pd 0 (D0222 x)
local notation "D01113" x:max => pd 0 (D1113 x)
local notation "D01122" x:max => pd 0 (D1122 x)
local notation "D11111" x:max => pd 1 (D1111 x)
local notation "D11112" x:max => pd 1 (D1112 x)
local notation "D000123" x:max => pd 0 (D00123 x)
local notation "D000222" x:max => pd 0 (D00222 x)
local notation "D001113" x:max => pd 0 (D01113 x)
local notation "D001122" x:max => pd 0 (D01122 x)
local notation "D011112" x:max => pd 0 (D11112 x)
local notation "D111111" x:max => pd 1 (D11111 x)
local notation "D0000123" x:max => pd 0 (D000123 x)
local notation "D0000222" x:max => pd 0 (D000222 x)
local notation "D0001113" x:max => pd 0 (D001113 x)
local notation "D0001122" x:max => pd 0 (D001122 x)
local notation "D0011112" x:max => pd 0 (D011112 x)
local notation "D0111111" x:max => pd 0 (D111111 x)
local notation "D00000123" x:max => pd 0 (D0000123 x)
local notation "D00000222" x:max => pd 0 (D0000222 x)
local notation "D00001113" x:max => pd 0 (D0001113 x)
local notation "D00001122" x:max => pd 0 (D0001122 x)
local notation "D00011112" x:max => pd 0 (D0011112 x)
local notation "D00111111" x:max => pd 0 (D0111111 x)
local notation "D000000123" x:max => pd 0 (D00000123 x)
local notation "D000000222" x:max => pd 0 (D00000222 x)
local notation "D000001113" x:max => pd 0 (D00001113 x)
local notation "D000001122" x:max => pd 0 (D00001122 x)
local notation "D000011112" x:max => pd 0 (D00011112 x)
local notation "D000111111" x:max => pd 0 (D00111111 x)
local notation "D0000000123" x:max => pd 0 (D000000123 x)
local notation "D0000000222" x:max => pd 0 (D000000222 x)
local notation "D0000001113" x:max => pd 0 (D000001113 x)
local notation "D0000001122" x:max => pd 0 (D000001122 x)
local notation "D0000011112" x:max => pd 0 (D000011112 x)
local notation "D0000111111" x:max => pd 0 (D000111111 x)
local notation "D00000000123" x:max => pd 0 (D0000000123 x)
local notation "D00000000222" x:max => pd 0 (D0000000222 x)
local notation "D00000001113" x:max => pd 0 (D0000001113 x)
local notation "D00000001122" x:max => pd 0 (D0000001122 x)
local notation "D00000011112" x:max => pd 0 (D0000011112 x)
local notation "D00000111111" x:max => pd 0 (D0000111111 x)

theorem force7_222(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 7-3)∣T (D222 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 3 8 ⟨0,0,3,0⟩
  [12656704,6488160] (by decide+kernel)

theorem force7_123(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 7-3)∣T (D123 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 3 36 ⟨0,1,1,1⟩
  [6294528,12592160,12657665,12722209,14877729] (by decide+kernel)

theorem force7_1122(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 7-4)∣T (D1122 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 4 24 ⟨0,2,2,0⟩
  [16785504,6422656,52502593,52568098,25428034] (by decide+kernel)

theorem force7_0222(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 7-4)∣T (D0222 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 4 16 ⟨1,0,3,0⟩
  [8396896,6422656] (by decide+kernel)

theorem force7_1113(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 7-4)∣T (D1113 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 4 6 ⟨0,3,0,1⟩
  [14754818,4197377,4457475] (by decide+kernel)

theorem force7_0123(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 7-4)∣T (D0123 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 4 36 ⟨1,1,1,1⟩
  [6299744,4197377,14689313,4260960] (by decide+kernel)

theorem force7_11112(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 7-4)∣T (D11112 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 4 10 ⟨0,4,1,0⟩
  [21110788,6291616,21037185,23330852,44171362,42139715] (by decide+kernel)

theorem force7_01122(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 7-4)∣T (D01122 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 4 120 ⟨1,2,2,0⟩
  [8388768,86056995,23134337,42139715] (by decide+kernel)

theorem qforce7_00222(hi:Raw.index H≤6)
  (h:z^m∣T H):z^(min m 7-4)∣T (D00222 H):=
 sixEarned α β hi h [] True.intro 7 4 80 ⟨2,0,3,0⟩
  [6291616,86056995,125837378,21037185,86114402,42139715] (by decide+kernel)

theorem force7_00222(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 7-4)∣T (D00222 H):=
 qforce7_00222 α β hi h

theorem force7_01113(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 7-4)∣T (D01113 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 4 180 ⟨1,3,0,1⟩
  [107094020,10485920,169878531,44113955,125837378,62980225,105055236,128057442,84082755,44041313,128058403,125831202] (by decide+kernel)

theorem force7_00123(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 7-4)∣T (D00123 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 4 432 ⟨2,1,1,1⟩
  [8527876,4194464,83895299,134291491,102768706,39911553,10683396,75628642,44236867,33555553,52560931,27265058] (by decide+kernel)

theorem force7_111111(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 7-5)∣T (D111111 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 5 1 ⟨0,6,0,0⟩
  [27402245,4521990] (by decide+kernel)

theorem force7_011112(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 7-5)∣T (D011112 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 5 10 ⟨1,4,1,0⟩
  [8527877,21045284,10747941] (by decide+kernel)

theorem force7_001122(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 7-5)∣T (D001122 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 5 120 ⟨2,2,2,0⟩
  [35790853,169943076,25165985,167780419,33816613,65077378] (by decide+kernel)

theorem force7_000222(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 7-5)∣T (D000222 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 5 80 ⟨3,0,3,0⟩
  [8527877,42016804,14680225,44048451,10747941,21037186] (by decide+kernel)

theorem force7_001113(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 7-5)∣T (D001113 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 5 60 ⟨2,3,0,1⟩
  [14819333,23077892,12780549] (by decide+kernel)

theorem force7_000123(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 7-5)∣T (D000123 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 5 720 ⟨3,1,1,1⟩
  [19013637,104866820,83959844,12583073,41951299,8586245,8650789,44105858,128058404,41944162] (by decide+kernel)

theorem force7_0111111(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 7-5)∣T (D0111111 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 5 7 ⟨1,6,0,0⟩
  [31531014,8650759] (by decide+kernel)

theorem force7_0011112(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 7-5)∣T (D0011112 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 5 210 ⟨2,4,1,0⟩
  [29433862,8650759,176168997,90374182] (by decide+kernel)

theorem force7_0001122(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 7-5)∣T (D0001122 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 5 840 ⟨3,2,2,0⟩
  [176234502,17039367,530587685,295895078,880934981,146800771,589365348] (by decide+kernel)

theorem qforce7_0000222(hi:Raw.index H≤6)
  (h:z^m∣T H):z^(min m 7-5)∣T (D0000222 H):=
 sixEarned α β hi h [] True.intro 7 5 280 ⟨4,0,3,0⟩
  [90251270,19136519,176168997,205717542,530710597,148897923,440467556] (by decide+kernel)

theorem force7_0000222(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 7-5)∣T (D0000222 H):=
 qforce7_0000222 α β hi h

theorem force7_0001113(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 7-5)∣T (D0001113 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 5 840 ⟨3,3,0,1⟩
  [90251270,6553607,117572614,90179589] (by decide+kernel)

theorem force7_0000123(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 7-5)∣T (D0000123 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 5 2520 ⟨4,1,1,1⟩
  [119611398,8650759,352329765,176292870,119734310,176162821,528613445,146800771,589365348,882967589,440403012] (by decide+kernel)

theorem force7_00111111(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 7-6)∣T (D00111111 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 6 7 ⟨2,6,0,0⟩
  [4268039] (by decide+kernel)

theorem force7_00011112(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 7-6)∣T (D00011112 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 6 210 ⟨3,4,1,0⟩
  [4268039,31465510] (by decide+kernel)

theorem force7_00001122(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 7-6)∣T (D00001122 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 6 420 ⟨4,2,2,0⟩
  [4268039,60825638,29491270] (by decide+kernel)

theorem force7_00000222(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 7-6)∣T (D00000222 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 6 56 ⟨5,0,3,0⟩
  [4268039,90185766,58851398,31522917] (by decide+kernel)

theorem force7_00001113(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 7-6)∣T (D00001113 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 6 210 ⟨4,3,0,1⟩
  [6365191,4326407] (by decide+kernel)

theorem force7_00000123(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 7-6)∣T (D00000123 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 6 504 ⟨5,1,1,1⟩
  [18948103,29368358,16909319,31523878] (by decide+kernel)

theorem force7_000111111(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 7-6)∣T (D000111111 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 6 28 ⟨3,6,0,0⟩
  [4202504] (by decide+kernel)

theorem force7_000011112(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 7-6)∣T (D000011112 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 6 140 ⟨4,4,1,0⟩
  [4202504,6422568] (by decide+kernel)

theorem force7_000001122(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 7-6)∣T (D000001122 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 6 336 ⟨5,2,2,0⟩
  [12591112,19005480,16842823] (by decide+kernel)

theorem qforce7_000000222(hi:Raw.index H≤6)
  (h:z^m∣T H):z^(min m 7-6)∣T (D000000222 H):=
 sixEarned α β hi h [] True.intro 7 6 112 ⟨6,0,3,0⟩
  [58728456,90308648,125894727,60817510] (by decide+kernel)

theorem force7_000000222(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 7-6)∣T (D000000222 H):=
 qforce7_000000222 α β hi h

theorem force7_000001113(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 7-6)∣T (D000001113 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 6 336 ⟨5,3,0,1⟩
  [6299656,4260872] (by decide+kernel)

theorem force7_000000123(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 7-6)∣T (D000000123 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 6 672 ⟨6,1,1,1⟩
  [31465480,21038088,16908328,35652647] (by decide+kernel)

theorem force8_222(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-4)∣T (D222 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 4 8 ⟨0,0,3,0⟩
  [12722240,6553696] (by decide+kernel)

theorem force8_123(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-4)∣T (D123 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 4 24 ⟨0,1,1,1⟩
  [6301696,8463392,8528897,8593441,10748961] (by decide+kernel)

theorem force8_1122(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-4)∣T (D1122 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 4 24 ⟨0,2,2,0⟩
  [18882656,12714112,50405441,52568098,35848289,25428034] (by decide+kernel)

theorem force8_0222(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-4)∣T (D0222 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 4 16 ⟨1,0,3,0⟩
  [8396896,6422656] (by decide+kernel)

theorem force8_1113(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-4)∣T (D1113 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 4 24 ⟨0,3,0,1⟩
  [18882656,19079171,6422656,52503554,16780289,33621088,17040387,27265088] (by decide+kernel)

theorem force8_0123(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-4)∣T (D0123 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 4 144 ⟨1,1,1,1⟩
  [52437088,4325504,50405441,16780289,52438049,50398304,19071073,27265088] (by decide+kernel)

theorem force8_11112(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-5)∣T (D11112 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 5 2 ⟨0,4,1,0⟩
  [4399108,8396897,16916515,27336770,6422657,6619172,8585314] (by decide+kernel)

theorem force8_01122(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-5)∣T (D01122 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 5 120 ⟨1,2,2,0⟩
  [12648608,41951329,128000066,65142913,84082786] (by decide+kernel)

theorem force8_00222(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-5)∣T (D00222 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 5 16 ⟨2,0,3,0⟩
  [8396897,6422657] (by decide+kernel)

theorem force8_01113(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-5)∣T (D01113 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 5 24 ⟨1,3,0,1⟩
  [14884868,35726339,12846084,8391682] (by decide+kernel)

theorem force8_00123(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-5)∣T (D00123 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 5 1440 ⟨2,1,1,1⟩
  [39911584,211820641,251732034,62915712,104988801,83889154,253764642,86179938] (by decide+kernel)

theorem force8_111111(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-5)∣T (D111111 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 5 1 ⟨0,6,0,0⟩
  [27402245,4521990,125838340,65079300] (by decide+kernel)

theorem force8_011112(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-5)∣T (D011112 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 5 10 ⟨1,4,1,0⟩
  [21110789,85992452,6291617,23330853,21037186,42010628,42139716,44171363] (by decide+kernel)

theorem force8_001122(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-5)∣T (D001122 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 5 120 ⟨2,2,2,0⟩
  [27402245,167781380,44113956,16777377,25428005,65077378,86050820,44236868,84017251] (by decide+kernel)

theorem qforce8_000222(hi:Raw.index H≤6)
  (h:z^m∣T H):z^(min m 8-5)∣T (D000222 H):=
 sixEarned α β hi h [] True.intro 8 5 80 ⟨3,0,3,0⟩
  [25305093,128000036,14680225,125837379,27525157,62980226,126025796,170000483] (by decide+kernel)

theorem force8_000222(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-5)∣T (D000222 H):=
 qforce8_000222 α β hi h

theorem force8_001113(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-5)∣T (D001113 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 5 240 ⟨2,3,0,1⟩
  [81928197,230695940,107028516,23068833,125837379,117638149,40108069,125894786,211879940,209911876,253886563,128058404,44041314,125831203] (by decide+kernel)

theorem force8_000123(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-5)∣T (D000123 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 5 480 ⟨3,1,1,1⟩
  [6430725,148907012,188817444,12583073,127934531,19072005,21233701,86048898,125896708,128122948,167903331,44172324,41944162,44042275] (by decide+kernel)

theorem force8_0111111(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-6)∣T (D0111111 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 6 7 ⟨1,6,0,0⟩
  [31596550,8716295] (by decide+kernel)

theorem force8_0011112(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-6)∣T (D0011112 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 6 210 ⟨2,4,1,0⟩
  [29499398,8716295,176234533,90439718] (by decide+kernel)

theorem force8_0001122(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-6)∣T (D0001122 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 6 840 ⟨3,2,2,0⟩
  [58859526,17104903,178520102,442507332,352518213] (by decide+kernel)

theorem force8_0000222(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-6)∣T (D0000222 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 6 1680 ⟨4,0,3,0⟩
  [60956678,69533703,706813989,528744486,1321214020,90177698,706936901] (by decide+kernel)

theorem force8_0001113(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-6)∣T (D0001113 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 6 420 ⟨3,3,0,1⟩
  [31596550,6619143,90186757,58917894] (by decide+kernel)

theorem force8_0000123(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-6)∣T (D0000123 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 6 840 ⟨4,1,1,1⟩
  [90316806,10813447,60826629,176234533,117638150,29622310,295830565,146802724] (by decide+kernel)

theorem force8_00111111(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-6)∣T (D00111111 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 6 28 ⟨2,6,0,0⟩
  [35725319,12845064] (by decide+kernel)

theorem force8_00011112(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-6)∣T (D00011112 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 6 280 ⟨3,4,1,0⟩
  [12845064,117448742,69402663] (by decide+kernel)

theorem force8_00001122(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-6)∣T (D00001122 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 6 1680 ⟨4,2,2,0⟩
  [302063623,71565320,706748454,740491303,1761738822,1176567909,293601412] (by decide+kernel)

theorem qforce8_00000222(hi:Raw.index H≤6)
  (h:z^m∣T H):z^(min m 8-6)∣T (D00000222 H):=
 sixEarned α β hi h [] True.intro 8 6 224 ⟨5,0,3,0⟩
  [69279751,35913736,117448742,268632103,589430854,469827685,148897924] (by decide+kernel)

theorem force8_00000222(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-6)∣T (D00000222 H):=
 qforce8_00000222 α β hi h

theorem force8_00001113(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-6)∣T (D00001113 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 6 1680 ⟨4,3,0,1⟩
  [102834183,14942216,167904263,119539718] (by decide+kernel)

theorem force8_00000123(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-6)∣T (D00000123 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 6 2016 ⟨5,1,1,1⟩
  [102834183,17039368,234889254,167904263,170065959,117442566,587333702,589365349,146800772,706806822,352322629] (by decide+kernel)

theorem force8_000111111(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-7)∣T (D000111111 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 7 28 ⟨3,6,0,0⟩
  [4268040] (by decide+kernel)

theorem force8_000011112(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-7)∣T (D000011112 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 7 280 ⟨4,4,1,0⟩
  [4268040,18882599] (by decide+kernel)

theorem force8_000001122(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-7)∣T (D000001122 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 7 336 ⟨5,2,2,0⟩
  [4268040,35659815,16908359] (by decide+kernel)

theorem force8_000000222(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-7)∣T (D000000222 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 7 224 ⟨6,0,3,0⟩
  [29433864,354426919,251789383,119603302] (by decide+kernel)

theorem force8_000001113(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-7)∣T (D000001113 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 7 336 ⟨5,3,0,1⟩
  [6365192,4326408] (by decide+kernel)

theorem force8_000000123(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-7)∣T (D000000123 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 7 672 ⟨6,1,1,1⟩
  [23142408,33562663,21103624,35718183] (by decide+kernel)

theorem force8_0000111111(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-7)∣T (D0000111111 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 7 84 ⟨4,6,0,0⟩
  [4202505] (by decide+kernel)

theorem force8_0000011112(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-7)∣T (D0000011112 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 7 252 ⟨5,4,1,0⟩
  [4202505,6422569] (by decide+kernel)

theorem force8_0000001122(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-7)∣T (D0000001122 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 7 1008 ⟨6,2,2,0⟩
  [29368329,44171305,37814344] (by decide+kernel)

theorem qforce8_0000000222(hi:Raw.index H≤6)
  (h:z^m∣T H):z^(min m 8-7)∣T (D0000000222 H):=
 sixEarned α β hi h [] True.intro 8 7 96 ⟨7,0,3,0⟩
  [50339849,86114345,113311816,52428903] (by decide+kernel)

theorem force8_0000000222(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-7)∣T (D0000000222 H):=
 qforce8_0000000222 α β hi h

theorem force8_0000001113(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-7)∣T (D0000001113 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 7 504 ⟨6,3,0,1⟩
  [6299657,4260873] (by decide+kernel)

theorem force8_0000000123(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-7)∣T (D0000000123 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 7 864 ⟨7,1,1,1⟩
  [35659785,25232393,21102633,39846952] (by decide+kernel)

theorem force9_222(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-4)∣T (D222 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 4 8 ⟨0,0,3,0⟩
  [14696480,12722240,6553696] (by decide+kernel)

theorem force9_123(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-4)∣T (D123 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 4 24 ⟨0,1,1,1⟩
  [10502176,6301696,8463392,8528897,8593441,10748961] (by decide+kernel)

theorem force9_1122(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-5)∣T (D1122 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 5 24 ⟨0,2,2,0⟩
  [100679713,16851040,6488192,52568129,52633634,25493570] (by decide+kernel)

theorem force9_0222(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-5)∣T (D0222 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 5 16 ⟨1,0,3,0⟩
  [8462432,6488192] (by decide+kernel)

theorem force9_1113(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-5)∣T (D1113 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 5 36 ⟨0,3,0,1⟩
  [18948192,27533315,4391040,25175104,37758977,77734914,18877472,25494531] (by decide+kernel)

theorem force9_0123(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-5)∣T (D0123 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 5 72 ⟨1,1,1,1⟩
  [25182241,18948192,4391040,25175104,12593153,10488864,27337761] (by decide+kernel)

theorem force9_11112(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-5)∣T (D11112 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 5 10 ⟨0,4,1,0⟩
  [44056579,21176324,6357152,21102721,23396388,44236898,42205251] (by decide+kernel)

theorem force9_01122(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-5)∣T (D01122 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 5 24 ⟨1,2,2,0⟩
  [25182211,18882657,52568099,50405442,12714113,35848290,25428035] (by decide+kernel)

theorem force9_00222(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-5)∣T (D00222 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 5 80 ⟨2,0,3,0⟩
  [44056579,4260000,83894369,84025379,128000066,65142913,84082786,44302403] (by decide+kernel)

theorem force9_01113(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-5)∣T (D01113 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 5 24 ⟨1,3,0,1⟩
  [10502147,6496260,8454304,18882657,16916515,25239618,14681216,14811265,4457476,8391682,52438050,10747971,33621089] (by decide+kernel)

theorem force9_00123(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-5)∣T (D00123 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 5 720 ⟨2,1,1,1⟩
  [211828739,63119364,33620128,337649761,251732995,86122531,629219394,65012864,63045761,65274884,41946114,505422882,253952098,42205251,251724897] (by decide+kernel)

theorem force9_111111(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-6)∣T (D111111 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 6 1 ⟨0,6,0,0⟩
  [62930948,27467781,4587526] (by decide+kernel)

theorem force9_011112(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-6)∣T (D011112 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 6 10 ⟨1,4,1,0⟩
  [104873988,19079173,10485952,107094052,44048482,37814433,125902915,17104933,44171394] (by decide+kernel)

theorem force9_001122(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-6)∣T (D001122 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 6 120 ⟨2,2,2,0⟩
  [251674628,52633605,10485952,253894692,85991522,50397345,251732035,50659365,65142914] (by decide+kernel)

theorem force9_000222(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-6)∣T (D000222 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 6 80 ⟨3,0,3,0⟩
  [125845508,27467781,10485952,128065572,37814433,125902915,25493541,65142914] (by decide+kernel)

theorem force9_001113(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-6)∣T (D001113 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 6 180 ⟨2,3,0,1⟩
  [188760068,77799429,190915588,75760645,41946115] (by decide+kernel)

theorem force9_000123(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-6)∣T (D000123 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 6 1440 ⟨3,1,1,1⟩
  [1386233860,289611781,75497664,125903876,1258430500,251666530,379650209,1134633027,40109061,254083109,440533122,41946115,253764643,62915713] (by decide+kernel)

theorem force9_0111111(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-6)∣T (D0111111 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 6 7 ⟨1,6,0,0⟩
  [60956678,12910599,176169989,90245125] (by decide+kernel)

theorem force9_0011112(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-6)∣T (D0011112 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 6 70 ⟨2,4,1,0⟩
  [88219654,8716295,236987397,149159974,31457442,117508101,293797957,146866307,295829604] (by decide+kernel)

theorem force9_0001122(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-6)∣T (D0001122 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 6 840 ⟨3,2,2,0⟩
  [178397190,35979271,704652293,178331685,411303974,176160930,354486277,883097669,736166019,1174536292] (by decide+kernel)

theorem qforce9_0000222(hi:Raw.index H≤6)
  (h:z^m∣T H):z^(min m 9-6)∣T (D0000222 H):=
 sixEarned α β hi h [] True.intro 9 6 280 ⟨4,0,3,0⟩
  [146939910,17104903,530653221,266600486,440410180,90177698,881000517,440467587,1029832804] (by decide+kernel)

theorem force9_0000222(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-6)∣T (D0000222 H):=
 qforce9_0000222 α β hi h

theorem force9_0001113(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-6)∣T (D0001113 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 6 840 ⟨3,3,0,1⟩
  [119676934,12910599,528491525,530653221,293798918,266600486,440410180,90177698,618727429,881000517,440467587,883032164,440404004,442565700] (by decide+kernel)

theorem force9_0000123(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-6)∣T (D0000123 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 6 840 ⟨4,1,1,1⟩
  [60956678,6619143,236987397,469835813,88342566,295706692,29360290,264308741,295895109,148963459,293732452,295830565,148899876,293667908] (by decide+kernel)

theorem force9_00111111(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-7)∣T (D00111111 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 7 28 ⟨2,6,0,0⟩
  [35790855,12910600] (by decide+kernel)

theorem force9_00011112(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-7)∣T (D00011112 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 7 280 ⟨3,4,1,0⟩
  [12910600,117514278,69468199] (by decide+kernel)

theorem force9_00001122(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-7)∣T (D00001122 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 7 1680 ⟨4,2,2,0⟩
  [33693703,63242248,234954790,405012519,706748485,587399238] (by decide+kernel)

theorem force9_00000222(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-7)∣T (D00000222 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 7 2240 ⟨5,0,3,0⟩
  [218243079,241500168,1763778598,1157890087,2113937477,1176698950,119537827] (by decide+kernel)

theorem force9_00001113(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-7)∣T (D00001113 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 7 840 ⟨4,3,0,1⟩
  [19013639,15007752,119546886,84083719] (by decide+kernel)

theorem force9_00000123(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-7)∣T (D00000123 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 7 504 ⟨5,1,1,1⟩
  [39985159,15007752,60826630,88154150,84083719,25428007,178390054,88082469] (by decide+kernel)

theorem force9_000111111(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-7)∣T (D000111111 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 7 84 ⟨3,6,0,0⟩
  [39919624,17039369] (by decide+kernel)

theorem force9_000011112(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-7)∣T (D000011112 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 7 420 ⟨4,4,1,0⟩
  [14753800,17039369,100671527,65208360] (by decide+kernel)

theorem force9_000001122(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-7)∣T (D000001122 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 7 336 ⟨5,2,2,0⟩
  [50405384,21233673,102768679,170065960,352452679,237043814,58720389] (by decide+kernel)

theorem qforce9_000000222(hi:Raw.index H≤6)
  (h:z^m∣T H):z^(min m 9-7)∣T (D000000222 H):=
 sixEarned α β hi h [] True.intro 9 7 672 ⟨6,0,3,0⟩
  [190914568,174325769,301998119,1132658728,2267152455,1761673318,530579589] (by decide+kernel)

theorem force9_000000222(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-7)∣T (D000000222 H):=
 qforce9_000000222 α β hi h

theorem force9_000001113(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-7)∣T (D000001113 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 7 1008 ⟨5,3,0,1⟩
  [39919624,10747913,75629576,52430855] (by decide+kernel)

theorem force9_000000123(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-7)∣T (D000000123 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 7 2016 ⟨6,1,1,1⟩
  [102834184,29622281,201334823,188875784,253952040,100665351,755105863,706805862,176160901,706806823,352322630] (by decide+kernel)

theorem force9_0000111111(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-8)∣T (D0000111111 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 8 84 ⟨4,6,0,0⟩
  [4268041] (by decide+kernel)

theorem force9_0000011112(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-8)∣T (D0000011112 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 8 420 ⟨5,4,1,0⟩
  [4268041,14688296] (by decide+kernel)

theorem force9_0000001122(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-8)∣T (D0000001122 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 8 336 ⟨6,2,2,0⟩
  [4268041,27271208,12714056] (by decide+kernel)

theorem force9_0000000222(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-8)∣T (D0000000222 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 8 96 ⟨7,0,3,0⟩
  [16850953,153100328,113377352,52494439] (by decide+kernel)

theorem force9_0000001113(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-8)∣T (D0000001113 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 8 504 ⟨6,3,0,1⟩
  [6365193,4326409] (by decide+kernel)

theorem force9_0000000123(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-8)∣T (D0000000123 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 8 288 ⟨7,1,1,1⟩
  [10559497,12591144,8520713,14746664] (by decide+kernel)

theorem force9_00000111111(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-8)∣T (D00000111111 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 8 210 ⟨5,6,0,0⟩
  [4202506] (by decide+kernel)

theorem force9_00000011112(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-8)∣T (D00000011112 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 8 420 ⟨6,4,1,0⟩
  [4202506,6422570] (by decide+kernel)

theorem force9_00000001122(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-8)∣T (D00000001122 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 8 720 ⟨7,2,2,0⟩
  [16785418,27394090,21037129] (by decide+kernel)

theorem qforce9_00000000222(hi:Raw.index H≤6)
  (h:z^m∣T H):z^(min m 9-8)∣T (D00000000222 H):=
 sixEarned α β hi h [] True.intro 9 8 120 ⟨8,0,3,0⟩
  [62922762,115474474,146866249,65011816] (by decide+kernel)

theorem force9_00000000222(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-8)∣T (D00000000222 H):=
 qforce9_00000000222 α β hi h

theorem force9_00000001113(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-8)∣T (D00000001113 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 8 720 ⟨7,3,0,1⟩
  [6299658,4260874] (by decide+kernel)

theorem force9_00000000123(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-8)∣T (D00000000123 H):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 8 1080 ⟨8,1,1,1⟩
  [39854090,29426698,25296938,44041257] (by decide+kernel)

end LineEight
end Triple
end Aster71.Contact
end
end SlopeRows
