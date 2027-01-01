import ProximityPrize.SubmissionLower.Slateord9_25
import ProximityPrize.SubmissionLower.BevelBill
import ProximityPrize.SubmissionLower.Arc024
set_option linter.all false

set_option Elab.async false

private theorem Dp{p:Prop}(h:p:=by decide):p:=h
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
section
set_option Elab.async false
set_option linter.all false
-- TripleCap
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
section TripleCap
set_option autoImplicit false
set_option maxHeartbeats 1200000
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
namespace Triple
local notation "pd" => MvPolynomial.pderiv
variable[CharP k 2130706433]
open Aster71.Bevel
theorem two_rows(ho:Raw.index H≤6)(h:lineX α^m∣tube α β H)
  (hj:j≤5)(hm:j+5≤ m):
  lineX α^2∣tube α β (iter 0 j (iter 1 6 H)):=by
 obtain⟨B,hB⟩:=rowbase (n:=j+6) ho h (by omega)
 obtain⟨G,hG⟩:=row3 (n:=j+5) ho h (by omega)
 interval_cases j
 · simp only[pair,term,Nat.reduceAdd,Nat.reduceSub,iter_pd 1 0,←iter_next 0,iter_zero,
    show Nat.choose 6 6=1 by decide,show Nat.choose 6 5=6 by decide,
    show Nat.choose 5 6=0 by decide,show Nat.choose 5 5=1 by decide,
    Nat.cast_zero,Nat.cast_ofNat,Nat.cast_one,zero_mul,one_mul] at hB hG ⊢
   apply strip_unit (small_unit (n:=1) Dp Dp)
   refine⟨1*B-6*G,?_⟩
   linear_combination 1*hB-6*hG
 · simp only[pair,term,Nat.reduceAdd,Nat.reduceSub,iter_pd 1 0,←iter_next 0,iter_zero,
    show Nat.choose 7 6=7 by decide,show Nat.choose 7 5=21 by decide,
    show Nat.choose 6 6=1 by decide,show Nat.choose 6 5=6 by decide,
    Nat.cast_zero,Nat.cast_ofNat,Nat.cast_one,zero_mul,one_mul] at hB hG
   apply strip_unit (small_unit (n:=7) Dp Dp)
   refine⟨2*B-7*G,?_⟩
   linear_combination 2*hB-7*hG
 · simp only[pair,term,Nat.reduceAdd,Nat.reduceSub,iter_pd 1 0,←iter_next 0,iter_zero,
    show Nat.choose 8 6=28 by decide,show Nat.choose 8 5=56 by decide,
    show Nat.choose 7 6=7 by decide,show Nat.choose 7 5=21 by decide,
    Nat.cast_zero,Nat.cast_ofNat,Nat.cast_one,zero_mul,one_mul] at hB hG
   apply strip_unit (small_unit (n:=28) Dp Dp)
   refine⟨3*B-8*G,?_⟩
   linear_combination 3*hB-8*hG
 · simp only[pair,term,Nat.reduceAdd,Nat.reduceSub,iter_pd 1 0,←iter_next 0,iter_zero,
    show Nat.choose 9 6=84 by decide,show Nat.choose 9 5=126 by decide,
    show Nat.choose 8 6=28 by decide,show Nat.choose 8 5=56 by decide,
    Nat.cast_zero,Nat.cast_ofNat,Nat.cast_one,zero_mul,one_mul] at hB hG
   apply strip_unit (small_unit (n:=84) Dp Dp)
   refine⟨4*B-9*G,?_⟩
   linear_combination 4*hB-9*hG
 · simp only[pair,term,Nat.reduceAdd,Nat.reduceSub,iter_pd 1 0,←iter_next 0,iter_zero,
    show Nat.choose 10 6=210 by decide,show Nat.choose 10 5=252 by decide,
    show Nat.choose 9 6=84 by decide,show Nat.choose 9 5=126 by decide,
    Nat.cast_zero,Nat.cast_ofNat,Nat.cast_one,zero_mul,one_mul] at hB hG
   apply strip_unit (small_unit (n:=42) Dp Dp)
   refine⟨1*B-2*G,?_⟩
   linear_combination 1*hB-2*hG
 · simp only[pair,term,Nat.reduceAdd,Nat.reduceSub,iter_pd 1 0,←iter_next 0,iter_zero,
    show Nat.choose 11 6=462 by decide,show Nat.choose 11 5=462 by decide,
    show Nat.choose 10 6=210 by decide,show Nat.choose 10 5=252 by decide,
    Nat.cast_zero,Nat.cast_ofNat,Nat.cast_one,zero_mul,one_mul] at hB hG
   apply strip_unit (small_unit (n:=462) Dp Dp)
   refine⟨6*B-11*G,?_⟩
   linear_combination 6*hB-11*hG
theorem six_shape(ho:Raw.index H≤6)(hs:topSlope H≤n+12):
  Raw.index (iter 1 6 H)≤0∧(iter 1 6 H).totalDegree≤n:=by
 have hw (j:ℕ):
   Raw.index (iter 1 j H)≤6-j∧topSlope (iter 1 j H)≤n+12-2*j:=by
  induction j with
  | zero=>simpa only[iter_zero,mul_zero,Nat.sub_zero] using And.intro ho hs
  | succ j ih=>
   rw[iter_more]
   have he:=(weightedTotalDegree_pderiv_le_sub slope 1 (iter 1 j H)).trans
    (Nat.sub_le_sub_right ih.2 _)
   rw[show slope 1=2 by decide] at he
   constructor
   · exact(index_lo 1 ih.1).trans (by simp;omega)
   · exact he.trans (by omega)
 exact⟨(hw 6).1,(slope_range _).1.trans ((hw 6).2.trans (by omega))⟩
theorem six_coord(ho:Raw.index H≤6)(hs:topSlope H≤n+12)(hn:n≤5)
  (h:lineX α^m∣tube α β H)(hm:n+5≤m):lineX α^2∣iter 1 6 H:=by
 obtain⟨hi,hd⟩:=six_shape ho hs
 exact lift_dvd (β:=β) hi hd (by omega)
  (fun j hj=>two_rows ho h (by omega) (by omega))
end Triple
end Aster71.Contact
end
end TripleCap
section TripleGran
set_option autoImplicit false
set_option maxHeartbeats 800000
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
namespace Triple
local notation "pd" => MvPolynomial.pderiv
variable[CharP k 2130706433]
open Aster71.Bevel
theorem iter_coeff_div(i:Coord)(hh:y i+n<2130706433)
  (h:localX α^m∣(iter i n H).coeff y):
  localX α^m∣H.coeff (y+Finsupp.single i n):=by
 induction n generalizing H with
 | zero=>simpa only[iter_zero,Finsupp.single_zero,add_zero] using h
 | succ n ih=>
  rw[iter_next] at h
  have he:=ih (by omega) h
  rw[coeff_pderiv,Finsupp.add_apply,Finsupp.single_eq_same,add_assoc,
   ←Finsupp.single_add] at he
  have hu:IsUnit (((y i+n:ℕ):Polynomial k)+1):=by
   have hv:((y i+n+1:ℕ):k)≠0:=(CharP.cast_eq_zero_iff k 2130706433 _).not.mpr
    (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
   simpa only[map_natCast,Nat.cast_add_one,map_add,map_one] using
    (isUnit_iff_ne_zero.mpr hv).map Polynomial.C
  obtain⟨a,ha⟩:=hu.exists_right_inv
  have ht:=dvd_mul_of_dvd_left he a
  rwa[mul_assoc,ha,mul_one] at ht
theorem six_coeff(ho:Raw.index H≤6)(hs:topSlope H≤n+12)(hn:n≤5)
  (h:lineX α^m∣tube α β H)(hm:n+5≤m)(hx:x 1=6):
  localX α^2∣H.coeff x:=by
 have he:=six_coord ho hs hn h hm
 have hx':Finsupp.single (1:Coord) 6≤x:=Finsupp.single_le_iff.mpr hx.ge
 let y:=x-Finsupp.single 1 6
 have hy:y+Finsupp.single 1 6=x:=tsub_add_cancel_of_le hx'
 have h₆:y 1+6<2130706433:=by
  have hv:=congrArg (fun z:Shape=>z 1) hy
  simp only[Finsupp.add_apply,Finsupp.single_eq_same] at hv
  omega
 exact hy ▸ iter_coeff_div 1 h₆ (line_coeff.mp he y)
end Triple
end Aster71.Contact
end
end TripleGran
section TripleFour
set_option autoImplicit false
set_option maxHeartbeats 600000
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
namespace Triple
local notation "pd" => MvPolynomial.pderiv
variable{ι:Type}{pin msg:ι→k}{μ:ι→ℕ}
variable[Fintype ι][CharP k 2130706433]
open Aster71.Bevel
theorem slope_four(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hp:∀i,Precision (pin i) (msg i) H (μ i))
  (hb:H.totalDegree=b)(hu:Raw.index H=6)(hs:b+4≤topSlope H)
  (hl:8≤b)(hr:b≤13)(hm:b≤m+3)(d:ℕ)(hd:d≤262144):
  262144+d*(b-1)≤(∑i,(m-μ i))+altitude d H:=by
 have hn:H≠0:=by intro h;rw[h,totalDegree_zero] at hb;omega
 obtain⟨x,hx,he⟩:=H.support.exists_mem_eq_sup (support_nonempty.mpr hn)
  (fun y=>Finsupp.weight slope y)
 have ht:Finsupp.weight slope x=topSlope H:=he.symm
 have ha:x.degree≤b:=(le_totalDegree hx).trans hb.le
 have hw:ord x≤Raw.index H:=Finset.le_sup (f:=fun x:Shape=>ord x) hx
 have hz:=ht
 rw[slope_eq,deg_eq] at hz
 have he':=deg_eq x
 rw[ord_eq] at hw
 by_cases hdeg:b-1≤x.degree
 · exact(Nat.add_le_add_left (Nat.mul_le_mul_left d hdeg) _).trans
    (crest_bound hi hc hp hx ht (by omega:x 0< m) _)
 have hx₁:x 1=6:=by omega
 have ht':topSlope H≤(b-8)+12:=by omega
 let v:=fun i=>if m≤μ i then 2 else if m-1≤μ i then 1 else (0:ℕ)
 have hv:2*262144≤(∑i,(m-μ i)) + ∑i,v i:=by
  have he:2*262144= ∑_i:ι,(2:ℕ):=by simp[hc]
  rw[←sum_add_distrib,he]
  exact sum_le_sum (fun i _=>by unfold v;split_ifs<;>omega)
 have hh:=roots_bound (J:=univ) (μ:=v) hi (mem_support_iff.mp hx) (fun i _=>by
  unfold v
  split
  · exact six_coeff hu.le ht' (by omega) (hp i).divides (by omega) hx₁
  split
  · rw[pow_one];exact peak_zero (hp i).divides hx ht (by omega)
  rw[pow_zero];exact one_dvd _)
 have hh':=Raw.ceiling d H x hx
 rw[show b-1=x.degree+1 by omega,mul_add,mul_one]
 omega
end Triple
end Aster71.Contact
end
end TripleFour
end
section
set_option Elab.async false
set_option linter.all false
-- SlopeJet
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
section SlopeJet
set_option autoImplicit false
set_option maxHeartbeats 2100000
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
def triad(α β:k)(H:Form k)(n:ℕ):ℕ→Form k
 | 0=>term α β H n 0
 | 1=>term α β H n 1+lineX α*term α β H n 0
 | r+2=>term α β H n (r+2)+lineX α*term α β H n (r+1)+lineX α^2*term α β H n r
theorem triad_step:
  triad α β (pd 0 H) n (r+1)+triad α β (pd 1 H) n r =
   triad α β H (n+1) (r+1):=by
 cases r with
 | zero=>rw[triad,triad,triad,←term_step,term_base];ring
 | succ r=>
  cases r with
  | zero=>rw[triad,triad,triad,←term_step,←term_step,term_base];ring
  | succ r=>
   rw[triad,triad,triad,←term_step,←term_step,←term_step]
   ring
theorem thrice(n r:ℕ)(H:Form k)(ho:Raw.index H≤r):
  ∃B:Form k,lineX α^r*iter 0 n (tube α β H) =
   lineX α^n*(triad α β H n r+lineX α^3*B):=by
 induction n generalizing r H with
 | zero=>
  cases r with
  | zero=>exact⟨0,by simp[triad,term]⟩
  | succ r=>
   cases r with
   | zero=>exact⟨0,by simp[triad,term]⟩
   | succ r=>
    cases r with
    | zero=>exact⟨0,by simp[triad,term]⟩
    | succ r=>
     refine⟨lineX α^r*tube α β H,?_⟩
     simp[triad,term,Nat.choose_eq_zero_of_lt,pow_succ]
     ring
 | succ n ih=>
  have h0:Raw.index (pd 0 H)≤r:=index_lo 0 ho
  rw[iter_jet]
  cases r with
  | zero=>
   have h1:pd 1 H=0:=gone (show Raw.index H<(1:Coord).val by exact lt_of_le_of_lt ho (by decide))
   obtain⟨B,hB⟩:=ih 0 _ h0
   refine⟨B,?_⟩
   simp only[h1,map_zero,iter_null,pow_zero,one_mul,add_zero,triad,term_base] at hB ⊢
   rw[hB,pow_succ' (lineX α) n,mul_assoc]
  | succ r=>
   have h1:Raw.index (pd 1 H)≤r:=(index_lo 1 ho).trans (by simp)
   obtain⟨B,hB⟩:=ih (r+1) _ h0
   obtain⟨C',hC⟩:=ih r _ h1
   refine⟨B+C',?_⟩
   rw[mul_add,show lineX α^(r+1)*(lineX α*iter 0 n (tube α β (pd 0 H))) =
    lineX α*(lineX α^(r+1)*iter 0 n (tube α β (pd 0 H))) by ring,
    hB,pow_succ' (lineX α) r,mul_assoc,hC,←triad_step,pow_succ' (lineX α) n]
   ring
theorem wide_clean(h:lineX α^(n+3)∣F)
  (e:F=lineX α^n*(G+lineX α^3*H)):lineX α^3∣G:=by
 rw[e,pow_add,mul_dvd_mul_iff_left (pow_ne_zero _ (lineX_ne _))] at h
 exact(dvd_add_left (dvd_mul_right _ _)).mp h
theorem widebase(ho:Raw.index H≤6)(h:lineX α^m∣tube α β H)
  (hM:n+0+3≤6+m):lineX α^3 ∣
   1*triad α β (H) n 6:=by
 have hd:lineX α^(n+0+3)∣lineX α^6*iter 0 n (tube α β H):=by
  apply dvd_trans (pow_dvd_pow _ hM)
  rw[pow_add]
  exact mul_dvd_mul (dvd_refl _) (iter_clean _ _ h)
 obtain⟨b,e⟩:=thrice (α:=α) (β:=β) n 6 (H) ho
 apply wide_clean (H:=1*b) hd
 linear_combination 1*lineX α^0*e
theorem wide3(ho:Raw.index H≤6)(h:lineX α^m∣tube α β H)
  (hM:n+1+3≤3+m):lineX α^3 ∣
   1*triad α β (pd 0 (H)) n 6:=by
 have hd:lineX α^(n+1+3)∣lineX α^3*iter 0 n (pd 3 (tube α β H)):=by
  apply dvd_trans (pow_dvd_pow _ hM)
  rw[pow_add]
  exact mul_dvd_mul (dvd_refl _) (iter_clean _ _ (partial_local 3 h))
 obtain⟨b0,e0⟩:=thrice (α:=α) (β:=β) n 6 (pd 0 (H)) ((index_lo 0 ho).trans (by decide:6-(0:Coord).val≤6))
 apply wide_clean (H:=1*b0) hd
 simp only[jet1,jet2,jet3,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,
  zero_mul,zero_add,add_zero,mul_zero,iter_mtwo,iter_power,iter_scalar,iter_plus,iter_minus,
  naP7,naS9,naT0,zero3 2 2 3 ho (by decide),map_zero,iter_null]
 rw[pow_add (lineX α) n 1]
 linear_combination 1*lineX α^1*e0
end Triple
end Aster71.Contact
end
end SlopeJet
section SlopeRows
set_option autoImplicit false
set_option maxHeartbeats 2100000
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
theorem five_double(ho:Raw.index H≤6)(h:lineX α^m∣tube α β H)
  (hm:9≤ m)(hz:iter 0 3 (iter 1 6 H)=0):
  lineX α^2∣tube α β (iter 0 4 (iter 1 5 H)):=by
 obtain⟨B,hB⟩:=widebase (n:=9) ho h (by omega)
 obtain⟨G,hG⟩:=wide3 (n:=8) ho h (by omega)
 simp only[triad,term,Nat.reduceAdd,Nat.reduceSub,iter_pd 1 0,←iter_next 0,
  show Nat.choose 9 6=84 by decide,
  show Nat.choose 9 5=126 by decide,
  show Nat.choose 9 4=126 by decide,
  show Nat.choose 8 6=28 by decide,
  show Nat.choose 8 5=56 by decide,
  show Nat.choose 8 4=70 by decide,
  Nat.cast_ofNat,one_mul,hz,map_zero,mul_zero,zero_add] at hB hG
 apply strip_unit (small_unit (n:=126) (by decide) (by decide))
 refine⟨5*B-9*G,?_⟩
 apply mul_left_cancel₀ (lineX_ne α)
 linear_combination 5*hB-9*hG
end Triple
end Aster71.Contact
end
end SlopeRows
-- SlopeShape
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2100000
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
theorem iter_source(i:Coord)(hn:iter i n F≠0):F≠0:=by
 induction n with
 | zero=>exact hn
 | succ n ih=>
  apply ih
  intro he
  rw[iter_more,he,map_zero] at hn
  exact hn rfl
theorem iter_cost(i:Coord)(hn:iter i n F≠0)(d:ℕ):
  altitude d (iter i n F)+n*d≤altitude d F:=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[iter_more] at hn ⊢
  have h:=ih (fun he=>hn (by rw[he,map_zero]))
  rw[Nat.succ_mul]
  have:=partial_height i hn d
  omega
theorem linear_shape(hs:topSlope F≤1):Raw.index F≤0∧F.totalDegree≤1:=by
 refine⟨?_,(slope_range F).1.trans hs⟩
 apply Finset.sup_le
 intro x hx
 have h:Finsupp.weight Bevel.slope x≤1:=(Finset.le_sup (f:=Finsupp.weight Bevel.slope) hx).trans hs
 change ord x≤0
 rw[ord_eq]
 rw[slope_eq,deg_eq] at h
 omega
theorem nonzero_after(i:Coord)(hh:y i+n<2130706433)
  (h:H.coeff (y+Finsupp.single i n)≠0):
  (iter i n H).coeff y≠0:=by
 induction n generalizing H with
 | zero=>simpa only[iter_zero,Finsupp.single_zero,add_zero] using h
 | succ n ih=>
  rw[iter_next]
  apply ih (by omega)
  rw[coeff_pderiv,Finsupp.add_apply,Finsupp.single_eq_same,add_assoc,←Finsupp.single_add]
  apply mul_ne_zero h
  have hv:((y i+n+1:ℕ):k)≠0:=(CharP.cast_eq_zero_iff k 2130706433 _).not.mpr
   (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  simpa only[map_natCast,Nat.cast_add_one,map_add,map_one,Polynomial.C_ne_zero] using
   (Polynomial.C_ne_zero.mpr hv)
end Triple
end Aster71.Contact
end
end
section
set_option Elab.async false
set_option linter.all false
section SlopeRows
set_option autoImplicit false
set_option maxHeartbeats 2100000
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
namespace LineEight
theorem to_flat_dvd{α β:k}(hs:topSlope F≤0)
  (h:lineX α^m∣tube α β F):lineX α^m∣F:=by
 have hi:=(linear_shape (show topSlope F≤1 by omega)).1
 have hd:=(slope_range F).1.trans hs
 refine lift_dvd (β:=β) hi hd (by decide) ?_
 intro j hj
 rw[show j=0 by omega,iter_zero]
 exact h
def cut(x:Shape)(H:Form k):=
 iter 0 (x 0) (iter 1 (x 1) (iter 2 (x 2) (iter 3 (x 3) H)))
theorem cut_cost(hn:cut x H≠0)(d:ℕ):
  altitude d (cut x H)+x.degree*d≤altitude d H:=by
 unfold cut at *
 have h₁:=iter_source 0 hn
 have h₂:=iter_source 1 h₁
 have h₃:=iter_source 2 h₂
 have v₀:=iter_cost 0 hn d
 have v₁:=iter_cost 1 h₁ d
 have v₂:=iter_cost 2 h₂ d
 have v₃:=iter_cost 3 h₃ d
 simp only[deg_eq,add_mul]
 omega
theorem step_mem(i:Coord)(n:ℕ)(h:x∈(iter i n H).support):
  x+Finsupp.single i n∈H.support:=by
 induction n generalizing H with
 | zero=>simpa using h
 | succ n ih=>
  rw[iter_next] at h
  have hh:=mem_support_iff.mp (ih h)
  rw[coeff_pderiv,add_assoc,←Finsupp.single_add] at hh
  exact mem_support_iff.mpr (left_ne_zero_of_mul hh)
theorem cut_flat(hu:ord x=6)(hm:∀y∈H.support,ord y=6→y.degree≤x.degree)
  (hi:Raw.index H=6):topSlope (cut x H)≤0:=by
 apply Finset.sup_le
 intro y hy
 unfold cut at hy
 have h:=step_mem 3 _ (step_mem 2 _ (step_mem 1 _ (step_mem 0 _ hy)))
 rw[show y+Finsupp.single 0 (x 0)+Finsupp.single 1 (x 1)+Finsupp.single 2 (x 2)
   + Finsupp.single 3 (x 3)=y+x by ext i;fin_cases i<;>simp] at h
 have hl:ord (y+x)≤6:=(Finset.le_sup (f:=fun z:Shape=>ord z) h).trans hi.le
 have he:ord (y+x)=6:=by
  rw[ord_eq] at hu hl ⊢
  simp only[Finsupp.add_apply] at hl ⊢
  omega
 have hd:=hm _ h he
 rw[map_add Finsupp.degree,deg_eq] at hd
 rw[slope_eq,deg_eq]
 omega
theorem cut_ne(hx:x∈H.support)(hd:x.degree≤16):cut x H≠0:=by
 have hu:x=(0:Shape)+Finsupp.single 0 (x 0)+Finsupp.single 1 (x 1) +
   Finsupp.single 2 (x 2)+Finsupp.single 3 (x 3):=by ext i;fin_cases i<;>simp
 have hn:=mem_support_iff.mp hx
 rw[hu] at hn
 rw[deg_eq] at hd
 have he:=nonzero_after 0 (by simp;omega) (nonzero_after 1 (by simp;omega)
  (nonzero_after 2 (by simp;omega) (nonzero_after 3 (by simp;omega) hn)))
 intro h
 unfold cut at h
 rw[h] at he
 exact he rfl
theorem two_zero(ht:Clipped.endWeight H≤1):pd 3 (pd 3 H)=0:=by
 by_contra hz
 obtain⟨x,hx⟩:=support_nonempty.mpr hz
 have h:=step_mem 3 2 (H:=H) (x:=x) hx
 have hl:=(Finset.le_sup (f:=Finsupp.weight Clipped.tag) h).trans ht
 rw[Clipped.tag_eq,Finsupp.add_apply,Finsupp.single_eq_same] at hl
 omega
variable{ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ}
theorem budget(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hp:∀i,Precision (pin i) (msg i) H (μ i))
  (hu:Raw.index H=6)(ht:Clipped.endWeight H≤1)(hb:H.totalDegree≤16)
  (hd:131071≤d)
  (drop:∀(x:Shape),ord x=6→x 3≤1→x.degree≤10 →
   ∀i,lineX (pin i)^(min (μ i) 8-(8-(12-x.degree)/2))∣tube (pin i) (msg i) (cut x H)):
  1441781≤(∑i,(8-μ i))+altitude d H:=by
 have hn:H≠0:=by intro hz;rw[hz] at hu;simp[Raw.index,weightedTotalDegree] at hu
 obtain⟨x,hx,he⟩:=H.support.exists_mem_eq_sup (support_nonempty.mpr hn) (fun y=>ord y)
 have hs:(H.support.filter fun x=>ord x=6).Nonempty:=
  ⟨x,mem_filter.mpr ⟨hx,he.symm.trans hu⟩⟩
 obtain⟨v,hv,hmax⟩:=exists_max_image _ (fun x=>x.degree) hs
 obtain⟨hv,hq⟩:=mem_filter.mp hv
 have hn:=cut_ne hv ((le_totalDegree hv).trans hb)
 have hcost:=cut_cost hn d
 have hs:=cut_flat hq (fun y hy hy'=>hmax y (mem_filter.mpr ⟨hy,hy'⟩)) hu
 have hh:=Nat.mul_le_mul_left v.degree hd
 by_cases hl:11≤v.degree
 · omega
 have ht':v 3≤1:=by
  rw[←Clipped.tag_eq]
  exact(Finset.le_sup (f:=Finsupp.weight Clipped.tag) hv).trans ht
 obtain⟨y,hy⟩:=support_nonempty.mpr hn
 let R:=(12-v.degree)/2
 let val:=fun i=>min (μ i) 8-(8-R)
 have hr:=roots_bound (J:=univ) (μ:=val) hi (mem_support_iff.mp hy) (fun i _=>
  line_coeff.mp (to_flat_dvd hs (drop v hq ht' (by omega) i)) y)
 have hv:R*262144≤(∑i,(8-μ i)) + ∑i,val i:=by
  have he:R*262144= ∑_i:ι,R:=by simp[hc,Nat.mul_comm]
  rw[←sum_add_distrib,he]
  exact sum_le_sum (fun i _=>by unfold val R;omega)
 have he:=Raw.ceiling d _ y hy
 unfold R at hv
 omega
end LineEight
end Triple
end Aster71.Contact
end
end SlopeRows
end
section
set_option Elab.async false
set_option linter.all false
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
local notation "pd" => MvPolynomial.pderiv
variable[CharP k 2130706433]
open Aster71.Bevel
namespace LowRows
set_option Elab.async false
variable(α β:k)
local notation "T" => tube α β
local notation "z" => lineX α
local notation "D2" x:max => pd 2 x
local notation "D3" x:max => pd 3 x
local notation "D12" x:max => pd 1 (D2 x)
local notation "D13" x:max => pd 1 (D3 x)
local notation "D22" x:max => pd 2 (D2 x)
local notation "D23" x:max => pd 2 (D3 x)
local notation "D112" x:max => pd 1 (D12 x)
local notation "D113" x:max => pd 1 (D13 x)
local notation "D122" x:max => pd 1 (D22 x)
local notation "D123" x:max => pd 1 (D23 x)
local notation "D222" x:max => pd 2 (D22 x)
local notation "D0123" x:max => pd 0 (D123 x)
local notation "D0222" x:max => pd 0 (D222 x)
local notation "D1112" x:max => pd 1 (D112 x)
local notation "D1113" x:max => pd 1 (D113 x)
local notation "D1122" x:max => pd 1 (D122 x)
local notation "D00123" x:max => pd 0 (D0123 x)
local notation "D00222" x:max => pd 0 (D0222 x)
local notation "D01113" x:max => pd 0 (D1113 x)
local notation "D01122" x:max => pd 0 (D1122 x)
local notation "D11112" x:max => pd 1 (D1112 x)
theorem np9n(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 10-4)∣T (D222 H):=
 LineEight.sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 10 4 8 ⟨0,0,3,0⟩
  [6553696,12722240,14696480] (by decide+kernel)
theorem np9m(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 10-4)∣T (D123 H):=
 LineEight.sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 10 4 24 ⟨0,1,1,1⟩
  [10748961,8593441,8528897,10567681,8463392,10502176,6301696] (by decide+kernel)
theorem np9l(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 10-5)∣T (D11112 H):=
 LineEight.sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 10 5 10 ⟨0,4,1,0⟩
  [23396388,21176324,42205251,44056579,44236898,125961282,128000066,253823010,251667490,41946114,21102721,6357152] (by decide+kernel)
theorem nes1(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 10-5)∣T (D01122 H):=
 LineEight.sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 10 5 24 ⟨1,2,2,0⟩
  [25428035,52568099,25182211,35848290,52560962,100737090,100730914,102769698,18877442,12714113,18882657] (by decide+kernel)
theorem ner9(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 10-5)∣T (D00222 H):=
 LineEight.sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 10 5 8 ⟨2,0,3,0⟩
  [6488162,12715074,14747682,4197378] (by decide+kernel)
theorem nes0(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 10-5)∣T (D01113 H):=
 LineEight.sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 10 5 120 ⟨1,3,0,1⟩
  [21234692,23273476,128188483,251797539,127942659,251854946,251790402,631316546,757139490,754983970,125832194,190972033,167838817,83894369,50397344,65012864] (by decide+kernel)
theorem ner8(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 10-5)∣T (D00123 H):=
 LineEight.sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 10 5 240 ⟨2,1,1,1⟩
  [23331844,21176324,44302403,84025379,83960835,127942659,84082786,84018242,211886146,337709090,335553570,41946114,65142913,83952737,16842912,23069824] (by decide+kernel)
end LowRows
end Triple
end Aster71.Contact
end
end SlopeRows
end
