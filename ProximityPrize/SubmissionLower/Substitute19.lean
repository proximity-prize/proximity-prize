import ProximityPrize.SubmissionLower.WideRows
import ProximityPrize.SubmissionLower.Common19
import ProximityPrize.SubmissionLower.RadialTaylor19
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 8000000
set_option maxRecDepth 50000
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
section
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
namespace aaa.SixCards
structure Key where
 a : ℕ
 b : ℕ
 c : ℕ
 d : ℕ
structure cfp where
 k : Key
 exp : ℕ
 val : ℤ
abbrev Tape := List cfp
local infixl:65 " +ₙ " => Nat.add
local infixl:70 " *ₙ " => Nat.mul
def Key.auP (x y : Key) :=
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
def insert (x : cfp) : Tape → Tape
 | []=>[x]
 | y::ys=>bif Nat.beq x.exp y.exp && x.k.auP y.k then
      {x with val:=Int.add x.val y.val}::ys
   else y::insert x ys
def push (x : cfp) : Tape → Tape
 | []=>[x]
 | y::ys=>bif Nat.beq x.exp y.exp && x.k.auP y.k then
      {x with val:=Int.add x.val y.val}::ys
   else x::y::ys
def pair (i : Fin 4) (x : cfp) (xs:Tape) :=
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
def expose (x:cfp) :=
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
end aaa.SixCards

namespace aaa.SixCards
noncomputable section

structure Frame (R:Type) [CommRing R] where
 z : R
 T : R →+* R
 p : Fin 4 → R →+ R
 wt : R→ℕ
 agx : ∀ (i:Fin 4) F, p i F ≠ 0 → wt (p i F) + i.val ≤ wt F
 flip : ∀ i j F, p i (p j F) = p j (p i F)
 keep : ∀ i (n:ℕ) (v:ℤ) F, p i (v*z^n*F) = v*z^n*p i F
 dvd : ∀ i (n:ℕ) F, z^n ∣ F → z^n ∣ p i F
 f40 : ∀ F, p 0 (T F) = z^1*T (p 0 F) + T (p 1 F)
 f41 : ∀ F, p 1 (T F) = z^2*T (p 0 F) + (-2)*T (p 2 F)
 f42 : ∀ F, p 2 (T F) = z^3*T (p 0 F) + 6*T (p 3 F)
 f43 : ∀ F, p 3 (T F) = z^4*T (p 0 F)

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
   have h' := f.agx i _ h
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

theorem nyX {x y:Key} (h:x.under y=true) (hx:f.act x H=0) : f.act y H=0:=by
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
end aaa.SixCards

namespace aaa.SixCards
noncomputable section

theorem Key.same_eq {x y:Key} (h:x.auP y=true):x=y:=by
 cases x; cases y
 simp only [Key.auP,Bool.and_eq_true,Nat.beq_eq] at h
 rcases h with ⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩
 rfl

namespace Frame
variable {R:Type} [CommRing R] (f:Frame R) (H:R)

def atom (x:cfp):R := x.val*f.z^x.exp*f.T (f.act x.k H)

def bjA : Tape→R
 | []=>0
 | y::ys=> f.atom H y + bjA ys

theorem addOne (x:cfp) (ys:Tape) :
 f.bjA H (insert x ys)=f.atom H x+f.bjA H ys:=by
 induction ys with
 | nil=>rfl
 | cons y ys ih=>
   rw[insert]
   by_cases h:(Nat.beq x.exp y.exp && x.k.auP y.k)=true
   · rw[h]
     rcases Bool.and_eq_true _ _ |>.mp h with ⟨ha,hb⟩
     have ha':= Nat.beq_eq.mp ha
     have hb':= Key.same_eq hb
     simp only [cond_true,bjA,atom,ha',hb',show Int.add x.val y.val = x.val + y.val from rfl,Int.cast_add]
     ring
   · rw[Bool.eq_false_iff.mpr h]
     change f.atom H y+f.bjA H (insert x ys)=_
     rw[ih,bjA,add_left_comm]

theorem addPush (x:cfp) (ys:Tape) :
 f.bjA H (push x ys)=f.atom H x+f.bjA H ys:=by
 cases ys with
 | nil=>rfl
 | cons y ys=>
   rw[push]
   by_cases h:(Nat.beq x.exp y.exp && x.k.auP y.k)=true
   · rw[h]
     rcases Bool.and_eq_true _ _ |>.mp h with ⟨ha,hb⟩
     have ha':= Nat.beq_eq.mp ha
     have hb':= Key.same_eq hb
     simp only [cond_true,bjA,atom,ha',hb',show Int.add x.val y.val = x.val + y.val from rfl,Int.cast_add]
     ring
   · rw[Bool.eq_false_iff.mpr h]
     rfl

theorem addPair (i:Fin 4) (x:cfp) (ys:Tape):
 f.bjA H (pair i x ys)=f.p i (f.atom H x)+f.bjA H ys:=by
 unfold atom
 rw[f.keep]
 fin_cases i
 · change f.bjA H (push ⟨x.k.next 1,x.exp,x.val⟩
     (push ⟨x.k.next 0,x.exp+1,x.val⟩ ys))=x.val*f.z^x.exp*f.p 0 (f.T (f.act x.k H))+f.bjA H ys
   rw[f.addPush,f.addPush,f.f40]
   simp only[atom,act_next,pow_add]
   ring
 · change f.bjA H (push ⟨x.k.next 2,x.exp,(-2)*x.val⟩
     (push ⟨x.k.next 0,x.exp+2,x.val⟩ ys))=x.val*f.z^x.exp*f.p 1 (f.T (f.act x.k H))+f.bjA H ys
   rw[f.addPush,f.addPush,f.f41]
   simp only[atom,act_next,pow_add,Int.cast_mul,Int.cast_neg,Int.cast_ofNat]
   ring
 · change f.bjA H (push ⟨x.k.next 3,x.exp,6*x.val⟩
     (push ⟨x.k.next 0,x.exp+3,x.val⟩ ys))=x.val*f.z^x.exp*f.p 2 (f.T (f.act x.k H))+f.bjA H ys
   rw[f.addPush,f.addPush,f.f42]
   simp only[atom,act_next,pow_add,Int.cast_mul,Int.cast_ofNat]
   ring
 · change f.bjA H (push ⟨x.k.next 0,x.exp+4,x.val⟩ ys)=x.val*f.z^x.exp*f.p 3 (f.T (f.act x.k H))+f.bjA H ys
   rw[f.addPush,f.f43]
   simp only[atom,act_next,pow_add]
   ring

theorem nextRow (i:Fin 4) (xs:Tape) :
 f.bjA H (one i xs)=f.p i (f.bjA H xs):=by
 induction xs with
 | nil=>exact (map_zero (f.p i)).symm
 | cons x xs ih=>rw[one,addPair,ih,bjA,map_add]

theorem manyRows (i:Fin 4) (u:ℕ) (xs:Tape) :
 f.bjA H (many i u xs)=f.rep i u (f.bjA H xs):=by
 induction u with
 | zero=>rfl
 | succ u ih=>rw[many,nextRow,ih,rep]

theorem mtf {m:ℕ} (x:cfp) (h:f.z^m ∣ f.T H) :
 f.z^m ∣ f.bjA H (expose x):=by
 unfold expose
 rw[f.manyRows,f.manyRows,f.manyRows,f.manyRows]
 apply f.rep_dvd; apply f.rep_dvd; apply f.rep_dvd; apply f.rep_dvd
 rw[bjA,bjA,add_zero]
 exact dvd_mul_of_dvd_right h _

end Frame
end
end aaa.SixCards

namespace aaa.SixCards
noncomputable section
namespace Frame
variable {R:Type} [CommRing R] (f:Frame R) {H:R} {m l n:ℕ} {ks:List Key}

def kills (H:R) : List Key → Prop
 | []=>True
 | k::xs=>f.act k H=0 ∧ kills H xs

theorem gx6 (hc:f.kills H ks) (y:Key) (h:ks.any (fun q=>q.under y)=true):
    f.act y H=0:=by
 induction ks with
 | nil=>contradiction
 | cons x ks ih=>
   rw[kills] at hc
   rw[List.any_cons,Bool.or_eq_true] at h
   exact h.elim (fun hl=>f.nyX hl hc.1) (ih hc.2)

theorem discarded (hl:l≤m) (hw:f.wt H ≤ n) (hc:f.kills H ks)
    (x:cfp) (h:Nat.ble m x.exp || Nat.ble (Nat.add n 1) x.k.mass ||
      ks.any (fun q=>q.under x.k) = true) :
    f.z^l ∣ f.atom H x:=by
 simp only [Bool.or_eq_true,Nat.ble_eq] at h
 rcases h with (h|h)|h
 · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow f.z (hl.trans h)) _) _
 · rw[atom,f.too_high hw x.k h,map_zero,mul_zero]
   exact dvd_zero _
 · rw[atom,f.gx6 hc x.k h,map_zero,mul_zero]
   exact dvd_zero _

theorem carry_dvd (hl:l≤m) (hw:f.wt H ≤ n) (hc:f.kills H ks) (xs ys:Tape):
 f.z^l ∣ f.bjA H ys+f.bjA H xs-f.bjA H (carry m n ks xs ys):=by
 induction ys with
 | nil=>simp [bjA,carry]
 | cons y ys ih=>
   rw[carry,bjA]
   by_cases h:(Nat.ble m y.exp || Nat.ble (Nat.add n 1) y.k.mass ||
       ks.any (fun q=>q.under y.k)) = true
   · rw[h,cond_true,add_assoc,add_sub_assoc]
     exact dvd_add (f.discarded hl hw hc y h) ih
   · rw[Bool.eq_false_iff.mpr h,cond_false,f.addOne,add_assoc,add_sub_add_left_eq_sub]
     exact ih

theorem check_dvd (hl:l≤m) (hw:f.wt H ≤ n) (hc:f.kills H ks)
 (h:f.z^l ∣ f.T H) (xs ys:Tape)
 (he:f.z^l ∣ f.bjA H (expand m n ks xs ys)) : f.z^l ∣ f.bjA H ys:=by
 induction xs with
 | nil=>exact he
 | cons x xs ih=>
   rw[expand] at he
   have hm:=dvd_add (f.carry_dvd hl hw hc (expand m n ks xs ys) (expose x)) he
   rw[sub_add_cancel] at hm
   exact ih ((dvd_add_right (f.mtf H x h)).mp hm)

theorem all_zero (xs:Tape) (hh:xs.all (fun x=>decide (x.val=0))=true) :
 f.bjA H xs=0:=by
 induction xs with
 | nil=>rfl
 | cons x xs ih=>
   rw[List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at hh
   rw[bjA,ih hh.2,atom,hh.1]
   simp

theorem verify (hl:l≤m) (hw:f.wt H ≤ n) (hc:f.kills H ks)
 (h:f.z^l ∣ f.T H) (xs ys:Tape) (he:test m n ks xs ys=true) : f.z^l ∣ f.bjA H ys:=by
 apply f.check_dvd hl hw hc h xs ys
 rw[f.all_zero _ he]
 exact dvd_zero _

end Frame
end
end aaa.SixCards

noncomputable section
namespace aaa.adI.Triple.fZ2
open MvPolynomial
variable {k:Type} [Field k]
def sixArray (α β:k):aaa.SixCards.Frame (ahI k) where
 z:=aGg α
 T:=(aHn α β).toRingHom
 p:=fun i=> (pderiv (R:=Polynomial k) i).toLinearMap.toAddMonoidHom
 wt:=Raw.index
 agx:=by
   intro i F hn
   change pderiv i F ≠ 0 at hn
   have hl:i.val ≤ weightedTotalDegree Fin.val F := le_of_not_gt (fun h=>hn (gone h))
   change weightedTotalDegree Fin.val (pderiv i F)+i.val ≤ weightedTotalDegree Fin.val F
   exact (Nat.add_le_add_right (weightedTotalDegree_pderiv_le_sub Fin.val i F) i.val).trans_eq
     (Nat.sub_add_cancel hl)
 flip:=pderiv_comm
 keep:=by
   intro i n v F
   change pderiv i ((v:ahI k)*aGg α^n*F)=(v:ahI k)*aGg α^n*pderiv i F
   rw[aGg,←map_pow,←map_intCast (MvPolynomial.C (σ:=Fin 4) (R:=Polynomial k)),
      ←map_mul,pderiv_C_mul]
 dvd:=fun i _ _ h=>aJE i h
 f40:=f40
 f41:=f41
 f42:=f42
 f43:=f43

end aaa.adI.Triple.fZ2
end

end

noncomputable section
namespace aaa.adI.Triple.fZ2
open MvPolynomial aaa.SixCards
variable {k:Type} [Field k] {H:ahI k} {m:ℕ}

-- A mixed partial, in the same order as the four iterated pderiv operators.
def sixTouch (g:Key) (H:ahI k):ahI k :=
 iter 0 g.a (iter 1 g.b (iter 2 g.c (iter 3 g.d H)))

def sixInactive (H:ahI k) : List Key→Prop
 | []=> True
 | k::ks=>sixTouch k H=0 ∧ sixInactive H ks

private theorem sixPower_eq (α β:k) (i:Fin 4) (n:ℕ) (F:ahI k) :
  (sixArray α β).rep i n F=iter i n F:=by
 induction n with
 | zero=>rfl
 | succ n ih=>rw[Frame.rep,ih,nzd];rfl

private theorem sixTouch_eq (α β:k) (g:Key) (F:ahI k):
 (sixArray α β).act g F=sixTouch g F:=by
 simp only [Frame.act,sixTouch,sixPower_eq]

private theorem sixInactive_eq (α β:k) (gs:List Key) (h:sixInactive H gs):
 (sixArray α β).kills H gs:=by
 induction gs with
 | nil=>exact True.intro
 | cons g gs ih=>rw[Frame.kills,sixTouch_eq];exact ⟨h.1,ih h.2⟩

-- Low to high: the four multiplicities (5,5,3,3 bits), exponent (5), sign (1),
-- and absolute value. No bounds on this encoding enter the proof.
def sixItemof (w:ℕ) : cfp :=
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
 (h:aGg α^m ∣ aHn α β H) (ks:List Key) (hc:sixInactive H ks)
 (n e u:ℕ) (q:Key) (xs:List ℕ) (hp:sixGridok ks n e u q xs=true):
 aGg α^(min m n-e) ∣ aHn α β (sixTouch q H):=by
 rw[sixGridok,Bool.and_eq_true,decide_eq_true_eq] at hp
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m n)) h
 apply aHI (m:=min m n) (w:=e)
 apply f46 (f45 hp.1.1 hp.1.2)
 have hv:=(sixArray α β).verify (H:=H) (min_le_right m n) hi
   (sixInactive_eq α β ks hc) h₀ (xs.map sixItemof) [⟨q,e,-(u:ℤ)⟩] hp.2
 rw[Frame.bjA,Frame.bjA,add_zero,Frame.atom,sixTouch_eq,Int.cast_neg,
   Int.cast_natCast] at hv
 exact sixSwitchsign hv

end aaa.adI.Triple.fZ2
end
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
namespace aaa.adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : ahI k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

namespace Triple
local notation "pd" => MvPolynomial.pderiv

variable [CharP k 2130706433]
open aaa.adH
namespace fZ2
set_option Elab.async false
variable (α β : k)
local notation "T" => aHn α β
local notation "z" => aGg α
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

theorem kS1 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 7-3) ∣ T (D222 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 3 8 ⟨0,0,3,0⟩
  [12656704,6488160] (by decide+kernel)

theorem kS0 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 7-3) ∣ T (D123 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 3 36 ⟨0,1,1,1⟩
  [6294528,12592160,12657665,12722209,14877729] (by decide+kernel)

theorem kSZ (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 7-4) ∣ T (D1122 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 4 24 ⟨0,2,2,0⟩
  [16785504,6422656,52502593,52568098,25428034] (by decide+kernel)

theorem kSV (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 7-4) ∣ T (D0222 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 4 16 ⟨1,0,3,0⟩
  [8396896,6422656] (by decide+kernel)

theorem kSY (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 7-4) ∣ T (D1113 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 4 6 ⟨0,3,0,1⟩
  [14754818,4197377,4457475] (by decide+kernel)

theorem kSU (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 7-4) ∣ T (D0123 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 4 36 ⟨1,1,1,1⟩
  [6299744,4197377,14689313,4260960] (by decide+kernel)

theorem kSX (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 7-4) ∣ T (D11112 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 4 10 ⟨0,4,1,0⟩
  [21110788,6291616,21037185,23330852,44171362,42139715] (by decide+kernel)

theorem kST (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 7-4) ∣ T (D01122 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 4 120 ⟨1,2,2,0⟩
  [8388768,86056995,23134337,42139715] (by decide+kernel)

theorem kSP (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 7-4) ∣ T (D00222 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 4 80 ⟨2,0,3,0⟩
  [6291616,86056995,125837378,21037185,86114402,42139715] (by decide+kernel)

theorem kSS (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 7-4) ∣ T (D01113 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 4 180 ⟨1,3,0,1⟩
  [107094020,10485920,169878531,44113955,125837378,62980225,105055236,128057442,84082755,44041313,128058403,125831202] (by decide+kernel)

theorem kSO (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 7-4) ∣ T (D00123 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 4 432 ⟨2,1,1,1⟩
  [8527876,4194464,83895299,134291491,102768706,39911553,10683396,75628642,44236867,33555553,52560931,27265058] (by decide+kernel)

theorem kSW (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 7-5) ∣ T (D111111 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 5 1 ⟨0,6,0,0⟩
  [27402245,4521990] (by decide+kernel)

theorem kSR (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 7-5) ∣ T (D011112 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 5 10 ⟨1,4,1,0⟩
  [8527877,21045284,10747941] (by decide+kernel)

theorem kSN (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 7-5) ∣ T (D001122 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 5 120 ⟨2,2,2,0⟩
  [35790853,169943076,25165985,167780419,33816613,65077378] (by decide+kernel)

theorem kSJ (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 7-5) ∣ T (D000222 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 5 80 ⟨3,0,3,0⟩
  [8527877,42016804,14680225,44048451,10747941,21037186] (by decide+kernel)

theorem kSM (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 7-5) ∣ T (D001113 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 5 60 ⟨2,3,0,1⟩
  [14819333,23077892,12780549] (by decide+kernel)

theorem kSI (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 7-5) ∣ T (D000123 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 5 720 ⟨3,1,1,1⟩
  [19013637,104866820,83959844,12583073,41951299,8586245,8650789,44105858,128058404,41944162] (by decide+kernel)

theorem kSQ (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 7-5) ∣ T (D0111111 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 5 7 ⟨1,6,0,0⟩
  [31531014,8650759] (by decide+kernel)

theorem kSL (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 7-5) ∣ T (D0011112 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 5 210 ⟨2,4,1,0⟩
  [29433862,8650759,176168997,90374182] (by decide+kernel)

theorem kSH (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 7-5) ∣ T (D0001122 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 5 840 ⟨3,2,2,0⟩
  [176234502,17039367,530587685,295895078,880934981,146800771,589365348] (by decide+kernel)

theorem kSD (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 7-5) ∣ T (D0000222 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 5 280 ⟨4,0,3,0⟩
  [90251270,19136519,176168997,205717542,530710597,148897923,440467556] (by decide+kernel)

theorem kSG (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 7-5) ∣ T (D0001113 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 5 840 ⟨3,3,0,1⟩
  [90251270,6553607,117572614,90179589] (by decide+kernel)

theorem kSC (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 7-5) ∣ T (D0000123 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 5 2520 ⟨4,1,1,1⟩
  [119611398,8650759,352329765,176292870,119734310,176162821,528613445,146800771,589365348,882967589,440403012] (by decide+kernel)

theorem kSK (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 7-6) ∣ T (D00111111 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 6 7 ⟨2,6,0,0⟩
  [4268039] (by decide+kernel)

theorem kSF (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 7-6) ∣ T (D00011112 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 6 210 ⟨3,4,1,0⟩
  [4268039,31465510] (by decide+kernel)

theorem kSB (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 7-6) ∣ T (D00001122 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 6 420 ⟨4,2,2,0⟩
  [4268039,60825638,29491270] (by decide+kernel)

theorem kSy (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 7-6) ∣ T (D00000222 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 6 56 ⟨5,0,3,0⟩
  [4268039,90185766,58851398,31522917] (by decide+kernel)

theorem kSA (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 7-6) ∣ T (D00001113 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 6 210 ⟨4,3,0,1⟩
  [6365191,4326407] (by decide+kernel)

theorem kSx (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 7-6) ∣ T (D00000123 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 6 504 ⟨5,1,1,1⟩
  [18948103,29368358,16909319,31523878] (by decide+kernel)

theorem kSE (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 7-6) ∣ T (D000111111 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 6 28 ⟨3,6,0,0⟩
  [4202504] (by decide+kernel)

theorem kSz (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 7-6) ∣ T (D000011112 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 6 140 ⟨4,4,1,0⟩
  [4202504,6422568] (by decide+kernel)

theorem kSw (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 7-6) ∣ T (D000001122 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 6 336 ⟨5,2,2,0⟩
  [12591112,19005480,16842823] (by decide+kernel)

theorem kSu (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 7-6) ∣ T (D000000222 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 6 112 ⟨6,0,3,0⟩
  [58728456,90308648,125894727,60817510] (by decide+kernel)

theorem kSv (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 7-6) ∣ T (D000001113 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 6 336 ⟨5,3,0,1⟩
  [6299656,4260872] (by decide+kernel)

theorem kSt (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 7-6) ∣ T (D000000123 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 6 672 ⟨6,1,1,1⟩
  [31465480,21038088,16908328,35652647] (by decide+kernel)

theorem f4Y (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 8-4) ∣ T (D222 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 4 8 ⟨0,0,3,0⟩
  [12722240,6553696] (by decide+kernel)

theorem kTD (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 8-4) ∣ T (D123 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 4 24 ⟨0,1,1,1⟩
  [6301696,8463392,8528897,8593441,10748961] (by decide+kernel)

theorem kTC (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 8-4) ∣ T (D1122 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 4 24 ⟨0,2,2,0⟩
  [18882656,12714112,50405441,52568098,35848289,25428034] (by decide+kernel)

theorem kTy (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 8-4) ∣ T (D0222 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 4 16 ⟨1,0,3,0⟩
  [8396896,6422656] (by decide+kernel)

theorem kTB (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 8-4) ∣ T (D1113 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 4 24 ⟨0,3,0,1⟩
  [18882656,19079171,6422656,52503554,16780289,33621088,17040387,27265088] (by decide+kernel)

theorem kTx (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 8-4) ∣ T (D0123 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 4 144 ⟨1,1,1,1⟩
  [52437088,4325504,50405441,16780289,52438049,50398304,19071073,27265088] (by decide+kernel)

theorem kTA (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 8-5) ∣ T (D11112 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 5 2 ⟨0,4,1,0⟩
  [4399108,8396897,16916515,27336770,6422657,6619172,8585314] (by decide+kernel)

theorem kTw (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 8-5) ∣ T (D01122 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 5 120 ⟨1,2,2,0⟩
  [12648608,41951329,128000066,65142913,84082786] (by decide+kernel)

theorem kTs (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 8-5) ∣ T (D00222 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 5 16 ⟨2,0,3,0⟩
  [8396897,6422657] (by decide+kernel)

theorem kTv (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 8-5) ∣ T (D01113 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 5 24 ⟨1,3,0,1⟩
  [14884868,35726339,12846084,8391682] (by decide+kernel)

theorem kTr (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 8-5) ∣ T (D00123 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 5 1440 ⟨2,1,1,1⟩
  [39911584,211820641,251732034,62915712,104988801,83889154,253764642,86179938] (by decide+kernel)

theorem kTz (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 8-5) ∣ T (D111111 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 5 1 ⟨0,6,0,0⟩
  [27402245,4521990,125838340,65079300] (by decide+kernel)

theorem kTu (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 8-5) ∣ T (D011112 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 5 10 ⟨1,4,1,0⟩
  [21110789,85992452,6291617,23330853,21037186,42010628,42139716,44171363] (by decide+kernel)

theorem kTq (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 8-5) ∣ T (D001122 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 5 120 ⟨2,2,2,0⟩
  [27402245,167781380,44113956,16777377,25428005,65077378,86050820,44236868,84017251] (by decide+kernel)

theorem f4X (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 8-5) ∣ T (D000222 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 5 80 ⟨3,0,3,0⟩
  [25305093,128000036,14680225,125837379,27525157,62980226,126025796,170000483] (by decide+kernel)

theorem kTp (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 8-5) ∣ T (D001113 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 5 240 ⟨2,3,0,1⟩
  [81928197,230695940,107028516,23068833,125837379,117638149,40108069,125894786,211879940,209911876,253886563,128058404,44041314,125831203] (by decide+kernel)

theorem kTm (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 8-5) ∣ T (D000123 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 5 480 ⟨3,1,1,1⟩
  [6430725,148907012,188817444,12583073,127934531,19072005,21233701,86048898,125896708,128122948,167903331,44172324,41944162,44042275] (by decide+kernel)

theorem kTt (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 8-6) ∣ T (D0111111 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 6 7 ⟨1,6,0,0⟩
  [31596550,8716295] (by decide+kernel)

theorem kTo (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 8-6) ∣ T (D0011112 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 6 210 ⟨2,4,1,0⟩
  [29499398,8716295,176234533,90439718] (by decide+kernel)

theorem kTl (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 8-6) ∣ T (D0001122 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 6 840 ⟨3,2,2,0⟩
  [58859526,17104903,178520102,442507332,352518213] (by decide+kernel)

theorem kTh (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 8-6) ∣ T (D0000222 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 6 1680 ⟨4,0,3,0⟩
  [60956678,69533703,706813989,528744486,1321214020,90177698,706936901] (by decide+kernel)

theorem kTk (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 8-6) ∣ T (D0001113 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 6 420 ⟨3,3,0,1⟩
  [31596550,6619143,90186757,58917894] (by decide+kernel)

theorem kTg (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 8-6) ∣ T (D0000123 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 6 840 ⟨4,1,1,1⟩
  [90316806,10813447,60826629,176234533,117638150,29622310,295830565,146802724] (by decide+kernel)

theorem kTn (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 8-6) ∣ T (D00111111 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 6 28 ⟨2,6,0,0⟩
  [35725319,12845064] (by decide+kernel)

theorem kTj (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 8-6) ∣ T (D00011112 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 6 280 ⟨3,4,1,0⟩
  [12845064,117448742,69402663] (by decide+kernel)

theorem kTf (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 8-6) ∣ T (D00001122 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 6 1680 ⟨4,2,2,0⟩
  [302063623,71565320,706748454,740491303,1761738822,1176567909,293601412] (by decide+kernel)

theorem f4W (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 8-6) ∣ T (D00000222 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 6 224 ⟨5,0,3,0⟩
  [69279751,35913736,117448742,268632103,589430854,469827685,148897924] (by decide+kernel)

theorem kTe (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 8-6) ∣ T (D00001113 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 6 1680 ⟨4,3,0,1⟩
  [102834183,14942216,167904263,119539718] (by decide+kernel)

theorem kTb (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 8-6) ∣ T (D00000123 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 6 2016 ⟨5,1,1,1⟩
  [102834183,17039368,234889254,167904263,170065959,117442566,587333702,589365349,146800772,706806822,352322629] (by decide+kernel)

theorem kTi (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 8-7) ∣ T (D000111111 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 7 28 ⟨3,6,0,0⟩
  [4268040] (by decide+kernel)

theorem kTd (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 8-7) ∣ T (D000011112 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 7 280 ⟨4,4,1,0⟩
  [4268040,18882599] (by decide+kernel)

theorem kTa (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 8-7) ∣ T (D000001122 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 7 336 ⟨5,2,2,0⟩
  [4268040,35659815,16908359] (by decide+kernel)

theorem kS7 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 8-7) ∣ T (D000000222 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 7 224 ⟨6,0,3,0⟩
  [29433864,354426919,251789383,119603302] (by decide+kernel)

theorem kS9 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 8-7) ∣ T (D000001113 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 7 336 ⟨5,3,0,1⟩
  [6365192,4326408] (by decide+kernel)

theorem kS6 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 8-7) ∣ T (D000000123 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 7 672 ⟨6,1,1,1⟩
  [23142408,33562663,21103624,35718183] (by decide+kernel)

theorem kTc (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 8-7) ∣ T (D0000111111 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 7 84 ⟨4,6,0,0⟩
  [4202505] (by decide+kernel)

theorem kS8 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 8-7) ∣ T (D0000011112 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 7 252 ⟨5,4,1,0⟩
  [4202505,6422569] (by decide+kernel)

theorem kS5 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 8-7) ∣ T (D0000001122 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 7 1008 ⟨6,2,2,0⟩
  [29368329,44171305,37814344] (by decide+kernel)

theorem kS3 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 8-7) ∣ T (D0000000222 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 7 96 ⟨7,0,3,0⟩
  [50339849,86114345,113311816,52428903] (by decide+kernel)

theorem kS4 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 8-7) ∣ T (D0000001113 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 7 504 ⟨6,3,0,1⟩
  [6299657,4260873] (by decide+kernel)

theorem kS2 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 8-7) ∣ T (D0000000123 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 7 864 ⟨7,1,1,1⟩
  [35659785,25232393,21102633,39846952] (by decide+kernel)

theorem kUo (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 9-4) ∣ T (D222 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 4 8 ⟨0,0,3,0⟩
  [14696480,12722240,6553696] (by decide+kernel)

theorem kUn (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 9-4) ∣ T (D123 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 4 24 ⟨0,1,1,1⟩
  [10502176,6301696,8463392,8528897,8593441,10748961] (by decide+kernel)

theorem kUm (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 9-5) ∣ T (D1122 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 5 24 ⟨0,2,2,0⟩
  [100679713,16851040,6488192,52568129,52633634,25493570] (by decide+kernel)

theorem kUi (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 9-5) ∣ T (D0222 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 5 16 ⟨1,0,3,0⟩
  [8462432,6488192] (by decide+kernel)

theorem kUl (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 9-5) ∣ T (D1113 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 5 36 ⟨0,3,0,1⟩
  [18948192,27533315,4391040,25175104,37758977,77734914,18877472,25494531] (by decide+kernel)

theorem kUh (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 9-5) ∣ T (D0123 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 5 72 ⟨1,1,1,1⟩
  [25182241,18948192,4391040,25175104,12593153,10488864,27337761] (by decide+kernel)

theorem kUk (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 9-5) ∣ T (D11112 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 5 10 ⟨0,4,1,0⟩
  [44056579,21176324,6357152,21102721,23396388,44236898,42205251] (by decide+kernel)

theorem kUg (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 9-5) ∣ T (D01122 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 5 24 ⟨1,2,2,0⟩
  [25182211,18882657,52568099,50405442,12714113,35848290,25428035] (by decide+kernel)

theorem kUc (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 9-5) ∣ T (D00222 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 5 80 ⟨2,0,3,0⟩
  [44056579,4260000,83894369,84025379,128000066,65142913,84082786,44302403] (by decide+kernel)

theorem kUf (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 9-5) ∣ T (D01113 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 5 24 ⟨1,3,0,1⟩
  [10502147,6496260,8454304,18882657,16916515,25239618,14681216,14811265,4457476,8391682,52438050,10747971,33621089] (by decide+kernel)

theorem kUb (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 9-5) ∣ T (D00123 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 5 720 ⟨2,1,1,1⟩
  [211828739,63119364,33620128,337649761,251732995,86122531,629219394,65012864,63045761,65274884,41946114,505422882,253952098,42205251,251724897] (by decide+kernel)

theorem kUj (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 9-6) ∣ T (D111111 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 6 1 ⟨0,6,0,0⟩
  [62930948,27467781,4587526] (by decide+kernel)

theorem kUe (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 9-6) ∣ T (D011112 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 6 10 ⟨1,4,1,0⟩
  [104873988,19079173,10485952,107094052,44048482,37814433,125902915,17104933,44171394] (by decide+kernel)

theorem kUa (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 9-6) ∣ T (D001122 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 6 120 ⟨2,2,2,0⟩
  [251674628,52633605,10485952,253894692,85991522,50397345,251732035,50659365,65142914] (by decide+kernel)

theorem kT6 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 9-6) ∣ T (D000222 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 6 80 ⟨3,0,3,0⟩
  [125845508,27467781,10485952,128065572,37814433,125902915,25493541,65142914] (by decide+kernel)

theorem kT9 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 9-6) ∣ T (D001113 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 6 180 ⟨2,3,0,1⟩
  [188760068,77799429,190915588,75760645,41946115] (by decide+kernel)

theorem kT5 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 9-6) ∣ T (D000123 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 6 1440 ⟨3,1,1,1⟩
  [1386233860,289611781,75497664,125903876,1258430500,251666530,379650209,1134633027,40109061,254083109,440533122,41946115,253764643,62915713] (by decide+kernel)

theorem kUd (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 9-6) ∣ T (D0111111 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 6 7 ⟨1,6,0,0⟩
  [60956678,12910599,176169989,90245125] (by decide+kernel)

theorem kT8 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 9-6) ∣ T (D0011112 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 6 70 ⟨2,4,1,0⟩
  [88219654,8716295,236987397,149159974,31457442,117508101,293797957,146866307,295829604] (by decide+kernel)

theorem kT4 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 9-6) ∣ T (D0001122 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 6 840 ⟨3,2,2,0⟩
  [178397190,35979271,704652293,178331685,411303974,176160930,354486277,883097669,736166019,1174536292] (by decide+kernel)

theorem kT0 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 9-6) ∣ T (D0000222 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 6 280 ⟨4,0,3,0⟩
  [146939910,17104903,530653221,266600486,440410180,90177698,881000517,440467587,1029832804] (by decide+kernel)

theorem kT3 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 9-6) ∣ T (D0001113 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 6 840 ⟨3,3,0,1⟩
  [119676934,12910599,528491525,530653221,293798918,266600486,440410180,90177698,618727429,881000517,440467587,883032164,440404004,442565700] (by decide+kernel)

theorem kTZ (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 9-6) ∣ T (D0000123 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 6 840 ⟨4,1,1,1⟩
  [60956678,6619143,236987397,469835813,88342566,295706692,29360290,264308741,295895109,148963459,293732452,295830565,148899876,293667908] (by decide+kernel)

theorem kT7 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T (D00111111 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 7 28 ⟨2,6,0,0⟩
  [35790855,12910600] (by decide+kernel)

theorem kT2 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T (D00011112 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 7 280 ⟨3,4,1,0⟩
  [12910600,117514278,69468199] (by decide+kernel)

theorem kTY (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T (D00001122 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 7 1680 ⟨4,2,2,0⟩
  [33693703,63242248,234954790,405012519,706748485,587399238] (by decide+kernel)

theorem kTU (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T (D00000222 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 7 2240 ⟨5,0,3,0⟩
  [218243079,241500168,1763778598,1157890087,2113937477,1176698950,119537827] (by decide+kernel)

theorem kTX (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T (D00001113 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 7 840 ⟨4,3,0,1⟩
  [19013639,15007752,119546886,84083719] (by decide+kernel)

theorem kTT (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T (D00000123 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 7 504 ⟨5,1,1,1⟩
  [39985159,15007752,60826630,88154150,84083719,25428007,178390054,88082469] (by decide+kernel)

theorem kT1 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T (D000111111 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 7 84 ⟨3,6,0,0⟩
  [39919624,17039369] (by decide+kernel)

theorem kTW (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T (D000011112 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 7 420 ⟨4,4,1,0⟩
  [14753800,17039369,100671527,65208360] (by decide+kernel)

theorem kTS (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T (D000001122 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 7 336 ⟨5,2,2,0⟩
  [50405384,21233673,102768679,170065960,352452679,237043814,58720389] (by decide+kernel)

theorem kTO (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T (D000000222 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 7 672 ⟨6,0,3,0⟩
  [190914568,174325769,301998119,1132658728,2267152455,1761673318,530579589] (by decide+kernel)

theorem kTR (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T (D000001113 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 7 1008 ⟨5,3,0,1⟩
  [39919624,10747913,75629576,52430855] (by decide+kernel)

theorem kTN (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T (D000000123 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 7 2016 ⟨6,1,1,1⟩
  [102834184,29622281,201334823,188875784,253952040,100665351,755105863,706805862,176160901,706806823,352322630] (by decide+kernel)

theorem kTV (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 9-8) ∣ T (D0000111111 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 8 84 ⟨4,6,0,0⟩
  [4268041] (by decide+kernel)

theorem kTQ (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 9-8) ∣ T (D0000011112 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 8 420 ⟨5,4,1,0⟩
  [4268041,14688296] (by decide+kernel)

theorem kTM (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 9-8) ∣ T (D0000001122 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 8 336 ⟨6,2,2,0⟩
  [4268041,27271208,12714056] (by decide+kernel)

theorem kTJ (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 9-8) ∣ T (D0000000222 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 8 96 ⟨7,0,3,0⟩
  [16850953,153100328,113377352,52494439] (by decide+kernel)

theorem kTL (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 9-8) ∣ T (D0000001113 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 8 504 ⟨6,3,0,1⟩
  [6365193,4326409] (by decide+kernel)

theorem kTI (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 9-8) ∣ T (D0000000123 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 8 288 ⟨7,1,1,1⟩
  [10559497,12591144,8520713,14746664] (by decide+kernel)

theorem kTP (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 9-8) ∣ T (D00000111111 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 8 210 ⟨5,6,0,0⟩
  [4202506] (by decide+kernel)

theorem kTK (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 9-8) ∣ T (D00000011112 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 8 420 ⟨6,4,1,0⟩
  [4202506,6422570] (by decide+kernel)

theorem kTH (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 9-8) ∣ T (D00000001122 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 8 720 ⟨7,2,2,0⟩
  [16785418,27394090,21037129] (by decide+kernel)

theorem kTF (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 9-8) ∣ T (D00000000222 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 8 120 ⟨8,0,3,0⟩
  [62922762,115474474,146866249,65011816] (by decide+kernel)

theorem kTG (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 9-8) ∣ T (D00000001113 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 8 720 ⟨7,3,0,1⟩
  [6299658,4260874] (by decide+kernel)

theorem kTE (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 9-8) ∣ T (D00000000123 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 8 1080 ⟨8,1,1,1⟩
  [39854090,29426698,25296938,44041257] (by decide+kernel)

end fZ2
end Triple
end aaa.adI
end
end SlopeRows
end
section
section SlopeRows
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
namespace Triple
local notation "pd" => MvPolynomial.pderiv
variable[CharP k 2130706433]
open aaa.adH
namespace fZ2
variable{ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ}
theorem kSq(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hp:∀i,ajj (pin i) (msg i) H (μ i))
  (hu:Raw.index H=6)(ht:bgm.bgp H≤1)(hb:H.totalDegree≤16)
  (hd:131071≤d)
  (drop:∀(x:Shape),ord x=6→x 3≤1→x.degree≤9 →
   ∀i,aGg (pin i)^(min (μ i) 7-(7-(11-x.degree)/2))∣aHn (pin i) (msg i) (cut x H)):
  1310710≤(∑i,(7-μ i))+altitude d H:=by
 have hn:H≠0:=by intro hz;rw[hz] at hu;simp[Raw.index,weightedTotalDegree] at hu
 obtain⟨x,hx,he⟩:=H.support.exists_mem_eq_sup (support_nonempty.mpr hn) (fun y=>ord y)
 have hs:(H.support.filter fun x=>ord x=6).Nonempty:=
  ⟨x,mem_filter.mpr ⟨hx,he.symm.trans hu⟩⟩
 obtain⟨v,hv,hmax⟩:=exists_max_image _ (fun x=>x.degree) hs
 obtain⟨hv,hq⟩:=mem_filter.mp hv
 have hn:=j60 hv ((le_totalDegree hv).trans hb)
 have ad3:=hJp hn d
 have hs:=j6Z hq (fun y hy hy'=>hmax y (mem_filter.mpr ⟨hy,hy'⟩)) hu
 have hh:=Nat.mul_le_mul_left v.degree hd
 by_cases hl:10≤v.degree
 · omega
 have ht':v 3≤1:=by
  rw[←bgm.aem]
  exact(Finset.le_sup (f:=Finsupp.weight bgm.tag) hv).trans ht
 obtain⟨y,hy⟩:=support_nonempty.mpr hn
 let R:=(11-v.degree)/2
 let val:=fun i=>min (μ i) 7-(7-R)
 have hr:=aLh (J:=univ) (μ:=val) hi (mem_support_iff.mp hy) (fun i _=>
  aIm.mp (j7M hs (drop v hq ht' (by omega) i)) y)
 have hv:R*262144≤(∑i,(7-μ i)) + ∑i,val i:=by
  have he:R*262144= ∑_i:ι,R:=by simp[hc,Nat.mul_comm]
  rw[←sum_add_distrib,he]
  exact sum_le_sum (fun i _=>by unfold val R;omega)
 have he:=Raw.af6 d _ y hy
 unfold R at hv
 omega
theorem kSr(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hp:∀i,ajj (pin i) (msg i) H (μ i))
  (hu:Raw.index H=6)(ht:bgm.bgp H≤1)(hb:H.totalDegree≤16)
  (hd:131071≤d)
  (drop:∀(x:Shape),ord x=6→x 3≤1→x.degree≤10 →
   ∀i,aGg (pin i)^(min (μ i) 8-(8-(12-x.degree)/2))∣aHn (pin i) (msg i) (cut x H)):
  1441781≤(∑i,(8-μ i))+altitude d H:=by
 have hn:H≠0:=by intro hz;rw[hz] at hu;simp[Raw.index,weightedTotalDegree] at hu
 obtain⟨x,hx,he⟩:=H.support.exists_mem_eq_sup (support_nonempty.mpr hn) (fun y=>ord y)
 have hs:(H.support.filter fun x=>ord x=6).Nonempty:=
  ⟨x,mem_filter.mpr ⟨hx,he.symm.trans hu⟩⟩
 obtain⟨v,hv,hmax⟩:=exists_max_image _ (fun x=>x.degree) hs
 obtain⟨hv,hq⟩:=mem_filter.mp hv
 have hn:=j60 hv ((le_totalDegree hv).trans hb)
 have ad3:=hJp hn d
 have hs:=j6Z hq (fun y hy hy'=>hmax y (mem_filter.mpr ⟨hy,hy'⟩)) hu
 have hh:=Nat.mul_le_mul_left v.degree hd
 by_cases hl:11≤v.degree
 · omega
 have ht':v 3≤1:=by
  rw[←bgm.aem]
  exact(Finset.le_sup (f:=Finsupp.weight bgm.tag) hv).trans ht
 obtain⟨y,hy⟩:=support_nonempty.mpr hn
 let R:=(12-v.degree)/2
 let val:=fun i=>min (μ i) 8-(8-R)
 have hr:=aLh (J:=univ) (μ:=val) hi (mem_support_iff.mp hy) (fun i _=>
  aIm.mp (j7M hs (drop v hq ht' (by omega) i)) y)
 have hv:R*262144≤(∑i,(8-μ i)) + ∑i,val i:=by
  have he:R*262144= ∑_i:ι,R:=by simp[hc,Nat.mul_comm]
  rw[←sum_add_distrib,he]
  exact sum_le_sum (fun i _=>by unfold val R;omega)
 have he:=Raw.af6 d _ y hy
 unfold R at hv
 omega
theorem kSs(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hp:∀i,ajj (pin i) (msg i) H (μ i))
  (hu:Raw.index H=6)(ht:bgm.bgp H≤1)(hb:H.totalDegree≤16)
  (hd:131071≤d)
  (drop:∀(x:Shape),ord x=6→x 3≤1→x.degree≤11 →
   ∀i,aGg (pin i)^(min (μ i) 9-(9-(13-x.degree)/2))∣aHn (pin i) (msg i) (cut x H)):
  1572852≤(∑i,(9-μ i))+altitude d H:=by
 have hn:H≠0:=by intro hz;rw[hz] at hu;simp[Raw.index,weightedTotalDegree] at hu
 obtain⟨x,hx,he⟩:=H.support.exists_mem_eq_sup (support_nonempty.mpr hn) (fun y=>ord y)
 have hs:(H.support.filter fun x=>ord x=6).Nonempty:=
  ⟨x,mem_filter.mpr ⟨hx,he.symm.trans hu⟩⟩
 obtain⟨v,hv,hmax⟩:=exists_max_image _ (fun x=>x.degree) hs
 obtain⟨hv,hq⟩:=mem_filter.mp hv
 have hn:=j60 hv ((le_totalDegree hv).trans hb)
 have ad3:=hJp hn d
 have hs:=j6Z hq (fun y hy hy'=>hmax y (mem_filter.mpr ⟨hy,hy'⟩)) hu
 have hh:=Nat.mul_le_mul_left v.degree hd
 by_cases hl:12≤v.degree
 · omega
 have ht':v 3≤1:=by
  rw[←bgm.aem]
  exact(Finset.le_sup (f:=Finsupp.weight bgm.tag) hv).trans ht
 obtain⟨y,hy⟩:=support_nonempty.mpr hn
 let R:=(13-v.degree)/2
 let val:=fun i=>min (μ i) 9-(9-R)
 have hr:=aLh (J:=univ) (μ:=val) hi (mem_support_iff.mp hy) (fun i _=>
  aIm.mp (j7M hs (drop v hq ht' (by omega) i)) y)
 have hv:R*262144≤(∑i,(9-μ i)) + ∑i,val i:=by
  have he:R*262144= ∑_i:ι,R:=by simp[hc,Nat.mul_comm]
  rw[←sum_add_distrib,he]
  exact sum_le_sum (fun i _=>by unfold val R;omega)
 have he:=Raw.af6 d _ y hy
 unfold R at hv
 omega
end fZ2
end Triple
end aaa.adI
end
end SlopeRows
end
section
section SlopeRows
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
namespace Triple
local notation "pd" => MvPolynomial.pderiv
variable[CharP k 2130706433]
open aaa.adH
namespace fZ2
variable{ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ}
theorem jYw(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hp:∀i,ajj (pin i) (msg i) H (μ i))
  (hu:Raw.index H=6)(ht:bgm.bgp H≤1)(hb:H.totalDegree≤16)
  (hd:131071≤d):
  1310710≤(∑i,(7-μ i))+altitude d H:=by
 apply kSq hi hc hp hu ht hb hd
 intro x hx h₃ hn i
 have hz:=j7N ht
 have hh:=(hp i).divides
 rw[ad8] at hx
 rw[adW] at hn ⊢
 unfold cut
 have cases:(x 1=0∧x 2=3∧x 3=0) ∨
   (x 1=1∧x 2=1∧x 3=1) ∨
   (x 1=2∧x 2=2∧x 3=0) ∨
   (x 1=3∧x 2=0∧x 3=1) ∨
   (x 1=4∧x 2=1∧x 3=0) ∨
   (x 1=6∧x 2=0∧x 3=0):=by omega
 rcases cases with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤6:=by omega
   interval_cases x 0
   · exact kS1 _ _ hu.le hz hh
   · exact kSV _ _ hu.le hz hh
   · exact kSP _ _ hu.le hz hh
   · exact kSJ _ _ hu.le hz hh
   · exact kSD _ _ hu.le hz hh
   · exact kSy _ _ hu.le hz hh
   · exact kSu _ _ hu.le hz hh
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤6:=by omega
   interval_cases x 0
   · exact kS0 _ _ hu.le hz hh
   · exact kSU _ _ hu.le hz hh
   · exact kSO _ _ hu.le hz hh
   · exact kSI _ _ hu.le hz hh
   · exact kSC _ _ hu.le hz hh
   · exact kSx _ _ hu.le hz hh
   · exact kSt _ _ hu.le hz hh
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤5:=by omega
   interval_cases x 0
   · exact kSZ _ _ hu.le hz hh
   · exact kST _ _ hu.le hz hh
   · exact kSN _ _ hu.le hz hh
   · exact kSH _ _ hu.le hz hh
   · exact kSB _ _ hu.le hz hh
   · exact kSw _ _ hu.le hz hh
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤5:=by omega
   interval_cases x 0
   · exact kSY _ _ hu.le hz hh
   · exact kSS _ _ hu.le hz hh
   · exact kSM _ _ hu.le hz hh
   · exact kSG _ _ hu.le hz hh
   · exact kSA _ _ hu.le hz hh
   · exact kSv _ _ hu.le hz hh
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤4:=by omega
   interval_cases x 0
   · exact kSX _ _ hu.le hz hh
   · exact kSR _ _ hu.le hz hh
   · exact kSL _ _ hu.le hz hh
   · exact kSF _ _ hu.le hz hh
   · exact kSz _ _ hu.le hz hh
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤3:=by omega
   interval_cases x 0
   · exact kSW _ _ hu.le hz hh
   · exact kSQ _ _ hu.le hz hh
   · exact kSK _ _ hu.le hz hh
   · exact kSE _ _ hu.le hz hh
theorem jYx(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hp:∀i,ajj (pin i) (msg i) H (μ i))
  (hu:Raw.index H=6)(ht:bgm.bgp H≤1)(hb:H.totalDegree≤16)
  (hd:131071≤d):
  1441781≤(∑i,(8-μ i))+altitude d H:=by
 apply kSr hi hc hp hu ht hb hd
 intro x hx h₃ hn i
 have hz:=j7N ht
 have hh:=(hp i).divides
 rw[ad8] at hx
 rw[adW] at hn ⊢
 unfold cut
 have cases:(x 1=0∧x 2=3∧x 3=0) ∨
   (x 1=1∧x 2=1∧x 3=1) ∨
   (x 1=2∧x 2=2∧x 3=0) ∨
   (x 1=3∧x 2=0∧x 3=1) ∨
   (x 1=4∧x 2=1∧x 3=0) ∨
   (x 1=6∧x 2=0∧x 3=0):=by omega
 rcases cases with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤7:=by omega
   interval_cases x 0
   · exact f4Y _ _ hu.le hz hh
   · exact kTy _ _ hu.le hz hh
   · exact kTs _ _ hu.le hz hh
   · exact f4X _ _ hu.le hz hh
   · exact kTh _ _ hu.le hz hh
   · exact f4W _ _ hu.le hz hh
   · exact kS7 _ _ hu.le hz hh
   · exact kS3 _ _ hu.le hz hh
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤7:=by omega
   interval_cases x 0
   · exact kTD _ _ hu.le hz hh
   · exact kTx _ _ hu.le hz hh
   · exact kTr _ _ hu.le hz hh
   · exact kTm _ _ hu.le hz hh
   · exact kTg _ _ hu.le hz hh
   · exact kTb _ _ hu.le hz hh
   · exact kS6 _ _ hu.le hz hh
   · exact kS2 _ _ hu.le hz hh
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤6:=by omega
   interval_cases x 0
   · exact kTC _ _ hu.le hz hh
   · exact kTw _ _ hu.le hz hh
   · exact kTq _ _ hu.le hz hh
   · exact kTl _ _ hu.le hz hh
   · exact kTf _ _ hu.le hz hh
   · exact kTa _ _ hu.le hz hh
   · exact kS5 _ _ hu.le hz hh
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤6:=by omega
   interval_cases x 0
   · exact kTB _ _ hu.le hz hh
   · exact kTv _ _ hu.le hz hh
   · exact kTp _ _ hu.le hz hh
   · exact kTk _ _ hu.le hz hh
   · exact kTe _ _ hu.le hz hh
   · exact kS9 _ _ hu.le hz hh
   · exact kS4 _ _ hu.le hz hh
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤5:=by omega
   interval_cases x 0
   · exact kTA _ _ hu.le hz hh
   · exact kTu _ _ hu.le hz hh
   · exact kTo _ _ hu.le hz hh
   · exact kTj _ _ hu.le hz hh
   · exact kTd _ _ hu.le hz hh
   · exact kS8 _ _ hu.le hz hh
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤4:=by omega
   interval_cases x 0
   · exact kTz _ _ hu.le hz hh
   · exact kTt _ _ hu.le hz hh
   · exact kTn _ _ hu.le hz hh
   · exact kTi _ _ hu.le hz hh
   · exact kTc _ _ hu.le hz hh
theorem jYy(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hp:∀i,ajj (pin i) (msg i) H (μ i))
  (hu:Raw.index H=6)(ht:bgm.bgp H≤1)(hb:H.totalDegree≤16)
  (hd:131071≤d):
  1572852≤(∑i,(9-μ i))+altitude d H:=by
 apply kSs hi hc hp hu ht hb hd
 intro x hx h₃ hn i
 have hz:=j7N ht
 have hh:=(hp i).divides
 rw[ad8] at hx
 rw[adW] at hn ⊢
 unfold cut
 have cases:(x 1=0∧x 2=3∧x 3=0) ∨
   (x 1=1∧x 2=1∧x 3=1) ∨
   (x 1=2∧x 2=2∧x 3=0) ∨
   (x 1=3∧x 2=0∧x 3=1) ∨
   (x 1=4∧x 2=1∧x 3=0) ∨
   (x 1=6∧x 2=0∧x 3=0):=by omega
 rcases cases with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤8:=by omega
   interval_cases x 0
   · exact kUo _ _ hu.le hz hh
   · exact kUi _ _ hu.le hz hh
   · exact kUc _ _ hu.le hz hh
   · exact kT6 _ _ hu.le hz hh
   · exact kT0 _ _ hu.le hz hh
   · exact kTU _ _ hu.le hz hh
   · exact kTO _ _ hu.le hz hh
   · exact kTJ _ _ hu.le hz hh
   · exact kTF _ _ hu.le hz hh
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤8:=by omega
   interval_cases x 0
   · exact kUn _ _ hu.le hz hh
   · exact kUh _ _ hu.le hz hh
   · exact kUb _ _ hu.le hz hh
   · exact kT5 _ _ hu.le hz hh
   · exact kTZ _ _ hu.le hz hh
   · exact kTT _ _ hu.le hz hh
   · exact kTN _ _ hu.le hz hh
   · exact kTI _ _ hu.le hz hh
   · exact kTE _ _ hu.le hz hh
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤7:=by omega
   interval_cases x 0
   · exact kUm _ _ hu.le hz hh
   · exact kUg _ _ hu.le hz hh
   · exact kUa _ _ hu.le hz hh
   · exact kT4 _ _ hu.le hz hh
   · exact kTY _ _ hu.le hz hh
   · exact kTS _ _ hu.le hz hh
   · exact kTM _ _ hu.le hz hh
   · exact kTH _ _ hu.le hz hh
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤7:=by omega
   interval_cases x 0
   · exact kUl _ _ hu.le hz hh
   · exact kUf _ _ hu.le hz hh
   · exact kT9 _ _ hu.le hz hh
   · exact kT3 _ _ hu.le hz hh
   · exact kTX _ _ hu.le hz hh
   · exact kTR _ _ hu.le hz hh
   · exact kTL _ _ hu.le hz hh
   · exact kTG _ _ hu.le hz hh
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤6:=by omega
   interval_cases x 0
   · exact kUk _ _ hu.le hz hh
   · exact kUe _ _ hu.le hz hh
   · exact kT8 _ _ hu.le hz hh
   · exact kT2 _ _ hu.le hz hh
   · exact kTW _ _ hu.le hz hh
   · exact kTQ _ _ hu.le hz hh
   · exact kTK _ _ hu.le hz hh
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤5:=by omega
   interval_cases x 0
   · exact kUj _ _ hu.le hz hh
   · exact kUd _ _ hu.le hz hh
   · exact kT7 _ _ hu.le hz hh
   · exact kT1 _ _ hu.le hz hh
   · exact kTV _ _ hu.le hz hh
   · exact kTP _ _ hu.le hz hh
end fZ2
end Triple
end aaa.adI
end
end SlopeRows
end
section
section SlopeRows
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
namespace Triple
local notation "pd" => MvPolynomial.pderiv
variable[CharP k 2130706433]
open aaa.adH
namespace fZ2
variable{ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ}
def bd5(H:ahI k):=
 (H.support.filter fun x=>ord x=6).sup fun x=>x.degree
theorem nUv(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hp:∀i,ajj (pin i) (msg i) H (μ i))
  (hu:Raw.index H=6)(ht:bgm.bgp H≤1)(hb:H.totalDegree≤16)
  (hpv:bd5 H%2=0)(hd:131071≤d)
  (drop:∀(x:Shape),ord x=6→x 3≤1→x.degree≤10 →
   ∀i,aGg (pin i)^(min (μ i) 8-(8-(12-x.degree)/2))∣aHn (pin i) (msg i) (cut x H)):
  1572852≤(∑i,(8-μ i))+altitude d H:=by
 have hn:H≠0:=by intro hz;rw[hz] at hu;simp[Raw.index,weightedTotalDegree] at hu
 obtain⟨x,hx,he⟩:=H.support.exists_mem_eq_sup (support_nonempty.mpr hn) (fun y=>ord y)
 have hs:(H.support.filter fun x=>ord x=6).Nonempty:=
  ⟨x,mem_filter.mpr ⟨hx,he.symm.trans hu⟩⟩
 obtain⟨v,hv,hmax⟩:=exists_max_image _ (fun x=>x.degree) hs
 obtain⟨hv,hq⟩:=mem_filter.mp hv
 have hs₁:bd5 H=v.degree:=
  le_antisymm (Finset.sup_le hmax) (Finset.le_sup (f:=fun x:Shape=>x.degree) (mem_filter.mpr ⟨hv,hq⟩))
 rw[hs₁] at hpv
 have hn:=j60 hv ((le_totalDegree hv).trans hb)
 have ad3:=hJp hn d
 have hs:=j6Z hq (fun y hy hy'=>hmax y (mem_filter.mpr ⟨hy,hy'⟩)) hu
 have hh:=Nat.mul_le_mul_left v.degree hd
 by_cases hl:11≤v.degree
 · omega
 have ht':v 3≤1:=by
  rw[←bgm.aem]
  exact(Finset.le_sup (f:=Finsupp.weight bgm.tag) hv).trans ht
 obtain⟨y,hy⟩:=support_nonempty.mpr hn
 let R:=(12-v.degree)/2
 let val:=fun i=>min (μ i) 8-(8-R)
 have hr:=aLh (J:=univ) (μ:=val) hi (mem_support_iff.mp hy) (fun i _=>
  aIm.mp (j7M hs (drop v hq ht' (by omega) i)) y)
 have hv:R*262144≤(∑i,(8-μ i)) + ∑i,val i:=by
  have he:R*262144= ∑_i:ι,R:=by simp[hc,Nat.mul_comm]
  rw[←sum_add_distrib,he]
  exact sum_le_sum (fun i _=>by unfold val R;omega)
 have he:=Raw.af6 d _ y hy
 unfold R at hv
 omega
theorem jYs(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hp:∀i,ajj (pin i) (msg i) H (μ i))
  (hu:Raw.index H=6)(ht:bgm.bgp H≤1)(hb:H.totalDegree≤16)
  (hpv:bd5 H%2=0)(hd:131071≤d):
  1572852≤(∑i,(8-μ i))+altitude d H:=by
 apply nUv hi hc hp hu ht hb hpv hd
 intro x hx h₃ hn i
 have hz:=j7N ht
 have hh:=(hp i).divides
 rw[ad8] at hx
 rw[adW] at hn ⊢
 unfold cut
 have cases:(x 1=0∧x 2=3∧x 3=0) ∨
   (x 1=1∧x 2=1∧x 3=1) ∨
   (x 1=2∧x 2=2∧x 3=0) ∨
   (x 1=3∧x 2=0∧x 3=1) ∨
   (x 1=4∧x 2=1∧x 3=0) ∨
   (x 1=6∧x 2=0∧x 3=0):=by omega
 rcases cases with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤7:=by omega
   interval_cases x 0
   · exact f4Y _ _ hu.le hz hh
   · exact kTy _ _ hu.le hz hh
   · exact kTs _ _ hu.le hz hh
   · exact f4X _ _ hu.le hz hh
   · exact kTh _ _ hu.le hz hh
   · exact f4W _ _ hu.le hz hh
   · exact kS7 _ _ hu.le hz hh
   · exact kS3 _ _ hu.le hz hh
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤7:=by omega
   interval_cases x 0
   · exact kTD _ _ hu.le hz hh
   · exact kTx _ _ hu.le hz hh
   · exact kTr _ _ hu.le hz hh
   · exact kTm _ _ hu.le hz hh
   · exact kTg _ _ hu.le hz hh
   · exact kTb _ _ hu.le hz hh
   · exact kS6 _ _ hu.le hz hh
   · exact kS2 _ _ hu.le hz hh
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤6:=by omega
   interval_cases x 0
   · exact kTC _ _ hu.le hz hh
   · exact kTw _ _ hu.le hz hh
   · exact kTq _ _ hu.le hz hh
   · exact kTl _ _ hu.le hz hh
   · exact kTf _ _ hu.le hz hh
   · exact kTa _ _ hu.le hz hh
   · exact kS5 _ _ hu.le hz hh
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤6:=by omega
   interval_cases x 0
   · exact kTB _ _ hu.le hz hh
   · exact kTv _ _ hu.le hz hh
   · exact kTp _ _ hu.le hz hh
   · exact kTk _ _ hu.le hz hh
   · exact kTe _ _ hu.le hz hh
   · exact kS9 _ _ hu.le hz hh
   · exact kS4 _ _ hu.le hz hh
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤5:=by omega
   interval_cases x 0
   · exact kTA _ _ hu.le hz hh
   · exact kTu _ _ hu.le hz hh
   · exact kTo _ _ hu.le hz hh
   · exact kTj _ _ hu.le hz hh
   · exact kTd _ _ hu.le hz hh
   · exact kS8 _ _ hu.le hz hh
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤4:=by omega
   interval_cases x 0
   · exact kTz _ _ hu.le hz hh
   · exact kTt _ _ hu.le hz hh
   · exact kTn _ _ hu.le hz hh
   · exact kTi _ _ hu.le hz hh
   · exact kTc _ _ hu.le hz hh
theorem nUw(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hp:∀i,ajj (pin i) (msg i) H (μ i))
  (hu:Raw.index H=6)(ht:bgm.bgp H≤1)(hb:H.totalDegree≤16)
  (hpv:bd5 H%2=1)(hd:131071≤d)
  (drop:∀(x:Shape),ord x=6→x 3≤1→x.degree≤11 →
   ∀i,aGg (pin i)^(min (μ i) 9-(9-(13-x.degree)/2))∣aHn (pin i) (msg i) (cut x H)):
  1703923≤(∑i,(9-μ i))+altitude d H:=by
 have hn:H≠0:=by intro hz;rw[hz] at hu;simp[Raw.index,weightedTotalDegree] at hu
 obtain⟨x,hx,he⟩:=H.support.exists_mem_eq_sup (support_nonempty.mpr hn) (fun y=>ord y)
 have hs:(H.support.filter fun x=>ord x=6).Nonempty:=
  ⟨x,mem_filter.mpr ⟨hx,he.symm.trans hu⟩⟩
 obtain⟨v,hv,hmax⟩:=exists_max_image _ (fun x=>x.degree) hs
 obtain⟨hv,hq⟩:=mem_filter.mp hv
 have hs₁:bd5 H=v.degree:=
  le_antisymm (Finset.sup_le hmax) (Finset.le_sup (f:=fun x:Shape=>x.degree) (mem_filter.mpr ⟨hv,hq⟩))
 rw[hs₁] at hpv
 have hn:=j60 hv ((le_totalDegree hv).trans hb)
 have ad3:=hJp hn d
 have hs:=j6Z hq (fun y hy hy'=>hmax y (mem_filter.mpr ⟨hy,hy'⟩)) hu
 have hh:=Nat.mul_le_mul_left v.degree hd
 by_cases hl:12≤v.degree
 · omega
 have ht':v 3≤1:=by
  rw[←bgm.aem]
  exact(Finset.le_sup (f:=Finsupp.weight bgm.tag) hv).trans ht
 obtain⟨y,hy⟩:=support_nonempty.mpr hn
 let R:=(13-v.degree)/2
 let val:=fun i=>min (μ i) 9-(9-R)
 have hr:=aLh (J:=univ) (μ:=val) hi (mem_support_iff.mp hy) (fun i _=>
  aIm.mp (j7M hs (drop v hq ht' (by omega) i)) y)
 have hv:R*262144≤(∑i,(9-μ i)) + ∑i,val i:=by
  have he:R*262144= ∑_i:ι,R:=by simp[hc,Nat.mul_comm]
  rw[←sum_add_distrib,he]
  exact sum_le_sum (fun i _=>by unfold val R;omega)
 have he:=Raw.af6 d _ y hy
 unfold R at hv
 omega
theorem jYt(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hp:∀i,ajj (pin i) (msg i) H (μ i))
  (hu:Raw.index H=6)(ht:bgm.bgp H≤1)(hb:H.totalDegree≤16)
  (hpv:bd5 H%2=1)(hd:131071≤d):
  1703923≤(∑i,(9-μ i))+altitude d H:=by
 apply nUw hi hc hp hu ht hb hpv hd
 intro x hx h₃ hn i
 have hz:=j7N ht
 have hh:=(hp i).divides
 rw[ad8] at hx
 rw[adW] at hn ⊢
 unfold cut
 have cases:(x 1=0∧x 2=3∧x 3=0) ∨
   (x 1=1∧x 2=1∧x 3=1) ∨
   (x 1=2∧x 2=2∧x 3=0) ∨
   (x 1=3∧x 2=0∧x 3=1) ∨
   (x 1=4∧x 2=1∧x 3=0) ∨
   (x 1=6∧x 2=0∧x 3=0):=by omega
 rcases cases with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤8:=by omega
   interval_cases x 0
   · exact kUo _ _ hu.le hz hh
   · exact kUi _ _ hu.le hz hh
   · exact kUc _ _ hu.le hz hh
   · exact kT6 _ _ hu.le hz hh
   · exact kT0 _ _ hu.le hz hh
   · exact kTU _ _ hu.le hz hh
   · exact kTO _ _ hu.le hz hh
   · exact kTJ _ _ hu.le hz hh
   · exact kTF _ _ hu.le hz hh
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤8:=by omega
   interval_cases x 0
   · exact kUn _ _ hu.le hz hh
   · exact kUh _ _ hu.le hz hh
   · exact kUb _ _ hu.le hz hh
   · exact kT5 _ _ hu.le hz hh
   · exact kTZ _ _ hu.le hz hh
   · exact kTT _ _ hu.le hz hh
   · exact kTN _ _ hu.le hz hh
   · exact kTI _ _ hu.le hz hh
   · exact kTE _ _ hu.le hz hh
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤7:=by omega
   interval_cases x 0
   · exact kUm _ _ hu.le hz hh
   · exact kUg _ _ hu.le hz hh
   · exact kUa _ _ hu.le hz hh
   · exact kT4 _ _ hu.le hz hh
   · exact kTY _ _ hu.le hz hh
   · exact kTS _ _ hu.le hz hh
   · exact kTM _ _ hu.le hz hh
   · exact kTH _ _ hu.le hz hh
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤7:=by omega
   interval_cases x 0
   · exact kUl _ _ hu.le hz hh
   · exact kUf _ _ hu.le hz hh
   · exact kT9 _ _ hu.le hz hh
   · exact kT3 _ _ hu.le hz hh
   · exact kTX _ _ hu.le hz hh
   · exact kTR _ _ hu.le hz hh
   · exact kTL _ _ hu.le hz hh
   · exact kTG _ _ hu.le hz hh
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤6:=by omega
   interval_cases x 0
   · exact kUk _ _ hu.le hz hh
   · exact kUe _ _ hu.le hz hh
   · exact kT8 _ _ hu.le hz hh
   · exact kT2 _ _ hu.le hz hh
   · exact kTW _ _ hu.le hz hh
   · exact kTQ _ _ hu.le hz hh
   · exact kTK _ _ hu.le hz hh
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤5:=by omega
   interval_cases x 0
   · exact kUj _ _ hu.le hz hh
   · exact kUd _ _ hu.le hz hh
   · exact kT7 _ _ hu.le hz hh
   · exact kT1 _ _ hu.le hz hh
   · exact kTV _ _ hu.le hz hh
   · exact kTP _ _ hu.le hz hh
end fZ2
end Triple
end aaa.adI
end
end SlopeRows
end
end
section
set_option backward.isDefEq.respectTransparency false
section
noncomputable section
namespace aaa.aap.Affine
open Finset aab
open scoped Classical
variable{a b c d e h i j k l m n p q r s t u v w x y z χ:ℕ}{xs:List Node}
def aQ9(χ:ℕ):Scheme:=((if χ%2=1 then 31 else 30,0,false),false)
theorem hNw(χ:ℕ):abb (aQ9 χ)=1:=by
 unfold abb aQ9
 split_ifs<;>simp_all
structure jX5(χ b u a w z l e c:ℕ):Prop extends Basics (aQ9 χ) b u a w l e where
 abd:∃r:ℕ→ℕ,
  (∑t∈range (w+1),bgm.aaQ a w z b u u t*r t)≤c ∧
   ∀t≤w,Mixed (aQ9 χ) b u a w l e u t (r t)
theorem jYg(h:aa1 (aQ9 χ) b u a w l e i x xs=true)(hu:0<u)(hn:u≠5)
  (hf₁:biF a w z=true)(hf₂:biF (a-b) (w-u) (z-2)=true)
  (hs:fRG (fw5 a w z b u u) w u u 0 i x xs≤c):
  jX5 χ b u a w z l e c:=by
 obtain⟨ha,hc⟩:=aa2 h
 refine⟨ha,bdr u u i x xs,?_,?_⟩
 rw[fRH _ hu (Nat.zero_le _),←range_eq_Ico] at hs
 rw[fxj (biG hf₁) (biG hf₂),fxi,adI.loop_eq]
 exact hs
 intro t ht
 simpa only[bdr,radius,if_neg hn,hNw] using aat ha.positive le_rfl ht hc
def f1C(χ b u a w l e i x:ℕ):List Node→Bool
 | []=>decide (u*w/(6*radius u)≤ i) &&
   (aaX (aQ9 χ) b u a 0 l e i x || aaY (aQ9 χ) b u a 0 l e i x)
 | ⟨j,y⟩ :: xs=>decide (i<j∧x≤y) && aa3 (aQ9 χ) b u a 0 l e i x j y &&
   f1C χ b u a w l e j y xs
theorem jYo(he:0<e)(hk:k≤u*w/(6*radius u))
  (h:f1C χ b u a w l e i x xs=true):
  ∃(s:ℕ) (z:ℚ),k≤s∧z<(march k i x xs:ℚ)+1 ∧
   (aai (aQ9 χ) b u a 0 l e s z∨aaj (aQ9 χ) b u a 0 l e s z):=by
 induction xs generalizing i x with
 | nil=>
  rw[f1C,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at h
  refine⟨i,x,hk.trans h.1,by rw[march];linarith,?_⟩
  exact h.2.imp (aaZ he) (aa0 he)
 | cons p xs ih=>
  rcases p with ⟨j,y⟩
  rw[f1C,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain⟨⟨⟨hi,hx⟩,hj⟩,hh⟩:=h
  rw[march]
  split
  next hkj=>
   rw[aa3,Bool.or_eq_true,Bool.and_eq_true,Bool.and_eq_true] at hj
   rcases hj with h₀|h₁
   · obtain⟨s,z,hk,hz,ho⟩:=aai.segment he hi hx hkj (aaZ he h₀.1) (aaZ he h₀.2)
     exact⟨s,z,hk,hz,Or.inl ho⟩
   obtain⟨s,z,hk,hz,ho⟩:=aaj.segment he hi hx hkj (aa0 he h₁.1) (aa0 he h₁.2)
   exact⟨s,z,hk,hz,Or.inr ho⟩
  exact ih hh
def bmx(χ b u a w l e t r:ℕ):=
 ∃(k:ℕ) (y:ℚ),3*t<4*(k+1)∧y<r+1∧(aai (aQ9 χ) b u a w l e k y∨aaj (aQ9 χ) b u a w l e k y)
def jYp(χ b u a w l e z i x:ℕ)(xs:List Node):=
 decide (aaI u≤fuel (aQ9 χ) b u∧b*a<2130706433∧a≤l∧l<18000000 ∧
  0<e∧w≤a∧w-u≤a-b∧bmw b u a w z) && f1C χ b u z w l e i x xs
theorem jYq(h:jYp χ b u a w l e z i x xs=true):
  Basics (aQ9 χ) b u a w l e∧bmw b u a w z∧f1C χ b u z w l e i x xs=true:=by
 rw[jYp,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨hf,hb,hl,hh,he,ha,ht,hp⟩,hn⟩:=h
 exact⟨⟨hf,hb,hl,hh,he,ha,ht⟩,hp,hn⟩
structure jYd(χ b u a w l e c:ℕ):Prop extends Basics (aQ9 χ) b u a w l e where
 abd:∃z:ℕ,bmw b u a w z∧ ∃r:ℕ→ℕ,
  (∑t∈range (w+1),bev a w b u 3 t*r t)≤c ∧
   ∀t≤w,bmx χ b u z 0 l e t (r t)
theorem jYn(h:jYp χ b 6 a w l e z i x xs=true)
  (hs:fRG (beu.simple a w b 6 3) (2*w/3) 5 9 0 i x xs≤c):
  jYd χ b 6 a w l e c:=by
 obtain⟨ha,hp,hc⟩:=jYq h
 refine⟨ha,z,hp,bdr 5 9 i x xs,?_,?_⟩
 · rw[←h3u,beu.jYD ha.aaS ha.residual,
    fRH _ Dp (Nat.zero_le _),←range_eq_Ico] at hs
   simp_rw [beu.count_eq ha.aaS ha.residual]
   exact hs
 intro t ht
 have hk:3*t/4≤6*w/(6*radius 6):=by rw[show 6*radius 6=6 by decide];omega
 obtain⟨s,y,hs,hy,hO⟩:=jYo ha.positive hk hc
 rw[bdr,show 6*radius 5=12 by decide,show 9*t/12=3*t/4 by omega]
 exact⟨s,y,by omega,hy,hO⟩
end aaa.aap.Affine
end
namespace aaa.adH
open aap
def jX7(b u χ:ℕ):= ∃a w z l d c,Affine.jX5 χ b u a w z l d c ∧
 Tilt.bkc b u a w z w 2 u l d c χ
def jYc(b u χ:ℕ):= ∃a w l d c,Affine.jYd χ b u a w l d c ∧
 Tilt.bkc b u a w w w u u l d c χ
def jX9(b u χ lo hi g:ℕ):=
 ∀h L,h≤890→(131071+h)*b≤L→lo≤L→ L<hi →
  ∃a w z l d c,Affine.jX6.jYd χ b u a w z l d c ∧
   Tilt.bka b u a w z w 1 u l d c χ g L h
theorem jX9.jYr{χ i j g b u a w z l d c:ℕ}
  (card:Affine.jX6.jYd χ b u a w z l d c)
  (cover:Tilt.Coverage b u a w z w 1 u l d c χ i j g g):
  jX9 b u χ i j g:=by
 intro h L hh hd hi hj
 exact⟨a,w,z,l,d,c,card,cover h L g hh hd hi hj le_rfl le_rfl⟩
theorem jX9.join{χ i j k g b u:ℕ}
  (a:jX9 b u χ i j g)(c:jX9 b u χ j k g):
  jX9 b u χ i k g:=by
 intro h L hh hd hi hk
 rcases lt_or_ge L j with hj | hj
 · exact a h L hh hd hi hj
 · exact c h L hh hd hj hk
def jX8(b u χ:ℕ):=
 ∀g≤u,jX9 b u χ (131071*b) ((b+u)*178276+1) g
def jYb(b u χ lo hi g:ℕ):=
 ∀h L,h≤890→(131071+h)*b≤L→lo≤L→ L<hi →
  ∃a w l d c,Affine.jYd χ b u a w l d c ∧
   Tilt.bka b u a w w w u u l d c χ g L h
theorem jYb.jYr{χ i j g b u a w l d c:ℕ}
  (card:Affine.jYd χ b u a w l d c)
  (cover:Tilt.Coverage b u a w w w u u l d c χ i j g g):
  jYb b u χ i j g:=by
 intro h L hh hd hi hj
 exact⟨a,w,l,d,c,card,cover h L g hh hd hi hj le_rfl le_rfl⟩
theorem jYb.join{χ i j k g b u:ℕ}
  (a:jYb b u χ i j g)(c:jYb b u χ j k g):
  jYb b u χ i k g:=by
 intro h L hh hd hi hk
 rcases lt_or_ge L j with hj | hj
 · exact a h L hh hd hi hj
 · exact c h L hh hd hj hk
def jYa(b u χ:ℕ):=
 ∀g≤u,jYb b u χ (131071*b) ((b+u)*178276+1) g
end aaa.adH
noncomputable section
namespace aaa.adH
variable{ξ χ:ℕ}
open aaa.adI abk.Geometry.anM MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ L₀ t₀ r₀ L₁:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{L₀ L₁ t₀:ℕ}
open aab
variable{P S U:ahJ k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:ahJ k →ₗ[k] ahJ k}
local notation "LC" => Polynomial.C (R:=ahI k)
local notation "LV" => (Polynomial.X : ahJ k)
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
open aae abk.Geometry abk.agR
variable{L:Type} [Field L][Algebra E L]{φ:MvPolynomial Coord E →ₐ[E] L}
variable{bdr:ℕ→ℕ}
variable[Fintype ι][CharP k 2130706433]
theorem jYi(hh:Raw.Atom R H)(hD:0<D.natDegree)
  (hZ:bgm.bgp H=2)(hQ:aeA H≤r₀)(hp₀:w-Raw.index H≤q₀-r₀)(hS:aTw H≤L₁)
  (hs:aTw H=L₁∨a-H.totalDegree+(w-Raw.index H)≤L₀-L₁)
  (hp:∀P∈bgs k l a w z q₀ L₀,π P∈bgs k l a w z q₀ L₀)
  (hf:∀i,ajj (pin i) (msg i) H (μ i))(hc:Fintype.card ι=262144)
  (bal:jYe χ H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
   D.natDegree L₁ (L₀-L₁) (a-H.totalDegree+(w-Raw.index H)) μ)
  (hφ:principal φ (toE H))
  (hM:Flexible χ ξ H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
   D.natDegree l a w z q₀ L₀ 2 r₀ L₁ m e δ c)
  (ht: ∑t∈range (w+1),
   bgm.aaQ a w z H.totalDegree (Raw.index H) (width (toE H)) t*bdr t≤c):
  ∃t≤w,∃y∈ajy φ pin msg (fun i=>f0m m e ξ (μ i)) H D π l a w
   (131071+D.natDegree)
   (ajr (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a)
   (bdr t),y∈afq φ l a w (t+1)∧y≠0:=by
 have hh':=bgr.mpr (show H.totalDegree≤H.totalDegree ∧
  Raw.index H≤Raw.index H∧bgm.bgp H≤2∧aeA H≤r₀∧aTw H≤L₁ from ⟨le_rfl,le_rfl,hZ.le,hQ,hS⟩)
 have h₁:=hPl hh hD hM.aaR hM.root hM.adu hh' hp hf hc hM.ajs bal hM.whole hM.extra
 have hr (t:ℕ):=bgm.biu hφ (ajp hh.prime.ne_zero)
  ((ajn _).le.trans hM.ajs.size) ((ajo _).le.trans hM.ajs.width)
  ((bgm.bhY H).trans hZ) hM.ajs.cap l t
 simp_rw [ajn,ajo] at hr
 obtain⟨t,hw,y,hy,hs,hn⟩:=bgu (ajw hφ hh) (Or.inl hZ) (Or.inr hp₀) hs bgw
  (bgm.biw φ l a w z) (bgm.biv φ l a w z)
  (fun _=>bgm.bis) (fun t _=>hr t)
  (fun P hP=>bgm.bir φ (afg le_rfl (fun _ h=>(aag.bio.mp (bio.mp (bgv h)).1).1) (bgw hP))) ht h₁
 refine⟨t,hw,y,?_,bgm.bix φ hs,hn⟩
 refine Submodule.span_mono (Set.image_mono ?_) hy
 intro P h
 exact⟨bgx h.1,h.2⟩
theorem jYj(hh:Raw.Atom R H)(hD:0<D.natDegree)
  (hZ:bgm.bgp H≤t₀)(hz₀:w-Raw.index H≤z-t₀)(hQ:aeA H≤r₀)(hp₀:w-Raw.index H≤q₀-r₀)(hS:aTw H≤L₁)
  (hs:aTw H=L₁∨a-H.totalDegree+(w-Raw.index H)≤L₀-L₁)
  (hp:∀P∈bgs k l a w z q₀ L₀,π P∈bgs k l a w z q₀ L₀)
  (hf:∀i,ajj (pin i) (msg i) H (μ i))(hc:Fintype.card ι=262144)
  (bal:jYe χ H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
   D.natDegree L₁ (L₀-L₁) (a-H.totalDegree+(w-Raw.index H)) μ)
  (hφ:principal φ (toE H))
  (hM:Flexible χ ξ H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
   D.natDegree l a w z q₀ L₀ t₀ r₀ L₁ m e δ c)
  (ht: ∑t∈range (w+1),
   bev a w H.totalDegree (Raw.index H) (bet (toE H)) t*bdr t≤c):
  ∃t≤w,∃y∈ajy φ pin msg (fun i=>f0m m e ξ (μ i)) H D π l a w
   (131071+D.natDegree)
   (ajr (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a)
   (bdr t),y∈bem φ l a w (t+1)∧y≠0:=by
 have hh':=bgr.mpr (show H.totalDegree≤H.totalDegree ∧
  Raw.index H≤Raw.index H∧bgm.bgp H≤t₀∧aeA H≤r₀∧aTw H≤L₁ from ⟨le_rfl,le_rfl,hZ,hQ,hS⟩)
 have h₁:=hPl hh hD hM.aaR hM.root hM.adu hh' hp hf hc hM.ajs bal hM.whole hM.extra
 have hr (t:ℕ):=beE hφ (ajp hh.prime.ne_zero)
  ((ajn _).le.trans hM.ajs.size) ((ajo _).le.trans hM.ajs.width) l t
 simp_rw [ajn,ajo] at hr
 obtain⟨t,hw,y,hy,hs,hn⟩:=bgu (ajw hφ hh) (Or.inr hz₀) (Or.inr hp₀) hs bgw
  (beG φ l a w) (beF φ l a w)
  (fun _=>beD) (fun t _=>hr t)
  (fun P hP=>beB φ (bgt (afg le_rfl bgv (bgw hP)))) ht h₁
 refine⟨t,hw,y,?_,hs,hn⟩
 refine Submodule.span_mono (Set.image_mono ?_) hy
 intro P h
 exact⟨bgx h.1,h.2⟩
end aaa.adH
end
noncomputable section
namespace aaa.aap
section
open aaf
open Gauge
open abm
open Finset Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:abn Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial abk.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{w₁ w₂:Coord→ℕ}{w w':ℕ}{B₀:Box Coord}
open abk.Protocol
open aeP aae
variable{ι:Coord}{ν:Coord →₀ ℕ}
variable{d₀:Derivation ℤ E E}{D₀ δ₀ η₀:Derivation ℤ Φ Φ}
variable{family:Family}{J:K→ Coord→E}{I₀:Finset K}{ξ:K →+* E}
  {B₁:Box Coord}{u₀:E}{b₀ u₁:ℕ}{r₁:aeQ}{basis:family.Basis}
open aaq
variable{k₀:Type} [Field k₀][Algebra (Polynomial k₀) E]
 [IsFractionRing (Polynomial k₀) E][Infinite E][CharP E 2130706433]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k₀) E)
variable{χ:ℕ}
theorem jYA(hh:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:aaP b u₁<I₀.card)(hgate:aaI u₁≤a4T b u₁)
  (hinc:Affine.budget (Affine.aQ9 χ) b u₁<I₀.card)(hx:aaI u₁≤Affine.fuel (Affine.aQ9 χ) b u₁)
  (hp:core b u₁)(hr:aeU k₀ H)
  (hm:u₁=5→ pderiv 2 (pderiv 3 H)≠0)
  (hφ:aab.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈aab.afq φ l a w (n+1))
  (hsmall:b*a<2130706433)(hl:l<18000000)
  (hμ:0<μ)(hk:(k:ℚ)<τ)(hτ:τ≤l)
  (hu:aab.width H*n<6*Affine.abb (Affine.aQ9 χ)*(k+1))
  (hslant:∀z∈aeZ H J I₀,afy φ (J z) μ τ (algebraMap E Φ (afd E (ρ z))) h):
  1000000*((Affine.fuel (Affine.aQ9 χ) b u₁:ℚ)+18)<shared l k μ τ (agx b u₁ a w)
   (agx b u₁ (b-1) (u₁-2)):=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 have hsep:φ (pderiv 3 H)≠0:=fun he=>
  afh hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
 obtain⟨δ,hd⟩:=afb hφ hf g.d
 obtain⟨B,v,hB,hSet⟩:=regular hh g hn hgate hp hr hφ hf
 have hv:Plane.Multiplicity φ δ (Affine.abb (Affine.aQ9 χ)):=by
  rw[Affine.hNw]
  exact Plane.single φ δ
 have hb:H.totalDegree<2130706433:=hh.degree.le.trans_lt (hh.small.trans_lt Dp)
 rw[←hh.degree] at hsmall
 have hguard:=Plane.ae8 hφ hf hsep hd hb hsmall hv hu h₀ hroof
 obtain⟨_,_,hu₀,_,_,_,hs,ht,_⟩:=aay hp
 let ζ:K →+* E:=(afd E).comp ρ
 have hz:∀z,g.d (ζ z)=0:=fun _=>g.properties.deriv.constant _
 have hsum:=hSet.ae1 hf hd ζ.injective hz
  (fun z he=>g.jets.aeW z (hh.inside (mem_filter.mp he).1))
  le_rfl (show u₁-3+1≤u₁-2 by omega) h₀ hroof (hl.trans Dp) hμ hk hτ hguard
  hslant
 rw[hB.a5c,hB.a5c] at hsum
 exact lt_of_lt_of_le (Affine.ae0 hh g hinc hx).1 hsum
theorem jYz(hh:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:aaP b u₁<I₀.card)(hgate:aaI u₁≤a4T b u₁)
  (hinc:Affine.budget (Affine.aQ9 χ) b u₁<I₀.card)(hx:aaI u₁≤Affine.fuel (Affine.aQ9 χ) b u₁)
  (hp:core b u₁)(hr:aeU k₀ H)
  (hm:u₁=5→ pderiv 2 (pderiv 3 H)≠0)
  (hφ:aab.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈aab.afq φ l a w (n+1))
  (hsmall:b*a<2130706433)(hl:l<18000000)
  (hμ:0<μ)(hk₀:0<k)(hk:(k:ℚ)<τ)(hτ:τ≤l)
  (hu:aab.width H*n<6*Affine.abb (Affine.aQ9 χ)*(k+1))
  (hslant:∀z∈aeZ H J I₀,afy φ (J z) μ τ (algebraMap E Φ (afd E (ρ z))) h):
  1000000*((Affine.fuel (Affine.aQ9 χ) b u₁:ℚ)+18)<aa6 l k μ τ (agx b u₁ a w)
   (agx b u₁ (b-1) (u₁-2)):=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 have hsep:φ (pderiv 3 H)≠0:=fun he=>
  afh hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
 obtain⟨δ,hd⟩:=afb hφ hf g.d
 obtain⟨B,v,hB,hSet⟩:=regular hh g hn hgate hp hr hφ hf
 have hv:Plane.Multiplicity φ δ (Affine.abb (Affine.aQ9 χ)):=by
  rw[Affine.hNw]
  exact Plane.single φ δ
 have hb:H.totalDegree<2130706433:=hh.degree.le.trans_lt (hh.small.trans_lt Dp)
 rw[←hh.degree] at hsmall
 have hguard:=Plane.ae8 hφ hf hsep hd hb hsmall hv hu h₀ hroof
 obtain⟨_,_,hu₀,_,_,_,hs,ht,_⟩:=aay hp
 let ζ:K →+* E:=(afd E).comp ρ
 have hz:∀z,g.d (ζ z)=0:=fun _=>g.properties.deriv.constant _
 have hsum:=hSet.ae3 hf hd ζ.injective hz
  (fun z he=>g.jets.aeW z (hh.inside (mem_filter.mp he).1))
  le_rfl (show u₁-3+1≤u₁-2 by omega) h₀ hroof (hl.trans Dp) hμ hk₀ hk hτ hguard
  hslant
 rw[hB.a5c,hB.a5c] at hsum
 exact lt_of_lt_of_le (Affine.ae0 hh g hinc hx).1 hsum
theorem jYu(hh:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:aaP b u₁<I₀.card)(hgate:aaI u₁≤a4T b u₁)
  (hinc:Affine.budget (Affine.aQ9 χ) b u₁<I₀.card)(hp:core b u₁)(hr:aeU k₀ H)
  (hm:u₁=5→ pderiv 2 (pderiv 3 H)≠0)
  (hφ:aab.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈aab.afq φ l a w (n+1))
  (page:Affine.Basics (Affine.aQ9 χ) b u₁ a w l e)
  (hs:Affine.Mixed (Affine.aQ9 χ) b u₁ a w l e (aab.width H) n r)
  (hd:d≤890)(he:e≤m)
  (ht:∀z∈aeZ H J I₀,∀i j:ℕ,47205*j+d*i≤r→aaN u₁*j≤m →
   h∈aeV.afM φ (J z) (algebraMap E Φ (afd E (ρ z))) i (j+1)):
  False:=by
 rcases hs with hs | hs
 · obtain⟨k,y,hu,hy,ho⟩:=hs
   obtain⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,ad3⟩:=ho.slope page.positive
   refine(ad3.abe hp page.bound hμ hk).not_gt
    (jYA hh g hn hgate hinc page.floor hp hr hm hφ hf ρ h₀ hroof page.small page.bound
     hμ hk hτ hu ?_)
   intro z hz i j hij
   have h₁:0<κ:=lt_of_lt_of_le (by norm_num) hκ
   have h₂:(d:ℚ)≤κ*μ:=by rw[←ha];exact_mod_cast hd
   have h₃:κ*(μ*τ)<r+1:=hb.trans_lt hy
   have h₄:aaN u₁*(μ*τ)≤m:=hc.trans (Nat.cast_le.mpr he)
   obtain⟨h₅,h₆⟩:=Gauge.afx h₁ (by exact_mod_cast hκ:(47205:ℕ)≤κ)
    h₂ hμ.le h₃ h₄ hij
   exact ht z hz i j h₅ h₆
 · obtain⟨k,y,hu,hy,ho⟩:=hs
   obtain⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,ad3⟩:=ho.slope page.positive
   have hk₀:0<k:=by exact_mod_cast ho.step
   refine(ad3.abe hp page.bound hμ hk₀ hk).not_gt
    (jYz hh g hn hgate hinc page.floor hp hr hm hφ hf ρ h₀ hroof page.small page.bound
     hμ hk₀ hk hτ hu ?_)
   intro z hz i j hij
   have h₁:0<κ:=lt_of_lt_of_le (by norm_num) hκ
   have h₂:(d:ℚ)≤κ*μ:=by rw[←ha];exact_mod_cast hd
   have h₃:κ*(μ*τ)<r+1:=hb.trans_lt hy
   have h₄:aaN u₁*(μ*τ)≤m:=hc.trans (Nat.cast_le.mpr he)
   obtain⟨h₅,h₆⟩:=Gauge.afx h₁ (by exact_mod_cast hκ:(47205:ℕ)≤κ)
    h₂ hμ.le h₃ h₄ hij
   exact ht z hz i j h₅ h₆
theorem jYB(hh:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:aaP b u₁<I₀.card)(hgate:aaI u₁≤a4T b u₁)
  (hinc:Affine.budget (Affine.aQ9 χ) b u₁<I₀.card)(hx:aaI u₁≤Affine.fuel (Affine.aQ9 χ) b u₁)
  (hp:core b u₁)(hr:aeU k₀ H)
  {z₀:ℕ}(bmB:bmw b u₁ a w z₀)
  (htop:bgm.bgp H≤1)(hm:pderiv 2 (pderiv 3 H)≠0)
  (hφ:aab.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈aab.bem φ l a w (n+1))
  (hsmall:b*a<2130706433)(hl:l<18000000)
  (hμ:0<μ)(hk:(k:ℚ)<τ)(hτ:τ≤l)
  (hu:aab.bet H*n<2*2*(k+1))
  (hslant:∀z∈aeZ H J I₀,afy φ (J z) μ τ (algebraMap E Φ (afd E (ρ z))) h):
  1000000*((Affine.fuel (Affine.aQ9 χ) b u₁:ℚ)+18)<shared l k μ τ (agx b u₁ z₀ 0)
   (agx b u₁ (b-1) (u₁-2)):=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 have hsep:φ (pderiv 3 H)≠0:=fun he=>
  afh hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
 obtain⟨δ,hd⟩:=afb hφ hf g.d
 obtain⟨B,v,hB,hSet⟩:=bmz hh g hn hgate hp hr bmB.1 htop hφ hf
 have hv:Plane.Multiplicity φ δ 2:=Plane.bmA hφ hf hsep hd htop hm
 have hb:H.totalDegree<2130706433:=hh.degree.le.trans_lt (hh.small.trans_lt Dp)
 rw[←hh.degree] at hsmall
 have hguard:=Plane.bej hφ hf hsep hd hb hsmall hv hu h₀ hroof
 obtain⟨_,_,hu₀,_,_,_,hs,ht,_⟩:=aay hp
 let ζ:K →+* E:=(afd E).comp ρ
 have hz:∀z,g.d (ζ z)=0:=fun _=>g.properties.deriv.constant _
 have hsum:=hSet.ae1 hf hd ζ.injective hz
  (fun z he=>g.jets.aeW z (hh.inside (mem_filter.mp he).1))
  le_rfl (show u₁-3+1≤u₁-2 by omega) h₀ (Plane.bei hroof) (hl.trans Dp) hμ hk hτ hguard
  hslant
 have hA:=bmy hp hB bmB.2.1
 have hC:=bmy hp hB bmB.2.2
 refine lt_of_lt_of_le (Affine.ae0 hh g hinc hx).1 (hsum.trans ?_)
 have hτ₀:=lt_of_le_of_lt (Nat.cast_nonneg k) hk
 have hτ₁:=sub_pos.mpr hk
 unfold shared
 gcongr
theorem jYC(hh:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:aaP b u₁<I₀.card)(hgate:aaI u₁≤a4T b u₁)
  (hinc:Affine.budget (Affine.aQ9 χ) b u₁<I₀.card)(hx:aaI u₁≤Affine.fuel (Affine.aQ9 χ) b u₁)
  (hp:core b u₁)(hr:aeU k₀ H)
  {z₀:ℕ}(bmB:bmw b u₁ a w z₀)
  (htop:bgm.bgp H≤1)(hm:pderiv 2 (pderiv 3 H)≠0)
  (hφ:aab.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈aab.bem φ l a w (n+1))
  (hsmall:b*a<2130706433)(hl:l<18000000)
  (hμ:0<μ)(hk₀:0<k)(hk:(k:ℚ)<τ)(hτ:τ≤l)
  (hu:aab.bet H*n<2*2*(k+1))
  (hslant:∀z∈aeZ H J I₀,afy φ (J z) μ τ (algebraMap E Φ (afd E (ρ z))) h):
  1000000*((Affine.fuel (Affine.aQ9 χ) b u₁:ℚ)+18)<aa6 l k μ τ (agx b u₁ z₀ 0)
   (agx b u₁ (b-1) (u₁-2)):=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 have hsep:φ (pderiv 3 H)≠0:=fun he=>
  afh hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
 obtain⟨δ,hd⟩:=afb hφ hf g.d
 obtain⟨B,v,hB,hSet⟩:=bmz hh g hn hgate hp hr bmB.1 htop hφ hf
 have hv:Plane.Multiplicity φ δ 2:=Plane.bmA hφ hf hsep hd htop hm
 have hb:H.totalDegree<2130706433:=hh.degree.le.trans_lt (hh.small.trans_lt Dp)
 rw[←hh.degree] at hsmall
 have hguard:=Plane.bej hφ hf hsep hd hb hsmall hv hu h₀ hroof
 obtain⟨_,_,hu₀,_,_,_,hs,ht,_⟩:=aay hp
 let ζ:K →+* E:=(afd E).comp ρ
 have hz:∀z,g.d (ζ z)=0:=fun _=>g.properties.deriv.constant _
 have hsum:=hSet.ae3 hf hd ζ.injective hz
  (fun z he=>g.jets.aeW z (hh.inside (mem_filter.mp he).1))
  le_rfl (show u₁-3+1≤u₁-2 by omega) h₀ (Plane.bei hroof) (hl.trans Dp) hμ hk₀ hk hτ hguard
  hslant
 have hA:=bmy hp hB bmB.2.1
 have hC:=bmy hp hB bmB.2.2
 refine lt_of_lt_of_le (Affine.ae0 hh g hinc hx).1 (hsum.trans ?_)
 have hτ₀:=lt_of_le_of_lt (Nat.cast_nonneg k) hk
 have hτ₁:=sub_pos.mpr hk
 have hW:=aa8 μ hτ₀ (by exact_mod_cast hk₀:(0:ℚ)<k)
 unfold aa6
 gcongr
theorem jYv(hh:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:aaP b u₁<I₀.card)(hgate:aaI u₁≤a4T b u₁)
  (hinc:Affine.budget (Affine.aQ9 χ) b u₁<I₀.card)(hp:core b u₁)(hr:aeU k₀ H)
  {z₀:ℕ}(bmB:bmw b u₁ a w z₀)
  (htop:bgm.bgp H≤1)(hm:pderiv 2 (pderiv 3 H)≠0)(hW:aab.bet H=3)
  (hφ:aab.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈aab.bem φ l a w (n+1))
  (page:Affine.Basics (Affine.aQ9 χ) b u₁ a w l e)
  (hs:Affine.bmx χ b u₁ z₀ 0 l e n r)
  (hd:d≤890)(he:e≤m)
  (ht:∀z∈aeZ H J I₀,∀i j:ℕ,47205*j+d*i≤r→aaN u₁*j≤m →
   h∈aeV.afM φ (J z) (algebraMap E Φ (afd E (ρ z))) i (j+1)):
  False:=by
 obtain⟨k,y,hu,hy,ho|ho⟩:=hs
 · rw[←hW] at hu
   obtain⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,ad3⟩:=ho.slope page.positive
   refine(ad3.abe hp page.bound hμ hk).not_gt
    (jYB hh g hn hgate hinc page.floor hp hr bmB htop hm hφ hf ρ h₀ hroof page.small page.bound
     hμ hk hτ hu ?_)
   intro z hz i j hij
   have h₁:0<κ:=lt_of_lt_of_le (by norm_num) hκ
   have h₂:(d:ℚ)≤κ*μ:=by rw[←ha];exact_mod_cast hd
   have h₃:κ*(μ*τ)<r+1:=hb.trans_lt hy
   have h₄:aaN u₁*(μ*τ)≤m:=hc.trans (Nat.cast_le.mpr he)
   obtain⟨h₅,h₆⟩:=Gauge.afx h₁ (by exact_mod_cast hκ:(47205:ℕ)≤κ)
    h₂ hμ.le h₃ h₄ hij
   exact ht z hz i j h₅ h₆
 · rw[←hW] at hu
   obtain⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,ad3⟩:=ho.slope page.positive
   have hk₀:0<k:=by exact_mod_cast ho.step
   refine(ad3.abe hp page.bound hμ hk₀ hk).not_gt
    (jYC hh g hn hgate hinc page.floor hp hr bmB htop hm hφ hf ρ h₀ hroof page.small page.bound
     hμ hk₀ hk hτ hu ?_)
   intro z hz i j hij
   have h₁:0<κ:=lt_of_lt_of_le (by norm_num) hκ
   have h₂:(d:ℚ)≤κ*μ:=by rw[←ha];exact_mod_cast hd
   have h₃:κ*(μ*τ)<r+1:=hb.trans_lt hy
   have h₄:aaN u₁*(μ*τ)≤m:=hc.trans (Nat.cast_le.mpr he)
   obtain⟨h₅,h₆⟩:=Gauge.afx h₁ (by exact_mod_cast hκ:(47205:ℕ)≤κ)
    h₂ hμ.le h₃ h₄ hij
   exact ht z hz i j h₅ h₆
end
section
open Finset
open scoped Classical
variable{a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module abk.Geometry abk.agR
open aeP Raw aae adI aab aaq
open ProximityPrize.Benchmark abk.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:ahI k}{D:Polynomial k}{S:ajz k}{δ γ:ℕ}
 {μ:I→ℕ}{J:Finset I}{P:Polynomial k}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => ajD E ρ fam
open bgm adH
open aaa.adI.Triple
section
variable{ι:Type}{pin msg:ι→k}{μ:ι→ℕ} [Fintype ι]
theorem jYF(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hp:∀i,ajj (pin i) (msg i) H (μ i))
  (hb:H.totalDegree=b)(hu:Raw.index H=u)(hs:b+j≤aTw H)
  (hl:1≤b)(hm:b< m+j)(d:ℕ):
  262144+(b+j-u)*d≤(∑i,(m-μ i))+altitude d H:=by
 have hn:H≠0:=by intro h;rw[h,totalDegree_zero] at hb;omega
 obtain⟨x,hx,he⟩:=H.support.exists_mem_eq_sup (support_nonempty.mpr hn)
  (fun y=>Finsupp.weight slope y)
 have ht:Finsupp.weight slope x=aTw H:=he.symm
 have ha:x.degree≤b:=(le_totalDegree hx).trans hb.le
 have hw:ord x≤Raw.index H:=Finset.le_sup (f:=fun x:Shape=>ord x) hx
 have hz:=ht
 rw[aei,adW] at hz
 have he':=adW x
 rw[ad8] at hw
 rw[Nat.mul_comm]
 exact(Nat.add_le_add_left (Nat.mul_le_mul_left d (by omega:b+j-u≤x.degree)) _).trans
  (bgz hi hc hp hx ht (by omega:x 0< m) _)
end
theorem Trace.jYH(τ:Trace ρ fam D S)(g:bgO ρ fam R E)
  (hh:aTz fam jets R H)(hi:Raw.index H=6∨Raw.index H=7):
  ∃χ:ℕ,(χ=30+2*(Raw.index H-6)∨χ=31+2*(Raw.index H-6)) ∧
   Affine.budget (Affine.aQ9 χ) H.totalDegree (Raw.index H)<(akt fam jets H).card ∧
   (χ%2=1→ ∃z∈fam.aaR,eval (jets z) (toE H)≠0):=by
 by_cases hg:∃z∈fam.aaR,eval (jets z) (toE H)≠0
 · refine⟨31+2*(Raw.index H-6),Or.inr rfl,?_,fun _=>hg⟩
   have he:(31+2*(Raw.index H-6))%2=1:=by omega
   simpa only[Affine.budget,Affine.aQ9,he,if_true,show 30≤31 by decide] using hh.aaS
 refine⟨30+2*(Raw.index H-6),Or.inl rfl,?_,by omega⟩
 have he:(30+2*(Raw.index H-6))%2≠1:=by omega
 have hv:264939999999999998<(akt fam jets H).card:=by
  push Not at hg
  refine lt_of_lt_of_le (show 264939999999999998<fam.aaR.card by
   rw[←g.seed.count];decide) (Finset.card_le_card ?_)
  intro z hz
  exact mem_filter.mpr ⟨hz,hg z hz⟩
 simpa only[Affine.budget,Affine.aQ9,if_neg he,show 30≤30 by decide,if_true,if_neg (show(30:ℕ)≠31 by decide)] using hv
theorem Trace.jYG{χ L₀ L₁ y:ℕ}(τ:Trace ρ fam D S)
  (hi:Raw.index H=6∨Raw.index H=7)(hb:8≤H.totalDegree)
  (hm:χ=30+2*(Raw.index H-6)∨χ=31+2*(Raw.index H-6))
  (hg:χ%2=1→ ∃z∈fam.aaR,eval (jets z) (toE H)≠0)
  (hp:∀i,ajj (aSW ρ i) (word ρ fam i) H (μ i))
  (hs:aTw H=L₁∨y≤L₀-L₁)
  (hlin:Raw.index H=6→H.totalDegree≤11→ bgm.bgp H≤1:=by omega):
  jYe χ H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
   D.natDegree L₁ (L₀-L₁) y μ:=by
 refine⟨?_,by
  intro hχ hb₁
  have hu:Raw.index H=6:=by omega
  have ht:=hlin hu hb₁.le
  have hb':H.totalDegree≤16:=by omega
  have hd:131071≤131071+D.natDegree:=by omega
  by_cases he:aaa.adI.Triple.fZ2.bd5 H%2=0
  · have a:=aaa.adI.Triple.fZ2.jYs (aTl ρ) IRSProfile.card_index hp hu ht hb' he hd
    have b:=aaa.adI.Triple.fZ2.jYy (aTl ρ) IRSProfile.card_index hp hu ht hb' hd
    simpa only[Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using Nat.add_le_add b a
  have a:=aaa.adI.Triple.fZ2.jYx (aTl ρ) IRSProfile.card_index hp hu ht hb' hd
  have ho:aaa.adI.Triple.fZ2.bd5 H%2=1:=by omega
  have b:=aaa.adI.Triple.fZ2.jYt (aTl ρ) IRSProfile.card_index hp hu ht hb' ho hd
  simpa only[Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using Nat.add_le_add b a⟩
 intro M
 have hu:(if χ≤31 then 6 else 7)=Raw.index H:=by split<;>omega
 rw[adH.amv,if_pos (by omega:χ<100),adH.jYf,if_neg (show ¬χ<10 by omega),if_pos (show 30≤χ by omega),hLp]
 try dsimp only
 rw[hu,max_le_iff,max_le_iff,max_le_iff]
 have hv:∀n:ℕ,1≤n→n≤(if L₀-L₁<y then L₁-H.totalDegree else 0) →
   H.totalDegree+n≤aTw H:=by
  intro n hn hn'
  split at hn'<;>omega
 generalize (if L₀-L₁<y then L₁-H.totalDegree else 0)=G at hv ⊢
 refine⟨?_,?_,?_,?_⟩
 · split
   next h=>
    obtain⟨h₆,h₁⟩:=h
    split_ifs with h₇ h₈ h₉
    · subst M
      exact aaa.adI.Triple.fZ2.jYw (aTl ρ) IRSProfile.card_index hp h₆
       (hlin h₆ h₁) (by omega) (by omega)
    · subst M
      exact aaa.adI.Triple.fZ2.jYx (aTl ρ) IRSProfile.card_index hp h₆
       (hlin h₆ h₁) (by omega) (by omega)
    · subst M
      exact aaa.adI.Triple.fZ2.jYy (aTl ρ) IRSProfile.card_index hp h₆
       (hlin h₆ h₁) (by omega) (by omega)
    exact Nat.zero_le _
   exact Nat.zero_le _
 · split
   next ht=>
    obtain⟨z,hz,hz'⟩:=hg ht
    obtain⟨J,hc,hs'⟩:=aTj ρ fam hz
    exact adH.cfy (aTl ρ) ((Polynomial.natDegree_map_le ..).trans (τ.fits z hz))
     hs' hc hp (fun he=>hz' (aK2.mpr he)) M
   exact Nat.zero_le _
 · split
   next h=>
    have hin:=jYF (m:=M) (j:=G) (aTl ρ) IRSProfile.card_index hp rfl rfl
     (hv G (by omega) le_rfl) (by omega) h.2 (131071+D.natDegree)
    exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_add_right ..)) _) hin
   exact Nat.zero_le _
 · split
   next h=>
    have hin:=jYE (m:=M) (aTl ρ) IRSProfile.card_index hp rfl h.1
     (hv 4 Dp h.2.1) hb h.2.2.1 h.2.2.2 (131071+D.natDegree) (by have:=τ.anE;omega)
    rw[Nat.mul_comm (H.totalDegree-1)]
    exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_add_right ..)) _) hin
   exact Nat.zero_le _
theorem Trace.jYl{χ:ℕ}(τ:Trace ρ fam D S)(g:bgO ρ fam R E)
  (hh:aTz fam jets R H)(hu:Raw.index H≤12)
  (hq:aab.width (toE H)=Raw.index H)(htop:bgm.bgp H=2)
  (hi:Raw.index H=6∨Raw.index H=7)(hb:8≤H.totalDegree)
  (hgate:aaI (Raw.index H)≤a4T H.totalDegree (Raw.index H))
  (hm:χ=30+2*(Raw.index H-6)∨χ=31+2*(Raw.index H-6))
  (hinc:Affine.budget (Affine.aQ9 χ) H.totalDegree (Raw.index H)<(akt fam jets H).card)
  (hg:χ%2=1→ ∃z∈fam.aaR,eval (jets z) (toE H)≠0)
  (hp:adH.jX7 H.totalDegree (Raw.index H) χ)
  (hbig:Raw.index H=6→12≤H.totalDegree:=by omega):False:=by
 let d:=131071+D.natDegree
 have hd:d≤131961:=(Nat.add_le_add_left τ.anE 131071).trans Dp
 have hL:altitude d H≤(H.totalDegree+Raw.index H)*178276:=by
  by_contra! he
  exact hh.high.not_ge (bgO.aTt hh.toRich g he.le hd τ.fits).le
 obtain⟨a,w,z₀,l,d₀,c,p,hfund⟩:=hp
 obtain⟨L₀,L₁,m,e,δ,ξ,hS,hS',he,hopt,hallow,hF⟩:=adH.Tilt.bhZ hfund
  τ.anE (aFu d hh.prime.ne_zero) hL H rfl rfl
 have hξ:ξ=0:=by omega
 subst ξ
 simp only[Nat.mul_zero,Nat.add_zero] at he
 obtain⟨r,hr,hs⟩:=p.abd
 have hr': ∑t∈range (w+1),bgm.aaQ a w z₀ H.totalDegree (Raw.index H) (aab.width (toE H)) t*r t≤c:=by
  rw[hq];exact hr
 obtain⟨L,hL',hAL,φ,hφ,hf⟩:=field hh.full.prime
 choose μ hμ using fun i=>aIG hh.toAtom (aSW ρ i) (word ρ fam i)
 obtain⟨n,hn,y,hy,hroof,h₀⟩:=adH.jYi hh.toAtom τ.positive htop (adH.bh5 H).2 le_rfl hS hS'
  (bdr:=r) (π:=S.swap l) (fun P hv=>adH.bic S P hv) hμ IRSProfile.card_index
   (τ.jYG hi hb hm hg hμ hS') hφ hF hr'
 have hoff:(fun i=>f0m m e 0 (μ i))=fun i=>m-e*μ i:=by
  funext i
  simp[f0m,aeV.f0B]
 rw[hoff] at hy
 obtain⟨table⟩:=g.table
 exact jYu (χ:=χ) hh.full table hh.aaS hgate hinc hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
  ρ h₀ hroof p.toBasics (by rw[hq];exact hs n hn) τ.anE he
  (fun z hz i j h₁ h₂=>τ.a5E hh hu hμ hφ hallow hy hz h₁ h₂)
theorem Trace.aIa{χ:ℕ}(τ:Trace ρ fam D S)(g:bgO ρ fam R E)
  (hh:aTz fam jets R H)(hu:Raw.index H≤12)
  (hu₆:Raw.index H=6)(htop:bgm.bgp (toE H)≤1)
  (hmix:pderiv 2 (pderiv 3 (toE H))≠0)
  (hi:Raw.index H=6∨Raw.index H=7)(hb:8≤H.totalDegree)
  (hgate:aaI (Raw.index H)≤a4T H.totalDegree (Raw.index H))
  (hm:χ=30+2*(Raw.index H-6)∨χ=31+2*(Raw.index H-6))
  (hinc:Affine.budget (Affine.aQ9 χ) H.totalDegree (Raw.index H)<(akt fam jets H).card)
  (hg:χ%2=1→ ∃z∈fam.aaR,eval (jets z) (toE H)≠0)
  (hp:adH.jYc H.totalDegree (Raw.index H) χ):False:=by
 let d:=131071+D.natDegree
 have hd:d≤131961:=(Nat.add_le_add_left τ.anE 131071).trans Dp
 have hL:altitude d H≤(H.totalDegree+Raw.index H)*178276:=by
  by_contra! he
  exact hh.high.not_ge (bgO.aTt hh.toRich g he.le hd τ.fits).le
 obtain⟨a,w,l,d₀,c,p,hfund⟩:=hp
 obtain⟨L₀,L₁,m,e,δ,ξ,hS,hS',he,hopt,hallow,hF⟩:=adH.Tilt.bhZ hfund
  τ.anE (aFu d hh.prime.ne_zero) hL H rfl rfl
 have hξ:ξ=0:=by omega
 subst ξ
 simp only[Nat.mul_zero,Nat.add_zero] at he
 have hq:aab.bet (toE H)≤3:=by
  refine abk.agR.agS.mpr fun x hx=> ?_
  have h₁:adI.ord x≤6:=(abk.agR.agZ Fin.val (toE H) _ hx).trans
   (hh.full.index.le.trans hu₆.le)
  have h₂:Finsupp.weight bgm.tag x≤1:=(abk.agR.agZ bgm.tag (toE H) _ hx).trans htop
  rw[bgm.aem] at h₂
  rw[adI.ad8] at h₁
  change aab.bep x≤3
  rw[aab.ber]
  omega
 have hw:=le_antisymm hq (Plane.bel hmix)
 obtain⟨z₀,pay,r,hr,hs⟩:=p.abd
 obtain⟨L,hL',hAL,φ,hφ,hf⟩:=field hh.full.prime
 choose μ hμ using fun i=>aIG hh.toAtom (aSW ρ i) (word ρ fam i)
 obtain⟨n,hn,y,hy,hroof,h₀⟩:=adH.jYj hh.toAtom τ.positive
  (adH.bh5 H).1 le_rfl (adH.bh5 H).2 le_rfl hS hS'
  (bdr:=r) (π:=S.swap l) (fun P hv=>adH.bic S P hv) hμ IRSProfile.card_index
   (τ.jYG hi hb hm hg hμ hS' (fun _ _=>by rw[←bgm.bhY (E:=E) H];exact htop)) hφ hF (by rw[hw];exact hr)
 have hoff:(fun i=>f0m m e 0 (μ i))=fun i=>m-e*μ i:=by
  funext i
  simp[f0m,aeV.f0B]
 rw[hoff] at hy
 obtain⟨table⟩:=g.table
 exact jYv (χ:=χ) hh.full table hh.aaS hgate hinc hh.band (hh.toAtom.short g.seed) pay htop hmix hw hφ hf
  ρ h₀ hroof p.toBasics (hs n hn) τ.anE he
  (fun z hz i j h₁ h₂=>τ.a5E hh hu hμ hφ hallow hy hz h₁ h₂)
theorem Trace.jYk{χ:ℕ}(τ:Trace ρ fam D S)(g:bgO ρ fam R E)
  (hh:aTz fam jets R H)(hu:Raw.index H≤12)
  (hu₆:Raw.index H=6)(htop:bgm.bgp (toE H)≤1)
  (hmix:pderiv 2 (pderiv 3 (toE H))≠0)
  (hi:Raw.index H=6∨Raw.index H=7)(hb:8≤H.totalDegree)
  (hgate:aaI (Raw.index H)≤a4T H.totalDegree (Raw.index H))
  (hm:χ=30+2*(Raw.index H-6)∨χ=31+2*(Raw.index H-6))
  (hinc:Affine.budget (Affine.aQ9 χ) H.totalDegree (Raw.index H)<(akt fam jets H).card)
  (hg:χ%2=1→ ∃z∈fam.aaR,eval (jets z) (toE H)≠0)
  (hp:adH.jX8 H.totalDegree (Raw.index H) χ):False:=by
 let d:=131071+D.natDegree
 have hd:d≤131961:=(Nat.add_le_add_left τ.anE 131071).trans Dp
 have hL:altitude d H≤(H.totalDegree+Raw.index H)*178276:=by
  by_contra! he
  exact hh.high.not_ge (bgO.aTt hh.toRich g he.le hd τ.fits).le
 have hG:=aTr H
 have hfloor:=aFu d hh.prime.ne_zero
 have hleft:131071*H.totalDegree≤altitude d H:=
  (Nat.mul_le_mul_right _ (Nat.le_add_right ..)).trans hfloor
 obtain⟨a,w,z,l,d₀,c,p,hfund⟩:=
  hp (aTw H-H.totalDegree) (by omega)
   D.natDegree (altitude d H) τ.anE hfloor hleft (Nat.lt_succ_of_le hL)
 obtain⟨L₀,L₁,m,e,δ,ξ,hS,hS',he,hopt,hallow,hF⟩:=hfund
 rw[Nat.add_sub_of_le hG.1] at hS hS'
 have hξ:ξ=0:=by omega
 subst ξ
 simp only[Nat.mul_zero,Nat.add_zero] at he
 have hq:aab.bet (toE H)≤3:=by
  refine abk.agR.agS.mpr fun x hx=> ?_
  have h₁:adI.ord x≤6:=(abk.agR.agZ Fin.val (toE H) _ hx).trans
   (hh.full.index.le.trans hu₆.le)
  have h₂:Finsupp.weight bgm.tag x≤1:=(abk.agR.agZ bgm.tag (toE H) _ hx).trans htop
  rw[bgm.aem] at h₂
  rw[adI.ad8] at h₁
  change aab.bep x≤3
  rw[aab.ber]
  omega
 have hw:=le_antisymm hq (Plane.bel hmix)
 obtain⟨z₀,pay,r,hr,hs⟩:=p.abd
 obtain⟨L,hL',hAL,φ,hφ,hf⟩:=field hh.full.prime
 choose μ hμ using fun i=>aIG hh.toAtom (aSW ρ i) (word ρ fam i)
 have hZ:bgm.bgp H=1:=by
  have hsep:pderiv 3 (toE H)≠0:=fun hz=>hmix (by rw[hz,map_zero])
  have hvar:=mem_vars_iff_degreeOf_ne_zero.mpr (Plane.acX hsep)
  obtain⟨x,hx,hx₃⟩:=(mem_vars_iff_mem_support 3).mp hvar
  have h₁:=abk.agR.agZ bgm.tag (toE H) _ hx
  rw[bgm.aem] at h₁
  change x 3≤bgm.bgp (toE H) at h₁
  have h₂:=Finsupp.mem_support_iff.mp hx₃
  rw[←bgm.bhY (E:=E) H]
  omega
 obtain⟨n,hn,y,hy,hroof,h₀⟩:=adH.jYh hh.toAtom τ.positive
  hZ (adH.bh5 H).2 le_rfl hS hS'
  (bdr:=r) (π:=S.swap l) (fun P hv=>adH.bic S P hv) hμ IRSProfile.card_index
   (τ.jYG hi hb hm hg hμ hS' (fun _ _=>by rw[←bgm.bhY (E:=E) H];exact htop)) hφ hF (by rw[hw];exact hr)
 have hoff:(fun i=>f0m m e 0 (μ i))=fun i=>m-e*μ i:=by
  funext i
  simp[f0m,aeV.f0B]
 rw[hoff] at hy
 obtain⟨table⟩:=g.table
 exact jYv (χ:=χ) hh.full table hh.aaS hgate hinc hh.band (hh.toAtom.short g.seed) pay htop hmix hw hφ hf
  ρ h₀ hroof p.toBasics (hs n hn) τ.anE he
  (fun z hz i j h₁ h₂=>τ.a5E hh hu hμ hφ hallow hy hz h₁ h₂)
theorem Trace.jYm{χ:ℕ}(τ:Trace ρ fam D S)(g:bgO ρ fam R E)
  (hh:aTz fam jets R H)(hu:Raw.index H≤12)
  (hu₆:Raw.index H=6)(htop:bgm.bgp (toE H)≤1)
  (hmix:pderiv 2 (pderiv 3 (toE H))≠0)
  (hi:Raw.index H=6∨Raw.index H=7)(hb:8≤H.totalDegree)
  (hgate:aaI (Raw.index H)≤a4T H.totalDegree (Raw.index H))
  (hm:χ=30+2*(Raw.index H-6)∨χ=31+2*(Raw.index H-6))
  (hinc:Affine.budget (Affine.aQ9 χ) H.totalDegree (Raw.index H)<(akt fam jets H).card)
  (hg:χ%2=1→ ∃z∈fam.aaR,eval (jets z) (toE H)≠0)
  (hp:adH.jYa H.totalDegree (Raw.index H) χ):False:=by
 let d:=131071+D.natDegree
 have hd:d≤131961:=(Nat.add_le_add_left τ.anE 131071).trans Dp
 have hL:altitude d H≤(H.totalDegree+Raw.index H)*178276:=by
  by_contra! he
  exact hh.high.not_ge (bgO.aTt hh.toRich g he.le hd τ.fits).le
 have hG:=aTr H
 have hfloor:=aFu d hh.prime.ne_zero
 have hleft:131071*H.totalDegree≤altitude d H:=
  (Nat.mul_le_mul_right _ (Nat.le_add_right ..)).trans hfloor
 obtain⟨a,w,l,d₀,c,p,hfund⟩:=
  hp (aTw H-H.totalDegree) (by omega)
   D.natDegree (altitude d H) τ.anE hfloor hleft (Nat.lt_succ_of_le hL)
 obtain⟨L₀,L₁,m,e,δ,ξ,hS,hS',he,hopt,hallow,hF⟩:=hfund
 rw[Nat.add_sub_of_le hG.1] at hS hS'
 have hξ:ξ=0:=by omega
 subst ξ
 simp only[Nat.mul_zero,Nat.add_zero] at he
 have hq:aab.bet (toE H)≤3:=by
  refine abk.agR.agS.mpr fun x hx=> ?_
  have h₁:adI.ord x≤6:=(abk.agR.agZ Fin.val (toE H) _ hx).trans
   (hh.full.index.le.trans hu₆.le)
  have h₂:Finsupp.weight bgm.tag x≤1:=(abk.agR.agZ bgm.tag (toE H) _ hx).trans htop
  rw[bgm.aem] at h₂
  rw[adI.ad8] at h₁
  change aab.bep x≤3
  rw[aab.ber]
  omega
 have hw:=le_antisymm hq (Plane.bel hmix)
 obtain⟨z₀,pay,r,hr,hs⟩:=p.abd
 obtain⟨L,hL',hAL,φ,hφ,hf⟩:=field hh.full.prime
 choose μ hμ using fun i=>aIG hh.toAtom (aSW ρ i) (word ρ fam i)
 obtain⟨n,hn,y,hy,hroof,h₀⟩:=adH.jYj hh.toAtom τ.positive
  (adH.bh5 H).1 le_rfl (adH.bh5 H).2 le_rfl hS hS'
  (bdr:=r) (π:=S.swap l) (fun P hv=>adH.bic S P hv) hμ IRSProfile.card_index
   (τ.jYG hi hb hm hg hμ hS' (fun _ _=>by rw[←bgm.bhY (E:=E) H];exact htop)) hφ hF (by rw[hw];exact hr)
 have hoff:(fun i=>f0m m e 0 (μ i))=fun i=>m-e*μ i:=by
  funext i
  simp[f0m,aeV.f0B]
 rw[hoff] at hy
 obtain⟨table⟩:=g.table
 exact jYv (χ:=χ) hh.full table hh.aaS hgate hinc hh.band (hh.toAtom.short g.seed) pay htop hmix hw hφ hf
  ρ h₀ hroof p.toBasics (hs n hn) τ.anE he
  (fun z hz i j h₁ h₂=>τ.a5E hh hu hμ hφ hallow hy hz h₁ h₂)
end
end aaa.aap
end
end
section
section
/- AsterGraphLoad71 -/
section
/-! Reconstruction for either dimension on a singular invariant
component. -/
noncomputable section
namespace aaa
open Polynomial Finset abk.Geometry abk.Protocol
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
 {M:aeH E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:aeQ}{W:Coord→ℕ}{l:ℕ}
variable{D:Ideal (MvPolynomial Coord E)}{G:Graph E}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 {i₀:Coord} [Infinite E]
theorem f23{c L C₀:ℚ}(hv:0<v₀)(hv':v₀≤5)
  (hl:0<L)(h₂:m=1∨m=2)
  (hC:L*((if v₀=1 then 1 else 2:ℕ):ℚ)^(m+1)≤C₀)
  (hc:95000/2*(64000/2:ℚ)^m≤c):
  ((5/4*L)*2^(m+1)*((51000*v₀:ℕ):ℚ)^m/((m+1:ℕ):ℚ)) *
   ((7*(m+1)+1:ℕ):ℚ)^(m+1)<c*C₀*((m+1).factorial:ℚ):=by
 have h0:0≤95000/2*(64000/2:ℚ)^m:=by positivity
 apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_right
  (mul_le_mul hc hC (by positivity) (h0.trans hc)) (by positivity))
 rcases h₂ with rfl|rfl<;>interval_cases v₀ <;>
  norm_num[Nat.factorial]<;>linarith only[hl]
theorem hJa(hb:afT k d ι n)
  (g:afV φ b ι (ν Polynomial.X) (G.agt d) d n r.x)
  (h:afR f ι (ν Polynomial.X) d j₀ T 2 n)
  (hreg:∀z∈T,(G.agt d).Regular d (j₀ z))
  (hr:r.Valid b.d)(hx:G.Bounded s v₀)(hv:v₀≤5)
  (hB:B₀.S=four s)(hV:B₀.T=three v₀)(ha:2*s≤B₀.a)(hb':2*v₀≤B₀.b)
  (hG:G.eqn∈RingHom.ker φ)(hG':aeU k G.law)
  (hs:∀z∈T,j₀ z∈MvPolynomial.zeroLocus E (RingHom.ker φ))
  (hcut:∀I:Ideal (MvPolynomial Coord E),I.IsPrime→I≤RingHom.ker φ →
   G.eqn∈I→(G.agt d).check d b ι (ν Polynomial.X) n r.x∈I→dim I≤ m+1)
  (hm:dim (RingHom.ker φ)=m+1)(h₂:m=1∨m=2)
  {c:ℚ}(hc:95000/2*(64000/2:ℚ)^m≤c):
  Cap (load (RingHom.ker φ) T j₀ (fun _=>1)) (m+1)
   (c*coeff (B₀.aeX E) (RingHom.ker φ) (m+1)):=by
 letI:=((af4 φ).comp (afd E:k →+* E)).toAlgebra
 have hbase:∀c:k,af4 φ (afd E c)=algebraMap k F c:=fun _=>rfl
 have hseen:∀z∈T,afX φ (G.agt d) g.deriv (j₀ z):=
  fun z hz=>Graph.azj g.orbit hG (hs z hz) (hreg z hz).unit
 have hn:=hb.length
 have hx':=hr.aay.2.2.1
 have hg:=g.covered (afd E) hbase h rfl hreg hseen hs hx' (by omega)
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
 have hk:=g.ay2 hbase hι hb.deriv h.ae6 hb.char hr (by omega) hb.upper
  (hx.index d) hw hx.pos hG hG' hcut hm (e:=5/4*L) (by change L<5/4*L;linarith)
  (a:=(5/4*L)*2^(m+1)*((51000*v₀:ℕ):ℚ)^m/((m+1:ℕ):ℚ))
  (by rw[mul_div_cancel₀ _ (by positivity)])
 apply hg.mass hp hm (by omega) _ hk
 · refine f23 hx.pos hv hl h₂ ?_ hc
   refine Box.agk (by split<;>decide) ?_ ?_ hm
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
  rw[G.azb];exact(hreg z hz).unit
 rcases h₂ with rfl | rfl
 · exact agC hp hm (hs z hz) hG hsep
 exact⟨0,apC (hs z hz) hG hsep⟩
end aaa
end
end
/- AsterGraphBoard71 -/
section
/-! Two- and three-dimensional prices for the regular graph. -/
noncomputable section
namespace aaa
open Finset abk.Geometry abk.Protocol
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
 {M:aeH E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:aeQ}{W:Coord→ℕ}{l:ℕ}
variable{D:Ideal (MvPolynomial Coord E)}{G:Graph E}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 {i₀:Coord} [Infinite E]
namespace Graph
open MvPolynomial
structure hI8(k:Type) [Field k] [Algebra (Polynomial k) E]
  {f:Family}(b:f.Basis)(ι:K →+* E)(d:Derivation ℤ E E)
  (j:K→ Coord→E)(T:Finset K)(n:ℕ)(r:aeQ)(G:Graph E)
  (B:Box Coord)(s v:ℕ)(R:MvPolynomial Coord E):Prop where
 awu:afT k d ι n
 jet:afR f ι (algebraMap (Polynomial k) E Polynomial.X) d j T 2 n
 rate:r.Valid b.d
 aay:G.Bounded s v
 deg:s≤19
 index:v≤5
 azV:B.S=four s
 vert:B.T=three v
 left:2*s≤B.a
 right:2*v≤B.b
 regular:∀z∈T,(G.agt d).Regular d (j z)
 agI:∀z∈T,j z∈zeroLocus E (Ideal.span {R})
 prime:G.Component R
 short:aeU k G.law
namespace hI8
variable(h:hI8 k b ι d j₀ T n r G B₀ s v₀ R)
include h
theorem first:(G.agt d).Small B₀.S s:=by rw[h.azV];exact h.aay.agv d
theorem second:(G.agt d).Small B₀.T v₀:=by rw[h.vert];exact h.aay.index d
theorem length:2*r.x≤n:=by
 have hn:=h.awu.length
 have hx:=h.rate.aay.2.2.1
 omega
theorem curve:
  aeR (B₀.aeX E) (Ideal.span {R}) T j₀ (fun _=>1) 1 ((r.c+1:ℚ)/2):=by
 have hJ:=h.jet
 have H:=(G.agt d).afe h.regular hJ.init hJ.constant hJ.unit hJ.char hJ.ae6
  hJ.inside hJ.inj (by decide:0<2) h.first h.second h.left h.right
 have hh:=h.rate.aay
 have ht:=h.awu.length
 have hv:Set.InjOn (fun z=>eval (j₀ z) ((G.agt d).flow d 0)) (T:Set K):=
  by simpa only[aeH.flow,eval_X,agt] using hJ.values
 have hr:=H.all (I:=Ideal.span {R}) h.rate (by omega) (by omega) hv
 refine hr.mono ?_
 push_cast
 linarith
theorem singular{U:Finset K}(hu:U⊆T)
  (hD:Ideal.span {R}≤D)(hp:D.IsPrime)(hd:dim D=m+1)
  (hh:m=1∨m=2)(ht:1<U.card)
  (hs:∀z∈U,j₀ z∈zeroLocus E D)
  (htan:Tangent ((G.agt d).differential d) D)
  (hch:(G.agt d).check d b ι (ν Polynomial.X) n r.x∈D)
  (hcut:∀I:Ideal (MvPolynomial Coord E),I.IsPrime→I≤D →
   G.eqn∈I→(G.agt d).check d b ι (ν Polynomial.X) n r.x∈I→dim I≤ m+1):
  Cap (load D U j₀ (fun _=>1)) (m+1) (agx r m*coeff (B₀.aeX E) D (m+1)):=by
 have hG:=hD (Ideal.mem_span_singleton.mpr h.prime.factor)
 have hJ:=h.jet.sub hu (le_refl 2)
 have hr (z:K) (hz:z∈U):=h.regular z (hu hz)
 have hv:(G.agt d).differential d (G.agt d).D-
   (G.agt d).D*(G.agt d).R∈D:=by
  rw[G.ayT,sub_right_comm,sub_self,zero_sub]
  exact D.neg_mem hG
 obtain⟨F,inst,φ,rfl,⟨g⟩⟩:=hJ.assemble (M:=G.agt d) rfl hr h.rate h.length hp ht hs htan hv hch
 exact hJa h.awu g hJ hr h.rate h.aay h.index h.azV h.vert h.left h.right
  hG h.short hs hcut hd hh (az6 h.rate m)
theorem agK[CharP E 2130706433]
  (hf:(G.agt d).check d b ι (ν Polynomial.X) n r.x∉Ideal.span {R}):
  aeR (B₀.aeX E) (Ideal.span {R}) T j₀ (fun _=>1) 2 (agx r 1):=by
 intro D hD hp hd
 rw[←agp]
 let U:=agn D T j₀
 have hu:U⊆T:=ago
 have hs (z:K) (hz:z∈U):j₀ z∈zeroLocus E D:=(agr.mp hz).2
 by_cases ht:U.card≤1
 · exact agq hd (le_trans (by exact_mod_cast ht) (az3 h.rate 1))
 obtain⟨z,hz⟩:=card_pos.mp (show 0<U.card by omega)
 have hA:G.A∉D:=by
  intro hA
  have he:=hs z hz _ hA
  rw[aeval_eq_eval] at he
  exact(h.regular z (hu hz)).unit he
 have hG:=hD (Ideal.mem_span_singleton.mpr h.prime.factor)
 by_contra hh
 have hb:afQ B₀ D U j₀ s v₀ 2 ((r.c+1:ℚ)/2) r.graph:=by
  refine⟨hp,hd,hs,by decide,h.left,h.right,by positivity,(h.curve.restrict hD).sub hu,?_⟩
  simpa[agx,U] using hh
 obtain⟨htan,hch⟩:=h.aay.test h.azV h.vert h.deg (p:=2130706433) (by decide)
  hb h.rate h.length (h.jet.sub hu (le_refl 2)) (fun z hz=>h.regular z (hu hz)) hG hA
  ⟨_,Ideal.isPrime_span_singleton_of_prime h.prime.prime,hD,Ideal.mem_span_singleton.mpr h.prime.factor,hf⟩
 apply hh
 apply h.singular (m:=1) hu hD hp hd (Or.inl rfl) (by omega) hs htan hch
 intro I hi hi' hg hF
 exact axv h.prime.prime (h.prime.minimal I hi (fun e=>hA (hi' e)) hg) hf hF
end hI8
end Graph
end aaa
end
end
/- AsterGraphLimit71 -/
section
/-! A global sample bound for a linear regular graph. The remaining
coefficient is the ordinary Hilbert coefficient in the doubled tile. -/
noncomputable section
namespace aaa
open Finset abk.Geometry abk.Protocol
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
 {M:aeH E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:aeQ}{W:Coord→ℕ}{l:ℕ}
variable{D:Ideal (MvPolynomial Coord E)}{G:Graph E}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 {i₀:Coord} [Infinite E]
namespace Graph
open MvPolynomial
namespace hI8
variable(h:hI8 k b ι d j₀ T n r G B₀ s v₀ R)
include h
theorem dim_eq:dim (Ideal.span {R})=3:=by
 have hd:=natDegree_affineHilbertPolynomial_span_singleton_add_one h.prime.prime.ne_zero
  (Ideal.isPrime_span_singleton_of_prime h.prime.prime).ne_top
 rw[Nat.card_eq_fintype_card,Fintype.card_fin] at hd
 exact Nat.succ.inj hd
theorem volume[CharP E 2130706433]:
  Cap (load (Ideal.span {R}) T j₀ (fun _=>1)) 3
   (agx r 2*coeff (B₀.aeX E) (Ideal.span {R}) 3):=by
 have hp:=Ideal.isPrime_span_singleton_of_prime h.prime.prime
 by_cases ht:T.card≤1
 · exact agq h.dim_eq (le_trans (by exact_mod_cast ht) (az3 h.rate 2))
 by_cases hf:(G.agt d).check d b ι (ν Polynomial.X) n r.x∈Ideal.span {R}
 · apply h.singular (m:=2) (Subset.refl T) le_rfl hp h.dim_eq (Or.inr rfl)
    (by omega) h.agI (h.prime.fixed d) hf
   intro I hi _ he _
   have hh:G.eqn≠0:=by
    intro hh
    apply h.prime.unit
    rw[←G.azb,hh,map_zero];exact Ideal.zero_mem _
   exact axu hi hh he
 have hh:=h.agK hf
 obtain⟨hd,hx,_⟩:=h.rate.aay
 have h':b.d≤r.x:=hd.trans (le_trans (by decide) hx)
 have hfee:af2 B₀ s v₀ ((G.agt d).check d b ι (ν Polynomial.X) n r.x) (r.wt b.d):=
  ⟨h.first.check _ _ _ _ h' h.length,h.second.check _ _ _ _ h' h.length⟩
 have hw:18836<r.x:=by omega
 have hc:=h.rate.af7.2.1
 generalize hδ:(18836:ℕ)=δ₁ at hw hc
 have hcheck:=h.jet.check h.regular rfl b hδ hw.le h.length
 have hs:agx r 1*((r.wt b.d:ℚ)/2)≤ ↑(r.x-δ₁:ℕ)*agx r 2:=by
  have h₀:agx r 2=agx r 1*((r.graph:ℚ)/2):=by unfold agx;ring
  rw[h₀,mul_left_comm (↑(r.x-δ₁:ℕ):ℚ)]
  apply mul_le_mul_of_nonneg_left _ (le_trans zero_le_one (az3 h.rate 1))
  rw[←mul_div_assoc,←Nat.cast_mul]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (by rw[mul_comm];omega))
   (by norm_num)
 exact hh.uniform (d:=3) (l:=r.x-δ₁) (le_trans zero_le_one (az3 h.rate 1)) (by decide)
  le_rfl hp h.dim_eq hf (hfee.allowed (by decide:0<2) h.left h.right)
  (fun z hz=>Ideal.mem_sup_right (hcheck _ hz)) (by omega) hs
theorem count[CharP E 2130706433]:
  (T.card:ℚ)≤570000000000000/8*coeff (B₀.aeX E) (Ideal.span {R}) 3*6:=by
 apply le_trans (apS (d:=3) (by simp) h.agI h.volume)
 rw[show Nat.factorial 3=6 by decide,Nat.cast_ofNat]
 exact mul_le_mul_of_nonneg_right
  (mul_le_mul_of_nonneg_right (az7 h.rate) (amq h.dim_eq.le)) (by norm_num)
end hI8
end Graph
end aaa
end
end
/- AsterGraphCount71 -/
section
/-! A regular graph sample bound using the two explicit numerical
degrees in the last coordinate. -/
noncomputable section
namespace aaa
open Finset abk.Geometry abk.Protocol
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
 {M:aeH E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:aeQ}{W:Coord→ℕ}{l:ℕ}
variable{D:Ideal (MvPolynomial Coord E)}{G:Graph E}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 {i₀:Coord} [Infinite E]
namespace Graph
open MvPolynomial
open aae
theorem hJb[CharP E 2130706433]
  (hp:afT k d ι n)
  (hj:afR f ι (ν Polynomial.X) d j₀ T 3 n)
  (hr:r.Valid b.d)(hb:G.Bounded s v₀)(hs:s≤19)(hv:v₀≤5)
  (he:∀z∈T,eval (j₀ z) G.law=0)
  (ha:∀z∈T,eval (j₀ z) G.A≠0)
  (hshort:aeU k G.law)
  (h₁:aBn s v₀≤e)
  (h₂:G.a≠0→3≤v₀→aBR s v₀≤e):
  (T.card:ℚ)≤570000000000000*e:=by
 rcases T.eq_empty_or_nonempty with ht|⟨z,hz⟩
 · have h₀:(v₀:ℚ)≤ s:=by exact_mod_cast hb.wide
   have hn:0≤e:=le_trans (by
    unfold aBn
    linarith only[mul_le_mul_of_nonneg_right h₀ (sq_nonneg (v₀:ℚ)),
     (show(0:ℚ)≤(v₀:ℚ)^3 by positivity)]) h₁
   rw[ht,card_empty,Nat.cast_zero]
   positivity
 have hd:∀y∈T,eval (G.point (j₀ y)) G.A≠0:=by
  intro y hy
  rw[G.keep G.lower];exact ha y hy
 obtain⟨R,hR⟩:=component (G.ayW (he _ hz)) (hd _ hz)
 let B₀:=an9 s v₀ hb.pos hb.wide
 have hh:aBd B₀ s v₀:=⟨hb.wide,hb.pos,rfl,rfl,rfl,rfl⟩
 have hc:hI8 k b ι d (G.point ∘ j₀) T n r G B₀ s v₀ R:=
  ⟨hp,G.jet hj,hr,hb,hs,hv,rfl,rfl,le_rfl,le_rfl,
   fun y hy=>G.regular (hj.aeW _ hy) (he _ hy) (ha _ hy),
   fun y hy=>hR.agI (G.ayW (he _ hy)) (hd _ hy),hR,hshort⟩
 have hl:coeff (B₀.aeX E) (Ideal.span {R}) 3*6/8≤e:=by
  by_cases hx:G.a=0
  · exact(hh.aBp hR hx).trans h₁
  exact(hh.aBT hR hb (hb.high hx)).trans (h₂ hx (hb.high hx))
 linarith only[hc.count,hl]
end Graph
end aaa
end
end
section
noncomputable section
section
namespace aaa
open Finset abk.Geometry abk.Protocol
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
 {M:aeH E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:aeQ}{W:Coord→ℕ}{l:ℕ}
variable{D:Ideal (MvPolynomial Coord E)}{G:Graph E}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 {i₀:Coord} [Infinite E]
namespace aae.Model
open MvPolynomial
variable{a₀ c₀:ℚ}
theorem hI9[CharP E 2130706433]
  (hm:Model B₀ R y (v₀+2))
  (hp:afT k d ι n)
  (hj:afR f ι (ν Polynomial.X) d j₀ T 3 n)
  (hr:r.Valid b.d)(hsc:B₀.aeS R T j₀ (fun _=>1) a₀ c₀)
  (hs:s≤17)(hv:0<v₀)(hv':v₀≤5)(ht:bgm.bgp R≤1)(hmix:pderiv 2 (pderiv 3 R)=0)(hy:y≤ s+1)(hw:v₀≤ s)
  (hd:pderiv 3 R≠0)(hshort:aeU k R)
  (h₁:aBn s v₀≤e):
  (T.card:ℚ)≤570000000000000*e+a₀*mixed B₀.a B₀.b y (↑(v₀+2:ℕ)) y (↑(v₀+2:ℕ)):=by
 obtain⟨G,rfl,hb⟩:=f22 hm.law hv ht hmix hw hy
 let p:=fun z=>eval (j₀ z) (pderiv 3 G.law)=0
 have hh:∀z∈T.filter (fun z=> ¬p z),eval (j₀ z) G.law=0:=by
  intro z hz
  simpa only[afF,aeval_eq_eval] using hsc.orders z (mem_filter.mp hz).1
 have ha:∀z∈T.filter (fun z=> ¬p z),eval (j₀ z) G.A≠0:=by
  intro z hz
  rw[←G.azc]
  exact(mem_filter.mp hz).2
 have hh':G.a≠0→3≤v₀→aBR s v₀≤e:=by
  rw[G.azc] at hmix
  exact fun h _=>(h hmix).elim
 have hg:=Graph.hJb hp (hj.sub (filter_subset _ _) le_rfl)
  hr hb (hs.trans (by decide)) hv' hh ha hshort h₁ hh'
 have hc:=hm.aCb hsc hd
 rw[←card_filter_add_card_filter_not p,Nat.cast_add,add_comm]
 exact add_le_add hg hc
end aae.Model
end aaa
end
section
namespace aaa.aeP
open MvPolynomial Finset Module abk.Geometry abk.agR aae abk.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{b u i j m n a w q r t z l v:ℕ}
 {f:Family}{T S:Finset K}{y:K→ Coord→E}{e:K→ℕ}
 {A C₀ σ s:ℚ}
local notation "ν" => algebraMap (Polynomial k) E
namespace Full
variable(h:Full f y H b u T)
include h
theorem hI9(g:Concrete k f y)(hF:aeU k H)(hu:u=v+2)
  (hs:m≤17)(hv:0<v)(hv':v≤5)(ht:bgm.bgp H≤1)(hmix:pderiv 2 (pderiv 3 H)=0)(hy:b≤ m+1)(hw:v≤ m)
  (h₁:aBn m v≤A):
  (T.card:ℚ)≤570000000000000*A+discard b u:=by
 subst u
 obtain⟨B,l,hg⟩:=aE2 h.low h.small
 rw[discard,←hg.convert]
 exact(h.model hg.toRoom).hI9 g.properties (g.afc h.inside)
  g.afn (h.unit g.toSetup hg) hs hv hv' ht hmix hy hw h.derivative hF h₁
end Full
end aaa.aeP
end
end
end
end
end
section
-- Arc178
noncomputable section
namespace aaa
section
open Finset Polynomial ProximityPrize.Benchmark abk.Protocol
open scoped Classical
namespace Family.bom
variable{f:Family}(b:f.bom){z:K}
structure ajU(z:K) where
 L:Polynomial K
 M:Polynomial K
 a5W:Small b.a 216036 L
 a5X:Small b.b 216036 M
 abE:f.g z*f.akO z=L*b.P+M*b.R
 denominator:f.akO z=L*b.Q+M*b.S
theorem akh(hz:z∈f.aaR):Nonempty (b.ajU z):=by
 obtain⟨L,M,hL,hM,hp,hq⟩:=
  b.solve P1.node.injective (f.akl z) (f.f2G b.aj9 hz)
 exact⟨⟨L,M,hL,hM,hp,hq⟩⟩
namespace ajU
variable{b}(h:b.ajU z)
theorem aj1{i:I}(hi:i∈f.akR z):
  eval (P1.node i) h.L≠0∨eval (P1.node i) h.M≠0:=by
 by_contra! hn
 have hl:=dvd_iff_isRoot.mpr (show IsRoot h.L (P1.node i) from hn.1)
 have hm:=dvd_iff_isRoot.mpr (show IsRoot h.M (P1.node i) from hn.2)
 have hb (P Q:Polynomial K) (hv:Matches P1.node f.r univ P Q):
   (Polynomial.X-C (P1.node i))∣P-C (f.r i)*Q:=by
  rw[dvd_iff_isRoot,IsRoot,eval_sub,eval_mul,eval_C,hv i (mem_univ _),sub_self]
 apply f.a5V hi
 rw[h.abE,h.denominator,show h.L*b.P+h.M*b.R -
   C (f.r i)*(h.L*b.Q+h.M*b.S) =
   h.L*(b.P-C (f.r i)*b.Q)+h.M*(b.R-C (f.r i)*b.S) by ring]
 exact dvd_add (mul_dvd_mul hl (hb _ _ b.left)) (mul_dvd_mul hm (hb _ _ b.right))
end ajU
end Family.bom
end
section
open Polynomial Finset ProximityPrize.Benchmark abk.Protocol
open scoped Classical
variable{E:Type} [Field E]{f:Family}{z:K}{b:f.bom}
variable(ρ:K →+* E)(u:E)(P Q:Polynomial K)
namespace Family
namespace bom.ajU
variable(l:b.ajU z)
theorem alA:b.P-f.g z*b.Q=f.aks z*l.M:=by
 apply mul_left_cancel₀ (f.a5R z)
 rw[←mul_assoc,f.cover,←b.det]
 linear_combination b.P*l.denominator-b.Q*l.abE
theorem alB:b.R-f.g z*b.S=f.aks z*(-l.L):=by
 apply mul_left_cancel₀ (f.a5R z)
 rw[←mul_assoc,f.cover,←b.det]
 linear_combination b.R*l.denominator-b.S*l.abE
theorem akr:l.M.natDegree+b.d≤18880:=by
 have:=b.ali
 rcases l.a5X with h|h
 · rw[h,natDegree_zero,zero_add]
   exact b.range
 omega
theorem akq:l.L.natDegree≤18880+b.d:=by
 have:=b.akD
 rcases l.a5W with h|h
 · rw[h,natDegree_zero]
   omega
 omega
theorem akQ{i:I}(hi:i∈f.akR z):
  ∃c:K,c≠0∧eval (P1.node i) l.M=c*eval (P1.node i) b.Q ∧
   -eval (P1.node i) l.L=c*eval (P1.node i) b.S:=by
 let a:=P1.node i
 have hid:eval a l.L*eval a b.Q+eval a l.M*eval a b.S=0:=by
  have h:=(f.a5Q z i).mpr hi
  rw[l.denominator,eval_add,eval_mul,eval_mul] at h
  exact h
 have hne:=l.aj1 hi
 rcases b.clean P1.node.injective (mem_univ i) with h|h
 · have hm:eval a l.M≠0:=by
    intro h0
    rw[h0,zero_mul,add_zero] at hid
    exact hne.elim (fun h'=>h' ((mul_eq_zero.mp hid).resolve_right h)) (fun h'=>h' h0)
   refine⟨eval a l.M/eval a b.Q,div_ne_zero hm h,(div_mul_cancel₀ _ h).symm,?_⟩
   rw[div_mul_eq_mul_div,eq_div_iff h]
   rw[neg_mul]
   exact(eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans hid)).symm
 · have hl:eval a l.L≠0:=by
    intro h0
    rw[h0,zero_mul,zero_add] at hid
    exact hne.elim (fun h'=>h' h0) (fun h'=>h' ((mul_eq_zero.mp hid).resolve_right h))
   refine⟨-eval a l.L/eval a b.S,div_ne_zero (neg_ne_zero.mpr hl) h,?_,
    (div_mul_cancel₀ _ h).symm⟩
   rw[div_mul_eq_mul_div,eq_div_iff h,neg_mul]
   exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans hid)
end bom.ajU
end Family
end
end aaa
end
-- Arc002
noncomputable section
namespace aaa
section
open Matrix Polynomial Finset abk.Geometry ProximityPrize.Benchmark abk.Protocol
open scoped Classical
variable{E F σ:Type} [Field E][Field F]
 {f:Family}{b:f.bom}{z:K}{ι:K →+* E}{u:E}
 {ρ:E →+* F}{s:Finset I}{g:Duo P1.node f.r s 132168}
 {D:MvPolynomial σ E}{V W:Polynomial (MvPolynomial σ E)}
 {j:σ→E}{A B:Polynomial F}{n t y a k m:ℕ}
namespace Family.bom
def ajY(b:f.bom)(ι:K →+* E)(u:E)(D:MvPolynomial σ E)
  (V W:Polynomial (MvPolynomial σ E))(n:ℕ)(z:K)(j:σ→E):Prop:=
 ajW (MvPolynomial.eval j) D V W
  (translate ι u (b.P-f.g z*b.Q)) (translate ι u (b.R-f.g z*b.S)) n
theorem ajY.present(h:b.ajY ι u D V W n z j)(l:b.ajU z):
  ajW (MvPolynomial.eval j) D V W
   (translate ι u (f.aks z)*translate ι u l.M)
   (translate ι u (f.aks z)*translate ι u (-l.L)) n:=by
 rw[←al4,←al4,←l.alA,←l.alB]
 exact h
theorem ajU.short(l:b.ajU z)(ι:K →+* E)(u:E)(hy:b.d≤y):
  Short (translate ι u l.M) (translate ι u (-l.L)) (y+b.d) (y-b.d) (y+18880):=by
 constructor
 · rw[al2]
   have:=l.akr
   omega
 rw[al2,natDegree_neg]
 have:=l.akq
 omega
theorem ajY.square(h:b.ajY ι u D V W n z j)(hz:z∈f.aaR)
  {δ:ℕ}(hδ:18880=δ)(hy:δ≤y)(hn:2*y≤n):
  (aaa.square V W (y+b.d) (y-b.d)).det∈afE j (y-δ):=by
 let l:b.ajU z:=Classical.choice (b.akh hz)
 have hb:b.d≤δ:=b.range.trans_eq hδ
 have hd:=hb.trans hy
 have hs:=l.short ι u hd
 rw[hδ] at hs
 exact aj5 (ajY.present h l) hn hb hy hs
theorem ajU.matched(l:b.ajU z)
  (r:(b.shift ι u).Residual (g.shift ι u) ρ A B t)
  {i:I}(hi:i∈s)(hm:i∈f.akR z):
  ∃c:E,c≠0 ∧
   eval (ρ (ak0 ι u i)) ((translate ι u l.M).map ρ*A+(translate ι u (-l.L)).map ρ*B) =
    ρ c*eval (ρ (ak0 ι u i)) (r.scalar i):=by
 obtain⟨c,hc,hM,hL⟩:=l.akQ hm
 have hne:eval (ak0 ι u i) (akH (ak0 ι u) sᶜ)≠0:=by
  intro he
  exact(mem_compl.mp ((akJ _ _ (ak1 ι u) _).mp he)) hi
 refine⟨ι c*eval (ak0 ι u i) (akH (ak0 ι u) sᶜ),
  mul_ne_zero ((map_ne_zero_iff ι ι.injective).mpr hc) hne,?_⟩
 rw[map_mul,mul_assoc]
 refine Eq.trans ?_ (congrArg (ρ (ι c) * ·) (r.aj2 i))
 change _=ρ (ι c)*eval (ρ (ak0 ι u i))
  ((translate ι u b.Q).map ρ*A+(translate ι u b.S).map ρ*B)
 simp only[eval_add,eval_mul,eval_map_apply,ak0,al3,eval_neg,hM,hL,map_mul]
 ring
end Family.bom
end
section
open Polynomial Finset ProximityPrize.Benchmark abk.Protocol
open scoped Classical
variable{E F σ:Type} [Field E][Field F]{f:Family}{b:f.bom}
 {ι:K →+* E}{u:E}{ρ:E →+* F}{v:F}
 {D:MvPolynomial σ E}{P Q:Polynomial (MvPolynomial σ E)}
 {φ:MvPolynomial σ E →+* F}{V W:Polynomial F}{n t y x:ℕ}
structure f2K(b:f.bom) (ι:K →+* E) (u:E)
  (φ:MvPolynomial σ E →+* F)(ρ:E →+* F)
  (D:MvPolynomial σ E)(P Q:Polynomial (MvPolynomial σ E))
  (V W:Polynomial F)(v:F)(n:ℕ):Prop where
 coeff:∀y,φ (MvPolynomial.C y)=ρ y
 ae6:∀i,ak0 ι u i≠0
 agu:∀c,v≠ρ c
 ak6:ajW φ D P Q V W n
 left:eval 0 V=eval 0 ((b.shift ι u).P.map ρ)-v*eval 0 ((b.shift ι u).Q.map ρ)
 right:eval 0 W=eval 0 ((b.shift ι u).R.map ρ)-v*eval 0 ((b.shift ι u).S.map ρ)
namespace f2K
variable(h:f2K b ι u φ ρ D P Q V W v n)
include h in
theorem akF:¬ Polynomial.X∣V:=by
 refine akX h.agu ?_ h.left
 intro hq hp
 have H:=(b.shift ι u).amb h.ae6
 apply H
 rw[hp,hq,zero_mul,zero_mul,sub_zero]
include h in
theorem akG:¬ Polynomial.X∣W:=by
 refine akX h.agu ?_ h.right
 intro hs hr
 have H:=(b.shift ι u).amb h.ae6
 apply H
 rw[hs,hr,mul_zero,mul_zero,sub_zero]
end f2K
end
section
open Polynomial Finset abk.Geometry ProximityPrize.Benchmark abk.Protocol
open scoped Classical
variable{E F σ:Type} [Field E][Field F]
 {f:Family}{b:f.bom}{z:K}{ι:K →+* E}{u:E}
 {ρ:E →+* F}{s:Finset I}{g:Duo P1.node f.r s 132168}
 {D:MvPolynomial σ E}{V W:Polynomial (MvPolynomial σ E)}
 {φ:MvPolynomial σ E →+* F}{A B:Polynomial F}{n t y x:ℕ}
namespace Family.bom
/-- Extra hits lower the degree of the two locator coefficients. We only
need a bounded fraction of the improvement in the rectangular minor. -/
def aln(b:f.bom)(z:K):ℕ:=
 min (18880-b.d) (min 5000 ((f.akt z).card-178276))
def akp(b:f.bom)(z:K):=18880-b.aln z
theorem alz(b:f.bom)(hz:z∈f.aaR)(ι:K →+* E)(u:E)
  (hy:b.d≤y):
  ∃l:b.ajU z,Short (translate ι u l.M) (translate ι u (-l.L))
   (y+b.d) (y-b.d) (y+b.akp z):=by
 have hmass:178276≤(f.akt z).card:=f.mass z hz
 have hmiss:(f.akO z).natDegree+(f.akt z).card=262144:=by
  rw[Family.akO,akI,Family.akR,card_compl,IRSProfile.card_index]
  have h:(f.akt z).card≤262144:=by rw[←IRSProfile.card_index];exact card_le_univ _
  omega
 have hfit:Fit 132168 (216036-b.aln z) (f.g z*f.akO z) (f.akO z):=by
  have hd:=b.aj9 hz
  unfold aln
  exact⟨natDegree_mul_le.trans (by omega),.inr (by omega)⟩
 obtain⟨L,M,hL,hM,hp,hq⟩:=b.solve P1.node.injective (f.akl z) hfit
 have hL':Small b.a 216036 L:=hL.imp_right (fun h=>h.trans (Nat.sub_le ..))
 have hM':Small b.b 216036 M:=hM.imp_right (fun h=>h.trans (Nat.sub_le ..))
 let l:b.ajU z:=⟨L,M,hL',hM',hp,hq⟩
 refine⟨l,?_,?_⟩
 · rw[al2]
   dsimp only[l,akp]
   have:=b.ali
   have hr:=b.range
   unfold Small at hM
   have hs:b.aln z≤18880-b.d:=min_le_left ..
   generalize b.aln z=k at hs hM ⊢
   rcases hM with e|e
   · rw[e,natDegree_zero];omega
   omega
 · rw[al2,natDegree_neg]
   dsimp only[l,akp]
   have:=b.akD
   unfold Small at hL
   have hs:b.aln z≤18880-b.d:=min_le_left ..
   generalize b.aln z=k at hs hL ⊢
   rcases hL with e|e
   · rw[e,natDegree_zero];omega
   omega
theorem ale
  (r:(b.shift ι u).Residual (g.shift ι u) ρ A B t)
  (hnz:∀i,ak0 ι u i≠0)
  (hx:b.d≤x)(hxy:x<y)(hy:18880≤y)(hn:2*y≤n)
  (e:(Fin (x+y) ⊕ Fin (y-x)) ≃ Col (y+b.d) (y-b.d))
  (h:Common φ ρ e D V W A B){i:I}(hi:i∈s):
  ∃P,φ P≠0∧Cost D V W n (x*x-b.d*b.d+2*x+(y-x)*(t+1)) P ∧
   ∀z∈f.aaR, ∀j,b.ajY ι u D V W n z j →
    ajV φ j (if i∈f.akt z then x-b.akp z else y-b.akp z) P:=by
 obtain⟨L,M,hLM⟩:=r.akM hnz i (t+(y-x))
 let v:=ak0 ι u i
 have hd:b.d≤y:=hx.trans hxy.le
 refine⟨witness e D V W t L M v,h.proper _ _ _ _ (r.alp i) (r.akE hi) hLM,
  ?_,fun z hz j hj=> ?_⟩
 · intro w c hD hB
   have hw:=hB.witness hD e L M v (d:=b.d) (x:=x) (t:=t)
    (by omega) (by omega) (by omega) hx (by omega)
   rw[←add_mul] at hw
   have he:alZ b.d x (y-x) t+(x+y)=x*x-b.d*b.d+2*x+(y-x)*(t+1):=by
    rw[alZ,mul_add (y-x) t 1,mul_one]
    omega
   rwa[he] at hw
 obtain⟨l,ht⟩:=b.alz hz ι u hd
 have hy0:b.akp z≤y:=(Nat.sub_le ..).trans hy
 have hh:=hj.present l
 generalize hδ:b.akp z=δ at ht hy0 ⊢
 split_ifs with hm
 · apply Ideal.mem_sup_right
   by_cases hl:δ≤x
   · exact amd L M v hh (by omega) ht (by omega)
   rw[show x-δ=0 by omega]
   exact aku.mpr fun _ h'=>(Nat.not_lt_zero _ h').elim
 have hm':i∈f.akR z:=mem_compl.mpr hm
 obtain⟨c,hc,hvalue⟩:=l.matched r hi hm'
 exact h.aj1 L M _ _ _ v _ (r.alp i) hLM hh (by omega) ht (by omega) hc hvalue
end Family.bom
end
end aaa
end
-- Arc003
noncomputable section
namespace aaa
section
open Polynomial Finset abk.Geometry ProximityPrize.Benchmark abk.Protocol
open scoped Classical
variable{E F σ:Type} [Field E][Field F]{f:Family}{b:f.bom}
 {ι:K →+* E}{u:E}{ρ:E →+* F}
 {D:MvPolynomial σ E}{G:ℕ→MvPolynomial σ E}
 {φ:MvPolynomial σ E →+* F}{n c:ℕ}{w:σ→ℕ}
namespace Family.bom
def anr(b:f.bom)(ι:K →+* E)(u:E)
  (D:MvPolynomial σ E)(G:ℕ→MvPolynomial σ E)(n:ℕ):=
 defect D G n (translate ι u b.P) (translate ι u b.Q)
def ans(b:f.bom)(ι:K →+* E)(u:E)
  (D:MvPolynomial σ E)(G:ℕ→MvPolynomial σ E)(n:ℕ):=
 defect D G n (translate ι u b.R) (translate ι u b.S)
theorem ant(b:f.bom)(ι:K →+* E)(u:E)
  (hD:abo w c D)(hG:∀i<n,abo w (i*c+c) (G i)):
  ajS w c c n (b.anr ι u D G n) (b.ans ι u D G n):=
 ⟨amy hD hG _ _,amy hD hG _ _⟩
theorem anv(b:f.bom)(ι:K →+* E)(u:E)(z:K){j:σ→E}
  (hD:MvPolynomial.eval j D≠0)
  (hG:∀i<n,MvPolynomial.eval j (G i) =
   (MvPolynomial.eval j D)^i*(translate ι u (f.g z)).coeff i):
  b.ajY ι u D (b.anr ι u D G n) (b.ans ι u D G n) n z j:=by
 have H (P Q:Polynomial K) (i:ℕ) (hi:i<n):
   MvPolynomial.eval j ((defect D G n (translate ι u P) (translate ι u Q)).coeff i) =
   (MvPolynomial.eval j D)^i*(translate ι u (P-f.g z*Q)).coeff i:=by
  have hh:=amz (ρ:=RingHom.id E) (φ:=MvPolynomial.eval j) (fun c=>MvPolynomial.eval_C c) hG
   (translate ι u P) (translate ι u Q) i hi
  rw[Polynomial.map_id,Polynomial.map_id,mul_comm (translate ι u Q),
   ←al4,←anF] at hh
  exact hh
 exact⟨hD,H _ _,H _ _⟩
end Family.bom
end
section
open Finset Polynomial ProximityPrize.Benchmark abk.Protocol
open scoped Classical
namespace Distribution
variable{f:Family}(p:Distribution f){s:Finset I}
/-- At large minimum hit probability, the pair-intersection bound controls
the contribution of each individual label, even after truncating the saving. -/
theorem f2Q(b:f.bom)(hd:b.d≤13500){i:I}
  (hmin:∀j∈s,p.hit i≤p.hit j)(hi:1-p.hit i≤1/3)
  (z:K)(hz:z∈p.support):
  (s ∩ f.akt z).card≤178276+4*b.aln z:=by
 have hs: ∑j∈s ∩ f.akt z,p.hit j≤132173:=by
  rw[p.anA]
  have hh:=p.except (fun y=>((s ∩ f.akt z) ∩ f.akt y).card) 132168 z
   (by rw[←IRSProfile.card_index];exact card_le_univ _) (by
     intro y hy hne
     have hd:=f.anb b.aj9 (p.inside hz) (p.inside hy) hne.symm
     rw[inter_assoc]
     exact(card_le_card (inter_subset_right (s₁:=s))).trans (hd.trans (by decide)))
  exact hh.trans_eq (by norm_num)
 have hf:∀j∈s ∩ f.akt z,(2:ℝ)/3≤p.hit j:=by
  intro j hj
  exact le_trans (by linarith only[hi]) (hmin j (mem_inter.mp hj).1)
 have hconst:=(sum_le_sum hf).trans hs
 rw[sum_const,nsmul_eq_mul] at hconst
 have hu:(s ∩ f.akt z).card≤198276:=by
  exact_mod_cast (show((s ∩ f.akt z).card:ℝ)≤198276 by linarith only[hconst])
 have ht:(s ∩ f.akt z).card≤(f.akt z).card:=card_le_card inter_subset_right
 unfold Family.bom.aln
 omega
def f2O(b:f.bom):= ∑z∈p.support,p.weight z*(b.aln z:ℝ)
theorem f2M(b:f.bom)(hd:b.d≤13500){i:I}
  (hmin:∀j∈s,p.hit i≤p.hit j)(hi:1-p.hit i≤1/3):
  (s.card:ℝ)*(1-(1-p.hit i))≤178276+4*p.f2O b:=by
 rw[sub_sub_cancel]
 have h:=sum_le_sum hmin
 rw[sum_const,nsmul_eq_mul,p.anA] at h
 refine h.trans ?_
 calc
  _≤ ∑z∈p.support,(p.weight z*178276+4*(p.weight z*(b.aln z:ℝ))):=by
   apply sum_le_sum
   intro z hz
   have hc:((s ∩ f.akt z).card:ℝ)≤178276+4*(b.aln z:ℝ):=by
    exact_mod_cast (p.f2Q b hd hmin hi z hz).trans (Nat.add_le_add_right (by decide:178276≤178276) _)
   exact(mul_le_mul_of_nonneg_left hc (p.pos z hz)).trans_eq (by ring)
  _=_:=by rw[sum_add_distrib, ←sum_mul, ←mul_sum,p.total,one_mul];rfl
theorem f2U(hdeg:∀{z},z∈f.aaR→(f.g z).natDegree≤132168)
  (b:Duo P1.node f.r s 132168)(hsz:s.card≤b.a+83868):
  ∑i∈s,p.hit i≤(b.a:ℝ)+2:=by
 let v (y:K):=(s ∩ f.akt y).card
 rw[p.anA]
 have singled:∃z:K, ∀y,y∈p.support→y≠z→ b.P≠f.g y*b.Q:=by
  by_cases he:∃z∈p.support,b.P=f.g z*b.Q
  · obtain⟨z,hz,hp⟩:=he
    refine⟨z,fun y hy hne H=> ?_⟩
    have hq:b.Q≠0:=by
     intro h
     apply b.amA
     simp[hp,h]
    exact f.distinct (p.inside hy) (p.inside hz) hne
     (mul_right_cancel₀ hq (H.symm.trans hp))
  · exact⟨0,fun y hy _ hp=>he ⟨y,hy,hp⟩⟩
 obtain⟨z,hz⟩:=singled
 apply p.amD v b.a z
 · exact(card_le_card (inter_subset_left (s₁:=s) (s₂:=f.akt z))).trans hsz
 intro y hy hne
 have ht:v y≤(b.P-f.g y*b.Q).natDegree:=by
  apply Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero
   (sub_ne_zero.mpr (hz y hy hne)) P1.node.injective.injOn
  intro i hi
  obtain⟨hi,hj⟩:=mem_inter.mp hi
  rw[eval_sub,eval_mul,f.am3.mp hj,b.left i hi,sub_self]
 apply ht.trans
 apply(natDegree_sub_le ..).trans
 refine max_le b.akj.num ?_
 rcases b.akj.den with hq|hq
 · simp[hq]
 apply natDegree_mul_le.trans
 have:=hdeg (p.inside hy)
 omega
theorem f2P(hdeg:∀{z},z∈f.aaR→(f.g z).natDegree≤132168)
  (b:Duo P1.node f.r s 132168)(hs:s.Nonempty)
  (hsz:s.card≤b.a+83868):
  ∃i∈s,0≤1-p.hit i ∧
   (s.card:ℝ)-b.a-2≤ s.card*(1-p.hit i)∧(∀j∈s,p.hit i≤p.hit j):=by
 obtain⟨i,hi,hmin⟩:=exists_min_image s p.hit hs
 refine⟨i,hi,sub_nonneg.mpr (p.amL i),?_,hmin⟩
 · have hx:=(sum_le_sum hmin).trans (p.f2U hdeg b hsz)
   rw[sum_const,nsmul_eq_mul] at hx
   linarith only[hx]
/-- A rectangular minor of order at least x₀−Δ on the hits and β−Δ on
misses contradicts the distribution inequality. The use of natural truncated
subtraction at the hits includes the case x₀<Δ. -/
theorem f2R(b:f.bom){r:bon}(hr:r.Valid b.d)
  (g:Duo P1.node f.r s 132168)(hs:s.Nonempty){x₀ A:ℕ}
  (hx₁:b.d≤x₀)(hx₂:x₀≤r.alpha)
  (ha:A+g.a+64988≤x₀+s.card)
  (hm:∀i∈s,(r.c:ℝ) *
    ∑z∈p.support,p.weight z*(if i∈f.akt z then ((x₀-b.akp z:ℕ):ℝ)
     else ((r.beta-b.akp z:ℕ):ℝ)) ≤
    ((x₀*x₀-b.d*b.d+2*x₀+(r.beta-x₀)*(A+1):ℕ):ℝ)):False:=by
 have bound:=b.anj P1.node.injective g (subset_univ _)
 have hsize:s.card≤64988+b.d+g.a:=by
  have:=b.akD
  have:=b.ali
  have:=g.sum
  omega
 have hsz:s.card≤g.a+83868:=by have:=b.range;omega
 obtain⟨i,hi,hμ,hfloor,hmin⟩:=p.f2P b.aj9 g hs hsz
 have hu:(s.card:ℝ)-g.a≤64988+b.d:=by
  rw[sub_le_iff_le_add]
  exact_mod_cast hsize
 have hn:(s.card:ℝ)≤262144:=by
  exact_mod_cast (show s.card≤262144 by rw[←IRSProfile.card_index];exact card_le_univ _)
 have hδ:0≤p.f2O b:=
  sum_nonneg (fun z hz=>mul_nonneg (p.pos z hz) (Nat.cast_nonneg _))
 have hcross:=hr.ami hu hn hμ
  (by linarith only[p.amM i]) hδ hfloor (fun hd=>p.f2M b hd hmin)
 apply hr.impossible (s:=(x₀:ℝ)) (by exact_mod_cast hx₂) hu hcross
 obtain⟨_,_,_,_,amP,_,_,hα,hβ,_,_,he⟩:=hr.aay
 have hbx:x₀≤r.beta:=hx₂.trans hβ.le
 have hbx':(x₀:ℝ)≤r.beta:=by exact_mod_cast hbx
 have hA:(A:ℝ)+g.a+64988≤x₀+(s.card:ℝ):=by exact_mod_cast ha
 have hA':=mul_le_mul_of_nonneg_left
  (show(A:ℝ)+1≤x₀+((s.card:ℝ)-g.a)-64987 by linarith only[hA])
  (sub_nonneg.mpr hbx')
 have hc:=hm i hi
 have hupper:(r.beta:ℝ)≤120000:=by
  exact_mod_cast (show r.beta≤120000 by omega)
 have hgap:(r.beta:ℝ)-x₀≤120000:=by
  linarith only[hupper,Nat.cast_nonneg (α:=ℝ) x₀]
 have hgain:(x₀:ℝ)-18880+(r.beta-x₀)*(1-p.hit i+p.f2O b/120000) ≤
   ∑z∈p.support,p.weight z*(if i∈f.akt z then ((x₀-b.akp z:ℕ):ℝ)
     else ((r.beta-b.akp z:ℕ):ℝ)):=by
  calc
   _≤(x₀:ℝ)-18880+(r.beta-x₀)*(1-p.hit i)+p.f2O b:=by
    linarith only[mul_le_mul_of_nonneg_right hgap hδ]
   _=(∑z∈p.support,p.weight z*(if i∈f.akt z then (x₀:ℝ)-18880
     else (r.beta:ℝ)-18880))+p.f2O b:=by rw[p.anx];ring
   _≤_:=by
    unfold f2O
    rw[←sum_add_distrib]
    apply sum_le_sum
    intro z hz
    rw[←mul_add]
    apply mul_le_mul_of_nonneg_left _ (p.pos z hz)
    have hbase (w:ℕ):(w:ℝ)-18880+b.aln z≤((w-b.akp z:ℕ):ℝ):=by
     have h:w+b.aln z≤w-b.akp z+18880:=by
      unfold Family.bom.akp
      have hh:b.aln z≤18880:=(min_le_left ..).trans (Nat.sub_le ..)
      omega
     have h':=(Nat.cast_le (α:=ℝ)).mpr h
     rw[Nat.cast_add,Nat.cast_add,Nat.cast_ofNat] at h'
     linarith only[h']
    split_ifs<;>exact hbase _
 have hw:=(mul_le_mul_of_nonneg_left hgain (Nat.cast_nonneg (α:=ℝ) r.c)).trans hc
 rw[Nat.cast_add,Nat.cast_add,Nat.cast_sub (Nat.mul_le_mul hx₁ hx₁)] at hw
 push_cast at hw
 rw[Nat.cast_sub hbx] at hw
 linarith only[hw,hA']
end Distribution
end
section
open Polynomial Finset ProximityPrize.Benchmark abk.Protocol
open scoped Classical
variable{E F σ:Type} [Field E][Field F]{f:Family}{b:f.bom}
 {ι:K →+* E}{u:E}{ρ:E →+* F}{v:F}
 {D:MvPolynomial σ E}{P Q:Polynomial (MvPolynomial σ E)}
 {φ:MvPolynomial σ E →+* F}{V W:Polynomial F}{n t y x:ℕ}
section
namespace f2K
variable(h:f2K b ι u φ ρ D P Q V W v n)
include h in
theorem anf(p:Primitive V W b.d x t)(ht:0<t):
  (b.shift ι u).akT ρ p.A p.B≠0:=by
 let d:=b.shift ι u
 exact p.akW d ρ v h.ae6 ht h.left h.right
end f2K
end
section
theorem f2V{k:ℕ}(hk:k=262144)(hx:x≤64988):
  197156+x<k+132168:=by omega
theorem f2S{s:Finset I}{a t:ℕ}(h:t+a+sᶜ.card=197156+x):
  t+a+64988≤x+s.card:=by
 have hs:=card_add_card_compl s
 rw[IRSProfile.card_index] at hs
 omega
namespace f2K
variable(h:f2K b ι u φ ρ D P Q V W v n)
include h in
theorem residual(p:Primitive V W b.d x t)(ht:0<t)(hx:x≤64988):
  ∃(s:Finset I) (g:Duo P1.node f.r s 132168) (A:ℕ),
   s.Nonempty∧A+g.a+64988≤x+s.card ∧
   Nonempty ((b.shift ι u).Residual (g.shift ι u) ρ p.A p.B A):=by
 let d:=b.shift ι u
 have hq:=h.anf p ht
 have ha:d.a+p.A.natDegree≤197156+x:=by
  change b.a+p.A.natDegree≤_
  have:=b.akD
  have:=p.aj7
  omega
 have hb:d.b+p.B.natDegree≤197156+x:=by
  change b.b+p.B.natDegree≤_
  have:=b.ali
  have:=p.aj8
  omega
 have hn:=f2V (k:=Fintype.card I) IRSProfile.card_index hx
 obtain⟨s,g,A,hs,hA,hG⟩:=d.ank (n:=197156+x) ha hb hq hn
 exact⟨s,g,A,hs,f2S hA,hG⟩
end f2K
end
end
section
open Polynomial Finset abk.Geometry ProximityPrize.Benchmark abk.Protocol
open scoped Classical
section
variable{E F σ:Type} [Field E][Field F]{f:Family}{b:f.bom}
 {ι:K →+* E}{u:E}{ρ:E →+* F}{v:F}{r:bon}
 {D:MvPolynomial σ E}{P Q:Polynomial (MvPolynomial σ E)}
 {φ:MvPolynomial σ E →+* F}{V W:Polynomial F}{n t y x:ℕ}
structure f2J(b:f.bom) (ι:K →+* E) (u:E)
  (φ:MvPolynomial σ E →+* F)(D:MvPolynomial σ E)(P Q:Polynomial (MvPolynomial σ E))
  (n:ℕ)(r:bon) where
 valid:r.Valid b.d
 amB:2*r.beta≤n
 p:Distribution f
 j:K→σ→E
 afs:∀z∈p.support,b.ajY ι u D P Q n z (j z)
 cut:∀(R:MvPolynomial σ E) (height:ℕ) (order:K→ℕ),
  φ R≠0→ Cost D P Q n height R→(∀z∈p.support,order z≤262144) →
  (∀z∈p.support,ajV φ (j z) (order z) R) →
  (r.c:ℝ)*(∑z∈p.support,p.weight z*(order z:ℝ))≤(height:ℝ)
namespace f2J
variable(C:f2J b ι u φ D P Q n r)
 (h:f2K b ι u φ ρ D P Q V W v n)
include C in
theorem singular(h₁:r.alpha≤y)(h₂:y≤r.beta):
  φ (square P Q (y+b.d) (y-b.d)).det=0:=by
 by_contra hne
 obtain⟨hd,_,_,_,_,_,_,ha,_,hbeta,_,_⟩:=C.valid.aay
 have hy:18880≤y:=ha.le.trans h₁
 have hn:2*y≤n:=(Nat.mul_le_mul_left _ h₂).trans C.amB
 generalize hδ:(18880:ℕ)=δ at hd hy
 have hs (z:K) (hz:z∈C.p.support):=
  Family.bom.ajY.square (C.afs z hz) (C.p.inside hz) hδ hy hn
 have hk:=C.cut _ _ (fun _=>y-δ) hne (alC (hd.trans hy) hn)
  (fun _ _=>by omega) (fun z hz=>Ideal.mem_sup_right (hs z hz))
 rw[←hδ,←sum_mul,C.p.total,one_mul] at hk
 have hx:r.c*(y-18880)≤y*y-b.d*b.d+2*y:=by exact_mod_cast hk
 have hdy:=Nat.mul_le_mul (hd.trans hy) (hd.trans hy)
 have he:=C.valid.determinant h₁ h₂
 omega
include C h in
theorem primitive:∃x,b.d≤x∧x<r.alpha ∧
  Nonempty (Primitive V W b.d x (r.beta+x)):=by
 obtain⟨hd,_,_,_,_,_,_,ha,hb,_,_,_⟩:=C.valid.aay
 refine amT (hd.trans_lt ha) hb.le h.akF h.akG ?_
 intro y h₁ h₂
 have hn:2*y≤n:=(Nat.mul_le_mul_left _ h₂).trans C.amB
 exact(h.ak6.alG (by omega:y+b.d+(y-b.d)≤n)).mp (C.singular h₁ h₂)
include C h in
theorem impossible : False := by
  obtain ⟨hd,_,_,_,_,_,_,ha,hb,hbeta,halpha,_⟩ := C.valid.aay
  obtain ⟨x,hx,hx',p⟩ := C.primitive h
  let p' := Classical.choice p
  obtain ⟨s,g,T,hs,hT,H⟩ := h.residual p' (by omega) (by omega)
  let e : (Fin (x+r.beta) ⊕ Fin (r.beta-x)) ≃ Col (r.beta+b.d) (r.beta-b.d) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_sum,Fintype.card_sum]
                              simp only [Fintype.card_fin];omega)
  have hm : x+r.beta ≤ n := (show x+r.beta ≤ 2*r.beta by omega).trans C.amB
  let c := Classical.choice (p'.common h.coeff h.ak6 h.akF
    (by omega) (by omega) (by omega) (by omega) hm (by omega) e)
  apply C.p.f2R b C.valid g hs hx hx'.le hT
  intro i hi
  obtain ⟨R,hne,hw,ho⟩ := Family.bom.ale (Classical.choice H)
    h.ae6 hx (hx'.trans hb) (ha.trans hb).le C.amB e c hi
  have hc := C.cut R _ (fun z => if i ∈ f.akt z then x-b.akp z else r.beta-b.akp z) hne hw
    (fun z _ => by split_ifs <;> omega) (fun z hz => ho z (C.p.inside hz) _ (C.afs z hz))
  simpa only [Nat.cast_ite] using hc
end f2J
end
section
variable{E F σ τ:Type} [Field E][Field F][Finite τ]
 {f:Family}{b:f.bom}{ι:K →+* E}{u:E}{ρ:E →+* F}{v:F}
 {D:MvPolynomial σ E}{P Q:Polynomial (MvPolynomial σ E)}
 {φ:MvPolynomial σ E →+* F}{V W:Polynomial F}{n t l h c:ℕ}
 {T:Finset K}{S:Ideal (MvPolynomial τ E)}{r:bon}{j:K→τ→E}
namespace f2K
variable(H:f2K b ι u φ ρ D P Q V W v n)
include H in
theorem am7(hn:0<n):
  ∃G,Cost D P Q n 1 G∧ ∀c,φ G≠ρ c:=by
 have hL:=H.ak6.left 0 hn
 have hR:=H.ak6.right 0 hn
 rw[pow_zero,one_mul] at hL hR
 let d:=b.shift ι u
 by_cases hq:eval 0 d.Q≠0
 · refine⟨P.coeff 0,fun w c _ hB=> ?_,?_⟩
   · simpa only[zero_mul,zero_add,one_mul] using hB.left 0 hn
   rw[hL]
   exact am6 H.agu hq H.left
 have hs:eval 0 d.S≠0:=by
  intro hs
  apply d.amb H.ae6
  rw[not_not.mp hq,hs,mul_zero,zero_mul,sub_zero]
 refine⟨Q.coeff 0,fun w c _ hB=> ?_,?_⟩
 · simpa only[zero_mul,zero_add,one_mul] using hB.right 0 hn
 rw[hR]
 exact am6 H.agu hs H.right
include H in
theorem separator(hn:0<n)(x:σ→E):
  ∃G,φ G≠0∧Cost D P Q n 1 G∧ajV φ x 1 G:=by
 obtain⟨G,hG,hc⟩:=H.am7 hn
 refine⟨G-MvPolynomial.C (MvPolynomial.eval x G),?_,fun w c hD hB=> ?_,?_⟩
 · rw[map_sub,H.coeff,sub_ne_zero]
   exact hc _
 · exact(hG w c hD hB).sub ((abo.const _).mono (Nat.zero_le _))
 apply Ideal.mem_sup_right
 rw[afF,MvPolynomial.aeval_eq_eval,map_sub,MvPolynomial.eval_C,sub_self]
end f2K
namespace Chart
variable(C:Chart φ S D P Q n l)
 (hl:amf S T j l r.c 262144 t)
 (H:f2K b ι u φ ρ D P Q V W v n)
include C H hl in
theorem f2L(hr:r.Valid b.d)(hn:0<n){z:K}(hz:z∈T):
  262144*amf.weight S T j t z≤5:=by
 let ord:=fun y:K=>if z=y then 1 else (0:ℕ)
 obtain⟨G,hG,hc,he⟩:=H.separator hn (C.point (j z))
 have hh:=C.amu hl (ord:=ord) hG hc
  (fun _ _=>by unfold ord;split_ifs<;>decide) (by
   intro y hy
   unfold ord
   split_ifs with h
   · subst y
     exact he
   apply Ideal.mem_sup_right
   exact aku.mpr fun _ h'=>(Nat.not_lt_zero _ h').elim)
 have hh':(r.c:ℝ)*amf.weight S T j t z≤1:=by
  simpa[ord,mul_ite,hz] using hh
 have hc:(95000:ℝ)≤r.c:=by exact_mod_cast hr.aay.2.2.2.1
 have hp:0≤amf.weight S T j t z:=by unfold amf.weight;positivity
 linarith only[hh',mul_le_mul_of_nonneg_right hc hp,hp]
include C H in
theorem boq(hr:r.Valid b.d)(hn:2*r.beta≤n)
  (ht:T⊆f.aaR)(hu:Set.InjOn j (T:Set K))(hs:S.IsPrime)(hd:dim S=1)
  (hj:∀z∈T,b.ajY ι u D P Q n z (C.point (j z))):
  Cap (volume S (T.image j)) 1 (amx S l r.c):=by
 by_contra agl
 obtain⟨m,hm⟩:=am8 agl (262144*l)
 rw[Nat.cast_mul,Nat.cast_ofNat] at hm
 have h₀:amf S T j l r.c 262144 m:=⟨hs,hd,hu,C.scale,hm⟩
 have hp:0<n:=by
  obtain⟨_,_,_,_,_,_,_,ha,hb,_⟩:=hr.aay
  omega
 let p:Distribution f:=⟨T,ht,amf.weight S T j m,
  fun z _=>by unfold amf.weight;positivity,h₀.total,
  fun z hz=>C.f2L h₀ H hr hp hz⟩
 let boq:f2J b ι u φ D P Q n r:=
  ⟨hr,hn,p,fun z=>C.point (j z),hj,fun R h order hne hc ho hv=>
   C.amu h₀ hne hc ho hv⟩
 exact boq.impossible H
end Chart
end
section
variable{E F σ τ:Type} [Field E][Field F][Finite τ]
 {f:Family}{b:f.bom}{ι:K →+* E}{u:E}{ρ:E →+* F}
 {D:MvPolynomial σ E}{G:ℕ→MvPolynomial σ E}
 {φ:MvPolynomial σ E →+* F}{n c l:ℕ}{w:σ→ℕ}
namespace Family.bom
theorem anu(b:f.bom)(ι:K →+* E)(u:E)
  (hf:∀i,ak0 ι u i≠0)
  (hφ:∀c,φ (MvPolynomial.C c)=ρ c)
  (hD:φ D≠0)(hm:∀c,φ (G 0)≠ρ c)(hn:0<n):
  f2K b ι u φ ρ D (b.anr ι u D G n) (b.ans ι u D G n)
   ((translate ι u b.P).map ρ-(translate ι u b.Q).map ρ*anG φ D G n)
   ((translate ι u b.R).map ρ-(translate ι u b.S).map ρ*anG φ D G n)
   (φ (G 0)) n:=by
 refine⟨hφ,hf,hm,⟨hD,amz hφ (anH hD G) _ _,
  amz hφ (anH hD G) _ _⟩,?_,?_⟩
 · rw[eval_sub,eval_mul,anI φ D G hn,mul_comm _ (φ (G 0))]
   rfl
 rw[eval_sub,eval_mul,anI φ D G hn,mul_comm _ (φ (G 0))]
 rfl
end Family.bom
end
end
section
open MvPolynomial Finset abk.Geometry ProximityPrize.Benchmark abk.Protocol
open scoped Classical
variable{E F σ τ:Type} [Field E][Field F]
 {f:Family}{b:f.bom}{ι:K →+* E}{u:E}{ρ:E →+* F}
 {D:MvPolynomial σ E}{G:ℕ→MvPolynomial σ E}
 {P Q:Polynomial (MvPolynomial σ E)}
 {φ:MvPolynomial σ E →+* F}{n c l:ℕ}{w:σ→ℕ}
namespace Embedding
variable(B:Embedding E σ τ)
variable[Finite τ]{r:bon}{T:Finset K}{j:K→σ→E}
theorem boq(hr:r.Valid b.d)(hn:2*r.beta≤n)(hl:0<l)
  (hf:∀i,ak0 ι u i≠0)(hφ:∀c,φ (MvPolynomial.C c)=ρ c)
  (hD:φ D≠0)(hm:∀c,φ (G 0)≠ρ c)
  (h:B.amh D (b.anr ι u D G n) (b.ans ι u D G n) n l)
  (hd:dim (B.pull (RingHom.ker φ))=1)
  (ht:T⊆f.aaR)(hj:Set.InjOn j (T:Set K))
  (hu:∀z∈T,eval (j z) D≠0)
  (hG:∀z∈T, ∀i<n,eval (j z) (G i) =
   (eval (j z) D)^i*(translate ι u (f.g z)).coeff i):
  Cap (volume (B.pull (RingHom.ker φ)) (T.image (B.image ∘ j))) 1
   (amx (B.pull (RingHom.ker φ)) l r.c):=by
 have hi:0<n:=by
  obtain⟨_,_,_,_,_,_,_,ha,hb,_⟩:=hr.aay
  omega
 have H:=b.anu ι u hf hφ hD hm hi
 have hp:(B.pull (RingHom.ker φ)).IsPrime:=
  (RingHom.ker_isPrime φ).comap B.afH
 have hji:Set.InjOn (B.image ∘ j) (T:Set K):=
  fun _ hx _ hy he=>hj hx hy (B.image_inj he)
 refine(B.aeX φ hl h).boq H hr hn ht hji hp hd (fun z hz=> ?_)
 rw[Function.comp_apply,B.amo]
 exact b.anv ι u z (hu z hz) (hG z hz)
end Embedding
end
end aaa
end
-- Arc004
noncomputable section
namespace aaa
section
open MvPolynomial Finset abk.Geometry
open scoped Classical
variable{E σ:Type} [Field E][Fintype σ]{n a b c l:ℕ}
namespace Box
variable(p:Box σ)
theorem f2T{f:Family}(B:f.bom)(ι:abk.Protocol.K →+* E)
  (u:E){D:MvPolynomial σ E}{G:ℕ→MvPolynomial σ E}
  (ha:l*a≤p.a)(hb:l*b≤p.b)
  (h₁:abo p.S a D)(h₂:abo p.T b D)
  (h₃:∀i<n,abo p.S (i*a+a) (G i))
  (h₄:∀i<n,abo p.T (i*b+b) (G i)):
  (p.aeX E).amh D (B.anr ι u D G n) (B.ans ι u D G n) n l:=by
 intro R h hR
 exact p.power (hR _ _ h₁ (B.ant ι u h₁ h₃))
  (hR _ _ h₂ (B.ant ι u h₂ h₄)) ha hb
end Box
end
section
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical
variable{E F σ:Type} [Field E][Field F][Fintype σ]
 {f:Family}{b:f.bom}{ι:K →+* E}{u:E}{ρ:E →+* F}
 {D:MvPolynomial σ E}{G:ℕ→MvPolynomial σ E}
 {φ:MvPolynomial σ E →+* F}{n a c l:ℕ}{r:bon}
 {T:Finset K}{j:K→σ→E}{B:Box σ}
attribute [-instance] Fintype.decidablePiFintype in
theorem anN.f2N(h:anN f ι u j T B l n D G)
  (hr:r.Valid b.d)(hn:2*r.beta≤n)
  (hφ:∀c,φ (MvPolynomial.C c)=ρ c)
  (hD:φ D≠0)(hm:∀c,φ (G 0)≠ρ c)
  (hd:dim (RingHom.ker φ)=1):
  Cap (volume (RingHom.ker φ) (T.image j)) 1
   (((r.c:ℚ)*leading B (RingHom.ker φ))/l):=by
 obtain⟨a,ha,h₁,h₃⟩:=h.first
 obtain⟨c,hc,h₂,h₄⟩:=h.second
 have H:(B.aeX E).amh D (b.anr ι u D G n) (b.ans ι u D G n) n l:=
  B.f2T b ι u ha hc h₁ h₂ h₃ h₄
 have he:=(B.aeX E).boq hr hn h.scale h.ae6 hφ hD hm H
  (((B.aeX E).dimension _).trans hd) h.inside h.inj h.unit h.agt
 rw[←Finset.image_image,(B.aeX E).volume_eq] at he
 exact he
end
end aaa
end
-- Arc005
noncomputable section
namespace aaa
section
open MvPolynomial Finset Filter abk.Geometry
open scoped Classical
variable{E σ τ J:Type} [Field E][Fintype σ]
 {P I:Ideal (MvPolynomial σ E)}{g:MvPolynomial σ E}
 {T:Finset J}{u:J→σ→E}{w v:J→ℕ}
 {d l:ℕ}{c b:ℚ}
open abk.Protocol
variable{f:Family}{basis:f.bom}{ι:K →+* E}{X₀:E}
 {D:MvPolynomial σ E}{G:ℕ→MvPolynomial σ E}{n:ℕ}{r:bon}
 {U S:Finset K}{j:K→σ→E}{B:Box σ}
attribute [-instance] Fintype.decidablePiFintype in
theorem anN.bor (h : anN f ι X₀ j U B l n D G)
    (hr : r.Valid basis.d) (hn : 2*r.beta ≤ n) (hl : l ≤ r.c)
    (hv : Set.InjOn (fun z => eval (j z) (G 0)) (U : Set K))
    (hp : P.IsPrime) (hd : dim P = 1) (hs : ∀ z ∈ U, j z ∈ zeroLocus E P) :
    Cap (load P U j (fun _ => 1)) 1 (((r.c:ℚ)/l)*coeff (B.aeX E) P 1) := by
  by_cases hu : U.card ≤ 1
  · refine agq hd ?_
    rw [le_div_iff₀ (Nat.cast_pos.mpr h.scale)]
    exact_mod_cast (Nat.mul_le_mul_right l hu).trans (by simpa using hl)
  obtain ⟨z,hz,z',hz',hne⟩ := Finset.one_lt_card.mp (lt_of_not_ge hu)
  obtain ⟨F,inst,φ,rfl⟩ := aot hp
  let ρ : E →+* F := φ.comp MvPolynomial.C
  have he {p : MvPolynomial σ E} (a : K) (ha : a ∈ U) (h₀ : φ p = 0) :
      eval (j a) p = 0 := by
    rw [←aeval_eq_eval]
    exact hs a ha p h₀
  have hD : φ D ≠ 0 := fun h₀ => h.unit z hz (he z hz h₀)
  have hm (c : E) : φ (G 0) ≠ ρ c := by
    intro h₀
    have h₁ : φ (G 0 - MvPolynomial.C c) = 0 := by rw [map_sub];exact sub_eq_zero.mpr h₀
    have h₂ (a : K) (ha : a ∈ U) : eval (j a) (G 0) = c := by
      have h₃ := he a ha h₁
      rwa [eval_sub,eval_C,sub_eq_zero] at h₃
    exact hne (hv hz hz' ((h₂ z hz).trans (h₂ z' hz').symm))
  have hh := h.f2N hr hn (ρ:=ρ) (fun _ => rfl) hD hm hd
  have hq : leading B (RingHom.ker φ) = coeff (B.aeX E) (RingHom.ker φ) 1 := by
    rw [leading,Polynomial.leadingCoeff,coeff]
    exact congrArg _ (((B.aeX E).dimension _).trans hd)
  rw [aph h.inj,div_mul_eq_mul_div,←hq]
  exact hh
theorem anN.dRH (h : anN f ι X₀ j U B l n D G)
    (hr : r.Valid basis.d) (hn : 2*r.beta ≤ n) (hl : l ≤ r.c)
    (hv : Set.InjOn (fun z => eval (j z) (G 0)) (U : Set K)) :
    aeR (B.aeX E) I U j (fun _ => 1) 1 ((r.c:ℚ)/l) := by
  intro P _ hp hd
  rw [←agp]
  exact (h.sub ago).bor hr hn hl (hv.mono ago) hp hd
    (fun _ hz => (agr.mp hz).2)
end
section
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {n b s v l w p:ℕ}{Q:MvPolynomial Coord E}{x:Coord→E}{i:Coord}
 {f:Family}{ι:K →+* E}{u:E}{j:K→ Coord→E}
 {T S:Finset K}{B:Box Coord}{r:bon}{basis:f.bom}
 {P:Ideal (MvPolynomial Coord E)}
theorem afR.bor(h:afR f ι u d j T i n)
  (hQ:Law Q i b w)(hc:af0 B l s v)(hb:2*(b-1)≤ s)
  (hw:2*(w-i.val)+1≤v)(hr:r.Valid basis.d)(hn:2*r.beta≤n)(hl:l≤r.c)
  (hp:P.IsPrime)(hd:dim P=1)
  (hs:∀z∈T,j z∈zeroLocus E P)(hq:Q∈P)(ha:pderiv i Q∉P):
  Cap (load P T j (fun _=>1)) 1 (((r.c+1:ℚ)/l)*coeff (B.aeX E) P 1):=by
 rw[add_div]
 apply ao8 h.inj hp hd ha (hQ.allowed hc hb hw)
 let S:=T.filter fun z=>eval (j z) (pderiv i Q)≠0
 have hs':S⊆T:=filter_subset _ _
 have H:=h.sub hs' (le_refl i)
 have hv (z:K) (hz:z∈S):eval (j z) Q=0:=by
  rw[←aeval_eq_eval]
  exact hs _ (hs' hz) Q hq
 have hon:=H.afe hQ hc hb hw hv (fun z hz=>(mem_filter.mp hz).2)
 refine hon.bor hr hn hl ?_ hp hd (fun z hz=>hs z (hs' hz))
 simpa only[aeH.flow,eval_X,Implicit.agt] using H.values
theorem afR.boq[CharP E p](h:afR f ι u d j T i n)
  (hQ:Law Q i b w)(hi:i∈Q.vars)(hchar:b<p)
  (hc:af0 B l s v)(hb:2*(b-1)≤ s)(hw:2*(w-i.val)+1≤v)
  (hr:r.Valid basis.d)(hn:2*r.beta≤n)(hl:l≤r.c):
  aeR (B.aeX E) (Ideal.span {Q}) T j (fun _=>1) 1 ((r.c+1:ℚ)/l):=by
 intro P hP hp hd
 obtain⟨F,k,a,H,hk,ha,h₁,h₂⟩:=hQ.descend hi hchar hp.ne_top
  (hP (Ideal.mem_span_singleton_self Q))
 rw[←agp]
 exact(h.sub ago hk).bor H hc hb (by omega) hr hn hl hp hd
  (fun _ hz=>(agr.mp hz).2) h₁ h₂
theorem afR.f2W[CharP E p](h:afR f ι u d j T i n)
  (hQ:Law Q i b w)(hi:i∈Q.vars)(hchar:b<p)
  (hc:af0 B l s v)(hb:2*(b-1)≤ s)(hw:2*(w-i.val)+1≤v)
  (hr:r.Valid basis.d)(hn:2*r.beta≤n)(hl:l≤r.c):
  aeR (B.aeX E) (Ideal.span {Q}) T j (fun _=>1) 2 (((118040:ℚ)/l)^2):=by
 have h₁:aeR (B.aeX E) (Ideal.span {Q}) T j (fun _=>1) 1 (↑(r.c+1:ℕ)/(l:ℚ)):=
  by simpa using h.boq hQ hi hchar hc hb hw hr hn hl
 refine(h₁.agK (by omega) hc.pos).mono ?_
 have h₂:=hr.aay
 have h₃:(r.c:ℚ)+1≤118040:=by exact_mod_cast h₂.2.2.2.2.1
 rw[Nat.cast_add,Nat.cast_one,pow_two,div_mul_div_comm,div_mul_div_comm]
 apply div_le_div_of_nonneg_right _ (by positivity)
 have h₄:(r.c:ℚ)+2≤118040:=by
  exact_mod_cast hr.anE
 exact mul_le_mul h₃ (by linarith) (by positivity) (by positivity)
end
end aaa
end
end
section
-- Arc018
noncomputable section
namespace aaa
open Finset abk.Geometry abk.Protocol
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
 {M:aeH E Coord}{f:Family}{b:f.bom}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:bon}{W:Coord→ℕ}{l:ℕ}
variable{D:Ideal (MvPolynomial Coord E)}{G:Graph E}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 {i₀:Coord} [Infinite E]
namespace aae
open MvPolynomial
variable{b₀ u₀:ℕ}{w₀:K→ℕ}{a₀:ℚ}
 [CharP E 2130706433]
namespace aB3
variable(h:aB3 B₀ R b₀ u₀ s v₀ l)
section
include h
theorem boq(hr:r.Valid b.d)(hn:1074472≤n)
  (hj:afR f ι u d j₀ T 3 n):
  aeR (B₀.aeX E) (Ideal.span {R}) T j₀ (fun _=>1) 1 (118040/(l:ℚ)):=by
 have hβ:=hr.aay.2.2.2.2.2.2.2.2.2.1
 have hc:=hr.aay.2.2.2.1
 have hb:=h.small
 have hl:=h.scale
 refine(hj.boq h.law h.active (p:=2130706433) (by omega) h.speed h.deg
  h.aCo hr (by omega) (by omega)).mono ?_
 exact div_le_div_of_nonneg_right (by exact_mod_cast hr.aay.2.2.2.2.1) (by positivity)
theorem dWe(hr:r.Valid b.d)(hn:1074472≤n)
  (hj:afR f ι u d j₀ T 3 n)
  (ho:∀z∈T,R∈afE (j₀ z) (w₀ z))(hw:0 < ∑z∈T,w₀ z)
  (ha:0≤a₀)
  (hh:aeR (B₀.aeX E) (Ideal.span {R}) T j₀ (fun _=>1) 2 (a₀/(l:ℚ)^2)):
  B₀.aeS R T j₀ w₀ (a₀/(l:ℚ)^2) (118040/(l:ℚ)):=
 ⟨h.prime,h.agE.toStandard,ho,hw,hh,h.boq hr hn hj,by positivity,by positivity⟩
theorem f3I(hr:r.Valid b.d)(hn:1074472≤n)
  (hj:afR f ι u d j₀ T 3 n):
  aeR (B₀.aeX E) (Ideal.span {R}) T j₀ (fun _=>1) 2 (118040^2/(l:ℚ)^2):=by
 have hβ:=hr.aay.2.2.2.2.2.2.2.2.2.1
 have hc:=hr.aay.2.2.2.1
 have hb:=h.small
 have hl:=h.scale
 exact(hj.f2W h.law h.active (p:=2130706433) (by omega) h.speed h.deg h.aCo
  hr (by omega) (by omega)).mono (by rw[div_pow])
end
section
include h
theorem dWf(hr:r.Valid b.d)(hn:1074472≤n)
  (hj:afR f ι u d j₀ T 3 n)
  (hv:∀z∈T,eval (j₀ z) R=0)(ht:T.Nonempty):
  B₀.aeS R T j₀ (fun _=>1) (118040^2/(l:ℚ)^2) (118040/(l:ℚ)):=by
 apply h.dWe hr hn hj _ _ (by norm_num) (h.f3I hr hn hj)
 · intro z hz
   rw[afF,aeval_eq_eval]
   exact hv z hz
 simpa using card_pos.mpr ht
end
end aB3
end aae
end aaa
end
-- Arc020
noncomputable section
namespace aaa.aeP
open MvPolynomial Finset Module abk.Geometry abk.agR aae abk.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{b u i j m n a w q r t z l v:ℕ}
 {f:Family}{T S:Finset K}{y:K→ Coord→E}{e:K→ℕ}
 {A C₀ σ s:ℚ}
local notation "ν" => algebraMap (Polynomial k) E
section
namespace Full
variable(h:Full f y H b u T)
include h
theorem dWf(g:MidSetup f y)(hg:Gauge B b u l s):
  B.aeS H T y (fun _=>1) (118040^2/(l:ℚ)^2) (118040/(l:ℚ)):=
 (hg.band h.toTypeCap h.active).dWf g.afn (by decide)
  (g.jets.sub h.inside le_rfl) h.afN h.nonempty
end Full
end
section
def ajI(b u a w:ℕ):ℚ:=
 (118040^2/720)*aC6 b u (ajL b u) a w
def ajF(b u:ℕ):ℚ:=ajI b u b u
theorem Gauge.dWd(h:Gauge B b u l (ajL b u))(a w:ℕ):
  (118040^2/(l:ℚ)^2)*mixed B.a B.b b u a w=ajI b u a w:=by
 rw[ajI,←h.aDD,←aDN h.speed.pos]
 ring
theorem ajJ(hu:3≤u)(hb:b≤251)(a w:ℕ):0≤ajI b u a w:=by
 obtain⟨B,l,hg⟩:=aE2 hu hb
 rw[ajI,←hg.aDD]
 exact mul_nonneg (by positivity) (aC2 hg.toRoom ..)
namespace Full
variable(h:Full f y H b u T)
include h
theorem ajH(g:MidSetup f y):
  ((T.filter (fun z=>eval (y z) (pderiv 3 H)=0)).card:ℚ)≤ajF b u:=by
 obtain⟨B,l,hg⟩:=aE2 h.low h.small
 exact((h.model hg.toRoom).aCb (h.dWf g hg) h.derivative).trans_eq
  (hg.dWd ..)
theorem ajG(g:MidSetup f y)(hG:G∈flat.frame E a w)(hn:¬H∣G)
  (hh:∀z∈T,eval (y z) G=0):
  (T.card:ℚ)≤ajI b u a w:=by
 obtain⟨B,l,hg⟩:=aE2 h.low h.small
 rw[←aCa hg.toStandard] at hG
 have he:=(h.model hg.toRoom).aCA (h.dWf g hg)
  (fun h'=>hn (Ideal.mem_span_singleton.mp h')) hG
 rw[filter_true_of_mem hh,hg.dWd] at he
 exact he
end Full
end
end aaa.aeP
end
end
section
noncomputable section
namespace aaa
section
section
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {n b s v l w p:ℕ}{Q:MvPolynomial Coord E}{x:Coord→E}{i:Coord}
 {f:Family}{ι:K →+* E}{u:E}{j:K→ Coord→E}
 {T S:Finset K}{B:Box Coord}{r:bon}{basis:f.bom}
 {P:Ideal (MvPolynomial Coord E)}
section
variable{M:aeH E Coord}{c:ℚ}
def aeH.bpv(M:aeH E Coord)(d:Derivation ℤ E E)
  {f:Family}(basis:f.bom)(ι:K →+* E)(u:E)(n y:ℕ):=
 (square (basis.anr ι u M.D (M.flow d) n) (basis.ans ι u M.D (M.flow d) n)
  (y+basis.d) (y-basis.d)).det
theorem aeH.Small.bpv{W:Coord→ℕ}(h:M.Small W s)(d:Derivation ℤ E E)
  (basis:f.bom)(ι:K →+* E)(u:E){y:ℕ}
  (hy:basis.d≤y)(hn:2*y≤n):
  abo W ((y*y+2*y-basis.d*basis.d)*s) (M.bpv d basis ι u n y):=by
 have hh:=(basis.ant (G:=M.flow d) (n:=n) ι u h.denom
  (fun _ _=>h.flow d _)).square hy hn
 have he:y*y+2*y-basis.d*basis.d=y*y-basis.d*basis.d+2*y:=by
  have:=Nat.mul_le_mul hy hy
  omega
 rw[he,add_mul]
 exact hh
theorem afR.bpv(h:afR f ι u d j T i n)
  (hm:∀z∈T,M.Regular d (j z))(h₀:M.value=0)
  (basis:f.bom){y δ:ℕ}(hδ:18880=δ)(hy:δ≤y)(hn:2*y≤n):
  ∀z∈T,M.bpv d basis ι u n y∈afE (j z) (y-δ):=by
 intro z hz
 have hc:∀a∈T,j a M.value=(translate ι u (f.g a)).coeff 0:=
  by rw[h₀];exact h.init
 have hh:=M.aow hm hc h.constant h.unit h.char z hz
 exact(basis.anv ι u z (hm _ hz).unit hh).square (h.inside hz) hδ hy hn
theorem afQ.ajH(h:afQ B P T j s v l c r.agK)
  (hr:r.Valid basis.d)(hn:2*r.x≤n)
  (hJ:afR f ι u d j T i n)
  (hm:∀z∈T,M.Regular d (j z))(h₀:M.value=0)
  (hs:M.Small B.S s)(hv:M.Small B.T v):
  M.bpv d basis ι u n r.x∈P:=by
 obtain⟨hd,hx,_⟩:=hr.aay
 have h':basis.d≤r.x:=hd.trans (le_trans (by decide) hx)
 have hfee:af2 B s v (M.bpv d basis ι u n r.x) (r.wt basis.d):=
  ⟨hs.bpv _ _ _ _ h' hn,hv.bpv _ _ _ _ h' hn⟩
 have ht:=hr.af7.1
 have hw:18880<r.x:=by omega
 generalize hδ:(18880:ℕ)=δ at hw ht
 exact h.contains hfee (t:=r.x-δ) (by omega)
  (ht.le.trans_eq (mul_comm _ _)) (hJ.bpv hm h₀ basis hδ hw.le hn)
theorem afQ.f3b(h:afQ B P T j s v l c r.graph)
  (hr:r.Valid basis.d)(hn:2*r.x≤n)
  (hJ:afR f ι u d j T i n)
  (hm:∀z∈T,M.Regular d (j z))(h₀:M.value=0)
  (hs:M.Small B.S s)(hv:M.Small B.T v):
  af1 (M.differential d) P 1100000 (M.bpv d basis ι u n r.x):=by
 obtain⟨hd,hx,_⟩:=hr.aay
 have h':basis.d≤r.x:=hd.trans (le_trans (by decide) hx)
 have hfee:af2 B s v (M.bpv d basis ι u n r.x) (r.wt basis.d):=
  ⟨hs.bpv _ _ _ _ h' hn,hv.bpv _ _ _ _ h' hn⟩
 have ht:=hr.af7.2.1
 have hw:18880<r.x:=by omega
 generalize hδ:(18880:ℕ)=δ at hw ht
 exact h.agJ hfee (t:=r.x-δ) (by omega)
  (by rw[mul_comm _ r.graph];omega)
  (hJ.bpv hm h₀ basis hδ hw.le hn)
  (fun z hz=>Tangent.agM (hm z hz).acz _) (aeH.aga hs hv hm).deriv
end
section
variable{R:MvPolynomial Coord E}{c:ℚ}
structure f20(P:Ideal (MvPolynomial Coord E)) (S:Finset K)
  (basis:f.bom)(ι:K →+* E)(u:E)(d:Derivation ℤ E E)
  (j:K→ Coord→E)(n:ℕ)(r:bon)(B:Box Coord)(l s v:ℕ)
  (Q:MvPolynomial Coord E):Prop where
 agl:afQ B P S j s v l ((r.c+1:ℚ)/l) r.agK
 jets:afR f ι u d j S 3 n
 law:Q∈P
 sep:pderiv 3 Q∉P
 regular:∀z∈S,(agF d Q).Regular d (j z)
 speed₁:(agF d Q).Small B.S s
 speed₂:(agF d Q).Small B.T v
 tangent:Tangent ((agF d Q).differential d) P
 singular:(agF d Q).bpv d basis ι u n r.x∈P
end
section
theorem bon.Valid.avJ{m:ℕ}(h:r.Valid m):
  ((r.c+1:ℚ)/l)*(r.agK/l)+((r.c+1:ℚ)/l)*(1/l) ≤
   7770000000/(l:ℚ)^2:=by
 rw[div_mul_div_comm,div_mul_div_comm,←add_div,pow_two]
 apply div_le_div_of_nonneg_right _ (by positivity)
 have hh:=h.af7.2.2.1
 have hk:=h.anE
 have ht:(r.c+1)*r.agK+(r.c+1)*1≤7770000000:=by omega
 exact_mod_cast ht
end
end
section
open Polynomial Finset abk.Geometry abk.Protocol
open scoped Classical
variable{E F:Type} [Field E][Field F]{d:Derivation ℤ E E}
 {φ:MvPolynomial (Fin 4) E →+* F}{δ:Derivation ℤ F F}{M:aeH E (Fin 4)}
 {n a b k x:ℕ}{u:E}{ι:K →+* E}
variable{f:Family}{b:f.bom}
abbrev f3g(φ:MvPolynomial (Fin 4) E →+* F) (b:f.bom)
  (ι:K →+* E)(u:E)(G:Polynomial F)(x n:ℕ):=
 Primitive (row φ ι u G b.P b.Q) (row φ ι u G b.R b.S) b.d x n
namespace Orbit
variable(h:Orbit φ M d δ)
include h
theorem dQk (hc : ∀ a, d (ι a) = 0) (hu : d u = 1)
    (hchar : ∀ i, i+1 < n → (i+1:E) ≠ 0)
    (hf : ∀ i, ak0 ι u i ≠ 0)
    (hm : ∀ c, φ (MvPolynomial.X M.value) ≠ af4 φ c)
    (hx : b.d < x) (hn : 2*x ≤ n) (hs : φ (M.bpv d b ι u n x) = 0) :
    ∃ y, b.d ≤ y ∧ y < x ∧
      ∃ q : f3g φ b ι u (anG φ M.D (M.flow d) n) y n,
        ai3 δ q.A = 0 ∧ ai3 δ q.B = 0 := by
  have hh := b.anu ι u hf (φ:=φ) (ρ:=af4 φ) (G:=M.flow d)
    (fun _ => rfl) h.denom (by rw [aeH.flow];exact hm) (by omega : 0<n)
  have hv := (hh.ak6.alG (by omega : x+b.d+(x-b.d) ≤ n)).mp hs
  have hc' (i : ℕ) (hi : i+1 < n) : (i+1:F) ≠ 0 := by
    simpa only [map_add,map_natCast,map_one] using
      (map_ne_zero_iff (af4 φ) (af4 φ).injective).mpr (hchar i hi)
  have hm₁ := h.avu hc hu hchar b.P b.Q
  have hm₂ := h.avu hc hu hchar b.R b.S
  exact avq (d:=δ) (E:=F) (k:=b.d) (x:=x) hn hc' hh.akF hh.akG hm₁ hm₂ hx hv
end Orbit
end
section
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {n b s v l w p:ℕ}{Q:MvPolynomial Coord E}{x:Coord→E}{i:Coord}
 {f:Family}{ι:K →+* E}{u:E}{j:K→ Coord→E}
 {T S:Finset K}{B:Box Coord}{r:bon}{basis:f.bom}
 {P:Ideal (MvPolynomial Coord E)}
variable{F:Type} [Field F]{φ:MvPolynomial Coord E →+* F}{c:ℚ}{m:ℕ}
structure dP4(φ:MvPolynomial Coord E →+* F) (basis:f.bom)
  (ι:K →+* E)(u:E)(M:aeH E Coord)(d:Derivation ℤ E E)
  (n x:ℕ) where
 deriv:Derivation ℤ F F
 orbit:Orbit φ M d deriv
 agu:∀a,φ (MvPolynomial.X M.value)≠af4 φ a
 clear:Fractions φ
 size:ℕ
 lower:basis.d≤ size
 upper:size<x
 pair:f3g φ basis ι u (anG φ M.D (M.flow d) n) size n
 left:ai3 deriv pair.A=0
 right:ai3 deriv pair.B=0
theorem f20.agB(h:f20 P T basis ι u d j n r B l s v Q)
  (hr:r.Valid basis.d)(hn:2*r.x≤n)(hl:l≤r.c)(ht:l≤r.agK):
  ∃(F:Type) (_:Field F) (φ:MvPolynomial Coord E →+* F),P=RingHom.ker φ ∧
   Nonempty (dP4 φ basis ι u (agF d Q) d n r.x):=by
 obtain⟨F,inst,φ,rfl,hh⟩:=agh P h.agl.prime
 have hD:φ (agF d Q).D≠0:=by
  have h₀:φ (pderiv 3 Q)≠0:=h.sep
  simpa only[agF,Implicit.agt,map_mul,mul_ne_zero_iff,and_self] using h₀
 obtain⟨δ,hδ⟩:=Orbit.agf hh h.tangent hD (by rw[agH,map_mul])
 have hl':=h.agl.scale
 have h₁:1≤(r.c+1:ℚ)/l:=by
  rw[le_div_iff₀ (by positivity),one_mul]
  exact_mod_cast (show l≤r.c+1 by omega)
 have h₂:1≤(r.agK:ℚ)/l:=by rw[le_div_iff₀ (by positivity),one_mul];exact_mod_cast ht
 have hm:=h.agl.agu (one_le_mul_of_one_le_of_one_le h₁ h₂) h.jets.values
 obtain⟨hd,hx,_⟩:=hr.aay
 obtain⟨y,hy,hy',q,hq,hq'⟩:=hδ.dQk (b:=basis) h.jets.constant h.jets.unit
  h.jets.char h.jets.ae6 hm (by omega:basis.d<r.x) hn (RingHom.mem_ker.mp h.singular)
 exact⟨F,inst,φ,rfl,⟨⟨δ,hδ,hm,hh,y,hy,hy',q,hq,hq'⟩⟩⟩
end
section
open Polynomial Finset abk.Geometry abk.Protocol
open scoped Classical
variable{E F:Type} [Field E][Field F]{d:Derivation ℤ E E}
 {φ:MvPolynomial (Fin 4) E →+* F}{δ:Derivation ℤ F F}{M:aeH E (Fin 4)}
 {n a k x s:ℕ}{w:Fin 4→ℕ}{r:bon}{u:E}{ι:K →+* E}
variable{f:Family}{b:f.bom}
theorem bon.Valid.block(h:r.Valid a)(hk:k=1000000)
  (hd:a≤x)(hx:x<r.x)(s:ℕ):
  alZ a x k (x+a)*s+(2*x+k)*s≤k*(51000*s):=by
 rw[←add_mul,←mul_assoc]
 apply Nat.mul_le_mul_right
 obtain⟨_,_,_,_,hh⟩:=h.af7
 have h1:=Nat.mul_le_mul hd hd
 have h2:=Nat.mul_le_mul hx.le hx.le
 unfold bon.wt at hh
 unfold alZ
 rw[←hk] at hh
 have he:k*51000=51000000000:=by rw[hk]
 rw[he]
 have h3:=Nat.mul_le_mul_right k (Nat.add_le_add_right hx.le a)
 rw[mul_comm k (x+a)]
 rw[show r.x+a+2=(r.x+a)+2 from rfl,add_mul] at hh
 omega
namespace dP4
variable(h:dP4 φ b ι u M d n x)
def A:=back (af4 φ) u h.pair.A.leadingCoeff⁻¹ h.pair.A
def B:=back (af4 φ) u h.pair.A.leadingCoeff⁻¹ h.pair.B
include h in
theorem center(hu:d u=1):h.deriv (af4 φ u)=1:=by
 have he:h.deriv (af4 φ u)=af4 φ (d u):=h.orbit.base _
 rw[he,hu,map_one]
include h in
theorem fixed(hu:d u=1):ab0 h.deriv h.A=0∧ab0 h.deriv h.B=0:=
 let hf:=avm (h.center hu) h.left
 ⟨avl (h.center hu) h.left hf,avl (h.center hu) h.right hf⟩
include h in
theorem normalized:h.A.coeff h.pair.A.natDegree=1:=
 avn _ _ h.pair.ak2
end dP4
end
end
section
section
open Polynomial Finset ProximityPrize.Benchmark abk.Geometry abk.Protocol
open scoped Classical
variable{E F:Type} [Field E][Field F]{d:Derivation ℤ E E}
 {φ:MvPolynomial (Fin 4) E →+* F}{δ:Derivation ℤ F F}{M:aeH E (Fin 4)}
 {n a k x s:ℕ}{w:Fin 4→ℕ}{r:bon}{u:E}{ι:K →+* E}
variable{f:Family}{b:f.bom}
variable{χ:K →+* F}{z v:F}{P Q A B:Polynomial F}
section
theorem f3i(b:f.bom)(h:IsCoprime A B)
  (hf:∀i,χ (P1.node i)≠v)
  (hv:eval v (b.akS χ A B)=z*eval v (b.akT χ A B)):
  eval v (b.akT χ A B)≠0:=by
 have hh:eval v (b.P.map χ)*eval v (b.S.map χ) -
   eval v (b.Q.map χ)*eval v (b.R.map χ)≠0:=by
  rw[←eval_mul,←eval_mul,←eval_sub,←Polynomial.map_mul,←Polynomial.map_mul,
   ←Polynomial.map_sub,b.det,akH,Polynomial.map_prod,eval_prod]
  exact prod_ne_zero_iff.mpr fun i _=>by
   rw[Polynomial.map_sub,map_X,map_C,eval_sub,eval_X,eval_C]
   exact sub_ne_zero.mpr (hf i).symm
 intro hq
 rw[hq,mul_zero] at hv
 simp only[Duo.akS,Duo.akT,eval_add,eval_mul] at hv hq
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
end
namespace dP4
variable(h:dP4 φ b ι u M d n x)
section
def num:=b.akS ((af4 φ).comp ι) h.A h.B
def den:=b.akT ((af4 φ).comp ι) h.A h.B
theorem normalizer:h.pair.A.leadingCoeff⁻¹≠0:=
 inv_ne_zero (leadingCoeff_ne_zero.mpr h.pair.ak2)
theorem coprime:IsCoprime h.A h.B:=
 avY h.pair.gcd _ _ h.normalizer
theorem neA:h.A≠0:=avZ _ _ h.normalizer h.pair.ak2
theorem neB:h.B≠0:=avZ _ _ h.normalizer h.pair.auE
theorem value(hf:∀i,ak0 ι u i≠0)(hn:0<n):
  eval (af4 φ u) h.num=φ (MvPolynomial.X M.value)*eval (af4 φ u) h.den:=by
 have hh:=b.anu ι u hf (φ:=φ)
  (ρ:=af4 φ) (G:=M.flow d) (fun _=>rfl) h.orbit.denom
  (by rw[aeH.flow];exact h.agu) hn
 obtain⟨G,hG⟩:=h.pair.adO
 have hc:=congrArg (eval (0:F)) hG
 unfold row at hc
 rw[eval_add,eval_mul,eval_mul,eval_mul,eval_pow,eval_X,zero_pow hn.ne',zero_mul,
  hh.left,hh.right] at hc
 change (eval 0 ((translate ι u b.P).map (af4 φ)) -
  φ (MvPolynomial.X M.value)*eval 0 ((translate ι u b.Q).map (af4 φ)))*eval 0 h.pair.A +
  (eval 0 ((translate ι u b.R).map (af4 φ)) -
  φ (MvPolynomial.X M.value)*eval 0 ((translate ι u b.S).map (af4 φ)))*eval 0 h.pair.B=0 at hc
 simp only[awJ] at hc
 simp only[num,den,Duo.akS,Duo.akT,eval_add,eval_mul,A,B,av0]
 linear_combination h.pair.A.leadingCoeff⁻¹*hc
theorem unit(hf:∀i,ak0 ι u i≠0)(hn:0<n):
  eval (af4 φ u) h.den≠0:=by
 apply f3i _ h.coprime _ (h.value hf hn)
 intro i he
 apply hf i
 exact sub_eq_zero.mpr ((af4 φ).injective he)
theorem awb(hc:∀a,d (ι a)=0):
  ∀a,h.deriv (((af4 φ).comp ι) a)=0:=by
 intro a
 have he:h.deriv (af4 φ (ι a))=af4 φ (d (ι a)):=h.orbit.base _
 rw[RingHom.comp_apply,he,hc,map_zero]
theorem constants(hc:∀a,d (ι a)=0)(hu:d u=1):
  ab0 h.deriv h.num=0∧ab0 h.deriv h.den=0:=by
 obtain⟨ha,hb⟩:=h.fixed hu
 constructor<;>simp only[num,den,Duo.akS,Duo.akT,map_add,Derivation.leibniz,ha,hb,
  atT _ (h.awb hc),smul_zero,zero_add]
end
section
theorem awt:
  h.A.natDegree=h.pair.A.natDegree∧h.B.natDegree=h.pair.B.natDegree:=
 ⟨avj _ _ h.normalizer _,avj _ _ h.normalizer _⟩
theorem fit(hx:x≤37212):Fit 132168 234368 h.num h.den:=by
 let g:=b.lift ((af4 φ).comp ι)
 apply g.akj.combine g.akk h.A h.B
 · change b.a+h.A.natDegree≤_
   rw[h.awt.1]
   have:=b.akD
   have:=h.pair.aj7
   have:=h.upper
   omega
 · change b.b+h.B.natDegree≤_
   rw[h.awt.2]
   have:=b.ali
   have:=h.pair.aj8
   have:=h.upper
   omega
theorem awu(hc:∀a,d (ι a)=0)(hu:d u=1)
  (hf:∀i,ak0 ι u i≠0)(hn:0<n)(hx:x≤37212):
  avW h.deriv (af4 φ u) (φ (MvPolynomial.X M.value)) h.num h.den:=by
 obtain⟨ha,hb⟩:=h.constants hc hu
 have hq:=h.unit hf hn
 have hz:h.den≠0:=fun he=>hq (by rw[he,eval_zero])
 have hh:=(h.fit hx).den.resolve_left hz
 exact⟨h.center hu,ha,hb,hq,h.value hf hn,(h.fit hx).num,by omega⟩
end
end dP4
end
section
open MvPolynomial Finset abk.Geometry abk.Protocol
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
 {M:aeH E Coord}{f:Family}{b:f.bom}{ι:K →+* E}{u:E}{s:ℕ}
variable{R:MvPolynomial Coord E}
variable[Algebra k F][Algebra E H]
theorem dP4.old(h:dP4 φ b ι (ν Polynomial.X)
  (agF d R) d n s)(he:afS k d)
  (hc:∀c:k,af4 φ (afd E c)=algebraMap k F c)
  (hc':∀a,d (ι a)=0)(hf:∀i,ak0 ι (ν Polynomial.X) i≠0)
  (hn:0<n)(hs:s≤37212):
  avV k φ h.deriv h.num h.den:=by
 refine⟨h.awu hc' he.var hf hn hs,hc,?_,h.orbit.lower⟩
 intro c
 have hd:h.deriv (af4 φ (afd E c)) =
   af4 φ (d (afd E c)):=h.orbit.base _
 rw[←hc,hd,he.constant,map_zero]
end
section
open Polynomial Finset abk.Geometry abk.Protocol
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
 {M:aeH E Coord}{f:Family}{b:f.bom}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
section
structure f3f(δ:Derivation ℤ H H) (b:f.bom) (A B:Polynomial H) (y:ℕ):Prop where
 neA:A≠0
 neB:B≠0
 coprime:IsCoprime A B
 aj7:A.natDegree≤y+b.d
 aj8:B.natDegree+b.d≤y
 full:A.natDegree=y+b.d∨B.natDegree+b.d=y
 left:ab0 δ A=0
 right:ab0 δ B=0
theorem dP4.awl(h:dP4 φ b ι u M d n s)
  (hd:afS F δ):
  f3f δ b (h.A.map (afd H)) (h.B.map (afd H)) h.size:=by
 let ρ:Polynomial F →+* Polynomial H:=mapRingHom (afd H)
 have ha:(h.A.map (afd H)).natDegree=h.pair.A.natDegree:=
  (natDegree_map_eq_of_injective (afd H (F:=F)).injective h.A).trans h.awt.1
 have hb:(h.B.map (afd H)).natDegree=h.pair.B.natDegree:=
  (natDegree_map_eq_of_injective (afd H (F:=F)).injective h.B).trans h.awt.2
 exact⟨(Polynomial.map_ne_zero h.neA),(Polynomial.map_ne_zero h.neB),
  h.coprime.map ρ,ha.trans_le h.pair.aj7,by rw[hb];exact h.pair.aj8,
  by rw[ha,hb];exact h.pair.full,
  atT _ hd.constant _,atT _ hd.constant _⟩
theorem f3f.av8(h:f3f δ b A B y)
  (r:Orbit ψ M d δ)
  (hc:∀a,d (ι a)=0)(hu:d u=1)
  (hchar:∀i,i+1<n→(i+1:E)≠0)
  (hf:∀i,ak0 ι u i≠0)
  (hm:∀a,ψ (MvPolynomial.X M.value)≠af4 ψ a)
  (hn:0<n)
  (he:eval (af4 ψ u) (b.akS ((af4 ψ).comp ι) A B) =
   ψ (MvPolynomial.X M.value)*eval (af4 ψ u) (b.akT ((af4 ψ).comp ι) A B)):
  ∃p:f3g ψ b ι u (anG ψ M.D (M.flow d) n) y n,
   p.A=taylor (af4 ψ u) A∧p.B=taylor (af4 ψ u) B:=by
 let T:=taylorAlgHom (af4 ψ u)
 have hd:δ (af4 ψ u)=1:=by
  have h':δ (af4 ψ u)=af4 ψ (d u):=r.base _
  rw[h',hu,map_one]
 have hi:Function.Injective T:=(taylorEquiv _).injective
 have hT (P:Polynomial H):(T P).natDegree=P.natDegree:=natDegree_taylor ..
 refine⟨⟨T A,T B,(map_ne_zero_iff _ hi).mpr h.neA,(map_ne_zero_iff _ hi).mpr h.neB,
  h.coprime.map T.toRingHom,(hT _).trans_le h.aj7,
  by rw[hT];exact h.aj8,by rw[hT,hT];exact h.full,?_⟩,rfl,rfl⟩
 have horizontal (P:Polynomial H) (hP:ab0 δ P=0):
   atE δ (n-1) (T P):=by
  apply atE.of_zero
  change ai3 δ (taylor _ P)=0
  rw[ave hd,hP,map_zero]
 have hh:=((r.avu hc hu hchar b.P b.Q).mul (horizontal _ h.left)).add
  ((r.avu hc hu hchar b.R b.S).mul (horizontal _ h.right))
 have hl:∀i<n-1,(i+1:H)≠0:=by
  intro i hi
  simpa only[map_add,map_natCast,map_one] using
   (map_ne_zero_iff (af4 ψ) (af4 ψ).injective).mpr (hchar i (by omega))
 have h₀:=b.anu ι u hf (φ:=ψ) (ρ:=af4 ψ) (G:=M.flow d)
  (fun _=>rfl) r.denom (by rw[aeH.flow];exact hm) hn
 have hc':=hh.at9
 rw[Nat.sub_add_cancel hn] at hc'
 refine hc' ?_ hl
 unfold row
 rw[coeff_zero_eq_eval_zero,eval_add,eval_mul,eval_mul,h₀.left,h₀.right]
 have ht (P:Polynomial H):eval 0 (T P)=eval (af4 ψ u) P:=by
  change eval _ (taylor _ _)=_
  rw[taylor_eval,zero_add]
 have hP:eval 0 ((b.shift ι u).P.map (af4 ψ)) =
   eval (af4 ψ u) (b.P.map ((af4 ψ).comp ι)):=awJ (af4 ψ) ι u b.P
 have hQ:eval 0 ((b.shift ι u).Q.map (af4 ψ)) =
   eval (af4 ψ u) (b.Q.map ((af4 ψ).comp ι)):=awJ (af4 ψ) ι u b.Q
 have hR:eval 0 ((b.shift ι u).R.map (af4 ψ)) =
   eval (af4 ψ u) (b.R.map ((af4 ψ).comp ι)):=awJ (af4 ψ) ι u b.R
 have hS:eval 0 ((b.shift ι u).S.map (af4 ψ)) =
   eval (af4 ψ u) (b.S.map ((af4 ψ).comp ι)):=awJ (af4 ψ) ι u b.S
 simp only[ht,aeH.flow,hP,hQ,hR,hS]
 simp only[Duo.akS,Duo.akT,eval_add,eval_mul] at he
 linear_combination he
end
section
variable{r:bon}{W:Coord→ℕ}{l:ℕ}
section
structure f3e(ψ:MvPolynomial Coord E →+* H) (b:f.bom)
  (ι:K →+* E)(u:E)(M:aeH E Coord)(d:Derivation ℤ E E)
  (A B:Polynomial H)(y n:ℕ):Prop where
 denom:ψ M.D≠0
 agu:∀a,ψ (MvPolynomial.X M.value)≠af4 ψ a
 ae6:∀i,ak0 ι u i≠0
 pair:∃p:f3g ψ b ι u (anG ψ M.D (M.flow d) n) y n,
   p.A=taylor (af4 ψ u) A∧p.B=taylor (af4 ψ u) B
theorem f3e.block [Infinite E] (g : f3e ψ b ι u M d A B y n)
    (hr : r.Valid b.d) (hk : l = 1000000)
    (hx : y < r.x) (hn : 2*r.x+l ≤ n) (hs : M.Small W s) :
    ∃ v : H, v ≠ 0 ∧ ∀ (a : Fin l → Bool) (j : Fin l → ℕ),
      ajh ψ W (l*(51000*s)) (v * ∏ i,(if a i then A else B).coeff (j i)) := by
  obtain ⟨p,hA,hB⟩ := g.pair
  have hd : b.d ≤ y := (Nat.le_add_left ..).trans p.aj8
  have hk' : 0 < l := by omega
  have hm : 2*y+l ≤ n := by omega
  let e : (Fin (2*y+l) ⊕ Fin l) ≃ Col (y+b.d+l) (y-b.d+l) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_sum,Fintype.card_sum]
                              simp only [Fintype.card_fin];omega)
  have hh := b.anu ι u g.ae6 (φ:=ψ) (ρ:=af4 ψ) (G:=M.flow d)
    (fun _ => rfl) g.denom (by rw [aeH.flow];exact g.agu) (by omega : 0<n)
  let J := Classical.choice (p.common hh.coeff hh.ak6 hh.akF
    rfl (by omega) rfl hm hm hk' e)
  have hc := b.ant (G:=M.flow d) (n:=n) ι u hs.denom (fun _ _ => hs.flow d _)
  obtain ⟨v,hv,he⟩ := J.back hc hs.denom rfl (by omega) rfl hd hm u one_ne_zero
  refine ⟨v,hv,fun a j => ?_⟩
  obtain ⟨Q,hQ,hq⟩ := he a j
  simp only [hA,hB,back,taylor_taylor,neg_add_cancel,taylor_zero,map_one,one_mul] at hq
  exact ⟨Q,hQ.mono (hr.block hk hd hx _),hq⟩
end
section
theorem f3e.singular (g : f3e ψ b ι u M d A B y n)
    (hy : y < s) (hn : 2*s ≤ n) :
    ψ (M.bpv d b ι u n s) = 0 := by
  obtain ⟨p,hA,hB⟩ := g.pair
  have hd := p.aj8
  have hh := b.anu ι u g.ae6 (φ:=ψ) (ρ:=af4 ψ) (G:=M.flow d)
    (fun _ => rfl) g.denom (by rw [aeH.flow];exact g.agu) (by omega : 0<n)
  exact (hh.ak6.alG (by omega : s+b.d+(s-b.d) ≤ n)).mpr (p.singular hy hn)
end
section
variable[Algebra E H][Algebra k F]
 {θ:MvPolynomial Coord E →ₐ[E] H}{κ₀:K →+* k}
theorem dP4.awi
  (g:dP4 φ b ι (ν Polynomial.X) M d n s)
  (h:atz k F E H)
  (hc:∀c:k,af4 φ (afd E c)=algebraMap k F c)
  (hi:ι=(afd E).comp κ₀)
  (hQ:κ g.den≠0)
  (hθ:θ (MvPolynomial.X M.value)=κ g.num/κ g.den):
  eval (af4 θ.toRingHom (ν Polynomial.X))
   (b.akS ((af4 θ.toRingHom).comp ι) (g.A.map (afd H)) (g.B.map (afd H))) =
  θ.toRingHom (MvPolynomial.X M.value) *
   eval (af4 θ.toRingHom (ν Polynomial.X))
   (b.akT ((af4 θ.toRingHom).comp ι) (g.A.map (afd H)) (g.B.map (afd H))):=by
 rw[av1,Duo.akS,Duo.akT,h.mix _ (h.const_map hc hi),h.mix _ (h.const_map hc hi)]
 exact(div_mul_cancel₀ _ hQ).symm.trans (congrArg (· * κ g.den) hθ.symm)
theorem dP4.awf
  (g:dP4 φ b ι (ν Polynomial.X) M d n s)
  (h:atz k F E H)
  (hc:∀c:k,af4 φ (afd E c)=algebraMap k F c)
  (hi:ι=(afd E).comp κ₀)
  (he:afS k d)(hd:afS F δ)
  (hf:∀i,ak0 ι (ν Polynomial.X) i≠0)(hn:0<n)
  (hchar:∀i,i+1<n→(i+1:E)≠0)
  (hor:Orbit θ.toRingHom M d δ)
  (hker:RingHom.ker θ.toRingHom≤RingHom.ker φ)
  (hθ:θ (MvPolynomial.X M.value)=κ g.num/κ g.den):
  f3e θ.toRingHom b ι (ν Polynomial.X) M d
   (g.A.map (afd H)) (g.B.map (afd H)) g.size n:=by
 have hm (a:E):θ.toRingHom (MvPolynomial.X M.value)≠af4 θ.toRingHom a:=by
  intro hh
  apply g.agu a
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
 exact⟨hor.denom,hm,hf,(g.awl hd).av8 hor hι he.var hchar hf hm hn
  (g.awi h hc hi hQ hθ)⟩
end
end
end
end
section
open Polynomial Finset abk.Geometry abk.Protocol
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
 {M:aeH E Coord}{f:Family}{b:f.bom}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:bon}{W:Coord→ℕ}{l:ℕ}
variable[Algebra E H][Algebra k F]
 {θ:MvPolynomial Coord E →ₐ[E] H}{κ₀:K →+* k}
section
local notation "β₀" => algebraMap E H
theorem dP4.ratio(g:dP4 φ b ι (ν Polynomial.X) M d n s)
  (h:atz k F E H)
  (hc:∀c:k,af4 φ (afd E c)=algebraMap k F c)
  (hi:ι=(afd E).comp κ₀)
  (hQ:κ g.den≠0)
  (hθ:θ (MvPolynomial.X M.value)=κ g.num/κ g.den)
  (hg:f3e θ.toRingHom b ι (ν Polynomial.X) M d
   (g.A.map (afd H)) (g.B.map (afd H)) g.size n):
  ∃x y:H,Aff E (θ (MvPolynomial.X M.value)) x∧Aff E (θ (MvPolynomial.X M.value)) y ∧
   y*(κ g.A/κ g.B)=x∧y≠0:=by
 have hh:κ g.num=θ (MvPolynomial.X M.value)*κ g.den:=by
  rw[hθ,div_mul_cancel₀ _ hQ]
 have hm:=hg.agu
 rw[av1] at hm
 unfold num den Duo.akS Duo.akT at hh
 simp only[map_add,map_mul,h.axb _ (h.const_map hc hi)] at hh
 exact awO _ _ _ _ _ _ _ hm
  ((b.shift ι (ν Polynomial.X)).amb hg.ae6)
  ((map_ne_zero_iff κ (IsFractionRing.injective ..)).mpr g.neB) hh
end
section
variable{e a:ℚ}
theorem dP4.rank[Infinite E](g:dP4 φ b ι (ν Polynomial.X) M d n r.x)
  (h:atz k F E H)
  (hc:∀c:k,af4 φ (afd E c)=algebraMap k F c)
  (hi:ι=(afd E).comp κ₀)
  (hQ:κ g.den≠0)
  (hθ:θ (MvPolynomial.X M.value)=κ g.num/κ g.den)
  (hg:f3e θ.toRingHom b ι (ν Polynomial.X) M d
   (g.A.map (afd H)) (g.B.map (afd H)) g.size n)
  (hr:r.Valid b.d)(hk:l=1000000)(hn:2*r.x+l≤n)
  (hW:M.Small W s)(hw:∀j,j≠M.value→1≤W j)(hs:0<s)
  (hp:RingHom.ker θ.toRingHom=RingHom.ker φ)
  (hm:dim (RingHom.ker φ)=m+1)
  (he:(MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff<e)
  (ha:e*2^(m+1)*((51000*s:ℕ):ℚ)^m≤((m+1:ℕ):ℚ)*a):
  Cap (af9 k g.A g.B) (m+1) a:=by
 obtain⟨x,y,hx,hy,hxy,hy'⟩:=g.ratio h hc hi hQ hθ hg
 have hu:κ g.B*(κ g.A/κ g.B)=κ g.A:=
  mul_div_cancel₀ _ ((map_ne_zero_iff κ (IsFractionRing.injective ..)).mpr g.neB)
 have h1:1∈avd k g.A g.B:=
  Submodule.subset_span (Or.inl ⟨_,g.normalized⟩)
 have hi':=h.upper (φ:=θ) h1 g.coprime g.neA g.neB hu hx hy hxy hy' hw
  (show 0<l by omega) (hg.block hr hk g.upper hn hW)
 rw[hp] at hi'
 have hh:Cap (MvPolynomial.affineHilbertFunction (RingHom.ker φ)) (m+1)
   (MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff:=by
  rw[←hm]
  exact⟨_,le_rfl,le_rfl,(MvPolynomial.eventually_eval_affineHilbertPolynomial _).mono
   fun _ h=>h.ge⟩
 exact awV (k:=l) (D:=51000*s) (by positivity) hi' hh he ha
end
end
section
section
open ProximityPrize.Benchmark abk.Protocol Polynomial Finset Filter abk.Geometry
open scoped Classical Pointwise
section
variable{E σ:Type} [Field E]
 {P J D A:Ideal (MvPolynomial σ E)}{g:MvPolynomial σ E}
 {x:σ→E}{q t n d:ℕ}{a b:ℚ}
variable{f:Family}{T:Finset K}{u:K→σ→E}
 {V U:Submodule E (MvPolynomial σ E)}{z y:K}{F:I→MvPolynomial σ E}
variable{p q:Polynomial (MvPolynomial σ E)}{w:Polynomial E}
 {i:ℕ}{c:E}{φ:MvPolynomial σ E →+* E}{m:ℕ}
variable{L:MvPolynomial σ E}{H:ℕ→MvPolynomial σ E}
variable{ρ:K →+* E}{v:E}
variable[Fintype σ]{G:Type} [Field G]{π:MvPolynomial σ E →+* G}
 {M:aeH E σ}{d:Derivation ℤ E E}
theorem f3h(hM:M.Regular d x)(hd:π M.D≠0)
  (hw:∀i<n,MvPolynomial.eval x (M.flow d i) =
   (MvPolynomial.eval x M.D)^i*w.coeff i)
  (hc:axN (RingHom.ker π) x M d w n)
  (h:∀i<n,π (p.coeff i)=((q.map π)*anG π M.D (M.flow d) n).coeff i)
  (hp:p.natDegree≤234368)(hq:q.natDegree≤102332)(hw':w.natDegree≤132168)
  (hn:234520<n):
  axQ (RingHom.ker π) x p q w (M.D^n) (ayv M d w n) n:=by
 refine⟨hq,?_,by omega,?_,ayx hw,hc.amB,fun i hi=>
  axT hd w i hi (h i hi)⟩
 · have h':(w.map (MvPolynomial.C (σ:=σ))).natDegree≤132168:=(natDegree_map_le ..).trans hw'
   exact(natDegree_sub_le ..).trans_lt (max_lt (hp.trans_lt (by omega))
    ((natDegree_mul_le ..).trans_lt (by omega)))
 · rw[map_pow]
   exact pow_ne_zero _ hM.unit
end
section
variable{E:Type} [Field E]
 {P J D A:Ideal (MvPolynomial (Fin 4) E)}{g:MvPolynomial (Fin 4) E}
 {x:Fin 4→E}{q t n d:ℕ}{a b:ℚ}
variable{f:Family}{T:Finset K}{u:K→Fin 4→E}
 {V U:Submodule E (MvPolynomial (Fin 4) E)}{z y:K}{F:I→MvPolynomial (Fin 4) E}
variable{p q:Polynomial (MvPolynomial (Fin 4) E)}{w:Polynomial E}
 {i:ℕ}{c:E}  {m:ℕ}
variable{L:MvPolynomial (Fin 4) E}{H:ℕ→MvPolynomial (Fin 4) E}
variable{G:Type} [Field G]{π:MvPolynomial (Fin 4) E →+* G}
 {M:aeH E (Fin 4)}{d:Derivation ℤ E E}{ρ:K →+* E}{v:E}
variable{A₀ B₀:Polynomial G}{s:ℕ}{b:f.bom}{c₀:G}
section
namespace dP4
variable(r:dP4 π b ρ v M d n s)
def tp:=taylor (af4 π v) r.num
def tq:=taylor (af4 π v) r.den
theorem ayE:
  Polynomial.X^n∣r.tp-r.tq*anG π M.D (M.flow d) n:=by
 let U:=anG π M.D (M.flow d) n
 have hh:r.tp-r.tq*U=C r.pair.A.leadingCoeff⁻¹ *
   (row π ρ v U b.P b.Q*r.pair.A+row π ρ v U b.R b.S*r.pair.B):=by
  simp only[tp,tq,num,den,Duo.akS,Duo.akT,row,translate,A,B,back,
   map_add,taylor_mul,taylor_C,taylor_taylor,add_neg_cancel,taylor_zero,map_taylor,
   Polynomial.map_map]
  ring
 exact hh.symm ▸ dvd_mul_of_dvd_right r.pair.adO _
theorem ayF(i:I):
  eval (af4 π (ak0 ρ v i)) r.tp =
   eval (af4 π (ak0 ρ v i)) r.tq*af4 π (ρ (f.r i)):=by
 simp only[tp,tq,taylor_eval,ak0,map_sub,sub_add_cancel]
 change eval (((af4 π).comp ρ) (P1.node i)) _ =
  eval (((af4 π).comp ρ) (P1.node i)) _*((af4 π).comp ρ) (f.r i)
 simp only[num,den,Duo.akS,Duo.akT,eval_add,eval_mul,eval_map_apply,
  b.left i (mem_univ _),b.right i (mem_univ _),map_mul]
 ring
theorem aya(h:axP π p q r.tp r.tq c₀)(i:ℕ)(hi:i<n):
  π (p.coeff i)=((q.map π)*anG π M.D (M.flow d) n).coeff i:=by
 have he:=Polynomial.X_pow_dvd_iff.mp r.ayE i hi
 rw[coeff_sub,sub_eq_zero] at he
 rw[←coeff_map,h.left,h.right,mul_assoc,coeff_C_mul,coeff_C_mul,he]
theorem ayb(h:axP π p q r.tp r.tq c₀)(i:I):
  ax3 ρ v p i-ax3 ρ v q i*MvPolynomial.C (ρ (f.r i))∈RingHom.ker π:=by
 rw[RingHom.mem_ker,map_sub,map_mul,ax3,ax3,←eval_map_apply,←eval_map_apply,
  h.left,h.right,eval_mul,eval_mul,eval_C]
 change c₀*eval (af4 π (ak0 ρ v i)) r.tp -
  c₀*eval (af4 π (ak0 ρ v i)) r.tq*af4 π (ρ (f.r i))=0
 rw[r.ayF,mul_assoc,sub_self]
theorem agI{a₀:Fin 4}(h:axP π p q r.tp r.tq c₀)
  (hjet:afR f ρ v d u T a₀ n)(hval:M.value=0)
  (hreg:∀z∈T,M.Regular d (u z))
  (hsee:∀z∈T,afX π M r.deriv (u z))
  (hx:∀z∈T,u z∈MvPolynomial.zeroLocus E (RingHom.ker π))
  (hs:s≤37212)(hn:234520<n):
  Sites f (RingHom.ker π) (ayn p q) T u (ax3 ρ v q):=by
 have hphy:=r.awu hjet.constant hjet.unit hjet.ae6 (by omega:0<n) hs
 have hp:p.natDegree≤234368:=h.ayt.trans (by rw[tp,natDegree_taylor];exact hphy.num)
 have hq:q.natDegree≤102332:=h.ayu.trans (by rw[tq,natDegree_taylor];exact hphy.den)
 apply ayf (n:=n) hjet.inside _ (r.ayb h)
 intro z hz
 have hw:=(hreg z hz).run (fun i=>(translate ρ v (f.g z)).coeff i)
  (by rw[hval];exact hjet.init _ hz)
  (aoQ hjet.constant hjet.unit (f.g z)) hjet.char
 have ho:=r.orbit.covers hjet.char (by omega:4≤n) (hx _ hz)
  (hreg z hz).unit hw (hsee _ hz)
 have hw':(translate ρ v (f.g z)).natDegree≤132168:=by
  rw[translate,natDegree_taylor]
  exact(natDegree_map_le ..).trans (b.aj9 (hjet.inside hz))
 exact⟨_,_,f3h (hreg z hz) r.orbit.denom hw ho (r.aya h) hp hq hw' hn⟩
end dP4
end
section
section
variable{k:Type} [Field k][Algebra k E][Algebra k G][Algebra E G]
 [IsScalarTower k E G]{θ:MvPolynomial (Fin 4) E →ₐ[E] G}
 {a₀:Fin 4}
namespace dP4
variable(r:dP4 θ.toRingHom b ρ v M d n s)
theorem ayc(h:axP θ.toRingHom p q r.tp r.tq c₀):
  ∀g∈ayn p q,c₀⁻¹*θ g∈avd E r.A r.B:=by
 let L:=(LinearMap.mul E G c₀⁻¹).comp θ.toLinearMap
 change ayn p q≤(avd E r.A r.B).comap L
 apply Submodule.span_le.mpr
 rintro _ (⟨i,rfl⟩|⟨i,rfl⟩)
 · change c₀⁻¹*θ.toRingHom (p.coeff i)∈avd E r.A r.B
   rw[←coeff_map,h.left,coeff_C_mul,←mul_assoc,inv_mul_cancel₀ h.unit,one_mul]
   rw[tp,num,Duo.akS,av1]
   exact ayi _ _ _ _ _ _ _
 · change c₀⁻¹*θ.toRingHom (q.coeff i)∈avd E r.A r.B
   rw[←coeff_map,h.right,coeff_C_mul,←mul_assoc,inv_mul_cancel₀ h.unit,one_mul]
   rw[tq,den,Duo.akT,av1]
   exact ayi _ _ _ _ _ _ _
theorem axY(hjet:afR f ρ v d u T a₀ n)(hval:M.value=0)
  (hreg:∀z∈T,M.Regular d (u z))
  (hsee:∀z∈T,afX θ.toRingHom M r.deriv (u z))
  (hx:∀z∈T,u z∈MvPolynomial.zeroLocus E (RingHom.ker θ.toRingHom))
  (hs:s≤37212)(hn:234520<n):
  anK (RingHom.ker θ.toRingHom) T u (af9 k r.A r.B):=by
 obtain⟨p,q,c,h⟩:=r.clear.ayd r.tp r.tq
 apply(r.agI h hjet hval hreg hsee hx hs hn).cover _ (inv_ne_zero h.unit) (r.ayc h)
 refine⟨q.coeff 0,ayr p q 0,?_⟩
 change θ.toRingHom (q.coeff 0)≠0
 rw[←coeff_map,h.right,coeff_C_mul,tq,taylor_coeff_zero]
 exact mul_ne_zero h.unit (r.unit hjet.ae6 (by omega))
end dP4
end
section
variable{a₀:Fin 4}
variable{k₀:Type} [Field k₀][Algebra k₀ G]
theorem dP4.covered(r:dP4 π b ρ v M d n s)
  (κ:k₀ →+* E)
  (hκ:∀c:k₀,af4 π (κ c)=algebraMap k₀ G c)
  (hjet:afR f ρ v d u T a₀ n)(hval:M.value=0)
  (hreg:∀z∈T,M.Regular d (u z))
  (hsee:∀z∈T,afX π M r.deriv (u z))
  (hx:∀z∈T,u z∈MvPolynomial.zeroLocus E (RingHom.ker π))
  (hs:s≤37212)(hn:234520<n):
  anK (RingHom.ker π) T u (af9 k₀ r.A r.B):=by
 letI:=κ.toAlgebra
 letI:=(af4 π).toAlgebra
 letI:IsScalarTower k₀ E G:=IsScalarTower.of_algebraMap_eq fun a=>(hκ a).symm
 let θ₀:MvPolynomial (Fin 4) E →ₐ[E] G:={π with commutes':=fun _=>rfl}
 exact dP4.axY (θ:=θ₀) (k:=k₀) r hjet hval hreg hsee hx hs hn
end
end
end
end
section
open Polynomial Finset abk.Geometry abk.Protocol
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
 {M:aeH E Coord}{f:Family}{b:f.bom}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:bon}{W:Coord→ℕ}{l:ℕ}
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable[Algebra k F][Infinite E]
theorem dP4.agG
  (g:dP4 φ b ι (ν Polynomial.X) (agF d R) d n r.x)
  (hc:∀c:k,af4 φ (afd E c)=algebraMap k F c)
  (hi:ι=(afd E).comp κ₀)(hd:afS k d)
  (hf:∀i,ak0 ι (ν Polynomial.X) i≠0)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hW:(agF d R).Small W s)(hw:∀j,j≠0→1≤W j)(hs:0<s)
  (hR:R∈RingHom.ker φ)(hR':aeU k R)
  (hcut:afO k (RingHom.ker φ)
   ((agF d R).bpv d b ι (ν Polynomial.X) n r.x) m)
  (hm:dim (RingHom.ker φ)=m+1)
  (he:(MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff<e)
  (ha:e*2^(m+1)*((51000*s:ℕ):ℚ)^m≤((m+1:ℕ):ℚ)*a):
  Cap (af9 k g.A g.B) (m+1) a:=by
 let H:=FractionRing (Polynomial F)
 letI:=(auo k E F H).toAlgebra
 have h:atz k F E H:=fun p=>aup p
 obtain⟨δ,hδ⟩:=auD F H
 let θ:=awo E H g.num g.den
 have hp:0<n:=by omega
 have hι (a:K):d (ι a)=0:=by rw[hi,RingHom.comp_apply,hd.constant]
 have ho:=g.old hd hc hι hf hp hr.aay.2.2.1
 have hker:=ho.specialize h
 have hgen:∀S∈RingHom.ker φ,aeU k S→ S∈RingHom.ker θ.toRingHom:=
  fun _=>ho.extend h hchar
 have hsep:φ (MvPolynomial.pderiv 3 R)≠0:=by
  have h0:φ (MvPolynomial.pderiv 3 R*MvPolynomial.pderiv 3 R)≠0:=g.orbit.denom
  rw[map_mul] at h0
  exact left_ne_zero_of_mul h0
 have hor:=ho.orbit h hd hδ (hgen _ hR hR') hsep
 have hθ:θ (MvPolynomial.X (agF d R).value) =
   algebraMap (Polynomial F) H g.num/algebraMap (Polynomial F) H g.den:=by
  change awo E H _ _ (MvPolynomial.X 0)=_
  rw[awp]
  change awn H g.num g.den 0=_
  rw[awn,aww,pow_one]
 have hQ:algebraMap (Polynomial F) H g.den≠0:=
  (map_ne_zero_iff _ (IsFractionRing.injective ..)).mpr fun h'=>
   g.unit hf hp (by rw[h',eval_zero])
 have hg:=g.awf h hc hi hd hδ hf hp
  (fun i hi'=>hchar i (by omega)) hor hker hθ
 refine g.rank h hc hi hQ hθ hg hr rfl hn hW hw hs ?_ hm he ha
 apply axt (RingHom.ker_isPrime _) hker (by omega)
 rw[hm]
 exact hcut _ (RingHom.ker_isPrime _) hker hgen (hg.singular g.upper (by omega))
end
end
end aaa
end
end
section
/- Pole geometry adapted from espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P16Arc015 and P17SurfaceSquareGroup.
Reparameterized for the 71.18 degree and rate bounds. -/
section UnitQuinticLocal
/-!
A filtration for the implicit derivative graph. It lives in the original
polynomial ring, so every equality here also holds on non-invariant curves.
Write L for the shift through order three, D for the separant, A for L R
and S for the last partial of D. Read a piece with first index e after
division by D^e. The generators A/D and S*A/D have vertical costs 2 and 1.
The latter consumes a full unit of both base degrees. These two constraints
force a triangular upper half in the sequence of coefficient spaces.
-/
noncomputable section
namespace aaa.boo
open Finset MvPolynomial abk.Geometry abk.Protocol
open scoped Classical
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
variable{E:Type} [Field E]{d:Derivation ℤ E E}
/-- The fourth derivative is computed as minus the numerator over the denominator. -/
structure boj(E:Type) [Field E] where
 den:Poly E
 top:Derivation ℤ E E→ Poly E
variable{R:boj E}{F G:Poly E}{a w i j e o t h h' g g' k k':ℕ}
abbrev hOY(d:Derivation ℤ E E):=dr d (1:Poly E) (after 3)
abbrev sep(R:boj E):=R.den
abbrev num(d:Derivation ℤ E E) (R:boj E):=R.top d
abbrev last(R:boj E):=pderiv 3 (sep R)
def field(d:Derivation ℤ E E)(R:boj E)(j:J):=
 sep R*after 3 j-if j=3 then num d R else 0
abbrev vel(d:Derivation ℤ E E) (R:boj E):=dr d (sep R) (field d R)
def bos(d:Derivation ℤ E E)(R:boj E):aeH E J where
 D:=sep R*sep R
 R:=vel d R (sep R)+vel d R (sep R)
 v:=fun j=>sep R*field d R j
 value:=0
abbrev deriv(d:Derivation ℤ E E) (R:boj E):=(bos d R).differential d
def boF(P:Poly E):boj E:=⟨pderiv 3 P,fun d=>hOY d P⟩
theorem boG(d:Derivation ℤ E E)(P:Poly E):
  bos d (boF P)=agF d P:=by
 have he:field d (boF P)=Implicit.W d (after 3) P 3:=by
  funext i
  by_cases h:i=3<;>simp[field,boF,Implicit.W,h,num,sep,hOY]
 simp only[bos,vel,he,agF,Implicit.agt,Implicit.delta]
 rfl
/-- e is the denominator exponent. The next three indices bound the
vertical cost, ordinary degree and derivative index, respectively. -/
inductive hOb(d:Derivation ℤ E E) (R:boj E) (a w:ℕ):
  ℕ→ℕ→ℕ→ℕ→ Poly E→ Prop
 | base {o t:ℕ} {P:Poly E} (ho:abo (fun _=>1) o P)
   (ht:abo Fin.val t P):hOb d R a w 0 0 o t P
 | unitD:hOb d R a w 1 0 0 0 (sep R)
 | slotW:hOb d R a w 1 2 1 4 (num d R)
 | slotV:hOb d R a w 1 1 a w (last R*num d R)
 | zero {e h g k:ℕ}:hOb d R a w e h g k 0
 | sub {e h g k:ℕ} {P Q:Poly E} (hp:hOb d R a w e h g k P)
   (hq:hOb d R a w e h g k Q):hOb d R a w e h g k (P-Q)
 | mul {e h g k i j o t:ℕ} {P Q:Poly E} (hp:hOb d R a w e h g k P)
   (hq:hOb d R a w i j o t Q):hOb d R a w (e+i) (h+j) (g+o) (k+t) (P*Q)
 | mono {e h g k i o t:ℕ} {P:Poly E} (hp:hOb d R a w e h g k P)
   (hh:h≤ i)(hg:g≤o)(hk:k≤t):hOb d R a w e i o t P
namespace hOb
theorem fit(hp:hOb d R a w e h g k F)(he:e=i)(hh:h≤h')(hg:g≤g')
  (hk:k≤k'):hOb d R a w i h' g' k' F:=he ▸ hp.mono hh hg hk
theorem add(hp:hOb d R a w e h g k F)(hq:hOb d R a w e h g k G):
  hOb d R a w e h g k (F+G):=by
 simpa only[zero_sub,sub_neg_eq_add] using hp.sub (zero.sub hq)
theorem alo(hp:hOb d R a w e h g k F)(c:E):
  hOb d R a w e h g k (C c*F):=by
 simpa only[Nat.zero_add] using
  (hOb.base (d:=d) (R:=R) (a:=a) (w:=w) (abo.const c) (abo.const c)).mul hp
theorem sum{ι:Type}{s:Finset ι}{f:ι→ Poly E}
  (hf:∀i∈s,hOb d R a w e h g k (f i)):
  hOb d R a w e h g k (∑i∈s,f i):=by
 induction s using Finset.induction_on with
 | empty=>simpa using (zero:hOb d R a w e h g k 0)
 | @insert x s hx ih=>
  rw[sum_insert hx]
  exact(hf x (mem_insert_self ..)).add (ih fun y hy=>hf y (mem_insert_of_mem hy))
end hOb
/-- a = floor(s/2), w = ceil(v/2) are sufficient. -/
structure Data(R:boj E) (a w:ℕ):Prop where
 ha:1≤a
 hw:4≤w
 bou:abo (fun _=>1) a (sep R)∧abo Fin.val (w-1) (sep R)
 boI:∀d,abo (fun _=>1) (a+1) (num d R)∧abo Fin.val (w+3) (num d R)
theorem boE{P:Poly E}{b u s v:ℕ}(hr:Law P 3 b u)(hb:2*(b-1)≤ s)
  (hu:2*(u-3)+1≤v)(hs:76≤ s)(hv:v=62∨v=76∨v=84∨84≤v):
  Data (boF P) (s/2) ((v+1)/2):=by
 have ho:abo (fun _=>1) (s/2+1) P:=
  abo.acJ (hr.agv.trans (by omega))
 have hi:abo Fin.val ((v+1)/2+2) P:=hr.index.mono (by omega)
 refine⟨by omega,by omega,⟨(ho.pd 3).mono (by omega),(hi.pd 3).mono ?_⟩,fun d=> ?_⟩
 · change (v+1)/2+2-3≤(v+1)/2-1
   omega
 exact⟨adX (n:=s/2+1) (c:=0) d _ _ abo.one (adL 3) ho,
  adX (n:=(v+1)/2+2) (c:=1) d _ _ (abo.one.mono (by decide:0≤1)) (adK 3) hi⟩
theorem aDU(d:Derivation ℤ E E)(R:boj E)(F:Poly E):
  deriv d R F=sep R*vel d R F:=by
 unfold deriv aeH.differential vel
 rw[aeJ,aeJ d (sep R) (field d R) F]
 simp only[bos,mul_assoc,mul_add,mul_sum]
theorem hO3(d:Derivation ℤ E E)(R:boj E)(F:Poly E):
  vel d R F=sep R*hOY d F-num d R*pderiv 3 F:=by
 rw[vel,hOY,aeJ,aeJ d 1 (after 3) F,one_mul,mul_add,mul_sum]
 simp only[field,sub_mul,ite_mul,zero_mul,sum_sub_distrib,sum_ite_eq',
  mem_univ,if_true,mul_assoc]
 ring
namespace Data
variable(z:Data R a w)
include z
theorem shift{o t:ℕ}(ho:abo (fun _=>1) o F)(ht:abo Fin.val t F):
  hOb d R a w 0 0 o (t+1) (hOY d F):=
 .base (adX d _ _ abo.one (adL 3) ho)
  (adX d _ _ (abo.one.mono (by decide:0≤1)) (adK 3) ht)
theorem hOf{o t:ℕ}(ho:abo (fun _=>1) o F)(ht:abo Fin.val t F):
  hOb d R a w 0 0 (o+a) (t+w) (vel d R F):=by
 refine .base (adX d _ _ z.bou.1 ?_ ho)
  (adX d _ _ (z.bou.2.mono (Nat.sub_le w 1)) ?_ ht)
 · intro i
   unfold field
   apply abo.sub
   · exact(z.bou.1.mul (adL 3 i)).mono (by omega)
   split
   · exact(z.boI d).1.mono (by omega)
   · exact abo.zero
 · intro i
   unfold field
   apply abo.sub
   · have:=z.hw
     exact(z.bou.2.mul (adK 3 i)).mono (by omega)
   split
   · subst i
     exact(z.boI d).2.mono (by change w+3≤3+w;omega)
   · exact abo.zero
theorem hOH:abo (fun _=>1) (a-1) (last R) ∧
  abo Fin.val (w-4) (last R):=
 ⟨z.bou.1.pd 3,(z.bou.2.pd 3).mono (by
  change w-1-3≤w-4
  omega)⟩
theorem hON(d:Derivation ℤ E E):
  hOb d R a w 0 0 a w (pderiv 3 (num d R)):=
 .base (((z.boI d).1.pd 3).mono (by omega))
  (((z.boI d).2.pd 3).mono (by change w+3-3≤w;omega))
theorem rate(d:Derivation ℤ E E):
  hOb d R a w 1 1 a w (vel d R (sep R)):=by
 rw[hO3,mul_comm (num d R)]
 refine hOb.sub ?_ hOb.slotV
 have hw:=z.hw
 exact(hOb.unitD.mul (z.shift z.bou.1 z.bou.2)).mono
  Dp (by omega) (by omega)
theorem hOR(d:Derivation ℤ E E):
  hOb d R a w (1+1) (2+1) (1+a) (4+w) (deriv d R (num d R)):=by
 rw[aDU,hO3,mul_sub]
 have H:=z.shift (d:=d) (z.boI d).1 (z.boI d).2
 exact((hOb.unitD.mul (hOb.unitD.mul H)).mono Dp (by omega) (by omega)).sub
  ((hOb.unitD.mul (hOb.slotW.mul (z.hON d))).mono Dp (by omega) (by omega))
theorem hOQ(d:Derivation ℤ E E):
  hOb d R a w (1+1) (1+1) (a+a) (w+w) (deriv d R (last R*num d R)):=by
 have ha:=z.ha
 have hw:=z.hw
 have hl:hOb d R a w 0 0 (a-1) (w-4) (last R):= .base z.hOH.1 z.hOH.2
 have H:=z.shift (d:=d) (z.boI d).1 (z.boI d).2
 have h₁:=hOb.unitD.mul ((z.hOf (d:=d) z.hOH.1 z.hOH.2).mul hOb.slotW)
 have h₂:=hl.mul (hOb.unitD.mul (hOb.unitD.mul H))
 have h₃:=hOb.unitD.mul (hOb.slotV.mul (z.hON d))
 have he:deriv d R (last R*num d R) =
   sep R*(vel d R (last R)*num d R) +
   (last R*(sep R*(sep R*hOY d (num d R))) -
    sep R*((last R*num d R)*pderiv 3 (num d R))):=by
  rw[aDU,Derivation.leibniz,hO3 d R (num d R)]
  simp only[smul_eq_mul]
  ring
 rw[he]
 exact(h₁.mono Dp (by omega) (by omega)).add
  ((h₂.mono Dp (by omega) (by omega)).sub
   (h₃.mono Dp (by omega) (by omega)))
end Data
namespace hOb
theorem arh(hp:hOb d R a w e h g k F)(z:Data R a w):
  hOb d R a w (e+1) (h+1) (g+a) (k+w) (deriv d R F):=by
 induction hp with
 | base ho ht=>
  rw[aDU]
  exact(hOb.unitD.mul (z.hOf ho ht)).mono Dp (by omega) (by omega)
 | unitD=>
  rw[aDU]
  exact(hOb.unitD.mul (z.rate d)).mono Dp (by omega) (by omega)
 | slotW=>exact z.hOR d
 | slotV=>exact z.hOQ d
 | zero=>rw[map_zero];exact .zero
 | sub _ _ ih iq=>rw[map_sub];exact ih.sub iq
 | mul hp hq ih iq=>
  rw[Derivation.leibniz,smul_eq_mul,smul_eq_mul]
  exact((hp.mul iq).fit (by omega) (by omega) (by omega) (by omega)).add
   ((hq.mul ih).fit (by omega) (by omega) (by omega) (by omega))
 | mono _ _ _ _ ih=>exact ih.mono (by omega) (by omega) (by omega)
theorem hOG(hp:hOb d R a w e h g k F)(z:Data R a w)(i:ℕ):
  hOb d R a w (e+i) (h+i) (g+i*a) (k+i*w) ((deriv d R)^[i] F):=by
 induction i with
 | zero=>simpa
 | succ i ih=>
  rw[Function.iterate_succ_apply']
  simp only[Nat.succ_mul,←Nat.add_assoc]
  exact ih.arh z
end hOb
/-- At cost n the residual ordinary and index widths are bounded by a*n
and w*n. The exponent e is tracked exactly along each matrix diagonal. -/
abbrev Section(d:Derivation ℤ E E) (R:boj E) (a w e n:ℕ) (F:Poly E):=
 hOb d R a w e n (n*a) (n*w) F
namespace Section
theorem mul(hp:Section d R a w e h F)(hq:Section d R a w i j G):
  Section d R a w (e+i) (h+j) (F*G):=by
 unfold Section
 rw[add_mul,add_mul]
 exact hOb.mul hp hq
theorem pow(hp:Section d R a w e h F)(n:ℕ):
  Section d R a w (n*e) (n*h) (F^n):=by
 induction n with
 | zero=>
  simp only[pow_zero,zero_mul,Section]
  exact hOb.base abo.one abo.one
 | succ n ih=>rw[pow_succ,Nat.succ_mul,Nat.succ_mul];exact Section.mul ih hp
theorem prod{ι:Type}{s:Finset ι}{f:ι→ Poly E}{p q:ι→ℕ}
  (hf:∀i∈s,Section d R a w (p i) (q i) (f i)):
  Section d R a w (∑i∈s,p i) (∑i∈s,q i) (∏i∈s,f i):=by
 induction s using Finset.induction_on with
 | empty=>
  simp only[sum_empty,prod_empty,Section,zero_mul]
  exact hOb.base abo.one abo.one
 | @insert x s hx ih=>
  rw[sum_insert hx,sum_insert hx,prod_insert hx]
  exact Section.mul (hf x (mem_insert_self ..)) (ih fun y hy=>hf y (mem_insert_of_mem hy))
theorem iterate(hp:Section d R a w e h F)(z:Data R a w)(i:ℕ):
  Section d R a w (e+i) (h+i) ((deriv d R)^[i] F):=by
 unfold Section
 rw[add_mul,add_mul]
 exact hp.hOG z i
end Section
namespace Data
variable(z:Data R a w)
include z
theorem denom(d:Derivation ℤ E E):
  Section d R a w 1 1 (bos d R).D:=by
 have hd:hOb d R a w 0 0 a (w-1) (sep R):= .base z.bou.1 z.bou.2
 change hOb d R a w 1 1 (1*a) (1*w) (sep R*sep R)
 rw[one_mul,one_mul]
 exact(hOb.unitD.mul hd).mono Dp (by omega) (by omega)
theorem flow(d:Derivation ℤ E E)(i:ℕ):
  Section d R a w i (i+1) ((bos d R).flow d i):=by
 induction i with
 | zero=>
  have ha:=z.ha
  rw[aeH.flow]
  change hOb d R a w 0 1 (1*a) (1*w) (MvPolynomial.X 0)
  rw[one_mul,one_mul]
  have h₀:hOb d R a w 0 0 1 0 (MvPolynomial.X 0):=
   .base (abo.var _) (abo.var _)
  exact h₀.mono Dp ha (Nat.zero_le _)
 | succ i ih=>
  have ht:Section d R a w 1 1 (bos d R).R:=by
   unfold Section
   rw[one_mul,one_mul]
   exact(z.rate d).add (z.rate d)
  rw[aeH.flow,aeH.step]
  have h₀:=ih.arh z
  have h₁:=Section.mul ht ih
  rw[Nat.add_comm 1 i,Nat.add_comm 1 (i+1)] at h₁
  apply hOb.alo
  refine hOb.sub ?_ (h₁.alo _)
  simp only[Nat.succ_mul] at h₀ ⊢
  exact h₀
omit z in
theorem hOj{σ:Type}(D:MvPolynomial σ E)(G:ℕ→MvPolynomial σ E)
  (P Q:Polynomial E){n i:ℕ}(hi:i<n):
  (aaa.defect D G n P Q).coeff i =
   D^i*MvPolynomial.C (P.coeff i) -
   ∑j∈antidiagonal i,(D^j.1*MvPolynomial.C (Q.coeff j.1))*G j.2:=by
 rw[aaa.defect,Polynomial.ofFn_coeff_eq_val_of_lt _ hi]
theorem defect(d:Derivation ℤ E E)(P Q:Polynomial E){n i:ℕ}(hi:i<n):
  Section d R a w i (i+1)
   ((aaa.defect (bos d R).D ((bos d R).flow d) n P Q).coeff i):=by
 rw[hOj _ _ _ _ hi]
 have hd (j:ℕ) (c:E):Section d R a w j j ((bos d R).D^j*C c):=by
  rw[mul_comm]
  have hh:=Section.pow (z.denom d) j
  rw[mul_one] at hh
  exact hh.alo _
 refine hOb.sub ?_ (hOb.sum (fun j hj=> ?_))
 · have hb:=hd i (P.coeff i)
   simp only[Nat.succ_mul]
   exact hb.mono (by omega) (by omega) (by omega)
 · have he:j.1+j.2=i:=mem_antidiagonal.mp hj
   have hh:=Section.mul (hd j.1 (Q.coeff j.1)) (z.flow d j.2)
   rw[←Nat.add_assoc,he] at hh
   exact hh
end Data
open Matrix
variable{I:Type} [Fintype I][DecidableEq I]{V W:Polynomial (Poly E)}
 {n r x y:ℕ}
def Entry(d:Derivation ℤ E E)(R:boj E)(a w i j:ℕ)(F:Poly E):=
 F≠0→j≤ i∧Section d R a w (i-j) (i-j+1) F
theorem det{M:Matrix I I (Poly E)}(u v:I→ℕ)
  (hp:∀i j,Entry d R a w (u i) (v j) (M i j))
  (hu:(∑i,u i)=r + ∑i,v i):
  Section d R a w r (r+Fintype.card I) M.det:=by
 rw[Matrix.det_apply']
 refine hOb.sum fun π _=> ?_
 rw[←map_intCast (MvPolynomial.C (σ:=J) (R:=E))]
 refine hOb.alo ?_ _
 by_cases he: ∏i,M (π i) i=0
 · rw[he];exact hOb.zero
 have hc (i:I):=hp (π i) i (prod_ne_zero_iff.mp he i (mem_univ i))
 have hu':(∑i,(u (π i)-v i))+(∑i,v i)=r + ∑i,v i:=by
  rw[←sum_add_distrib]
  simp_rw [fun i=>Nat.sub_add_cancel (hc i).1]
  rwa[Equiv.sum_comp π u]
 have hv:(∑i,(u (π i)-v i))=r:=by omega
 have hm:=Section.prod (p:=fun i=>u (π i)-v i) (q:=fun i=>u (π i)-v i+1)
  (s:=univ) (f:=fun i=>M (π i) i) (fun i _=>(hc i).2)
 rw[sum_add_distrib,hv,sum_const,card_univ,smul_eq_mul,mul_one] at hm
 exact hm
theorem ak9(hV:∀i<n,Section d R a w i (i+1) (V.coeff i))(hi:i<n):
  Entry d R a w i j ((V*Polynomial.X^j).coeff i):=by
 rw[Polynomial.coeff_mul_X_pow']
 split_ifs with hj
 · exact fun _=>⟨hj,hV _ (by omega)⟩
 exact fun hn=>(hn rfl).elim
theorem row(hV:∀i<n,Section d R a w i (i+1) (V.coeff i))
  (hW:∀i<n,Section d R a w i (i+1) (W.coeff i))(hi:i<n)(j:Col x y):
  Entry d R a w i (index j) (alu V W i j):=by
 cases j with
 | inl j=>exact ak9 hV hi
 | inr j=>exact ak9 hW hi
theorem aD6(hV:∀i<n,Section d R a w i (i+1) (V.coeff i))
  (hW:∀i<n,Section d R a w i (i+1) (W.coeff i))(hy:y≤x)(hn:2*x≤n):
  Section d R a w (x*x-y*y) (x*x-y*y+2*x) (square V W (x+y) (x-y)).det:=by
 have hcard:Fintype.card (Col (x+y) (x-y))=2*x:=by
  unfold Col
  rw[Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
  omega
 have hc:=det (M:=square V W (x+y) (x-y)) (fun i=>(finSumFinEquiv i).val)
  index (fun i j=>row hV hW ((finSumFinEquiv i).isLt.trans_le (by omega)) j)
  (r:=x*x-y*y) (by
   rw[Equiv.sum_comp finSumFinEquiv Fin.val]
   exact(alE hy).trans (add_comm _ _))
 rwa[hcard] at hc
variable{f:Family}{basis:f.bom}{ι:K →+* E}{u:E}{q:bon}
theorem Data.check(z:Data R a w)(d:Derivation ℤ E E)(basis:f.bom)
  (ι:K →+* E)(u:E)(hq:q.Valid basis.d)(hn:2*q.x≤n):
  Section d R a w (q.x*q.x-basis.d*basis.d) (q.wt basis.d)
   ((bos d R).bpv d basis ι u n q.x):=by
 have hd:basis.d≤q.x:=by
  obtain⟨hl,hx,_⟩:=hq.aay
  omega
 have he:q.wt basis.d=q.x*q.x-basis.d*basis.d+2*q.x:=by
  unfold bon.wt
  have:=Nat.mul_le_mul hd hd
  omega
 rw[he]
 unfold aeH.bpv Family.bom.anr Family.bom.ans
 exact aD6 (fun _ hi=>z.defect d _ _ hi) (fun _ hi=>z.defect d _ _ hi) hd hn
theorem Data.dO8(z:Data R a w)(d:Derivation ℤ E E)(basis:f.bom)
  (ι:K →+* E)(u:E)(hq:q.Valid basis.d)(hn:2*q.x≤n)(i:ℕ):
  Section d R a w (q.x*q.x-basis.d*basis.d+i) (q.wt basis.d+i)
   ((deriv d R)^[i] ((bos d R).bpv d basis ι u n q.x)):=
 Section.iterate (z.check d basis ι u hq hn) z i
end aaa.boo
end
/-! Normal forms and the chart on D W = A. -/
noncomputable section
namespace aaa.boo
open MvPolynomial Finset abk.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
variable{E:Type} [Field E]{d:Derivation ℤ E E}{R:boj E}{F G:Poly E}
 {a w e h g k i j o t r n m:ℕ}
/-- The span of products D^i A^r (S A)^j F. The three resource
inequalities are independent. -/
inductive Span(d:Derivation ℤ E E) (R:boj E) (a w e h g k:ℕ):Poly E→ Prop
 | term (i r j o t:ℕ) (F:Poly E)
   (ho:abo (fun _=>1) o F)(ht:abo Fin.val t F)
   (he:i+r+j=e)(hh:2*r+j≤h)(hg:o+r+j*a≤g)(hk:t+4*r+j*w≤k):
   Span d R a w e h g k (sep R^i*num d R^r*(last R*num d R)^j*F)
 | sub {F G:Poly E} (hf:Span d R a w e h g k F) (hg:Span d R a w e h g k G):
   Span d R a w e h g k (F-G)
namespace Span
theorem mono(hf:Span d R a w e h g k F)(hh:h≤ i)(hg:g≤j)(hk:k≤t):
  Span d R a w e i j t F:=by
 induction hf with
 | term _ _ _ _ _ _ ho ht he hx hy hz=>
  exact .term _ _ _ _ _ _ ho ht he (hx.trans hh) (hy.trans hg) (hz.trans hk)
 | sub _ _ ih iq=>exact ih.sub iq
theorem hOM(hf:Span d R a w e h g k F){p q s u v b c:ℕ}
  (ho:abo (fun _=>1) o G)(ht:abo Fin.val t G)
  (he:p+q+s=u)(hh:2*q+s≤v)(hg:o+q+s*a≤b)(hk:t+4*q+s*w≤c):
  Span d R a w (e+u) (h+v) (g+b) (k+c)
   (F*(sep R^p*num d R^q*(last R*num d R)^s*G)):=by
 induction hf with
 | term i r j o' t' H ho' ht' he' hh' hg' hk'=>
  have hz:Span d R a w (e+u) (h+v) (g+b) (k+c)
    (sep R^(i+p)*num d R^(r+q)*(last R*num d R)^(j+s)*(H*G)):=
   .term _ _ _ _ _ _ (ho'.mul ho) (ht'.mul ht) (by omega) (by omega)
    (by rw[add_mul];omega) (by rw[add_mul];omega)
  rw[pow_add,pow_add,pow_add] at hz
  convert hz using 1
  ring
 | sub _ _ ih iq=>rw[sub_mul];exact ih.sub iq
theorem mul(hf:Span d R a w e h g k F)(hg:Span d R a w i j o t G):
  Span d R a w (e+i) (h+j) (g+o) (k+t) (F*G):=by
 induction hg with
 | term p q s _ _ _ ho ht he hh hg hk=>exact hf.hOM ho ht he hh hg hk
 | sub _ _ ih iq=>rw[mul_sub];exact ih.sub iq
end Span
theorem hOb.normal(hf:hOb d R a w e h g k F):Span d R a w e h g k F:=by
 induction hf with
 | @base g k F ho ht=>
  simpa using (Span.term (d:=d) (R:=R) (a:=a) (w:=w) (e:=0) (h:=0)
   (g:=g) (k:=k) 0 0 0 _ _ _ ho ht rfl le_rfl
   (by simp) (by simp):Span d R a w 0 0 _ _ _)
 | unitD=>
  simpa using (Span.term (d:=d) (R:=R) (a:=a) (w:=w) (e:=1) (h:=0) (g:=0) (k:=0)
   1 0 0 0 0 1 abo.one abo.one rfl Dp (by simp) (by simp))
 | slotW=>
  simpa using (Span.term (d:=d) (R:=R) (a:=a) (w:=w) (e:=1) (h:=2) (g:=1) (k:=4)
   0 1 0 0 0 1 abo.one abo.one rfl Dp (by simp) (by simp))
 | slotV=>
  simpa using (Span.term (d:=d) (R:=R) (a:=a) (w:=w) (e:=1) (h:=1) (g:=a) (k:=w)
   0 0 1 0 0 1 abo.one abo.one rfl Dp (by simp) (by simp))
 | @zero e h g k=>
  simpa using (Span.term (d:=d) (R:=R) (a:=a) (w:=w) (e:=e) (h:=h) (g:=g) (k:=k)
   e 0 0 0 0 0 abo.zero abo.zero (by omega) (by omega) (by simp) (by simp))
 | sub _ _ ih iq=>exact ih.sub iq
 | mul _ _ ih iq=>exact ih.mul iq
 | mono _ hh hg hk ih=>exact ih.mono hh hg hk
section Lift
variable{σ τ:Type}{B:Embedding E σ τ}{P Q:MvPolynomial σ E}
theorem dTm(hp:B.lifts P i)(he:i≤j):B.lifts P j:=by
 obtain⟨g,hg,h⟩:=hp
 exact⟨g,hg.trans he,h⟩
theorem dTn(hp:B.lifts P i)(hq:B.lifts Q j):B.lifts (P*Q) (i+j):=by
 obtain⟨g,hg,h⟩:=hp
 obtain⟨f,hf,h'⟩:=hq
 exact⟨g*f,(totalDegree_mul ..).trans (Nat.add_le_add hg hf),by rw[map_mul,h,h']⟩
theorem hOL(hp:B.lifts P i)(hq:B.lifts Q i):B.lifts (P-Q) i:=by
 obtain⟨g,hg,h⟩:=hp
 obtain⟨f,hf,h'⟩:=hq
 exact⟨g-f,(totalDegree_sub ..).trans (max_le hg hf),by rw[map_sub,h,h']⟩
end Lift
variable(B:Box J)
local notation "Y" => Option J
/-- One block costs 500*l. In the lower half of the polygon W and
the old chart can be used independently. The other slots are powers of V. -/
abbrev hOd(l:ℕ):=(B.anL 253×Fin (250*l+1)) ⊕ Fin (500*l+1)
abbrev inc(E:Type) [Field E]:Poly E →ₐ[E] MvPolynomial Y E:=
 rename (some:J→Y)
abbrev W(E:Type) [Field E]:MvPolynomial Y E:=MvPolynomial.X none
abbrev V(R:boj E):=inc E (last R)*W E
def flat(B:Box J):B.anL 253:=⟨0,by simp[Box.mem,inside]⟩
def origin(B:Box J)(i:J):B.anL 253:=⟨Finsupp.single i 1,by
 rw[Box.mem,inside,Finsupp.weight_single,Finsupp.weight_single,one_smul,one_smul]
 exact⟨(B.first i).trans (by omega),(B.second i).trans (by omega)⟩⟩
def afH(l:ℕ)(R:boj E):hOd B l→MvPolynomial Y E
 | .inl (x,i)=>inc E (monomial x.val 1)*W E^i.val
 | .inr j=>V R^j.val
def aeX{l:ℕ}(hl:0<l)(R:boj E):Embedding E Y (hOd B l) where
 afH:=aeval (afH B l R)
 anp
  | .some i=> .inl (origin B i,0)
  | .none=> .inl (flat B,⟨1,by omega⟩)
 unit:=by
  intro i
  cases i with
  | none=>simp[afH,flat,monomial_zero',W]
  | some i=>
   rw[aeval_X]
   change inc E (MvPolynomial.X i)*W E^0=_
   simp[inc]
theorem hO2{x:J →₀ ℕ}(hx:B.mem (n+m) x):
  ∃u v,x=u+v∧B.mem n u∧B.mem m v:=by
 induction m generalizing x with
 | zero=>exact⟨x,0,by simp,hx,by simp[Box.mem,inside]⟩
 | succ m ih=>
  obtain⟨u,v,rfl,hu,hv⟩:=B.split hx
  obtain⟨u',v',rfl,hu',hv'⟩:=ih hu
  refine⟨u',v'+v,by rw[add_assoc],hu',?_⟩
  unfold Box.mem inside at hv' ⊢
  rw[map_add,map_add,Nat.mul_succ,Nat.mul_succ]
  exact⟨Nat.add_le_add hv'.1 (by simpa using hv.1),Nat.add_le_add hv'.2 (by simpa using hv.2)⟩
variable{l:ℕ}
theorem hOh(hl:0<l){x:J →₀ ℕ}(hx:B.mem (253*n) x)
  (hr:r≤250*l*n)(c:E):
  (aeX B hl R).lifts (inc E (monomial x c)*W E^r) n:=by
 induction n generalizing x r with
 | zero=>
  have he:x=0:=(Finsupp.degree_eq_zero_iff _).mp
   (Nat.eq_zero_of_le_zero (by simpa using B.degree hx))
  have hr':r=0:=by omega
  subst x r
  rw[monomial_zero',pow_zero,mul_one]
  exact⟨C c,by simp,((aeX B hl R).afH.commutes c).trans ((inc E).commutes c).symm⟩
 | succ n ih=>
  rw[Nat.mul_succ] at hx hr
  obtain⟨u,v,rfl,hu,hv⟩:=hO2 B hx
  let k:=min r (250*l)
  have hk:k≤r:=min_le_left _ _
  have hk':k≤250*l:=min_le_right _ _
  obtain⟨P,hP,he⟩:=ih hu (show r-k≤250*l*n by unfold k;omega)
  let I:hOd B l:= .inl (⟨v,hv⟩,⟨k,by omega⟩)
  refine⟨P*MvPolynomial.X I,(totalDegree_mul ..).trans
   (Nat.add_le_add hP (totalDegree_X _).le),?_⟩
  rw[map_mul,he]
  have hi:(aeX B hl R).afH (MvPolynomial.X I) =
    inc E (monomial v 1)*W E^k:=by
   unfold aeX
   rw[aeval_X]
   rfl
  rw[hi,mul_mul_mul_comm,←map_mul,monomial_mul_monomial,mul_one,←pow_add,Nat.sub_add_cancel hk]
theorem ady(hl:0<l)(hs:abo B.S (B.a*(253*n)) F)
  (ht:abo B.T (B.b*(253*n)) F)(hr:r≤250*l*n):
  (aeX B hl R).lifts (inc E F*W E^r) n:=by
 choose P hP he using fun x: ↥F.support=>
  hOh B (R:=R) hl (n:=n) (x:=x.val) ⟨hs x.val x.property,ht x.val x.property⟩
   hr (F.coeff x.val)
 refine⟨∑x,P x,totalDegree_finsetSum_le fun i _=>hP i,?_⟩
 rw[map_sum]
 simp_rw [he]
 rw[←sum_mul,←map_sum]
 exact congrArg (fun y=>inc E y*W E^r)
  ((sum_attach F.support (fun x=>monomial x (F.coeff x))).trans (as_sum F).symm)
theorem hOg(hl:0<l)(hj:j≤500*l*n):
  (aeX B hl R).lifts (V R^j) n:=by
 induction n generalizing j with
 | zero=>
  rw[show j=0 by omega,pow_zero]
  exact⟨1,by simp,map_one _⟩
 | succ n ih=>
  rw[Nat.mul_succ] at hj
  let k:=min j (500*l)
  have hk:k≤j:=min_le_left _ _
  have hk':k≤500*l:=min_le_right _ _
  obtain⟨P,hP,he⟩:=ih (show j-k≤500*l*n by unfold k;omega)
  let I:hOd B l:= .inr ⟨k,by omega⟩
  refine⟨P*MvPolynomial.X I,(totalDegree_mul ..).trans
   (Nat.add_le_add hP (totalDegree_X _).le),?_⟩
  have hi:(aeX B hl R).afH (MvPolynomial.X I)=V R^k:=by
   unfold aeX
   rw[aeval_X]
   rfl
  rw[map_mul,he,hi,←pow_add,Nat.sub_add_cancel hk]
theorem pack(hl:0<l)(hj:2*r+j≤n*(500*l)):
  ∃u v,u+v≤n+1∧r≤250*l*u∧j≤500*l*v∧n*(500*l)-j≤500*l*u:=by
 let k:=j/(500*l)
 have h:0<500*l:=by omega
 have hk:500*l*k≤j:=Nat.mul_div_le _ _
 have hk':j<500*l*(k+1):=Nat.lt_mul_div_succ _ h
 have hkn:k≤n:=by
  apply Nat.le_of_mul_le_mul_left _ h
  rw[mul_comm _ n]
  omega
 have hh:500*l*(n-k)+500*l*k=n*(500*l):=by
  rw[←mul_add,Nat.sub_add_cancel hkn,mul_comm]
 have hu:2*(250*l*(n-k))=500*l*(n-k):=by ring
 exact⟨n-k,k+1,by omega,by omega,by omega,by omega⟩
theorem hOm{x:ℕ}(ha:500*l*a≤253*x)
  (hg:g+j*a≤n*(500*l)*a)(hu:n*(500*l)-j≤500*l*o):
  g≤x*(253*o):=by
 have h:n*(500*l)≤500*l*o+j:=by omega
 have ht:=Nat.mul_le_mul_right a h
 rw[add_mul,mul_right_comm (500*l) o a] at ht
 have hz:=Nat.mul_le_mul_right o ha
 rw[mul_comm 253 x,mul_assoc x] at hz
 omega
/-- Termwise graph lifting. The quotient map can take values in any
commutative ring satisfying the graph equation. -/
theorem hOW{s v:ℕ}(hs:af0 B l s v)
  (ha:500*l*a≤253*B.a)(hw:500*l*w≤253*B.b)
  {U:Type} [CommRing U](φ:MvPolynomial Y E →+* U)
  (hW:φ (inc E (sep R))*φ (W E)=φ (inc E (num d R)))
  (hf:Section d R a w e (n*(500*l)) F):
  ∃P,(aeX B hs.pos R).lifts P (n+1) ∧
   φ (inc E F)=φ (inc E (sep R))^e*φ P:=by
 have hh:=hf.normal
 clear hf
 induction hh with
 | term i r j o t G ho ht he hv hg hk=>
  obtain⟨p,q,hpq,hr,hj,amP⟩:=pack hs.pos hv
  have hz:abo B.S (B.a*(253*p)) G:=by
   rw[hs.first]
   exact ho.mono (hOm ha (by omega) amP)
  have hy:abo B.T (B.b*(253*p)) G:=by
   rw[hs.second]
   exact ht.mono (hOm hw (by omega) amP)
  refine⟨(inc E G*W E^r)*V R^j,dTm
   (dTn (ady B hs.pos hz hy hr) (hOg B hs.pos hj)) hpq,?_⟩
  rw[←he]
  simp only[V,map_mul,map_pow,←hW,pow_add,mul_pow]
  ring
 | sub _ _ ih iq=>
  obtain⟨P,hp,he⟩:=ih
  obtain⟨Q,hq,he'⟩:=iq
  exact⟨P-Q,hOL hp hq,by rw[map_sub,map_sub,map_sub,he,he',mul_sub]⟩
theorem dPa{s v:ℕ}(hs:af0 B l s v)(hs':76≤ s)(hv:v=62∨v=76∨v=84∨84≤v)
  {U:Type} [CommRing U](φ:MvPolynomial Y E →+* U)
  (hW:φ (inc E (sep R))*φ (W E)=φ (inc E (num d R)))
  (hf:Section d R (s/2) ((v+1)/2) e n F):
  ∃P,(aeX B hs.pos R).lifts P (n+1) ∧
   φ (inc E (F^(500*l)))=φ (inc E (sep R))^((500*l)*e)*φ P:=by
 have hp:=Section.pow hf (500*l)
 rw[mul_comm (500*l) n] at hp
 refine hOW B hs ?_ ?_ φ hW hp
 · rw[mul_comm 500 l,mul_assoc]
   exact(Nat.mul_le_mul_left l (show 500*(s/2)≤253*s by omega)).trans
    (by rw[mul_left_comm];exact Nat.mul_le_mul_left _ hs.horizontal)
 · rw[mul_comm 500 l,mul_assoc]
   exact(Nat.mul_le_mul_left l (show 500*((v+1)/2)≤253*v by omega)).trans
    (by rw[mul_left_comm];exact Nat.mul_le_mul_left _ hs.vertical)
end aaa.boo
end
/-! Projection of the regular graph to its four original coordinates.
The fifth coordinate is W = A / D. All comparisons below take place on
the open set D ≠ 0. -/
noncomputable section
namespace aaa.boo
open MvPolynomial Finset Filter Module abk.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Y" => Option J
local notation "Poly" => MvPolynomial J
local notation "Ext" => MvPolynomial Y
variable{E:Type} [Field E]{F D A:Poly E}{f:Ext E}
 {P:Ideal (Poly E)}{Q:Ideal (Ext E)}{x:J→E}{n k:ℕ}
theorem hOk{σ:Type}(T:ℕ→MvPolynomial σ E→ Prop)
  (c:∀n a,T n (C a))(add:∀n p q,T n p→T n q→T n (p+q))
  (step:∀n p i,T n p→T (n+1) (p*MvPolynomial.X i))
  {p:MvPolynomial σ E}(hp:p.totalDegree≤n):T n p:=by
 have mono (m:σ →₀ ℕ) (a:E) (h:m.degree≤n):T n (monomial m a):=by
  clear hp
  induction n generalizing m with
  | zero=>
   have hm:=(Finsupp.degree_eq_zero_iff _).mp (Nat.eq_zero_of_le_zero h)
   rw[hm,monomial_zero']
   exact c _ _
  | succ n ih=>
   by_cases hm:m=0
   · rw[hm,monomial_zero'];exact c _ _
   obtain⟨i,hi⟩:∃i,m i≠0:=by
    by_contra! h'
    exact hm (by ext i;exact h' i)
   let u:=m-Finsupp.single i 1
   have he:m=u+Finsupp.single i 1:=by
    ext j
    by_cases hj:i=j
    · subst j
      simp[u];omega
    simp[u,Finsupp.single_apply,hj]
   rw[he,map_add,Finsupp.degree_single] at h
   rw[he,monomial_add_single,pow_one]
   exact step n _ _ (ih u (by omega))
 have hs (s:Finset (σ →₀ ℕ)) (hh:s⊆p.support):
   T n (∑m∈s,monomial m (p.coeff m)):=by
  induction s using Finset.induction_on with
  | empty=>rw[sum_empty];simpa using c n 0
  | @insert m s hm ih=>
   rw[sum_insert hm]
   exact add n _ _ (mono m _ ((le_totalDegree (hh (mem_insert_self ..))).trans hp))
    (ih fun _ hx=>hh (mem_insert_of_mem hx))
 exact(as_sum p).symm ▸ hs p.support le_rfl
def base(Q:Ideal (Ext E)):Ideal (Poly E):=Ideal.comap (inc E) Q
def inclusion(Q:Ideal (Ext E)):Poly E ⧸ base Q →ₐ[E] Ext E ⧸ Q:=
 Ideal.quotientMapₐ _ (inc E) le_rfl
theorem inclusion_inj(Q:Ideal (Ext E)):Function.Injective (inclusion Q):=by
 intro x y h
 obtain⟨a,rfl⟩:=Ideal.Quotient.mk_surjective x
 obtain⟨b,rfl⟩:=Ideal.Quotient.mk_surjective y
 change Ideal.Quotient.mk Q (inc E a)=Ideal.Quotient.mk Q (inc E b) at h
 rw[Ideal.Quotient.eq,←map_sub] at h
 exact Ideal.Quotient.eq.mpr h
def eqn(D A:Poly E):=inc E D*W E-inc E A
def dO1(D A:Poly E)(x:J→E):Y→E
 | some i=>x i
 | none=>eval x A/eval x D
theorem dOZ(y:Y→E)(F:Poly E):
  eval y (inc E F)=eval (y ∘ some) F:=by
 simp[inc,eval_rename]
theorem dO0{y:Y→E}(hf:F∈afE (y ∘ some) n):
  inc E F∈afE y n:=by
 have h:Ideal.map (inc E) (afE (y ∘ some) 1)≤afE y 1:=by
  rw[Ideal.map_le_iff_le_comap]
  intro G hG
  change inc E G∈afE y 1
  rw[afF,aeval_eq_eval,dOZ,←aeval_eq_eval]
  exact afF.mp hG
 have he:Ideal.map (inc E) (afE (y ∘ some) n)≤afE y n:=by
  rw[anC,anC y,Ideal.map_pow]
  exact Ideal.pow_right_mono h _
 exact he (Ideal.mem_map_of_mem _ hf)
theorem dOY(hp:P.IsPrime)(hs:D∉P)(A:Poly E):
  ∃Q:Ideal (Ext E),Q.IsPrime∧base Q=P∧eqn D A∈Q:=by
 obtain⟨K,inst,φ,rfl⟩:=aot hp
 let v:Y→K:=fun i=>Option.elim i (φ A/φ D) (fun j=>φ (MvPolynomial.X j))
 let ψ:Ext E →+* K:=eval₂Hom (φ.comp MvPolynomial.C) v
 have he:ψ.comp (inc E).toRingHom=φ:=by
  ext
  · simp[ψ,inc]
  · simp[ψ,inc,v,eval₂Hom_X']
 have hf (p:Poly E):ψ (inc E p)=φ p:=DFunLike.congr_fun he p
 refine⟨RingHom.ker ψ,RingHom.ker_isPrime _,?_,?_⟩
 · ext p
   change ψ (inc E p)=0↔φ p=0
   rw[hf]
 change ψ (eqn D A)=0
 have hd:φ D≠0:=hs
 have hw:ψ (W E)=φ A/φ D:=by simp[ψ,v,W,eval₂Hom_X']
 rw[eqn,map_sub,map_mul,hf,hf,hw,mul_div_cancel₀ _ hd,sub_self]
theorem hOp(D A:Poly E)(hd:D.totalDegree+1≤k)(ha:A.totalDegree≤k)
  (hf:f.totalDegree≤n):
  ∃g:Poly E,g.totalDegree≤n*k ∧
   inc E D^n*f-inc E g∈Ideal.span {eqn D A}:=by
 let I:=Ideal.span {eqn D A}
 let φ:=Ideal.Quotient.mk I
 have he:φ (inc E D)*φ (W E)=φ (inc E A):=by
  rw[←map_mul]
  exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton_self _)
 have ht:∃g:Poly E,g.totalDegree≤n*k ∧
   φ (inc E D)^n*φ f=φ (inc E g):=by
  refine hOk (fun m p=> ∃g:Poly E,g.totalDegree≤ m*k ∧
   φ (inc E D)^m*φ p=φ (inc E g)) ?_ ?_ ?_ hf
  · intro m c
    refine⟨D^m*C c,(totalDegree_mul ..).trans ?_,?_⟩
    · rw[totalDegree_C,add_zero]
      exact(totalDegree_pow ..).trans (Nat.mul_le_mul_left _ (by omega))
    · rw[map_mul (inc E),map_pow (inc E),show inc E (C c)=C c from (inc E).commutes _,
       map_mul φ,map_pow]
  · rintro m p q ⟨g,hg,hp⟩ ⟨g',hg',hq⟩
    exact⟨g+g',(totalDegree_add ..).trans (max_le hg hg'),
     by rw[map_add,mul_add,hp,hq,map_add,map_add]⟩
  · rintro m p i ⟨g,hg,hp⟩
    rw[Nat.succ_mul]
    cases i with
    | none=>
     refine⟨g*A,(totalDegree_mul ..).trans (Nat.add_le_add hg ha),?_⟩
     rw[pow_succ,map_mul,mul_mul_mul_comm,hp,he,map_mul,map_mul]
    | some i=>
     refine⟨g*(D*MvPolynomial.X i),(totalDegree_mul ..).trans
      (Nat.add_le_add hg ((totalDegree_mul ..).trans ?_)),?_⟩
     · rw[totalDegree_X];exact hd
     rw[pow_succ,map_mul,mul_mul_mul_comm,hp,map_mul (inc E),map_mul (inc E)]
     simp only[inc,rename_X,map_mul]
 obtain⟨g,hg,heq⟩:=ht
 refine⟨g,hg,Ideal.Quotient.eq.mp ?_⟩
 rw[map_mul,map_pow]
 exact heq
theorem hOK(he:eqn D A∈Q)(hd:eval x D≠0)
  (hx:x∈zeroLocus E (base Q)):dO1 D A x∈zeroLocus E Q:=by
 let y:=dO1 D A x
 have hi:Ideal.span {eqn D A}≤RingHom.ker (eval y):=by
  rw[Ideal.span_singleton_le_iff_mem,RingHom.mem_ker,eqn,map_sub,map_mul,dOZ,dOZ]
  change eval x D*eval y (MvPolynomial.X none)-eval x A=0
  rw[eval_X]
  change eval x D*(eval x A/eval x D)-eval x A=0
  rw[mul_div_cancel₀ _ hd,sub_self]
 intro p hp
 obtain⟨g,_,hg⟩:=hOp D A (k:=D.totalDegree+1+A.totalDegree)
  (by omega) (by omega) (le_refl p.totalDegree)
 have hh:g∈base Q:=by
  have h:=(Ideal.span_singleton_le_iff_mem _).mpr he hg
  have hh:=Q.sub_mem (Q.mul_mem_left (inc E D^p.totalDegree) hp) h
  rw[sub_sub_cancel] at hh
  exact hh
 have h₀:eval x g=0:=by rw[←aeval_eq_eval];exact hx g hh
 have h:=hi hg
 rw[RingHom.mem_ker,map_sub,map_mul,map_pow,dOZ,dOZ] at h
 rw[aeval_eq_eval]
 change eval x D^p.totalDegree*eval y p-eval x g=0 at h
 rw[h₀,sub_zero] at h
 exact(mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hd)
theorem dOX(hp:Q.IsPrime)(he:eqn D A∈Q)(hd:D∉base Q):
  dim (base Q)=dim Q:=by
 refine le_antisymm (natDegree_affineHilbertPolynomial_le_of_injective _ (inclusion_inj Q)) ?_
 let c:=D.totalDegree+1+A.totalDegree
 letI:=hp
 let δ:=Ideal.Quotient.mk Q (inc E D)
 have hδ:δ≠0:=fun h=>hd (show inc E D∈Q from Ideal.Quotient.eq_zero_iff_mem.mp h)
 have hh (n:ℕ):affineHilbertFunction Q n≤affineHilbertFunction (base Q) (n*c):=by
  let U:=quotientDegreeLE Q n
  let T:=quotientDegreeLE (base Q) (n*c)
  let μ:=LinearMap.mulLeft E (δ^n)
  have hi:Function.Injective μ:=fun _ _ h=>mul_left_cancel₀ (pow_ne_zero _ hδ) h
  have hs:U.map μ≤T.map (inclusion Q).toLinearMap:=by
   rintro _ ⟨z,hz,rfl⟩
   obtain⟨p,hp',rfl⟩:=mem_quotientDegreeLE.mp hz
   obtain⟨g,hg,h⟩:=hOp D A (k:=c) (by unfold c;omega) (by unfold c;omega) hp'
   refine⟨_,mk_mem_quotientDegreeLE hg,?_⟩
   change Ideal.Quotient.mk Q (inc E g)=δ^n*Ideal.Quotient.mk Q p
   unfold δ
   rw[←map_pow,←map_mul]
   exact(Ideal.Quotient.eq.mpr ((Ideal.span_singleton_le_iff_mem _).mpr he h)).symm
  change finrank E U≤finrank E T
  rw[(Submodule.equivMapOfInjective μ hi U).finrank_eq,
   (Submodule.equivMapOfInjective (inclusion Q).toLinearMap (inclusion_inj Q) T).finrank_eq]
  exact Submodule.finrank_mono hs
 let M:=(affineHilbertPolynomial (base Q)).comp (Polynomial.X*Polynomial.C (c:ℚ))
 have ht:Tendsto (fun n:ℕ=>n*c) atTop atTop:=by
  exact tendsto_atTop_mono (f:=fun n:ℕ=>n)
   (fun n=>Nat.le_mul_of_pos_right _ (by unfold c;omega)) tendsto_id
 have hb:∀ᶠ n:ℕ in atTop,(affineHilbertPolynomial Q).eval (n:ℚ)≤M.eval (n:ℚ):=by
  filter_upwards [eventually_eval_affineHilbertPolynomial Q,
   ht.eventually (eventually_eval_affineHilbertPolynomial (base Q))] with n hq hl
  unfold M
  rw[hq,Polynomial.eval_comp,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C,
   ←Nat.cast_mul,hl]
  exact_mod_cast hh n
 have hn:=(Polynomial.natDegree_le_of_eventually_eval_natCast_le
  (eventually_eval_affineHilbertPolynomial_nonneg Q) hb).1
 apply hn.trans
 unfold M
 rw[Polynomial.natDegree_comp]
 have hb':(Polynomial.X*Polynomial.C (c:ℚ)).natDegree≤1:=
  (Polynomial.natDegree_mul_le ..).trans (by simp)
 simpa[dim] using Nat.mul_le_mul_left (affineHilbertPolynomial (base Q)).natDegree hb'
section dHa
variable{σ:Type}{U:Ideal (MvPolynomial σ E)}{y:σ→E}
  {H G:MvPolynomial σ E}
theorem hOF(h:eval y H≠0)(n:ℕ):
  ∃F,1-H*F∈afE y (n+1):=by
 let c:=C (σ:=σ) (eval y H)⁻¹
 have h₁:1-H*c∈afE y 1:=by
  rw[afF,aeval_eq_eval,map_sub,map_one,map_mul,eval_C,mul_inv_cancel₀ h,sub_self]
 induction n with
 | zero=>exact⟨c,h₁⟩
 | succ n ih=>
  obtain⟨F,hF⟩:=ih
  refine⟨c+(1-H*c)*F,?_⟩
  rw[show 1-H*(c+(1-H*c)*F)=(1-H*F)*(1-H*c) by ring]
  rw[anC] at hF ⊢
  rw[pow_succ]
  exact Ideal.mul_mem_mul hF h₁
theorem dOS(hh:eval y H≠0)(hu:afE y (n+1)≤U)
  (hf:H*G∈U):G∈U:=by
 obtain⟨F,hF⟩:=hOF hh n
 rw[show G=F*(H*G)+G*(1-H*F) by ring]
 exact U.add_mem (U.mul_mem_left F hf) (U.mul_mem_left G (hu hF))
end dHa
def apF(F:Poly E):Embedding E J Y where
 afH:=aeval (fun i=>Option.elim i F MvPolynomial.X)
 anp:=some
 unit:=by intro i;rw[aeval_X];rfl
theorem hOT(F G:Poly E):(apF F).afH (inc E G)=G:=by
 have he:(apF F).afH.comp (inc E)=AlgHom.id E (Poly E):=by
  ext i
  simp[apF,inc]
 exact DFunLike.congr_fun he G
theorem hOe(hd:eval x D≠0)(A:Poly E)(n:ℕ):
  ∃F:Poly E,(apF F).image x=dO1 D A x∧D*F-A∈afE x (n+1):=by
 obtain⟨g,hg⟩:=hOF hd n
 have he:D*(g*A)-A∈afE x (n+1):=by
  rw[show D*(g*A)-A=(-A)*(1-D*g) by ring]
  exact Ideal.mul_mem_left _ _ hg
 refine⟨g*A,?_,he⟩
 have h₁:D*(g*A)-A∈afE x 1:=by
  rw[anC] at he
  have hl:=Ideal.pow_le_pow_right (I:=afE x 1) (show 1≤n+1 by omega)
  rw[pow_one] at hl
  exact hl he
 rw[afF,aeval_eq_eval,map_sub,map_mul,sub_eq_zero] at h₁
 funext i
 cases i with
 | some i=>exact(apF (g*A)).value x i
 | none=>
  change eval x ((apF (g*A)).afH (MvPolynomial.X none))=eval x A/eval x D
  rw[apF,aeval_X]
  exact(eq_div_iff hd).mpr ((mul_comm _ _).trans h₁)
theorem dO5(he:eqn D A∈Q)(hd:eval x D≠0)(n:ℕ):
  amX Q (dO1 D A x) n=amX (base Q) x n:=by
 obtain⟨g,hg,hg'⟩:=hOe hd A n
 let B:=apF g
 let U:=base Q⊔afE x (n+1)
 let y:=dO1 D A x
 let L:=Q⊔afE y (n+1)
 have hEq:B.afH (eqn D A)∈afE x (n+1):=by
  unfold B
  rw[eqn,map_sub,map_mul,hOT,hOT]
  change D*aeval (fun i:Y=>Option.elim i g MvPolynomial.X) (MvPolynomial.X none)-A∈_
  rw[aeval_X]
  exact hg'
 have hloc:L=B.pull U:=by
  refine le_antisymm (sup_le ?_ ?_) ?_
  · intro p hp
    obtain⟨q,_,h⟩:=hOp D A (k:=D.totalDegree+1+A.totalDegree)
     (by omega) (by omega) (le_refl p.totalDegree)
    have hq:q∈base Q:=by
     have hh:=Q.sub_mem (Q.mul_mem_left (inc E D^p.totalDegree) hp)
      ((Ideal.span_singleton_le_iff_mem _).mpr he h)
     rw[sub_sub_cancel] at hh
     exact hh
    have h':B.afH (inc E D^p.totalDegree*p-inc E q)∈U:=by
     have hle:Ideal.span {eqn D A}≤B.pull (afE x (n+1)):=
      (Ideal.span_singleton_le_iff_mem _).mpr hEq
     exact Ideal.mem_sup_right (hle h)
    have hac (f:Poly E):B.afH (inc E f)=f:=hOT g f
    rw[map_sub,map_mul,map_pow,hac,hac] at h'
    have h'':=U.add_mem h' (show q∈U from Ideal.mem_sup_left hq)
    rw[sub_add_cancel] at h''
    exact dOS (H:=D^p.totalDegree) (by rw[map_pow];exact pow_ne_zero _ hd)
     (show afE x (n+1)≤U from le_sup_right) h''
  · change afE y (n+1)≤B.pull U
    rw[show y=B.image x from hg.symm]
    exact(B.anD x _).trans (Ideal.comap_mono le_sup_right)
  intro p hp
  have hi:∀t∈U,inc E t∈L:=by
   intro t ht
   obtain⟨a,ha,b,hb,rfl⟩:=Submodule.mem_sup.mp ht
   rw[map_add]
   exact L.add_mem (Ideal.mem_sup_left ha)
    (Ideal.mem_sup_right (dO0 (y:=y) hb))
  have hw:inc E g-W E∈L:=by
   have hm:=hi _ (Ideal.mem_sup_right hg')
   rw[map_sub,map_mul] at hm
   refine dOS (y:=y) (H:=inc E D) (by rw[dOZ];exact hd)
    (show afE y (n+1)≤L from le_sup_right) ?_
   rw[mul_sub]
   have h₀:=L.sub_mem hm (show eqn D A∈L from Ideal.mem_sup_left he)
   rw[eqn,sub_sub_sub_cancel_right] at h₀
   exact h₀
  have hc:inc E (B.afH p)-p∈L:=by
   let π:=Ideal.Quotient.mkₐ E L
   have hh:π.comp ((inc E).comp B.afH)=π:=by
    ext i
    cases i with
    | some i=>
     rw[AlgHom.comp_apply,AlgHom.comp_apply,show B.afH (MvPolynomial.X (some i)) =
      MvPolynomial.X i from B.unit i]
     simp[inc]
    | none=>
     rw[AlgHom.comp_apply,AlgHom.comp_apply]
     change Ideal.Quotient.mk L (inc E (aeval
      (fun i:Y=>Option.elim i g MvPolynomial.X) (MvPolynomial.X none))) =
      Ideal.Quotient.mk L (W E)
     rw[aeval_X]
     exact Ideal.Quotient.eq.mpr hw
   exact Ideal.Quotient.eq.mp (DFunLike.congr_fun hh p)
  have ht:=L.sub_mem (hi (B.afH p) hp) hc
  rw[sub_sub_cancel] at ht
  exact ht
 rw[←B.amY (base Q) x n]
 unfold amX
 rw[B.anh]
 exact congrArg (fun I:Ideal (Ext E)=>finrank E (Ext E ⧸ I)) hloc
end aaa.boo
end
/-! Filtered rank on the derivative graph. A layer with W exponent k
has the forced factor S^(2*k-m) when k is above m/2. Multiples of D in
this layer reduce to the preceding layer by D W = A. -/
noncomputable section
namespace aaa.boo
open MvPolynomial Finset Filter Module abk.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Y" => Option J
local notation "Poly" => MvPolynomial J
local notation "Ext" => MvPolynomial Y
section Subspace
variable{E U:Type} [Field E][CommRing U][Algebra E U]
def times(x:U)(V:Submodule E U):=V.map (LinearMap.mul E U x)
instance hO4 {x:U} {V:Submodule E U} [FiniteDimensional E V]:
  FiniteDimensional E (times x V):=by unfold times;infer_instance
theorem dP0[IsDomain U]{x:U}(hx:x≠0)(V:Submodule E U):
  finrank E (times x V)=finrank E V:=
 (Submodule.equivMapOfInjective (LinearMap.mul E U x)
  (fun _ _ h=>mul_left_cancel₀ hx h) V).finrank_eq.symm
theorem dPK[IsDomain U]{D x:U}(hD:D≠0)
  {V M P:Submodule E U} [FiniteDimensional E V][FiniteDimensional E M]
  (h₁:∀z∈P,D*z∈V)(h₂:∀z∈P,x*(D*z)∈M):
  finrank E (M⊔times x V:Submodule E U)+finrank E P≤finrank E M+finrank E V:=by
 by_cases hx:x=0
 · have h:times x V= ⊥ := by simp[times,hx]
   rw[h,sup_bot_eq]
   have h':times D P≤V:=by rintro _ ⟨z,hz,rfl⟩;exact h₁ z hz
   exact Nat.add_le_add_left ((dP0 hD P).ge.trans (Submodule.finrank_mono h')) _
 have hi:times (x*D) P≤M⊓times x V:=by
  rintro _ ⟨z,hz,rfl⟩
  change x*D*z∈M⊓times x V
  rw[mul_assoc]
  exact⟨h₂ z hz,D*z,h₁ z hz,rfl⟩
 have he:=Submodule.finrank_sup_add_finrank_inf_eq M (times x V)
 have hr:=Submodule.finrank_mono hi
 rw[dP0 (mul_ne_zero hx hD)] at hr
 rw[dP0 hx V] at he
 omega
end Subspace
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {R:boj E}{D A S F:Poly E}{Q:Ideal (Ext E)}{x y:Ext E ⧸ Q}
 {s v a w l m n i j k z r t:ℕ}{B:Box J}
abbrev up(Q:Ideal (Ext E)) (F:Poly E):=Ideal.Quotient.mk Q (inc E F)
abbrev pole(Q:Ideal (Ext E)):=Ideal.Quotient.mk Q (W E)
def level(B:Box J)(l:ℕ)(Q:Ideal (Ext E))(n:ℕ):=
 (B.view (base Q) (B.a*n/(500*l)) (B.b*n/(500*l))).map (inclusion Q).toLinearMap
def H(B:Box J)(l:ℕ)(Q:Ideal (Ext E))(n:ℕ):=finrank E (level B l Q n)
instance hOI:FiniteDimensional E (level B l Q n):=by unfold level;infer_instance
theorem hOJ:x∈level B l Q n↔
  ∃f∈B.frame E (B.a*n/(500*l)) (B.b*n/(500*l)),up Q f=x:=by
 constructor
 · rintro ⟨u,hu,rfl⟩
   obtain⟨f,hf,rfl⟩:=B.az0.mp hu
   exact⟨f,hf,rfl⟩
 · rintro ⟨f,hf,rfl⟩
   exact⟨_,B.az0.mpr ⟨f,hf,rfl⟩,rfl⟩
theorem hOa:H B l Q n =
  B.size (base Q) (B.a*n/(500*l)) (B.b*n/(500*l)):=
 (Submodule.equivMapOfInjective (inclusion Q).toLinearMap (inclusion_inj Q) _).finrank_eq.symm
theorem dQx(hl:0<l)(B:Box J)(Q:Ideal (Ext E))(n:ℕ):
  H B l Q (n*(500*l))=affineHilbertFunction ((B.aeX E).pull (base Q)) n:=by
 rw[hOa,←mul_assoc B.a n,←mul_assoc B.b n,Nat.mul_div_cancel _ (by omega:0<500*l),
  Nat.mul_div_cancel _ (by omega:0<500*l),B.aAf]
theorem dPV(hm:n≤ m):level B l Q n≤level B l Q m:=
 Submodule.map_mono (B.ah8
  (Nat.div_le_div_right (Nat.mul_le_mul_left _ hm))
  (Nat.div_le_div_right (Nat.mul_le_mul_left _ hm)))
theorem dPD(B:Box J)(l:ℕ)(Q:Ideal (Ext E)):Monotone (H B l Q):=
 fun _ _ h=>Submodule.finrank_mono (dPV h)
theorem dPW(hl:0<l)(hx:x∈level B l Q i)(hy:y∈level B l Q j):
  x*y∈level B l Q (i+j):=by
 obtain⟨p,hp,rfl⟩:=hOJ.mp hx
 obtain⟨q,hq,rfl⟩:=hOJ.mp hy
 have hb (b:ℕ):b*i/(500*l)+b*j/(500*l)≤b*(i+j)/(500*l):=by
  rw[Nat.le_div_iff_mul_le (by omega:0<500*l),add_mul,mul_add]
  exact Nat.add_le_add (Nat.div_mul_le_self ..) (Nat.div_mul_le_self ..)
 exact hOJ.mpr ⟨_,B.azR (hb _) (hb _) (B.azS hp hq),
  by simp only[up,map_mul]⟩
theorem level_one(B:Box J)(l:ℕ)(Q:Ideal (Ext E))(n:ℕ):
  (1:Ext E ⧸ Q)∈level B l Q n:=
 hOJ.mpr ⟨_,B.az2 E _ _,by simp[up]⟩
theorem dOv(hl:0<l)(hx:x∈level B l Q i)(n:ℕ):
  x^n∈level B l Q (n*i):=by
 induction n with
 | zero=>rw[pow_zero];exact level_one ..
 | succ n ih=>rw[pow_succ,Nat.succ_mul];exact dPW hl ih hx
theorem dOC(hs:af0 B l s v)(ho:abo (fun _=>1) a F)
  (ht:abo Fin.val w F)(ha:500*a≤n*s)(hw:500*w≤n*v):
  up Q F∈level B l Q n:=by
 have hl:0<500*l:=by have:=hs.pos;omega
 refine hOJ.mpr ⟨F,B.azZ.mpr ⟨?_,?_⟩,rfl⟩
 · rw[hs.first]
   apply ho.mono
   rw[Nat.le_div_iff_mul_le hl]
   calc
    _=l*(500*a):=by ring
    _≤l*(n*s):=Nat.mul_le_mul_left _ ha
    _=l*s*n:=by ring
    _≤_:=Nat.mul_le_mul_right _ hs.horizontal
 · rw[hs.second]
   apply ht.mono
   rw[Nat.le_div_iff_mul_le hl]
   calc
    _=l*(500*w):=by ring
    _≤l*(n*v):=Nat.mul_le_mul_left _ hw
    _=l*v*n:=by ring
    _≤_:=Nat.mul_le_mul_right _ hs.vertical
/-- D and A can use the wider allowance 280. S always fits in 253. -/
structure Room(B:Box J) (l:ℕ) (Q:Ideal (Ext E)) (D A S:Poly E):Prop where
 pos:0<l
 nonzero:up Q D≠0
 graph:pole Q*up Q D=up Q A
 den:up Q D∈level B l Q 280
 num:up Q A∈level B l Q 280
 dOt:up Q S∈level B l Q 253
theorem agE(hs:af0 B l s v)(hs':76≤ s)(hv:v=62∨v=76∨v=84∨84≤v)
  (hz:Data R (s/2) ((v+1)/2))(hd:sep R∉base Q)(he:eqn (sep R) (num d R)∈Q):
  Room B l Q (sep R) (num d R) (last R):=by
 refine⟨hs.pos,fun h=>hd (show inc E (sep R)∈Q from Ideal.Quotient.eq_zero_iff_mem.mp h),?_,?_,?_,?_⟩
 · rw[mul_comm]
   exact(show up Q (sep R)*pole Q=up Q (num d R) by
    unfold up pole
    rw[←map_mul]
    exact Ideal.Quotient.eq.mpr he)
 · exact dOC hs hz.bou.1 hz.bou.2 (by omega) (by omega)
 · exact dOC hs (hz.boI d).1 (hz.boI d).2 (by omega) (by omega)
 · exact dOC hs hz.hOH.1 hz.hOH.2 (by omega) (by omega)
/-- Exponent of S that is present after combining W and V powers. -/
def asW(m k:ℕ):=2*k-m
def width(m k:ℕ):=253*(m-asW m k)
def factor(Q:Ideal (Ext E))(S:Poly E)(m k:ℕ):=pole Q^k*up Q S^asW m k
def axa(B:Box J)(l:ℕ)(Q:Ideal (Ext E))(S:Poly E)(m z k:ℕ):=
 times (factor Q S m k) (level B l Q (width m k+z))
def rows(B:Box J)(l:ℕ)(Q:Ideal (Ext E))(S:Poly E)(m z:ℕ):
  ℕ→ Submodule E (Ext E ⧸ Q)
 | 0=>axa B l Q S m z 0
 | k+1=>rows B l Q S m z k⊔axa B l Q S m z (k+1)
instance aKL:FiniteDimensional E (axa B l Q S m z k):=by unfold axa;infer_instance
instance hOS:FiniteDimensional E (rows B l Q S m z k):=by
 induction k with
 | zero=>rw[rows];infer_instance
 | succ k ih=>rw[rows];infer_instance
theorem hOE(h:i≤k):axa B l Q S m z i≤rows B l Q S m z k:=by
 induction k with
 | zero=>rw[show i=0 by omega,rows]
 | succ k ih=>
  rw[rows]
  rcases eq_or_lt_of_le h with he|he
  · rw[he];exact le_sup_right
  exact(ih (by omega)).trans le_sup_left
/-- Products of chart slots, before collecting equal powers of W. -/
inductive Cover(B:Box J) (l:ℕ) (Q:Ideal (Ext E)) (S:Poly E) (m:ℕ):
  (Ext E ⧸ Q)→ Prop
 | single (r j:ℕ) (x:Ext E ⧸ Q) (hr:2*r+j≤ m)
   (hx:x∈level B l Q (253*(m-j))):
   Cover B l Q S m (pole Q^r*(up Q S*pole Q)^j*x)
 | add {x y:Ext E ⧸ Q} (hx:Cover B l Q S m x) (hy:Cover B l Q S m y):
   Cover B l Q S m (x+y)
namespace Cover
theorem mul_single(hl:0<l)(hx:Cover B l Q S m x)(hr:2*r+j≤n)
  (hy:y∈level B l Q (253*(n-j))):
  Cover B l Q S (m+n) (x*(pole Q^r*(up Q S*pole Q)^j*y)):=by
 induction hx with
 | single p q u hp hu=>
  have hz:=single (S:=S) (m:=m+n) (p+r) (q+j) (u*y)
   (by omega) (dPV (by omega) (dPW hl hu hy))
  rw[pow_add,pow_add] at hz
  convert hz using 1
  ring
 | add _ _ ih iq=>rw[add_mul];exact ih.add iq
theorem mul(hl:0<l)(hx:Cover B l Q S m x)(hy:Cover B l Q S n y):
  Cover B l Q S (m+n) (x*y):=by
 induction hy with
 | single r j u hr hu=>exact mul_single hl hx hr hu
 | add _ _ ih iq=>rw[mul_add];exact ih.add iq
theorem collect(hl:0<l)(hS:up Q S∈level B l Q 253)(hx:Cover B l Q S m x)(z:ℕ):
  x∈rows B l Q S m z m:=by
 induction hx with
 | single r j u hr hu=>
  let k:=r+j
  have hk:k≤ m:=by unfold k;omega
  have hj:asW m k≤j:=by unfold asW k;omega
  let p:=j-asW m k
  have hj':asW m k+p=j:=by unfold p;omega
  have hv:=dPW hl (dOv hl (show up Q S∈level B l Q 253 from by
   exact hS) p) hu
  have hw:p*253+253*(m-j)≤width m k+z:=by unfold width;omega
  apply hOE hk
  refine⟨_,dPV hw hv,?_⟩
  change factor Q S m k*_=_
  rw[factor,show k=r+j from rfl,pow_add,mul_pow]
  have he:up Q S^asW m k*up Q S^p=up Q S^j:=by rw[←pow_add,hj']
  rw[←he]
  ring
 | add _ _ ih iq=>exact Submodule.add_mem _ ih iq
theorem anp(hl:0<l)(i:hOd B l):
  Cover B l Q (last R) (500*l) (Ideal.Quotient.mk Q ((aeX B hl R).afH (MvPolynomial.X i))):=by
 have he:(aeX B hl R).afH (MvPolynomial.X i)=afH B l R i:=aeval_X ..
 rw[he]
 cases i with
 | inr j=>
  have h:=single (S:=last R) (m:=500*l) 0 j.val 1 (by omega)
   (level_one B l Q (253*(500*l-j.val)))
  simpa[afH,V,up,pole] using h
 | inl z=>
  obtain⟨p,i⟩:=z
  have hm:monomial p.val 1∈B.frame E (B.a*253) (B.b*253):=by
   rw[Box.frame,mem_restrictSupport_iff]
   rw[support_monomial,ite_eq_right one_ne_zero,Finset.coe_singleton,Set.singleton_subset_iff]
   exact p.property
  have hz:up Q (monomial p.val 1)∈level B l Q (253*(500*l-0)):=by
   apply hOJ.mpr
   rw[Nat.sub_zero,←mul_assoc B.a 253,←mul_assoc B.b 253,Nat.mul_div_cancel _ (by omega:0<500*l),
    Nat.mul_div_cancel _ (by omega:0<500*l)]
   exact⟨_,hm,rfl⟩
  have h:=single (S:=last R) (m:=500*l) i.val 0 _ (by omega) hz
  simpa[afH,up,pole,mul_comm] using h
theorem polynomial(hl:0<l){p:MvPolynomial (hOd B l) E}(hp:p.totalDegree≤n):
  Cover B l Q (last R) (n*(500*l)) (Ideal.Quotient.mk Q ((aeX B hl R).afH p)):=by
 refine hOk (fun k f=>
  Cover B l Q (last R) (k*(500*l)) (Ideal.Quotient.mk Q ((aeX B hl R).afH f))) ?_ ?_ ?_ hp
 · intro k c
   have hh:up Q (C c)∈level B l Q (253*(k*(500*l)-0)):=by
    exact hOJ.mpr ⟨_,B.azZ.mpr ⟨(abo.const c).mono (Nat.zero_le _),
     (abo.const c).mono (Nat.zero_le _)⟩,rfl⟩
   have h:=single (S:=last R) (m:=k*(500*l)) 0 0 _ (by omega) hh
   rw[show(aeX B hl R).afH (C c)=C c from (aeX B hl R).afH.commutes c]
   simpa[up,inc] using h
 · intro k p q hp hq
   rw[map_add,map_add]
   exact hp.add hq
 · intro k p i hp
   rw[map_mul,map_mul,Nat.succ_mul]
   exact mul hl hp (anp hl i)
end Cover
def dPI(hl:0<l)(R:boj E)(Q:Ideal (Ext E))(n:ℕ):=
 (quotientDegreeLE ((aeX B hl R).pull Q) n).map ((aeX B hl R).factor Q).toLinearMap
instance hOu {hl:0<l}:
  FiniteDimensional E (dPI (B:=B) hl R Q n):=by unfold dPI;infer_instance
def dPG(B:Box J)(hl:0<l)(R:boj E)(Q:Ideal (Ext E))(n:ℕ):=
 affineHilbertFunction ((aeX B hl R).pull Q) n
theorem dPH(hl:0<l)(R:boj E)(Q:Ideal (Ext E))(n:ℕ):
  dPG B hl R Q n=finrank E (dPI (B:=B) hl R Q n):=
 (Submodule.equivMapOfInjective ((aeX B hl R).factor Q).toLinearMap
  ((aeX B hl R).amF Q).1 _).finrank_eq
theorem hOn(hl:0<l)(B:Box J)(R:boj E)(Q:Ideal (Ext E))(n:ℕ):
  affineHilbertFunction ((B.aeX E).pull (base Q)) (253*n)≤dPG B hl R Q n:=by
 rw[←B.aAf,dPH]
 have hle:(B.view (base Q) (B.a*(253*n)) (B.b*(253*n))).map
   (inclusion Q).toLinearMap≤dPI (B:=B) hl R Q n:=by
  rintro _ ⟨x,hx,rfl⟩
  obtain⟨p,hp,rfl⟩:=B.az0.mp hx
  obtain⟨hp₁,hp₂⟩:=B.azZ.mp hp
  obtain⟨g,hg,he⟩:=ady B (R:=R) hl hp₁ hp₂ (r:=0) (by omega)
  rw[pow_zero,mul_one] at he
  refine⟨_,mk_mem_quotientDegreeLE hg,?_⟩
  change Ideal.Quotient.mk Q ((aeX B hl R).afH g)=Ideal.Quotient.mk Q (inc E p)
  rw[he]
 exact(Submodule.equivMapOfInjective (inclusion Q).toLinearMap (inclusion_inj Q) _).finrank_eq.trans_le
  (Submodule.finrank_mono hle)
end aaa.boo
end
/-! A common shift of all layers makes the lost ranks telescope before
we round to the original chart. This removes the need to control any
quasipolynomial of the fractional degree. -/
noncomputable section
namespace aaa.boo
open MvPolynomial Finset Filter Module abk.Geometry
open scoped Classical
section Estimates
open Polynomial
variable{P:Polynomial ℚ}
theorem dON(h:P.natDegree≤2)(x:ℚ):
  P.eval x=P.coeff 2*x^2+P.coeff 1*x+P.coeff 0:=by
 rw[Polynomial.eval_eq_sum_range' (show P.natDegree<3 by omega)]
 simp[sum_range_succ]
 ring
theorem hOl(h:P.natDegree≤1)(x:ℚ):
  P.eval x=P.coeff 1*x+P.coeff 0:=by
 rw[Polynomial.eval_eq_sum_range' (show P.natDegree<2 by omega)]
 simp[sum_range_succ]
 ring
theorem dOM(h:P.natDegree≤2){a b c:ℚ}
  (he:∀ᶠ n:ℕ in atTop,P.eval (n:ℚ)≤a*(n:ℚ)^2+b*n+c):
  P.coeff 2≤a:=by
 let M:=Polynomial.monomial 2 a+Polynomial.monomial 1 b+Polynomial.C c
 have hm:M.natDegree≤2:=by
  refine(Polynomial.natDegree_add_le ..).trans (max_le ?_ (by simp))
  exact(Polynomial.natDegree_add_le ..).trans
   (max_le (Polynomial.natDegree_monomial_le _) ((Polynomial.natDegree_monomial_le _).trans Dp))
 have hh:∀ᶠ n:ℕ in atTop,P.eval (n:ℚ)≤M.eval (n:ℚ):=by
  simpa only[M,Polynomial.eval_add,Polynomial.eval_monomial,Polynomial.eval_C,pow_one] using he
 have ht:=Polynomial.coeff_le_of_natDegree_le_of_eventually_eval_natCast_le h hm hh
 simpa[M,Polynomial.coeff_monomial] using ht
theorem hOi(h:P.natDegree≤1){a b:ℚ}
  (he:∀ᶠ n:ℕ in atTop,a*(n:ℚ)+b≤P.eval (n:ℚ)):
  a≤P.coeff 1:=by
 let M:=Polynomial.monomial 1 a+Polynomial.C b
 have hm:M.natDegree≤1:=
  (Polynomial.natDegree_add_le ..).trans (max_le (Polynomial.natDegree_monomial_le _) (by simp))
 have hh:∀ᶠ n:ℕ in atTop,M.eval (n:ℚ)≤P.eval (n:ℚ):=by
  simpa only[M,Polynomial.eval_add,Polynomial.eval_monomial,Polynomial.eval_C,pow_one] using he
 have ht:=Polynomial.coeff_le_of_natDegree_le_of_eventually_eval_natCast_le hm h hh
 simpa[M,Polynomial.coeff_monomial] using ht
theorem hOP(n:ℕ):
  (∑i∈range n,((n:ℚ)-i-1))=n*(n-1:ℚ)/2:=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[sum_range_succ,Nat.cast_succ]
  have hh: ∑i∈range n,((n:ℚ)+1-i-1) =
    ∑i∈range n,(((n:ℚ)-i-1)+1):=by
   exact sum_congr rfl fun i _=>by ring
  rw[hh,sum_add_distrib,ih,sum_const,card_range,nsmul_eq_mul]
  ring
theorem area(n:ℕ):
  (∑i∈range (n+n),(width (n+n) (i+1):ℚ))≤253*3*((n+n:ℕ):ℚ)^2/4:=by
 rw[sum_range_add]
 have hf:(∑i∈range n,(width (n+n) (i+1):ℚ))=n*(253*(n+n:ℚ)):=by
  have hh (i:ℕ) (hi:i∈range n):width (n+n) (i+1)=253*(n+n):=by
   have:=mem_range.mp hi
   unfold width asW
   omega
  rw[sum_congr rfl (fun i hi=>Nat.cast_inj (R:=ℚ) |>.mpr (hh i hi)),sum_const,card_range,nsmul_eq_mul]
  push_cast
  rfl
 have ht:(∑i∈range n,(width (n+n) (n+i+1):ℚ)) =
   506*(∑i∈range n,((n:ℚ)-i-1)):=by
  rw[mul_sum]
  refine sum_congr rfl ?_
  intro i hi
  have he:=mem_range.mp hi
  have hh:width (n+n) (n+i+1)=506*(n-(i+1)):=by unfold width asW;omega
  rw[hh,Nat.cast_mul,Nat.cast_sub (by omega)]
  push_cast
  ring
 rw[hf,ht,hOP]
 push_cast
 linarith [Nat.cast_nonneg (α:=ℚ) n]
/-- Bound the error of one long difference. Only finitely many initial
values can be off the Hilbert polynomial. -/
theorem difference(K:ℕ){f:ℕ→ℕ}(hm:Monotone f)(hp:P.natDegree≤2)
  (he:∀ᶠ n:ℕ in atTop,P.eval (n:ℚ)=(f n:ℚ)):
  ∃d:ℚ, ∀n:ℕ,(f (n+K):ℚ)≤(f n:ℚ)+2*P.coeff 2*(K:ℚ)*n+d:=by
 obtain⟨k,hk⟩:=eventually_atTop.1 he
 let D:=fun n:ℕ=>(f (n+K):ℚ)-f n-2*P.coeff 2*(K:ℚ)*n
 let u:=P.coeff 2*(K:ℚ)^2+P.coeff 1*(K:ℚ)
 refine⟨max u (∑i∈range k, |D i|),fun n=> ?_⟩
 by_cases h:n<k
 · have hh: |D n| ≤ ∑i∈range k, |D i| :=
    single_le_sum (f:=fun i=> |D i|) (fun _ _=>abs_nonneg _) (mem_range.mpr h)
   have hx:=(le_abs_self (D n)).trans (hh.trans (le_max_right u _))
   unfold D at hx ⊢
   linarith only[hx]
 have h₁:=hk n (by omega)
 have h₂:=hk (n+K) (by omega)
 rw[←h₁,←h₂,dON hp,dON hp]
 push_cast
 have hh:=le_max_left u (∑i∈range k, |D i|)
 unfold u at hh ⊢
 linarith only[hh]
end Estimates
end aaa.boo
end
end UnitQuinticLocal
end
section
/- Pole geometry adapted from espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P16Arc015 and P17SurfaceSquareGroup.
Reparameterized for the 71.18 degree and rate bounds. -/
section UnitQuinticRoom
noncomputable section
namespace aaa.boo
open MvPolynomial Finset Filter Module abk.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Y" => Option J
local notation "Poly" => MvPolynomial J
local notation "Ext" => MvPolynomial Y
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {R:boj E}{D A S F:Poly E}{Q:Ideal (Ext E)}{x y:Ext E ⧸ Q}
 {s v a w l m n i j k z r t c q:ℕ}{B:Box J}
/-- The extra equation only has to bound the cost of decreasing the
power of the pole. A coefficient can vanish on the entire surface. -/
def Relation(B:Box J)(l:ℕ)(Q:Ideal (Ext E))(c:ℕ):Prop:=
 ∃q:ℕ,0<q∧q≤8∧ ∃x∈level B l Q c,x≠0 ∧
  ∃f:ℕ→(Ext E ⧸ Q),(∀i<q,f i∈level B l Q c) ∧
   pole Q^q*x= ∑i∈range q,pole Q^i*f i
theorem rqS(hx:x∈level B l Q c)(hy:y∈level B l Q c)
  (hx':x≠0)(he:pole Q*x=y):Relation B l Q c:=by
 refine⟨1,by decide,by decide,x,hx,hx',fun _=>y,fun _ _=>hy,?_⟩
 simp[he]
theorem Room.basic(h:Room B l Q D A S):Relation B l Q 280:=
 rqS h.den h.num h.nonzero h.graph
theorem Room.step(h:Room B l Q D A S)(hk:k+1≤ m)(hi:i≤k)
  (hx:x∈level B l Q (width m (k+1)+z))(hy:y∈level B l Q c):
  pole Q^i*y*(up Q S^asW m (k+1)*x)∈rows B l Q S m (c+z) k:=by
 let j:=asW m (k+1)-asW m i
 have hsum:asW m i+j=asW m (k+1):=by unfold j asW;omega
 have hn:j*253+(c+(width m (k+1)+z))≤width m i+(c+z):=by
  unfold width j asW
  omega
 have hm:=dPW h.pos (dOv h.pos h.dOt j) (dPW h.pos hy hx)
 apply hOE hi
 refine⟨_,dPV hn hm,?_⟩
 change factor Q S m i*_=_
 rw[factor,←hsum,pow_add]
 ring
theorem Room.reduction(h:Room B l Q D A S)(hk:k+1≤ m)(h₀:8≤k+1)
  (hx:x∈level B l Q (width m (k+1)+z))(hq:0<q)(hq':q≤8)
  {f:ℕ→Ext E ⧸ Q}(hf:∀i<q,f i∈level B l Q c)
  (he:pole Q^q*y= ∑i∈range q,pole Q^i*f i):
  factor Q S m (k+1)*(y*x)∈rows B l Q S m (c+z) k:=by
 have hr:factor Q S m (k+1)*(y*x) =
   pole Q^(k+1-q)*(pole Q^q*y)*(up Q S^asW m (k+1)*x):=by
  rw[←mul_assoc (pole Q^(k+1-q)),←pow_add,Nat.sub_add_cancel (by omega:q≤k+1),factor]
  ring
 rw[hr,he,mul_sum,sum_mul]
 refine Submodule.sum_mem _ fun i hi=> ?_
 rw[←mul_assoc (pole Q^(k+1-q)),←pow_add]
 rw[mem_range] at hi
 exact h.step hk (by omega) hx (hf i hi)
theorem Room.clear(h:Room B l Q D A S)(hk:k≤7)(hm:k≤ m)
  (hx:x∈rows B l Q S m z k):
  up Q D^8*x∈level B l Q (253*m+2240+z):=by
 have clear (i:ℕ) (hi:i≤8) (hi':i≤ m) (y) (hy:y∈axa B l Q S m z i):
   up Q D^8*y∈level B l Q (253*m+2240+z):=by
  obtain⟨v,hv,rfl⟩:=hy
  change up Q D^8*(factor Q S m i*v)∈_
  have ht:=dPW h.pos (dOv h.pos h.den (8-i)) <|
   dPW h.pos (dOv h.pos h.num i) <|
    dPW h.pos (dOv h.pos h.dOt (asW m i)) hv
  have hu:up Q D^8*(factor Q S m i*v) =
    up Q D^(8-i)*(up Q A^i*(up Q S^(asW m i)*v)):=by
   conv_lhs=>lhs;rw[show 8=8-i+i by omega,pow_add]
   rw[←h.graph,mul_pow,factor]
   ring
  rw[hu]
  exact dPV (by unfold width asW;omega) ht
 induction k generalizing x with
 | zero=>
  rw[rows] at hx
  exact clear 0 (by decide) hm x hx
 | succ k ih=>
  rw[rows] at hx
  obtain⟨u,hu,v,hv,rfl⟩:=Submodule.mem_sup.mp hx
  rw[mul_add]
  exact Submodule.add_mem _ (ih (by omega) (by omega) hu) (clear _ (by omega) hm _ hv)
theorem Room.bound[Q.IsPrime](h:Room B l Q D A S)(hr:Relation B l Q c)
  (hk:k≤ m)(z:ℕ):
  finrank E (rows B l Q S m (c+z) k) +
    ∑i∈range k,H B l Q (width m (i+1)+z) ≤
   H B l Q (253*m+2240+(c+z)) + ∑i∈range k,H B l Q (width m (i+1)+(c+z)):=by
 induction k using Nat.strong_induction_on with
 | ind k ih=>
  by_cases h₀:k≤7
  · have hle:times (up Q D^8) (rows B l Q S m (c+z) k) ≤
      level B l Q (253*m+2240+(c+z)):=by
     rintro _ ⟨x,hx,rfl⟩
     exact h.clear h₀ hk hx
    have hh:=Submodule.finrank_mono hle
    rw[dP0 (pow_ne_zero 8 h.nonzero)] at hh
    exact Nat.add_le_add hh (sum_le_sum fun i _=>dPD B l Q (by omega))
  obtain _|k:=k
  · omega
  obtain⟨q,hq,hq',x,hx,hx',f,hf,he⟩:=hr
  have step:=dPK (M:=rows B l Q S m (c+z) k)
   (V:=level B l Q (width m (k+1)+(c+z)))
   (P:=level B l Q (width m (k+1)+z)) hx'
   (fun _ hy=>dPV (by omega) (dPW h.pos hx hy))
   (fun _ hy=>h.reduction hk (by omega) hy hq hq' hf he)
  have hb:=ih k (by omega) (by omega)
  rw[rows,sum_range_succ,sum_range_succ]
  simp only[axa,H] at *
  omega
theorem Room.raw[Q.IsPrime](h:Room B l Q D A (last R))(hr:Relation B l Q c)(n z:ℕ):
  dPG B h.pos R Q n + ∑i∈range (n*(500*l)),H B l Q (width (n*(500*l)) (i+1)+c*z) ≤
   H B l Q (253*(n*(500*l))+2240+c*(z+1)) +
   ∑i∈range (n*(500*l)),H B l Q (width (n*(500*l)) (i+1)+c*(z+1)):=by
 have hle:dPI (B:=B) h.pos R Q n ≤
   rows B l Q (last R) (n*(500*l)) (c+c*z) (n*(500*l)):=by
  rintro _ ⟨u,hu,rfl⟩
  obtain⟨p,hp,rfl⟩:=mem_quotientDegreeLE.mp hu
  exact Cover.collect h.pos h.dOt (Cover.polynomial h.pos hp) _
 rw[dPH,show c*(z+1)=c+c*z by ring]
 exact(Nat.add_le_add_right (Submodule.finrank_mono hle) _).trans (h.bound hr le_rfl _)
theorem Room.telescope[Q.IsPrime](h:Room B l Q D A (last R))
  (hr:Relation B l Q c)(n z:ℕ):
  z*dPG B h.pos R Q n + ∑i∈range (n*(500*l)),H B l Q (width (n*(500*l)) (i+1)) ≤
   z*H B l Q (253*(n*(500*l))+2240+c*z) +
   ∑i∈range (n*(500*l)),H B l Q (width (n*(500*l)) (i+1)+c*z):=by
 induction z with
 | zero=>simp
 | succ z ih=>
  have hm:=Nat.mul_le_mul_left z (dPD B l Q
   (show 253*(n*(500*l))+2240+c*z≤253*(n*(500*l))+2240+c*(z+1) by rw[Nat.mul_succ];omega))
  have hs:=h.raw hr n z
  rw[Nat.succ_mul z,Nat.succ_mul z]
  omega
end aaa.boo
end
end UnitQuinticRoom
end
section
/- Pole geometry adapted from espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P16Arc015 and P17SurfaceSquareGroup.
Reparameterized for the 71.18 degree and rate bounds. -/
section UnitQuinticVolume
noncomputable section
namespace aaa.boo
open MvPolynomial Finset Filter Module abk.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Y" => Option J
local notation "Poly" => MvPolynomial J
local notation "Ext" => MvPolynomial Y
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {R:boj E}{D A S F:Poly E}{Q:Ideal (Ext E)}{x y:Ext E ⧸ Q}
 {s v a w l m n i j k z r t c q:ℕ}{B:Box J}
theorem dQy(r:ℕ)(hl:0<l)(hd:dim (base Q)=2)(B:Box J):
  ∃d:ℚ, ∀t:ℕ,(H B l Q (t+r*(100*(500*l))):ℚ) ≤
   H B l Q t+(2*coeff (B.aeX E) (base Q) 2*(100*(r:ℚ)+1)/(500*l:ℚ))*t+d:=by
 let P:=(B.aeX E).pull (base Q)
 have hm:Monotone (affineHilbertFunction P):=by
  intro i j h
  unfold P
  rw[←dQx hl,←dQx hl]
  exact dPD B l Q (Nat.mul_le_mul_right _ h)
 have hp:dim P=2:=((B.aeX E).dimension (base Q)).trans hd
 obtain⟨d,h⟩:=difference (100*r+1) hm hp.le (eventually_eval_affineHilbertPolynomial P)
 refine⟨d,fun t=> ?_⟩
 let n:=t/(500*l)
 have h₁:n*(500*l)≤t:=Nat.div_mul_le_self ..
 have h₂:t<(n+1)*(500*l):=by
  rw[mul_comm]
  exact Nat.lt_mul_div_succ _ (by omega)
 have hu:=dPD B l Q
  (show t+r*(100*(500*l))≤(n+(100*r+1))*(500*l) by
   calc
    _≤(n+1)*(500*l)+r*(100*(500*l)):=Nat.add_le_add_right h₂.le _
    _=_:=by ring)
 have hv:=dPD B l Q h₁
 rw[dQx hl] at hu hv
 let c:=coeff (B.aeX E) (base Q) 2
 have hc:0≤c:=amq hd.le
 have ht:(n:ℚ)≤t/(500*l:ℚ):=by
  rw[le_div_iff₀ (by positivity)]
  exact_mod_cast h₁
 have hz:=mul_le_mul_of_nonneg_left ht (show 0≤2*c*(100*(r:ℚ)+1) by positivity)
 rw[←mul_div_assoc,mul_comm (2*c*(100*(r:ℚ)+1)) (t:ℚ),mul_div_assoc,mul_comm (t:ℚ)] at hz
 have h':=h n
 simp only[Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at h'
 exact(Nat.cast_le.mpr hu).trans (h'.trans
  (add_le_add (add_le_add (Nat.cast_le.mpr hv) hz) le_rfl))
theorem dIs(r:ℕ){N m n:ℕ}(hN:0<N)(hm:m=n*N)
  (h2:∃z,m=z+z){c d b u f:ℚ}(hc:0≤c)
  (hs:(100*N:ℚ)*f ≤
   (100*N:ℚ)*(c*(253*n+(100*(r:ℚ)+5):ℚ)^2+b*(253*n+(100*(r:ℚ)+5):ℚ)+u) +
   (2*c*(100*(r:ℚ)+1)/N)*(∑i∈range m,(width m (i+1):ℚ))+m*d):
  f≤((64013+380*(r:ℚ))*c)*(n:ℚ)^2 +
    (2*c*253*(100*(r:ℚ)+5)+b*253+d/100)*(n:ℚ) +
    (c*(100*(r:ℚ)+5)^2+b*(100*(r:ℚ)+5)+u):=by
 have hw:(∑i∈range m,(width m (i+1):ℚ))≤253*3*(m:ℚ)^2/4:=by
  obtain⟨z,hz⟩:=h2
  rw[hz]
  exact area z
 have ht:=mul_le_mul_of_nonneg_left hw (show 0≤2*c*(100*(r:ℚ)+1)/(N:ℚ) by positivity)
 apply le_of_mul_le_mul_left _ (by positivity:0<(100*N:ℚ))
 refine hs.trans ?_
 refine(add_le_add (add_le_add le_rfl ht) le_rfl).trans ?_
 rw[hm,Nat.cast_mul]
 have he:(2*c*(100*(r:ℚ)+1)/N)*(253*3*((n:ℚ)*N)^2/4) =
   2*c*(100*(r:ℚ)+1)*253*3*(n:ℚ)^2*N/4:=by
  field_simp
 <;>ring
 rw[he]
 linarith only[show 0≤c*(n:ℚ)^2*N by positivity,show 0≤c*r*(n:ℚ)^2*N by positivity]
theorem Room.bfK[Q.IsPrime](h:Room B l Q D A (last R))
  (hrel:Relation B l Q r)(hd:dim (base Q)=2):
  ∃a b:ℚ, ∀ᶠ n:ℕ in atTop,(dPG B h.pos R Q n:ℚ) ≤
   ((64013+380*(r:ℚ))*coeff (B.aeX E) (base Q) 2)*(n:ℚ)^2+a*n+b:=by
 let N:=500*l
 let T:=100*N
 let p:=affineHilbertPolynomial ((B.aeX E).pull (base Q))
 let c:=coeff (B.aeX E) (base Q) 2
 have hc:0≤c:=amq hd.le
 have hp:p.natDegree≤2:=((B.aeX E).dimension _).trans_le hd.le
 have hl:=h.pos
 have hN:0<N:=by unfold N;omega
 obtain⟨d,hf⟩:=dQy r h.pos hd B
 refine⟨2*c*253*(100*(r:ℚ)+5)+p.coeff 1*253+d/100,
  c*(100*(r:ℚ)+5)^2+p.coeff 1*(100*(r:ℚ)+5)+p.coeff 0,?_⟩
 obtain⟨r',hr⟩:=eventually_atTop.1 (eventually_eval_affineHilbertPolynomial
  ((B.aeX E).pull (base Q)))
 filter_upwards [eventually_ge_atTop r'] with n hn
 let m:=n*N
 have hm:∃z,m=z+z:=⟨n*(250*l),by unfold m N;ring⟩
 refine dIs r (N:=N) (m:=m) hN rfl hm hc ?_
 have ht:=h.telescope hrel n T
 have hv:(H B l Q (253*m+2240+r*T):ℚ) ≤
   c*(253*n+(100*(r:ℚ)+5):ℚ)^2+p.coeff 1*(253*n+(100*(r:ℚ)+5):ℚ)+p.coeff 0:=by
  have hle:253*m+2240+r*T≤(253*n+(100*r+5))*(500*l):=by
   rw[show(253*n+(100*r+5))*(500*l)=253*m+5*(500*l)+r*T by unfold m T N;ring]
   omega
  refine(Nat.cast_le.mpr (dPD B l Q hle)).trans ?_
  rw[dQx h.pos,←hr _ (show r'≤253*n+(100*r+5) by omega),dON hp]
  push_cast
  exact le_rfl
 have hsum:(∑i∈range m,(H B l Q (width m (i+1)+r*T):ℚ)) ≤
   ∑i∈range m,((H B l Q (width m (i+1)):ℚ) +
    (2*c*(100*(r:ℚ)+1)/(N:ℚ))*(width m (i+1):ℚ)+d):=by
  refine sum_le_sum fun i hi=> ?_
  have h':=hf (width m (i+1))
  simpa only[T,N,Nat.cast_mul,Nat.cast_ofNat] using h'
 rw[sum_add_distrib,sum_add_distrib,←mul_sum,sum_const,card_range,nsmul_eq_mul] at hsum
 have ht':(T:ℚ)*dPG B h.pos R Q n+(∑i∈range m,(H B l Q (width m (i+1)):ℚ)) ≤
   T*(H B l Q (253*m+2240+r*T):ℚ) +
   ∑i∈range m,(H B l Q (width m (i+1)+r*T):ℚ):=by
  exact_mod_cast ht
 have hv':=mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α:=ℚ) T)
 rw[show(100:ℚ)*N=T by unfold T;push_cast;rfl]
 linarith only[ht',hsum,hv']
theorem Room.upper[Q.IsPrime](h:Room B l Q D A (last R))
  (hrel:Relation B l Q r)(hd:dim (base Q)=2)(hq:dim Q=2):
  coeff (aeX B h.pos R) Q 2≤(64013+380*(r:ℚ))*coeff (B.aeX E) (base Q) 2:=by
 obtain⟨a,b,he⟩:=h.bfK hrel hd
 let I:=(aeX B h.pos R).pull Q
 have hi:(affineHilbertPolynomial I).natDegree≤2:=
  ((aeX B h.pos R).dimension Q).trans_le hq.le
 apply dOM hi (b:=a) (c:=b)
 filter_upwards [he,eventually_eval_affineHilbertPolynomial I] with n hn hl
 rw[hl]
 exact hn
theorem lower(hl:0<l)(B:Box J)(R:boj E)
  (hd:dim (base Q)=1)(hq:dim Q=1):
  251*coeff (B.aeX E) (base Q) 1≤coeff (aeX B hl R) Q 1:=by
 let I:=(aeX B hl R).pull Q
 let P:=(B.aeX E).pull (base Q)
 have hi:(affineHilbertPolynomial I).natDegree≤1:=
  ((aeX B hl R).dimension Q).trans_le hq.le
 have hp:(affineHilbertPolynomial P).natDegree≤1:=
  ((B.aeX E).dimension _).trans_le hd.le
 refine le_trans (mul_le_mul_of_nonneg_right (by norm_num:(251:ℚ)≤253)
  (amq (B:=B.aeX E) hd.le)) ?_
 apply hOi hi (b:=(affineHilbertPolynomial P).coeff 0)
 obtain⟨r,hr⟩:=eventually_atTop.1 (eventually_eval_affineHilbertPolynomial P)
 filter_upwards [eventually_ge_atTop r,eventually_eval_affineHilbertPolynomial I] with n hn he
 have ht:=hr (253*n) (by omega)
 rw[hOl hp] at ht
 push_cast at ht
 rw[he]
 have hu:(affineHilbertFunction P (253*n):ℚ)≤affineHilbertFunction I n:=
  Nat.cast_le.mpr (hOn hl B R Q n)
 change 253*(affineHilbertPolynomial P).coeff 1*n+(affineHilbertPolynomial P).coeff 0≤_
 linarith only[ht,hu]
end aaa.boo
end
end UnitQuinticVolume
end
section
/- Uses the graph spaces and rank method of espitau, Proximity Prize
submission #1015, a12a547da9757db47b87bd1545a094bec36fa519, as adapted
in QuinticLocal18, QuinticRoom18 and QuinticVolume18 of #1020.
The grouping by root multiplicity is specific to this argument. -/
noncomputable section
namespace aaa.boo.boP
open MvPolynomial Finset Filter Module abk.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Y" => Option J
local notation "Poly" => MvPolynomial J
local notation "Ext" => MvPolynomial Y
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {R:boj E}{D A S F:Poly E}{Q:Ideal (Ext E)}{x y:Ext E ⧸ Q}
 {s v a w l m n i j k z r t c q δ:ℕ}{B:Box J}
/-- A step costs r times the average fee and drops at least r powers.
The degree q is allowed to be larger than the number of positions dropped. -/
structure dOp(B:Box J) (l:ℕ) (Q:Ideal (Ext E)) (q r δ:ℕ) where
 positive:0<r
 bound:r≤q
 top:Ext E ⧸ Q
 aN9:top∈level B l Q (r*δ)
 akE:top≠0
 lower:ℕ→Ext E ⧸ Q
 slots:∀i≤q-r,lower i∈level B l Q (r*δ)
 drop:pole Q^q*top= ∑i∈range (q-r+1),pole Q^i*lower i
/-- Use all powers below the actual degree, at a common level.
Index k includes the term of degree k. -/
def ayn(B:Box J)(l:ℕ)(Q:Ideal (Ext E))(t:ℕ):
  ℕ→ Submodule E (Ext E ⧸ Q)
 | 0=>level B l Q t
 | k+1=>ayn B l Q t k⊔times (pole Q^(k+1)) (level B l Q t)
instance dPY:FiniteDimensional E (ayn B l Q t k):=by
 induction k with
 | zero=>rw[ayn];infer_instance
 | succ k ih=>rw[ayn];infer_instance
theorem dPX:level B l Q t≤ayn B l Q t k:=by
 induction k with
 | zero=>rw[ayn]
 | succ k ih=>rw[ayn];exact ih.trans le_sup_left
theorem dOx(hi:i≤k)(hx:x∈level B l Q t):
  pole Q^i*x∈ayn B l Q t k:=by
 induction k with
 | zero=>rw[show i=0 by omega,pow_zero,one_mul,ayn];exact hx
 | succ k ih=>
  rw[ayn]
  by_cases ht:i=k+1
  · subst i
    exact Submodule.mem_sup_right ⟨x,hx,rfl⟩
  exact Submodule.mem_sup_left (ih (by omega))
theorem dPZ(hx:x∈ayn B l Q t k)(P:Ext E ⧸ Q→ Prop)
  (base:∀i≤k, ∀y∈level B l Q t,P (pole Q^i*y))
  (add:∀x y,P x→ P y→ P (x+y)):P x:=by
 induction k generalizing x with
 | zero=>
  rw[ayn] at hx
  simpa only[pow_zero,one_mul] using base 0 le_rfl x hx
 | succ k ih=>
  rw[ayn] at hx
  obtain⟨y,hy,z,⟨u,hu,rfl⟩,rfl⟩:=Submodule.mem_sup.mp hx
  exact add _ _ (ih hy (fun i hi=>base i (by omega))) (base _ le_rfl u hu)
theorem dPJ(h:t≤n):ayn B l Q t k≤ayn B l Q n k:=by
 intro x hx
 refine dPZ hx (fun y=>y∈ayn B l Q n k) ?_
  (fun _ _ hx hy=>Submodule.add_mem _ hx hy)
 exact fun i hi y hy=>dOx hi (dPV h hy)
theorem dOw(hl:0<l)(hx:x∈ayn B l Q t k)(hy:y∈level B l Q n):
  y*x∈ayn B l Q (n+t) k:=by
 refine dPZ hx (fun z=>y*z∈ayn B l Q (n+t) k) ?_
  (fun _ _ ha hb=>by rw[mul_add];exact Submodule.add_mem _ ha hb)
 intro i hi z hz
 rw[mul_left_comm]
 exact dOx hi (dPW hl hy hz)
/-- The term W^(j+r) either remains below q or reduces to powers at most j. -/
theorem dOp.advance(h:dOp B l Q q r δ)(hl:0<l)
  (hx:x∈ayn B l Q t (q-1)):
  pole Q^r*(h.top*x)∈ayn B l Q (r*δ+t) (q-1):=by
 refine dPZ hx (fun z=>pole Q^r*(h.top*z)∈ayn B l Q (r*δ+t) (q-1))
  ?_ (fun _ _ ha hb=>by rw[mul_add,mul_add];exact Submodule.add_mem _ ha hb)
 intro i hi y hy
 by_cases hlow:i+r<q
 · rw[show pole Q^r*(h.top*(pole Q^i*y))=pole Q^(i+r)*(h.top*y) by rw[pow_add];ring]
   exact dOx (by omega) (dPW hl h.aN9 hy)
 have he:pole Q^r*(h.top*(pole Q^i*y)) =
   pole Q^(i+r-q)*(pole Q^q*h.top)*y:=by
  rw[←mul_assoc (pole Q^(i+r-q)),←pow_add,Nat.sub_add_cancel (by omega:q≤ i+r),pow_add]
  ring
 rw[he,h.drop,mul_sum,sum_mul]
 apply Submodule.sum_mem
 intro j hj
 have hh:=mem_range.mp hj
 have hq:=h.bound
 rw[←mul_assoc (pole Q^(i+r-q)),←pow_add,mul_assoc]
 exact dOx (by omega) (dPW hl (h.slots j (by omega)) hy)
def count(B:Box J)(l:ℕ)(Q:Ideal (Ext E))(q t:ℕ):=
 finrank E (ayn B l Q t (q-1))
theorem count_mono(B:Box J)(l:ℕ)(Q:Ideal (Ext E))(q:ℕ):
  Monotone (count B l Q q):=fun _ _ h=>Submodule.finrank_mono (dPJ h)
theorem dPF:H B l Q t≤count B l Q q t:=Submodule.finrank_mono dPX
theorem clear(h:Room B l Q D A S)(hx:x∈ayn B l Q t (q-1)):
  up Q D^q*x∈level B l Q (t+280*q):=by
 refine dPZ hx (fun z=>up Q D^q*z∈level B l Q (t+280*q)) ?_
  (fun _ _ ha hb=>by rw[mul_add];exact Submodule.add_mem _ ha hb)
 intro i hi y hy
 have hi':i≤q:=by omega
 have hu:=dPW h.pos (dOv h.pos h.den (q-i))
  (dPW h.pos (dOv h.pos h.num i) hy)
 have he:up Q D^q*(pole Q^i*y)=up Q D^(q-i)*(up Q A^i*y):=by
  conv_lhs=>lhs;rw[←Nat.sub_add_cancel hi',pow_add]
  rw[←h.graph,mul_pow]
  ring
 rw[he]
 exact dPV (by omega) hu
theorem dPE[Q.IsPrime](h:Room B l Q D A S):
  count B l Q q t≤H B l Q (t+280*q):=by
 have hs:times (up Q D^q) (ayn B l Q t (q-1))≤level B l Q (t+280*q):=by
  rintro _ ⟨x,hx,rfl⟩
  exact clear h hx
 have hh:=Submodule.finrank_mono hs
 rw[dP0 (pow_ne_zero q h.nonzero)] at hh
 exact hh
end aaa.boo.boP
end
end
section
/- Uses the graph spaces and rank method of espitau, Proximity Prize
submission #1015, a12a547da9757db47b87bd1545a094bec36fa519, as adapted
in QuinticLocal18, QuinticRoom18 and QuinticVolume18 of #1020.
The grouping by root multiplicity is specific to this argument. -/
noncomputable section
namespace aaa.boo.boP
open MvPolynomial Finset Filter Module abk.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Y" => Option J
local notation "Poly" => MvPolynomial J
local notation "Ext" => MvPolynomial Y
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {R:boj E}{D A S F:Poly E}{Q:Ideal (Ext E)}{x y:Ext E ⧸ Q}
 {s v a w l m n i j k z r t c q δ:ℕ}{B:Box J}
/-- One block starts at index k*r. Covering up to r original columns is
possible because the pool contains every degree from 0 through q−1. -/
def arA(B:Box J)(l:ℕ)(Q:Ideal (Ext E))(S:Poly E)(q r m z k:ℕ):=
 times (factor Q S m (k*r)) (ayn B l Q (width m (k*r)+z) (q-1))
def dOq(B:Box J)(l:ℕ)(Q:Ideal (Ext E))(S:Poly E)(q r m z:ℕ):
  ℕ→ Submodule E (Ext E ⧸ Q)
 | 0=>arA B l Q S q r m z 0
 | k+1=>dOq B l Q S q r m z k⊔arA B l Q S q r m z (k+1)
instance dOz:FiniteDimensional E (arA B l Q S q r m z k):=by
 unfold arA
 infer_instance
instance dOr:FiniteDimensional E (dOq B l Q S q r m z k):=by
 induction k with
 | zero=>rw[dOq];infer_instance
 | succ k ih=>rw[dOq];infer_instance
theorem inside(hi:i≤k):arA B l Q S q r m z i≤dOq B l Q S q r m z k:=by
 induction k with
 | zero=>rw[show i=0 by omega,dOq]
 | succ k ih=>
  rw[dOq]
  by_cases he:i=k+1
  · rw[he];exact le_sup_right
  exact(ih (by omega)).trans le_sup_left
theorem offset (hi : i ≤ j) (hj : j ≤ m) (z : ℕ) :
    (asW m j-asW m i)*253 + (width m j+z) = width m i+z := by
  unfold width asW
  omega
theorem align(hi:i≤j)(Q:Ideal (Ext E))(S:Poly E)(m:ℕ)(x:Ext E ⧸ Q):
  factor Q S m i*(up Q S^(asW m j-asW m i)*(pole Q^(j-i)*x)) =
   factor Q S m j*x:=by
 have hw:pole Q^i*pole Q^(j-i)=pole Q^j:=by rw[←pow_add,Nat.add_sub_of_le hi]
 have hv:up Q S^asW m i*up Q S^(asW m j-asW m i)=up Q S^asW m j:=by
  rw[←pow_add,Nat.add_sub_of_le (by unfold asW;omega)]
 unfold factor
 rw[←hw,←hv]
 ring
theorem dOu(h:Room B l Q D A S)(aMW:dOp B l Q q r δ)(hi:i≤ m):
  axa B l Q S m z i≤arA B l Q S q r m z (i/r):=by
 rintro _ ⟨x,hx,rfl⟩
 have hdiv:i/r*r≤ i:=Nat.div_mul_le_self ..
 have hrem:i-i/r*r<r:=by
  have he:=Nat.mod_add_div i r
  have hh:=Nat.mod_lt i aMW.positive
  rw[Nat.mul_comm (i/r) r]
  omega
 refine⟨up Q S^(asW m i-asW m (i/r*r))*(pole Q^(i-i/r*r)*x),?_,
  align hdiv _ _ _ _⟩
 rw[←offset hdiv hi z]
 have hq:=aMW.bound
 exact dOw h.pos (dOx (by omega) hx) (dOv h.pos h.dOt _)
theorem dOy(h:Room B l Q D A S)(aMW:dOp B l Q q r δ)(hk:k≤ m):
  rows B l Q S m z k≤dOq B l Q S q r m z (m/r):=by
 have hs (i) (hi:i≤ m):axa B l Q S m z i≤dOq B l Q S q r m z (m/r):=
  (dOu h aMW hi).trans (inside (Nat.div_le_div_right hi))
 induction k with
 | zero=>rw[rows];exact hs _ hk
 | succ k ih=>rw[rows];exact sup_le (ih (by omega)) (hs _ hk)
theorem dOs(h:Room B l Q D A S)(aMW:dOp B l Q q r δ)(hk:(k+1)*r≤ m)
  (hx:x∈ayn B l Q (width m ((k+1)*r)+z) (q-1)):
  factor Q S m ((k+1)*r)*(aMW.top*x)∈dOq B l Q S q r m (r*δ+z) k:=by
 have hle:k*r≤(k+1)*r:=Nat.mul_le_mul_right _ (by omega)
 have hd:(k+1)*r-k*r=r:=by rw[Nat.succ_mul,Nat.add_sub_cancel_left]
 apply inside le_rfl
 refine⟨up Q S^(asW m ((k+1)*r)-asW m (k*r))*(pole Q^((k+1)*r-k*r)*(aMW.top*x)),
  ?_,align hle _ _ _ _⟩
 rw[←offset hle hk (r*δ+z),hd,show width m ((k+1)*r)+(r*δ+z) =
  r*δ+(width m ((k+1)*r)+z) by omega]
 exact dOw h.pos (aMW.advance h.pos hx) (dOv h.pos h.dOt _)
theorem dOA(B:Box J)(l:ℕ)(Q:Ideal (Ext E))(S:Poly E)(q r m z:ℕ):
  dOq B l Q S q r m z 0=ayn B l Q (253*m+z) (q-1):=by
 have he:LinearMap.mul E (Ext E ⧸ Q) 1=LinearMap.id:=by ext;simp
 simp[dOq,arA,factor,times,width,asW,he]
end aaa.boo.boP
end
end
section
/- Uses the graph spaces and rank method of espitau, Proximity Prize
submission #1015, a12a547da9757db47b87bd1545a094bec36fa519, as adapted
in QuinticLocal18, QuinticRoom18 and QuinticVolume18 of #1020.
The grouping by root multiplicity is specific to this argument. -/
noncomputable section
namespace aaa.boo.boP
open MvPolynomial Finset Filter Module abk.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Y" => Option J
local notation "Poly" => MvPolynomial J
local notation "Ext" => MvPolynomial Y
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {R:boj E}{D A S F:Poly E}{Q:Ideal (Ext E)}{x y:Ext E ⧸ Q}
 {s v a w l m n i j k z r t c q δ:ℕ}{B:Box J}
theorem bound[Q.IsPrime](h:Room B l Q D A S)(aMW:dOp B l Q q r δ)
  (hk:k*r≤ m)(z:ℕ):
  finrank E (dOq B l Q S q r m (r*δ+z) k) +
   ∑i∈range k,count B l Q q (width m ((i+1)*r)+z) ≤
  count B l Q q (253*m+(r*δ+z)) +
   ∑i∈range k,count B l Q q (width m ((i+1)*r)+(r*δ+z)):=by
 induction k with
 | zero=>rw[dOA];exact le_rfl
 | succ k ih=>
  have hh:=ih ((Nat.mul_le_mul_right r (Nat.le_succ _)).trans hk)
  have step:=dPK (M:=dOq B l Q S q r m (r*δ+z) k)
   (V:=ayn B l Q (width m ((k+1)*r)+(r*δ+z)) (q-1))
   (P:=ayn B l Q (width m ((k+1)*r)+z) (q-1))
   (x:=factor Q S m ((k+1)*r)) aMW.akE
   (fun _ hy=>dPJ (by omega) (dOw h.pos hy aMW.aN9))
   (fun _ hy=>dOs h aMW hk hy)
  rw[dOq,sum_range_succ,sum_range_succ]
  simp only[arA,count] at hh ⊢
  omega
theorem raw[Q.IsPrime](h:Room B l Q D A (last R))(aMW:dOp B l Q q r δ)
  {n m:ℕ}(hm:m=n*(500*l))(z:ℕ):
  dPG B h.pos R Q n +
   ∑i∈range (m/r),count B l Q q (width m ((i+1)*r)+r*δ*z) ≤
  count B l Q q (253*m+r*δ*(z+1)) +
   ∑i∈range (m/r),count B l Q q (width m ((i+1)*r)+r*δ*(z+1)):=by
 have hle:dPI (B:=B) h.pos R Q n ≤
   dOq B l Q (last R) q r m (r*δ+r*δ*z) (m/r):=by
  refine le_trans ?_ (dOy h aMW le_rfl)
  subst m
  rintro _ ⟨u,hu,rfl⟩
  obtain⟨p,hp,rfl⟩:=mem_quotientDegreeLE.mp hu
  exact Cover.collect h.pos h.dOt (Cover.polynomial h.pos hp) _
 rw[dPH,show r*δ*(z+1)=r*δ+r*δ*z by ring]
 exact(Nat.add_le_add_right (Submodule.finrank_mono hle) _).trans
  (bound h aMW (Nat.div_mul_le_self m r) _)
theorem telescope[Q.IsPrime](h:Room B l Q D A (last R))(aMW:dOp B l Q q r δ)
  {n m:ℕ}(hm:m=n*(500*l))(z:ℕ):
  z*dPG B h.pos R Q n +
   ∑i∈range (m/r),count B l Q q (width m ((i+1)*r)) ≤
  z*count B l Q q (253*m+r*δ*z) +
   ∑i∈range (m/r),count B l Q q (width m ((i+1)*r)+r*δ*z):=by
 induction z with
 | zero=>simp
 | succ z ih=>
  have hu:=Nat.mul_le_mul_left z (count_mono B l Q q
   (show 253*m+r*δ*z≤253*m+r*δ*(z+1) by rw[Nat.mul_succ];omega))
  have hs:=raw h aMW hm z
  rw[Nat.succ_mul z,Nat.succ_mul z]
  omega
/-- Eliminate the auxiliary ranks by clearing one fixed power of D.
The shift is incurred once at each endpoint, independent of the number of groups. -/
theorem aav[Q.IsPrime](h:Room B l Q D A (last R))(aMW:dOp B l Q q r δ)
  {n m c:ℕ}(hm:m=n*(500*l))(z:ℕ)(hc:r*δ*z+280*q≤c):
  z*dPG B h.pos R Q n + ∑i∈range (m/r),H B l Q (width m ((i+1)*r)) ≤
  z*H B l Q (253*m+c) + ∑i∈range (m/r),H B l Q (width m ((i+1)*r)+c):=by
 have hh (u:ℕ):count B l Q q (u+r*δ*z)≤H B l Q (u+c):=
  (dPE h).trans (dPD B l Q (by omega))
 refine le_trans (Nat.add_le_add_left (sum_le_sum (fun i _=>dPF (q:=q))) _) ?_
 exact(telescope h aMW hm z).trans (Nat.add_le_add (Nat.mul_le_mul_left z (hh _))
  (sum_le_sum fun _ _=>hh _))
end aaa.boo.boP
end
end
section
/- Uses the graph spaces and rank method of espitau, Proximity Prize
submission #1015, a12a547da9757db47b87bd1545a094bec36fa519, as adapted
in QuinticLocal18, QuinticRoom18 and QuinticVolume18 of #1020.
The grouping by root multiplicity is specific to this argument. -/
noncomputable section
namespace aaa.boo.boP
open MvPolynomial Finset Filter Module abk.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Y" => Option J
local notation "Poly" => MvPolynomial J
local notation "Ext" => MvPolynomial Y
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {R:boj E}{D A S F:Poly E}{Q:Ideal (Ext E)}{x y:Ext E ⧸ Q}
 {s v a w l m n i j k z r t c q δ:ℕ}{B:Box J}
/-- The kth paid group is attached to the *right* endpoint of the
preceding r positions. The group at zero is paid separately. -/
theorem dOm(m r k:ℕ):
  r*(∑i∈range k,width m ((i+1)*r))≤ ∑i∈range (k*r),width m (i+1):=by
 induction k with
 | zero=>simp
 | succ k ih=>
  rw[sum_range_succ,Nat.mul_add,Nat.succ_mul,sum_range_add]
  refine Nat.add_le_add ih ?_
  rw[show r*width m (k*r+r)=∑_i∈range r,width m (k*r+r) by simp]
  apply sum_le_sum
  intro i hi
  have hh:=mem_range.mp hi
  unfold width asW
  omega
theorem dOo(m r:ℕ):
  (r:ℚ)*(∑i∈range (m/r),(width m ((i+1)*r):ℚ)) ≤
   ∑i∈range m,(width m (i+1):ℚ):=by
 have hh:=(dOm m r (m/r)).trans
  (sum_le_sum_of_subset (range_mono (Nat.div_mul_le_self m r)))
 exact_mod_cast hh
theorem dOn(hr:0<r)(q δ:ℕ):
  100*((r*δ*(100*q+1)+q:ℕ):ℚ)+1 ≤
   (100*(δ:ℚ)+1)*r*((100*q+1:ℕ):ℚ):=by
 have hh:(1:ℚ)≤r:=by exact_mod_cast (show 1≤r from hr)
 push_cast
 linarith only[mul_le_mul_of_nonneg_right hh (by positivity:0≤100*(q:ℚ)+1)]
theorem dOl(hr:0<r)(hN:0<n)(δ q m:ℕ){c:ℚ}(hc:0≤c):
  (2*c*(100*((r*δ*(100*q+1)+q:ℕ):ℚ)+1)/n) *
    (∑i∈range (m/r),(width m ((i+1)*r):ℚ)) ≤
  ((100*q+1:ℕ):ℚ) *
    ((2*c*(100*(δ:ℚ)+1)/n) * ∑i∈range m,(width m (i+1):ℚ)):=by
 have hh:=mul_le_mul_of_nonneg_left (dOn hr q δ) (show 0≤2*c by positivity)
 have he:=div_le_div_of_nonneg_right hh (show(0:ℚ)≤n by positivity)
 refine(mul_le_mul_of_nonneg_right he (by positivity)).trans ?_
 calc
  _=((100*q+1:ℕ):ℚ)*((2*c*(100*(δ:ℚ)+1)/n) *
     ((r:ℚ) * ∑i∈range (m/r),(width m ((i+1)*r):ℚ))):=by ring
  _≤_:=mul_le_mul_of_nonneg_left
   (mul_le_mul_of_nonneg_left (dOo m r) (by positivity)) (by positivity)
theorem divide(hr:0<r)(hN:0<n)(δ q m:ℕ){c d f g:ℚ}(hc:0≤c)
  (hs:((100*n*(100*q+1):ℕ):ℚ)*f≤((100*n*(100*q+1):ℕ):ℚ)*g+
   (2*c*(100*((r*δ*(100*q+1)+q:ℕ):ℚ)+1)/n)*(∑i∈range (m/r),(width m ((i+1)*r):ℚ)) +
   ((m/r:ℕ):ℚ)*d):
  (100*n:ℚ)*f≤(100*n:ℚ)*g +
   (2*c*(100*(δ:ℚ)+1)/n)*(∑i∈range m,(width m (i+1):ℚ))+m*|d| := by
 have hu:((m/r:ℕ):ℚ)*d≤((100*q+1:ℕ):ℚ)*(m*|d|):=by
  rw[←mul_assoc]
  refine(mul_le_mul_of_nonneg_left (le_abs_self d) (by positivity)).trans ?_
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast ((Nat.div_le_self m r).trans
   (Nat.le_mul_of_pos_left m (Nat.succ_pos (100*q))))) (abs_nonneg _)
 have hb:=(hs.trans (add_le_add (add_le_add le_rfl (dOl hr hN δ q m hc)) hu))
 apply le_of_mul_le_mul_left _ (by positivity:(0:ℚ)<((100*q+1:ℕ):ℚ))
 push_cast at hb ⊢
 linarith only[hb]
theorem leading(δ:ℕ){N m n:ℕ}(hN:0<N)(hm:m=n*N)
  (h2:∃z,m=z+z){c d a b u f:ℚ}(hc:0≤c)
  (hs:(100*N:ℚ)*f ≤
   (100*N:ℚ)*(c*(253*n+a:ℚ)^2+b*(253*n+a:ℚ)+u) +
   (2*c*(100*(δ:ℚ)+1)/N)*(∑i∈range m,(width m (i+1):ℚ))+m*d):
  f≤((64013+380*(δ:ℚ))*c)*(n:ℚ)^2 +
    (2*c*253*a+b*253+d/100)*(n:ℚ)+(c*a^2+b*a+u):=by
 have hw:(∑i∈range m,(width m (i+1):ℚ))≤253*3*(m:ℚ)^2/4:=by
  obtain⟨z,hz⟩:=h2
  rw[hz]
  exact area z
 have ht:=mul_le_mul_of_nonneg_left hw (show 0≤2*c*(100*(δ:ℚ)+1)/(N:ℚ) by positivity)
 apply le_of_mul_le_mul_left _ (by positivity:0<(100*N:ℚ))
 refine hs.trans ?_
 refine(add_le_add (add_le_add le_rfl ht) le_rfl).trans ?_
 rw[hm,Nat.cast_mul]
 have he:(2*c*(100*(δ:ℚ)+1)/N)*(253*3*((n:ℚ)*N)^2/4) =
   2*c*(100*(δ:ℚ)+1)*253*3*(n:ℚ)^2*N/4:=by
  field_simp
 <;>ring
 rw[he]
 linarith only[show 0≤c*(n:ℚ)^2*N by positivity,show 0≤c*δ*(n:ℚ)^2*N by positivity]
end aaa.boo.boP
end
end
section
/- Uses the graph spaces and rank method of espitau, Proximity Prize
submission #1015, a12a547da9757db47b87bd1545a094bec36fa519, as adapted
in QuinticLocal18, QuinticRoom18 and QuinticVolume18 of #1020.
The grouping by root multiplicity is specific to this argument. -/
noncomputable section
namespace aaa.boo.boP
open MvPolynomial Finset Filter Module abk.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Y" => Option J
local notation "Poly" => MvPolynomial J
local notation "Ext" => MvPolynomial Y
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {R:boj E}{D A S F:Poly E}{Q:Ideal (Ext E)}{x y:Ext E ⧸ Q}
 {s v a w l m n i j k z r t c q δ:ℕ}{B:Box J}
/-- A long telescope absorbs the single denominator-clearance shift.
The degree of the auxiliary relation occurs only in lower-order terms. -/
theorem bfK[Q.IsPrime](h:Room B l Q D A (last R))
  (aMW:dOp B l Q q r δ)(hd:dim (base Q)=2):
  ∃a b:ℚ, ∀ᶠ n:ℕ in atTop,(dPG B h.pos R Q n:ℚ) ≤
   ((64013+380*(δ:ℚ))*coeff (B.aeX E) (base Q) 2)*(n:ℚ)^2+a*n+b:=by
 let N:=500*l
 let T:=100*N*(100*q+1)
 let K:=r*δ*(100*q+1)+q
 let C₀:=K*(100*N)
 let p:=affineHilbertPolynomial ((B.aeX E).pull (base Q))
 let c:=coeff (B.aeX E) (base Q) 2
 let b:ℚ:=100*K
 have hc:0≤c:=amq hd.le
 have hp:p.natDegree≤2:=((B.aeX E).dimension _).trans_le hd.le
 have hl:=h.pos
 have hN:0<N:=by unfold N;omega
 have hs:r*δ*T+280*q≤C₀:=by
  have he:C₀=r*δ*T+(100*N)*q:=by unfold C₀ K T;ring
  rw[he]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right q (by unfold N;omega)) _
 obtain⟨d,hf⟩:=dQy K h.pos hd B
 refine⟨2*c*253*b+p.coeff 1*253+|d|/100,c*b^2+p.coeff 1*b+p.coeff 0,?_⟩
 obtain⟨r',hr⟩:=eventually_atTop.1 (eventually_eval_affineHilbertPolynomial
  ((B.aeX E).pull (base Q)))
 filter_upwards [eventually_ge_atTop r'] with n hn
 let m:=n*N
 have hm:∃z,m=z+z:=⟨n*(250*l),by unfold m N;ring⟩
 refine leading δ (N:=N) (m:=m) hN rfl hm hc ?_
 refine divide aMW.positive hN δ q m hc ?_
 have hbill:=aav h aMW (n:=n) (m:=m) rfl T hs
 have hv:(H B l Q (253*m+C₀):ℚ) ≤
   c*(253*n+b:ℚ)^2+p.coeff 1*(253*n+b:ℚ)+p.coeff 0:=by
  rw[show 253*m+C₀=(253*n+100*K)*(500*l) by unfold m C₀ N;ring,
   dQx h.pos,←hr _ (show r'≤253*n+100*K by omega),dON hp]
  push_cast
  exact le_rfl
 have hsum:(∑i∈range (m/r),(H B l Q (width m ((i+1)*r)+C₀):ℚ)) ≤
   ∑i∈range (m/r),((H B l Q (width m ((i+1)*r)):ℚ) +
    (2*c*(100*(K:ℚ)+1)/(N:ℚ))*(width m ((i+1)*r):ℚ)+d):=by
  refine sum_le_sum fun i hi=> ?_
  have h':=hf (width m ((i+1)*r))
  simpa only[C₀,N,Nat.cast_mul,Nat.cast_ofNat] using h'
 rw[sum_add_distrib,sum_add_distrib,←mul_sum,sum_const,card_range,nsmul_eq_mul] at hsum
 have ht:(T:ℚ)*dPG B h.pos R Q n +
   (∑i∈range (m/r),(H B l Q (width m ((i+1)*r)):ℚ)) ≤
   T*(H B l Q (253*m+C₀):ℚ) +
   ∑i∈range (m/r),(H B l Q (width m ((i+1)*r)+C₀):ℚ):=by
  exact_mod_cast hbill
 have hv':=mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α:=ℚ) T)
 change (T:ℚ)*dPG B h.pos R Q n ≤
  T*(c*(253*n+b:ℚ)^2+p.coeff 1*(253*n+b:ℚ)+p.coeff 0) +
  (2*c*(100*(K:ℚ)+1)/(N:ℚ))*(∑i∈range (m/r),(width m ((i+1)*r):ℚ)) +
  ((m/r:ℕ):ℚ)*d
 linarith only[ht,hsum,hv']
theorem upper[Q.IsPrime](h:Room B l Q D A (last R))
  (aMW:dOp B l Q q r δ)(hd:dim (base Q)=2)(hq:dim Q=2):
  coeff (aeX B h.pos R) Q 2≤(64013+380*(δ:ℚ))*coeff (B.aeX E) (base Q) 2:=by
 obtain⟨a,b,he⟩:=bfK h aMW hd
 let I:=(aeX B h.pos R).pull Q
 have hi:(affineHilbertPolynomial I).natDegree≤2:=
  ((aeX B h.pos R).dimension Q).trans_le hq.le
 apply dOM hi (b:=a) (c:=b)
 filter_upwards [he,eventually_eval_affineHilbertPolynomial I] with n hn hl
 rw[hl]
 exact hn
end aaa.boo.boP
end
end
section
/- Uses the graph spaces and rank method of espitau, Proximity Prize
submission #1015, a12a547da9757db47b87bd1545a094bec36fa519, as adapted
in QuinticLocal18, QuinticRoom18 and QuinticVolume18 of #1020.
The grouping by root multiplicity is specific to this argument. -/
noncomputable section
namespace aaa.boo.boP
open MvPolynomial Finset Filter Module abk.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Y" => Option J
local notation "Poly" => MvPolynomial J
local notation "Ext" => MvPolynomial Y
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {R:boj E}{D A S F:Poly E}{Q:Ideal (Ext E)}{x y:Ext E ⧸ Q}
 {s v a w l m n i j k z r t c q δ:ℕ}{B:Box J}
open abk.Protocol
variable{T:Finset K}{j₀:K→J→E}{G:Ideal (Poly E)}
/-- A regular graph above G admits a multiplicity jump.  Only the
restriction to regular samples needs to be heavy. -/
def aCO(B:Box J)(G:Ideal (Poly E))(T:Finset K)(j₀:K→J→E)
  (l s v δ:ℕ)(d:Derivation ℤ E E):Prop:=
 ∀(R:boj E),Data R (s/2) ((v+1)/2) →
  (∀z∈T,(bos d R).Regular d (j₀ z)) →
  ∀(Q:Ideal (Ext E)),Q.IsPrime→ base Q=G →
   Room B l Q (sep R) (num d R) (last R) →
   ∃q r,Nonempty (dOp B l Q q r δ)
/-- The offer is required only after filtering out the irregular points. -/
def aai(B:Box J)(G:Ideal (Poly E))(T:Finset K)(j₀:K→J→E)
  (l s v δ:ℕ)(d:Derivation ℤ E E)(fee:ℚ):Prop:=
 ∀T'⊆T,afQ B G T' j₀ s v l fee 18000→aCO B G T' j₀ l s v δ d
end aaa.boo.boP
end
end
section
/- The graph argument follows espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P16Arc015 and P17SurfaceSquareGroup,
as specialized to 71.18 by QuinticSurface18. -/
noncomputable section
namespace aaa
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
local notation "Poly" => MvPolynomial Coord
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
  {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
  {f:Family}{b:f.bom}{κ₀:K →+* k}{ι:K →+* E}
  {d:Derivation ℤ E E}{T:Finset K}{j₀:K→ Coord→E}{G:Ideal (Poly E)}
  {B₀:Box Coord}{r:bon}{δ₁ g n l s v₀ b₀ w₀ b₁ w₁:ℕ}
  {U V R L:Poly E}{A₀:boo.boj E}
local notation "ν" => algebraMap (Polynomial k) E
variable{H F:Poly E}
/-- A separable equation has a prime component in G.  No descent of its
coefficients to the polynomial ring is needed. -/
theorem Law.boW(h:Law R 3 b₁ w₁)(hp:G.IsPrime)(hm:R∈G)
  (he:pderiv 3 R∉G):
  ∃U∈G,Prime U∧U∣R∧pderiv 3 U∉G∧3∈U.vars∧Law U 3 b₁ w₁:=by
 have hr:R≠0:=by rintro rfl;exact he (by simp)
 obtain⟨U,hU,hu,g,hg⟩:=avA hp hm hr
 have hd:pderiv 3 U∉G:=by
  intro he'
  apply he
  rw[hg,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
  exact G.add_mem (Ideal.mul_mem_right _ _ hU) (Ideal.mul_mem_left _ _ he')
 have hi:3∈U.vars:=by
  by_contra hz
  exact hd (by rw[pderiv_eq_zero_of_notMem_vars hz];exact G.zero_mem)
 refine⟨U,hU,hu,⟨g,hg⟩,hd,hi,?_,?_,fun i _=>by omega⟩
 · have hd:=h.agv
   rw[hg] at hr hd
   rw[totalDegree_mul_of_isDomain hu.ne_zero (right_ne_zero_of_mul hr)] at hd
   omega
 have hw:weightedTotalDegree Fin.val R≤w₁:=Finset.sup_le_iff.mpr h.index
 rw[hg] at hr hw
 rw[weightedTotalDegree_mul _ _ _ hu.ne_zero (right_ne_zero_of_mul hr)] at hw
 exact Finset.sup_le_iff.mp (show weightedTotalDegree Fin.val U≤w₁ by omega)
/-- Given the first prime equation and one independent auxiliary equation,
one of the same two remains independent of any new prime. -/
theorem dPL(hU:Prime U)
  (hH:Prime H)(hH':H∈G)(hHd:H.totalDegree≤540)
  (hHw:abo Fin.val 235 H)(hHk:aeU k H)
  (hF:F∉Ideal.span {H})(hF':F∈G)(hFd:F.totalDegree≤540)
  (hFw:abo Fin.val 235 F)(hFk:aeU k F):
  ∃V∈G,V∉Ideal.span {U}∧V.totalDegree≤540 ∧
   abo Fin.val 235 V∧aeU k V:=by
 by_cases h:H∈Ideal.span {U}
 · refine⟨F,hF',?_,hFd,hFw,hFk⟩
   obtain⟨a,ha⟩:=Ideal.mem_span_singleton.mp h
   have hu:IsUnit a:=(hH.irreducible.isUnit_or_isUnit ha).resolve_left hU.not_unit
   have he:U∈Ideal.span {H}:=by
    rw[←Ideal.mul_unit_mem_iff_mem _ hu,←ha]
    exact Ideal.mem_span_singleton_self _
   exact fun hf=>hF ((Ideal.span_le.mpr (Set.singleton_subset_iff.mpr he)) hf)
 exact⟨H,hH',h,hHd,hHw,hHk⟩
end aaa
end
end
section
noncomputable section
namespace aaa
section
section
open Polynomial Finset abk.Geometry abk.Protocol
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
 {M:aeH E Coord}{f:Family}{b:f.bom}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:bon}{W:Coord→ℕ}{l:ℕ}
variable{D:Ideal (MvPolynomial Coord E)}{G:Graph E}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable[Algebra k F][Infinite E]
theorem dP4.ay1(g:dP4 φ b ι (ν Polynomial.X)
  (G.agt d) d n s)(he:afS k d)
  (hc:∀c:k,af4 φ (afd E c)=algebraMap k F c)
  (hc':∀a,d (ι a)=0)(hf:∀i,ak0 ι (ν Polynomial.X) i≠0)
  (hn:0<n)(hs:s≤37212):
  avV k (Graph.jets φ g.deriv) g.deriv g.num g.den:=by
 have hb:af4 (Graph.jets φ g.deriv)=af4 φ:=
  RingHom.ext fun c=>Graph.ay5 c
 have hx:Graph.jets φ g.deriv (MvPolynomial.X 0)=φ (MvPolynomial.X 0):=
  Graph.ayY g.orbit Dp
 refine⟨?_,?_,?_,?_⟩
 · rw[hb,hx]
   exact g.awu hc' he.var hf hn hs
 · rwa[hb]
 · intro c
   have hd:g.deriv (af4 φ (afd E c)) =
     af4 φ (d (afd E c)):=g.orbit.base _
   rw[←hc,hd,he.constant,map_zero]
 · intro i
   rw[hx,Graph.ay6]
theorem dP4.ay2
  (g:dP4 φ b ι (ν Polynomial.X) (G.agt d) d n r.x)
  (hc:∀c:k,af4 φ (afd E c)=algebraMap k F c)
  (hi:ι=(afd E).comp κ₀)(hd:afS k d)
  (hf:∀i,ak0 ι (ν Polynomial.X) i≠0)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hW:(G.agt d).Small W s)(hw:∀j,j≠0→1≤W j)(hs:0<s)
  (hR:G.eqn∈RingHom.ker φ)(hR':aeU k G.law)
  (hcut:∀I:Ideal (MvPolynomial Coord E),I.IsPrime→I≤RingHom.ker φ →
   G.eqn∈I→(G.agt d).bpv d b ι (ν Polynomial.X) n r.x∈I→dim I≤ m+1)
  (hm:dim (RingHom.ker φ)=m+1)
  (he:(MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff<e)
  (ha:e*2^(m+1)*((51000*s:ℕ):ℚ)^m≤((m+1:ℕ):ℚ)*a):
  Cap (af9 k g.A g.B) (m+1) a:=by
 let H:=FractionRing (Polynomial F)
 letI:=(auo k E F H).toAlgebra
 have h:atz k F E H:=fun p=>aup p
 obtain⟨δ,hδ⟩:=auD F H
 let θ₀:=awo E H g.num g.den
 let θ:=θ₀.comp G.ayK
 have hp:0<n:=by omega
 have hι (a:K):d (ι a)=0:=by rw[hi,RingHom.comp_apply,hd.constant]
 have ho:=g.ay1 hd hc hι hf hp hr.aay.2.2.1
 have hker:RingHom.ker θ.toRingHom≤RingHom.ker φ:=by
  intro R h'
  have hh:Graph.jets φ g.deriv (G.ayK R)=0:=ho.specialize h h'
  have eq:=RingHom.congr_fun (Graph.restore g.orbit hR) R
  exact eq.symm.trans hh
 have hgen:θ₀ G.law=0:=
  ho.extend h hchar (Graph.ay7 g.orbit) hR'
 have hsep:Graph.jets φ g.deriv (MvPolynomial.pderiv 3 G.law)≠0:=by
  rw[G.azc,Graph.lowers g.orbit G.lower]
  exact g.orbit.denom
 have hor:Orbit θ.toRingHom (G.agt d) d δ:=
  Graph.ayX (ho.orbit h hd hδ hgen hsep) hgen
 have hθ:θ (MvPolynomial.X (G.agt d).value) =
   algebraMap (Polynomial F) H g.num/algebraMap (Polynomial F) H g.den:=by
  change awo E H _ _ (G.ayK (MvPolynomial.X 0))=_
  rw[G.ayM,ite_eq_right Dp,awp]
  change awn H g.num g.den 0=_
  rw[awn,aww,pow_one]
 have hQ:algebraMap (Polynomial F) H g.den≠0:=
  (map_ne_zero_iff _ (IsFractionRing.injective ..)).mpr fun h'=>
   g.unit hf hp (by rw[h',eval_zero])
 have hg:=g.awf h hc hi hd hδ hf hp
  (fun i hi'=>hchar i (by omega)) hor hker hθ
 refine g.rank h hc hi hQ hθ hg hr rfl hn hW hw hs ?_ hm he ha
 apply axt (RingHom.ker_isPrime _) hker (by omega)
 rw[hm]
 refine hcut _ (RingHom.ker_isPrime _) hker ?_ (hg.singular g.upper (by omega))
 change θ₀ (G.ayK G.eqn)=0
 rw[G.ayN,map_mul,hgen,mul_zero]
end
section
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E F:Type} [Field E][Field F]{d:Derivation ℤ E E}
 {φ:MvPolynomial Coord E →+* F}{δ:Derivation ℤ F F}{M:aeH E Coord}
 {n b s v l w p:ℕ}{Q:MvPolynomial Coord E}{x:Coord→E}{i:Coord}
 {f:Family}{ι:K →+* E}{u:E}{j:K→ Coord→E}
 {T S:Finset K}{B:Box Coord}{r:bon}{basis:f.bom}
 {P:Ideal (MvPolynomial Coord E)}
namespace Graph
open Projection
variable{G:Graph E}{c:ℚ}
theorem Bounded.f3c[CharP E p][Infinite E](h:G.Bounded s v)
  (hB:B.S=four s)(hv:B.T=three v)(hs:s≤14)
  (h₀:2000000<p)
  (hh:afQ B P T j s v l c r.graph)
  (hr:r.Valid basis.d)(hn:2*r.x≤n)
  (hJ:afR f ι u d j T i n)
  (hm:∀z∈T,(G.agt d).Regular d (j z))
  (hG:G.eqn∈P)(hu:G.A∉P)
  (hf:∃I:Ideal (MvPolynomial Coord E),
   I.IsPrime∧I≤P∧G.eqn∈I∧(G.agt d).bpv d basis ι u n r.x∉I):
  Tangent ((G.agt d).differential d) P ∧
   (G.agt d).bpv d basis ι u n r.x∈P:=by
 have h₁:(G.agt d).Small B.S s:=by rw[hB];exact h.agv d
 have h₂:(G.agt d).Small B.T v:=by rw[hv];exact h.index d
 have ht:=hh.f3b hr hn hJ hm rfl h₁ h₂
 refine⟨?_,ht 0 Dp⟩
 have hq:=aoV hh.prime hh.dim_eq hG (by rwa[G.azb])
 let _:=hh.prime
 have hp:(Projection.base P).IsPrime:=Ideal.comap_isPrime _ _
 obtain⟨q,_,he⟩:=apw hp hq
 obtain⟨hd,hx,hx',_,_,_,hg,_⟩:=hr.aay
 by_cases hdeg:2*q.totalDegree+1000≤r.graph
 · apply h.extend hh.prime hG hu he
   have hw:0<s:=(h.pos.trans_le h.wide)
   have hv':=h.pos
   have ad3:af2 B s v (Projection.lower E q) (2*q.totalDegree):=by
    have hb:(Projection.lower E q).totalDegree≤q.totalDegree:=totalDegree_rename_le _ _
    constructor
    · rw[hB]
      exact(agO (k:=s) (fun i=>by fin_cases i<;>simp[four]<;>omega) _).mono
       (Nat.mul_le_mul_right _ (by omega))
    · rw[hv]
      apply(agO (k:=2*v) (fun i=>by fin_cases i<;>simp[three]<;>omega) _).mono
      rw[←mul_assoc];exact Nat.mul_le_mul_right _ (by omega)
   have hq':Projection.lower E q∈P:=
    show q∈Projection.base P from he.symm ▸ Ideal.mem_span_singleton_self _
   apply hh.contains ((aeH.aga h₁ h₂ hm).deriv ad3) (t:=1) Dp (by omega)
   intro z hz
   exact(aeH.aga h₁ h₂ hm).afs z hz _ (afF.mpr (hh.agI z hz _ hq'))
 have hy:basis.d≤r.x:=by omega
 apply h.acs hh.prime hG hu he ((h.agv d).bpv _ basis ι u hy hn) ht (by omega) _ hf
 have hn':r.x*r.x+2*r.x-basis.d*basis.d≤r.graph*18468:=by
  have hw:=hr.af7.2.1
  unfold bon.wt at hw
  exact(Nat.le_of_add_right_le hw).trans (Nat.mul_le_mul_left _ (by omega))
 have hmax:=Nat.mul_le_mul hn' hs
 omega
end Graph
end
section
open Polynomial Finset abk.Geometry abk.Protocol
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
 {M:aeH E Coord}{f:Family}{b:f.bom}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:bon}{W:Coord→ℕ}{l:ℕ}
variable{D:Ideal (MvPolynomial Coord E)}{G:Graph E}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 {i₀:Coord} [Infinite E]
theorem afR.dRI
  (h:afR f ι u d j₀ T i₀ n)(hM:M.value=0)
  (hreg:∀z∈T,M.Regular d (j₀ z))
  (hr:r.Valid b.d)(hn:2*r.x≤n)
  (hp:D.IsPrime)(ht:1<T.card)(hs:∀z∈T,j₀ z∈MvPolynomial.zeroLocus E D)
  (htan:Tangent (M.differential d) D)
  (hsep:M.differential d M.D-M.D*M.R∈D)
  (hcheck:M.bpv d b ι u n r.x∈D):
  ∃(F:Type) (_:Field F) (φ:MvPolynomial Coord E →+* F),D=RingHom.ker φ ∧
   Nonempty (dP4 φ b ι u M d n r.x):=by
 obtain⟨F,inst,φ,rfl,hh⟩:=agh D hp
 obtain⟨z,hz,y,hy,he⟩:=Finset.one_lt_card.mp ht
 have hD:φ M.D≠0:=by
  intro h'
  exact(hreg z hz).unit (by rw[←MvPolynomial.aeval_eq_eval];exact hs z hz _ h')
 rw[RingHom.mem_ker,map_sub,map_mul,sub_eq_zero] at hsep
 obtain⟨δ,hδ⟩:=Orbit.agf hh htan hD hsep
 have hm:∀a,φ (MvPolynomial.X M.value)≠af4 φ a:=by
  rw[hM]
  intro a ha
  have hx:MvPolynomial.X 0-MvPolynomial.C a∈RingHom.ker φ:=by
   rw[RingHom.mem_ker,map_sub];exact sub_eq_zero.mpr ha
  have h' (x:K) (hx':x∈T):j₀ x 0=a:=by
   have hl:=hs _ hx' _ hx
   rwa[MvPolynomial.aeval_eq_eval,map_sub,MvPolynomial.eval_X,MvPolynomial.eval_C,
    sub_eq_zero] at hl
  exact he (h.values hz hy ((h' z hz).trans (h' y hy).symm))
 obtain⟨hd,hx,_⟩:=hr.aay
 obtain⟨a,ha,ha',q,hq,hq'⟩:=hδ.dQk (b:=b) h.constant h.unit
  h.char h.ae6 hm (by omega:b.d<r.x) hn (RingHom.mem_ker.mp hcheck)
 exact⟨F,inst,φ,rfl,⟨⟨δ,hδ,hm,hh,a,ha,ha',q,hq,hq'⟩⟩⟩
end
end
section
open Finset abk.Geometry abk.Protocol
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
 {M:aeH E Coord}{f:Family}{b:f.bom}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:bon}{W:Coord→ℕ}{l:ℕ}
variable{D:Ideal (MvPolynomial Coord E)}{G:Graph E}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 {i₀:Coord} [Infinite E]
namespace Graph
open MvPolynomial
def f27(r:bon)(m:ℕ):=((r.c+1:ℚ)/2)*((r.graph:ℚ)/2)^m
theorem f28(hr:r.Valid b.d)(m:ℕ):95000/2*(64000/2:ℚ)^m≤f27 r m:=by
 have hc:(95000:ℚ)≤r.c:=by exact_mod_cast hr.aay.2.2.2.1
 have hg:(64000:ℚ)≤r.graph:=by exact_mod_cast hr.aay.2.2.2.2.2.2.1
 exact mul_le_mul (by linarith) (pow_le_pow_left₀ (by norm_num) (by linarith) _)
  (by positivity) (by positivity)
theorem f26(hr:r.Valid b.d)(m:ℕ):1≤f27 r m:=
 le_trans (one_le_mul_of_one_le_of_one_le (by norm_num)
  (one_le_pow₀ (by norm_num))) (f28 hr m)
end Graph
end
end aaa
end
namespace aaa.Graph
theorem f29{d:ℕ}{r:bon}(hr:r.Valid d):
  ((r.c+1:ℚ)/2)*((r.graph:ℚ)/2)^2≤573680000000000/8:=by
 have hh:(r.c+1:ℚ)*r.graph*r.graph≤573680000000000:=by
  exact_mod_cast hr.af7.2.2.2.1
 linarith only[hh]
end aaa.Graph
noncomputable section
namespace aaa
section
open Polynomial Finset abk.Geometry abk.Protocol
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
 {M:aeH E Coord}{f:Family}{b:f.bom}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:bon}{W:Coord→ℕ}{l:ℕ}
variable{D:Ideal (MvPolynomial Coord E)}{G:Graph E}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 {i₀:Coord} [Infinite E]
theorem f25(hb:afT k d ι n)
  (g:dP4 φ b ι (ν Polynomial.X) (G.agt d) d n r.x)
  (h:afR f ι (ν Polynomial.X) d j₀ T 2 n)
  (hreg:∀z∈T,(G.agt d).Regular d (j₀ z))
  (hr:r.Valid b.d)(hx:G.Bounded s v₀)(hv:v₀≤5)
  (hB:B₀.S=four s)(hV:B₀.T=three v₀)(ha:2*s≤B₀.a)(hb':2*v₀≤B₀.b)
  (hG:G.eqn∈RingHom.ker φ)(hG':aeU k G.law)
  (hs:∀z∈T,j₀ z∈MvPolynomial.zeroLocus E (RingHom.ker φ))
  (hcut:∀I:Ideal (MvPolynomial Coord E),I.IsPrime→I≤RingHom.ker φ →
   G.eqn∈I→(G.agt d).bpv d b ι (ν Polynomial.X) n r.x∈I→dim I≤ m+1)
  (hm:dim (RingHom.ker φ)=m+1)(h₂:m=1∨m=2)
  {c:ℚ}(hc:95000/2*(64000/2:ℚ)^m≤c):
  Cap (load (RingHom.ker φ) T j₀ (fun _=>1)) (m+1)
   (c*coeff (B₀.aeX E) (RingHom.ker φ) (m+1)):=by
 letI:=((af4 φ).comp (afd E:k →+* E)).toAlgebra
 have hbase:∀c:k,af4 φ (afd E c)=algebraMap k F c:=fun _=>rfl
 have hseen:∀z∈T,afX φ (G.agt d) g.deriv (j₀ z):=
  fun z hz=>Graph.azj g.orbit hG (hs z hz) (hreg z hz).unit
 have hn:=hb.length
 have hx':=hr.aay.2.2.1
 have hg:=g.covered (afd E) hbase h rfl hreg hseen hs hx' (by omega)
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
 have hk:=g.ay2 hbase hι hb.deriv h.ae6 hb.char hr (by omega) hb.upper
  (hx.index d) hw hx.pos hG hG' hcut hm (e:=5/4*L) (by change L<5/4*L;linarith)
  (a:=(5/4*L)*2^(m+1)*((51000*v₀:ℕ):ℚ)^m/((m+1:ℕ):ℚ))
  (by rw[mul_div_cancel₀ _ (by positivity)])
 apply hg.mass hp hm (by omega) _ hk
 · refine f23 hx.pos hv hl h₂ ?_ hc
   refine Box.agk (by split<;>decide) ?_ ?_ hm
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
  rw[G.azb];exact(hreg z hz).unit
 rcases h₂ with rfl | rfl
 · exact agC hp hm (hs z hz) hG hsep
 exact⟨0,apC (hs z hz) hG hsep⟩
end
section
open Finset abk.Geometry abk.Protocol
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
 {M:aeH E Coord}{f:Family}{b:f.bom}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:bon}{W:Coord→ℕ}{l:ℕ}
variable{D:Ideal (MvPolynomial Coord E)}{G:Graph E}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 {i₀:Coord} [Infinite E]
namespace Graph
open MvPolynomial
section
structure f21(k:Type) [Field k] [Algebra (Polynomial k) E]
  {f:Family}(b:f.bom)(ι:K →+* E)(d:Derivation ℤ E E)
  (j:K→ Coord→E)(T:Finset K)(n:ℕ)(r:bon)(G:Graph E)
  (B:Box Coord)(s v:ℕ)(R:MvPolynomial Coord E):Prop where
 awu:afT k d ι n
 jet:afR f ι (algebraMap (Polynomial k) E Polynomial.X) d j T 2 n
 rate:r.Valid b.d
 aay:G.Bounded s v
 deg:s≤14
 index:v≤5
 azV:B.S=four s
 vert:B.T=three v
 left:2*s≤B.a
 right:2*v≤B.b
 regular:∀z∈T,(G.agt d).Regular d (j z)
 agI:∀z∈T,j z∈zeroLocus E (Ideal.span {R})
 prime:G.Component R
 short:aeU k G.law
namespace f21
variable(h:f21 k b ι d j₀ T n r G B₀ s v₀ R)
include h
theorem first:(G.agt d).Small B₀.S s:=by rw[h.azV];exact h.aay.agv d
theorem second:(G.agt d).Small B₀.T v₀:=by rw[h.vert];exact h.aay.index d
theorem length:2*r.x≤n:=by
 have hn:=h.awu.length
 have hx:=h.rate.aay.2.2.1
 omega
theorem curve:
  aeR (B₀.aeX E) (Ideal.span {R}) T j₀ (fun _=>1) 1 ((r.c+1:ℚ)/2):=by
 have hJ:=h.jet
 have H:=(G.agt d).afe h.regular hJ.init hJ.constant hJ.unit hJ.char hJ.ae6
  hJ.inside hJ.inj (by decide:0<2) h.first h.second h.left h.right
 have hh:=h.rate.aay
 have ht:=h.awu.length
 have hv:Set.InjOn (fun z=>eval (j₀ z) ((G.agt d).flow d 0)) (T:Set K):=
  by simpa only[aeH.flow,eval_X,agt] using hJ.values
 have hr:=H.dRH (I:=Ideal.span {R}) h.rate (by omega) (by omega) hv
 refine hr.mono ?_
 push_cast
 linarith
theorem singular{U:Finset K}(hu:U⊆T)
  (hD:Ideal.span {R}≤D)(hp:D.IsPrime)(hd:dim D=m+1)
  (hh:m=1∨m=2)(ht:1<U.card)
  (hs:∀z∈U,j₀ z∈zeroLocus E D)
  (htan:Tangent ((G.agt d).differential d) D)
  (hch:(G.agt d).bpv d b ι (ν Polynomial.X) n r.x∈D)
  (hcut:∀I:Ideal (MvPolynomial Coord E),I.IsPrime→I≤D →
   G.eqn∈I→(G.agt d).bpv d b ι (ν Polynomial.X) n r.x∈I→dim I≤ m+1):
  Cap (load D U j₀ (fun _=>1)) (m+1) (f27 r m*coeff (B₀.aeX E) D (m+1)):=by
 have hG:=hD (Ideal.mem_span_singleton.mpr h.prime.factor)
 have hJ:=h.jet.sub hu (le_refl 2)
 have hr (z:K) (hz:z∈U):=h.regular z (hu hz)
 have hv:(G.agt d).differential d (G.agt d).D-
   (G.agt d).D*(G.agt d).R∈D:=by
  rw[G.ayT,sub_right_comm,sub_self,zero_sub]
  exact D.neg_mem hG
 obtain⟨F,inst,φ,rfl,⟨g⟩⟩:=hJ.dRI (M:=G.agt d) rfl hr h.rate h.length hp ht hs htan hv hch
 exact f25 h.awu g hJ hr h.rate h.aay h.index h.azV h.vert h.left h.right
  hG h.short hs hcut hd hh (f28 h.rate m)
theorem agK[CharP E 2130706433]
  (hf:(G.agt d).bpv d b ι (ν Polynomial.X) n r.x∉Ideal.span {R}):
  aeR (B₀.aeX E) (Ideal.span {R}) T j₀ (fun _=>1) 2 (f27 r 1):=by
 intro D hD hp hd
 rw[←agp]
 let U:=agn D T j₀
 have hu:U⊆T:=ago
 have hs (z:K) (hz:z∈U):j₀ z∈zeroLocus E D:=(agr.mp hz).2
 by_cases ht:U.card≤1
 · exact agq hd (le_trans (by exact_mod_cast ht) (f26 h.rate 1))
 obtain⟨z,hz⟩:=card_pos.mp (show 0<U.card by omega)
 have hA:G.A∉D:=by
  intro hA
  have he:=hs z hz _ hA
  rw[aeval_eq_eval] at he
  exact(h.regular z (hu hz)).unit he
 have hG:=hD (Ideal.mem_span_singleton.mpr h.prime.factor)
 by_contra hh
 have hb:afQ B₀ D U j₀ s v₀ 2 ((r.c+1:ℚ)/2) r.graph:=by
  refine⟨hp,hd,hs,by decide,h.left,h.right,by positivity,(h.curve.restrict hD).sub hu,?_⟩
  simpa[f27,U] using hh
 obtain⟨htan,hch⟩:=h.aay.f3c h.azV h.vert h.deg (p:=2130706433) Dp
  hb h.rate h.length (h.jet.sub hu (le_refl 2)) (fun z hz=>h.regular z (hu hz)) hG hA
  ⟨_,Ideal.isPrime_span_singleton_of_prime h.prime.prime,hD,Ideal.mem_span_singleton.mpr h.prime.factor,hf⟩
 apply hh
 apply h.singular (m:=1) hu hD hp hd (Or.inl rfl) (by omega) hs htan hch
 intro I hi hi' hg hF
 exact axv h.prime.prime (h.prime.minimal I hi (fun e=>hA (hi' e)) hg) hf hF
end f21
end
section
namespace f21
variable(h:f21 k b ι d j₀ T n r G B₀ s v₀ R)
include h
theorem dim_eq:dim (Ideal.span {R})=3:=by
 have hd:=natDegree_affineHilbertPolynomial_span_singleton_add_one h.prime.prime.ne_zero
  (Ideal.isPrime_span_singleton_of_prime h.prime.prime).ne_top
 rw[Nat.card_eq_fintype_card,Fintype.card_fin] at hd
 exact Nat.succ.inj hd
theorem volume[CharP E 2130706433]:
  Cap (load (Ideal.span {R}) T j₀ (fun _=>1)) 3
   (f27 r 2*coeff (B₀.aeX E) (Ideal.span {R}) 3):=by
 have hp:=Ideal.isPrime_span_singleton_of_prime h.prime.prime
 by_cases ht:T.card≤1
 · exact agq h.dim_eq (le_trans (by exact_mod_cast ht) (f26 h.rate 2))
 by_cases hf:(G.agt d).bpv d b ι (ν Polynomial.X) n r.x∈Ideal.span {R}
 · apply h.singular (m:=2) (Subset.refl T) le_rfl hp h.dim_eq (Or.inr rfl)
    (by omega) h.agI (h.prime.fixed d) hf
   intro I hi _ he _
   have hh:G.eqn≠0:=by
    intro hh
    apply h.prime.unit
    rw[←G.azb,hh,map_zero];exact Ideal.zero_mem _
   exact axu hi hh he
 have hh:=h.agK hf
 obtain⟨hd,hx,_⟩:=h.rate.aay
 have h':b.d≤r.x:=hd.trans (le_trans Dp hx)
 have hfee:af2 B₀ s v₀ ((G.agt d).bpv d b ι (ν Polynomial.X) n r.x) (r.wt b.d):=
  ⟨h.first.bpv _ _ _ _ h' h.length,h.second.bpv _ _ _ _ h' h.length⟩
 have hw:18880<r.x:=by omega
 have hc:=h.rate.af7.2.1
 generalize hδ:(18880:ℕ)=δ₁ at hw hc
 have hcheck:=h.jet.bpv h.regular rfl b hδ hw.le h.length
 have hs:f27 r 1*((r.wt b.d:ℚ)/2)≤ ↑(r.x-δ₁:ℕ)*f27 r 2:=by
  have h₀:f27 r 2=f27 r 1*((r.graph:ℚ)/2):=by unfold f27;ring
  rw[h₀,mul_left_comm (↑(r.x-δ₁:ℕ):ℚ)]
  apply mul_le_mul_of_nonneg_left _ (le_trans zero_le_one (f26 h.rate 1))
  rw[←mul_div_assoc,←Nat.cast_mul]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (by rw[mul_comm];omega))
   (by norm_num)
 exact hh.uniform (d:=3) (l:=r.x-δ₁) (le_trans zero_le_one (f26 h.rate 1)) Dp
  le_rfl hp h.dim_eq hf (hfee.allowed (by decide:0<2) h.left h.right)
  (fun z hz=>Ideal.mem_sup_right (hcheck _ hz)) (by omega) hs
theorem count[CharP E 2130706433]:
  (T.card:ℚ)≤573680000000000/8*coeff (B₀.aeX E) (Ideal.span {R}) 3*6:=by
 apply le_trans (apS (d:=3) (by simp) h.agI h.volume)
 rw[show Nat.factorial 3=6 by decide,Nat.cast_ofNat]
 exact mul_le_mul_of_nonneg_right
  (mul_le_mul_of_nonneg_right (f29 h.rate) (amq h.dim_eq.le)) (by norm_num)
end f21
end
section
open aae
theorem f3a[CharP E 2130706433]
  (hp:afT k d ι n)
  (hj:afR f ι (ν Polynomial.X) d j₀ T 3 n)
  (hr:r.Valid b.d)(hb:G.Bounded s v₀)(hs:s≤14)(hv:v₀≤5)
  (he:∀z∈T,eval (j₀ z) G.law=0)
  (ha:∀z∈T,eval (j₀ z) G.A≠0)
  (hshort:aeU k G.law)
  (h₁:aBn s v₀≤e)
  (h₂:G.a≠0→3≤v₀→aBR s v₀≤e):
  (T.card:ℚ)≤573680000000000*e:=by
 rcases T.eq_empty_or_nonempty with ht|⟨z,hz⟩
 · have h₀:(v₀:ℚ)≤ s:=by exact_mod_cast hb.wide
   have hn:0≤e:=le_trans (by
    unfold aBn
    linarith only[mul_le_mul_of_nonneg_right h₀ (sq_nonneg (v₀:ℚ)),
     (show(0:ℚ)≤(v₀:ℚ)^3 by positivity)]) h₁
   rw[ht,card_empty,Nat.cast_zero]
   positivity
 have hd:∀y∈T,eval (G.point (j₀ y)) G.A≠0:=by
  intro y hy
  rw[G.keep G.lower];exact ha y hy
 obtain⟨R,hR⟩:=component (G.ayW (he _ hz)) (hd _ hz)
 let B₀:=an9 s v₀ hb.pos hb.wide
 have hh:aBd B₀ s v₀:=⟨hb.wide,hb.pos,rfl,rfl,rfl,rfl⟩
 have hc:f21 k b ι d (G.point ∘ j₀) T n r G B₀ s v₀ R:=
  ⟨hp,G.jet hj,hr,hb,hs,hv,rfl,rfl,le_rfl,le_rfl,
   fun y hy=>G.regular (hj.aeW _ hy) (he _ hy) (ha _ hy),
   fun y hy=>hR.agI (G.ayW (he _ hy)) (hd _ hy),hR,hshort⟩
 have hl:coeff (B₀.aeX E) (Ideal.span {R}) 3*6/8≤e:=by
  by_cases hx:G.a=0
  · exact(hh.aBp hR hx).trans h₁
  exact(hh.aBT hR hb (hb.high hx)).trans (h₂ hx (hb.high hx))
 linarith only[hc.count,hl]
end
end Graph
section
namespace aae.Model
open MvPolynomial
variable{a₀ c₀:ℚ}
end aae.Model
end
end
end aaa
end
noncomputable section
namespace aaa.aeP
open MvPolynomial Finset Module abk.Geometry abk.agR aae abk.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{b u i j m n a w q r t z l v:ℕ}
 {f:Family}{T S:Finset K}{y:K→ Coord→E}{e:K→ℕ}
 {A C₀ σ s:ℚ}
local notation "ν" => algebraMap (Polynomial k) E
namespace Full
variable(h:Full f y H b u T)
include h
end Full
end aaa.aeP
end
end
section
noncomputable section
namespace aaa
open Polynomial Finset abk.Geometry abk.Protocol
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
 {M:aeH E Coord}{f:Family}{b:f.bom}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:bon}{W:Coord→ℕ}{l:ℕ}
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 [Infinite E]
theorem f20.closed(h:f20 D T b ι (ν Polynomial.X) d j₀ n r B₀ l s v₀ R)
  (hι:ι=(afd E).comp κ₀)(hd:afS k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hv:0<v₀)(hl:l≤49584)(h3:3∣l)(hi:B₀.T=Fin.val)
  (ha:∀i,l*v₀*B₀.S i≤B₀.a)(hb:l*v₀≤B₀.b)
  (hR:aeU k R)
  (hcut:afO k D ((agF d R).bpv d b ι (ν Polynomial.X) n r.x) 1):
  False:=by
 have hc:=hr.aay.2.2.2.1
 have ht:=hr.aay.2.2.2.2.2.1
 obtain⟨F,inst,φ,rfl,⟨g⟩⟩:=h.agB hr (by omega) (by omega) (by omega)
 letI:=((af4 φ).comp (afd E:k →+* E)).toAlgebra
 have hbase:∀c:k,af4 φ (afd E c)=algebraMap k F c:=fun _=>rfl
 have hs:∀z∈T,afX φ (agF d R) g.deriv (j₀ z):=by
  intro z _ A _ _ he
  exact agw fun i=>he i (g.orbit.lower i)
 have hg:=g.covered (afd E) hbase h.jets rfl h.regular hs h.agl.agI
  hr.aay.2.2.1 (by omega)
 let L:=(MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff
 have hp:0<L:=MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos h.agl.prime.ne_top
 have hu:Cap (af9 k g.A g.B) 2 (204000*v₀*L):=by
  refine g.agG hbase hι hd h.jets.ae6 hchar hr hn hn' h.speed₂
   (fun i hi'=>by rw[hi];omega) hv h.law hR hcut h.agl.dim_eq
   (e:=2*L) (by change L<2*L;linarith) ?_
  push_cast
  apply le_of_eq
  ring
 have he (z:K) (hz:z∈T):∃t,afW (RingHom.ker φ) (j₀ z) 2 t:=by
  apply agC h.agl.prime h.agl.dim_eq (h.agl.agI z hz) h.law
  have hi':=(h.regular z hz).unit
  change MvPolynomial.eval (j₀ z) (MvPolynomial.pderiv 3 R*MvPolynomial.pderiv 3 R)≠0 at hi'
  rw[map_mul] at hi'
  exact left_ne_zero_of_mul hi'
 have hm:=hg.mass h.agl.prime h.agl.dim_eq (by decide) he hu
  (b:=30000000*v₀*L) (by
   norm_num[Nat.factorial]
   linarith only[show 0<(v₀:ℚ)*L by positivity])
 apply h.agl.agd
 refine af5 hm (fun _=>le_rfl) ?_
 have hl':=h.agl.scale
 obtain⟨q,hq⟩:=h3
 have hq':0<q:=by omega
 apply azi _ _ _ q _ _ _ hc ht hl' hq hv hp
 apply Box.agk (by positivity) _ _ h.agl.dim_eq
 · exact fun i=>(Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega:q≤l))).trans (ha i)
 · intro i
   rw[hi,mul_comm (q*v₀)]
   refine(Nat.mul_le_mul_right _ (show i.val≤3 by omega)).trans ?_
   rwa[←mul_assoc,←hq]
end aaa
end
end
section
noncomputable section
namespace aaa
section
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {n b s v l w p:ℕ}{Q:MvPolynomial Coord E}{x:Coord→E}{i:Coord}
 {f:Family}{ι:K →+* E}{u:E}{j:K→ Coord→E}
 {T S:Finset K}{B:Box Coord}{r:bon}{basis:f.bom}
 {P:Ideal (MvPolynomial Coord E)}
section
variable{R:MvPolynomial Coord E}{c:ℚ}
theorem afR.f3H[CharP E p][Infinite E]
  (h:afR f ι u d j T 3 n)(hs:af0 B l s v)
  (hr:r.Valid basis.d)(hn:2*r.x≤n)(hp:18700<p)
  (hQ:Law Q 3 b w)(hb:2*(b-1)≤ s)(hw:2*(w-3)+1≤v)
  (ha:∀z∈T,eval (j z) (pderiv 3 Q)≠0)
  (hH:Q∈P)(hH':pderiv 3 Q∉P)(bmax:b≤251)
  (hR:R∈P)(hR':Prime R)(hR'':R.totalDegree≤251)
  (haux:∃F,F∉Ideal.span {R}∧F.totalDegree≤7652 ∧
   ∀z∈T,eval (j z) F=0)
  (ht:afQ B P T j s v l ((r.c+1:ℚ)/l) r.agK):
  f20 P T basis ι u d j n r B l s v Q:=by
 have h₁:(agF d Q).Small B.S s:=by rw[hs.first];exact hQ.first hs.agv hb
 have h₂:(agF d Q).Small B.T v:=by rw[hs.second];exact hQ.second hw
 have hv (z:K) (hz:z∈T):(agF d Q).Regular d (j z):=
  (h.aeW z hz).agj (by rw[←aeval_eq_eval];exact ht.agI z hz Q hH) (ha z hz)
 exact⟨ht,h,hH,hH',hv,h₁,h₂,ht.avv hs hp hr.aay.2.2.2.2.2.1
  hQ hb hw h.aeW ha hH hH' bmax hR hR' hR'' haux,
  ht.ajH hr hn h hv rfl h₁ h₂⟩
end
section
theorem bon.Valid.avI{m:ℕ}(h:r.Valid m):
  ((r.c+1:ℚ)/l)*(r.agK/l)≤7770000000/(l:ℚ)^2:=
 by
  have hk:0≤((r.c+1:ℚ)/l)*(1/l):=by positivity
  exact(le_add_of_nonneg_right hk).trans h.avJ
end
section
theorem afR.f3G[CharP E p][Infinite E]
  (h:afR f ι u d j T 3 n)(hs:af0 B l s v)
  (hr:r.Valid basis.d)(hn:2*r.x≤n)(hn':2*r.beta≤n)
  (hl:l≤r.c)(hp:18700<p)
  (hQ:Law Q 3 b w)(hb:2*(b-1)≤ s)(hw:2*(w-3)+1≤v)
  (hi:3∈Q.vars)(bmax:b≤251)(hq:Prime Q)
  (haux:∃F,F∉Ideal.span {Q}∧F.totalDegree≤7652∧ ∀z∈T,eval (j z) F=0)
  (hex:∀P,Q∈P→ ∀S⊆T, ∀F,Derived d Q F →
   f20 P S basis ι u d j n r B l s v F→False):
  aeR (B.aeX E) (Ideal.span {Q}) T j (fun _=>1) 2 (7770000000/(l:ℚ)^2):=by
 intro P hP hprime hdim
 let U:=agn P T j
 let C:=(r.c+1:ℚ)/l
 let A:=C*((r.agK:ℚ)/l)
 let M:=coeff (B.aeX E) P 2
 have hm:0≤M:=amq hdim.le
 have hC:0≤C:=by unfold C;positivity
 have hU:U⊆T:=ago
 have hv (z:K) (hz:z∈U):j z∈zeroLocus E P:=(agr.mp hz).2
 have hj:=h.sub hU (le_refl 3)
 have hc:=((hj.boq hQ hi (by omega:b<p) hs hb hw hr hn' hl).restrict hP)
 have hbase:=hP (Ideal.mem_span_singleton_self Q)
 rw[←agp]
 by_cases hh:Cap (load P U j (fun _=>1)) 2 (A*M)
 · exact af5 hh (fun _=>le_rfl) (mul_le_mul_of_nonneg_right hr.avI hm)
 have he:afQ B P U j s v l C r.agK:=
  ⟨hprime,hdim,hv,hs.pos,hs.horizontal,hs.vertical,hC,hc,hh⟩
 have hR:49584≤r.agK:=hr.aay.2.2.2.2.2.1
 obtain⟨F,a,hf,hf',hder,hmem,hunk⟩:=
  he.full hs hj.aeW (by omega) hQ hi (by omega:b<p) hbase
 let S:=U.filter (fun z=>eval (j z) (pderiv 3 F)≠0)
 have hS:S⊆U:=filter_subset _ _
 have hwt:2*(a-3)+1≤v:=by omega
 have ha:Cap (load P S j (fun _=>1)) 2 (A*M):=by
  by_contra h'
  have he':afQ B P S j s v l C r.agK:=
   ⟨hprime,hdim,fun z hz=>hv z (hS hz),hs.pos,hs.horizontal,hs.vertical,
    hC,hc.sub hS,h'⟩
  obtain⟨G,hg,hg',hg''⟩:=haux
  apply hex P hbase S (Subset.trans hS hU) F hder
  exact(hj.sub hS (le_refl 3)).f3H hs hr hn hp hf hb hwt
   (fun z hz=>(mem_filter.mp hz).2) hmem hunk bmax hbase hq (hQ.agv.trans bmax)
   ⟨G,hg,hg',fun z hz=>hg'' z (hU (hS hz))⟩ he'
 have ht:=hc.discard (d:=2) hC (by decide) le_rfl hprime hdim hunk
  (hf.allowed hs hb hwt) (a:=A) ha
 exact af5 ht (fun _=>le_rfl) (mul_le_mul_of_nonneg_right hr.avJ hm)
end
end
section
section
open MvPolynomial Finset abk.Geometry abk.Protocol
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
 {M:aeH E Coord}{f:Family}{b:f.bom}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:bon}{W:Coord→ℕ}{l:ℕ}
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{Z₀:MvPolynomial Coord (Polynomial k)}{w₀ h₀:ℕ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀ b₀:ℕ}
 [Infinite E]
theorem afR.dPS[CharP E 2130706433]
  (h:afR f ι (ν Polynomial.X) d j₀ T 3 n)(hs:af0 B₀ l s v₀)
  (hι:ι=(afd E).comp κ₀)(hd:afS k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hl:l≤49584)(h3:3∣l)(ha:l*v₀≤B₀.a)
  (hQ:Law R 3 b₀ w₀)(hb:2*(b₀-1)≤ s)(hw:2*(w₀-3)+1≤v₀)
  (hi:3∈R.vars)(bmax:b₀≤251)(hq:Prime R)
  (hR:ayJ k h₀ R)(h₀':h₀≤1100000000)
  (haux:∃F,F∉Ideal.span {R}∧F.totalDegree≤7652∧aeU k F ∧
   ∀z∈T,eval (j₀ z) F=0):
  aeR (B₀.aeX E) (Ideal.span {R}) T j₀ (fun _=>1) 2 (7770000000/(l:ℚ)^2):=by
 obtain⟨F,hF,hF',hS,hFs⟩:=haux
 have hβ:=hr.aay.2.2.2.2.2.2.2.2.2.1
 have hc:=hr.aay.2.2.2.1
 have ht:=hr.aay.2.2.2.2.2.1
 refine h.f3G hs hr (by omega) (by omega) (by omega) (p:=2130706433)
  (by decide) hQ hb hw hi bmax hq ⟨F,hF,hF',hFs⟩ ?_
 intro P hP T' hT R' hder he
 have hmem:F∈P:=he.agl.contains (hs.avy F)
  (t:=1) (by decide) (by omega)
  (fun z hz=>afF.mpr (by rw[aeval_eq_eval];exact hFs _ (hT hz)))
 refine he.closed hι hd hchar hr hn hn' hs.index hl h3 hs.second ?_ hs.vertical
  (hder.short hd hR h₀' (hQ.agv.trans bmax))
  (af8 hP (hR.short h₀' (hQ.agv.trans bmax)) hq hF hmem (Or.inl hS))
 · intro i
   rwa[hs.first,mul_one]
end
section
open Finset abk.Geometry abk.Protocol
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
 {M:aeH E Coord}{f:Family}{b:f.bom}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:bon}{W:Coord→ℕ}{l:ℕ}
variable{D:Ideal (MvPolynomial Coord E)}{G:Graph E}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 {i₀:Coord} [Infinite E]
namespace aae
open MvPolynomial
variable{b₀ u₀:ℕ}{w₀:K→ℕ}{a₀:ℚ}
 [CharP E 2130706433]
namespace aB3
variable(h:aB3 B₀ R b₀ u₀ s v₀ l)
include h
theorem dPS(hr:r.Valid b.d)
  (hp:afT k d ι n)
  (hj:afR f ι (ν Polynomial.X) d j₀ T 3 n)
  (hR:ayJ k m R)(hm:m≤1100000000)
  (haux:∃F,F∉Ideal.span {R}∧F.totalDegree≤7652∧aeU k F ∧
   ∀z∈T,eval (j₀ z) F=0):
  aeR (B₀.aeX E) (Ideal.span {R}) T j₀ (fun _=>1) 2 (7770000000/(l:ℚ)^2):=by
 obtain⟨κ₀,hι⟩:=hp.inclusion
 have hn:=hp.length
 have hx:=hr.aay.2.2.1
 exact hj.dPS h.speed hι hp.deriv hp.char hr
  (by omega) hp.upper h.scale h.auB (h.speed.vertical.trans h.agE.flat.le)
  h.law h.deg h.aCo h.active h.small h.prime hR hm haux
end aB3
end aae
end
end
end aaa
end
end
section
noncomputable section
namespace aaa.adH.Tilt.nwk.nyj
open aaa.adI Finset Module
open scoped Classical
variable{k ι:Type} [Field k]
theorem nws:Tilt.aav 334 145 33 65 67 420 248=1472081430+bgQ.correction 334 145 65 248:=by
 have hg:nwM 334 145 33 65 67 59 248:=
  ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
   by decide,by decide,by decide,by decide⟩
 have hr:Rim 334 145 33 65 67 248:=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
 have hbill:=nwO (c:=1472081430) (C:=131254003) hg hr Dp Dp Dp
  Kq Kq
 rw[show 334+145-59=420 from rfl] at hbill
 exact hbill
theorem nwQ:Tilt.volume 334 145 33 65 67 420 132167 (248*178276)=385459464726154:=
 nwP Dp Dp Dp Kq
theorem nwt:Tilt.aav 334 145 34 64 68 420 248=1487974662+bgQ.correction 334 145 64 248:=by
 have hg:nwM 334 145 34 64 68 59 248:=
  ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
   by decide,by decide,by decide,by decide⟩
 have hr:Rim 334 145 34 64 68 248:=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
 have hbill:=nwO (c:=1487974662) (C:=122789947) hg hr Dp Dp Dp
  Kq Kq
 rw[show 334+145-59=420 from rfl] at hbill
 exact hbill
theorem nwT:Tilt.volume 334 145 34 64 68 420 132167 (248*178276)=389700788881467:=
 nwP Dp Dp Dp Kq
theorem nwu:Tilt.aav 334 145 33 64 67 420 248=1471299505+bgQ.correction 334 145 64 248:=by
 have hg:nwM 334 145 33 64 67 59 248:=
  ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
   by decide,by decide,by decide,by decide⟩
 have hr:Rim 334 145 33 64 67 248:=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
 have hbill:=nwO (c:=1471299505) (C:=129612272) hg hr Dp Dp Dp
  Kq Kq
 rw[show 334+145-59=420 from rfl] at hbill
 exact hbill
theorem nwV:Tilt.volume 334 145 33 64 67 420 132167 (248*178276)=385253720543524:=
 nwP Dp Dp Dp Kq
theorem nwv:Tilt.aav 334 145 35 63 70 420 248=1516347491+bgQ.correction 334 145 63 248:=by
 have hg:nwM 334 145 35 63 70 59 248:=
  ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
   by decide,by decide,by decide,by decide⟩
 have hr:Rim 334 145 35 63 70 248:=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
 have hbill:=nwO (c:=1516347491) (C:=100004699) hg hr Dp Dp Dp
  Kq Kq
 rw[show 334+145-59=420 from rfl] at hbill
 exact hbill
theorem nwX:Tilt.volume 334 145 35 63 70 420 132167 (248*178276)=397259321382455:=
 nwP Dp Dp Dp Kq
theorem nww:Tilt.aav 334 145 34 63 68 420 248=1486583992+bgQ.correction 334 145 63 248:=by
 have hg:nwM 334 145 34 63 68 59 248:=
  ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
   by decide,by decide,by decide,by decide⟩
 have hr:Rim 334 145 34 63 68 248:=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
 have hbill:=nwO (c:=1486583992) (C:=121137387) hg hr Dp Dp Dp
  Kq Kq
 rw[show 334+145-59=420 from rfl] at hbill
 exact hbill
theorem nwZ:Tilt.volume 334 145 34 63 68 420 132167 (248*178276)=389333724784942:=
 nwP Dp Dp Dp Kq
theorem nxq:Tilt.aav 334 145 36 61 72 420 248=1536696130+bgQ.correction 334 145 61 248:=by
 have hg:nwM 334 145 36 61 72 59 248:=
  ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
   by decide,by decide,by decide,by decide⟩
 have hr:Rim 334 145 36 61 72 248:=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
 have hbill:=nwO (c:=1536696130) (C:=78905034) hg hr Dp Dp Dp
  Kq Kq
 rw[show 334+145-59=420 from rfl] at hbill
 exact hbill
theorem nxI:Tilt.volume 334 145 36 61 72 420 132167 (248*178276)=402671181567627:=
 nwP Dp Dp Dp Kq
theorem nxr:Tilt.aav 334 145 35 61 70 420 248=1511227041+bgQ.correction 334 145 61 248:=by
 have hg:nwM 334 145 35 61 70 59 248:=
  ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
   by decide,by decide,by decide,by decide⟩
 have hr:Rim 334 145 35 61 70 248:=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
 have hbill:=nwO (c:=1511227041) (C:=96898193) hg hr Dp Dp Dp
  Kq Kq
 rw[show 334+145-59=420 from rfl] at hbill
 exact hbill
theorem nxK:Tilt.volume 334 145 35 61 70 420 132167 (248*178276)=395902285651117:=
 nwP Dp Dp Dp Kq
theorem nxs:Tilt.aav 334 145 36 60 73 420 248=1543968995+bgQ.correction 334 145 60 248:=by
 have hg:nwM 334 145 36 60 73 59 248:=
  ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
   by decide,by decide,by decide,by decide⟩
 have hr:Rim 334 145 36 60 73 248:=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
 have hbill:=nwO (c:=1543968995) (C:=66306669) hg hr Dp Dp Dp
  Kq Kq
 rw[show 334+145-59=420 from rfl] at hbill
 exact hbill
theorem nxM:Tilt.volume 334 145 36 60 73 420 132167 (248*178276)=404598246456124:=
 nwP Dp Dp Dp Kq
theorem nxt:Tilt.aav 334 145 36 60 72 420 248=1532821716+bgQ.correction 334 145 60 248:=by
 have hg:nwM 334 145 36 60 72 59 248:=
  ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
   by decide,by decide,by decide,by decide⟩
 have hr:Rim 334 145 36 60 72 248:=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
 have hbill:=nwO (c:=1532821716) (C:=77453948) hg hr Dp Dp Dp
  Kq Kq
 rw[show 334+145-59=420 from rfl] at hbill
 exact hbill
theorem nxO:Tilt.volume 334 145 36 60 72 420 132167 (248*178276)=401640848212702:=
 nwP Dp Dp Dp Kq
theorem nxu:Tilt.aav 334 145 40 59 81 420 248=1602977840+bgQ.correction 334 145 59 248:=by
 have hg:nwM 334 145 40 59 81 59 248:=
  ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
   by decide,by decide,by decide,by decide⟩
 have hr:Rim 334 145 40 59 81 248:=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
 have hbill:=nwO (c:=1602977840) (C:=21049361) hg hr Dp Dp Dp
  Kq Kq
 rw[show 334+145-59=420 from rfl] at hbill
 exact hbill
theorem nxQ:Tilt.volume 334 145 40 59 81 420 132167 (248*178276)=420157197825309:=
 nwP Dp Dp Dp Kq
theorem nxp:Tilt.aav 334 145 36 59 73 420 248=1539201141+bgQ.correction 334 145 59 248:=by
 have hg:nwM 334 145 36 59 73 59 248:=
  ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
   by decide,by decide,by decide,by decide⟩
 have hr:Rim 334 145 36 59 73 248:=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
 have hbill:=nwO (c:=1539201141) (C:=64845677) hg hr Dp Dp Dp
  Kq Kq
 rw[show 334+145-59=420 from rfl] at hbill
 exact hbill
theorem nxG:Tilt.volume 334 145 36 59 73 420 132167 (248*178276)=403327241410996:=
 nwP Dp Dp Dp Kq
def nwB:nwn:=base 33 65 67 Dp
theorem nwp:aav 334 145 nwB 420 248=1472081430:=by
 have hc:248+145≤334+65+1:=by decide
 rw[nwB,nwo,nws,nwA hc,Nat.add_zero]
theorem nwK:volume 334 145 nwB 420 132167 (248*178276)=385459464726154:=by
 rw[nwB,nyk,nwQ]
def nwC:nwn:=plus nwB 34 64 68 Dp Dp Dp Dp
theorem nwq:aav 334 145 nwC 420 248=1488756587:=by
 exact nwx nwB nwC 34 64 68 33 67
  Dp Dp Dp Dp rfl rfl rfl
  nwp nwt nwu Kq
theorem nwL:volume 334 145 nwC 420 132167 (248*178276)=389906533064097:=by
 exact nyl nwB nwC 34 64 68 33 67
  Dp Dp Dp Dp rfl rfl rfl
  nwK nwT nwV Kq
def nwD:nwn:=plus nwC 35 63 70 Dp Dp Dp Dp
theorem nwr:aav 334 145 nwD 420 248=1518520086:=by
 exact nwx nwC nwD 35 63 70 34 68
  Dp Dp Dp Dp rfl rfl rfl
  nwq nwv nww Kq
theorem bhR:volume 334 145 nwD 420 132167 (248*178276)=397832129661610:=by
 exact nyl nwC nwD 35 63 70 34 68
  Dp Dp Dp Dp rfl rfl rfl
  nwL nwX nwZ Kq
def nxv:nwn:=plus nwD 36 61 72 Dp Dp Dp Dp
theorem nxm:aav 334 145 nxv 420 248=1543989175:=by
 exact nwx nwD nxv 36 61 72 35 70
  Dp Dp Dp Dp rfl rfl rfl
  nwr nxq nxr Kq
theorem bhS:volume 334 145 nxv 420 132167 (248*178276)=404601025578120:=by
 exact nyl nwD nxv 36 61 72 35 70
  Dp Dp Dp Dp rfl rfl rfl
  bhR nxI nxK Kq
def nxw:nwn:=plus nxv 36 60 73 Dp Dp Dp Dp
theorem nxn:aav 334 145 nxw 420 248=1555136454:=by
 exact nwx nxv nxw 36 60 73 36 72
  Dp Dp Dp Dp rfl rfl rfl
  nxm nxs nxt Kq
theorem nxE:volume 334 145 nxw 420 132167 (248*178276)=407558423821542:=by
 exact nyl nxv nxw 36 60 73 36 72
  Dp Dp Dp Dp rfl rfl rfl
  bhS nxM nxO Kq
def nxx:nwn:=plus nxw 40 59 81 Dp Dp Dp Dp
theorem nxo:aav 334 145 nxx 420 248=1618913153:=by
 exact nwx nxw nxx 40 59 81 36 73
  Dp Dp Dp Dp rfl rfl rfl
  nxn nxu nxp Kq
theorem nxF:volume 334 145 nxx 420 132167 (248*178276)=424388380235855:=by
 exact nyl nxw nxx 40 59 81 36 73
  Dp Dp Dp Dp rfl rfl rfl
  nxE nxQ nxG Kq
end aaa.adH.Tilt.nwk.nyj
end
end
section
noncomputable section
namespace aaa.adH.Tilt.nwk
open aaa.adI abk.Geometry.anM MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
variable{ι k:Type} [Field k]{l:ℕ}{cutFrame:nwn}
theorem nyp[Fintype ι](pin msg:ι→k)(hz:cutFrame.nxl≤l)
  (a w L m d n:ℕ):
  volume a w cutFrame L d n≤Fintype.card ι*aav a w cutFrame L m +
   finrank k ↥(hLa k a w cutFrame L d n⊓aHu pin msg m a w l d n):=by
 rw[show volume a w cutFrame L d n=finrank k (hLa k a w cutFrame L d n)
  from (aG6 ..).symm]
 refine(aHb (P:=fun i=>Image (pin i) m) (V:=hLa k a w cutFrame L d n)
  (W:=hLa k a w cutFrame L d n⊓aHu pin msg m a w l d n) (fun i=>aFD (pin i) (msg i) m)
  (fun _ hF he=>⟨hF,aGp.mpr
   ⟨hLd hz hF,fun i=>aFE.mp (LinearMap.mem_ker.mpr (he i))⟩⟩)).trans ?_
 apply Nat.add_le_add_right
 rw[←card_univ,←smul_eq_mul,←sum_const]
 exact sum_le_sum fun i _=>
  (Submodule.finrank_mono (hLb ..)).trans (bgc ..)
end aaa.adH.Tilt.nwk
end
noncomputable section
namespace aaa.adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
open adH.Tilt.nwk
def nyn(i:Coord):=i.val-1
theorem nyo(x:Shape):Finsupp.weight nyn x=x 2+2*x 3:=by
 rw[Finsupp.weight_eq_sum]
 simp[smul_eq_mul,nyn,Fin.sum_univ_succ]
<;>omega
variable{k ι:Type} [Field k][Fintype ι]
/-- A joint form for arbitrary received values on 262144 sites. -/
theorem nym(pin msg:ι→k)(hi:Fintype.card ι=262144):
  ∃F:ahI k,F≠0∧F.totalDegree≤334∧Raw.index F≤145 ∧
   abo nyn 81 F∧altitude 132167 F<248*178276∧accepts pin msg 248 F:=by
 have h:=nyp (cutFrame:=nyj.nxx) (l:=145) pin msg (by decide)
  334 145 420 248 132167 (248*178276)
 have hvol:volume 334 145 nyj.nxx 420 132167 (248*178276)=424388380235855:=nyj.nxF
 rw[hi,hvol,nyj.nxo] at h
 have hpos:∃F∈(hLa k 334 145 nyj.nxx 420 132167 (248*178276)⊓aHu pin msg 248 334 145 145 132167 (248*178276)),F≠0:=by
  by_contra! hn
  have he:(hLa k 334 145 nyj.nxx 420 132167 (248*178276)⊓aHu pin msg 248 334 145 145 132167 (248*178276))= ⊥ :=
   eq_bot_iff.mpr fun F hF=>(Submodule.mem_bot _).mpr (hn F hF)
  rw[he,finrank_bot] at h
  omega
 obtain⟨F,hF,hn⟩:=hpos
 obtain⟨h₁,h₂⟩:=aGp.mp hF.2
 obtain⟨h₃,h₄⟩:=(aGA (by decide:0<248*178276)).mp h₁
 refine⟨F,hn,(aF7.mp h₃).1,(aF7.mp h₃).2,?_,h₄,h₂⟩
 intro x hx
 rw[nyo]
 exact(nyj.nxx.outer _ _ (adH.Tilt.nwk.afH.mp (aG7.mp hF.1 x hx).1).2.2.1).2
variable[CharP k 2130706433]
variable(E:Type)[Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
/-- The same form works for every polynomial of degree at most 131071+1096
with at least 178276 agreements, independently of the number of labels. -/
theorem ndr(pin msg:ι→k)(hi:Fintype.card ι=262144)(inj:Function.Injective pin):
  ∃F:ahI k,F≠0∧F.totalDegree≤334∧Raw.index F≤145 ∧
   abo nyn 81 F∧altitude 132167 F<248*178276∧accepts pin msg 248 F ∧
   ∀(P:Polynomial k) (J:Finset ι),P.natDegree≤132167 →
    178276≤J.card→(∀i∈J,P.eval (pin i)=msg i) →
    eval (point E P) (toE F)=0:=by
 obtain⟨F,hF,hb,hw,he,ht,ha⟩:=nym pin msg hi
 refine⟨F,hF,hb,hw,he,ht,ha,?_⟩
 intro P J hp hc hx
 obtain⟨T,hsub,hn⟩:=Finset.exists_subset_card_eq hc
 rw[←aeval_eq_eval, ←afF]
 exact aJA (j:=0) (g:=46109) inj hp hn (fun i hi=>hx i (hsub hi))
  (by rw[mul_zero,add_zero,hn];exact ht) ha
end aaa.adI
end
end
section
noncomputable section
namespace aaa.adI.bF4
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae ProximityPrize.Benchmark abk.Protocol
open scoped Classical Pointwise
def Quote(rate b u a w n:ℕ):=
 rate*aaq.mv b u (ajL b u) a w<720*n
instance {rate b u a w n:ℕ}:Decidable (Quote rate b u a w n):=by
 unfold Quote
 infer_instance
theorem Quote.sound{rate b u a w n:ℕ}(h:Quote rate b u a w n):
  ((rate:ℚ)/720)*aC6 b u (ajL b u) a w<n:=by
 unfold Quote at h
 have h':(rate:ℚ)*(aaq.mv b u (ajL b u) a w:ℚ)<720*n:=by
  exact_mod_cast h
 rw[aaq.ajK (show 33*ajQ u≤ajL b u from le_max_left ..)] at h'
 linarith only[h']
theorem Quote.basic{b u a w n:ℕ}(h:Quote (118040^2) b u a w n):ajI b u a w<n:=by
 have h':=h.sound
 norm_num[ajI] at h' ⊢
 exact h'
/-- The solid intersection needs only the horizontal derivative bound and
a strictly flatter box.  The extra factor 33 used for generic prices is
unnecessary in this branch. -/
def naU(b u:ℕ):=max (21*ajQ u) (40*(b-1))
def hHP(b u a w n:ℕ):=
 7770000000*aaq.mv b u (naU b u) a w<720*n
instance {b u a w n:ℕ}:Decidable (hHP b u a w n):=by
 unfold hHP
 infer_instance
theorem hHP.sound{b u a w n:ℕ}(h:hHP b u a w n):
  ((7770000000:ℚ)/720)*aC6 b u (naU b u) a w<n:=by
 have he:(aaq.mv b u (naU b u) a w:ℚ)=aC6 b u (naU b u) a w:=by
  have hs:21*ajQ u≤naU b u:=le_max_left ..
  have he:220*u*w*ajQ u≤20*ajQ u*(6*u*a+6*w*b)+12*u*w*naU b u:=by
   have hx:=Nat.mul_le_mul_left (u*w) hs
   have hz:=Nat.zero_le (20*ajQ u*(6*u*a+6*w*b))
   nlinarith only[hx,hz,Nat.zero_le (u*w*ajQ u)]
  unfold aaq.mv aC6
  dsimp only
  rw[Nat.cast_mul,Nat.cast_sub he]
  push_cast
  ring
 unfold hHP at h
 have h':(7770000000:ℚ)*(aaq.mv b u (naU b u) a w:ℚ)<720*n:=by
  exact_mod_cast h
 rw[he] at h'
 linarith only[h']
theorem na5{b u:ℕ}(hu:3≤u):
  ∃B:Box (Fin 4),Room B∧af0 B 120 (naU b u/20) (ajQ u) ∧
   B.a=6*naU b u∧B.b=120*ajQ u:=by
 have hp:0<ajQ u:=by unfold ajQ;omega
 have hv:21*ajQ u≤naU b u:=le_max_left ..
 have hd:6*(20*ajQ u)≤6*naU b u:=by omega
 have h₀:=standard (show 0<20*ajQ u by omega) hd
 have hn:6*(20*ajQ u)=120*ajQ u:=by omega
 refine⟨aox _ _ (by omega) hd,⟨h₀,?_,dvd_mul_right ..⟩,
  ⟨h₀.first,h₀.second,by decide,by omega,hp,?_,hn.ge⟩,rfl,hn⟩
 · change 6*(20*ajQ u)<6*naU b u
   omega
 change 120*(naU b u/20)≤6*naU b u
 omega
def bGG(b u n a w m:ℕ):=
 let a':=a+(b-1)
 let w':=w+(u-3)
 Quote (118040^2) b u a' w' n ∨
  (a'≤7652∧(m+(b+u))*178276+(a'+w')*102332<2130706433 ∧
   hHP b u a' w' n)
instance {b u n a w m:ℕ}:Decidable (bGG b u n a w m):=by
 unfold bGG
 infer_instance
def kWW(b u n i:ℕ)(x:Biv.Step):Bool:=
 decide (x.step*(x.high+178276-132167)+x.high≤x.depth*178276 ∧
  bGG b u n x.total x.width x.depth) &&
  Biv.aTA 132167 i b u x.total x.width x.depth x.step x.abe &&
  Biv.aTA 132167 x.high b u x.total x.width x.depth x.step x.abe &&
  Biv.aTF b u x.total x.width x.depth x.step x.abe
def aTI(b u n:ℕ):ℕ→ List Biv.Step→Bool
 | i,[]=>decide ((b+u)*178276< i)
 | i,x::xs=>kWW b u n i x && aTI b u n (x.high+1) xs
theorem aTJ{b u n i L:ℕ}{xs:List Biv.Step}(h:aTI b u n i xs=true)
  (hi:i≤L)(hl:L≤(b+u)*178276):
  ∃a w m e δ,aKn b u a w m e δ∧aKm 132167 L b u a w m e δ∧bGG b u n a w m:=by
 induction xs generalizing i with
 | nil=>rw[aTI,decide_eq_true_eq] at h;omega
 | cons x xs ih=>
  rw[aTI,Bool.and_eq_true] at h
  by_cases hx:L≤x.high
  · have hs:=h.1
    simp only[kWW,Bool.and_eq_true,decide_eq_true_eq] at hs
    obtain⟨⟨⟨⟨hr,hp⟩,h₁⟩,h₂⟩,hm⟩:=hs
    exact⟨_,_,_,_,_,Biv.aTG hm,
     Biv.interpolate (Biv.aTB h₁) (Biv.aTB h₂) ⟨by decide,hr⟩ hi hx,hp⟩
  exact ih h.2 (by omega)
local notation "Coord" => Fin 4
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][CharP k 2130706433][CharP E 2130706433][Infinite E]
 {fam:Family}{ρ:K →+* k}{T:Finset K}{R H F:ahI k}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => ajD E ρ fam
theorem c8d{a w:ℕ}(h:F∈box k a w w):toE F∈flat.frame E a w:=by
 rw[aCi,ajn,ajo]
 exact aF7.mp h
theorem nds{G P:MvPolynomial Coord E}{b u a w:ℕ}
  (h:Full fam jets P b u T)(g:bGa k fam jets)(hP:ayJ k 1100000000 P)
  (hG:G∈flat.frame E a w)(hdegree:a≤7652)(hs:aeU k G)
  (hn:¬ P∣G)(hv:∀z∈T,eval (jets z) G=0):
  (T.card:ℚ)≤(7770000000/720)*aC6 b u (ajL b u) a w:=by
 obtain⟨B,l,hg⟩:=aE2 h.low h.small
 have hb:=hg.band h.toTypeCap h.active
 have hjet:=g.afc h.inside
 have hout:G∉Ideal.span {P}:=fun he=>hn (Ideal.mem_span_singleton.mp he)
 have hrate:=hb.dPS g.afn g.properties hjet hP le_rfl
  ⟨G,hout,(aCi.mp hG).1.trans hdegree,hs,hv⟩
 have aCF:=hb.dWe g.afn (by decide) hjet (w₀:=fun _=>1)
  (fun z hz=>afF.mpr (by rw[aeval_eq_eval];exact h.afN z hz))
  (by simpa using card_pos.mpr h.nonempty) (by norm_num) hrate
 rw[←aCa hg.toStandard] at hG
 have h':=(h.model hg.toRoom).aCA aCF hout hG
 rw[filter_true_of_mem hv] at h'
 have heq:=aDN hg.speed.pos B b u a w 7770000000
 rw[hg.aDD] at heq
 linarith only[h',heq]
theorem c8f{G P:MvPolynomial Coord E}{b u a w:ℕ}
  (h:Full fam jets P b u T)(g:bGa k fam jets)(hP:ayJ k 1100000000 P)
  (hG:G∈flat.frame E a w)(hdegree:a≤7652)(hs:aeU k G)
  (hn:¬ P∣G)(hv:∀z∈T,eval (jets z) G=0):
  (T.card:ℚ)≤(7770000000/720)*aC6 b u (naU b u) a w:=by
 obtain⟨B,hr,hsp,hx,hy⟩:=na5 (b:=b) h.low
 have hb:aae.aB3 B P b u (naU b u/20) (ajQ u) 120:=
  ⟨h.model hr,h.active,h.small,hsp,by decide,by decide,
   by have:40*(b-1)≤naU b u:=le_max_right ..;omega,
   by have:=h.low;unfold ajQ;omega⟩
 have hjet:=g.afc h.inside
 have hout:G∉Ideal.span {P}:=fun he=>hn (Ideal.mem_span_singleton.mp he)
 have hrate:=hb.dPS g.afn g.properties hjet hP le_rfl
  ⟨G,hout,(aCi.mp hG).1.trans hdegree,hs,hv⟩
 have aCF:=hb.dWe g.afn (by decide) hjet (w₀:=fun _=>1)
  (fun z hz=>afF.mpr (by rw[aeval_eq_eval];exact h.afN z hz))
  (by simpa using card_pos.mpr h.nonempty) (by norm_num) hrate
 rw[←aCa hr.toStandard] at hG
 have h':=(h.model hr).aCA aCF hout hG
 rw[filter_true_of_mem hv] at h'
 have heq:=aDN hsp.pos B b u a w 7770000000
 have hc:aeP.charge B 120 b u a w=aC6 b u (naU b u) a w:=by
  unfold aeP.charge aae.mixed aC6
  rw[hx,hy]
  push_cast
  ring
 rw[hc] at heq
 linarith only[h',heq]
theorem na6{a:ℕ}(ha:334≤a)(hA:Atom R H)
  (h:Full fam jets (toE H) H.totalDegree (Raw.index H) T)(g:bGa k fam jets)
  (fit:ajh fam 132167)(ht:(H.totalDegree+Raw.index H)*178276≤altitude 132167 H):
  (T.card:ℚ)≤ajI H.totalDegree (Raw.index H) a 145:=by
 obtain⟨F,hF,hdeg,hidx,_,hht,hacc,_⟩:=
  ndr E (aSW ρ) (word ρ fam) IRSProfile.card_index (aTl ρ)
 obtain⟨G,hG,hn,m,hh,ha⟩:=aTo hA ht hF hht hacc
  (aF7.mpr ⟨hdeg.trans ha,hidx⟩)
 refine h.ajG g.toMidSetup (c8d hG)
  (fun he=>hn ((aEQ hA.prime hA.degree_pos).mp he)) ?_
 intro z hz
 have hz':=h.inside hz
 rw[←aeval_eq_eval,←afF]
 exact bfg (j:=0) (g:=46109) hz' (fit z hz') (by decide)
  (by rw[mul_zero,add_zero];exact hh) ha
theorem aTt(hA:Atom R H)
  (h:Full fam jets (toE H) H.totalDegree (Raw.index H) T)(g:bGa k fam jets)
  (fit:ajh fam 132167)(ht:(H.totalDegree+Raw.index H)*178276≤altitude 132167 H):
  (T.card:ℚ)≤ajI H.totalDegree (Raw.index H) 335 145:=
 na6 (by decide) hA h g fit ht
theorem dNm{a w m e δ n:ℕ}(hA:Atom R H)
  (h:Full fam jets (toE H) H.totalDegree (Raw.index H) T)(g:bGa k fam jets)
  (hH:ayJ k 1100000000 (toE H))(fit:ajh fam 132167)
  (ht:altitude 132167 H≤(H.totalDegree+Raw.index H)*178276)
  (hc:(aKn H.totalDegree (Raw.index H) a w m e δ ∧
   aKm 132167 (altitude 132167 H) H.totalDegree (Raw.index H) a w m e δ) ∨
   ∃y,adH.Flat.ajs H.totalDegree (Raw.index H) a w y (adH.aTw H) m e δ=true ∧
    adH.Flat.aTh H.totalDegree (Raw.index H) a w y (adH.aTw H) 132167
     (ajr 132167 (altitude 132167 H) m e) (altitude 132167 H) δ)
  (hp:bGG H.totalDegree (Raw.index H) n a w m):(T.card:ℚ)<n:=by
 choose μ hμ using fun i=>aIG hA (aSW ρ i) (word ρ fam i)
 have pick:∃F∈awu k a w w 132167 (ajr 132167 (altitude 132167 H) m e),
   ¬H∣F∧aKr (aSW ρ) (word ρ fam) (fun i=>m-e*μ i) H F:=by
  rcases hc with ⟨hm,hg⟩ | ⟨y,hm,hg⟩
  · exact hm.pick hA hμ IRSProfile.card_index hg
  exact adH.Flat.separate hA hμ IRSProfile.card_index hm hg
 obtain⟨F,hF,hn,he⟩:=pick
 have hf:F≠0:=fun hzero=>hn (hzero ▸ dvd_zero H)
 obtain⟨x,hx⟩:=support_nonempty.mpr hf
 have hpos:=(Nat.zero_le _).trans_lt (aGx.mp hF _ hx).2
 obtain⟨hbox,halt⟩:=(aGA hpos).mp hF
 have hframe:toE H∈flat.frame E H.totalDegree (Raw.index H):=by
  rw[aCi,ajn,ajo]
  exact⟨le_rfl,le_rfl⟩
 have hder:pderiv 3 (toE H)∈flat.frame E (H.totalDegree-1) (Raw.index H-3):=
  flat.azZ.mpr ⟨(flat.azZ.mp hframe).1.pd 3,(flat.azZ.mp hframe).2.pd 3⟩
 let G:=F*pderiv 3 H
 have hmap:toE G=toE F*pderiv 3 (toE H):=by rw[pderiv_map];exact map_mul _ _ _
 have hG:toE G∈flat.frame E (a+(H.totalDegree-1)) (w+(Raw.index H-3)):=by
  rw[hmap]
  exact flat.azS (c8d hbox) hder
 have hnot:¬ toE H∣toE G:=by
  rw[hmap]
  intro hdiv
  rcases h.prime.dvd_or_dvd hdiv with h₁|h₂
  · exact hn ((aEQ hA.prime hA.degree_pos).mp h₁)
  exact afh h.derivative (Ideal.mem_span_singleton.mpr h₂)
 have hv:∀z∈T,eval (jets z) (toE G)=0:=by
  intro z hz
  have hl:=h.inside hz
  rw[hmap,map_mul,mul_eq_zero,pderiv_map]
  refine or_iff_not_imp_right.mpr fun h₁=>aK2.mpr ?_
  obtain⟨J,hc,hJ⟩:=aTj ρ fam hl
  exact aK4 (aTl ρ) ((Polynomial.natDegree_map_le ..).trans (fit z hl))
   hJ hc hμ he (aK2.mp (h.afN z hz)) (mt aK2.mpr h₁) halt
 rcases hp with hp|⟨hdegree,hbound,hp⟩
 · exact(h.ajG g.toMidSetup hG hnot hv).trans_lt hp.basic
 have hFlt:altitude 132080 F≤ m*178276:=
  (aFx (by decide:132080≤132167) F).trans (halt.le.trans (Nat.sub_le ..))
 have hHlt:altitude 132080 H≤(H.totalDegree+Raw.index H)*178276:=
  (aFx (by decide:132080≤132167) H).trans ht
 have hpd:pderiv 3 H≠0:=by
  intro hz
  apply h.derivative
  rw[pderiv_map,hz,map_zero]
 have hGlt:altitude 132080 G≤(m+(H.totalDegree+Raw.index H))*178276:=by
  rw[show G=F*pderiv 3 H from rfl,aFy hf hpd,Nat.add_mul]
  exact Nat.add_le_add hFlt ((Nat.le_add_right ..).trans ((aKW 3 hpd 132080).trans hHlt))
 have hs:aeU k (toE G):=by
  refine⟨G,_,_,⟨aFw.mp hGlt,?_⟩,hbound,rfl⟩
  intro i hi
  have hB:=aCi.mp hG
  rw[ajn,ajo] at hB
  exact Nat.add_le_add ((le_totalDegree hi).trans hB.1)
   ((le_weightedTotalDegree Fin.val hi).trans hB.2)
 exact(c8f h g hH hG hdegree hs hnot hv).trans_lt hp.sound
theorem ndq{a w m e δ n:ℕ}(hA:Atom R H)
  (h:Full fam jets (toE H) H.totalDegree (Raw.index H) T)(g:bGa k fam jets)
  (hH:ayJ k 1100000000 (toE H))(fit:ajh fam 132167)
  (ht:altitude 132167 H≤(H.totalDegree+Raw.index H)*178276)
  (hm:aKn H.totalDegree (Raw.index H) a w m e δ)
  (hg:aKm 132167 (altitude 132167 H) H.totalDegree (Raw.index H) a w m e δ)
  (hp:bGG H.totalDegree (Raw.index H) n a w m):(T.card:ℚ)<n:=
 dNm hA h g hH fit ht (.inl ⟨hm,hg⟩) hp
theorem dNo{r:ℕ}(hr:334≤r){n i:ℕ}{xs:List Biv.Step}(hA:Atom R H)
  (h:Full fam jets (toE H) H.totalDegree (Raw.index H) T)(g:bGa k fam jets)
  (hH:ayJ k 1100000000 (toE H))(fit:ajh fam 132167)
  (hn:n≤T.card)(quote:Quote (118040^2) H.totalDegree (Raw.index H) r 145 n)
  (hs:aTI H.totalDegree (Raw.index H) n i xs=true):altitude 132167 H< i:=by
 by_contra! hi
 apply(not_lt_of_ge (Nat.cast_le.mpr hn:(n:ℚ)≤T.card))
 by_cases ht:(H.totalDegree+Raw.index H)*178276≤altitude 132167 H
 · exact(na6 hr hA h g fit ht).trans_lt quote.basic
 have hl:=(lt_of_not_ge ht).le
 obtain⟨a,w,m,e,δ,hm,hg,hp⟩:=aTJ hs hi hl
 exact ndq hA h g hH fit hl hm hg hp
/-- A schedule starting at i excludes every larger altitude, including
the tall range handled by the common form of degree 335 and index 145. -/
theorem upper{n i:ℕ}{xs:List Biv.Step}(hA:Atom R H)
  (h:Full fam jets (toE H) H.totalDegree (Raw.index H) T)(g:bGa k fam jets)
  (hH:ayJ k 1100000000 (toE H))(fit:ajh fam 132167)
  (hn:n≤T.card)(quote:Quote (118040^2) H.totalDegree (Raw.index H) 335 145 n)
  (hs:aTI H.totalDegree (Raw.index H) n i xs=true):altitude 132167 H< i:=
 dNo (by decide) hA h g hH fit hn quote hs
/-- A complete schedule gives a direct upper bound, in blocks of a trillion. -/
def cert(b u q:ℕ)(s:List Biv.Step):Bool:=
 decide (Quote (118040^2) b u 334 145 (1000000000000*q+1)) &&
 aTI b u (1000000000000*q+1) (132167*b) s
theorem cert.count{q:ℕ}{xs:List Biv.Step}
  (hc:cert H.totalDegree (Raw.index H) q xs=true)
  (hA:Atom R H)
  (h:Full fam jets (toE H) H.totalDegree (Raw.index H) T)(g:bGa k fam jets)
  (hH:ayJ k 1100000000 (toE H))(fit:ajh fam 132167):
  T.card≤1000000000000*q:=by
 by_contra! hn
 rw[cert,Bool.and_eq_true,decide_eq_true_eq] at hc
 exact(dNo le_rfl hA h g hH fit hn hc.1 hc.2).not_ge (aFu _ hA.prime.ne_zero)
end aaa.adI.bF4
end
end
section
noncomputable section
namespace aaa.adI.bF4
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae ProximityPrize.Benchmark abk.Protocol
open scoped Classical Pointwise
open adH Biv
section
variable{a b d e i j l m t u w y δ:ℕ}
/-- On a full-column interval, the two sides of the clipped dimension
comparison are affine functions of the altitude. -/
theorem dNn(h₁:Flat.dNp b u a w y t d (ajr d i m e) i δ=true)
  (h₂:Flat.dNp b u a w y t d (ajr d l m e) l δ=true)
  (h₃:allowed d l m e)(hi:i≤j)(hl:j≤l):
  Flat.aTh b u a w y t d (ajr d j m e) j δ:=by
 obtain⟨p,q,hp,hg⟩:=weights hi hl
 have ha:=h₃.mono (hi.trans hl)
 have hb:=h₃.mono hl
 have hx:=hg.aEO (aTy.fixed p q d) ha hb h₃
 have he:=hx.sub hg ha.limit hb.limit h₃.limit
 have hn:ajr d l m e≤ajr d j m e:=
  Nat.sub_le_sub_left (Nat.mul_le_mul_left e
   (Nat.sub_le_sub_right (Nat.add_le_add_right hl _) _)) _
 apply Flat.dNq
 simp only[Flat.dNp,decide_eq_true_eq] at h₁ h₂ ⊢
 obtain⟨ht,hr,hs,hv,h₂⟩:=h₂
 refine⟨ht.trans hn,hr.trans ((Nat.sub_le_sub_right hn _).trans (Nat.sub_le_sub_left hl _)),hs,hv,?_⟩
 exact(((aTy.fixed p q _).add (he.right _)).add (aTy.fixed p q _)).below.strict
  ((hx.right _).add (aTy.fixed p q _)) hp h₁.2.2.2.2 h₂
/-- One cutoff and toll for each possible value of topSlope - totalDegree. -/
def dNl(b u a w m e h:ℕ):ℕ→ List (ℕ×ℕ)→Bool
 | g,[]=>decide (u<g)
 | g,(y,δ)::ys=>
  (Flat.ajs b u a w y (b+g) m e δ &&
   Flat.dNp b u a w y (b+g) 132167 (ajr 132167 (132167*b) m e) (132167*b) δ &&
   Flat.dNp b u a w y (b+g) 132167 (ajr 132167 h m e) h δ) &&
  dNl b u a w m e h (g+1) ys
theorem dNl.select{g h:ℕ}{xs:List (ℕ×ℕ)}
  (hc:dNl b u a w m e h g xs=true)
  (ha:allowed 132167 h m e)
  (hs:b+g≤t)(ht:t≤b+u)(hi:132167*b≤j)(hl:j≤h):
  ∃y δ,Flat.ajs b u a w y t m e δ=true ∧
   Flat.aTh b u a w y t 132167 (ajr 132167 j m e) j δ:=by
 induction xs generalizing g with
 | nil=>
  rw[dNl,decide_eq_true_eq] at hc
  omega
 | cons x xs ih=>
  obtain⟨y,δ⟩:=x
  simp only[dNl,Bool.and_eq_true] at hc
  by_cases he:t=b+g
  · subst t
    exact⟨y,δ,hc.1.1.1,dNn hc.1.1.2 hc.1.2 ha hi hl⟩
  exact ih hc.2 (by omega)
end
structure dLP where
 total:ℕ
 width:ℕ
 depth:ℕ
 step:ℕ
 high:ℕ
 cuts:List (ℕ×ℕ)
def dLU(b u q:ℕ)(x:dLP)(xs:List Biv.Step):Bool:=
 let n:=1000000000000*q+1
 decide (Quote (118040^2) b u 334 145 n ∧
  x.high≤(b+u)*178276∧x.step*(x.high+178276-132167)+x.high≤x.depth*178276 ∧
  bGG b u n x.total x.width x.depth) &&
 dNl b u x.total x.width x.depth x.step x.high 0 x.cuts &&
 aTI b u n (x.high+1) xs
local notation "Coord" => Fin 4
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][CharP k 2130706433][CharP E 2130706433][Infinite E]
 {fam:Family}{ρ:K →+* k}{T:Finset K}{R H:ahI k}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => ajD E ρ fam
theorem dLU.count{q:ℕ}{x:dLP}{xs:List Biv.Step}
  (hc:dLU H.totalDegree (Raw.index H) q x xs=true)
  (hA:Atom R H)
  (h:Full fam jets (toE H) H.totalDegree (Raw.index H) T)(g:bGa k fam jets)
  (hH:ayJ k 1100000000 (toE H))(fit:ajh fam 132167):
  T.card≤1000000000000*q:=by
 by_contra! hn
 simp only[dLU,Bool.and_eq_true,decide_eq_true_eq] at hc
 obtain⟨⟨⟨hQ,h₀,h₁,hP⟩,hx⟩,hs⟩:=hc
 have hi:=aFu 132167 hA.prime.ne_zero
 have hl:=Nat.le_of_lt_succ (dNo le_rfl hA h g hH fit hn hQ hs)
 have ht:=aTr H
 obtain⟨y,δ,hm,hg⟩:=dNl.select hx ⟨by decide,h₁⟩ ht.1 ht.2 hi hl
 have hu:=dNm hA h g hH fit (hl.trans h₀) (.inr ⟨y,hm,hg⟩) hP
 exact hu.not_ge (Nat.cast_le.mpr hn)
end aaa.adI.bF4
end
end
section
noncomputable section
namespace aaa.adI.bF4
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae ProximityPrize.Benchmark abk.Protocol
open scoped Classical Pointwise
open aaa.Biv
local notation "Coord" => Fin 4
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][CharP k 2130706433][CharP E 2130706433][Infinite E]
 {fam:Family}{ρ:K →+* k}{T:Finset K}{R H F:ahI k}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => ajD E ρ fam
variable{a b u w m n d p q h j r L i c f s δ:ℕ}
variable{ι:Type} [Fintype ι]{pin msg:ι→k}{r₀:ι→ℕ}
theorem c8e{δ:ι→ℕ}(h₁:∀i,finrank k ((awu k a w w d n).map
  (aIr H (pin i) (msg i) (a-H.totalDegree) (w-Raw.index H) (r₀ i)))≤δ i)
  (h₂:(∑i,δ i)+aFJ (a-H.totalDegree) (w-Raw.index H) (w-Raw.index H)
   d (n-altitude d H)<aFJ a w w d n):
  ∃F∈awu k a w w d n,¬H∣F∧ ∀i,∃G,aGg (pin i)^(r₀ i) ∣
   aHn (pin i) (msg i) (F-H*G):=by
 by_contra! h
 let f (i:ι):=aIr H (pin i) (msg i) (a-H.totalDegree) (w-Raw.index H) (r₀ i)
 have he:∀F∈awu k a w w d n,(∀i,f i F=0)→F∈auB H a w d n:=by
  intro F hF hh
  apply aKw hF
  by_contra hn
  obtain⟨i,hi⟩:=h F hF hn
  obtain⟨G,_,hg⟩:=aIt.mp (hh i)
  exact hi G hg
 let T (i:ι):=Image (pin i) (r₀ i) ⧸ shadow H (pin i) (msg i)
   (a-H.totalDegree) (w-Raw.index H) (r₀ i)
 let _:∀i,AddCommGroup (T i):=fun i=>by unfold T;infer_instance
 let _:∀i,Module k (T i):=fun i=>by unfold T;infer_instance
 have ht:=aHb (V:=awu k a w w d n) (W:=auB H a w d n)
  (P:=T) f he
 rw[aGy] at ht
 apply h₂.not_ge
 refine ht.trans (Nat.add_le_add ?_ (aKT ..))
 exact sum_le_sum fun i _=>h₁ i
structure cfI where
 c:ℕ
 h:ℕ
 f:ℕ
 g:ℕ
def cfI.cfM(z:cfI)(L S:ℕ):=
 z.c*S+z.h≤z.f*L+z.g
theorem between{a b c d i j L:ℕ}(hi:i≤L)(hj:L≤j)
  (hx:a+b*i<c+d*i)(hy:a+b*j<c+d*j):a+b*L<c+d*L:=by
 rcases eq_or_lt_of_le hi with rfl | hi
 · exact hx
 rcases eq_or_lt_of_le hj with rfl | hj
 · exact hy
 by_contra! he
 have h₁:=Nat.mul_lt_mul_of_pos_left hx (Nat.sub_pos_of_lt hj)
 have h₂:=Nat.mul_lt_mul_of_pos_left hy (Nat.sub_pos_of_lt hi)
 have h₃:=Nat.mul_le_mul_left (j-i) he
 rw[show j-i=j-L+(L-i) by omega] at h₃
 have e₁:j-L+L=j:=Nat.sub_add_cancel hj.le
 have e₂:L-i+i=L:=Nat.sub_add_cancel hi.le
 have e₃:(j-L)*i+(L-i)*j=(j-L+(L-i))*L:=by
  have h₄:=congrArg (fun x=>(j-L)*x) e₂
  have h₅:=congrArg (fun x=>(L-i)*x) e₁
  nlinarith only[h₄,h₅]
 have h₄:=congrArg (fun x=>b*x) e₃
 have h₅:=congrArg (fun x=>d*x) e₃
 nlinarith only[h₁,h₂,h₃,h₄,h₅]
structure ce1 where
 a:ℕ
 w:ℕ
 m:ℕ
 slope:ℕ
 base:ℕ
def ce1.ajb(b u:ℕ)(z:cfI)(x:ce1)(L:ℕ):=
 let n:=x.m*178276
 let c8c:=aiJ (x.a-b) (x.w-u)
 decide (z.c*(262144*x.base+132178*aFQ x.a x.w+n*c8c)+x.slope*z.g +
   x.slope*z.f*L <
  z.c*(n*aiJ x.a x.w+132178*aFQ (x.a-b) (x.w-u)) +
   x.slope*z.h+z.c*c8c*L)
def ce1.check(b u n i j:ℕ)(z:cfI)(x:ce1):Bool:=
 decide (0<z.c∧b≤x.a∧u≤x.w∧x.w≤x.a∧x.w-u≤x.a-b ∧
  132178*x.a≤x.m*178276∧132178*(x.a-b)+j≤x.m*178276 ∧
  bGG b u n x.a x.w x.m) &&
 Biv.hot (x.a-b) (x.w-u) x.m &&
 aaq.check (fun v=>decide (aFL x.a x.w x.m ≤
  x.base+x.slope*v+aFL (x.a-b) (x.w-u) (x.m-v))) (b+u+1) &&
 x.ajb b u z i && x.ajb b u z j
variable{z:cfI}{x:ce1}
theorem ce1.bhu{S:ℕ}
  (ht:x.check b u n i j z=true)
  (hi:i≤L)(hj:L≤j)(hz:z.cfM L S):
  262144*x.base+x.slope*S+aFJ (x.a-b) (x.w-u) (x.w-u) 132178 (x.m*178276-L) <
   aFJ x.a x.w x.w 132178 (x.m*178276):=by
 simp only[check,ajb,Bool.and_eq_true,decide_eq_true_eq] at ht
 obtain⟨⟨⟨⟨⟨hc,_,_,hw,hw',ha,ha',_⟩,_⟩,_⟩,hr⟩,hr'⟩:=ht
 have hmid:=between hi hj hr hr'
 have h₀:=aGk ha x.w
 have h₁:=aGk (a:=x.a-b) (n:=x.m*178276-L) (d:=132178)
  (by omega) (x.w-u)
 rw[aGo hw,aFR hw] at h₀
 rw[aGo hw',aFR hw'] at h₁
 have h₂:=congrArg (fun y=>z.c*(y+L*aiJ (x.a-b) (x.w-u))) h₁
 rw[←Nat.add_mul,Nat.sub_add_cancel (by omega:L≤x.m*178276)] at h₂
 have h₃:=congrArg (fun y=>z.c*y) h₀
 have h₄:=Nat.mul_le_mul_left x.slope hz
 apply(Nat.mul_lt_mul_left hc).mp
 nlinarith only[h₂,h₃,h₄,hmid]
theorem ce1.pick{μ:ι→ℕ}
  (ht:x.check H.totalDegree (Raw.index H) n i j z=true)
  (hi:i≤altitude 132178 H)(hj:altitude 132178 H≤j)
  (hz:z.cfM (altitude 132178 H) (∑i,μ i))
  (hc:Fintype.card ι=262144)
  (hm:∀i,ajj (pin i) (msg i) H (μ i))
  (hu:∀i,μ i≤H.totalDegree+Raw.index H):
  ∃F∈awu k x.a x.w x.w 132178 (ajr 132178 (altitude 132178 H) x.m 0),
   ¬H∣F∧aKr pin msg (fun i=>x.m-0*μ i) H F:=by
 apply c8e (δ:=fun i=>x.base+x.slope*μ i) (r₀:=fun i=>x.m-0*μ i)
 · simp only[check,Bool.and_eq_true,decide_eq_true_eq] at ht
   obtain⟨⟨⟨⟨⟨_,hb,hu',hw,hw',_,_,_⟩,hhot⟩,hfee⟩,_⟩,_⟩:=ht
   obtain⟨t,hmt,ht⟩:=Biv.aTE hw' hhot
   intro y
   have hf:=of_decide_eq_true (aaq.checked hfee (Nat.lt_succ_of_le (hu y)))
   have hh:=aIs (H:=H) (aF7.mpr ⟨le_rfl,le_rfl⟩)
    hb hu' (hm y) ht (show x.m-0*μ y-μ y≤t by omega)
    (awu k x.a x.w x.w 132178 (ajr 132178 (altitude 132178 H) x.m 0)) aGw
   simp only[zero_mul,Nat.sub_zero] at hh ⊢
   rw[aFM hw,aFM hw'] at hh
   exact Nat.le_of_add_le_add_right (hh.trans hf)
 · simp only[ajr,zero_mul,Nat.sub_zero,Finset.sum_add_distrib,Finset.sum_const,card_univ,hc,
    smul_eq_mul,←Finset.mul_sum]
   exact x.bhu ht hi hj hz
theorem ce7(H:ahI k):
  altitude 132178 H≤altitude 132167 H+11*H.totalDegree:=by
 refine aFw.mpr fun x hx=> ?_
 have h₀:=Nat.add_le_add (Raw.af6 132167 H x hx)
  (Nat.mul_le_mul_left 11 (show x.degree≤H.totalDegree from MvPolynomial.le_totalDegree hx))
 rw[add_assoc,←add_mul] at h₀
 exact h₀
theorem ce6{μ:I→ℕ}(hA:Atom R H)
  (h:Full fam jets (toE H) H.totalDegree (Raw.index H) T)(g:bGa k fam jets)
  (hH:ayJ k 1100000000 (toE H))(fit:ajh fam 132167)
  (ht:altitude 132167 H≤(H.totalDegree+Raw.index H)*178276)
  (hμ:∀i,ajj (aSW ρ i) (word ρ fam i) H (μ i))
  (hx:x.check H.totalDegree (Raw.index H) n i j z=true)
  (hi:i≤altitude 132178 H)(hj:altitude 132178 H≤j)
  (hz:z.cfM (altitude 132178 H) (∑i,μ i)):(T.card:ℚ)<n:=by
 obtain⟨F,hF,hn,he⟩:=x.pick hx hi hj hz IRSProfile.card_index hμ
  (fun y=>aHV hA (hμ y).divides)
 have hp:bGG H.totalDegree (Raw.index H) n x.a x.w x.m:=by
  simp only[ce1.check,Bool.and_eq_true,decide_eq_true_eq] at hx
  exact hx.1.1.1.1.2.2.2.2.2.2.2
 have hf:F≠0:=fun hzero=>hn (hzero ▸ dvd_zero H)
 obtain⟨v,hv⟩:=support_nonempty.mpr hf
 have hpos:=(Nat.zero_le _).trans_lt (aGx.mp hF _ hv).2
 obtain⟨hbox,halt⟩:=(aGA hpos).mp hF
 have hframe:toE H∈flat.frame E H.totalDegree (Raw.index H):=by
  rw[aCi,ajn,ajo]
  exact⟨le_rfl,le_rfl⟩
 have hder:pderiv 3 (toE H)∈flat.frame E (H.totalDegree-1) (Raw.index H-3):=
  flat.azZ.mpr ⟨(flat.azZ.mp hframe).1.pd 3,(flat.azZ.mp hframe).2.pd 3⟩
 let G:=F*pderiv 3 H
 have hmap:toE G=toE F*pderiv 3 (toE H):=by rw[pderiv_map];exact map_mul _ _ _
 have hG:toE G∈flat.frame E (x.a+(H.totalDegree-1)) (x.w+(Raw.index H-3)):=by
  rw[hmap]
  exact flat.azS (c8d hbox) hder
 have hnot:¬ toE H∣toE G:=by
  rw[hmap]
  intro hdiv
  rcases h.prime.dvd_or_dvd hdiv with h₁|h₂
  · exact hn ((aEQ hA.prime hA.degree_pos).mp h₁)
  exact afh h.derivative (Ideal.mem_span_singleton.mpr h₂)
 have hv:∀z∈T,eval (jets z) (toE G)=0:=by
  intro z hz
  have hl:=h.inside hz
  rw[hmap,map_mul,mul_eq_zero,pderiv_map]
  refine or_iff_not_imp_right.mpr fun h₁=>aK2.mpr ?_
  obtain⟨J,hc,hJ⟩:=aTj ρ fam hl
  exact aK4 (aTl ρ)
   ((Polynomial.natDegree_map_le ..).trans ((fit z hl).trans (by decide:132167≤132178)))
   hJ hc hμ he (aK2.mp (h.afN z hz)) (mt aK2.mpr h₁) halt
 rcases hp with hp|⟨hdegree,hbound,hp⟩
 · exact(h.ajG g.toMidSetup hG hnot hv).trans_lt hp.basic
 have hFlt:altitude 132080 F≤x.m*178276:=
  (aFx (by decide:132080≤132178) F).trans (halt.le.trans (Nat.sub_le ..))
 have hHlt:altitude 132080 H≤(H.totalDegree+Raw.index H)*178276:=
  (aFx (by decide:132080≤132167) H).trans ht
 have hpd:pderiv 3 H≠0:=by
  intro hz
  apply h.derivative
  rw[pderiv_map,hz,map_zero]
 have hGlt:altitude 132080 G≤(x.m+(H.totalDegree+Raw.index H))*178276:=by
  rw[show G=F*pderiv 3 H from rfl,aFy hf hpd,Nat.add_mul]
  exact Nat.add_le_add hFlt ((Nat.le_add_right ..).trans ((aKW 3 hpd 132080).trans hHlt))
 have hs:aeU k (toE G):=by
  refine⟨G,_,_,⟨aFw.mp hGlt,?_⟩,hbound,rfl⟩
  intro i hi
  have hB:=aCi.mp hG
  rw[ajn,ajo] at hB
  exact Nat.add_le_add ((le_totalDegree hi).trans hB.1)
   ((le_weightedTotalDegree Fin.val hi).trans hB.2)
 exact(c8f h g hH hG hdegree hs hnot hv).trans_lt hp.sound
end aaa.adI.bF4
end
end
section
section
section TripleFour
noncomputable section
namespace aaa.adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
namespace Triple
local notation "pd" => MvPolynomial.pderiv
variable{ι:Type}{pin msg:ι→k}{μ:ι→ℕ}
variable[Fintype ι][CharP k 2130706433]
open aaa.adH
theorem rM6(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hp:∀i,ajj (pin i) (msg i) H (μ i))
  (hb:H.totalDegree=b)(hu:Raw.index H=6)(hs:b+4≤aTw H)
  (hl:7≤b)(hr:b≤13)(hm:b≤m+3)(d:ℕ)(hd:d≤262144):
  262144+d*(b-1)≤(∑i,(m-μ i))+altitude d H:=by
 by_cases hb8:8≤b
 · exact jYE hi hc hp hb hu hs hb8 hr hm d hd
 have hn:H≠0:=by intro h;rw[h,totalDegree_zero] at hb;omega
 obtain⟨x,hx,he⟩:=H.support.exists_mem_eq_sup (support_nonempty.mpr hn)
  (fun y=>Finsupp.weight slope y)
 have ht:Finsupp.weight slope x=aTw H:=he.symm
 have ha:x.degree≤b:=(le_totalDegree hx).trans hb.le
 have hw:ord x≤Raw.index H:=Finset.le_sup (f:=fun x:Shape=>ord x) hx
 have hz:=ht
 rw[aei,adW] at hz
 have he':=adW x
 rw[ad8] at hw
 have hdeg:b-1≤x.degree:=by omega
 exact(Nat.add_le_add_left (Nat.mul_le_mul_left d hdeg) _).trans
  (bgz hi hc hp hx ht (by omega:x 0< m) _)
end Triple
end aaa.adI
end
end TripleFour
noncomputable section
namespace aaa.aap
open Finset
open scoped Classical
variable{a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module abk.Geometry abk.agR
open aeP Raw aae adI aab aaq
open ProximityPrize.Benchmark abk.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:ahI k}{D:Polynomial k}{S:ajz k}{δ γ:ℕ}
 {μ:I→ℕ}{J:Finset I}{P:Polynomial k}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => ajD E ρ fam
open bgm adH
open aaa.adI.Triple
theorem Trace.tJn{χ L₀ L₁ y:ℕ}(τ:Trace ρ fam D S)
  (hi:Raw.index H=6∨Raw.index H=7)(hb:7≤H.totalDegree)
  (hm:χ=30+2*(Raw.index H-6)∨χ=31+2*(Raw.index H-6))
  (hg:χ%2=1→ ∃z∈fam.aaR,eval (jets z) (toE H)≠0)
  (hp:∀i,ajj (aSW ρ i) (word ρ fam i) H (μ i))
  (hs:aTw H=L₁∨y≤L₀-L₁)
  (hlin:Raw.index H=6→H.totalDegree≤11→ bgm.bgp H≤1:=by omega):
  jYe χ H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
   D.natDegree L₁ (L₀-L₁) y μ:=by
 refine⟨?_,by
  intro hχ hb₁
  have hu:Raw.index H=6:=by omega
  have ht:=hlin hu hb₁.le
  have hb':H.totalDegree≤16:=by omega
  have hd:131071≤131071+D.natDegree:=by omega
  by_cases he:aaa.adI.Triple.fZ2.bd5 H%2=0
  · have a:=aaa.adI.Triple.fZ2.jYs (aTl ρ) IRSProfile.card_index hp hu ht hb' he hd
    have b:=aaa.adI.Triple.fZ2.jYy (aTl ρ) IRSProfile.card_index hp hu ht hb' hd
    simpa only[Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using Nat.add_le_add b a
  have a:=aaa.adI.Triple.fZ2.jYx (aTl ρ) IRSProfile.card_index hp hu ht hb' hd
  have ho:aaa.adI.Triple.fZ2.bd5 H%2=1:=by omega
  have b:=aaa.adI.Triple.fZ2.jYt (aTl ρ) IRSProfile.card_index hp hu ht hb' ho hd
  simpa only[Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using Nat.add_le_add b a⟩
 intro M
 have hu:(if χ≤31 then 6 else 7)=Raw.index H:=by split<;>omega
 rw[adH.amv,if_pos (by omega:χ<100),adH.jYf,if_neg (show ¬χ<10 by omega),if_pos (show 30≤χ by omega),hLp]
 try dsimp only
 rw[hu,max_le_iff,max_le_iff,max_le_iff]
 have hv:∀n:ℕ,1≤n→n≤(if L₀-L₁<y then L₁-H.totalDegree else 0) →
   H.totalDegree+n≤aTw H:=by
  intro n hn hn'
  split at hn'<;>omega
 generalize (if L₀-L₁<y then L₁-H.totalDegree else 0)=G at hv ⊢
 refine⟨?_,?_,?_,?_⟩
 · split
   next h=>
    obtain⟨h₆,h₁⟩:=h
    split_ifs with h₇ h₈ h₉
    · subst M
      exact aaa.adI.Triple.fZ2.jYw (aTl ρ) IRSProfile.card_index hp h₆
       (hlin h₆ h₁) (by omega) (by omega)
    · subst M
      exact aaa.adI.Triple.fZ2.jYx (aTl ρ) IRSProfile.card_index hp h₆
       (hlin h₆ h₁) (by omega) (by omega)
    · subst M
      exact aaa.adI.Triple.fZ2.jYy (aTl ρ) IRSProfile.card_index hp h₆
       (hlin h₆ h₁) (by omega) (by omega)
    exact Nat.zero_le _
   exact Nat.zero_le _
 · split
   next ht=>
    obtain⟨z,hz,hz'⟩:=hg ht
    obtain⟨J,hc,hs'⟩:=aTj ρ fam hz
    exact adH.cfy (aTl ρ) ((Polynomial.natDegree_map_le ..).trans (τ.fits z hz))
     hs' hc hp (fun he=>hz' (aK2.mpr he)) M
   exact Nat.zero_le _
 · split
   next h=>
    have hin:=jYF (m:=M) (j:=G) (aTl ρ) IRSProfile.card_index hp rfl rfl
     (hv G (by omega) le_rfl) (by omega) h.2 (131071+D.natDegree)
    exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_add_right ..)) _) hin
   exact Nat.zero_le _
 · split
   next h=>
    have hin:=rM6 (m:=M) (aTl ρ) IRSProfile.card_index hp rfl h.1
     (hv 4 (by decide) h.2.1) hb h.2.2.1 h.2.2.2 (131071+D.natDegree) (by have:=τ.anE;omega)
    rw[Nat.mul_comm (H.totalDegree-1)]
    exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_add_right ..)) _) hin
   exact Nat.zero_le _
end aaa.aap
end
end
end
end
section
section
noncomputable section
namespace aaa.bn8
open Finset
variable{Γ K:Type*} [LinearOrderedCommGroupWithZero Γ][Field K]
/-- Positive integral powers are enough. No divisibility of the value group is assumed. -/
def bGJ(v:Valuation K Γ)(d:ℕ)(hd:0<d):Valuation K Γ where
 toFun x:=v x^d
 map_one':=by simp
 map_zero':=by simp[hd.ne']
 map_mul' x y:=by rw[map_mul,mul_pow]
 map_add_le_max' x y:=by
  have h:=pow_le_pow_left₀ zero_le (v.map_add_le_max' x y) d
  change v (x+y)^d≤(max (v x) (v y))^d at h
  rcases le_total (v x) (v y) with hx|hx
  · rw[max_eq_right hx] at h
    exact h.trans (le_max_right ..)
  · rw[max_eq_left hx] at h
    exact h.trans (le_max_left ..)
/-- Maximize one of finitely many rational powers, by cross-multiplication. -/
theorem tSM(s:Finset ℕ)(b:ℕ→Γ)(p:ℕ→ℕ)
  (hp:∀i∈s,0<p i):
  ∃(Q:Γ) (r:ℕ),1≤Q∧0<r ∧
   ((Q=1∧r=1)∨ ∃i∈s,Q=b i∧r=p i) ∧
   ∀i∈s,b i^r≤Q^p i:=by
 induction s using Finset.induction_on with
 | empty=>exact⟨1,1,le_rfl,by decide,Or.inl ⟨rfl,rfl⟩,by simp⟩
 | @insert i s _ ih=>
  obtain⟨Q,r,hQ,hr,he,hm⟩:=ih (fun j hj=>hp j (mem_insert_of_mem hj))
  have hi:=hp i (mem_insert_self ..)
  rcases le_total (b i^r) (Q^p i) with h|h
  · refine⟨Q,r,hQ,hr,?_,?_⟩
    · rcases he with he|⟨j,hj,e,f⟩
      · exact Or.inl he
      exact Or.inr ⟨j,mem_insert_of_mem hj,e,f⟩
    intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · exact h
    exact hm j hj
  have hb:1≤b i:=by
   apply le_of_pow_le_pow_left₀ hr.ne' zero_le
   rw[one_pow]
   exact(one_le_pow₀ hQ).trans h
  refine⟨b i,p i,hb,hi,Or.inr ⟨i,mem_insert_self ..,rfl,rfl⟩,?_⟩
  intro j hj
  rcases mem_insert.mp hj with rfl|hj
  · exact le_rfl
  apply le_of_pow_le_pow_left₀ hr.ne' zero_le
  calc
   _=(b j^r)^p i:=by rw[←pow_mul,←pow_mul,mul_comm]
   _≤(Q^p j)^p i:=pow_le_pow_left₀ zero_le (hm j hj) _
   _=(Q^p i)^p j:=by rw[←pow_mul,←pow_mul,mul_comm]
   _≤(b i^r)^p j:=pow_le_pow_left₀ zero_le h _
   _=_:=by rw[←pow_mul,←pow_mul,mul_comm]
variable{A B:ℕ}{valY20:ℕ→Γ}{T:Γ}
/-- These are the pure and mixed monomials exposed by the two constraints of the box. -/
structure Faces(A B:ℕ) (valY20:ℕ→Γ) (T:Γ):Prop where
 one:1≤T
 low:∀j<4,A*j≤B→valY20 j^A≤T
 high:∀i<4,B<A*i→valY20 i^B≤T^i
 cross:∀i<4, ∀j<4,B<A*i→ A*j≤B →
  valY20 i^(B-A*j)*valY20 j^(A*i-B)≤T^(i-j)
namespace Faces
theorem mixed(h:Faces A B valY20 T){i j:ℕ}(hi:i<4)(hj:j<4)
  (hu:B<A*i)(hl:A*j≤B):
  (valY20 j^A/T)^(A*i-B)*(valY20 i^A/T)^(B-A*j)≤1:=by
 have hT:0<T:=lt_of_lt_of_le zero_lt_one h.one
 have he:(A*i-B)+(B-A*j)=(i-j)*A:=by
  rw[mul_comm (i-j),Nat.mul_sub]
  omega
 rw[div_pow,div_pow,div_mul_div_comm,←pow_add,he]
 apply(div_le_iff₀ (pow_pos hT _)).mpr
 rw[one_mul,pow_mul,mul_comm]
 have he':=pow_le_pow_left₀ zero_le (h.cross i hi j hj hu hl) A
 rw[mul_pow,pow_right_comm (valY20 i),pow_right_comm (valY20 j)] at he'
 exact he'
theorem height(h:Faces A B valY20 T){i:ℕ}(hi:i<4)(hu:B<A*i):
  (valY20 i^A/T)^B≤T^(A*i-B):=by
 have hT:0<T:=lt_of_lt_of_le zero_lt_one h.one
 rw[div_pow,div_le_iff₀ (pow_pos hT _),←pow_add,Nat.sub_add_cancel hu.le]
 rw[pow_right_comm,pow_mul']
 exact pow_le_pow_left₀ zero_le (h.high i hi hu) A
theorem bGL(h:Faces A B valY20 T)(ha:0<A):
  ∃(d:ℕ) (U V:Γ),0<d∧1≤U∧1≤V ∧
   U^A*V^B=T^d∧ ∀i<4,valY20 i^d≤U*V^i:=by
 let s:=(range 4).filter (fun i=>B<A*i)
 have hs {i}:i∈s↔i<4∧B<A*i:=by simp[s]
 obtain⟨Q,r,hQ,hr,he,hm⟩:=tSM s (fun i=>valY20 i^A/T) (fun i=>A*i-B)
  (fun _ hi=>Nat.sub_pos_of_lt (hs.mp hi).2)
 have hT:0<T:=lt_of_lt_of_le zero_lt_one h.one
 have hQ':0<Q:=lt_of_lt_of_le zero_lt_one hQ
 have hQB:Q^B≤T^r:=by
  rcases he with ⟨rfl,rfl⟩|⟨i,hi,rfl,rfl⟩
  · rw[one_pow,pow_one]
    exact h.one
  exact h.height (hs.mp hi).1 (hs.mp hi).2
 have hsmall (j:ℕ) (hj:j<4) (hl:A*j≤B):
   (valY20 j^A/T)^r*Q^(B-A*j)≤1:=by
  rcases he with ⟨rfl,rfl⟩|⟨i,hi,rfl,rfl⟩
  · rw[one_pow,pow_one,mul_one,div_le_iff₀ hT,one_mul]
    exact h.low j hj hl
  exact h.mixed (hs.mp hi).1 hj (hs.mp hi).2 hl
 refine⟨A*r,T^r/Q^B,Q^A,Nat.mul_pos ha hr,(one_le_div₀ (pow_pos hQ' _)).mpr hQB,
  one_le_pow₀ hQ,?_,?_⟩
 · rw[div_pow,pow_right_comm Q B A,div_mul_cancel₀ _ (pow_pos (pow_pos hQ' _) _).ne',pow_mul']
 intro i hi
 have hu:(valY20 i^A/T)^r*Q^B≤Q^(A*i):=by
  rcases lt_or_ge B (A*i) with h₀|h₀
  · have ht:=mul_le_mul' (hm i (hs.mpr ⟨hi,h₀⟩)) (le_refl (Q^B))
    rw[←pow_add,Nat.sub_add_cancel h₀.le] at ht
    exact ht
  have ht:=mul_le_mul' (hsmall i hi h₀) (le_refl (Q^(A*i)))
  rw[mul_assoc,←pow_add,Nat.sub_add_cancel h₀,one_mul] at ht
  exact ht
 rw[div_pow,div_mul_eq_mul_div,div_le_iff₀ (pow_pos hT _)] at hu
 rw[pow_mul,div_mul_eq_mul_div,le_div_iff₀ (pow_pos hQ' _),mul_comm (T^r),←pow_mul Q]
 exact hu
end Faces
end aaa.bn8
end
end
section
noncomputable section
namespace aaa.rIx
open Finset
variable{K Γ:Type} [Field K][LinearOrderedCommGroupWithZero Γ]
variable{N n k l d i q r h:ℕ}{x y a W:K}{A B:Γ}
namespace Jet
variable{J:Jet K Γ N}
variable{δ:Derivation ℤ K K}{v:Valuation K Γ}{p:ℕ}
theorem rIT[CharP K p](v:Valuation K Γ){i:ℕ}(hi:0< i)(h:i<p):
  v (i:K)=1:=by
 have h':(i:K)≠0:=fun e=>h.not_ge (Nat.le_of_dvd hi ((CharP.cast_eq_zero_iff K p i).mp e))
 letI:Fact p.Prime:=⟨by
  have hn:p≠0:=by omega
  exact(CharP.char_is_prime_or_zero K p).resolve_right hn⟩
 have e:(i:K)^p=(i:K):=by
  change frobenius K p (i:K)=(i:K)
  rw[map_natCast]
 have hv:v (i:K)^p=v (i:K):=by rw[←map_pow,e]
 have hp:1<p:=by omega
 have hz:=v.ne_zero_iff.mpr h'
 have hpow:v (i:K)^(p-1)=1:=by
  apply mul_right_cancel₀ hz
  rw[←pow_succ,Nat.sub_add_cancel hp.le,hv,one_mul]
 apply le_antisymm
 · apply le_of_pow_le_pow_left₀ (show p-1≠0 by omega) zero_le
   rw[hpow,one_pow]
 apply le_of_pow_le_pow_left₀ (show p-1≠0 by omega) zero_le
 rw[hpow,one_pow]
theorem rIS(v:Valuation K Γ)(u:∀i<N,v ((i+1:ℕ):K)=1)
  (hi:i≤N):v (i.factorial:K)=1:=by
 induction i with
 | zero=>simp
 | succ i ih=>
  rw[Nat.factorial_succ,Nat.cast_mul,map_mul,u i hi,ih (by omega),mul_one]
theorem rIU(δ:Derivation ℤ K K)(v:Valuation K Γ){B:Γ}(hb:0<B)
  (h:∀i<N,((i+1:ℕ):K)≠0)(u:∀i<N,v ((i+1:ℕ):K)=1)
  (x:K)(hi:i≤N):
  (taylor δ v B hb h).size x i=v (δ^[i] x)*B^i:=by
 change v (δ^[i] x/(i.factorial:K))*B^i=_
 rw[map_div₀,rIS v u hi,div_one]
theorem rIP(δ:Derivation ℤ K K)(v:Valuation K Γ){B:Γ}(hb:0<B)
  (h:∀i<N,((i+1:ℕ):K)≠0)(u:∀i<N,v ((i+1:ℕ):K)=1)
  (x:K):(taylor δ v B hb h).rIR (fun i=>δ^[i] x):=by
 intro j i hi
 rw[rIU δ v hb h u _ (by omega),rIU δ v hb h u _ hi,
   Function.iterate_add_apply,pow_add,mul_assoc]
 rfl
theorem rIO(δ:Derivation ℤ K K)(v:Valuation K Γ){B:Γ}(hb:0<B)
  (h:∀i<N,((i+1:ℕ):K)≠0)(u:∀i<N,v ((i+1:ℕ):K)=1)(valY20:ℕ→K)
  (hy:∀i<4,δ (valY20 i)=valY20 (i+1)):(taylor δ v B hb h).Chain valY20 (valY20 4):=by
 refine⟨rfl,?_⟩
 intro j hj i hi
 rw[rIU δ v hb h u _ hi,rIU δ v hb h u _ hi.le,
   Function.iterate_succ_apply,hy j hj,pow_succ,mul_assoc]
 rfl
theorem rIB(δ:Derivation ℤ K K)(v:Valuation K Γ){B D:Γ}(hb:0<B)
  (h:∀i<N,((i+1:ℕ):K)≠0)(u:∀i<N,v ((i+1:ℕ):K)=1)
  {U V:Γ}{valY20:ℕ→K}(hd:B≤D)(h₁:D≤1)
  (w:∀i≤N,v (δ^[i] x)≤1):
  (taylor δ v B hb h).Cost valY20 U V D x 1:=by
 intro s hs hs' k hk _
 refine⟨w 0 (Nat.zero_le _),?_⟩
 intro i hi hi'
 rw[rIA,rIU δ v hb h u _ (hi.trans hk)]
 calc
  _≤1*B*1:=by
   apply mul_le_mul' _ (pow_le_one₀ hs.le hs')
   apply mul_le_mul' (w _ (hi.trans hk))
   simpa using pow_le_pow_of_le_one hb.le (hd.trans h₁) (show 1≤ i by omega)
  _≤_:=by simpa
end Jet
end aaa.rIx
end
end
section
noncomputable section
namespace aaa.rIx
open Finset
variable{K Γ:Type} [Field K][LinearOrderedCommGroupWithZero Γ]
variable{N n k l d i q r h:ℕ}{x y a W:K}{A B:Γ}
namespace Jet
variable{J:Jet K Γ N}
variable{f:ℕ→K}{L:ℕ}{P H V g ρ valX20 y₀:Γ}
theorem rIN(hp:1≤P)(eq:y₀*P^r=A)
  (hi:i≤q-r)(hr:r≤q):
  (A*B^(q-i))*(B*P)^i≤y₀*(B*P)^q:=by
 rw[←eq,mul_pow,mul_pow]
 calc
  _=y₀*(B^(q-i)*B^i)*(P^r*P^i):=by simp only[mul_assoc,mul_left_comm,mul_comm]
  _≤_:=by
   rw[←pow_add,←pow_add,Nat.sub_add_cancel (show i≤q by omega),←mul_assoc]
   exact mul_le_mul' le_rfl (pow_le_pow_right₀ hp (by omega))
theorem Gap.rI0{valZ20:ℕ→Γ}(a₀:J.Gap W a f B A P valZ20 q r)
  (hr:0<r)(hq:r≤q)(h:∀i≤q-r,J.v (f i)≤valZ20 i):J.v W≤B:=by
 by_contra! hw
 have hx:=lt_trans a₀.rIZ hw
 have hv:=mul_pos a₀.rIY (pow_pos hx q)
 have hlt:J.v (∑i∈range (q-r+1),f i*W^i)<J.v a*J.v W^q:=by
  apply J.v.map_sum_lt hv.ne'
  intro i hi
  have hi':i≤q-r:=Nat.lt_succ_iff.mp (mem_range.mp hi)
  have h1:i<q:=by omega
  have h':valZ20 i≤J.v a*B^(q-i):=by
   apply le_of_mul_le_mul_right _ (pow_pos a₀.rIZ i)
   rw[mul_assoc,←pow_add,Nat.sub_add_cancel h1.le]
   exact(a₀.cost i hi').2
  rw[map_mul,map_pow]
  calc
   _≤J.v a*B^(q-i)*J.v W^i:=mul_le_mul' ((h i hi').trans h') le_rfl
   _<J.v a*J.v W^(q-i)*J.v W^i:=by
    apply mul_lt_mul_of_pos_right _ (pow_pos hx i)
    exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hw zero_le (by omega)) a₀.rIY
   _=J.v a*J.v W^q:=by rw[mul_assoc,←pow_add,Nat.sub_add_cancel h1.le]
 rw[←a₀.acv,map_mul,map_pow] at hlt
 exact lt_irrefl _ hlt
theorem clear(hg:ρ*(H*V*P)=g)(ha:y₀*P^r=A)
  (h:(valX20*ρ^i)^L≤(B*P)^L*P^i):
  (g^i*valX20)^(r*L)*y₀^(L+(L+1)*i) ≤
   ((H*V)^i*B)^(r*L)*A^(L+(L+1)*i):=by
 have hc:(g^i*valX20)^L≤((H*V)^i*B)^L*P^(L+(L+1)*i):=by
  calc
   _=(valX20*ρ^i)^L*((H*V*P)^i)^L:=by
    rw[←mul_pow,mul_assoc,←mul_pow,hg,mul_comm valX20]
   _≤((B*P)^L*P^i)*((H*V*P)^i)^L:=mul_le_mul' h le_rfl
   _=_:=by
    rw[mul_pow,mul_pow (H*V) P,mul_pow,mul_pow ((H*V)^i),←pow_mul P i L,
     show L+(L+1)*i=L+i+i*L by ring,pow_add P (L+i),pow_add P L]
    simp only[mul_assoc,mul_left_comm,mul_comm]
 rw[Nat.mul_comm r L,pow_mul,pow_mul]
 apply(mul_le_mul' (pow_le_pow_left₀ zero_le hc r) le_rfl).trans
 rw[mul_pow,pow_right_comm P _ r,mul_assoc,mul_comm _ (y₀^_),←mul_pow,ha]
theorem aDf{U:Γ}{c j b e:ℕ}
  (h:(g^i*valX20)^(r*L)*y₀^(L+(L+1)*i) ≤
   (((U^c*V^j)*V)^i*(U*V^4))^(r*L)*(U^b*V^e)^(L+(L+1)*i)):
  (g^i*valX20)^(r*L)*y₀^(L+(L+1)*i) ≤
   U^(r*L*(1+c*i)+b*(L+(L+1)*i))*V^(r*L*(4+(j+1)*i)+e*(L+(L+1)*i)):=by
 apply h.trans
 rw[mul_assoc (U^c),←pow_succ,mul_pow _ _ i,mul_mul_mul_comm _ _ U _,←pow_mul U,
  ←pow_mul V,←pow_succ,←pow_add,mul_pow,mul_pow,←pow_mul,←pow_mul,←pow_mul,←pow_mul,
  mul_mul_mul_comm,←pow_add,←pow_add]
 exact le_of_eq (by congr 2<;>ring)
end Jet
end aaa.rIx
end
end
section
noncomputable section
namespace aaa.rIx
open Finset
variable{K Γ:Type} [Field K][LinearOrderedCommGroupWithZero Γ]
variable{N n k l d i q r h:ℕ}{x y a W:K}{A B:Γ}
namespace Jet
variable{J:Jet K Γ N}
variable{valY20:ℕ→K}{U V D E:Γ}{δ:Derivation ℤ K K}{v:Valuation K Γ}
/-- An expression built from the four base coordinates and coefficients
whose derivatives up to order N are in the valuation ring. -/
inductive gd8(δ:Derivation ℤ K K) (v:Valuation K Γ) (valY20:ℕ→K)
  (U V:Γ)(N:ℕ):K→Γ→ Prop where
 | const {x:K} (h:∀i≤N,v (δ^[i] x)≤1):gd8 δ v valY20 U V N x 1
 | letter {j:ℕ} (hj:j<4):gd8 δ v valY20 U V N (valY20 j) (U*V^j)
 | zero (A:Γ):gd8 δ v valY20 U V N 0 A
 | add {x y:K} {A:Γ} (a:gd8 δ v valY20 U V N x A) (b:gd8 δ v valY20 U V N y A):
   gd8 δ v valY20 U V N (x+y) A
 | mul {x y:K} {A B:Γ} (a:gd8 δ v valY20 U V N x A) (b:gd8 δ v valY20 U V N y B):
   gd8 δ v valY20 U V N (x*y) (A*B)
 | expand {x:K} {A B:Γ} (a:gd8 δ v valY20 U V N x A) (h:A≤B):gd8 δ v valY20 U V N x B
theorem gd8.first(h:gd8 δ v valY20 U V N x A)(hy:∀j<4,v (valY20 j)≤U*V^j):
  v x≤A:=by
 induction h with
 | const t=>exact t 0 (Nat.zero_le _)
 | letter hi=>exact hy _ hi
 | zero=>rw[map_zero];exact zero_le
 | add _ _ hx hy'=>exact v.map_add_le hx hy'
 | mul _ _ hx hy'=>rw[map_mul];exact mul_le_mul' hx hy'
 | expand _ h ih=>exact ih.trans h
theorem gd8.raise(h:gd8 δ v valY20 U V N x A)
  {w:Valuation K Γ}{k:ℕ}(hw:∀u,w u=v u^k):
  gd8 δ w valY20 (U^k) (V^k) N x (A^k):=by
 induction h with
 | const t=>
  rw[one_pow]
  exact .const fun i hi=>by rw[hw];exact pow_le_one₀ zero_le (t i hi)
 | letter hi=>rw[mul_pow,pow_right_comm V];exact .letter hi
 | zero=>exact .zero _
 | add _ _ hx hy=>exact hx.add hy
 | mul _ _ hx hy=>rw[mul_pow];exact hx.mul hy
 | expand _ h ih=>exact ih.expand (pow_le_pow_left₀ zero_le h _)
theorem gd8.one(δ:Derivation ℤ K K)(v:Valuation K Γ)(valY20:ℕ→K)
  (U V:Γ)(N:ℕ):gd8 δ v valY20 U V N 1 1:=by
 apply gd8.const
 rintro (_ | i) _
 · simp
 rw[Function.iterate_succ_apply,δ.map_one_eq_zero,iterate_zero,map_zero]
 exact zero_le
theorem gd8.pow(h:gd8 δ v valY20 U V N x A)(i:ℕ):gd8 δ v valY20 U V N (x^i) (A^i):=by
 induction i with
 | zero=>rw[pow_zero,pow_zero];exact gd8.one ..
 | succ i ih=>rw[pow_succ,pow_succ];exact ih.mul h
theorem gd8.sum{ι:Type}{s:Finset ι}{f:ι→K}
  (h:∀i∈s,gd8 δ v valY20 U V N (f i) A):
  gd8 δ v valY20 U V N (∑i∈s,f i) A:=by
 classical
 induction s using Finset.induction_on with
 | empty=>rw[sum_empty];exact .zero _
 | insert a s hn ih=>
  rw[sum_insert hn]
  exact(h _ (mem_insert_self ..)).add (ih (fun _ hi=>h _ (mem_insert_of_mem hi)))
theorem gd8.prod{ι:Type}{s:Finset ι}{f:ι→K}{g:ι→Γ}
  (h:∀i∈s,gd8 δ v valY20 U V N (f i) (g i)):
  gd8 δ v valY20 U V N (∏i∈s,f i) (∏i∈s,g i):=by
 classical
 induction s using Finset.induction_on with
 | empty=>rw[prod_empty,prod_empty];exact gd8.one ..
 | insert a s hn ih=>
  rw[prod_insert hn,prod_insert hn]
  exact(h _ (mem_insert_self ..)).mul (ih (fun _ hi=>h _ (mem_insert_of_mem hi)))
theorem gd8.cost(a₀:gd8 δ v valY20 U V N x A)
  (hb:0<B)(h:∀i<N,((i+1:ℕ):K)≠0)
  (u:∀i<N,v ((i+1:ℕ):K)=1)(hd:B≤D)(h1:D≤1):
  (taylor δ v B hb h).Cost valY20 U V D x A:=by
 induction a₀ with
 | const t=>exact rIB δ v hb h u hd h1 t
 | letter hi=>exact Cost.letter hi
 | zero=>
  intro s hs hs' k hk a
  exact⟨by rw[map_zero];exact zero_le,fun i hi _=>by simp[size]⟩
 | add _ _ hx hy=>
  intro s hs hs' k hk a
  have l:=hx s hs hs' k hk a
  have r:=hy s hs hs' k hk a
  exact⟨v.map_add_le l.base r.base,fun i hi hh=>rIz (l.inc _ hi hh) (r.inc _ hi hh)⟩
 | mul _ _ hx hy=>exact hx.mul hy h1
 | expand _ hb ih=>exact ih.expand hb
end Jet
end aaa.rIx
end
end
section
noncomputable section
namespace aaa.rIx
open Finset
variable{K Γ:Type} [Field K][LinearOrderedCommGroupWithZero Γ]
variable{N n k l d i q r h:ℕ}{x y a W:K}{A B:Γ}
namespace Jet
variable{J:Jet K Γ N}
variable{valY20 F f:ℕ→K}{U V D H P R:Γ}{δ:Derivation ℤ K K}{v:Valuation K Γ}
variable{L p:ℕ}{G C:K}
/-- Data of the two relations on the function field and the fixed bidegree scales. -/
structure Law(δ:Derivation ℤ K K) (v:Valuation K Γ) (valY20:ℕ→K)
  (U V H A:Γ)(G C a:K)(F f:ℕ→K)(N h q r:ℕ):Prop where
 u:1≤U
 v₁:1≤V
 initial:∀i<4,v (valY20 i)≤U*V^i
 a6O:∀i<4,δ (valY20 i)=valY20 (i+1)
 order:0<h
 rIQ:h≤N
 roots:0<r
 degree:r≤q
 aGe:G≠0
 ahF:a≠0
 ode:G*δ^[h] (valY20 4)=C + ∑i∈range h,F i*δ^[i] (valY20 4)
 gap:a*(valY20 4)^q= ∑i∈range (q-r+1),f i*(valY20 4)^i
 g:gd8 δ v valY20 U V N G H
 c:gd8 δ v valY20 U V N C (H*(U*V^4)*V^h)
 b:∀i<h,gd8 δ v valY20 U V N (F i) (H*V^(h-i))
 first:gd8 δ v valY20 U V N a A
 adu:∀i≤q-r,gd8 δ v valY20 U V N (f i) (A*(U*V^4)^(q-i))
theorem Law.raise(s:Law δ v valY20 U V H A G C a F f N h q r){w:Valuation K Γ}
  (hw:∀x,w x=v x^k):Law δ w valY20 (U^k) (V^k) (H^k) (A^k) G C a F f N h q r:=by
 refine⟨one_le_pow₀ s.u,one_le_pow₀ s.v₁,?_,s.a6O,s.order,s.rIQ,s.roots,s.degree,
  s.aGe,s.ahF,s.ode,s.gap,s.g.raise hw,?_,?_,s.first.raise hw,?_⟩
 · intro i hi
   rw[hw,pow_right_comm V,←mul_pow]
   exact pow_le_pow_left₀ zero_le (s.initial _ hi) k
 · simpa only[mul_pow,pow_right_comm V _ k] using s.c.raise hw
 · intro i hi
   simpa only[mul_pow,pow_right_comm V _ k] using (s.b i hi).raise hw
 intro i hi
 have e:=(s.adu i hi).raise hw
 rw[mul_pow,pow_right_comm (U*V^4),mul_pow U,pow_right_comm V] at e
 exact e
theorem Law.gb5(s:Law δ v valY20 U V H A G C a F f N h q r)
  (hp:1≤P)(ha:v a*P^r=A)(hr:0<R)(he:R*(H*V*P)=v G)
  (hn:∀i<N,((i+1:ℕ):K)≠0)(hν:∀i<N,v ((i+1:ℕ):K)=1):
  (taylor δ v R hr hn).Control valY20 (fun i=>δ^[i] (valY20 4)) G C F U V (R*(V*P)) (U*V^4*P) H h ∧
  (taylor δ v R hr hn).Gap (valY20 4) a f (U*V^4*P) A P (fun i=>A*(U*V^4)^(q-i)) q r:=by
 have huv:=lt_of_lt_of_le zero_lt_one s.u
 have hv:=lt_of_lt_of_le zero_lt_one s.v₁
 have hp':=lt_of_lt_of_le zero_lt_one hp
 have hg:=lt_of_le_of_ne zero_le (v.ne_zero_iff.mpr s.aGe).symm
 have hz:=lt_of_le_of_ne zero_le (v.ne_zero_iff.mpr s.ahF).symm
 have hb:=s.g.first s.initial
 have hh:=hg.trans_le hb
 have eq:H*(R*(V*P))=v G:=by
  rw[←he];simp only[mul_assoc,mul_left_comm,mul_comm]
 have hD:R*(V*P)≤1:=by
  apply le_of_mul_le_mul_left _ hh
  rw[eq,mul_one];exact hb
 have hR:R≤R*(V*P):=by simpa using mul_le_mul' (le_refl R) (one_le_mul_of_one_le_of_one_le s.v₁ hp)
 have hframe:(taylor δ v R hr hn).Frame U V (R*(V*P)) (U*V^4*P):=by
  refine⟨s.u,s.v₁,hD,?_,?_,?_⟩
  · exact mul_le_mul' (le_refl R) (by simpa using mul_le_mul' (le_refl V) hp)
  · change R*_≤_
    rw[show V^4=V^3*V by rw[pow_succ]];exact le_of_eq (by simp only[mul_assoc,mul_left_comm,mul_comm])
  simpa using mul_le_mul' (le_refl (U*V^4)) hp
 refine⟨⟨rIO δ v hr hn hν valY20 s.a6O,hframe,s.initial,s.order,eq,
  ⟨hg,rIP δ v hr hn hν _,s.ode⟩,s.g.cost hr hn hν hR hD,s.c.cost hr hn hν hR hD,
  fun i hi=>(s.b i hi).cost hr hn hν hR hD⟩,?_⟩
 refine⟨mul_pos (mul_pos huv (pow_pos hv 4)) hp',hp,s.gap,hz,ha.ge,?_⟩
 intro i hi
 have hA:=hz.trans_le (s.first.first s.initial)
 exact⟨mul_pos hA (pow_pos (mul_pos huv (pow_pos hv 4)) _),rIN hp ha hi s.degree⟩
end Jet
end aaa.rIx
end
end
section
noncomputable section
namespace aaa.rIx
open Finset
variable{K Γ:Type} [Field K][LinearOrderedCommGroupWithZero Γ]
variable{N n k l d i q r h:ℕ}{x y a W:K}{A B:Γ}
namespace Jet
variable{J:Jet K Γ N}
variable{valY20 F f:ℕ→K}{U V D H P R:Γ}{δ:Derivation ℤ K K}{v:Valuation K Γ}
variable{L p:ℕ}{G C:K}
theorem Law.hEN[CharP K p](s:Law δ v valY20 U V H A G C a F f N h q r)
  (hchar:N<p)(amB:h*L*r+(h-1)*q≤N)
  (hp:1≤P)(ha:v a*P^r=A)(hr:0<R)(he:R*(H*V*P)=v G)
  (roots:∀i,0< i→i<h→U*V^4*P<v (δ^[i] (valY20 4))*R^i →
   ∃t:Γ,0<t∧(v (δ^[i] (valY20 4))*R^i)*(t^h)^i=U*V^4*P):
  ∀i≤N,v (G^i*δ^[i] (valY20 4))^(r*L)*v a^(L+(L+1)*i) ≤
   ((H*V)^i*(U*V^4))^(r*L)*A^(L+(L+1)*i):=by
 have hν (i) (hi:i<N):=rIT (p:=p) v (show 0< i+1 by omega) (by omega)
 have hn (i) (hi:i<N):((i+1:ℕ):K)≠0:=by
  intro z
  have hh:=hν i hi
  rw[z,map_zero] at hh
  exact zero_ne_one hh
 obtain⟨hc,hg⟩:=s.gb5 hp ha hr he hn hν
 have hR:R≤R*(V*P):=by
  simpa using mul_le_mul' (le_refl R) (one_le_mul_of_one_le_of_one_le s.v₁ hp)
 have hh:=hc.frame.d
 have hzero:v (valY20 4)≤U*V^4*P:=hg.rI0 s.roots s.degree
  (fun i hi=>(s.adu i hi).first s.initial)
 have hroots (i:ℕ) (hi:0< i) (hi':i<h)
   (u:U*V^4*P<(taylor δ v R hr hn).size (valY20 4) i):
   ∃t:Γ,0<t∧(taylor δ v R hr hn).size (valY20 4) i*(t^h)^i=U*V^4*P:=by
  rw[rIU δ v hr hn hν _ (hi'.le.trans s.rIQ)] at u ⊢
  exact roots i hi hi' u
 have pay:=hc.bfK hg s.roots s.degree s.rIQ amB (s.first.cost hr hn hν hR hh)
  (fun i hi=>(s.adu i hi).cost hr hn hν hR hh) hzero hroots
 intro i hi
 have ht:(taylor δ v R hr hn).size (valY20 4) i^L≤(U*V^4*P)^L*P^i:=pay _ hi
 rw[rIU δ v hr hn hν _ hi] at ht
 rw[map_mul,map_pow]
 exact clear he ha ht
theorem rIJ{s:ℕ}{valZ20 W:Γ}(hz:0<valZ20)(hw:valZ20^s<W^s)
  (hs:h*i∣s):
  ∃t:Γ,0<t∧W^s*(t^h)^i=valZ20^s:=by
 have hp:0<W:=by
  by_contra! hy
  have hh:W≤valZ20:=hy.trans hz.le
  exact hw.not_ge (pow_le_pow_left₀ zero_le hh _)
 obtain⟨m,hm⟩:=hs
 refine⟨(valZ20/W)^m,pow_pos (div_pos hz hp) m,?_⟩
 rw[←pow_mul,←pow_mul,Nat.mul_comm m _,←hm,div_pow,mul_div_cancel₀ _ (pow_pos hp s).ne']
theorem rII(h0:0<h)(hi:0< i)(hi':i<h):h*i∣h.factorial:=by
 cases h with
 | zero=>omega
 | succ h=>
  rw[Nat.factorial_succ]
  exact Nat.mul_dvd_mul_left _ (Nat.dvd_factorial hi (by omega))
end Jet
end aaa.rIx
end
end
section
noncomputable section
namespace aaa.rIx
open Finset
variable{K Γ:Type} [Field K][LinearOrderedCommGroupWithZero Γ]
variable{N n k l d i q r h:ℕ}{x y a W:K}{A B:Γ}
namespace Jet
variable{J:Jet K Γ N}
variable{valY20 F f:ℕ→K}{U V D H P R:Γ}{δ:Derivation ℤ K K}{v:Valuation K Γ}
variable{L p:ℕ}{G C:K}
open aaa.bn8
def gaW(δ:Derivation ℤ K K)(v:Valuation K Γ)(valY20:ℕ→K)
  (U V H A:Γ)(G a:K)(N L r:ℕ):Prop:=
 ∀i≤N,v (G^i*δ^[i] (valY20 4))^(r*L)*v a^(L+(L+1)*i) ≤
   ((H*V)^i*(U*V^4))^(r*L)*A^(L+(L+1)*i)
theorem gaW.down{w:Valuation K Γ}(hk:0<k)(hw:∀u,w u=v u^k)
  (t:gaW δ w valY20 (U^k) (V^k) (H^k) (A^k) G a N L r):
  gaW δ v valY20 U V H A G a N L r:=by
 intro i hi
 apply le_of_pow_le_pow_left₀ hk.ne' zero_le
 have hh:=t i hi
 rw[hw,hw] at hh
 simpa only[mul_pow,pow_right_comm _ _ k] using hh
theorem Law.rIK[CharP K p](s:Law δ v valY20 U V H A G C a F f N h q r)
  (hchar:N<p)(amB:h*L*r+(h-1)*q≤N)
  (hp:1≤P)(ha:v a*P^r=A):
  gaW δ v valY20 U V H A G a N L r:=by
 have hG:=lt_of_le_of_ne zero_le (v.ne_zero_iff.mpr s.aGe).symm
 have hh:=hG.trans_le (s.g.first s.initial)
 have h1:=zero_lt_one.trans_le hp
 have hu:=zero_lt_one.trans_le s.u
 have hv:=zero_lt_one.trans_le s.v₁
 let R:=v G/(H*V*P)
 have hq':=mul_pos (mul_pos hh hv) h1
 have hr:0<R:=div_pos hG hq'
 have he:R*(H*V*P)=v G:=div_mul_cancel₀ _ hq'.ne'
 let m:=h.factorial
 have hm:0< m:=Nat.factorial_pos _
 let w:=bGJ v m hm
 have hw (x):w x=v x^m:=rfl
 apply gaW.down hm hw
 refine(s.raise hw).hEN (P:=P^m) hchar amB (one_le_pow₀ hp) ?_ (pow_pos hr m) ?_ ?_
 · rw[hw,pow_right_comm P,←mul_pow,ha]
 · rw[hw,←mul_pow,←mul_pow,←mul_pow,he]
 · intro i hi hi' hbig
   have e:(U^m)*(V^m)^4*(P^m)=(U*V^4*P)^m:=by
    rw[mul_pow,mul_pow,pow_right_comm V]
   have e':w (δ^[i] (valY20 4))*(R^m)^i=(v (δ^[i] (valY20 4))*R^i)^m:=by
    rw[hw,mul_pow,pow_right_comm R]
   rw[e,e'] at hbig ⊢
   exact rIJ (mul_pos (mul_pos hu (pow_pos hv 4)) h1) hbig (rII s.order hi hi')
theorem Law.aKV[CharP K p](s:Law δ v valY20 U V H A G C a F f N h q r)
  (hchar:N<p)(amB:h*L*r+(h-1)*q≤N):
  gaW δ v valY20 U V H A G a N L r:=by
 have hw (x):bGJ v r s.roots x=v x^r:=rfl
 have ha:=lt_of_le_of_ne zero_le (v.ne_zero_iff.mpr s.ahF).symm
 apply gaW.down s.roots hw
 apply(s.raise hw).rIK hchar amB (P:=A/v a)
 · rw[le_div_iff₀ ha,one_mul]
   exact s.first.first s.initial
 rw[hw,←mul_pow,mul_div_cancel₀ _ ha.ne']
theorem Law.f49[CharP K p]{c j b e:ℕ}
  (s:Law δ v valY20 U V (U^c*V^j) (U^b*V^e) G C a F f N h q r)
  (hchar:N<p)(amB:h*L*r+(h-1)*q≤N):
  ∀i≤N,v (G^i*δ^[i] (valY20 4))^(r*L)*v a^(L+(L+1)*i) ≤
   U^(r*L*(1+c*i)+b*(L+(L+1)*i))*V^(r*L*(4+(j+1)*i)+e*(L+(L+1)*i)):=by
 intro i hi
 rw[map_mul,map_pow]
 apply aDf
 rw[←map_pow,←map_mul]
 exact s.aKV hchar amB i hi
end Jet
end aaa.rIx
end
end
section
noncomputable section
namespace aaa.bn8
open Finset Polynomial
variable{Γ K:Type} [LinearOrderedCommGroupWithZero Γ][Field K]
namespace bGE
variable{A B d:ℕ}{valY20:ℕ→K}{F:bGE K}
def Base(F:bGE K)(v:Valuation K Γ):= ∀c∈F.part 0,v c≤1
def bGF(F:bGE K)(A B:ℕ)(valY20:ℕ→K):Prop:=
 ∀i<4, ∀j<4, ∀(m n e:ℕ),m+n≤A*e→i*m+j*n≤B*e →
  valY20 i^m*valY20 j^n∈F.part e
def bGG(F:bGE K)(A B:ℕ)(valY20:ℕ→K)(y:K)(d:ℕ):Prop:=
 ∀(Γ:Type) [LinearOrderedCommGroupWithZero Γ] (v:Valuation K Γ) (U V:Γ),
  F.Base v→1≤U→1≤V→(∀i<4,v (valY20 i)≤U*V^i) →
  v y≤(U^A*V^B)^d
theorem bGF.faces(box:F.bGF A B valY20)
  (v:Valuation K Γ)(T:Γ)(ht:1≤T)
  (h:∀n, ∀x∈F.part n,v x≤T^n):
  Faces A B (fun i=>v (valY20 i)) T:=by
 have single (i:ℕ) (hi:i<4) (m e:ℕ) (hl:m≤A*e) (hu:i*m≤B*e):
   v (valY20 i)^m≤T^e:=by
  have hv:=h _ _ (box i hi i hi m 0 e (by simpa) (by simpa))
  simpa using hv
 refine⟨ht,?_,?_,?_⟩
 · intro j hj hl
   simpa using single j hj A 1 (by simp) (by simpa[mul_comm] using hl)
 · intro i hi hu
   exact single i hi B i hu.le (by rw[mul_comm])
 intro i hi j hj hu hl
 have hij:j≤ i:=by
  by_contra! hji
  exact(not_le.mpr hu) ((Nat.mul_le_mul_left A hji.le).trans hl)
 have he:B-A*j+(A*i-B)≤A*(i-j):=by
  rw[Nat.mul_sub]
  omega
 have he':i*(B-A*j)+j*(A*i-B)≤B*(i-j):=by
  have hu':=Nat.sub_add_cancel hu.le
  have hl':=Nat.sub_add_cancel hl
  have hij':=Nat.sub_add_cancel hij
  nlinarith only[congrArg (fun x=>i*x) hl',congrArg (fun x=>j*x) hu',
   congrArg (fun x=>B*x) hij']
 have hv:=h _ _ (box i hi j hj _ _ _ he he')
 rwa[map_mul,map_pow,map_pow] at hv
theorem bGG.bGI{x:K}{a b m:ℕ}(ha:a*m≤A*d)(hb:b*m≤B*d)
  (h:∀(Γ:Type)[LinearOrderedCommGroupWithZero Γ](v:Valuation K Γ)(U V:Γ),
   F.Base v→1≤U→1≤V→(∀i<4,v (valY20 i)≤U*V^i)→v x≤U^a*V^b):
  F.bGG A B valY20 (x^m) d:=by
 intro Γ _ v U V hf hu hv hY
 rw[map_pow,mul_pow,←pow_mul,←pow_mul]
 apply(pow_le_pow_left₀ zero_le (h Γ v U V hf hu hv hY) m).trans
 rw[mul_pow,←pow_mul,←pow_mul]
 exact mul_le_mul' (pow_le_pow_right₀ hu ha) (pow_le_pow_right₀ hv hb)
variable{L:Type} [Field L][Algebra (Polynomial K) L][IsFractionRing (Polynomial K) L]
def bGK(K L:Type)[Field K][Field L][Algebra (Polynomial K) L]:K →+* L:=
 (algebraMap (Polynomial K) L).comp Polynomial.C
theorem aem(x:K)(d:ℕ):tag L x d=bGK K L x*(tag L (1:K) 1)^d:=by
 have h0:bGK K L x=tag L x 0:=by simp[bGK,tag]
 rw[h0,bGO,bGM,zero_add,mul_one,one_pow,mul_one]
theorem bGN:tag L (1:K) 1≠0:=by
 intro h
 have he:monomial 1 (1:K)=0:=IsFractionRing.injective (Polynomial K) L
  (show algebraMap (Polynomial K) L (monomial 1 (1:K))=algebraMap (Polynomial K) L 0 by rw[map_zero];exact h)
 have ht:=congrArg (fun p:(Polynomial K)=>p.coeff 1) he
 simp[coeff_monomial] at ht
/-- Restrict each test valuation on K(t) to K, then raise it once to realize
the two box scales. -/
theorem bGG.valued{y:K}(hy:F.bGG A B valY20 y d)
  (ha:0<A)(box:F.bGF A B valY20)
  (valZ20:ValuationSubring L)(hZ:F.ring L≤valZ20.toSubring):
  valZ20.valuation (tag L y d)≤1:=by
 let v:=valZ20.valuation.comap (bGK K L)
 let t:=tag L (1:K) 1
 let T:=(valZ20.valuation t)⁻¹
 have ht:0<valZ20.valuation t:=by
  exact lt_of_le_of_ne zero_le (Ne.symm ((_root_.map_ne_zero valZ20.valuation).mpr bGN))
 have hT:1≤T:=by
  apply(one_le_inv₀ ht).mpr
  apply(valZ20.valuation_le_one_iff t).mpr
  exact hZ (F.tag_mem.mpr (F.mono (Nat.zero_le _) F.one))
 have test (x:K) (n:ℕ):valZ20.valuation (tag L x n)≤1↔v x≤T^n:=by
  rw[aem,map_mul,map_pow]
  change v x*(valZ20.valuation t)^n≤1↔v x≤(valZ20.valuation t)⁻¹^n
  rw[inv_pow,←one_div,le_div_iff₀ (pow_pos ht _)]
 have level (n:ℕ) (x:K) (hx:x∈F.part n):v x≤T^n:=
  (test x n).mp ((valZ20.valuation_le_one_iff _).mpr (hZ (F.tag_mem.mpr hx)))
 obtain⟨r,U,V,hr,hu,hv,he,hY⟩:=(box.faces v T hT level).bGL ha
 have hb:F.Base (bGJ v r hr):=by
  intro x hx
  have h:v x≤1:=by simpa using level 0 x hx
  change v x^r≤1
  simpa using pow_le_pow_left₀ zero_le h r
 have hy':=hy _ (bGJ v r hr) U V hb hu hv hY
 apply(test y d).mpr
 apply le_of_pow_le_pow_left₀ hr.ne' zero_le
 rw[pow_right_comm T d r,←he]
 exact hy'
/-- Uniform transfer to original chart sections with a constant shift. -/
theorem bGG.sections{y f g:K}{w:ℕ}(hy:F.bGG A B valY20 y d)
  (ha:0<A)(box:F.bGF A B valY20)
  (he:g*y=f)(hg:g∈F.part w)(hf:f∈F.part w):
  ∃m:ℕ, ∀n:ℕ, ∃p∈F.part (m*w+n*d),g^m*f^n=g^n*p:=
 F.bGH (L:=FractionRing (Polynomial K)) he hg hf (hy.valued ha box)
end bGE
end aaa.bn8
end
end
section

end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.bn8
open Finset MvPolynomial abk.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
variable{E F:Type} [Field E][Field F]{B:Box J}{φ:Poly E →+* F}
def frame(B:Box J)(φ:Poly E →+* F):bGE F where
 part n:={x | ∃f:Poly E,(B.aeX E).lifts f n∧φ f=x}
 zero n:=⟨0,⟨0,by simp,by simp⟩,map_zero φ⟩
 one:=⟨1,⟨1,by simp,by simp⟩,map_one φ⟩
 plus:=by
  rintro n _ _ ⟨p,⟨p',hp,he⟩,rfl⟩ ⟨q,⟨q',hq,hf⟩,rfl⟩
  exact⟨p+q,⟨p'+q',(totalDegree_add ..).trans (max_le hp hq),by rw[map_add,he,hf]⟩,map_add ..⟩
 minus:=by
  rintro n _ ⟨p,⟨p',hp,he⟩,rfl⟩
  exact⟨-p,⟨-p',by simpa using hp,by rw[map_neg,he]⟩,map_neg ..⟩
 times:=by
  rintro m n _ _ ⟨p,hp,rfl⟩ ⟨q,hq,rfl⟩
  exact⟨p*q,boo.dTn hp hq,map_mul ..⟩
 mono:=by
  rintro m n _ h ⟨p,hp,rfl⟩
  exact⟨p,boo.dTm hp h,rfl⟩
def coord(φ:Poly E →+* F)(i:ℕ):=
 if h:i<4 then φ (MvPolynomial.X ⟨i,h⟩) else 0
theorem boxes(φ:Poly E →+* F)(hS:B.S=fun _=>1)(hT:B.T=Fin.val):
  (frame B φ).bGF B.a B.b (coord φ):=by
 intro i hi j hj m n e hs ht
 refine⟨(MvPolynomial.X (⟨i,hi⟩:J))^m*(MvPolynomial.X (⟨j,hj⟩:J))^n,B.lift ?_ ?_,?_⟩
 · rw[hS]
   apply abo.mono ((abo.var _).pow m |>.mul ((abo.var _).pow n))
   simpa using hs
 · rw[hT]
   apply abo.mono ((abo.var _).pow m |>.mul ((abo.var _).pow n))
   simpa[Nat.mul_comm m i,Nat.mul_comm n j] using ht
 rw[map_mul,map_pow,map_pow,coord,coord,dif_pos hi,dif_pos hj]
theorem bounded(B:Box J)(φ:Poly E →+* F)(p:Poly E):
  ∃n,φ p∈(frame B φ).part n:=by
 obtain⟨q,hq⟩:=(B.aeX E).surjective p
 exact⟨q.totalDegree,p,⟨q,le_rfl,hq⟩,rfl⟩
theorem constant(B:Box J)(φ:Poly E →+* F)(a:E):
  φ (MvPolynomial.C a)∈(frame B φ).part 0:=by
 refine⟨_,B.lift ?_ ?_,rfl⟩
 · exact(abo.const a).mono (Nat.zero_le _)
 · exact(abo.const a).mono (Nat.zero_le _)
variable{G:Ideal (Poly E)}{f g:Poly E}{d:ℕ}
def Clear(B:Box J)(G:Ideal (Poly E))(f g:Poly E)(d:ℕ):Prop:=
 ∃m s:ℕ, ∀n:ℕ, ∃p,(B.aeX E).lifts p (s+n*d)∧g^m*f^n-g^n*p∈G
theorem dTl{y:F}
  (hS:B.S=fun _=>1)(hT:B.T=Fin.val)(hk:RingHom.ker φ=G)
  (he:φ g*y=φ f)(hy:(frame B φ).bGG B.a B.b (coord φ) y d):
  Clear B G f g d:=by
 obtain⟨i,hi⟩:=bounded B φ f
 obtain⟨j,hj⟩:=bounded B φ g
 have ha:0<B.a:=(B.positive 0).trans (B.first 0)
 obtain⟨m,hm⟩:=hy.sections ha (boxes φ hS hT) he
  ((frame B φ).mono (le_max_right i j) hj) ((frame B φ).mono (le_max_left i j) hi)
 refine⟨m,m*(max i j),fun n=> ?_⟩
 obtain⟨_,⟨p,hp,rfl⟩,h⟩:=hm n
 refine⟨p,hp,?_⟩
 rw[←hk,RingHom.mem_ker,map_sub,map_mul,map_mul,map_pow,map_pow,map_pow,h,sub_self]
theorem dHc{y:F}{a b D:ℕ}
  (hS:B.S=fun _=>1)(hT:B.T=Fin.val)(hk:RingHom.ker φ=G)
  (he:φ g*y=φ f)(ha:a*D≤B.a*d)(hb:b*D≤B.b*d)
  (hv:∀(Γ:Type)[LinearOrderedCommGroupWithZero Γ](v:Valuation F Γ)(U V:Γ),
   (∀c,v (φ (MvPolynomial.C c))≤1)→1≤U→1≤V →
   (∀i:J,v (φ (MvPolynomial.X i))≤U*V^i.val)→v y≤U^a*V^b):
  Clear B G (f^D) (g^D) d:=by
 apply dTl (y:=y^D) hS hT hk (by rw[map_pow,map_pow,←mul_pow,he])
 apply bGE.bGG.bGI ha hb
 intro Γ _ v U V hf hu hv' hY
 apply hv Γ v U V (fun c=>hf _ (constant B φ c)) hu hv'
 rintro ⟨i,hi⟩
 simpa[coord,hi] using hY i hi
end aaa.bn8
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.bn8
open Finset MvPolynomial abk.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
variable{E F:Type} [Field E][Field F]{B:Box J}{φ:Poly E →+* F}
variable{ι:Type}{T:Finset ι}{j:ι→J→E}
 {G P:Ideal (Poly E)}{f g:Poly E}{d t:ℕ}{b c:ℚ}
theorem fES(s:ℕ)(h:b*d<(t:ℚ)*c):
  ∃n:ℕ,0<n∧b*((s+n*d:ℕ):ℚ)≤((t*n:ℕ):ℚ)*c:=by
 have ht:0<(t:ℚ)*c-b*d:=sub_pos.mpr h
 obtain⟨n,hn⟩:=exists_nat_gt (b*s/((t:ℚ)*c-b*d))
 have hn':=(div_lt_iff₀ ht).mp hn
 refine⟨n+1,by omega,?_⟩
 push_cast
 linarith only[ht,hn']
theorem avoid(hp:P.IsPrime){m n:ℕ}{p:Poly E}
  (h:g^m*f^n-g^n*p∈P)(hf:f∉P)(hg:g∉P):p∉P:=by
 intro h'
 have he:=P.add_mem h (P.mul_mem_left (g^n) h')
 rw[sub_add_cancel] at he
 exact(hp.mem_or_mem he).elim (fun hh=>hg (hp.mem_of_pow_mem _ hh))
  (fun hh=>hf (hp.mem_of_pow_mem _ hh))
theorem aj2{x:J→E}{m n:ℕ}{p:Poly E}
  (h:g^m*f^n-g^n*p∈P)(ht:0<t)(hn:0<n)
  (hg:eval x g≠0)(hf:f∈afE x t):
  p∈P⊔afE x (t*n):=by
 let joinI:=P⊔afE x (t*n)
 have h₁:f^n∈joinI:=by
  apply Ideal.mem_sup_right
  rw[anC,pow_mul]
  rw[anC] at hf
  exact Ideal.pow_mem_pow hf _
 have h₂:=joinI.sub_mem (joinI.mul_mem_left (g^m) h₁) (show g^m*f^n-g^n*p∈joinI from
  Ideal.mem_sup_left h)
 rw[sub_sub_cancel] at h₂
 have h₃:eval x (g^n)≠0:=by rw[map_pow];exact pow_ne_zero _ hg
 apply boo.dOS (n:=t*n-1) h₃ _ h₂
 rw[Nat.sub_add_cancel (by exact Nat.mul_pos ht hn:1≤t*n)]
 exact le_sup_right
theorem Clear.agK(hc:Clear B G f g d)
  (hp:G.IsPrime)(hd:dim G=2)(h₁:f∉G)(h₂:g∉G)
  (ht:0<t)(hf:∀z∈T,f∈afE (j z) t)
  (hg:∀z∈T,eval (j z) g≠0)(hb:0≤b)(hpay:b*d<(t:ℚ)*c)
  (hu:aeR (B.aeX E) G T j (fun _=>1) 1 b):
  Cap (load G T j (fun _=>1)) 2 (c*coeff (B.aeX E) G 2):=by
 obtain⟨m,s,hh⟩:=hc
 obtain⟨n,hn,hs⟩:=fES s hpay
 obtain⟨p,hp',he⟩:=hh n
 exact hu.uniform (P:=G) (d:=2) hb (by decide) le_rfl hp hd (avoid hp he h₁ h₂)
  (apf hp') (fun z hz=>aj2 he ht hn (hg z hz) (hf z hz)) (Nat.mul_pos ht hn) hs
theorem Clear.curve(hc:Clear B G f g d)
  (hle:G≤P)(hp:P.IsPrime)(hd:dim P=1)(h₁:f∉P)(h₂:g∉P)
  (ht:0<t)(hf:∀z∈T,f∈afE (j z) t)
  (hg:∀z∈T,eval (j z) g≠0)(hj:Set.InjOn j (T:Set ι))
  (hpay:(d:ℚ)<(t:ℚ)*c):
  Cap (load P T j (fun _=>1)) 1 (c*coeff (B.aeX E) P 1):=by
 obtain⟨m,s,hh⟩:=hc
 obtain⟨n,hn,hs⟩:=fES (b:=1) s (by rw[one_mul];exact hpay)
 rw[one_mul] at hs
 obtain⟨p,hp',he⟩:=hh n
 have hj':=ao1 (v:=fun _=>t*n*1) hj hp hd (avoid hp (hle he) h₁ h₂)
  (apf hp') (fun z hz=>by simpa using aj2 (hle he) ht hn (hg z hz) (hf z hz))
 rw[api (w:=fun _=>1)] at hj'
 refine aoX hj' (Nat.mul_pos ht hn) ?_
 rw[←mul_assoc]
 exact mul_le_mul_of_nonneg_right hs (amq hd.le)
end aaa.bn8
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.bn8
open Finset MvPolynomial abk.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
variable{E F:Type} [Field E][Field F]{B:Box J}{φ:Poly E →+* F}
section Triangular
variable{R:Type} [CommRing R]{η:Derivation ℤ R R}{ρ z:R}{e:ℕ}
def next(η:Derivation ℤ R R)(ρ:R)(e:ℕ)(z:R):=η z-z*((e:R)*ρ)
def aAq(η:Derivation ℤ R R)(ρ:R)(e:ℕ)(z:R):ℕ→R
 | 0=>z
 | i+1=>next η ρ (e+i) (aAq η ρ e z i)
theorem kvj{I:Ideal R}(ht:Tangent η I)(hz:z∈I)(ρ:R)(e i:ℕ):
  aAq η ρ e z i∈I:=by
 induction i with
 | zero=>exact hz
 | succ i ih=>
  rw[aAq,next]
  exact I.sub_mem (ht _ ih) (Ideal.mul_mem_right _ _ ih)
theorem kvi{I:Ideal R}{n:ℕ}
  (h:∀i<n,aAq η ρ e z i∈I):af1 η I n z:=by
 have step (k i:ℕ) (hk:k+i≤n):af1 η I k (aAq η ρ e z i):=by
  induction k generalizing i with
  | zero=>intro j hj;omega
  | succ k ih=>
   have a:=ih (i+1) (by omega)
   have b:=(ih i (by omega)).mul (((e+i:ℕ):R)*ρ)
   have he:η (aAq η ρ e z i) =
     aAq η ρ e z (i+1)+aAq η ρ e z i*(((e+i:ℕ):R)*ρ):=by
    rw[aAq,next,sub_add_cancel]
   rintro (_|j) hj
   · exact h i (by omega)
   rw[Function.iterate_succ_apply,he,apd]
   exact I.add_mem (a j (by omega)) (b j (by omega))
 exact step n 0 (by omega)
end Triangular
variable{d:Derivation ℤ E E}{δ:Derivation ℤ F F}{M:aeH E J}
 {p e i j n:ℕ}{x y:F}{f g:Poly E}
/-- A term involves at most p jet factors, of total index at most e,
and no individual index exceeding n. -/
inductive dHa(φ:Poly E →+* F) (δ:Derivation ℤ F F):ℕ→ℕ→ℕ→F→ Prop
 | coeff (a:E):dHa φ δ 0 0 0 (φ (MvPolynomial.C a))
 | raw (i:ℕ):dHa φ δ 1 i i (δ^[i] (φ (MvPolynomial.X 0)))
 | sub {p e n:ℕ} {x y:F} (h:dHa φ δ p e n x) (h':dHa φ δ p e n y):
   dHa φ δ p e n (x-y)
 | mul {p e i j n:ℕ} {x y:F} (h:dHa φ δ p e n x) (h':dHa φ δ i j n y):
   dHa φ δ (p+i) (e+j) n (x*y)
 | mono {p e n p' e' n':ℕ} {x:F} (h:dHa φ δ p e n x)
   (hp:p≤p')(he:e≤e')(hn:n≤n'):dHa φ δ p' e' n' x
namespace dHa
theorem zero(φ:Poly E →+* F)(δ:Derivation ℤ F F)(p e n:ℕ):dHa φ δ p e n 0:=by
 simpa using (dHa.coeff (φ:=φ) (δ:=δ) 0).mono (Nat.zero_le p) (Nat.zero_le e) (Nat.zero_le n)
theorem add(h:dHa φ δ p e n x)(h':dHa φ δ p e n y):dHa φ δ p e n (x+y):=by
 simpa using h.sub ((zero φ δ p e n).sub h')
theorem alo(h:dHa φ δ p e n x)(c:E):dHa φ δ p e n (φ (MvPolynomial.C c)*x):=by
 simpa using ((dHa.coeff c).mono le_rfl le_rfl (Nat.zero_le n)).mul h
theorem arh(h:dHa φ δ p e n x)
  (hd:∀a:E,δ (φ (MvPolynomial.C a))=φ (MvPolynomial.C (d a))):
  dHa φ δ p (e+1) (n+1) (δ x):=by
 induction h with
 | coeff a=>rw[hd];exact(dHa.coeff _).mono le_rfl (by omega) (by omega)
 | raw i=>simpa only[Function.iterate_succ_apply'] using (dHa.raw (φ:=φ) (δ:=δ) (i+1))
 | sub _ _ ih iq=>rw[map_sub];exact ih.sub iq
 | @mul p e i j n x y hx hy ih iq=>
  rw[Derivation.leibniz,smul_eq_mul,smul_eq_mul]
  apply dHa.add
  · exact((hx.mono le_rfl le_rfl (Nat.le_succ _)).mul iq).mono le_rfl (by omega) le_rfl
  · rw[mul_comm]
    exact(ih.mul (hy.mono le_rfl le_rfl (Nat.le_succ _))).mono le_rfl (by omega) le_rfl
 | mono _ hp he hn ih=>
  exact ih.mono hp (Nat.succ_le_succ he) (Nat.succ_le_succ hn)
end dHa
structure dPq(φ:Poly E →+* F) (d:Derivation ℤ E E)
  (δ:Derivation ℤ F F)(M:aeH E J):Prop where
 init:M.value=0
 source:∀a:E,δ (φ (MvPolynomial.C a))=φ (MvPolynomial.C (d a))
 tangent:∀p,φ (M.differential d p)=φ M.D*δ (φ p)
 normal:δ (φ M.D)=φ M.R
/-- The differential is the genuine sample differential; only the price is computed in F. -/
def Row(φ:Poly E →+* F)(M:aeH E J)(δ:Derivation ℤ F F)
  (p e n:ℕ)(f:Poly E):=
 ∃x,dHa φ δ p e n x∧φ f=φ M.D^e*x
namespace Row
theorem arh(h:Row φ M δ p e n f)(u:dPq φ d δ M):
  Row φ M δ p (e+1) (n+1) (next (M.differential d) M.R e f):=by
 obtain⟨x,hx,he⟩:=h
 refine⟨δ x,hx.arh u.source,?_⟩
 rw[next,map_sub,map_mul,map_mul,map_natCast,u.tangent,he,Derivation.leibniz,
  Derivation.leibniz_pow,smul_eq_mul,smul_eq_mul,nsmul_eq_mul,smul_eq_mul,u.normal]
 cases e with
 | zero=>simp
 | succ e=>
  simp only[Nat.succ_sub_one,pow_succ,Nat.cast_succ]
  ring
theorem dO8(h:Row φ M δ p e n f)(u:dPq φ d δ M)(i:ℕ):
  Row φ M δ p (e+i) (n+i) (aAq (M.differential d) M.R e f i):=by
 induction i with
 | zero=>exact h
 | succ i ih=>exact ih.arh u
theorem mono{j k:ℕ}(h:Row φ M δ p e n f)(hp:p≤j)(hn:n≤k):
  Row φ M δ j e k f:=by
 obtain⟨x,hx,he⟩:=h
 exact⟨x,hx.mono hp le_rfl hn,he⟩
theorem zero:Row φ M δ p e n 0:=
 ⟨0,dHa.zero ..,by rw[map_zero,mul_zero]⟩
theorem mul(h:Row φ M δ p e n f)(h':Row φ M δ i j n g):
  Row φ M δ (p+i) (e+j) n (f*g):=by
 obtain⟨x,hx,he⟩:=h
 obtain⟨y,hy,hf⟩:=h'
 exact⟨x*y,hx.mul hy,by rw[map_mul,he,hf,pow_add];ring⟩
theorem sub(h:Row φ M δ p e n f)(h':Row φ M δ p e n g):
  Row φ M δ p e n (f-g):=by
 obtain⟨x,hx,he⟩:=h
 obtain⟨y,hy,hf⟩:=h'
 exact⟨x-y,hx.sub hy,by rw[map_sub,he,hf,mul_sub]⟩
theorem add(h:Row φ M δ p e n f)(h':Row φ M δ p e n g):
  Row φ M δ p e n (f+g):=by
 obtain⟨x,hx,he⟩:=h
 obtain⟨y,hy,hf⟩:=h'
 exact⟨x+y,hx.add hy,by rw[map_add,he,hf,mul_add]⟩
theorem alo(h:Row φ M δ p e n f)(c:E):
  Row φ M δ p e n (MvPolynomial.C c*f):=by
 obtain⟨x,hx,he⟩:=h
 exact⟨_,hx.alo c,by rw[map_mul,he,mul_left_comm]⟩
theorem sum{ι:Type}{s:Finset ι}{w:ι→ Poly E}
  (h:∀i∈s,Row φ M δ p e n (w i)):Row φ M δ p e n (∑i∈s,w i):=by
 induction s using Finset.induction_on with
 | empty=>rw[sum_empty];exact zero
 | @insert i s hi ih=>
  rw[sum_insert hi]
  exact(h i (mem_insert_self ..)).add (ih (fun j hj=>h j (mem_insert_of_mem hj)))
theorem prod{ι:Type}{s:Finset ι}{w:ι→ Poly E}{a:ι→ℕ}
  (h:∀i∈s,Row φ M δ 1 (a i) n (w i)):
  Row φ M δ s.card (∑i∈s,a i) n (∏i∈s,w i):=by
 induction s using Finset.induction_on with
 | empty=>
  rw[card_empty,sum_empty,prod_empty]
  exact⟨_,(dHa.coeff 1).mono le_rfl le_rfl (Nat.zero_le n),by simp⟩
 | @insert i s hi ih=>
  rw[card_insert_of_notMem hi,add_comm s.card,sum_insert hi,prod_insert hi]
  exact(h i (mem_insert_self ..)).mul (ih (fun j hj=>h j (mem_insert_of_mem hj)))
theorem flow(u:dPq φ d δ M)(i:ℕ):Row φ M δ 1 i i (M.flow d i):=by
 induction i with
 | zero=>
  rw[aeH.flow,u.init]
  exact⟨_,dHa.raw 0,by simp⟩
 | succ i ih=>
  have h:=(ih.arh u).alo ((i+1:E)⁻¹)
  rw[aeH.flow,aeH.step,MvPolynomial.C_eq_coe_nat]
  unfold next aeH.differential at h
  rwa[mul_comm _ ((i:Poly E)*M.R),mul_assoc] at h
theorem entry(u:dPq φ d δ M)(P Q:Polynomial E){k:ℕ}(hi:i<k):
  Row φ M δ 1 i i ((defect M.D (M.flow d) k P Q).coeff i):=by
 rw[boo.Data.hOj _ _ _ _ hi]
 have h (j:ℕ) (c:E):Row φ M δ 0 j i (M.D^j*MvPolynomial.C c):=
  ⟨_,(dHa.coeff c).mono le_rfl (Nat.zero_le j) (Nat.zero_le i),by rw[map_mul,map_pow]⟩
 refine(Row.mono (h _ _) (by decide) le_rfl).sub (Row.sum fun v hv=> ?_)
 have hs:v.1+v.2=i:=mem_antidiagonal.mp hv
 have hr:=(h v.1 (Q.coeff v.1)).mul ((flow u v.2).mono le_rfl (show v.2≤ i by omega))
 rw[hs] at hr
 exact hr
end Row
section Square
open Matrix
variable{I:Type} [Fintype I][DecidableEq I]
 {V W:Polynomial (Poly E)}{r k a b:ℕ}
def Slot(φ:Poly E →+* F)(M:aeH E J)(δ:Derivation ℤ F F)
  (n i j:ℕ)(f:Poly E):=f≠0→j≤ i∧Row φ M δ 1 (i-j) n f
/-- The matrix accounting follows QuinticLocal18.Pole.det, but the individual
jet index is bounded by n independently of the total order. -/
theorem determinant{U:Matrix I I (Poly E)}(l h:I→ℕ)
  (hp:∀i j,Slot φ M δ n (l i) (h j) (U i j))
  (hu:(∑i,l i)=r+∑i,h i):Row φ M δ (Fintype.card I) r n U.det:=by
 rw[Matrix.det_apply']
 refine Row.sum fun π _=> ?_
 rw[←map_intCast (MvPolynomial.C (σ:=J) (R:=E))]
 refine Row.alo ?_ _
 by_cases he: ∏i,U (π i) i=0
 · rw[he];exact Row.zero
 have hc (i:I):=hp (π i) i (prod_ne_zero_iff.mp he i (mem_univ i))
 have hw:(∑i,(l (π i)-h i))+(∑i,h i)=r+∑i,h i:=by
  rw[←sum_add_distrib]
  simp_rw [fun i=>Nat.sub_add_cancel (hc i).1]
  rwa[Equiv.sum_comp π l]
 have hv:(∑i,(l (π i)-h i))=r:=by omega
 have hm:=Row.prod (a:=fun i=>l (π i)-h i)
  (s:=univ) (w:=fun i=>U (π i) i) (fun i _=>(hc i).2)
 rwa[hv,card_univ] at hm
theorem shift(hV:∀i<k,Row φ M δ 1 i i (V.coeff i))(hi:i<k)(hn:i≤n):
  Slot φ M δ n i j ((V*Polynomial.X^j).coeff i):=by
 rw[Polynomial.coeff_mul_X_pow']
 split_ifs with hj
 · exact fun _=>⟨hj,(hV _ (by omega)).mono le_rfl (by omega)⟩
 exact fun h=>(h rfl).elim
theorem aef(hV:∀i<k,Row φ M δ 1 i i (V.coeff i))
  (hW:∀i<k,Row φ M δ 1 i i (W.coeff i))(hi:i<k)(hn:i≤n)
  (j:Col a b):Slot φ M δ n i (index j) (alu V W i j):=by
 cases j with
 | inl j=>exact shift hV hi hn
 | inr j=>exact shift hW hi hn
theorem veY(hV:∀i<k,Row φ M δ 1 i i (V.coeff i))
  (hW:∀i<k,Row φ M δ 1 i i (W.coeff i))(hb:b≤a)(hk:2*a≤k):
  Row φ M δ (2*a) (a*a-b*b) (2*a-1) (square V W (a+b) (a-b)).det:=by
 have hcard:Fintype.card (Col (a+b) (a-b))=2*a:=by
  unfold Col
  rw[Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
  omega
 have hc:=determinant (U:=square V W (a+b) (a-b)) (fun i=>(finSumFinEquiv i).val)
  index (n:=2*a-1) (fun i j=>aef hV hW ((finSumFinEquiv i).isLt.trans_le (by omega))
   (by have:=(finSumFinEquiv i).isLt;omega) j) (r:=a*a-b*b)
   (by rw[Equiv.sum_comp finSumFinEquiv Fin.val];exact(alE hb).trans (add_comm _ _))
 rwa[hcard] at hc
variable{fam:Family}
theorem dPq.check(u:dPq φ d δ M)(basis:fam.bom)
  (ι:abk.Protocol.K →+* E)(z:E)(hb:basis.d≤a)(hk:2*a≤k):
  Row φ M δ (2*a) (a*a-basis.d*basis.d) (2*a-1) (M.bpv d basis ι z k a):=by
 unfold aeH.bpv Family.bom.anr Family.bom.ans
 exact veY (fun _ h=>Row.entry u _ _ h) (fun _ h=>Row.entry u _ _ h) hb hk
end Square
end aaa.bn8
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.bn8
open Finset MvPolynomial abk.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
variable{E F:Type} [Field E][Field F]{B:Box J}{φ:Poly E →+* F}
variable{Γ:Type} [LinearOrderedCommGroupWithZero Γ]
 {v:Valuation F Γ}{U V:Γ}{m p e i n a b c j L r N:ℕ}
 {δ:Derivation ℤ F F}{M:aeH E J}
 {x y z W:F}{P f:Poly E}
namespace Balance
/-- A unit of derivative charge. -/
def unit(J₀ a₀:F)(m L:ℕ):F:=J₀^m*a₀^(L+1)
def hor(m c a L:ℕ):=m*c+a*(L+1)
def ver(m j b L:ℕ):=m*(j+1)+b*(L+1)
theorem dHe(x y z:Γ)(m L i:ℕ):
  x^m*(y^m*z^(L+1))^(i+4) =
   ((y^i*x)^m*z^(L+(L+1)*i))*(y^(4*m)*z^(3*L+4)):=by
 rw[mul_pow (y^m) _ (i+4),←pow_mul y,←pow_mul z,
  show(L+1)*(i+4)=(L+(L+1)*i)+(3*L+4) by ring,pow_add z,
  show m*(i+4)=i*m+4*m by ring,pow_add y,mul_pow (y^i),←pow_mul y]
 ac_rfl
variable{J₀ a₀:F}
theorem dHb(hj:v J₀≤U^c*V^j)(ha:v a₀≤U^a*V^b)(m L:ℕ):
  v (unit J₀ a₀ m L)≤U^hor m c a L*V^(m*j+b*(L+1)):=by
 rw[unit,map_mul,map_pow,map_pow]
 apply(mul_le_mul' (pow_le_pow_left₀ zero_le hj _) (pow_le_pow_left₀ zero_le ha _)).trans
 rw[mul_pow,mul_pow,←pow_mul U,←pow_mul V,←pow_mul U,←pow_mul V,
  hor,mul_comm c m,mul_comm j m,pow_add U,pow_add V]
 exact le_of_eq (by ac_rfl)
theorem fixed(hv:1≤V)(hj:v J₀≤U^c*V^j)(ha:v a₀≤U^a*V^b)(m L:ℕ):
  v (unit J₀ a₀ m L)≤U^hor m c a L*V^ver m j b L:=
 (dHb hj ha m L).trans (mul_le_mul' le_rfl (pow_le_pow_right₀ hv
  (by unfold ver;rw[Nat.mul_succ m j];omega)))
theorem low(hj:v J₀≤U^c*V^j)(ha:v a₀≤U^a*V^b)
  (hx:v x≤U*V^i)(m L:ℕ):
  v x^m*v (unit J₀ a₀ m L)^i≤U^m*(U^hor m c a L*V^ver m j b L)^i:=by
 apply(mul_le_mul' (pow_le_pow_left₀ zero_le hx _)
  (pow_le_pow_left₀ zero_le (dHb hj ha m L) _)).trans
 refine le_of_eq ?_
 have he:ver m j b L=m+(m*j+b*(L+1)):=by unfold ver;ring
 rw[he,pow_add V m,mul_pow,mul_pow,mul_pow,mul_pow,pow_right_comm V i m]
 simp only[mul_assoc,mul_comm,mul_left_comm]
theorem advance(hj:v J₀≤U^c*V^j)(ha:v a₀≤U^a*V^b)
  (h:v (J₀^i*x)^m*v a₀^(L+(L+1)*i) ≤
    U^(m*(1+c*i)+a*(L+(L+1)*i))*V^(m*(4+(j+1)*i)+b*(L+(L+1)*i))):
  v x^m*v (unit J₀ a₀ m L)^(i+4) ≤
    U^m*(U^hor m c a L*V^ver m j b L)^(i+4):=by
 rw[unit,map_mul,map_pow,map_pow,dHe,←map_pow,←map_mul]
 apply(mul_le_mul' h (mul_le_mul' (pow_le_pow_left₀ zero_le hj (4*m))
  (pow_le_pow_left₀ zero_le ha (3*L+4)))).trans
 refine le_of_eq ?_
 rw[mul_pow (U^c),mul_pow (U^a),mul_mul_mul_comm ((U^c)^(4*m))]
 rw[←pow_mul U,←pow_mul V,←pow_mul U,←pow_mul V,←pow_add U,←pow_add V,
  mul_mul_mul_comm,←pow_add U,←pow_add V]
 rw[mul_pow,←mul_assoc (U^m),←pow_mul U,←pow_mul V,←pow_add U]
 congr 2<;>simp only[hor,ver]<;>ring
/-- Convert the valuation estimate for W into one price per raw index.
The leading coefficient and J are used as multipliers, never differentiated. -/
theorem raw{g:F}
  (hw:δ^[4] g=W)
  (hj:v J₀≤U^c*V^j)(ha:v a₀≤U^a*V^b)
  (hlo:∀k<4,v (δ^[k] g)≤U*V^k)
  (hhi:∀i≤N,v (J₀^i*δ^[i] W)^(r*L)*v a₀^(L+(L+1)*i) ≤
    U^(r*L*(1+c*i)+a*(L+(L+1)*i))*V^(r*L*(4+(j+1)*i)+b*(L+(L+1)*i))):
  ∀k≤N+4,v (δ^[k] g)^(r*L)*v (unit J₀ a₀ (r*L) L)^k ≤
    U^(r*L)*(U^hor (r*L) c a L*V^ver (r*L) j b L)^k:=by
 intro k hk
 rcases lt_or_ge k 4 with h|h
 · exact low hj ha (hlo k h) (r*L) L
 let i:=k-4
 have he:k=i+4:=by unfold i;omega
 rw[he,Function.iterate_add_apply,hw]
 exact advance hj ha (hhi i (by omega))
end Balance
theorem dHa.aKV{H W₀ K₀:Γ}(h:dHa φ δ p e n x)
  (hc:∀a:E,v (φ (MvPolynomial.C a))≤1)
  (hW:1≤W₀)(hfee:K₀≤H)
  (hjet:∀i≤n,v (δ^[i] (φ (MvPolynomial.X 0)))^m*K₀^i≤W₀*H^i):
  v x^m*K₀^e≤W₀^p*H^e:=by
 induction h with
 | coeff a=>
  simpa using pow_le_pow_left₀ zero_le (hc a) m
 | raw i=>simpa using hjet i le_rfl
 | @sub p e n x y hx hy ih iq=>
  have hs:=mul_le_mul' (pow_le_pow_left₀ zero_le (v.map_sub x y) m) (le_refl (K₀^e))
  rcases le_total (v x) (v y) with hs'|hs'
  · rw[max_eq_right hs'] at hs
    exact hs.trans (iq hjet)
  rw[max_eq_left hs'] at hs
  exact hs.trans (ih hjet)
 | @mul p e i j n x y hx hy ih iq=>
  rw[map_mul,mul_pow,pow_add,pow_add,pow_add,mul_mul_mul_comm,
   mul_mul_mul_comm (W₀^p)]
  exact mul_le_mul' (ih hjet) (iq hjet)
 | @mono p e n p' e' n' x hx hp he hn ih=>
  obtain⟨d,rfl⟩:=Nat.exists_eq_add_of_le he
  rw[pow_add,pow_add,←mul_assoc,←mul_assoc (W₀^p')]
  exact(mul_le_mul' (ih (fun i hi=>hjet i (hi.trans hn)))
   (pow_le_pow_left₀ zero_le hfee d)).trans
   (mul_le_mul' (mul_le_mul' (pow_le_pow_right₀ hW hp) le_rfl) le_rfl)
/-- Raw index bounds and the cost of one copy of the multiplier P. -/
def aKn(φ:Poly E →+* F)(δ:Derivation ℤ F F)
  (P:Poly E)(m a b n:ℕ):Prop:=
 ∀(Γ:Type) [LinearOrderedCommGroupWithZero Γ] (v:Valuation F Γ) (U V:Γ),
  (∀c,v (φ (MvPolynomial.C c))≤1)→1≤U→1≤V →
  (∀i:J,v (φ (MvPolynomial.X i))≤U*V^i.val) →
  v (φ P)≤U^a*V^b ∧
  ∀i≤n,v (δ^[i] (φ (MvPolynomial.X 0)))^m*v (φ P)^i ≤
   U^m*(U^a*V^b)^i
theorem Balance.ajs{J₀ a₀:Poly E}
  (hw:δ^[4] (φ (MvPolynomial.X 0))=W)
  (hy:∀i:J,δ^[i.val] (φ (MvPolynomial.X 0))=φ (MvPolynomial.X i))
  (h:∀(Γ:Type)[LinearOrderedCommGroupWithZero Γ](v:Valuation F Γ)(U V:Γ),
   (∀c,v (φ (MvPolynomial.C c))≤1)→1≤U→1≤V →
   (∀i:J,v (φ (MvPolynomial.X i))≤U*V^i.val) →
   v (φ J₀)≤U^c*V^j∧v (φ a₀)≤U^a*V^b ∧
   ∀i≤N,v ((φ J₀)^i*δ^[i] W)^(r*L)*v (φ a₀)^(L+(L+1)*i) ≤
    U^(r*L*(1+c*i)+a*(L+(L+1)*i))*V^(r*L*(4+(j+1)*i)+b*(L+(L+1)*i))):
  aKn φ δ (J₀^(r*L)*a₀^(L+1)) (r*L)
   (Balance.hor (r*L) c a L) (Balance.ver (r*L) j b L) (N+4):=by
 intro Γ _ v U V hc hu hv hY
 obtain⟨hJ,ha,hhi⟩:=h Γ v U V hc hu hv hY
 have hlo (k:ℕ) (hk:k<4):
   v (δ^[k] (φ (MvPolynomial.X 0)))≤U*V^k:=by
  have h₀:=hY ⟨k,hk⟩
  rwa[←hy] at h₀
 have he:φ (J₀^(r*L)*a₀^(L+1))=Balance.unit (φ J₀) (φ a₀) (r*L) L:=by
  rw[map_mul,map_pow,map_pow,Balance.unit]
 rw[he]
 exact⟨Balance.fixed hv hJ ha _ _,Balance.raw hw hJ ha hlo hhi⟩
theorem Row.dHd{G:Ideal (Poly E)}{D d:ℕ}
  (h:Row φ M δ p e n f)
  (hS:B.S=fun _=>1)(hT:B.T=Fin.val)(hk:RingHom.ker φ=G)
  (ajs:aKn φ δ P m a b N)(hn:n≤N)
  (ha:(m*p+a*e)*D≤B.a*d)(hb:(b*e)*D≤B.b*d):
  Clear B G ((f^m*P^e)^D) (((M.D^e)^m)^D) d:=by
 obtain⟨x,hx,he⟩:=h
 apply dHc (y:=x^m*φ P^e) hS hT hk _ ha hb
 · intro Γ _ v U V hc hu hv hY
   have⟨ad3,raw⟩:=ajs Γ v U V hc hu hv hY
   have hh:=hx.aKV hc (one_le_pow₀ (n:=m) hu) ad3
    (fun i hi=>raw i (hi.trans hn))
   rw[map_mul,map_pow,map_pow]
   rwa[mul_pow (U^a),←mul_assoc,←pow_mul,←pow_mul,←pow_mul,←pow_add] at hh
 · rw[map_pow,map_pow,map_mul,map_pow,map_pow,he,mul_pow,mul_assoc]
end aaa.bn8
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.bn8
open Finset MvPolynomial abk.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
variable{E F:Type} [Field E][Field F]{B:Box J}{φ:Poly E →+* F}
variable{ι:Type}{T:Finset ι}{j:ι→J→E}{P G:Ideal (Poly E)}
  {f A:Poly E}{M:aeH E J}{δ:Derivation ℤ F F}{d:Derivation ℤ E E}
  {a b m N t p e n r l s v:ℕ}{u w:ℚ}
/-- Simultaneous costs of total degree and index, before rounding.
Here u is the price allowed on the next stratum, w is the current price. -/
def Pay(B:Box J)(m a b p e t:ℕ)(u w:ℚ):Prop:=
 u*((m*p+a*e:ℕ):ℚ)<(B.a:ℚ)*(((t*m:ℕ):ℚ)*w) ∧
 u*((b*e:ℕ):ℚ)<(B.b:ℚ)*(((t*m:ℕ):ℚ)*w)
theorem Pay.mono{e':ℕ}(h:Pay B m a b p e t u w)(hu:0≤u)(he:e'≤e):
  Pay B m a b p e' t u w:=by
 exact⟨(mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
  (Nat.add_le_add_left (Nat.mul_le_mul_left a he) _)) hu).trans_lt h.1,
  (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.mul_le_mul_left b he)) hu).trans_lt h.2⟩
theorem Pay.clear(h:Pay B m a b p e t u w)(hs:af0 B l s v):
  ∃D z:ℕ,0<D∧(m*p+a*e)*D≤B.a*z∧(b*e)*D≤B.b*z ∧
   u*z<((t*m*D:ℕ):ℚ)*w:=by
 have h₁:0<B.a:=(Nat.mul_pos hs.pos hs.agv).trans_le hs.horizontal
 have h₂:0<B.b:=(Nat.mul_pos hs.pos hs.index).trans_le hs.vertical
 refine⟨B.a*B.b,max ((m*p+a*e)*B.b) ((b*e)*B.a),Nat.mul_pos h₁ h₂,?_,?_,?_⟩
 · rw[show(m*p+a*e)*(B.a*B.b)=B.a*((m*p+a*e)*B.b) by ring]
   exact Nat.mul_le_mul_left _ (le_max_left _ _)
 · rw[show b*e*(B.a*B.b)=B.b*(b*e*B.a) by ring]
   exact Nat.mul_le_mul_left _ (le_max_right _ _)
 rcases le_total ((m*p+a*e)*B.b) ((b*e)*B.a) with h'|h'
 · rw[max_eq_right h']
   convert mul_lt_mul_of_pos_right h.2 (Nat.cast_pos.mpr h₁:(0:ℚ)<B.a) using 1 <;>
    push_cast<;>ring
 · rw[max_eq_left h']
   convert mul_lt_mul_of_pos_right h.1 (Nat.cast_pos.mpr h₂:(0:ℚ)<B.b) using 1 <;>
    push_cast<;>ring
theorem kvg{D:ℕ}(hp:P.IsPrime)(hf:f∉P)(hA:A∉P):
  (f^m*A^e)^D∉P:=by
 intro h
 exact(hp.mem_or_mem (hp.mem_of_pow_mem _ h)).elim
  (fun h'=>hf (hp.mem_of_pow_mem _ h')) (fun h'=>hA (hp.mem_of_pow_mem _ h'))
theorem kve{D:ℕ}(hp:P.IsPrime)(hA:A∉P):
  ((A^e)^m)^D∉P:=
 fun h=>hA (hp.mem_of_pow_mem _ (hp.mem_of_pow_mem _ (hp.mem_of_pow_mem _ h)))
theorem kvh{D:ℕ}{x:J→E}(hf:f∈afE x t):
  (f^m*A^e)^D∈afE x (t*m*D):=by
 rw[anC,pow_mul,pow_mul]
 rw[anC] at hf
 exact Ideal.pow_mem_pow (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hf _)) _
theorem kvf{D:ℕ}{x:J→E}(hA:eval x A≠0):
  eval x (((A^e)^m)^D)≠0:=by
 simp only[map_pow]
 exact pow_ne_zero _ (pow_ne_zero _ (pow_ne_zero _ hA))
theorem Row.agK(h:Row φ M δ p e n f)(hs:af0 B l s v)
  (hk:RingHom.ker φ=G)(ajs:aKn φ δ A m a b N)(hm:0< m)(hn:n≤N)
  (hp:G.IsPrime)(hd:dim G=2)(h₁:f∉G)(h₂:M.D∉G)(h₃:A∉G)
  (ht:0<t)(hf:∀z∈T,f∈afE (j z) t)
  (hreg:∀z∈T,M.Regular d (j z))(hu:0≤u)(ad3:Pay B m a b p e t u w)
  (hcurve:aeR (B.aeX E) G T j (fun _=>1) 1 u):
  Cap (load G T j (fun _=>1)) 2 (w*coeff (B.aeX E) G 2):=by
 obtain⟨D,z,hD,ha,hb,hprice⟩:=ad3.clear hs
 have hc:=h.dHd hs.first hs.second hk ajs hn ha hb
 exact hc.agK hp hd (kvg hp h₁ h₃) (kve hp h₂)
  (Nat.mul_pos (Nat.mul_pos ht hm) hD) (fun x hx=>kvh (hf x hx))
  (fun x hx=>kvf (hreg x hx).unit) hu hprice hcurve
theorem Row.force(h:Row φ M δ p e n f)(hs:af0 B l s v)
  (hk:RingHom.ker φ=G)(ajs:aKn φ δ A m a b N)(hm:0< m)(hn:n≤N)
  (hle:G≤P)(hp:P.IsPrime)(hd:dim P=1)(h₂:M.D∉P)(h₃:A∉P)
  (ht:0<t)(hf:∀z∈T,f∈afE (j z) t)
  (hreg:∀z∈T,M.Regular d (j z))(hj:Set.InjOn j (T:Set ι))
  (ad3:Pay B m a b p e t 1 u)
  (hex:¬ Cap (load P T j (fun _=>1)) 1 (u*coeff (B.aeX E) P 1)):
  f∈P:=by
 by_contra hne
 obtain⟨D,z,hD,ha,hb,hprice⟩:=ad3.clear hs
 rw[one_mul] at hprice
 have hc:=h.dHd hs.first hs.second hk ajs hn ha hb
 exact hex (hc.curve hle hp hd (kvg hp hne h₃) (kve hp h₂)
  (Nat.mul_pos (Nat.mul_pos ht hm) hD) (fun x hx=>kvh (hf x hx))
  (fun x hx=>kvf (hreg x hx).unit) hj hprice)
theorem hI5{k:ℕ}
  (hd:dim P=k)(hu:0≤u)
  (hex:¬ Cap (load P T j (fun _=>1)) k (u*coeff (B.aeX E) P k))
  (hA:∀z∈T,eval (j z) A≠0):A∉P:=by
 intro ha
 have hm:agn P T j= ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro z h
  obtain⟨hz,hz'⟩:=agr.mp h
  apply hA z hz
  simpa only[aeval_eq_eval] using hz' A ha
 apply hex
 rw[←agp P,hm]
 exact agq hd (by rw[card_empty,Nat.cast_zero];exact hu)
/-- The coefficient used to obtain the valuation bound on the surface may be
changed on a curve. Only its residue at the generic point must be nonzero. -/
def kvc(B:Box J)(φ:Poly E →+* F)(δ:Derivation ℤ F F)(P:Ideal (Poly E))
  (p e n t r:ℕ)(u:ℚ):Prop:=
 ∃(A:Poly E) (m a b N:ℕ),A∉P∧0< m∧n+(r-1)≤N ∧
  aKn φ δ A m a b N∧Pay B m a b p (e+(r-1)) t 1 u
theorem Row.agJ(h:Row φ M δ p e n f)(hs:af0 B l s v)
  (hk:RingHom.ker φ=G)(path:dPq φ d δ M)
  (hle:G≤P)(hp:P.IsPrime)(hd:dim P=1)
  (ht:0<t)(hf:∀z∈T,f∈afE (j z) t)
  (hreg:∀z∈T,M.Regular d (j z))(hj:Set.InjOn j (T:Set ι))(hu:0≤u)
  (hex:¬ Cap (load P T j (fun _=>1)) 1 (u*coeff (B.aeX E) P 1))
  (aKV:kvc B φ δ P p e n t r u):
  af1 (M.differential d) P r f:=by
 obtain⟨A,m,a,b,N,h₃,hm,hn,ajs,ad3⟩:=aKV
 have h₂:=hI5 hd hu hex (fun z hz=>(hreg z hz).unit)
 apply kvi (ρ:=M.R) (e:=e)
 intro i hi
 exact(h.dO8 path i).force hs hk ajs hm (by omega) hle hp hd h₂ h₃ ht
  (fun z hz=>kvj (Tangent.agM (hreg z hz).acz t) (hf z hz) _ _ _)
  hreg hj (ad3.mono (by decide) (by omega)) hex
def kvd(B:Box J)(φ:Poly E →+* F)(δ:Derivation ℤ F F)(G:Ideal (Poly E))
  (p e n t:ℕ)(u w:ℚ):Prop:=
 ∃(A:Poly E) (m a b N:ℕ),A∉G∧0< m∧n≤N ∧
  aKn φ δ A m a b N∧Pay B m a b p e t u w
def a5k(B:Box J)(φ:Poly E →+* F)(δ:Derivation ℤ F F)(G:Ideal (Poly E))
  (T:Finset ι)(j:ι→J→E)(p e n t r:ℕ)(u w:ℚ):Prop:=
 kvd B φ δ G p e n t u w ∧
 ∀P,G≤P→Ideal.IsPrime P→dim P=1 →
   (¬ Cap (load P T j (fun _=>1)) 1 (u*coeff (B.aeX E) P 1)) →
   kvc B φ δ P p e n t r u
theorem a5k.f5c(ajs:aKn φ δ A m a b N)(hm:0< m)(hn:n+(r-1)≤N)
  (h₃:A∉G)(hA:∀z∈T,eval (j z) A≠0)(hu:0≤u)
  (h₁:Pay B m a b p e t u w)(h₂:Pay B m a b p (e+(r-1)) t 1 u):
  a5k B φ δ G T j p e n t r u w:=
 ⟨⟨A,m,a,b,N,h₃,hm,by omega,ajs,h₁⟩,
  fun _ _ _ hd hex=>⟨A,m,a,b,N,hI5 hd hu hex hA,hm,hn,ajs,h₂⟩⟩
variable{T₀:Finset abk.Protocol.K}{j₀:abk.Protocol.K→J→E}{ρ:ℕ}
theorem Row.trace(h:Row φ M δ p e n f)(hs:af0 B l s v)
  (hk:RingHom.ker φ=G)(path:dPq φ d δ M)(hp:G.IsPrime)(hd:dim G=2)
  (hne:f∉G)(ht:0<t)(hf:∀z∈T₀,f∈afE (j₀ z) t)
  (hreg:∀z∈T₀,M.Regular d (j₀ z))(hj:Set.InjOn j₀ (T₀:Set abk.Protocol.K))
  (hρ:(ρ:ℚ)/l≤u)(hw:0≤w)
  (aKV:a5k B φ δ G T₀ j₀ p e n t r u w)
  (hex:¬ Cap (load G T₀ j₀ (fun _=>1)) 2 (w*coeff (B.aeX E) G 2)):
  ∃P,G≤P∧Trace B P (agn P T₀ j₀) j₀ l s v ρ∧af1 (M.differential d) P r f:=by
 have hu:0≤u:=(show(0:ℚ)≤ρ/(l:ℚ) by positivity).trans hρ
 obtain⟨⟨A,m,a,b,N,h₃,hm,hn,ajs,ad3⟩,ajC⟩:=aKV
 have h₂:=hI5 hd hw hex (fun z hz=>(hreg z hz).unit)
 have bad:¬ aeR (B.aeX E) G T₀ j₀ (fun _=>1) 1 u:=
  fun h'=>hex (h.agK hs hk ajs hm hn hp hd hne h₂ h₃ ht hf hreg hu ad3 h')
 unfold aeR at bad
 push Not at bad
 obtain⟨P,hle,hq,h₁,agl⟩:=bad
 refine⟨P,hle,⟨hq,h₁,hs,hj.mono ago,fun z hz=>(agr.mp hz).2,?_⟩,
  h.agJ hs hk path hle hq h₁ ht hf hreg hj hu agl (ajC P hle hq h₁ agl)⟩
 rw[agp]
 intro ht'
 exact agl (af5 ht' (fun _=>le_rfl)
  (mul_le_mul_of_nonneg_right hρ (amq h₁.le)))
theorem dPq.cut{fam:Family}{i:J}{ι₀:abk.Protocol.K →+* E}{z:E}{x k:ℕ}
  (path:dPq φ d δ M)(hs:af0 B l s v)(hk:RingHom.ker φ=G)
  (hp:G.IsPrime)(hd:dim G=2)(basis:fam.bom)(hb:basis.d≤x)
  (ht:18880<x)(hk':2*x≤k)
  (hne:M.bpv d basis ι₀ z k x∉G)
  (hreg:∀y∈T₀,M.Regular d (j₀ y))(hj:afR fam ι₀ z d j₀ T₀ i k)
  (hρ:(ρ:ℚ)/l≤u)(hw:0≤w)
  (aKV:a5k B φ δ G T₀ j₀ (2*x) (x*x-basis.d*basis.d) (2*x-1) (x-18880) r u w)
  (hex:¬ Cap (load G T₀ j₀ (fun _=>1)) 2 (w*coeff (B.aeX E) G 2)):
  ∃P,G≤P∧Trace B P (agn P T₀ j₀) j₀ l s v ρ ∧
   af1 (M.differential d) P r (M.bpv d basis ι₀ z k x):=by
 generalize hδ:(18880:ℕ)=ε at ht aKV
 exact(path.check basis ι₀ z hb hk').trace hs hk path hp hd hne (by omega:0<x-ε)
  (hj.bpv hreg path.init basis hδ ht.le hk') hreg hj.inj hρ hw aKV hex
end aaa.bn8
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.bn8
open Finset MvPolynomial abk.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
variable{E F:Type} [Field E][Field F]{B:Box J}{φ:Poly E →+* F}
open aaa.rIx.Jet
variable{Γ:Type} [LinearOrderedCommGroupWithZero Γ]{v:Valuation F Γ}
  {M:aeH E J}{δ:Derivation ℤ F F}{d:Derivation ℤ E E}
  {U V:Γ}{ys:ℕ→F}{a b N:ℕ}{p:Poly E}
theorem dPq.rK7(h:dPq φ d δ M)(i:ℕ)(x:E):
  δ^[i] (φ (MvPolynomial.C x))=φ (MvPolynomial.C (d^[i] x)):=by
 induction i with
 | zero=>rfl
 | succ i ih=>
  rw[Function.iterate_succ_apply',ih,h.source,Function.iterate_succ_apply']
/-- Joint use of the two WeightCap hypotheses. A separate expansion for
each coordinate would generally fail to deliver the mixed scale. -/
theorem dPq.kEH(h:dPq φ d δ M)(hy:∀i:J,ys i.val=φ (MvPolynomial.X i))
  (hc:∀c,v (φ (MvPolynomial.C c))≤1)(hu:1≤U)(hv:1≤V)
  (ha:abo (fun _=>1) a p)(hb:abo Fin.val b p):
  gd8 δ v ys U V N (φ p) (U^a*V^b):=by
 rw[p.as_sum,map_sum]
 apply gd8.sum
 intro e he
 rw[MvPolynomial.monomial_eq,Finsupp.prod_fintype _ _ (fun _=>pow_zero _),map_mul,map_prod]
 have h₀:gd8 δ v ys U V N (φ (MvPolynomial.C (p.coeff e))) 1:=by
  apply gd8.const
  intro i _
  rw[h.rK7]
  exact hc _
 have h₁:gd8 δ v ys U V N (∏i,φ (MvPolynomial.X i^e i))
   (∏i,(U*V^i.val)^(e i)):=by
  apply gd8.prod
  intro i _
  rw[map_pow,←hy i]
  exact(gd8.letter i.isLt).pow _
 refine(h₀.mul h₁).expand ?_
 have a':=ha e he
 have b':=hb e he
 rw[Finsupp.weight_eq_sum] at a' b'
 simp only[nsmul_eq_mul,mul_one] at a' b'
 simp only[one_mul,mul_pow,←pow_mul,prod_mul_distrib,prod_pow_eq_pow_sum]
 apply mul_le_mul' (pow_le_pow_right₀ hu a') (pow_le_pow_right₀ hv _)
 simpa only[Nat.mul_comm,Nat.cast_id] using b'
def boL(φ:Poly E →+* F)(δ:Derivation ℤ F F)(i:ℕ):=
 δ^[i] (φ (MvPolynomial.X 0))
theorem boL.step(φ:Poly E →+* F)(δ:Derivation ℤ F F)(i:ℕ):
  δ (boL φ δ i)=boL φ δ (i+1):=by
 rw[boL,boL,Function.iterate_succ_apply']
def Coordinates(φ:Poly E →+* F)(δ:Derivation ℤ F F):Prop:=
 ∀i:J,boL φ δ i.val=φ (MvPolynomial.X i)
def bov(p:Poly E)(a b:ℕ):Prop:=
 abo (fun _=>1) a p∧abo Fin.val b p
theorem bov.kEH(cost:bov p a b)
  (h:dPq φ d δ M)(hy:Coordinates φ δ)
  (hc:∀c,v (φ (MvPolynomial.C c))≤1)(hu:1≤U)(hv:1≤V):
  gd8 δ v (boL φ δ) U V N (φ p) (U^a*V^b):=
 h.kEH hy hc hu hv cost.1 cost.2
variable{G C₀ A:Poly E}{F₀ f:ℕ→ Poly E}{c j q r h L:ℕ}
/-- Polynomial data before choosing a valuation. For an original relation
of bidegree (n,w), use a=n−q and b=w−4q. -/
structure f48(φ:Poly E →+* F) (δ:Derivation ℤ F F) (G C₀ A:Poly E)
  (F₀ f:ℕ→ Poly E)(c j a b N h q r:ℕ):Prop where
 coords:Coordinates φ δ
 order:0<h
 rIQ:h≤N
 roots:0<r
 degree:r≤q
 aGe:φ G≠0
 ahF:φ A≠0
 ode:φ G*δ^[h] (boL φ δ 4) =
  φ C₀ + ∑i∈range h,φ (F₀ i)*δ^[i] (boL φ δ 4)
 gap:φ A*(boL φ δ 4)^q =
  ∑i∈range (q-r+1),φ (f i)*(boL φ δ 4)^i
 g:bov G c j
 source:bov C₀ (c+1) (j+4+h)
 lower:∀i<h,bov (F₀ i) c (j+(h-i))
 first:bov A a b
 adu:∀i≤q-r,bov (f i) (a+(q-i)) (b+4*(q-i))
theorem f48.law(s:f48 φ δ G C₀ A F₀ f c j a b N h q r)
  (path:dPq φ d δ M)(hc:∀k,v (φ (MvPolynomial.C k))≤1)
  (hu:1≤U)(hv:1≤V)
  (hy:∀i:J,v (φ (MvPolynomial.X i))≤U*V^i.val):
  aaa.rIx.Jet.Law δ v (boL φ δ) U V (U^c*V^j) (U^a*V^b)
   (φ G) (φ C₀) (φ A) (φ ∘ F₀) (φ ∘ f) N h q r:=by
 refine⟨hu,hv,?_,fun i _=>boL.step _ _ i,s.order,s.rIQ,s.roots,s.degree,
  s.aGe,s.ahF,s.ode,s.gap,s.g.kEH path s.coords hc hu hv,?_,?_,
  s.first.kEH path s.coords hc hu hv,?_⟩
 · intro i hi
   have h₀:=hy ⟨i,hi⟩
   rwa[←s.coords] at h₀
 · rw[mul_mul_mul_comm,←pow_succ,←pow_add,mul_assoc,←pow_add]
   exact s.source.kEH path s.coords hc hu hv
 · intro i hi
   rw[mul_assoc,←pow_add]
   exact(s.lower i hi).kEH path s.coords hc hu hv
 intro i hi
 rw[mul_pow,mul_mul_mul_comm,←pow_add,←pow_mul,←pow_add]
 exact(s.adu i hi).kEH path s.coords hc hu hv
variable{char:ℕ} [CharP F char]
theorem f48.ajs(s:f48 φ δ G C₀ A F₀ f c j a b N h q r)
  (path:dPq φ d δ M)(hchar:N<char)(amB:h*L*r+(h-1)*q≤N):
  aKn φ δ (G^(r*L)*A^(L+1)) (r*L) (Balance.hor (r*L) c a L)
   (Balance.ver (r*L) j b L) (N+4):=by
 apply Balance.ajs (W:=boL φ δ 4) rfl s.coords
 intro Γ _ v U V hc hu hv hy
 have hh:=s.law path hc hu hv hy
 exact⟨hh.g.first hh.initial,hh.first.first hh.initial,hh.f49 hchar amB⟩
variable{ι:Type}{T:Finset ι}{j₀:ι→J→E}{I:Ideal (Poly E)}
  {p₀ e n t ℓ:ℕ}{u w:ℚ}
theorem f48.ncG(s:f48 φ δ G C₀ A F₀ f c j a b N h q r)
  (path:dPq φ d δ M)(hk:RingHom.ker φ=I)(hchar:N<char)
  (hL:0<L)(amB:h*L*r+(h-1)*q≤N)(hn:n+(ℓ-1)≤N+4)
  (hg:∀z∈T,eval (j₀ z) G≠0)(ha:∀z∈T,eval (j₀ z) A≠0)(hu:0≤u)
  (h₁:Pay B (r*L) (Balance.hor (r*L) c a L) (Balance.ver (r*L) j b L) p₀ e t u w)
  (h₂:Pay B (r*L) (Balance.hor (r*L) c a L) (Balance.ver (r*L) j b L) p₀ (e+(ℓ-1)) t 1 u):
  a5k B φ δ I T j₀ p₀ e n t ℓ u w:=by
 refine a5k.f5c (s.ajs path hchar amB) (Nat.mul_pos s.roots hL)
  hn ?_ ?_ hu h₁ h₂
 · rw[←hk,RingHom.mem_ker,map_mul,map_pow,map_pow]
   exact mul_ne_zero (pow_ne_zero _ s.aGe) (pow_ne_zero _ s.ahF)
 intro z hz
 rw[map_mul,map_pow,map_pow]
 exact mul_ne_zero (pow_ne_zero _ (hg z hz)) (pow_ne_zero _ (ha z hz))
end aaa.bn8
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.bn8
open Finset MvPolynomial abk.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
variable{E F:Type} [Field E][Field F]{B:Box J}{φ:Poly E →+* F}
variable{Γ:Type} [LinearOrderedCommGroupWithZero Γ]
  {v:Valuation F Γ}{U V:Γ}{x y z W:F}{i a b c j h L N q r k:ℕ}
  {M:aeH E J}{δ:Derivation ℤ F F}{d:Derivation ℤ E E}
variable{I:Ideal (Poly E)}{R:boo.boj E}{Q:Poly E}
/-- The established Orbit machinery extends a tangent polynomial
derivation to the function field. -/
theorem of_orbit(o:Orbit φ M d δ)(h₀:M.value=0):dPq φ d δ M:=
 ⟨h₀,o.base,o.coeff,o.rate.symm⟩
theorem rHr(hp:I.IsPrime)(ht:Tangent (M.differential d) I)
  (hD:M.D∉I)(hR:M.differential d M.D-M.D*M.R∈I)(h₀:M.value=0):
  ∃(F:Type) (_:Field F) (φ:Poly E →+* F) (δ:Derivation ℤ F F),
   RingHom.ker φ=I∧Fractions φ∧Orbit φ M d δ∧dPq φ d δ M:=by
 obtain⟨F,inst,φ,rfl,h⟩:=agh I hp
 have h':=RingHom.mem_ker.mp hR
 rw[map_sub,map_mul,sub_eq_zero] at h'
 have hD':φ M.D≠0:=hD
 obtain⟨δ,o⟩:=Orbit.agf h ht hD' h'
 exact⟨F,inst,φ,δ,rfl,h,o,of_orbit o h₀⟩
theorem dOQ{p:ℕ} [CharP E p](hp:p≠0)(φ:Poly E →+* F):CharP F p:=
 CharP.of_ringHom_of_ne_zero (φ.comp MvPolynomial.C) p hp
theorem nLs(o:Orbit φ M d δ)
  (hc:∀i:J,i<3→φ (M.v i)=φ M.D*φ (after 3 i)):
  Coordinates φ δ:=by
 have h (i:J) (hi:i<3):δ (φ (MvPolynomial.X i))=φ (after 3 i):=by
  apply mul_left_cancel₀ o.denom
  rw[←o.coeff,aeH.differential,acE,hc i hi]
 intro i
 have h₁:boL φ δ 1=φ (MvPolynomial.X 1):=h 0 (by decide)
 have h₂:boL φ δ 2=φ (MvPolynomial.X 2):=by
  rw[←boL.step _ _ 1,h₁]
  exact h 1 (by decide)
 have h₃:boL φ δ 3=φ (MvPolynomial.X 3):=by
  rw[←boL.step _ _ 2,h₂]
  exact h 2 (by decide)
 fin_cases i
 · rfl
 · exact h₁
 · exact h₂
 · exact h₃
theorem rHv(d:Derivation ℤ E E)(R:boo.boj E):
  (boo.bos d R).differential d (boo.bos d R).D =
   (boo.bos d R).D*(boo.bos d R).R:=by
 change boo.deriv d R (boo.sep R*boo.sep R) =
  (boo.sep R*boo.sep R)*(boo.vel d R (boo.sep R)+boo.vel d R (boo.sep R))
 rw[boo.aDU,Derivation.leibniz,smul_eq_mul]
 ring
theorem rHt(o:Orbit φ (boo.bos d R) d δ):Coordinates φ δ:=by
 apply nLs o
 intro i hi
 simp only[boo.bos,boo.field,if_neg hi.ne,sub_zero,map_mul,mul_assoc]
theorem rHu(o:Orbit φ (boo.bos d R) d δ):
  φ (boo.sep R)*boL φ δ 4= -φ (boo.num d R):=by
 have hs:φ (boo.sep R)≠0:=by
  simpa only[boo.bos,map_mul,mul_ne_zero_iff,and_self] using o.denom
 apply mul_left_cancel₀ hs
 rw[←boL.step _ _ 3,show boL φ δ 3=_ from rHt o 3,←mul_assoc,
  ←map_mul,show boo.sep R*boo.sep R=(boo.bos d R).D from rfl,←o.coeff,
  aeH.differential,acE]
 simp[boo.bos,boo.field,after]
theorem rHs(hp:I.IsPrime)(ht:Tangent (boo.deriv d R) I)(hD:boo.sep R∉I):
  ∃(F:Type) (_:Field F) (φ:Poly E →+* F) (δ:Derivation ℤ F F),
   RingHom.ker φ=I∧Fractions φ∧dPq φ d δ (boo.bos d R)∧Coordinates φ δ ∧
   φ (boo.sep R)*boL φ δ 4= -φ (boo.num d R):=by
 have hd:(boo.bos d R).D∉I:=
  fun h'=>(hp.mem_or_mem h').elim hD hD
 obtain⟨F,inst,φ,δ,hk,hf,o,jy⟩:=rHr hp ht hd
  (by rw[rHv,sub_self];exact I.zero_mem) rfl
 exact⟨F,inst,φ,δ,hk,hf,jy,rHt o,rHu o⟩
theorem rHw(hp:I.IsPrime)(ht:Tangent ((agF d Q).differential d) I)
  (hD:pderiv 3 Q∉I):
  ∃(F:Type) (_:Field F) (φ:Poly E →+* F) (δ:Derivation ℤ F F),
   RingHom.ker φ=I∧Fractions φ∧dPq φ d δ (agF d Q)∧Coordinates φ δ ∧
   φ (pderiv 3 Q)*boL φ δ 4= -φ (boo.hOY d Q):=by
 rw[←boo.boG] at ht ⊢
 exact rHs hp ht hD
end aaa.bn8
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.bn8
open Finset MvPolynomial abk.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
variable{E F:Type} [Field E][Field F]{B:Box J}{φ:Poly E →+* F}
variable{Γ:Type} [LinearOrderedCommGroupWithZero Γ]
  {v:Valuation F Γ}{U V:Γ}{x y z W:F}{i a b c j h L N q r k:ℕ}
  {M:aeH E J}{δ:Derivation ℤ F F}{d:Derivation ℤ E E}
namespace f47
/-- The four missing initial steps pay for the extra `i/L` in the
Taylor bound, as long as the actual derivative order satisfies i ≤ 3L.
The Taylor cut-off N may be arbitrarily larger. -/
theorem dHe(x y z:Γ)(r L:ℕ)(hi:i≤3*L):
  (x^r*(y^r*z)^(i+4))^L =
   ((y^i*x)^(r*L)*z^(L+(L+1)*i))*(y^(4*(r*L))*z^(3*L-i)):=by
 rw[mul_pow,←pow_mul,←pow_mul,mul_pow,←pow_mul,
  show r*((i+4)*L)=i*(r*L)+4*(r*L) by ring,
  show(i+4)*L=L+(L+1)*i+(3*L-i) by nlinarith [Nat.sub_add_cancel hi],
  pow_add z,
  pow_add y,mul_pow (y^i),←pow_mul]
 ac_rfl
theorem advance(hj:v y≤U^c*V^j)(ha:v z≤U^a*V^b)
  (hL:0<L)(hi:i≤3*L)
  (h:v (y^i*x)^(r*L)*v z^(L+(L+1)*i) ≤
    U^(r*L*(1+c*i)+a*(L+(L+1)*i))*V^(r*L*(4+(j+1)*i)+b*(L+(L+1)*i))):
  v x^r*v (y^r*z)^(i+4)≤U^r*(U^(r*c+a)*V^(r*(j+1)+b))^(i+4):=by
 apply le_of_pow_le_pow_left₀ hL.ne' zero_le
 rw[map_mul,map_pow,dHe _ _ _ _ _ hi,←map_pow,←map_mul]
 apply(mul_le_mul' h (mul_le_mul' (pow_le_pow_left₀ zero_le hj (4*(r*L)))
  (pow_le_pow_left₀ zero_le ha (3*L-i)))).trans
 refine le_of_eq ?_
 rw[mul_pow (U^c),mul_pow (U^a),mul_mul_mul_comm ((U^c)^(4*(r*L)))]
 rw[←pow_mul U,←pow_mul V,←pow_mul U,←pow_mul V,←pow_add U,←pow_add V,
  mul_mul_mul_comm,←pow_add U,←pow_add V]
 rw[mul_pow _ _ L,←pow_mul,←pow_mul,mul_pow,←mul_assoc (U^(r*L)),←pow_mul U,←pow_mul V,←pow_add U]
 congr 2
 · nlinarith only[congrArg (fun x=>a*x) (Nat.sub_add_cancel hi)]
 · nlinarith only[congrArg (fun x=>b*x) (Nat.sub_add_cancel hi)]
theorem raw{g:F}
  (hw:δ^[4] g=W)(hL:0<L)
  (hj:v y≤U^c*V^j)(ha:v z≤U^a*V^b)
  (hlo:∀k<4,v (δ^[k] g)≤U*V^k)
  (hhi:∀i≤N,v (y^i*δ^[i] W)^(r*L)*v z^(L+(L+1)*i) ≤
    U^(r*L*(1+c*i)+a*(L+(L+1)*i))*V^(r*L*(4+(j+1)*i)+b*(L+(L+1)*i))):
  ∀k≤ min N (3*L)+4,v (δ^[k] g)^r*v (y^r*z)^k ≤
    U^r*(U^(r*c+a)*V^(r*(j+1)+b))^k:=by
 intro k hk
 rcases lt_or_ge k 4 with h|h
 · simpa only[Balance.unit,Balance.hor,Balance.ver,Nat.zero_add,pow_one,Nat.mul_one]
    using Balance.low hj ha (hlo k h) r 0
 let i:=k-4
 have he:k=i+4:=by unfold i;omega
 rw[he,Function.iterate_add_apply,hw]
 exact advance hj ha hL (by omega) (hhi i (by omega))
end f47
variable{G C₀ A:Poly E}{F₀ f:ℕ→ Poly E}{char:ℕ} [CharP F char]
  {ι:Type}{T:Finset ι}{j₀:ι→J→E}{I:Ideal (Poly E)}
  {p₀ e n t ℓ:ℕ}{u w:ℚ}
theorem f48.f5b(s:f48 φ δ G C₀ A F₀ f c j a b N h q r)
  (path:dPq φ d δ M)(hchar:N<char)(hL:0<L)(amB:h*L*r+(h-1)*q≤N):
  aKn φ δ (G^r*A) r (r*c+a) (r*(j+1)+b) (min N (3*L)+4):=by
 intro Γ _ v U V hc hu hv hy
 have hh:=s.law path hc hu hv hy
 have hj:=hh.g.first hh.initial
 have ha:=hh.first.first hh.initial
 rw[map_mul,map_pow]
 constructor
 · simpa only[Balance.unit,Balance.hor,Balance.ver,Nat.zero_add,pow_one,Nat.mul_one,
    map_mul,map_pow] using Balance.fixed hv hj ha r 0
 exact f47.raw (W:=boL φ δ 4) rfl hL hj ha hh.initial (hh.f49 hchar amB)
theorem f48.f5a(s:f48 φ δ G C₀ A F₀ f c j a b N h q r)
  (path:dPq φ d δ M)(hk:RingHom.ker φ=I)(hchar:N<char)
  (hL:0<L)(amB:h*L*r+(h-1)*q≤N)(hn:n+(ℓ-1)≤ min N (3*L)+4)
  (hg:∀z∈T,eval (j₀ z) G≠0)(ha:∀z∈T,eval (j₀ z) A≠0)(hu:0≤u)
  (h₁:Pay B r (r*c+a) (r*(j+1)+b) p₀ e t u w)
  (h₂:Pay B r (r*c+a) (r*(j+1)+b) p₀ (e+(ℓ-1)) t 1 u):
  a5k B φ δ I T j₀ p₀ e n t ℓ u w:=by
 refine a5k.f5c (s.f5b path hchar hL amB) s.roots hn ?_ ?_ hu h₁ h₂
 · rw[←hk,RingHom.mem_ker,map_mul,map_pow]
   exact mul_ne_zero (pow_ne_zero _ s.aGe) s.ahF
 intro z hz
 rw[map_mul,map_pow]
 exact mul_ne_zero (pow_ne_zero _ (hg z hz)) (ha z hz)
theorem f5d(hh:h≤9)(hr:r≤62)(hq:q≤1000000):
  h*3400000*r+(h-1)*q≤2000000000:=by
 have ha:h*3400000*r≤9*3400000*62:=
  Nat.mul_le_mul (Nat.mul_le_mul_right _ hh) hr
 have hb:(h-1)*q≤8*1000000:=Nat.mul_le_mul (by omega) hq
 omega
theorem f5e{x:ℕ}(hx:x≤37212):
  2*x-1+(540*(x-18880)-1)≤ min 2000000000 (3*3400000)+4:=by omega
end aaa.bn8
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.bn8
open Finset abk.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
variable{E F:Type} [Field E][Field F]{B:Box J}{φ:Poly E →+* F}
variable{R:Polynomial (Poly E)}{z:F}{p a b q r i j k:ℕ}
open Polynomial
namespace Sieve
/-- One Euler operator. On degree i the multiplier is
(i−(q−k))/k, so degree q stays fixed and degree q−k disappears. -/
def step(q k:ℕ)(R:Polynomial (Poly E)):=
 Polynomial.C (MvPolynomial.C ((k:E)⁻¹)) *
  (Polynomial.X*Polynomial.derivative R-Polynomial.C (MvPolynomial.C ((q-k:ℕ):E))*R)
theorem euler(i:ℕ)(R:Polynomial (Poly E)):
  (Polynomial.X*Polynomial.derivative R).coeff i =
   MvPolynomial.C (i:E)*R.coeff i:=by
 cases i with
 | zero=>simp[coeff_X_mul_zero]
 | succ i=>
  rw[coeff_X_mul,coeff_derivative,Nat.cast_succ,map_add MvPolynomial.C,map_natCast MvPolynomial.C,map_one MvPolynomial.C,mul_comm]
theorem tJl(i q k:ℕ)(R:Polynomial (Poly E)):
  (step q k R).coeff i =
    MvPolynomial.C ((k:E)⁻¹*((i:E)-((q-k:ℕ):E)))*R.coeff i:=by
 rw[step,coeff_C_mul,coeff_sub,euler,coeff_C_mul,map_mul,map_sub]
 ring
theorem tJm{R:Polynomial (Poly E)}
  (h:(Polynomial.X-Polynomial.C z)^r∣R.map φ)(q k:ℕ):
  (Polynomial.X-Polynomial.C z)^(r-1)∣(step q k R).map φ:=by
 rw[step,Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_mul,
  Polynomial.map_mul,←Polynomial.derivative_map]
 apply dvd_mul_of_dvd_right
 exact dvd_sub (dvd_mul_of_dvd_right (pow_sub_one_dvd_derivative_of_pow_dvd h) _)
  (dvd_mul_of_dvd_right ((pow_dvd_pow _ (Nat.sub_le _ _)).trans h) _)
def lower(q:ℕ)(R:Polynomial (Poly E)):ℕ→ Polynomial (Poly E)
 | 0=>R
 | k+1=>step q (k+1) (lower q R k)
theorem tJk(h:(Polynomial.X-Polynomial.C z)^r∣R.map φ)(q k:ℕ):
  (Polynomial.X-Polynomial.C z)^(r-k)∣(lower q R k).map φ:=by
 induction k with
 | zero=>exact h
 | succ k ih=>
  rw[lower,←Nat.sub_sub]
  exact tJm ih _ _
theorem tJj(q k i:ℕ)(R:Polynomial (Poly E)):
  ∃x:E,(lower q R k).coeff i=MvPolynomial.C x*R.coeff i:=by
 induction k with
 | zero=>exact⟨1,by simp[lower]⟩
 | succ k ih=>
  obtain⟨x,hx⟩:=ih
  rw[lower,tJl,hx,←mul_assoc,←map_mul]
  exact⟨_,rfl⟩
theorem adl[CharP E p](hk:k≤q)(hp:k<p)(R:Polynomial (Poly E)):
  (lower q R k).coeff q=R.coeff q:=by
 induction k with
 | zero=>rfl
 | succ k ih=>
  have hn:((k+1:ℕ):E)≠0:=by
   intro hz
   exact(Nat.not_le.mpr hp) (Nat.le_of_dvd (by omega) ((CharP.cast_eq_zero_iff E p _).mp hz))
  rw[lower,tJl,Nat.cast_sub hk,sub_sub_cancel,inv_mul_cancel₀ hn,map_one,one_mul,
   ih (by omega) (by omega)]
theorem gap(hq:q-k≤ i)(hi:i<q)(R:Polynomial (Poly E)):
  (lower q R k).coeff i=0:=by
 induction k with
 | zero=>omega
 | succ k ih=>
  rw[lower,tJl]
  by_cases hh:q-k≤ i
  · rw[ih hh,mul_zero]
  have he:q-(k+1)=i:=by omega
  rw[he,sub_self,mul_zero,map_zero,zero_mul]
theorem degree(hq:(R.map φ).natDegree=q)(k:ℕ):
  ((lower q R k).map φ).natDegree≤q:=by
 apply natDegree_le_iff_coeff_eq_zero.mpr
 intro i hi
 obtain⟨x,hx⟩:=tJj q k i R
 rw[coeff_map,hx,map_mul,←coeff_map,coeff_eq_zero_of_natDegree_lt (by omega),mul_zero]
theorem j4m(h:bov (R.coeff i) a b)(q k:ℕ):
  bov (-(lower q R k).coeff i) a b:=by
 obtain⟨x,hx⟩:=tJj q k i R
 rw[hx]
 exact⟨by simpa using ((abo.const x).mul h.1).neg,
  by simpa using ((abo.const x).mul h.2).neg⟩
end Sieve
/-- A root of order r gives a linear relation with a gap of exactly
r−1 missing terms. q is the actual degree over F, so coefficients above
q in the original R need not vanish as polynomials. -/
theorem tJi[CharP E p](hr:0<r)(hrp:r≤p)
  (hq:(R.map φ).natDegree=q)(hlead:φ (R.coeff q)≠0)
  (hroot:(Polynomial.X-Polynomial.C z)^r∣R.map φ)
  (ad3:∀i≤q,bov (R.coeff i) (a+(q-i)) (b+4*(q-i))):
  r≤q∧ ∃f:ℕ→ Poly E,
   φ (R.coeff q)*z^q= ∑i∈range (q-r+1),φ (f i)*z^i ∧
   ∀i≤q-r,bov (f i) (a+(q-i)) (b+4*(q-i)):=by
 have hne:R.map φ≠0:=by
  intro h
  apply hlead
  rw[←coeff_map,h,coeff_zero]
 have hh:r≤q:=by
  have hm:=natDegree_le_of_dvd hroot hne
  rwa[natDegree_pow,natDegree_X_sub_C,mul_one,hq] at hm
 let P:=Sieve.lower q R (r-1)
 have hgap:∀i,q-r+1≤ i→i<q→ P.coeff i=0:=
  fun _ hi hj=>Sieve.gap (by omega) hj _
 have htop:P.coeff q=R.coeff q:=Sieve.adl (p:=p) (by omega) (by omega) _
 have he:(P.map φ).eval z=0:=by
  have he':(Polynomial.X-Polynomial.C z)^(r-(r-1))∣P.map φ:=
   Sieve.tJk hroot q _
  rw[show r-(r-1)=1 by omega,pow_one] at he'
  obtain⟨S,hS⟩:=he'
  rw[hS,Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,
   sub_self,zero_mul]
 have hdeg:(P.map φ).natDegree≤q:=Sieve.degree hq _
 have hsum: ∑i∈Ico (q-r+1) q,(P.map φ).coeff i*z^i=0:=
  sum_eq_zero fun i hi=>by
   rw[coeff_map,hgap i (mem_Ico.mp hi).1 (mem_Ico.mp hi).2,map_zero,zero_mul]
 rw[eval_eq_sum_range' (Nat.lt_succ_of_le hdeg),sum_range_succ,
  ←sum_range_add_sum_Ico _ (show q-r+1≤q by omega),hsum,add_zero,
  coeff_map _ q,htop] at he
 refine⟨hh,fun i=> -P.coeff i,?_,fun i hi=>Sieve.j4m (ad3 i (by omega)) q _⟩
 simp only[_root_.map_neg,neg_mul,sum_neg_distrib]
 rw[add_comm,add_eq_zero_iff_eq_neg] at he
 simpa only[coeff_map] using he
theorem npq(hR:R.map φ≠0):
  φ (R.coeff (R.map φ).natDegree)≠0:=by
 rw[←coeff_map,coeff_natDegree,leadingCoeff_ne_zero]
 exact hR
end aaa.bn8
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.bn8
open Finset MvPolynomial abk.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
variable{E F:Type} [Field E][Field F]{B:Box J}{φ:Poly E →+* F}
variable{l s v m a b p e t q k w x d A r:ℕ}
/-- After division by m, a and b are the horizontal and vertical
costs per derivative index. A bound strictly below k suffices. -/
theorem rJa (hs : af0 B l s v) (hm : 0 < m)
    (ha : a ≤ m*s) (hb : b ≤ m*v) (ht : p+e < k*t) :
    l*(m*p+a*e) < B.a*(t*m*k) ∧ l*(b*e) < B.b*(t*m*k) := by
  have step (c X₀ : ℕ) (hc : 0 < c) (hX : l*c ≤ X₀) :
      l*(m*c*(p+e)) < X₀*(t*m*k) := by
    rw [show l*(m*c*(p+e)) = (l*c*m)*(p+e) by ring]
    exact (Nat.mul_lt_mul_of_pos_left ht (Nat.mul_pos (Nat.mul_pos hs.pos hc) hm)).trans_le
      (by rw [show l*c*m*(k*t) = (l*c)*(t*m*k) by ring]
          exact Nat.mul_le_mul_right _ hX)
  constructor
  · refine lt_of_le_of_lt (Nat.mul_le_mul_left l ?_) (step s B.a hs.agv hs.horizontal)
    rw [Nat.mul_add]
    exact Nat.add_le_add (Nat.mul_le_mul_right p (Nat.le_mul_of_pos_right m hs.agv))
      (Nat.mul_le_mul_right e ha)
  refine lt_of_le_of_lt (Nat.mul_le_mul_left l ?_) (step v B.b hs.index hs.vertical)
  exact Nat.mul_le_mul hb (by omega)
theorem rJc(hl:0<l)(hq:0<q)(hw:k*q≤w)
  (h:l*x<A*(t*m*k)):
  ((q:ℚ)/l)*x<(A:ℚ)*(((t*m:ℕ):ℚ)*(w/(l:ℚ)^2)):=by
 have h':l*x*q<A*(t*m)*w:=by
  refine(Nat.mul_lt_mul_of_pos_right h hq).trans_le ?_
  rw[show A*(t*m*k)*q=A*(t*m)*(k*q) by ring]
  exact Nat.mul_le_mul_left _ hw
 have h'':(l:ℚ)*x*q<A*((t:ℚ)*m)*w:=by exact_mod_cast h'
 push_cast
 field_simp
 linarith only[h'']
theorem rI9(hl:0<l)(h:l*x<A*(t*m*q)):
  1*(x:ℚ)<(A:ℚ)*(((t*m:ℕ):ℚ)*(q/(l:ℚ))):=by
 have h':(l:ℚ)*x<(A:ℚ)*(t*m*q):=by exact_mod_cast h
 push_cast
 field_simp
 linarith only[h']
theorem rJd(hs:af0 B l s v)(hm:0< m)(ha:a≤ m*s)(hb:b≤ m*v)
  (ht:p+e<k*t)(hc:k+540≤q)(hw:k*q≤w):
  Pay B m a b p e t ((q:ℚ)/l) ((w:ℚ)/l^2) ∧
  Pay B m a b p (e+(540*t-1)) t 1 ((q:ℚ)/l):=by
 have hc':p+(e+(540*t-1))<q*t:=by
  have h':=Nat.mul_le_mul_right t hc
  rw[Nat.add_mul] at h'
  omega
 have⟨hl,hr⟩:=rJa hs hm ha hb ht
 have⟨hl',hr'⟩:=rJa hs hm ha hb hc'
 exact⟨⟨rJc hs.pos (by omega) hw hl,rJc hs.pos (by omega) hw hr⟩,
  ⟨rI9 hs.pos hl',rI9 hs.pos hr'⟩⟩
variable{rate:bon}
theorem charge(h:rate.Valid d)(hk:rate.agK≤k):
  2*rate.x+(rate.x*rate.x-d*d)<k*(rate.x-18880):=by
 have h':=h.af7.1.trans_le (Nat.mul_le_mul_right _ hk)
 obtain⟨hd,hx,_⟩:=h.aay
 have:d*d≤rate.x*rate.x:=Nat.mul_le_mul (by omega) (by omega)
 unfold bon.wt at h'
 omega
theorem rJb(hs:af0 B l s v)(hm:0< m)(ha:a≤ m*s)(hb:b≤ m*v)
  (h:rate.Valid d)(hk:rate.agK≤75541):
  Pay B m a b (2*rate.x) (rate.x*rate.x-d*d) (rate.x-18880)
   (76081/(l:ℚ)) (5754000000/(l:ℚ)^2) ∧
  Pay B m a b (2*rate.x) (rate.x*rate.x-d*d+(540*(rate.x-18880)-1))
   (rate.x-18880) 1 (76081/(l:ℚ)):=by
 exact_mod_cast rJd (q:=76081) (w:=5754000000) hs hm ha hb (charge h hk) le_rfl (by decide)
end aaa.bn8
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.bn8
open Finset MvPolynomial abk.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
variable{E F:Type} [Field E][Field F]{B:Box J}{φ:Poly E →+* F}
variable{R:Polynomial (Poly E)}{z:F}{p a b q r i j k:ℕ}
variable{M:aeH E J}{δ:Derivation ℤ F F}{d:Derivation ℤ E E}
  {P G C₀ A:Poly E}{Q F₀:ℕ→ Poly E}{n w c h N:ℕ}
theorem bov.zero(a b:ℕ):bov (0:Poly E) a b:=by
 constructor<;>intro i hi<;>simp at hi
theorem bov.mono{a' b':ℕ}(h:bov P a b)(ha:a≤a')(hb:b≤b'):
  bov P a' b':=⟨h.1.mono ha,h.2.mono hb⟩
theorem bov.neg(h:bov P a b):bov (-P) a b:=⟨h.1.neg,h.2.neg⟩
theorem bov.acJ(h:P.totalDegree≤a)(hw:abo Fin.val b P):
  bov P a b:=⟨abo.acJ h,hw⟩
/-- The W-degree and index are debited before any specialization to F.
The actual degree in F is allowed to be smaller. -/
def Bidegree(R:Polynomial (Poly E))(n w:ℕ):Prop:=
 ∀i,R.coeff i≠0→i≤n∧4*i≤w∧bov (R.coeff i) (n-i) (w-4*i)
theorem Bidegree.dOO(h:Bidegree R n w)(hl:φ (R.coeff q)≠0):
  q≤n∧4*q≤w∧bov (R.coeff q) (n-q) (w-4*q):=
 h q (fun h'=>hl (by rw[h',map_zero]))
theorem Bidegree.cost(h:Bidegree R n w)(hl:φ (R.coeff q)≠0)(i:ℕ)(hi:i≤q):
  bov (R.coeff i) ((n-q)+(q-i)) ((w-4*q)+4*(q-i)):=by
 obtain⟨hn,hw,_⟩:=h.dOO hl
 by_cases he:R.coeff i=0
 · rw[he];exact bov.zero _ _
 exact(h i he).2.2.mono (by omega) (by omega)
theorem Bidegree.gap[CharP E p](h:Bidegree R n w)(hr:0<r)(hrp:r≤p)
  (hR:R.map φ≠0)(hroot:(Polynomial.X-Polynomial.C z)^r∣R.map φ):
  let q:=(R.map φ).natDegree
  r≤q∧q≤n∧4*q≤w∧φ (R.coeff q)≠0∧bov (R.coeff q) (n-q) (w-4*q) ∧
   ∃f:ℕ→ Poly E,
    φ (R.coeff q)*z^q= ∑i∈range (q-r+1),φ (f i)*z^i ∧
    ∀i≤q-r,bov (f i) ((n-q)+(q-i)) ((w-4*q)+4*(q-i)):=by
 have hl:=npq hR
 have⟨hn,hw,h₀⟩:=h.dOO hl
 have⟨hq,hf⟩:=tJi hr hrp rfl hl hroot (h.cost hl)
 exact⟨hq,hn,hw,hl,h₀,hf⟩
/-- Linear differential equation at the function-field point, already
truncated to the largest nonzero coefficient. -/
structure Equation(φ:Poly E →+* F) (δ:Derivation ℤ F F)
  (G C₀:Poly E)(F₀:ℕ→ Poly E)(c j h:ℕ):Prop where
 aGe:φ G≠0
 ode:φ G*δ^[h] (boL φ δ 4) =
  φ C₀ + ∑i∈range h,φ (F₀ i)*δ^[i] (boL φ δ 4)
 g:bov G c j
 source:bov C₀ (c+1) (j+4+h)
 lower:∀i<h,bov (F₀ i) c (j+(h-i))
theorem Equation.truncate
  (hh:h<k)(hlead:φ (Q h)≠0)
  (hstop:∀i,h< i→i<k→φ (Q i)=0)
  (he:φ P + ∑i∈range k,δ^[i] (boL φ δ 4)*φ (Q i)=0)
  (hP:bov P (c+1) (j+4))(hQ:∀i<k,bov (Q i) c j):
  Equation φ δ (Q h) (-P) (fun i=> -Q i) c j h:=by
 refine⟨hlead,?_,hQ _ hh,hP.neg.mono le_rfl (by omega),
  fun i hi=>(hQ i (by omega)).neg.mono le_rfl (by omega)⟩
 rw[←sum_range_add_sum_Ico _ (show h+1≤k from hh),sum_eq_zero (s:=Ico (h+1) k)
  (fun i hi=>by rw[hstop i (mem_Ico.mp hi).1 (mem_Ico.mp hi).2,mul_zero]),
  add_zero,sum_range_succ] at he
 simp only[map_neg,neg_mul,sum_neg_distrib]
 rw[mul_comm (φ (Q h))]
 simp_rw [mul_comm (φ (Q _))]
 linear_combination he
theorem Equation.pair[CharP E p](h₀:Equation φ δ G C₀ F₀ c j h)
  (hy:Coordinates φ δ)(hh:0<h)(hN:h≤N)
  (hdegree:Bidegree R n w)(hr:0<r)(hrp:r≤p)
  (hR:R.map φ≠0)
  (hroot:(Polynomial.X-Polynomial.C (boL φ δ 4))^r∣R.map φ):
  let q:=(R.map φ).natDegree
  ∃f:ℕ→ Poly E,
   f48 φ δ G C₀ (R.coeff q) F₀ f c j (n-q) (w-4*q) N h q r:=by
 obtain⟨hq,_,_,ha,hb,f,hf,hrest⟩:=hdegree.gap hr hrp hR hroot
 exact⟨f,hy,hh,hN,hr,hq,h₀.aGe,ha,h₀.ode,hf,h₀.g,h₀.source,h₀.lower,hb,hrest⟩
end aaa.bn8
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.bn8
open Finset MvPolynomial abk.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
variable{E F:Type} [Field E][Field F]{B:Box J}{φ:Poly E →+* F}
variable{I:Ideal (Poly E)}{ι:Type}{T:Finset ι}{j:ι→J→E}
  {M:aeH E J}{d:Derivation ℤ E E}{u:ℚ}
  {l s v S V n m k p b c:ℕ}{H Q U W:Poly E}
variable{D Z₀:Poly E}{R:Polynomial (Poly E)}{δ:Derivation ℤ F F}
  {w:ℕ}{x:F}
/-- Projective evaluation in the W variable. This clears one copy of D
per W degree, with no growth from differentiating the other coefficients. -/
def project(R:Polynomial (Poly E))(D Z₀:Poly E):Poly E:=
 ∑i∈range (R.natDegree+1),R.coeff i*Z₀^i*D^(R.natDegree-i)
theorem d4z(φ:Poly E →+* F)(h:φ Z₀=φ D*x)(R:Polynomial (Poly E)):
  φ (project R D Z₀)=φ D^R.natDegree*R.eval₂ φ x:=by
 rw[project,map_sum,Polynomial.eval₂_eq_sum_range,mul_sum]
 apply sum_congr rfl
 intro i hi
 have hi':i≤R.natDegree:=Nat.lt_succ_iff.mp (mem_range.mp hi)
 rw[map_mul,map_mul,map_pow,map_pow,h,mul_pow]
 have he:=congrArg (fun n=>φ D^n) (Nat.add_sub_of_le hi')
 change φ D^(i+(R.natDegree-i))=φ D^R.natDegree at he
 rw[pow_add] at he
 rw[←he]
 ac_rfl
theorem uWk{W:J→ℕ}{a:ℕ}
  (hd:abo W S D)(hz:abo W (S+a) Z₀)
  (h:∀i,R.coeff i≠0→a*i≤b∧abo W (b-a*i) (R.coeff i)):
  abo W (b+R.natDegree*S) (project R D Z₀):=by
 apply abo.sum
 intro i hi
 by_cases ht:R.coeff i=0
 · rw[ht,zero_mul,zero_mul];exact abo.zero
 have hi':i≤R.natDegree:=Nat.lt_succ_iff.mp (mem_range.mp hi)
 obtain⟨h₁,h₂⟩:=h i ht
 apply abo.mono ((h₂.mul (hz.pow i)).mul (hd.pow _))
 have he:(R.natDegree-i)*S+i*S=R.natDegree*S:=by
  rw[←Nat.add_mul,Nat.sub_add_cancel hi']
 rw[Nat.mul_add,Nat.mul_comm i a]
 omega
theorem Bidegree.limit(h:Bidegree R n w):
  R.natDegree≤n∧R.natDegree≤w/4:=by
 by_cases he:R=0
 · simp[he]
 have hd:R.coeff R.natDegree≠0:=by
  rw[Polynomial.coeff_natDegree,Polynomial.leadingCoeff_ne_zero];exact he
 obtain⟨h₁,h₂,_⟩:=h _ hd
 exact⟨h₁,by omega⟩
theorem Bidegree.uWj(h:Bidegree R n w)
  (hd:bov D S V)(hz:bov Z₀ (S+1) (V+4)):
  bov (project R D Z₀) (n+R.natDegree*S) (w+R.natDegree*V):=by
 constructor
 · apply uWk hd.1 hz.1
   intro i hi
   obtain⟨hn,_,hm⟩:=h i hi
   simpa only[Nat.one_mul] using And.intro hn hm.1
 apply uWk hd.2 hz.2
 intro i hi
 obtain⟨_,hw,hm⟩:=h i hi
 exact⟨hw,hm.2⟩
theorem Bidegree.transfer(h:Bidegree R n w)
  (agl:afQ B I T j s v l u m)(hs:af0 B l s v)
  (hd:bov D S V)(hz:bov Z₀ (S+1) (V+4))
  (ha:n+R.natDegree*S≤ m*s)(hb:w+R.natDegree*V≤ m*v)
  (hk:RingHom.ker φ=I)(hu:φ D≠0)(hx:φ Z₀=φ D*x)
  (y:ι→E)(hpoint:∀z∈T,eval (j z) Z₀=eval (j z) D*y z)
  (he:∀z∈T,R.eval₂ (eval (j z)) (y z)=0):
  R.eval₂ φ x=0:=by
 have hc:=h.uWj hd hz
 have alZ:af2 B s v (project R D Z₀) m:=
  ⟨by rw[hs.first];exact hc.1.mono ha,by rw[hs.second];exact hc.2.mono hb⟩
 have hm:project R D Z₀∈I:=by
  apply agl.contains alZ (t:=1) (by decide) (by simp)
  intro z ht
  rw[afF,aeval_eq_eval,d4z _ (hpoint z ht),he z ht,mul_zero]
 rw[←hk,RingHom.mem_ker,d4z _ hx] at hm
 exact(mul_eq_zero.mp hm).resolve_left (pow_ne_zero _ hu)
theorem Bidegree.aum(h:Bidegree R n w)
  (agl:afQ B I T j s v l u m)(hs:af0 B l s v)
  (h₁:M.Small B.S S)(h₂:M.Small B.T V)
  (ha:n+R.natDegree*S≤ m*s)(hb:w+R.natDegree*V≤ m*v)
  (hreg:∀z∈T,M.Regular d (j z))
  (path:dPq φ d δ M)(hy:Coordinates φ δ)(hk:RingHom.ker φ=I)
  (he:∀z∈T,R.eval₂ (eval (j z)) (d (j z 3))=0):
  (R.map φ).eval (boL φ δ 4)=0:=by
 rw[hs.first] at h₁
 rw[hs.second] at h₂
 have hD:M.D∉I:=
  hI5 agl.dim_eq (mul_nonneg agl.pos (by positivity)) agl.agd
   (fun z hz=>(hreg z hz).unit)
 rw[←hk,RingHom.mem_ker] at hD
 have hz:bov (M.v 3) (S+1) (V+4):=
  ⟨(h₁.acz 3).mono (Nat.add_comm _ _).le,
   (h₂.acz 3).mono (by change 3+V≤V+4;omega)⟩
 have hx:φ (M.v 3)=φ M.D*boL φ δ 4:=by
  rw[←boL.step _ _ 3,show boL φ δ 3=_ from hy 3,←path.tangent,
   aeH.differential,acE]
 rw[Polynomial.eval_map]
 exact h.transfer agl hs ⟨h₁.denom,h₂.denom⟩ hz ha hb hk hD hx (fun z=>d (j z 3))
  (fun z ht=>(hreg z ht).acz 3) he
/-- The ordinary middle profile. This uses the actual order of R
before specialization, bounded by w/4, and the original motion. -/
theorem Bidegree.gbX(h:Bidegree R n w)
  (agl:afQ B I T j s v l u m)(hs:af0 B l s v)
  (h₁:M.Small B.S S)(h₂:M.Small B.T V)
  (hS:S≤604)(hV:V≤259)
  (hs':188≤ s)(hv':62≤v)
  (hbudget:(437≤ m∧n≤791∧w≤412)∨(20000≤ m∧n≤18000∧w≤18000))
  (hreg:∀z∈T,M.Regular d (j z))
  (path:dPq φ d δ M)(hy:Coordinates φ δ)(hk:RingHom.ker φ=I)
  (he:∀z∈T,R.eval₂ (eval (j z)) (d (j z 3))=0):
  (R.map φ).eval (boL φ δ 4)=0:=by
 have hq:=h.limit.2
 have ha:n+R.natDegree*S≤ m*s:=by
  rcases hbudget with ⟨hm,hn,hw⟩|⟨hm,hn,hw⟩
  · exact(Nat.add_le_add hn (Nat.mul_le_mul (by omega:R.natDegree≤103) hS)).trans
     ((by decide:791+103*604≤437*188).trans (Nat.mul_le_mul hm hs'))
  exact(Nat.add_le_add hn (Nat.mul_le_mul (by omega:R.natDegree≤4500) hS)).trans
   ((by decide:18000+4500*604≤20000*188).trans (Nat.mul_le_mul hm hs'))
 have hb:w+R.natDegree*V≤ m*v:=by
  rcases hbudget with ⟨hm,hn,hw⟩|⟨hm,hn,hw⟩
  · exact(Nat.add_le_add hw (Nat.mul_le_mul (by omega:R.natDegree≤103) hV)).trans
     ((by decide:412+103*259≤437*62).trans (Nat.mul_le_mul hm hv'))
  exact(Nat.add_le_add hw (Nat.mul_le_mul (by omega:R.natDegree≤4500) hV)).trans
   ((by decide:18000+4500*259≤20000*62).trans (Nat.mul_le_mul hm hv'))
 exact h.aum agl hs h₁ h₂ ha hb hreg path hy hk he
end aaa.bn8
end
end
end
