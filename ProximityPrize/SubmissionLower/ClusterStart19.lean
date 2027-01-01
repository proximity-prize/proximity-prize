import Mathlib.Data.Nat.Basic
import ProximityPrize.SubmissionLower.BlossomExtract19
import ProximityPrize.SubmissionLower.Multiplicity19
import ProximityPrize.SubmissionLower.EntryPocket
import ProximityPrize.SubmissionLower.OrchardSettle19
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
/- Conditional numerical exclusions for the 703, 368, 15 auxiliary relation.
   The truncation order, Sylvester costs and bidegrees are independent of the
   geometric construction of the prices.  See the accompanying Simple.md. -/
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
namespace Aster71.Contact.Mix.Profile
/- The two staircases store one plus the last affordable second coordinate. -/
def wCode:Nat:=0x410410820830c30c41041451451451471c71c820820820828a28a28a28a30c30c30c30c38e38f3cf3d04104114514524924924d34d35145145555555965965975d75d861861865965969a69a69b6db6db71c71c71d75d75d79e79e79e7df7df7e08208208218618618628a28a28a28e38e38e3924924924925965965965965965
def yCode:Nat:=0x2c58d1a3468d1a3468f5ebd7af5ebd7af61c3870e1d5ab56ad5ab56ad5ab56ad5b56ad5ab56ae5cb973162c58f1e3c793264c9972e5cb97366cd9b366cd9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7
def wPay(x y:Nat):Bool:=decide (y<((wCode >>> (6*x))%64))
def yPay(x y:Nat):Bool:=decide (y<((yCode >>> (7*x))%128))
structure Edge where
 x:Nat
 y:Nat
 c:Nat
structure Sector where
 a:Edge
 b:Edge
/-- Lower bound on the order of every coefficient from index i onwards. -/
def Edge.force(p:Edge)(n w r i:Nat):Nat:=
 r-(p.x*n+p.y*w-(p.x*(i+r)+p.y*(4*i+2*r)))/(p.c-p.x-2*p.y)
/-- An exposed top coefficient with equality would give a linear equation. -/
def Edge.linear(p:Edge)(n w r q:Nat):Bool:=
 decide (p.x*(2*(n-r))+p.y*(2*(w-2*r-2*q)+1)<p.c+p.x*212+p.y*91)
def exposes(n w r i t:Nat):Bool:=
 let e:=r-t
 let j:=max i e
 decide (j+t≤n) && decide (4*j+2*t≤w) &&
  !wPay ((n-j-t+e-1)/e) ((w-4*j-2*t+e-1)/e)
def advance(n w r i t:Nat):Nat→Nat
 | 0=>t
 | fuel+1=>
  if r≤t then r
  else if exposes n w r i t then t
  else advance n w r i (t+1) fuel
def Sector.lower(p:Sector)(n w r i t:Nat):Nat:=
 advance n w r i (max t (min (p.a.force n w r i) (p.b.force n w r i))) r
/-- Upper bounds on ordinary and index degree, and a lower bound on contact. -/
structure Law where
 n:Nat
 w:Nat
 t:Nat
def absent:Law:=⟨0,0,0⟩
def Law.paid(v:Law):Bool:=
 if v.t=0 then false
 else if v.n<v.t∨v.w<2*v.t then true
 else if v.t≤2 then yPay v.n v.w
 else
  let k:=4261412864/v.t+1
  yPay (k*v.n/2130706433) (k*v.w/2130706433)
/-- Only use resultants when the X degree per order is at most twice the cap. -/
def resultant(n w t size:Nat):Law:=
 if size≤2*t then ⟨n,w,t⟩ else absent
def cut(a b:Law)(x y:Nat):Bool:=
 decide ((2000*b.n-x*b.t)*(2000*a.w-y*a.t) <
     (x*a.t-2000*a.n)*(y*b.t-2000*b.w))
def blend(a b:Law):Bool:=
 if a.t=0 then false else if b.t=0 then false else
 cut a b 201997 101997 || cut b a 201997 101997 ||
 cut a b 217997 97997 || cut b a 217997 97997
structure Item where
 q:Nat
 z:Nat
 d:Nat
 tail:Nat
 lead:Law
 self:Law
def selfLaw(n w q z d a:Nat):Law:=
 let k:=2*q-1
 resultant (k*n-q*q) (k*w-4*q*q) (k*z+d*(d-1)+a) k
def crossLaw(n w v u:Nat)(f g:Item):Law:=
 if f.q=0 then absent else if g.q=0 then absent else
 resultant (g.q*n+f.q*v-f.q*g.q) (g.q*w+f.q*u-4*f.q*g.q)
  (f.z*g.q+g.z*f.q+f.d*g.d+min f.tail g.tail) (f.q+g.q)
/-- z is the minimum height reached so far and l its last occurrence. -/
def collect(p:Sector)(square:Bool)(n w r q t z l:Nat):Nat→ List Item
 | 0=>[]
 | fuel+1=>
  let t':=p.lower n w r q t
  let h:=max t' (r-q)
  if n<q+h then [] else if w<4*q+2*h then [] else
  let z':=min z h
  let l':=if h≤z then q else l
  let more:=collect p square n w r (q+1) t' z' l' fuel
  let extra:=if 0<q∧h+q=r∧p.a.linear n w r q∧p.b.linear n w r q then 1 else 0
  let lead:Law:=⟨n-q,w-4*q,h+extra⟩
  if lead.paid then more else
  let d:=r-z'
  let a:=q-l'
  let self:=if square && decide (2≤q) then selfLaw n w q z' d a else absent
  if self.paid || blend lead self then more else
  ⟨q,z',d,a,lead,self⟩ :: more
def options(p:Sector)(square:Bool)(n w r q:Nat):List Item:=
 collect p square n w r 0 0 r 0 (min (min n (w/4)) q+1)
def separate(n w v u m:Nat)(f g:Item):Bool:=
 if 24< m*f.q+g.q then true else
 let c:=crossLaw n w v u f g
 c.paid || blend f.lead g.lead || blend f.lead g.self ||
  blend f.self g.lead || blend f.self g.self ||
  blend c f.lead || blend c f.self || blend c g.lead || blend c g.self
def direct(p:Sector)(n w r m v u s:Nat):Bool:=
 let F:=options p true n w r (24/m)
 if F.isEmpty then true else if s=0 then false else
 let G:=options p (decide (m=2∨m=3∧r=1)) v u s 24
 if G.isEmpty then true else
 F.all (fun f=>G.all (fun g=>separate n w v u m f g))
def regular(p:Sector):Bool:=
 decide (6≤p.lower 703 368 15 25 0) &&
  Law.paid ⟨678,268,6⟩ && (options p true 703 368 15 24).isEmpty
end Aster71.Contact.Mix.Profile
end
section
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000

namespace Aster71.Contact.Mix.Profile

/-- Each interior node splits the longer dimension, with weight scaled by four. -/
inductive Plan where
  | leaf : Plan
  | branch : Plan → Plan → Plan

def scan (p : Sector) (N W m r s : Nat) (t : Plan) (a b l h : Nat) : Bool :=
  let lo := max a ((l+3) / 4)
  let hi := min h (3*b + 24/m)
  match t with
  | .leaf =>
    if b < lo then true else if hi < l then true else
      direct p b hi r m (N-m*lo) (min (W-m*l) (3*(N-m*lo)+24)) s
  | .branch left right =>
    if 4*(hi-l) < b-lo then
      let k := (lo+b)/2
      scan p N W m r s left lo k l hi &&
      scan p N W m r s right (k+1) b l hi
    else
      let k := (l+hi)/2
      scan p N W m r s left lo b l k &&
      scan p N W m r s right lo b (k+1) hi

def check (p : Sector) (N W R m r : Nat) (t : Plan) : Bool :=
  let s := R-m*r
  scan p N W m r s t r ((N-s)/m) (2*r) ((W-2*s)/m)

/-- The leading and (when appropriate) self-resultant tests must not
    eliminate the actual Z degree, even on an enlarged rectangle. -/
def Survives (p : Sector) (n w r q Q : Nat) : Prop :=
  ∀ a b : Nat, n ≤ a → w ≤ b →
    ∃ f ∈ options p true a b r Q, f.q = q

/-- For a pair F^m G, whenever each factor is tested at enlarged upper
    bounds, the true Z degrees occur and the two laws are compatible. -/
def Together (p : Sector) (m r s n w q v u j : Nat) : Prop :=
  ∀ a b c d : Nat, n ≤ a → w ≤ b → v ≤ c → u ≤ d →
    ∃ f ∈ options p true a b r (24/m), f.q = q ∧
      (s = 0 ∨ ∃ g ∈ options p (decide (m = 2 ∨ m = 3 ∧ r = 1)) c d s 24,
         g.q = j ∧ separate a b c d m f g = false)

structure Pair (p : Sector) (N W R m r : Nat) where
  n : Nat
  w : Nat
  q : Nat
  v : Nat
  u : Nat
  j : Nat
  nmin : r ≤ n
  wmin : 2*r ≤ w
  vmin : R-m*r ≤ v
  umin : 2*(R-m*r) ≤ u
  deg : m*n+v ≤ N
  wt : m*w+u ≤ W
  order : m*q+j ≤ 24
  ordF : q ≤ n
  wtF : w ≤ 3*n+q
  wtG : u ≤ 3*v+j
  joint : Together p m r (R-m*r) n w q v u j

def Forbidden (p : Sector) (N W R m r : Nat) : Prop := Pair p N W R m r → False

/-- In the mixed triple/square case the first factor has contact one.
    The remaining factors have total contact at least twelve. -/
structure Mixed (p : Sector) where
  n : Nat
  w : Nat
  q : Nat
  qcap : q ≤ 8
  wmin : 2 ≤ w
  wmax : w ≤ 114
  nmax : n ≤ 230
  growth : w ≤ 3*n+q
  first : Survives p n w 1 q 8
  r : Nat
  rpos : 1 ≤ r
  rmax : r ≤ 6
  second : Pair p (703-3*n) (368-3*w) 12 2 r

/-- Numerical content of the conditional profile theorem. -/
structure Discharged (p : Sector) : Prop where
  large : 6 ≤ p.lower 703 368 15 25 0 ∧ Law.paid ⟨678,268,6⟩ = true
  square : ∀ q, ¬Survives p 703 368 15 q 24
  multiple : ∀ m r, 2 ≤ m → m ≤ 15 → 1 ≤ r → r ≤ (15+m-1)/m →
     Forbidden p 703 368 15 m r
  mixed : Mixed p → False

variable {p : Sector} {N W R m r s n w q v u j : Nat}

/-- Closed integer intervals used to combine the finite checks. -/
def Span (P : Nat → Prop) (a b : Nat) : Prop :=
  ∀ i, a ≤ i → i ≤ b → P i

def CheckPower (p : Sector) (m : Nat) : Prop :=
  Span (Forbidden p 703 368 15 m) 1 ((15+m-1)/m)

def Fallback (p : Sector) (l u : Nat) : Prop :=
  ∀ F : Mixed p, l ≤ F.w → F.w ≤ u → False

def smallFirst (p : Sector) (b u : Nat) : Bool :=
  (options p true (b-1) (min u (3*(b-1)+8)) 1 8).isEmpty

end Aster71.Contact.Mix.Profile
end
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option exponentiation.threshold 2000
namespace Aster71.Contact.Mix.Profile

/-- Each pair is an upper right corner. W speeds are relative to (212,91). -/
def wCorners : List (Nat × Nat) :=
  [(10, 36), (17, 35), (23, 34), (30, 33), (36, 32), (42, 31), (47, 30), (53, 29), (58, 28), (63, 27), (68, 26), (73, 25), (77, 24), (82, 23), (86, 22), (91, 21), (95, 20), (99, 19), (103, 18), (108, 17), (112, 16), (116, 15), (120, 14), (123, 13), (131, 11), (139, 9), (146, 7), (150, 6), (157, 4), (160, 3), (164, 2), (167, 1), (171, 0)]
def yCorners : List (Nat × Nat) :=
  [(194, 102), (201, 101), (206, 100), (210, 99), (214, 98), (217, 97), (221, 91), (227, 89), (240, 84), (245, 66), (254, 60), (262, 51), (264, 43)]

def bookTest (xs : List (Nat × Nat)) (code bits size : Nat) : Bool :=
  (List.range size).all fun n =>
    xs.any fun c => decide (n ≤ c.1 ∧ ((code >>> (bits*n)) % (2^bits)) ≤ c.2+1)

/-- On horizontal strip i < x ≤ i+1 the ordinate of the descending segment
    is bounded by its value at i. -/
def edgeTest (a b c d : Nat) : Bool :=
  (List.range (c-a)).all fun t =>
    wPay (a+t+1) (((c-a)*b-t*(b-d)+(c-a)-1)/(c-a))

end Aster71.Contact.Mix.Profile
end
section
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000

namespace Aster71.Contact.Mix.Profile

/-- yLaw19 v asserts a nonzero law with the two degree bounds in v and the order
    lower bound v.t. Its auxiliary X degree is at most v.t * 256731840. -/
structure NoY (yLaw19 : Law → Prop) : Prop where
  paid : ∀ v, yLaw19 v → 0 < v.t → v.n ≤ 1000000 → v.w ≤ 1000000 → v.paid = false
  blend : ∀ v u, yLaw19 v → yLaw19 u → 0 < v.t → 0 < u.t →
    v.n ≤ 1000000 → v.w ≤ 1000000 → u.n ≤ 1000000 → u.w ≤ 1000000 →
    Profile.blend v u = false

/-- A positive-contact product. A coefficient identically zero has no hit. -/
structure Factor where
  n : Nat
  w : Nat
  q : Nat
  r : Nat
  hit : Nat → Nat → Prop

def Factor.empty : Factor := ⟨0,0,0,0,fun _ _ => False⟩

def Edge.expensive (a : Edge) (n w j t e : Nat) : Prop :=
  a.c*e < a.x*(n-j-t)+a.y*(w-4*j-2*t)

/-- Consequences of a nonzero coefficient after taking a normal derivative
    of order t. The actual post-differentiation Z degree is j. -/
def Exposed (p : Sector) (f : Factor) (i t : Nat) : Prop :=
  ∃ j, i ≤ j ∧ f.r-t ≤ j ∧ j+t ≤ f.n ∧ 4*j+2*t ≤ f.w ∧
    wPay ((f.n-j-t+(f.r-t)-1)/(f.r-t)) ((f.w-4*j-2*t+(f.r-t)-1)/(f.r-t)) = false ∧
    (p.a.expensive f.n f.w j t (f.r-t) ∨ p.b.expensive f.n f.w j t (f.r-t))

/-- The linear test uses only the case of equality for the top coefficient.
    No regularity property of an identically vanishing coefficient is required. -/
structure Valid (p : Sector) (yLaw19 : Law → Prop) (f : Factor) : Prop where
  growth : f.w ≤ 3*f.n+f.q
  top : ∃ t, f.hit f.q t
  topOrder : ∀ t, f.hit f.q t → f.r ≤ f.q+t ∧ f.q+t ≤ f.n ∧ 4*f.q+2*t ≤ f.w
  speed : ∀ i t, i ≤ f.q → f.hit i t → t < f.r → Exposed p f i t
  linear : ∀ t, f.hit f.q t → 0 < f.q → t+f.q = f.r →
    ¬(p.a.linear f.n f.w f.r f.q = true ∧ p.b.linear f.n f.w f.r f.q = true)
  lead : ∀ t, 0 < t → (∀ e, f.hit f.q e → t ≤ e) → yLaw19 ⟨f.n-f.q, f.w-4*f.q, t⟩

/-- The shifted i-th coefficient has order at least the left-hand side.
    Here d counts the initial descending steps and a the strict final steps. -/
structure Shape (f : Factor) (z d a : Nat) : Prop where
  top : d+z = f.r
  length : d+a ≤ f.q
  strict : 0 < f.q → a < f.q
  bound : ∀ i j t, i ≤ j → j ≤ f.q → f.hit j t →
    z+(d-i)+(if f.q-a < i then 1 else 0) ≤ max (f.r-i) t

def SelfLaw (yLaw19 : Law → Prop) (f : Factor) : Prop :=
  ∀ z d a, Shape f z d a → 2 ≤ f.q →
    let k := 2*f.q-1
    let t := k*z+d*(d-1)+a
    k ≤ 2*t → yLaw19 ⟨k*f.n-f.q*f.q, k*f.w-4*f.q*f.q, t⟩

def CrossLaw (yLaw19 : Law → Prop) (f g : Factor) : Prop :=
  ∀ z d a z' d' a', Shape f z d a → Shape g z' d' a' → 0 < f.q → 0 < g.q →
    let t := z*g.q+z'*f.q+d*d'+min a a'
    f.q+g.q ≤ 2*t →
      yLaw19 ⟨g.q*f.n+f.q*g.n-f.q*g.q, g.q*f.w+f.q*g.w-4*f.q*g.q, t⟩

/-- Two coprime groups F^m G. Use the empty factor when the remaining
    order is zero. Only the two indicated cases require a self-law for G. -/
structure Groups (p : Sector) (yLaw19 : Law → Prop) (N W Q R m : Nat) where
  f : Factor
  g : Factor
  positive : 1 ≤ f.r
  cap : f.r ≤ (R+m-1)/m
  order : g.r = R-m*f.r
  rest : g.r = 0 → g = Factor.empty
  deg : m*f.n+g.n ≤ N
  wt : m*f.w+g.w ≤ W
  zdeg : m*f.q+g.q ≤ Q
  left : Valid p yLaw19 f
  right : 0 < g.r → Valid p yLaw19 g
  sf : SelfLaw yLaw19 f
  sg : 0 < g.r → (m = 2 ∨ m = 3 ∧ f.r = 1) → SelfLaw yLaw19 g
  cross : 0 < g.r → CrossLaw yLaw19 f g

/-- The mixed case takes F^3 H^2 K with F of contact one and H,K coprime. -/
inductive Decomposition (p : Sector) (yLaw19 : Law → Prop) (f : Factor) : Prop where
  | single (h : SelfLaw yLaw19 f)
  | repeated (m : Nat) (hm : 2 ≤ m) (hcap : m ≤ 15)
      (data : Groups p yLaw19 703 368 f.q 15 m)
  | mixed (a : Factor) (ha : Valid p yLaw19 a) (hs : SelfLaw yLaw19 a) (hr : a.r = 1)
      (hn : 3*a.n+12 ≤ 703) (hw : 3*a.w+24 ≤ 368) (hq : 3*a.q ≤ f.q)
      (data : Groups p yLaw19 (703-3*a.n) (368-3*a.w) (f.q-3*a.q) 12 2)

end Aster71.Contact.Mix.Profile
end
section
set_option maxRecDepth 14000
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Blossom
open MvPolynomial Finset Koala73.Geometry Projection
open scoped Classical
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
local notation "Base" => MvPolynomial (Fin 3)
variable{E F:Type} [Field E][Field F]{φ:Poly E →+* F}
  {H P G Q:Poly E}{q:Base E}{d:Derivation ℤ E E}{δ:Derivation ℤ F F}
  {M:Motion E J}{m n p w:ℕ}
variable{x y a b c r s t u v A B D:ℕ}
def factor(p u D:ℕ):=2*p*u/D+1
theorem height(hp:0<p)(ha:a≤r*256731840)
  (hb:b≤ s*256731840)(hm:u*r+v*s≤4*p):
  (u*a+v*b)/p≤1100000000:=by
 apply Nat.le_of_lt_succ
 rw[Nat.div_lt_iff_lt_mul hp]
 have hh:=Nat.add_le_add (Nat.mul_le_mul_left u ha) (Nat.mul_le_mul_left v hb)
 rw[←mul_assoc,←mul_assoc,←add_mul] at hh
 clear * - hp hm hh; omega
end Aster71.Blossom
end
end
section
set_option maxRecDepth 14000
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Blossom
open MvPolynomial Finset Koala73.Geometry Projection
open scoped Classical
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
local notation "Base" => MvPolynomial (Fin 3)
variable {E F : Type} [Field E] [Field F] {φ : Poly E →+* F}
    {H P G Q : Poly E} {q : Base E} {d : Derivation ℤ E E} {δ : Derivation ℤ F F}
    {M : Motion E J} {m n p w : ℕ}

open Integral19
variable {k : Type} [Field k] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E] {L : ℕ}
local notation "eX" => algebraMap (Polynomial k) E

variable [CharP k p] [CharP E p] [Fact (Nat.Prime p)] [PerfectField k] [Infinite E]
    {r s t V : ℕ}

theorem enough {i : J} (hc : Costs G n w) (he : pderiv i G ≠ 0) :
    1 ≤ n ∧ i.val ≤ w := by
  have hi : i ∈ G.vars := by by_contra h; exact he (pderiv_eq_zero_of_notMem_vars h)
  obtain ⟨a,ha,hi⟩ := coord_term hi
  obtain ⟨u,rfl⟩ := lower_term hi
  have h₁ := hc.1 _ ha
  have h₂ := hc.2 _ ha
  rw [map_add,Finsupp.weight_single,one_smul] at h₁ h₂
  exact ⟨(Nat.le_add_left _ _).trans h₁,(Nat.le_add_left _ _).trans h₂⟩

theorem deep {a : List J} (hc : Costs G n w) (ha : Aster71.Integral19.Normal a) (he : normalPart a G ≠ 0) :
    a.length ≤ n ∧ 2*a.length ≤ w := by
  induction a generalizing G n w with
  | nil => simp
  | cons i a ih =>
    change normalPart a (pderiv i G) ≠ 0 at he
    have hz : pderiv i G ≠ 0 := by
      intro h
      apply he
      rw [h]
      have h' := normalPart_add a (0 : Poly E) 0
      rw [zero_add] at h'
      exact add_left_cancel (h'.symm.trans (add_zero _).symm)
    have hw := enough hc hz
    have ht := ih (hc.pd i) ha.tail he
    have hi := ha i (List.mem_cons_self ..)
    rw [List.length_cons]
    clear * - hw ht hi; omega

theorem positive (h : LawAt k φ n w L) : 0 < n := by
  obtain ⟨G,hg,he,hc,_⟩ := h
  have ht := total_of_cap hc.1
  by_contra! hn
  have hz := totalDegree_eq_zero_iff_eq_C.mp (show G.totalDegree = 0 by omega)
  rw [hz] at he
  apply hg
  rw [hz]
  have hi := (map_eq_zero_iff (φ.comp C) (RingHom.injective _)).mp he
  rw [hi,map_zero]

theorem Site.bounds (h : Site φ M d δ) (hd : NaturalDeriv k d)
    (u : Ticket k φ n w L m) (hn : n < p) : m ≤ n ∧ 2*m ≤ w := by
  by_contra hbad
  have hh : Ticket k φ n w L (2*(p-1)+1) := by
    obtain ⟨P,hp,ha,hb,hc⟩ := u
    refine ⟨P,hp,?_,hb,hc⟩
    intro a h₁ _
    by_cases h₂ : a.length < m
    · exact ha a h₁ h₂
    by_cases hz : normalPart a P = 0
    · rw [hz,map_zero]
    have ht := deep hb h₁ hz
    clear * - hn hbad h₂ ht; omega
  have hz := positive (h.extract (p:=p) (by omega) hd hh (by omega))
  rw [Nat.div_eq_of_lt hn] at hz
  exact Nat.lt_irrefl _ hz

end Aster71.Blossom
end
end
section
set_option maxRecDepth 14000
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Blossom
open MvPolynomial Finset Koala73.Geometry Projection
open scoped Classical
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
local notation "Base" => MvPolynomial (Fin 3)
variable{E F:Type} [Field E][Field F]{φ:Poly E →+* F}
  {H P G Q:Poly E}{q:Base E}{d:Derivation ℤ E E}{δ:Derivation ℤ F F}
  {M:Motion E J}{m n p w:ℕ}
open Integral19
variable{k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]{L:ℕ}
local notation "eX" => algebraMap (Polynomial k) E
variable[CharP k 2130706433][CharP E 2130706433][PerfectField k][Infinite E]
  {r s t V x y:ℕ}
local notation "primeK" => (2130706433:ℕ)
end Aster71.Blossom
end
end
section
set_option maxRecDepth 14000
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Blossom
open MvPolynomial Finset Koala73.Geometry Projection
open scoped Classical
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
local notation "Base" => MvPolynomial (Fin 3)
variable {E F : Type} [Field E] [Field F] {φ : Poly E →+* F}
    {H P G Q : Poly E} {q : Base E} {d : Derivation ℤ E E} {δ : Derivation ℤ F F}
    {M : Motion E J} {m n p w : ℕ}

open Integral19
variable {k : Type} [Field k] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E] {L : ℕ}
local notation "eX" => algebraMap (Polynomial k) E

variable [CharP k 2130706433] [CharP E 2130706433] [PerfectField k] [Infinite E]
    {r s t V x y : ℕ}
local notation "primeK" => (2130706433:ℕ)

open Contact.Mix.Profile
local notation "Lot" => Contact.Mix.Profile.Law

def realLaw (k : Type) [Field k] [Algebra (Polynomial k) E] (φ : Poly E →+* F)
    (a : Lot) := Ticket k φ a.n a.w (a.t*256731840) a.t

def bought (k : Type) [Field k] [Algebra (Polynomial k) E] (φ : Poly E →+* F) :=
  ∃ c ∈ yCorners, LawAt k φ c.1 c.2 1100000000

end Aster71.Blossom
end
end
section
/- The short-equation bound follows the graph specialization in Harry0597's
   QuinticTangent18, adapted from espitau, Proximity Prize #1015,
   a12a547da9757db47b87bd1545a094bec36fa519, P16Arc015 and P17SurfaceSquareGroup.
   Here the trace and its single prolongation take place on the same orbit. -/
set_option maxRecDepth 14000
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Blossom
open MvPolynomial Finset Koala73.Geometry Projection
open scoped Classical
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
variable{E F:Type} [Field E][Field F]{φ:Poly E →+* F}
  {H P G Q:Poly E}{d:Derivation ℤ E E}{δ:Derivation ℤ F F}
  {M:Motion E J}{n w L:ℕ}
variable{k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
/-- All terms are compared on the same residue field. The equations for
    normality and parallelism are stated directly, also for small imports. -/
structure LawMotion(k:Type) [Field k] [Algebra (Polynomial k) E]
  (φ:Poly E →+* F)(M:Motion E J)(d:Derivation ℤ E E)(δ:Derivation ℤ F F)
  (n w L:ℕ)(Q:Poly E):Prop where
 law:Law Q 3 n (w+1)
 root:φ Q=0
 sep:φ (pderiv 3 Q)≠0
 bounded:PolyBox k L Q
 short:ShortEq k Q
 first:(scalarMotion d Q).Small (fun _=>1) (2*(n-1))
 second:(scalarMotion d Q).Small Fin.val (2*w-3)
 orbit:Orbit φ (scalarMotion d Q) d δ
 normal:(scalarMotion d Q).differential d (scalarMotion d Q).D =
  (scalarMotion d Q).D*(scalarMotion d Q).R
 parallel:∀R,(scalarMotion d Q).D*M.differential d R -
  M.D*(scalarMotion d Q).differential d R∈RingHom.ker φ
 tangent:Tangent ((scalarMotion d Q).differential d) (RingHom.ker φ)
theorem scalar_normal(d:Derivation ℤ E E)(Q:Poly E):
  (scalarMotion d Q).differential d (scalarMotion d Q).D =
   (scalarMotion d Q).D*(scalarMotion d Q).R:=by
 let B:=pderiv 3 Q
 let D:=Implicit.delta d (after 3) Q 3 B
 have he:(scalarMotion d Q).differential d B=B*D:=by
  simp only[B,D,scalarMotion,Implicit.motion,Implicit.delta,
   Motion.differential,dr_apply,mul_sum,mul_add,mul_assoc]
 change (scalarMotion d Q).differential d (B*B)=(B*B)*(D+D)
 rw[Derivation.leibniz,smul_eq_mul,he]
 ring
theorem Site.scalarOrbit(h:Site φ M d δ)(he:φ Q=0)
  (hs:φ (pderiv 3 Q)≠0):Orbit φ (scalarMotion d Q) d δ:=by
 refine orbit_last h.orbit.base ?_ he hs (scalar_fixed d Q) ?_ (scalar_normal d Q)
 · intro i hi
   have hz:=h.orbit.coeff (MvPolynomial.X i)
   rw[Motion.differential,dr_X,h.velocity i hi,map_mul] at hz
   have hnext:=mul_left_cancel₀ h.orbit.denom hz
   rw[scalar_next d Q i hi,map_mul,←hnext]
   simp only[after,dite_eq_left hi]
 change φ (pderiv 3 Q*pderiv 3 Q)≠0
 rw[map_mul]
 exact mul_ne_zero hs hs
theorem chart_short(h:PolyBox k L Q)(hl:L≤1100000000)
  (hn:Q.totalDegree≤303):ShortEq k Q:=by
 let v:=algebraMap (Polynomial k) E
 obtain⟨G,rfl,hG⟩:=h.descent
 have hg:G.support=(MvPolynomial.map v G).support:=
  (support_map_of_injective _ (IsFractionRing.injective ..)).symm
 have hm (i) (hi:i∈G.support):Finsupp.degree i≤303:=
  (le_totalDegree (hg ▸ hi)).trans hn
 refine⟨G,1212,1150000000,⟨?_,?_⟩,by decide,rfl⟩
 · intro i hi
   have he:=hm i hi
   have hw:=hG i
   clear * - hl he hw; omega
 intro i hi
 have hi':WeightCap Fin.val (303*3) (MvPolynomial.map v G):=
  (weight_ordinary (k:=3) (fun j:J=>by omega) _).mono
   (Nat.mul_le_mul_right _ hn)
 have hx:=hi' i (hg ▸ hi)
 have hdeg:=hm i hi
 omega
variable[CharP E 2130706433][Infinite E]
/-- A law involving just the first two coordinates cannot have a visible
    first derivative there. Consequently a trace needs at most one lift. -/
theorem Site.separateLaw(h:Site φ M d δ)(hP:P≠0)(he:φ P=0)
  (hc:Integral19.Costs P n w)(hn:n≤303)(hw:3≤w):
  ∃Q,Law Q 3 n (w+1)∧Derived d P Q∧φ Q=0∧φ (pderiv 3 Q)≠0:=by
 have hp:=(RingHom.ker_isPrime φ).ne_top
 have hvar:=has_variable hp (show P∈RingHom.ker φ from he) hP
 let i:=P.vars.max' hvar
 have hi:i∈P.vars:=max'_mem _ _
 have hL:Law P i n w:=⟨total_of_cap hc.1,hc.2,fun _ h=>le_max' _ _ h⟩
 obtain⟨G,j,t,hg,hji,ht,hd,heG,hsG⟩:=hL.trace hi (Derived.base (d:=d))
  (p:=2130706433) (by omega) hp (show P∈RingHom.ker φ from he)
 change φ G=0 at heG
 change φ (pderiv j G)≠0 at hsG
 have hj:2≤j.val:=by
  by_contra hh
  obtain⟨R,hR,hR'⟩:=h.sep
  exact hsG (vanish h.size hR hR' h.orbit h.velocity G heG
   (hg.upper.silent (by omega)) (hg.upper.silent (by omega)) j (by omega))
 have htw:t≤w:=by clear * - hw hvar hji ht hj; omega
 by_cases h3:j=3
 · subst j
   exact⟨G,⟨hg.ordinary,hg.index.mono (by omega),hg.upper⟩,hd,heG,hsG⟩
 have h2:j=2:=by omega
 subst j
 let Q:=dr d 1 (after 3) G
 have hQ:Law Q 3 n (t+1):=hg.next (by decide)
 refine⟨Q,⟨hQ.ordinary,hQ.index.mono (by omega),hQ.upper⟩,hd.up 3,?_,?_⟩
 · exact ascend h.orbit h.velocity heG (hg.upper.silent (by decide))
 unfold Q
 rwa[prolong_pd d hg.upper (by decide:(2:J).val+1=(3:J).val)]
open Contact.Mix.Profile
end Aster71.Blossom
end
end
section
/- An orbit determines a pole driver even when its defining polynomial has
   no bound in the coefficient variable. The independent short equations
   can be retained. Uses the pole geometry from Harry0597's QuinticLocal18
   and QuinticSurface18, after espitau #1015, P16Arc015 and
   P17SurfaceSquareGroup, a12a547da9757db47b87bd1545a094bec36fa519. -/
set_option maxRecDepth 14000
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Blossom
open MvPolynomial Finset Koala73.Geometry Pole Integral19
open scoped Classical
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J

variable {E F : Type} [Field E] [Field F] {φ : Poly E →+* F}
    {M N : Motion E J} {d : Derivation ℤ E E} {δ : Derivation ℤ F F}
    {R : Pole.Driver E} {s v a b c n w l : ℕ} {P Q G H : Poly E}
    {x : J → E} {B : Box J}

/-- Both estimates on a pole motion follow from the two estimates on its
    coefficients. This holds for every driver, including an implicit one. -/
private theorem mover_small {u : J → ℕ} (d : Derivation ℤ E E)
    (hG : WeightCap u a (Pole.sep R)) (hH : WeightCap u (u 3+b) (Pole.num d R))
    (hab : a ≤ b) (hh : a+b ≤ c) (hc : u 0 ≤ c)
    (hu : ∀ i, WeightCap u (u i+(b-a)) (after 3 i : Poly E)) :
    (Pole.mover d R).Small u c := by
  have hv (i) : WeightCap u (u i+b) (Pole.field d R i) := by
    unfold Pole.field
    apply ((hG.mul (hu i)).mono (by omega : a+(u i+(b-a)) ≤ u i+b)).sub
    split
    · subst i
      exact hH
    exact WeightCap.zero
  have he := dr_cap d _ _ (hG.mono hab) hv hG
  exact ⟨(hG.mul hG).mono (by omega),(he.add he).mono hh,
    fun i => (hG.mul (hv i)).mono (by omega),hc⟩

theorem driver_normal (d : Derivation ℤ E E) (R : Pole.Driver E) :
    (Pole.mover d R).differential d (Pole.mover d R).D =
      (Pole.mover d R).D * (Pole.mover d R).R := by
  change Pole.deriv d R (Pole.sep R * Pole.sep R) =
    (Pole.sep R * Pole.sep R) * (Pole.vel d R (Pole.sep R) + Pole.vel d R (Pole.sep R))
  rw [Pole.scaled,Derivation.leibniz]
  simp only [smul_eq_mul]
  ring

/-- A driver, its caps and the original orbit, before removing any samples. -/
structure DriverAt (φ : Poly E →+* F) (d : Derivation ℤ E E) (δ : Derivation ℤ F F)
    (s v : ℕ) (R : Pole.Driver E) : Prop where
  data : Pole.Data R (s/2) ((v+1)/2)
  orbit : Orbit φ (Pole.mover d R) d δ

theorem DriverAt.first (h : DriverAt φ d δ s v R) :
    (Pole.mover d R).Small (fun _ => 1) s := by
  have := h.data.ha
  exact mover_small (a:=s/2) (b:=s/2) d h.data.sep_bounds.1
    ((h.data.num_bounds d).1.mono (by omega)) le_rfl (by omega) (by omega)
    (fun i => (after_one 3 i).mono (by omega))

theorem DriverAt.second (h : DriverAt φ d δ s v R) :
    (Pole.mover d R).Small Fin.val v := by
  have := h.data.hw
  exact mover_small (a:=(v+1)/2-1) (b:=(v+1)/2) d h.data.sep_bounds.2
    ((h.data.num_bounds d).2.mono (by change (v+1)/2+3 ≤ 3+(v+1)/2; omega))
    (by omega) (by omega) (by change 0 ≤ v; omega)
    (fun i => (after_index 3 i).mono (by omega))

theorem DriverAt.visible (h : DriverAt φ d δ s v R) : φ (Pole.sep R) ≠ 0 := by
  intro h₀
  apply h.orbit.denom
  change φ (Pole.sep R * Pole.sep R) = 0
  rw [map_mul,h₀,zero_mul]

theorem DriverAt.parallel (h : DriverAt φ d δ s v R) (hm : Orbit φ M d δ) :
    ∀ p, (Pole.mover d R).D * M.differential d p -
      M.D * (Pole.mover d R).differential d p ∈ RingHom.ker φ := by
  intro p
  apply RingHom.mem_ker.mpr
  rw [map_sub,map_mul,map_mul,h.orbit.coeff,hm.coeff]
  ring

theorem DriverAt.regular (h : DriverAt φ d δ s v R) (hm : Orbit φ M d δ)
    (hx : ∀ p ∈ RingHom.ker φ, eval x p = 0)
    (hr : M.Regular d x) (hn : eval x (Pole.sep R) ≠ 0) :
    (Pole.mover d R).Regular d x := by
  have hu : eval x (Pole.mover d R).D ≠ 0 := by
    change eval x (Pole.sep R * Pole.sep R) ≠ 0
    rw [map_mul]
    exact mul_ne_zero hn hn
  have hv (i) : eval x ((Pole.mover d R).v i) = eval x (Pole.mover d R).D * d (x i) := by
    have H := hx _ (h.parallel hm (MvPolynomial.X i))
    rw [Motion.differential,Motion.differential,dr_X,dr_X,map_sub,map_mul,map_mul,hr.velocity] at H
    exact mul_left_cancel₀ hr.unit (by rw [← sub_eq_zero]; linear_combination -H)
  refine ⟨hu,mul_left_cancel₀ hu ?_,hv⟩
  have H := congrArg (eval x) (driver_normal d R)
  rw [Motion.differential,dr_eval d _ _ x hv,map_mul] at H
  exact H.symm

/-- A second independent equation can be kept for the graph argument. Only
    its separating partial and the driver's denominator need to be tested. -/
theorem DriverAt.filter (h : DriverAt φ d δ s v R) (hm : Orbit φ M d δ)
    (he : Speeds B l s v) (hr : Law P 3 n w)
    (hp : φ (pderiv 3 P) ≠ 0) (hs : s/2 + (n-1) ≤ 2*s)
    (hv : (v+1)/2-1 + (w-3) ≤ 2*v) :
    ∃ L, φ L ≠ 0 ∧ Tariff B s v L 2 ∧ ∀ x, (∀ p ∈ RingHom.ker φ, eval x p = 0) →
      M.Regular d x → eval x L ≠ 0 →
      eval x (pderiv 3 P) ≠ 0 ∧ (Pole.mover d R).Regular d x := by
  refine ⟨Pole.sep R * pderiv 3 P,?_,⟨?_,?_⟩,?_⟩
  · rw [map_mul]
    exact mul_ne_zero h.visible hp
  · rw [he.first]
    exact (h.data.sep_bounds.1.mul ((WeightCap.of_total hr.ordinary).pd 3)).mono hs
  · rw [he.second]
    exact (h.data.sep_bounds.2.mul (hr.index.pd 3)).mono hv
  intro x hx hu hx'
  rw [map_mul] at hx'
  exact ⟨right_ne_zero_of_mul hx',h.regular hm hx hu (left_ne_zero_of_mul hx')⟩

/-- Use the convention of Pole.field, namely W is minus top over den. -/
def directDriver (G H : Poly E) : Pole.Driver E := ⟨G,fun _ => -H⟩

theorem Site.directOrbit (h : Site φ M d δ) (hg : φ G ≠ 0)
    (hh : φ G * δ (φ (MvPolynomial.X 3)) = φ H) :
    Orbit φ (Pole.mover d (directDriver G H)) d δ := by
  let R := directDriver G H
  let N := Pole.mover d R
  have hd : φ N.D ≠ 0 := by
    change φ (G*G) ≠ 0
    rw [map_mul]
    exact mul_ne_zero hg hg
  have hv (i : J) (hi : i < 3) : φ (N.v i) = φ N.D * δ (φ (MvPolynomial.X i)) := by
    have hn := h.orbit.coeff (MvPolynomial.X i)
    rw [Motion.differential,dr_X,h.velocity i hi,map_mul] at hn
    have hx := mul_left_cancel₀ h.orbit.denom hn
    change φ (G * (G * after 3 i - if i = 3 then -H else 0)) =
      φ (G*G) * δ (φ (MvPolynomial.X i))
    rw [if_neg hi.ne,sub_zero,map_mul,map_mul,map_mul,hx,mul_assoc]
  have hv₃ : φ (N.v 3) = φ N.D * δ (φ (MvPolynomial.X 3)) := by
    change φ (G * (G * after 3 3 - if (3:J) = 3 then -H else 0)) =
      φ (G*G) * δ (φ (MvPolynomial.X 3))
    simp only [if_true,after,lt_self_iff_false,dite_false,mul_zero,zero_sub,neg_neg,map_mul,
      mul_assoc,hh]
  have ha (p : Poly E) : φ (N.differential d p) = φ N.D * δ (φ p) := by
    apply sub_eq_zero.mp
    rw [last_velocity h.orbit.base hv p,hv₃,sub_self,zero_mul]
  refine ⟨ha,hd,mul_left_cancel₀ hd ?_⟩
  symm
  change φ N.D * δ (φ N.D) = φ N.D * φ N.R
  rw [← ha]
  exact (congrArg φ (driver_normal d R)).trans (map_mul φ N.D N.R)

theorem Site.direct (h : Site φ M d δ) (hy : Coordinates φ δ)
    (hg : φ G ≠ 0) (hh : φ G * trajectory φ δ 4 = φ H)
    (hG : Costs G a b) (hH : Costs H (a+1) (b+4))
    (hs : 2*a ≤ s) (hv : 2*b+1 ≤ v) (hs' : 2 ≤ s) (hv' : 7 ≤ v) :
    DriverAt φ d δ s v (directDriver G H) := by
  have hx : trajectory φ δ 4 = δ (φ (MvPolynomial.X 3)) := by
    rw [← hy 3]; exact (trajectory.step φ δ (3:J).val).symm
  rw [hx] at hh
  refine ⟨⟨by omega,by omega,⟨hG.1.mono (by omega),hG.2.mono (by clear * - hv; omega)⟩,?_⟩,
    h.directOrbit hg hh⟩
  intro d'
  exact ⟨hH.1.neg.mono (by omega),hH.2.neg.mono (by omega)⟩

theorem Site.implicit (h : Site φ M d δ) (hl : Law P 3 n w)
    (he : φ P = 0) (hp : φ (pderiv 3 P) ≠ 0)
    (hs : 2*(n-1) ≤ s) (hv : 2*(w-3)+1 ≤ v)
    (hs' : 76 ≤ s) (hv' : v=62 ∨ v=76 ∨ v=84 ∨ 84 ≤ v) :
    DriverAt φ d δ s v (Pole.implicitDriver P) := by
  refine ⟨Pole.from_law hl hs hv hs' hv',?_⟩
  rw [Pole.implicit_mover]
  exact h.scalarOrbit he hp

theorem Site.zeroOrder (h : Site φ M d δ) (hy : Coordinates φ δ) {A : ℕ → Poly E}
    (he : Equation φ δ G H A 212 (90+(1-0)) 0) :
    DriverAt φ d δ 426 193 (directDriver G H) := by
  have hh : φ G * trajectory φ δ 4 = φ H := by
    simpa only [Function.iterate_zero_apply,range_zero,sum_empty,add_zero] using he.ode
  exact h.direct hy he.lead hh he.g he.source (by decide) (by decide) (by decide) (by decide)

variable [CharP E 2130706433] [Infinite E]

theorem Site.freeDriver (h : Site φ M d δ) (hp : P ≠ 0) (he : φ P = 0)
    (hc : Costs P n w) (hn : n ≤ 303) (hw : 3 ≤ w)
    (hs : 2*(n-1) ≤ s) (hv : 2*w-3 ≤ v)
    (hs' : 76 ≤ s) (hv' : v=62 ∨ v=76 ∨ v=84 ∨ 84 ≤ v) :
    ∃ Q, Law Q 3 n (w+1) ∧ φ Q = 0 ∧ φ (pderiv 3 Q) ≠ 0 ∧
      DriverAt φ d δ s v (Pole.implicitDriver Q) := by
  obtain ⟨Q,hq,_,eq,sq⟩ := h.separateLaw hp he hc hn hw
  exact ⟨Q,hq,eq,sq,h.implicit hq eq sq hs (by clear * - hw hv hv'; omega) hs' hv'⟩

theorem Site.zeroCoeffs (h : Site φ M d δ)
    (hz : ∃ P ∈ RingHom.ker φ, P ≠ 0 ∧ Costs P 213 95) :
    ∃ R, DriverAt φ d δ 426 193 R := by
  obtain ⟨P,hm,hp,hc⟩ := hz
  obtain ⟨Q,_,_,_,hQ⟩ := h.freeDriver hp (RingHom.mem_ker.mp hm) hc (by decide) (by decide)
    (s:=426) (v:=193) (by decide) (by decide) (by decide) (by decide)
  exact ⟨_,hQ⟩

/-- Both exceptional cases of flex_cases use the same chart. -/
theorem Site.flexSplit (h : Site φ M d δ) (hy : Coordinates φ δ)
    {I : Ideal (Poly E)} (hk : RingHom.ker φ = I) {A : ℕ → Poly E}
    (hf : (P ∈ I ∧ (∀ i, A i ∈ I) ∧ ∃ K ∈ I, K ≠ 0 ∧ Costs K 213 95) ∨
      ∃ t < 6, (∀ i, t < i → A i ∈ I) ∧
        Equation φ δ (A t) (-P) (fun i => -A i) 212 (90+(1-t)) t) :
    (∃ R, DriverAt φ d δ 426 193 R) ∨
    ∃ t, 0 < t ∧ t < 6 ∧ Equation φ δ (A t) (-P) (fun i => -A i) 212 90 t := by
  rcases hf with ⟨_,_,hz⟩ | ⟨t,ht,_,he⟩
  · left
    rw [← hk] at hz
    exact h.zeroCoeffs hz
  by_cases h₀ : t = 0
  · subst t
    exact Or.inl ⟨_,h.zeroOrder hy he⟩
  rw [show 90+(1-t) = 90 by omega] at he
  exact Or.inr ⟨t,by omega,ht,he⟩

end Aster71.Blossom
end
end
section
/- A curve bound for a pole driver on the starting surface. This combines
   the two cases of QuinticSurface18.Fourth.Bounds.curves, adapted from
   espitau #1015, a12a547da9757db47b87bd1545a094bec36fa519, P16Arc015
   and P17SurfaceSquareGroup, with regularity inherited along an orbit. -/
set_option maxRecDepth 14000
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Blossom
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol ProximityPrize.Benchmark
open scoped Classical
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
variable{E F:Type} [Field E][Field F]{φ:Poly E →+* F}
  {M:Motion E J}{d:Derivation ℤ E E}{δ:Derivation ℤ F F}
  {R:Pole.Driver E}{s v a b c n w l:ℕ}{P:Poly E}{B:Box J}
  {I:Ideal (Poly E)}{T:Finset K}{f:Family}{ι:K →+* E}{u:E}
  {j:K→J→E}{basis:f.MidBasis}{r:MidRate}
theorem DriverAt.allow(h:DriverAt φ d δ s v R)(hc:Speeds B l s v):
  Allowed (B.chart E) (Pole.sep R) (1/(l:ℚ)):=by
 have ha:Tariff B s v (Pole.sep R) 1:=by
  refine⟨?_,?_⟩
  · rw[hc.first,one_mul]
    exact h.data.sep_bounds.1.mono (by omega)
  rw[hc.second,one_mul]
  exact h.data.sep_bounds.2.mono (by clear * -; omega)
 simpa only[Nat.cast_one] using ha.allowed hc.pos hc.horizontal hc.vertical
theorem DriverAt.stream(h:DriverAt φ d δ s v R)(hj:JetData f ι u d j T 3 n)
  (hc:Speeds B l s v)(hr:∀z∈T,(Pole.mover d R).Regular d (j z)):
  OnCurve f ι u j T B l n (Pole.mover d R).D ((Pole.mover d R).flow d):=
 (Pole.mover d R).onCurve hr hj.init hj.constant hj.unit hj.char hj.fresh hj.inside hj.inj
  hc.pos (by rw[hc.first];exact h.first) (by rw[hc.second];exact h.second)
  hc.horizontal hc.vertical
/-- On components where the denominator vanishes it is a scalar law. On the
    complement we remove the exceptional samples for one unit of tariff. -/
theorem DriverAt.curves[CharP E 2130706433](h:DriverAt φ d δ s v R)
  (hm:Orbit φ M d δ)(hk:RingHom.ker φ=I)
  (hz:∀z∈T,j z∈zeroLocus E I)(hreg:∀z∈T,M.Regular d (j z))
  (hj:JetData f ι u d j T 3 n)(hc:Speeds B l s v)(hs:s≤600)
  (hr:r.Valid basis.d)(hn:2*r.beta≤n)(hl:l≤r.c):
  RateCap (B.chart E) I T j (fun _=>1) 1 ((r.c+1:ℚ)/l):=by
 intro P _ hp hd
 have hv:=h.data.hw
 by_cases hG:Pole.sep R∈P
 · have hg:Pole.sep R≠0:=by
    intro e
    exact h.visible (e ▸ map_zero φ)
   have hh:=has_variable hp.ne_top hG hg
   let i:=(Pole.sep R).vars.max' hh
   have hi:i∈(Pole.sep R).vars:=max'_mem _ _
   have hL:Law (Pole.sep R) i (s/2) ((v+1)/2-1):=
    ⟨total_of_cap h.data.sep_bounds.1,h.data.sep_bounds.2,fun _ ha=>le_max' _ _ ha⟩
   exact(hj.sub (Subset.refl _) (by omega:i≤3)).mid_curve hL hi
    (by omega:s/2<2130706433) hc (by omega) (by clear * - hv hh; omega) hr hn hl
    P (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hG)) hp hd
 rw[←load_incident,add_div]
 let S:=incident P T j
 have hi:S⊆T:=incident_sub
 have hx:∀z∈S,j z∈zeroLocus E P:=fun _ a=>(mem_incident.mp a).2
 apply discard_one (hj.inj.mono hi) hp hd hG (h.allow hc)
 let W:=S.filter fun z=>eval (j z) (Pole.sep R)≠0
 have hw:W⊆S:=filter_subset _ _
 have sub:=hj.sub (hw.trans hi) (le_refl 3)
 have mv (z) (a:z∈W):(Pole.mover d R).Regular d (j z):=by
  refine h.regular hm ?_ (hreg z (hi (hw a))) (mem_filter.mp a).2
  intro Q hQ
  rw[←aeval_eq_eval]
  exact hz z (hi (hw a)) Q (hk ▸ hQ)
 refine(h.stream sub hc mv).mid_onPrime hr hn hl ?_ hp hd (fun z a=>hx z (hw a))
 simpa only[Motion.flow,eval_X,Pole.mover] using sub.values
end Aster71.Blossom
end
end
section
/- From an active law of weight 145 one can obtain a separating law
   without paying an extra unit. This uses Harry0597's 71.18 trace and
   short-equation estimates based on espitau #1015, P16Arc015 and
   P17SurfaceSquareGroup, a12a547da9757db47b87bd1545a094bec36fa519. -/
set_option maxRecDepth 14000
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Blossom
open MvPolynomial Finset Koala73.Geometry Projection
open scoped Classical
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
variable{E F:Type} [Field E][Field F]{φ:Poly E →+* F}
  {P:Poly E}{d:Derivation ℤ E E}{δ:Derivation ℤ F F}
  {M:Motion E J}{I:Ideal (Poly E)}{n w L:ℕ}
  {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
theorem neo4(h:PolyBox k L P)(hl:L≤1100000000)
  (hn:P.totalDegree≤335):ShortEq k P:=by
 let v:=algebraMap (Polynomial k) E
 obtain⟨G,rfl,hG⟩:=h.descent
 have hg:G.support=(MvPolynomial.map v G).support:=
  (support_map_of_injective _ (IsFractionRing.injective ..)).symm
 have hm (i) (hi:i∈G.support):Finsupp.degree i≤335:=
  (le_totalDegree (hg ▸ hi)).trans hn
 refine⟨G,1340,1190000000,⟨?_,?_⟩,by decide,rfl⟩
 · intro i hi
   have he:=hm i hi
   have hw:=hG i
   clear * - hl he hw; omega
 intro i hi
 have hi':WeightCap Fin.val (335*3) (MvPolynomial.map v G):=
  (weight_ordinary (k:=3) (fun j:J=>by omega) _).mono
   (Nat.mul_le_mul_right _ hn)
 have hx:=hi' i (hg ▸ hi)
 have hdeg:=hm i hi
 omega
variable[CharP E 2130706433][Infinite E]
end Aster71.Blossom
end
end
section
set_option maxRecDepth 18000
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Integral19
open Finset MvPolynomial Koala73.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
variable{E F:Type} [Field E][Field F]{B:Box J}{φ:Poly E →+* F}
variable{I:Ideal (Poly E)}{ι:Type}{T:Finset ι}{j:ι→J→E}
  {M:Motion E J}{d:Derivation ℤ E E}{u:ℚ}
  {l s v S V n m k p b c:ℕ}{H Q U W:Poly E}
/-- Ordinary-degree-only bounds suffice for the finite tangency test.
The speeds of M need not fit a single derivative step in the eventual
budget s,v. The leading-degree argument in the final cut is independent
of this auxiliary finite test. -/
theorem finite_still(heavy:Heavy B I T j s v l u m)
  (hs:Speeds B l s v)(h₁:M.Small B.S S)(h₂:M.Small B.T V)
  (hreg:∀z∈T,M.Regular d (j z))
  (he:∀z∈T,eval (j z) H=0)
  (ha:H.totalDegree+n*S≤ m*s)(hb:3*H.totalDegree+n*V≤ m*v):
  Still (M.differential d) I n H:=by
 have small {w:J→ℕ} {c k:ℕ} (hm:M.Small w c) (hw:WeightCap w k H) (i:ℕ):
   WeightCap w (k+i*c) ((M.differential d)^[i] H):=by
  induction i with
  | zero=>simpa
  | succ i ih=>
   rw[Function.iterate_succ_apply',Nat.succ_mul,←Nat.add_assoc]
   exact dr_cap _ _ _ hm.denom hm.velocity ih
 have hh:WeightCap B.S H.totalDegree H:=by
  rw[hs.first]
  exact WeightCap.of_total le_rfl
 have ht:WeightCap B.T (3*H.totalDegree) H:=by
  rw[hs.second,Nat.mul_comm]
  exact weight_ordinary (by intro i;omega) _
 intro i hi
 apply heavy.contains (t:=1) (k:=m) _ (by decide) (by simp)
 · intro z hz
   exact(Tangent.thickened (hreg z hz).velocity 1).still
    (thick_one.mpr (by rw[aeval_eq_eval];exact he z hz)) n i hi
 exact⟨(small h₁ hh i).mono ((Nat.add_le_add_left (Nat.mul_le_mul_right _ hi.le) _).trans ha),
  (small h₂ ht i).mono ((Nat.add_le_add_left (Nat.mul_le_mul_right _ hi.le) _).trans hb)⟩
/-- Flexible version of Heavy.graph_implies_tangent. A regular equation
of degree ≤ b and a second equation of degree ≤ c suffice. We use n
derivative steps, with the split at affine degree c. -/
theorem regular_test[CharP E p][Infinite E]
  (heavy:Heavy B I T j s v l u m)(hs:Speeds B l s v)
  (h₁:M.Small B.S S)(h₂:M.Small B.T V)(hreg:∀z∈T,M.Regular d (j z))
  (hH:H∈I)(hsep:pderiv 3 H∉I)(hdeg:H.totalDegree≤b)
  (hbc:b≤c)(hn:b<n)(hp:n<p)
  (ha:c+n*S≤ m*s)(hb:3*c+n*V≤ m*v)
  (haux:∀Q∈I,Prime Q→Q∣H→pderiv 3 Q∉I →
   ∃W,W∉Ideal.span {Q}∧W.totalDegree≤c∧ ∀z∈T,eval (j z) W=0):
  Tangent (M.differential d) I:=by
 have motion {W:Poly E} (hw:W.totalDegree≤c) (he:∀z∈T,eval (j z) W=0):
   Still (M.differential d) I n W:=
  finite_still heavy hs h₁ h₂ hreg he (by omega) (by clear * - hb hw; omega)
 have hH':=motion (hdeg.trans hbc) (fun z hz=>by rw[←aeval_eq_eval];exact heavy.sites z hz H hH)
 obtain⟨Q,hQ,hq,hd,hs',hst⟩:=regular_factor heavy.prime hH hsep hH'
 have hh:H≠0:=by rintro rfl;exact hsep (by simp)
 have hdq:=(totalDegree_le_of_dvd_of_isDomain hd hh).trans hdeg
 by_cases hlow:affineDegree I≤c
 · apply Tangent.low heavy.prime heavy.dim_eq hq hQ hs' hst hp (hdq.trans_lt hn)
   intro W hW hW'
   exact motion (Nat.cast_le.mp (hW'.trans hlow))
    (fun z hz=>by rw[←aeval_eq_eval];exact heavy.sites z hz W hW)
 obtain⟨W,hnq,hW,hz⟩:=haux Q hQ hq hd hs'
 apply Tangent.test heavy.prime heavy.dim_eq hq hnq hst (motion hW hz) hp
 have hc:(W.totalDegree:ℚ)≤affineDegree I:=
  (Nat.cast_le.mpr hW).trans (le_of_not_ge hlow)
 exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hc (by positivity))
  (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr (hdq.trans_lt hn)) (affineDegree_pos heavy.prime.ne_top))
theorem two_equations[CharP E p][Infinite E]
  (heavy:Heavy B I T j s v l u m)(hs:Speeds B l s v)
  (h₁:M.Small B.S S)(h₂:M.Small B.T V)(hreg:∀z∈T,M.Regular d (j z))
  (hH:H∈I)(hsep:pderiv 3 H∉I)(hdeg:H.totalDegree≤b)
  (hbc:b≤c)(hn:b<n)(hp:n<p)
  (ha:c+n*S≤ m*s)(hb:3*c+n*V≤ m*v)
  (hU:U∈I)(hprime:Prime U)(hU':U.totalDegree≤c)
  (hW:W∉Ideal.span {U})(hW':W.totalDegree≤c)(hew:∀z∈T,eval (j z) W=0):
  Tangent (M.differential d) I:=by
 apply regular_test heavy hs h₁ h₂ hreg hH hsep hdeg hbc hn hp ha hb
 intro Q _ hq _ _
 by_cases hd:Q∣U
 · have hd':U∣Q:=(hq.irreducible.associated_of_dvd hprime.irreducible hd).symm.dvd
   exact⟨W,fun h=>hW (Ideal.mem_span_singleton.mpr (hd'.trans
    (Ideal.mem_span_singleton.mp h))),hW',hew⟩
 exact⟨U,fun h=>hd (Ideal.mem_span_singleton.mp h),hU',
  fun z hz=>by rw[←aeval_eq_eval];exact heavy.sites z hz U hU⟩
/-- Example suited to a scalar motion up to (604,259), without requiring
the final derivative charges to be that large. -/
theorem wide_test[CharP E 2130706433][Infinite E]
  (heavy:Heavy B I T j s v l u m)(hs:Speeds B l s v)
  (hm:20000≤ m)(hs₀:188≤ s)(hv₀:62≤v)
  (h₁:M.Small B.S 604)(h₂:M.Small B.T 259)(hreg:∀z∈T,M.Regular d (j z))
  (hH:H∈I)(hsep:pderiv 3 H∉I)(hdeg:H.totalDegree≤3999)
  (hU:U∈I)(hprime:Prime U)(hU':U.totalDegree≤65000)
  (hW:W∉Ideal.span {U})(hW':W.totalDegree≤65000)
  (hew:∀z∈T,eval (j z) W=0):
  Tangent (M.differential d) I:=by
 exact two_equations (p:=2130706433) (n:=4000) heavy hs h₁ h₂ hreg hH hsep hdeg
  (by decide) (by decide) (by decide) ((by decide:65000+4000*604≤20000*188).trans
    (Nat.mul_le_mul hm hs₀)) ((by decide:3*65000+4000*259≤20000*62).trans
    (Nat.mul_le_mul hm hv₀)) hU hprime hU' hW hW' hew
end Aster71.Integral19
end
end
section
/- The graph argument follows espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P16Arc015 and P17SurfaceSquareGroup,
as specialized to 71.18 by QuinticSurface18. -/
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
local notation "Poly" => MvPolynomial Coord
variable {E:Type} [Field E] [Infinite E] [CharP E 2130706433]
  {k:Type} [Field k] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  {f:Family} {b:f.MidBasis} {κ₀:K →+* k} {ι:K →+* E}
  {d:Derivation ℤ E E} {T:Finset K} {j₀:K→ Coord→E} {G:Ideal (Poly E)}
  {B₀:Box Coord} {r:MidRate} {δ₁ g n l s v₀ b₀ w₀ b₁ w₁:ℕ}
  {U V R L:Poly E} {A₀:Pole.Driver E}
local notation "ν" => algebraMap (Polynomial k) E
open Blossom Pole.Cluster
variable {H:Poly E} {m N:ℕ} {c:ℚ}
/-- The tangency test for the original separating equation only needs
a finite run. The derivative speeds need not fit the subsequent graph. -/
theorem Heavy.site19
  (h:Heavy B₀ G T j₀ s v₀ l c m) (he:Speeds B₀ l s v₀)
  (hs:188≤ s) (hv:76≤v₀) (hm:5000≤ m)
  (hR:R∈G) (hsep:pderiv 3 R∉G) (hr:Law R 3 b₀ w₁)
  (hb:b₀≤335) (hw:w₁≤145) (hreg:∀z∈T,(scalarMotion d R).Regular d (j₀ z))
  (hU:U∈G) (hp:Prime U) (hd:U.totalDegree≤540)
  (hV:V∉Ideal.span {U}) (hn:V.totalDegree≤540) (hVg:V∈G):
  ∃(F:Type) (_:Field F) (φ:Poly E →+* F) (δ:Derivation ℤ F F),
   G=RingHom.ker φ∧Site φ (scalarMotion d R) d δ:=by
 have h₁:(scalarMotion d R).Small B₀.S 668:=by
  rw[he.first];exact hr.first Dp (by clear * - hb; omega)
 have h₂:(scalarMotion d R).Small B₀.T 285:=by
  rw[he.second];exact hr.second (by omega)
 have ht:=Integral19.two_equations (p:=2130706433) (n:=400) h he h₁ h₂ hreg hR hsep
  (hr.ordinary.trans hb) (by decide:335≤540) Dp Dp
  ((by decide:540+400*668≤5000*188).trans (Nat.mul_le_mul hm hs))
  ((by decide:3*540+400*285≤5000*76).trans (Nat.mul_le_mul hm hv))
  hU hp hd hV hn (fun z hz=>by rw[←aeval_eq_eval];exact h.sites z hz V hVg)
 obtain⟨F,inst,φ,rfl,hφ⟩:=fraction_point G h.prime
 have hD:φ (scalarMotion d R).D≠0:=by
  have h₀:φ (pderiv 3 R)≠0:=hsep
  simpa only[scalarMotion,Implicit.motion,map_mul,mul_ne_zero_iff,and_self] using h₀
 obtain⟨δ,hδ⟩:=Orbit.exists_orbit hφ ht hD (by rw[Aster71.scalar_rate,map_mul])
 refine⟨F,inst,φ,δ,rfl,h.dim_eq,⟨R,hR,hsep⟩,hδ,?_⟩
 intro i hi
 simp only[scalarMotion,Implicit.motion,Implicit.W,if_neg (ne_of_lt hi),sub_zero,mul_assoc]
/-- A surface exceeding the stated price still exceeds the inner price
after removing the exceptional zeroes. All equations remain available in
the same prime ideal. -/
theorem JetData.bud19 {cost cost':ℚ}
  (hjet:JetData f ι (ν Polynomial.X) d j₀ T 3 n)
  (he:Speeds B₀ l s v₀) (hs:188≤ s) (hv:76≤v₀)
  (hp:G.IsPrime) (hdim:dim G=2) (hz:∀z∈T,j₀ z∈zeroLocus E G)
  (hH:H∈G) (hHp:Prime H) (hLaw:Law H 3 b₀ w₀) (hi:3∈H.vars)
  (hb:b₀≤335) (hw:w₀≤145) (hBox:PolyBox k N H) (hN:N≤1100000000)
  (hV:V∉Ideal.span {H}) (hVd:V.totalDegree≤540) (hVw:WeightCap Fin.val 235 V)
  (hVk:ShortEq k V) (hVz:∀z∈T,eval (j₀ z) V=0)
  (hd:NaturalDeriv k d) (hcur:RateCap (B₀.chart E) G T j₀ (fun _=>1) 1 c)
  (hc:0≤c) (hm:5000≤ m)
  (hprice:c*((m:ℚ)/l)+c*(2/l)≤cost) (hcost:cost'+c*(2/l)≤cost)
  (hex:¬ Cap (load G T j₀ (fun _=>1)) 2 (cost*coeff (B₀.chart E) G 2)):
  ∃(F:Type) (_:Field F) (φ:Poly E →+* F) (δ:Derivation ℤ F F) (R:Poly E) (a:ℕ),
   G=RingHom.ker φ∧Site φ (scalarMotion d R) d δ ∧
   Law R 3 b₀ a∧a-3≤w₀-3∧R∈G∧pderiv 3 R∉G∧ShortEq k R ∧
   (∀U:Poly E,Prime U→ ∃V∈G,V∉Ideal.span {U}∧V.totalDegree≤540 ∧
    WeightCap Fin.val 235 V∧ShortEq k V) ∧
   ∃S⊆T,Heavy B₀ G S j₀ s v₀ l c m ∧
    (∀z∈S,(scalarMotion d R).Regular d (j₀ z)) ∧
    (∀z∈S,eval (j₀ z) (pderiv 3 R)≠0) ∧
    ¬ Cap (load G S j₀ (fun _=>1)) 2 (cost'*coeff (B₀.chart E) G 2):=by
 have hcoef:=coeff_nonneg hdim.le (B:=B₀.chart E)
 have hh:Heavy B₀ G T j₀ s v₀ l c m:=by
  refine⟨hp,hdim,hz,he.pos,he.horizontal,he.vertical,hc,hcur,fun hx=>hex ?_⟩
  exact cap_mono hx (fun _=>le_rfl) (mul_le_mul_of_nonneg_right
   ((le_add_of_nonneg_right (show 0≤c*(2/l) by positivity)).trans hprice) hcoef)
 have hVg:V∈G:=hh.contains (he.ordinary_charge V) (t:=1) Dp
  (by clear * - hVd hm; omega) (fun z hz=>thick_one.mpr (by rw[aeval_eq_eval];exact hVz z hz))
 obtain⟨R,a,hr,ha,hder,hR,hsep⟩:=
  hh.full he hjet.aligned (by clear * - hb hm; omega) hLaw hi (by omega:b₀<2130706433) hH
 have htar:Tariff B₀ s v₀ (pderiv 3 R) 2:=by
  constructor
  · rw[he.first];exact((WeightCap.of_total hr.ordinary).pd 3).mono (by clear * - hs hb; omega)
  rw[he.second];exact(hr.index.pd 3).mono (by clear * - hv hw ha; omega)
 let S:=T.filter (fun z=>eval (j₀ z) (pderiv 3 R)≠0)
 have hs':S⊆T:=filter_subset _ _
 have hns (z) (hz':z∈S):eval (j₀ z) (pderiv 3 R)≠0:=(mem_filter.mp hz').2
 have cut (q:ℚ) (hq:q+c*(2/l)≤cost):
   ¬ Cap (load G S j₀ (fun _=>1)) 2 (q*coeff (B₀.chart E) G 2):=by
  intro hq'
  apply hex
  have hx:=hcur.discard (d:=2) hc Dp le_rfl hp hdim hsep
   (htar.allowed he.pos he.horizontal he.vertical) hq'
  exact cap_mono hx (fun _=>le_rfl)
   (mul_le_mul_of_nonneg_right (by simpa using hq) hcoef)
 have hh':Heavy B₀ G S j₀ s v₀ l c m:=
  ⟨hp,hdim,fun z hz'=>hz z (hs' hz'),he.pos,he.horizontal,he.vertical,hc,
   hcur.sub hs',cut _ hprice⟩
 have reg (z) (hz':z∈S):(scalarMotion d R).Regular d (j₀ z):=
  (hjet.aligned z (hs' hz')).full_regular
   (by rw[←aeval_eq_eval];exact hz z (hs' hz') _ hR) (hns z hz')
 have ht:=hLaw.ordinary.trans hb
 obtain⟨F,inst,φ,δ,hφ,hsite⟩:=hh'.site19 he hs hv hm hR hsep hr hb (by clear * - hw ha; omega) reg
  hH hHp (ht.trans Dp) hV hVd hVg
 exact⟨F,inst,φ,δ,R,a,hφ,hsite,hr,ha,hR,hsep,
  neo4 (hder.polyBox hd hBox) hN (hr.ordinary.trans hb),
  fun _ hu=>nr75 hu hHp hH (ht.trans Dp)
   (hLaw.index.mono (by omega)) (neo4 hBox hN ht) hV hVg hVd hVw hVk,
  S,hs',hh',reg,hns,cut _ hcost⟩
end Aster71
end
end
