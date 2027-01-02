import ProximityPrize.SubmissionLower.PairTree19
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 3600000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.bo9.fSe
open aap adI Biv Biv.dFC aeP

open Finset aiH
variable {a b c d e f g i j k x y l n m p q r s t u v w z δ : ℕ}
local infixl:65 " +ₚ " => Nat.add
local infixl:65 " -ₚ " => Nat.sub
local infixl:70 " *ₚ " => Nat.mul
local infixl:70 " /ₚ " => Nat.div
local infixl:70 " %ₚ " => Nat.mod
def lift0Q20 (q r : ℕ) : ℕ :=
  let a := (q +ₚ 4) *ₚ (q +ₚ 5) *ₚ (q +ₚ 6) /ₚ 6
  let b := (q +ₚ 3) *ₚ (q +ₚ 4) *ₚ (q +ₚ 5) /ₚ 6
  let c := (q +ₚ 2) *ₚ (q +ₚ 3) *ₚ (q +ₚ 4) /ₚ 6
  match r with
  | 0 => a *ₚ 1 +ₚ (b *ₚ 19 +ₚ c *ₚ 16)
  | 1 => a *ₚ 2 +ₚ (b *ₚ 23 +ₚ c *ₚ 11)
  | 2 => a *ₚ 4 +ₚ (b *ₚ 25 +ₚ c *ₚ 7)
  | 3 => a *ₚ 7 +ₚ (b *ₚ 25 +ₚ c *ₚ 4)
  | 4 => a *ₚ 11 +ₚ (b *ₚ 23 +ₚ c *ₚ 2)
  | _ => a *ₚ 16 +ₚ (b *ₚ 19 +ₚ c *ₚ 1)

def lift1Q20 (q r : ℕ) : ℕ :=
  let a := (q +ₚ 5) *ₚ (q +ₚ 6) *ₚ (q +ₚ 7) *ₚ (q +ₚ 8) /ₚ 24
  let b := (q +ₚ 4) *ₚ (q +ₚ 5) *ₚ (q +ₚ 6) *ₚ (q +ₚ 7) /ₚ 24
  let c := (q +ₚ 3) *ₚ (q +ₚ 4) *ₚ (q +ₚ 5) *ₚ (q +ₚ 6) /ₚ 24
  let d := (q +ₚ 2) *ₚ (q +ₚ 3) *ₚ (q +ₚ 4) *ₚ (q +ₚ 5) /ₚ 24
  match r with
  | 0 => a *ₚ 0 +ₚ (b *ₚ 65 +ₚ (c *ₚ 245 +ₚ d *ₚ 86))
  | 1 => a *ₚ 1 +ₚ (b *ₚ 97 +ₚ (c *ₚ 244 +ₚ d *ₚ 54))
  | 2 => a *ₚ 4 +ₚ (b *ₚ 134 +ₚ (c *ₚ 227 +ₚ d *ₚ 31))
  | 3 => a *ₚ 10 +ₚ (b *ₚ 173 +ₚ (c *ₚ 197 +ₚ d *ₚ 16))
  | 4 => a *ₚ 21 +ₚ (b *ₚ 208 +ₚ (c *ₚ 160 +ₚ d *ₚ 7))
  | _ => a *ₚ 38 +ₚ (b *ₚ 236 +ₚ (c *ₚ 119 +ₚ d *ₚ 3))

def fast0Q20 (j : ℕ) := if 18 ≤ j then lift0Q20 (j /ₚ 6 -ₚ 3) (j %ₚ 6) else asS 0 j
def fast1Q20 (j : ℕ) := if 24 ≤ j then lift1Q20 (j /ₚ 6 -ₚ 4) (j %ₚ 6) else asS 1 j

def volumeQ20 (a w j : ℕ) :=
  atom j fun j =>
  let d := w -ₚ j
  let r := fast0Q20 j
  let t := fast1Q20 j
  let R := fast0Q20 (j -ₚ 1)
  let T := fast1Q20 (j -ₚ 1)
  let m := (a -ₚ d +ₚ 1) *ₚ r -ₚ t
  (2 *ₚ m  +ₚ  d *ₚ ((a +ₚ 1) *ₚ r -ₚ t  +ₚ  ((a -ₚ d +ₚ 1 +ₚ 1) *ₚ r -ₚ t))
     -ₚ d *ₚ ((a -ₚ 1 +ₚ 1) *ₚ R -ₚ T  +ₚ  ((a -ₚ d +ₚ 1) *ₚ R -ₚ T))) /ₚ 2


private theorem volumeQ20_eq (a w j : ℕ) : volumeQ20 a w j = volume a w j := by rfl
private def restQ20 (a w b u q k : ℕ) :=
  atom (aiH.stop w u q k) fun r =>
  if q<r then (volumeQ20 a w r -ₚ volumeQ20 (a -ₚ b) (w -ₚ u) (r -ₚ q)) else 0
private def creditQ20 (a w b u z q : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | p::ps =>
    let gap := aiH.first z ps -ₚ p.2
    (if gap=0 then 0 else restQ20 a w b u q p.1 *ₚ gap) +ₚ creditQ20 a w b u z q ps
private theorem creditQ20_eq (a w b u z q : ℕ) (ps : List (ℕ × ℕ)) :
    creditQ20 a w b u z q ps = amv a w b u z q ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [creditQ20,amv,ih]
    let r := aiH.stop w u q p.1
    change (if aiH.first z ps - p.2 = 0 then 0 else
        (if q<r then volumeQ20 a w r - volumeQ20 (a-b) (w-u) (r-q) else 0) *
        (aiH.first z ps - p.2)) + _ = _
    simp only [volumeQ20_eq]
    by_cases h : aiH.first z ps - p.2 = 0
    · simp [h]
    · by_cases ht : q < r <;> simp [h,ht,show aiH.stop w u q p.1 = r from rfl]
def readyQ20 (o : aiH) (row : ai8) (b u a w l e p : ℕ) : Bool :=
  decide (0<e ∧ 0<a ∧ w≤a ∧ u≤w ∧ w-u≤a-b ∧ b*a<2130706433 ∧
    l<4000000 ∧ 0<row.mult) &&
  (valid o.z o.levels &&
    aaq.check (fun q => decide ((Biv.aiJ a w-Biv.aiJ (a-b) (w-u))*o.z ≤
      o.cap + creditQ20 a w b u o.z (q+3) o.levels)) (min u row.q-2)) &&
  ai8.bnZ row b u a w l e p (row.q*w/(6*row.mult)) o.z &&
  o.levels.all (fun t =>
    let k := t.1/row.mult
    decide (t.1+1 ≤ row.mult*(k+1)) && ai8.bnZ row b u a w l e p k t.2)


private theorem readyQ20_eq : readyQ20 = ready := by
  funext o row b u a w l e p
  simp only [readyQ20,ready,creditQ20_eq]
def tradeQ20 (s : Shelf) (b u c v : ℕ) (row alt : ai8) (p q : ℕ) (r t : aiH) :=
  decide (r.cap+t.cap=s.cap) && readyQ20 r row b u s.a s.w s.l s.first p &&
    readyQ20 t alt c v s.a s.w s.l s.first q

theorem certifyQ20 {b u c v p q : ℕ} {row alt : ai8} {s : Shelf} (r t : aiH)
    (h : tradeQ20 s b u c v row alt p q r t = true) : Can b u c v row alt p q s := by
  unfold tradeQ20 at h
  rw [readyQ20_eq] at h
  exact ⟨r,t,h⟩

def offerQ20 (b u : ℕ) (r : Bid) (s : Shelf) : aiH :=
  let d := aS6 (gbX b u r s) u s.w s.count 1 0 (s.count-1)
  let m := (aiJ s.a s.w-aiJ (s.a-b) (s.w-u))*d.1
  ⟨m-creditQ20 s.a s.w b u d.1 u d.2,d.1,d.2⟩

def requestQ20 (b u c v : ℕ) (r t : Bid) (s : Shelf) :=
  let z := offerQ20 b u r s
  let y := offerQ20 c v t s
  tradeQ20 s b u c v r.row t.row r.a4T t.a4T z {y with cap := s.cap-z.cap}

theorem requestQ20.sound {r t : Bid} {s : Shelf} (h : requestQ20 b u c v r t s = true) :
    Can b u c v r.row t.row r.a4T t.a4T s :=
  by
  unfold requestQ20 tradeQ20 at h
  rw [readyQ20_eq] at h
  exact ⟨offerQ20 b u r s,{offerQ20 c v t s with cap := s.cap-(offerQ20 b u r s).cap},h⟩

def checkQ20 (ss : List Shelf) (b u n c v m : ℕ) :=
  let r := bid b u c v n
  let t := bid c v b u m
  fSB b u n c v r && fSB c v m b u t && ss.all (requestQ20 b u c v r t)

theorem checkQ20.sound {ss : List Shelf} (hc : checkQ20 ss b u n c v m = true)
    (hg : finish (b+c) (u+v) (131962*(b+c)) ss = true) :
    dGR b u n c v m := by
  simp only [checkQ20,Bool.and_eq_true,List.all_eq_true] at hc
  obtain ⟨h₁,ht₁⟩ := fSB.sound hc.1.1
  obtain ⟨h₂,ht₂⟩ := fSB.sound hc.1.2
  refine ⟨_,_,h₁,h₂,?_⟩
  intro f j hf hfg hw hj
  exact fSA ht₁ ht₂ ss (fun s hs => requestQ20.sound (hc.2 s hs)) hg hf hfg
    ((Nat.mul_le_mul_right _ (show 131962 ≤ 131071+f by omega)).trans hw) hw (by omega)
def filledQ20 (ts : List Choice) (x y b u r : ℕ) :=
  match fSi r b with
  | none => true
  | some (n,m) =>
    ts.any fun t => active t b u && checkQ20 t.path b u n (x-b) (y-u) m

def inspectQ20 (ts : List Choice) (x y u : ℕ) :=
  if 3 ≤ u ∧ u ≤ y-u ∧ y-u ≤ 15 then
    let v := y-u
    let r := fSj (1024*u+64*v+x)
    aaq.check (fun i => filledQ20 ts x y (r%32+i) u r) ((r >>> 5)%32)
  else true

def chargeQ20 (x y : ℕ) (ts : List Choice) :=
  ts.all (fun t => finish x y (131962*x) t.path) && aaq.check (inspectQ20 ts x y) 11

private theorem slotQ20 {b r n m : ℕ} (h : fSi r b = some (n,m)) :
    r%32 ≤ b ∧ b < r%32+((r >>> 5)%32) := by
  unfold fSi at h
  dsimp only at h
  split at h
  · assumption
  · contradiction

theorem completeQ20 {x y : ℕ} (ts : List Choice) (h : chargeQ20 x y ts = true) : Complete x y := by
  constructor
  intro b u c v n m hb hu hlookup
  subst x y
  unfold dGS at hlookup
  split at hlookup
  case isFalse => contradiction
  case isTrue h₀ =>
    obtain ⟨hshape,hrows⟩ := Bool.and_eq_true_iff.mp h
    have hi := aaq.checked hrows (show u < 11 by omega)
    unfold inspectQ20 at hi
    rw [Nat.add_sub_cancel_left,if_pos (by omega)] at hi
    let r := fSj (1024*u+64*v+(b+c))
    change fSi r b = some (n,m) at hlookup
    obtain ⟨h₁,h₂⟩ := slotQ20 hlookup
    have hz := aaq.checked hi (show b-r%32 < (r >>> 5)%32 by omega)
    change filledQ20 ts (b+c) (u+v) (r%32+(b-r%32)) u r = true at hz
    rw [Nat.add_sub_of_le h₁,filledQ20,hlookup] at hz
    simp only [Nat.add_sub_cancel_left,List.any_eq_true,Bool.and_eq_true] at hz
    obtain ⟨t,ht,_,hq⟩ := hz
    exact checkQ20.sound hq ((List.all_eq_true.mp hshape) t ht)

/- These two tests are the checks of PairFrame19, with the proven
   four-column evaluation of TicketCost18 used at each contact. -/
private def tRI (b u a w m e δ : ℕ) :=
  let n := max m (a-b+2*(w-u))
  decide (b≤a ∧ u≤w ∧ w≤a ∧ w-u≤a-b) &&
  decide (dF1 (a-b) (w-u) n ≤ n*aiJ (a-b) (w-u)-aFQ (a-b) (w-u)) &&
  aaq.check (fun j => decide (dF1 a w (m-e*j) ≤
      δ + dF1 (a-b) (w-u) (m-(e+1)*j))) (b+u+1)

private def block20 (b u a w l c i : ℕ) (z : Block) : Bool :=
  let m := z.depth
  let e := z.scale
  let j := z.top
  let δ := z.charge
  decide ((i=131962*b ∨ 132167*b≤ i) ∧ 132167*b≤j ∧
    e*(j+178276-131071-891)+j+131071*(a-b)≤m*178276) &&
    corner b u a w l m e δ c i 891 &&
    corner b u a w l m e δ c (max i (132167*b)) 1096 &&
    corner b u a w l m e δ c j 891 &&
    corner b u a w l m e δ c j 1096 &&
    tRI b u a w m e δ

private theorem block20_eq : block20 = Block.dZq := by
  funext b u a w l c i z
  simp only [block20,Block.dZq,tRI,aTF,hot,dF2]

private def gates20 (s : Shelf) (x y : ℕ) : ℕ → List Block → Bool
  | i,[] => decide (s.nTp < i)
  | i,d::ds => (decide (s.first ≤ d.scale) &&
      block20 x y s.a s.w s.l s.cap i d) && gates20 s x y (d.top+1) ds

private theorem gates20_eq : gates20 = nTo := by
  funext s x y i ds
  induction ds generalizing i with
  | nil => rfl
  | cons d ds ih => simp only [gates20,nTo,block20_eq,ih]

/- The last six bits of each block carry an index of a tight contact.
   The computed charge is still checked at every index in the interval. -/
private def steps20 (b u w : ℕ) : ℕ → ℕ → List Block
  | 0,_ => []
  | n+1,z =>
    atom (z%64) fun k =>
    atom ((z >>> 6)%32768) fun e =>
    atom ((z >>> 21)%16777216) fun j =>
    atom ((e*(j+46314)+j+131071*(1920000-b)+178275)/178276) fun m =>
    atom (dF1 1920000 w (m-e*k)-dF1 (1920000-b) (w-u) (m-(e+1)*k)) fun δ =>
    ⟨m,e,j,δ⟩ :: atom (z >>> 45) (steps20 b u w n)

def shelf20 (x y z : ℕ) : Shelf :=
  atom (z%1048576) fun w =>
  ⟨1920000,w,(z >>> 20)%4194304,(z >>> 42)%32768,(z >>> 57)%64,(z >>> 63)%(1 <<< 91),
    178276*(x+y),steps20 x y w ((z >>> 154)%128) (z >>> 161)⟩

def approve20 (x y : ℕ) (s : Shelf) : Bool :=
  ((decide (s.a ≤ s.l) && gates20 s x y (131962*x) s.steps) &&
    decide (178276*(x+y) < s.nTp+1)) &&
  aaq.check (inspectQ20 [⟨0,[s]⟩] x y) 11

theorem packed20 {x y : ℕ} (z : ℕ)
    (h : approve20 x y (shelf20 x y z) = true) : Complete x y := by
  apply completeQ20 [⟨0,[shelf20 x y z]⟩]
  simp only [approve20,gates20_eq] at h
  simpa [chargeQ20,finish] using h
end aaa.bo9.fSe
end
