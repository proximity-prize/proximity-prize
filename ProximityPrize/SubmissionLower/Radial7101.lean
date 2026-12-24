import ProximityPrize.Benchmark.TargetLower

/- Standalone arithmetic of High028 and the radial tests of Extra001, adapted
   from the 71.00 certificates. These are numeric tests, not geometric hypotheses. -/
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 18000
namespace Radial7101
def p7000 : ℕ := 2130706433
def unit : ℕ := 100000000
def sumN (n : ℕ) (f : ℕ → ℕ) : ℕ :=
  Nat.rec 0 (fun i a => a + f i) n
def allN (n : ℕ) (f : ℕ → Bool) : Bool :=
  Nat.rec true (fun i a => a && f i) n
def entry (bits packet i : ℕ) : ℕ :=
  (packet >>> (i * bits)) % (1 <<< bits)
theorem allN_eq {n : ℕ} {f : ℕ → Bool} :
    allN n f = true ↔ ∀ i < n, f i = true := by
  induction n with
  | zero => simp [allN]
  | succ n ih =>
    change (allN n f && f n) = true ↔ _
    rw [Bool.and_eq_true,ih]
    constructor
    · rintro ⟨h,h'⟩ i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt|rfl
      · exact h _ hlt
      · exact h'
    · intro h
      exact ⟨fun i hi => h _ (Nat.lt_succ_of_lt hi), h _ (Nat.lt_succ_self _)⟩
def badDegree (x y : ℕ) := y*(3*x-1)+(x-y)*(3*y)
def badHeight (y a b : ℕ) := 6*y*(a+p7000*b)
def tinyFee : ℕ → ℕ → ℕ
  | 2,2 => 19
  | 3,2 => 57
  | 3,3 => 40
  | 4,3 => 168
  | 4,4 => 172
  | 5,3 => 6515
  | 5,4 => 3275
  | _,_ => 0
structure Ticket where
  x : ℕ
  y : ℕ
  al : ℕ
  ah : ℕ
  bl : ℕ
  bh : ℕ
  rate : ℕ
structure Book where
  size : ℕ
  row : ℕ → Ticket
structure Tray where
  x : ℕ
  y : ℕ
  a : ℕ
  b : ℕ
  A : ℕ
  B : ℕ
structure Cue where
  A : ℕ
  B : ℕ
  μ : ℕ
  α : ℕ
  β : ℕ
  c : ℕ
  t : ℕ
  step : ℕ
  num : ℕ
def scale12 : ℕ := 1000000000000
def capL (hi : ℕ) := (36295+hi)*1000*scale12/(129*p7000)+1
def capE (lo : ℕ) := (47391+lo)*scale12/(3*lo)+1
def Cue.box (u : Cue) (r : Ticket) (a b : ℕ) : Tray := ⟨r.x,r.y,a,b,u.A,u.B⟩
def Cue.basic (u : Cue) (r : Ticket) (lo hi : ℕ) : Bool :=
  decide (880 ≤ lo ∧ hi ≤ 5310 ∧ 0 < r.y ∧ r.y ≤ r.x ∧ 0 < r.al ∧ 0 < r.bl ∧
    0 < u.A ∧ 0 < u.B ∧ 0 < u.β ∧ 6*r.y*r.ah < p7000 ∧
    r.ah * (r.y*u.A+3608+(2*r.y-1)*1804) < p7000 ∧ r.bh*u.B < p7000)
def Cue.cubic (u : Cue) (hi : ℕ) : Bool :=
  let lead := u.μ*u.β-scale12
  decide (scale12 ≤ u.μ*u.β ∧
    u.c*p7000*scale12+9*p7000*scale12^2+u.β*scale12 ≤
      2*lead*u.t*p7000+u.μ*(capL hi)*u.β*p7000+u.α*scale12*p7000 ∧
    lead*u.t^2+4*(capL hi)*scale12^2 ≤ 9*u.α*scale12^2+2*u.c*u.t*scale12 ∧
    u.c*u.t^2 ≤ 4*(capL hi)*u.α*scale12)
def Cue.fees (u : Cue) (r : Ticket) (hi : ℕ) : Bool :=
  let d := badDegree r.x r.y
  let k := badHeight r.y r.ah r.bh
  let v := scale12-(capL hi)*d
  decide ((capL hi)*d < scale12 ∧
    ((4*scale12^2+5*scale12*v)*d+v^2)*k + (d+u.μ*p7000*r.bh)*v^2
      ≤ r.rate*10000000*v^2)
def Cue.pre (u : Cue) (r : Ticket) (lo hi : ℕ) : Bool :=
  u.basic r lo hi && u.cubic hi && u.fees r hi
def three (d : ℕ) := d*(d+1)*(d+2)
def jets6 (d w : ℕ) :=
  if 2*d ≤ w then three d
  else 3*((w+1)/2)*((w+2)/2)*(2*d+1-w)+three (w-d-1)
def rawMass (x y A B i j : ℕ) :=
  jets6 (11001-x*i-j) (3609-y*i-2*j) * (A-i)*(B-i)
def squareSum (n : ℕ) := n*(n-1)*(2*n-1)
def column (A B j : ℕ) := A*B*9197*squareSum (1805-j)
def denRoof := 2*scale12^2
structure Pitch where
  c : ℕ
  u : ℕ
  v : ℕ
  t : ℕ
  z : ℕ
  y : ℕ
def Cue.pitch (u : Cue) (r : Ticket) (lo hi : ℕ) : Pitch :=
  let x := r.x
  let y := r.y
  let e := capE lo
  let d := 2*x*y-y^2
  let α := capL hi + u.α
  let z := e*(α*(d-x)+u.β*(2*y-1))
  let c := 2*e*(α*(y*11000+(x-y)*3608)+u.β*(y*u.B+3609))+3608*z
  let b := 2*e*(α*d+2*u.β*y)+z*y
  let v₀ := denRoof-2*e*(α*(2*x-y)+2*u.β)
  let v := v₀-4*z
  ⟨c,b,v,v₀-v,z,y⟩
def Pitch.stop (d : Pitch) (i : ℕ) := d.z*(3608-d.y*i)/d.t
def Pitch.good (d : Pitch) (q : Tray) (p k : ℕ) : Bool :=
  let n := p*k
  decide (0 < d.t ∧ 3 ≤ p ∧ p%2=1 ∧ d.u*n ≤ d.c+denRoof*n ∧
    (11001 ≤ q.x*n ∨ 3609 ≤ q.y*n ∨ q.A ≤ n ∨ q.B ≤ n))
def ink (q : Tray) : ℕ → ℕ → ℕ := rawMass q.x q.y q.A q.B
def flatUnits (q : Tray) (p l : ℕ) (up : Bool) : ℕ :=
  if up then 2*((p-1)*ink q l 0+(p+1)*ink q (l+p) 0)
  else 4*p*ink q (l+(p+1)/2) 0
def diagUnits (q : Tray) (p l a b : ℕ) : ℕ :=
  (p-2)*ink q l a+(p+2)*ink q (l+p) b+p*(ink q l b+ink q (l+p) a)
def Pitch.flat (d : Pitch) (q : Tray) (p k : ℕ) :=
  sumN k fun i => flatUnits q p (p*i) (decide (d.u ≤ denRoof))
def Pitch.diag (d : Pitch) (q : Tray) (p k : ℕ) :=
  sumN k fun i =>
    let l := p*i
    let j := d.stop (l+p)
    diagUnits q p l (if j = 0 then 0 else d.stop l-1) (j-1)
def wall (q : Tray) := 6*q.A*q.B*29964055925
def Pitch.units (d : Pitch) (q : Tray) (p k : ℕ) :=
  4*d.c*wall q + denRoof*d.flat q p k +
  4*d.v*column q.A q.B 0 + 4*d.t*column q.A q.B (d.stop 0) +
  d.z*d.y*d.diag q p k - d.u*d.flat q p k
def costCheck (lo A B cap wall : ℕ) : Bool :=
  let w := 4*denRoof*11000*wall
  decide (3*100000000*lo*A*B*cap + w*(10230842300*A*B + 12961862*11000*lo*(A+B))
    < w*(57931629*lo*A*B))
def Cue.test (u : Cue) (r : Ticket) (lo hi : ℕ) : Bool :=
  let q := u.box r r.al r.bl
  let d := u.pitch r lo hi
  u.pre r lo hi && d.good q u.step u.num &&
    costCheck lo (r.al*u.A) (r.bl*u.B) (d.units q u.step u.num) (wall q)
def easyCheck (r : Ticket) : Bool :=
  decide (187*unit ≤ r.rate) ||
  decide (r.x = 4 ∧ r.y = 1 ∧ r.bh ≤ 30 ∧
    300000*(2130706433*r.bh+30100) ≤ r.rate*10000000) ||
  decide (3 ≤ r.y ∧ 0 < tinyFee r.x r.y ∧
    400000*(2130706433*r.bh+30100) ≤ r.rate*10000000)
def checkBook (v : Book) (w : ℕ → Cue) (lo hi i : ℕ) : Bool :=
  let r := v.row i
  easyCheck r || (w i).test r lo hi

def mass (h : ℕ) : ℤ := 1486532328215021681619476 * h -293792916097921642985409814
def denominator : ℕ := 1568084912615860663752
theorem linear (h : ℕ) :
    mass h = (352001*24751:ℤ)*(8070*178460*29964055925 + 2*(h:ℤ)*190945325728300
      - (131071+h)*190945325728300 + 70299430668610 - 262144*69274128652796)
      - (352001+24751)*h*469951820753018912 := by unfold mass; ring

theorem rounded :
    1000000*(31545038849777564+9*8070*29964055925) ≤ 102308423*11000*29964055925 :=
  by decide +kernel
theorem level941 {h N : ℕ} (lo : 941 ≤ h) (hn : mass h ≤ N) :
    (13611000:ℕ)*denominator*(3*h*11003) ≤ 100000000*6*N := by
  unfold mass at hn
  unfold denominator
  omega
theorem level1155 {h N : ℕ} (lo : 1155 ≤ h) (hn : mass h ≤ N) :
    (14281000:ℕ)*denominator*(3*h*11003) ≤ 100000000*6*N := by
  unfold mass at hn
  unfold denominator
  omega
end Radial7101
