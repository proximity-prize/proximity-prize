import ProximityPrize.SubmissionLower.Bend7114

set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 180000

section
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
namespace Iris71.Geo.Radial.Quintic
structure Page where
  D : ℕ
  W : ℕ
  B : ℕ
  lo : ℕ
  hi : ℕ
  M : ℕ
  top : ℕ
  τ : ℕ
  c : ℕ
  cut : ℕ
  step : ℕ
  di : ℕ
  dj : ℕ
  stop : ℕ

namespace Page
def reject : ℕ := 1000000000000000000000000000000000000000000
def divUp (x y : ℕ) := (x+y-1)/y
def stampTest (a : Page) (D T m l : ℕ) : Bool :=
  let q := divUp ((9961+quoteHeight71 a.top)*1000*D*(1024^2-l^2)*10000) (129*2130706433*m*1024^2)
  let y := 10000-q
  let K := max 8900 (divUp (10000*(4000*10000+4001*y)) (y^2))
  let target := a.M*m*m*1000*1024^2
  let cross := D*T*(1024-l)
  let edge := (T+1)*m*1000*1024^2
  decide (D < 2130706433) && decide (l ≤ 1024) && decide (q < 10000) &&
    ((decide (cross*(K*1024+2000*l)+edge < target) ||
      decide (cross*(K*1024+1127*l)+3*edge < target)) ||
     decide (q ≤ 680 ∧ 0 < l ∧ cross*(8900*1024^2+1000*l^2)+3*edge*1024 <
       target*1024+cross*(5200*l*1024)))

def slot (a : Page) (i j m δ l : ℕ) : ℕ :=
  let x := a.D-5*i-j
  let y := a.W-i-2*j
  let g := min (y+(δ-j)) (x+2*δ)
  let D := x+4*g
  let T := a.B+a.hi*(g-i)-a.lo*(i-g)
  if stampTest a D T (a.cut+m+1) l then
    if l = 0 then 0 else D*T*l*l+(T+1)*1024^2
  else reject

/-- The next 11-bit angle is explicit or predicted from the previous two.
Correctness uses the checked angle at each slot independently. -/
def advance (z prior : ℕ) : ℕ :=
  let w := z/2048
  if w = 1 then 1 else
    let u := w%8
    if u = 7 then w/8 else
      (w/8)*2048 + (if u = 6 then 0 else 2*(z%2048)+1-prior-u)

def scan (a : Page) (i j : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0,_,_,_ => reject
  | n+1,m,z,prior =>
    let cap := min (a.D-5*i) ((a.W-i)/2)-j
    if z = 1 then slot a i j m cap 0
    else
      let δ := min cap ((a.τ*(m+a.step)-1)/a.c)
      a.step*slot a i j m δ (z%2048) + scan a i j n (m+a.step) (advance z prior) (z%2048)

def row (a : Page) (i : ℕ) : ℕ → List ℕ → ℕ
  | j,[] => if min (a.D-5*i) ((a.W-i)/2) < j then 0 else reject
  | j,z::zs =>
    let nx := min a.di (a.stop-i)
    let ny := min a.dj (min (a.D-5*i) ((a.W-i)/2)+1-j)
    a.scan i j 144 0 z 0*nx*ny+a.row i (j+a.dj) zs
def rows (a : Page) : ℕ → List (List ℕ) → ℕ
  | _,[] => 0
  | i,z::zs => a.row i 0 z + a.rows (i+a.di) zs

/-- A finite sequence of disjoint row checks. The geometric interpretation
is proved once in the pricing argument. -/
inductive Stamped (a : Page) : ℕ → ℕ → ℕ → Prop where
  | gather {i j v : ℕ} (w : List (List ℕ))
      (ht : a.rows i w ≤ v ∧ v < reject ∧ 0 < a.step ∧ i ≤ j ∧ j ≤ a.stop ∧ j ≤ i+a.di*w.length) :
      Stamped a i j v
  | append {i j k u v : ℕ} (l : Stamped a i j u) (r : Stamped a j k v) : Stamped a i k (u+v)
end Page
end Iris71.Geo.Radial.Quintic
end

section
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
namespace Iris71.Geo.Radial.Sextic
structure Page where
  D : ℕ
  W : ℕ
  B : ℕ
  lo : ℕ
  hi : ℕ
  M : ℕ
  top : ℕ
  τ : ℕ
  c : ℕ
  cut : ℕ
  step : ℕ
  di : ℕ
  dj : ℕ
  stop : ℕ

namespace Page
def reject : ℕ := 1000000000000000000000000000000000000000000
def divUp (x y : ℕ) := (x+y-1)/y
def stampTest (a : Page) (D T m l : ℕ) : Bool :=
  let q := divUp ((9961+quoteHeight71 a.top)*1000*D*(1024^2-l^2)*10000) (129*2130706433*m*1024^2)
  let y := 10000-q
  let K := max 8900 (divUp (10000*(4000*10000+4001*y)) (y^2))
  let target := a.M*m*m*1000*1024^2
  let cross := D*T*(1024-l)
  let edge := (T+1)*m*1000*1024^2
  decide (D < 2130706433) && decide (l ≤ 1024) && decide (q < 10000) &&
    ((decide (cross*(K*1024+2000*l)+edge < target) ||
      decide (cross*(K*1024+1127*l)+3*edge < target)) ||
     decide (q ≤ 680 ∧ 0 < l ∧ cross*(8900*1024^2+1000*l^2)+3*edge*1024 <
       target*1024+cross*(5200*l*1024)))

def slot (a : Page) (i j m δ l : ℕ) : ℕ :=
  let x := a.D-6*i-j
  let y := a.W-i-2*j
  let g := min (y+(δ-j)) (x+2*δ)
  let D := x+5*g
  let T := a.B+a.hi*(g-i)-a.lo*(i-g)
  if stampTest a D T (a.cut+m+1) l then
    if l = 0 then 0 else D*T*l*l+(T+1)*1024^2
  else reject

/-- The next 11-bit angle is explicit or predicted from the previous two.
Correctness uses the checked angle at each slot independently. -/
def advance (z prior : ℕ) : ℕ :=
  let w := z/2048
  if w = 1 then 1 else
    let u := w%8
    if u = 7 then w/8 else
      (w/8)*2048 + (if u = 6 then 0 else 2*(z%2048)+1-prior-u)

def scan (a : Page) (i j : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0,_,_,_ => reject
  | n+1,m,z,prior =>
    let cap := min (a.D-6*i) ((a.W-i)/2)-j
    if z = 1 then slot a i j m cap 0
    else
      let δ := min cap ((a.τ*(m+a.step)-1)/a.c)
      a.step*slot a i j m δ (z%2048) + scan a i j n (m+a.step) (advance z prior) (z%2048)

def row (a : Page) (i : ℕ) : ℕ → List ℕ → ℕ
  | j,[] => if min (a.D-6*i) ((a.W-i)/2) < j then 0 else reject
  | j,z::zs =>
    let nx := min a.di (a.stop-i)
    let ny := min a.dj (min (a.D-6*i) ((a.W-i)/2)+1-j)
    a.scan i j 144 0 z 0*nx*ny+a.row i (j+a.dj) zs
def rows (a : Page) : ℕ → List (List ℕ) → ℕ
  | _,[] => 0
  | i,z::zs => a.row i 0 z + a.rows (i+a.di) zs

/-- A finite sequence of disjoint row checks. The geometric interpretation
is proved once in the pricing argument. -/
inductive Stamped (a : Page) : ℕ → ℕ → ℕ → Prop where
  | gather {i j v : ℕ} (w : List (List ℕ))
      (ht : a.rows i w ≤ v ∧ v < reject ∧ 0 < a.step ∧ i ≤ j ∧ j ≤ a.stop ∧ j ≤ i+a.di*w.length) :
      Stamped a i j v
  | append {i j k u v : ℕ} (l : Stamped a i j u) (r : Stamped a j k v) : Stamped a i k (u+v)
end Page
end Iris71.Geo.Radial.Sextic
end
