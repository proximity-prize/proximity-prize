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
  let q := divUp ((9950+quoteHeight71 a.top)*1000*D*(1024^2-l^2)*10000) (129*2130706433*m*1024^2)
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

-- Diagonal page audit (packT101 / evalD850) adapted from Meganpark's public 71.13 tree b4cd62dc0,
-- generalized to quoteHeight71 and extended with scanFlatPrefix for dynamic constant-g prefixes.
def letN (n : ℕ) (k : ℕ → ℕ) : ℕ :=
  match n with | 0 => k 0 | m + 1 => k (Nat.add m 1)

def minN (x y : ℕ) : ℕ :=
  match Nat.ble x y with | true => x | false => y

def short113 (cM DT T1 m l ll : ℕ) : Bool :=
  let cross := Nat.mul DT (Nat.sub 1024 l)
  let edge := Nat.mul T1 m
  let target := Nat.mul (Nat.mul cM m) m
  (Nat.blt 0 l && Nat.blt
    (Nat.add (Nat.mul cross (Nat.add 9332326400 (Nat.mul 1000 ll))) (Nat.mul 3072 edge))
    (Nat.add (Nat.mul 1024 target) (Nat.mul cross (Nat.mul 5324800 l)))) ||
  (Nat.blt (Nat.add (Nat.mul cross (Nat.add 9113600 (Nat.mul 2000 l))) edge) target ||
    Nat.blt (Nat.add (Nat.mul cross (Nat.add 9113600 (Nat.mul 1127 l))) (Nat.mul 3 edge)) target)

def slotConstDT (a : Page) (cM D T cTopD DT T1_1048 T1_sq m l : ℕ) : ℕ :=
  letN (Nat.mul l l) fun ll =>
    cond (cond (Nat.ble l 1024 && Nat.ble (Nat.mul cTopD (Nat.sub 1048576 ll)) (Nat.mul 1531130415536209920 m))
      (short113 cM DT T1_1048 m l ll) (a.stampTest D T m l))
      (cond (Nat.beq l 0) 0 (Nat.add (Nat.mul DT ll) T1_sq))
      reject

def slotFast (a : Page) (cTop cM B lo hi i j x y0 m δ l : ℕ) : ℕ :=
  letN (minN (Nat.add y0 (Nat.sub δ j)) (Nat.add x (Nat.mul 2 δ))) fun g =>
  letN (Nat.add x (Nat.mul 4 g)) fun D =>
  match Nat.blt D 2130706433 with
  | false => reject
  | true =>
    letN (Nat.sub (Nat.add B (Nat.mul hi (Nat.sub g i))) (Nat.mul lo (Nat.sub i g))) fun T =>
    letN (Nat.mul cTop D) fun cTopD =>
    letN (Nat.mul D T) fun DT =>
    letN (Nat.mul 1048576000 (Nat.add T 1)) fun T1_1048 =>
    letN (Nat.mul 1048576 (Nat.add T 1)) fun T1_sq =>
    slotConstDT a cM D T cTopD DT T1_1048 T1_sq m l

def scanD850 (a : Page) (i j rad : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0,_,_,_ => reject
  | n+1,m,z,prior =>
    if z = 1 then slot a i j m rad 0
    else
      let δ := min rad ((a.τ*(m+a.step)-1)/a.c)
      a.step*slot a i j m δ (z%2048) + scanD850 a i j rad n (m+a.step) (advance z prior) (z%2048)

def scanConst (a : Page) (cM step D T cTopD DT T1_1048 T1_sq : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _, acc => Nat.add (Nat.mul step acc) reject
  | n + 1, m1, l, rest, prior, acc =>
    match rest with
    | 0 =>
      match Nat.beq l 1 with
      | true =>
        letN (slotConstDT a cM D T cTopD DT T1_1048 T1_sq m1 0) fun s =>
        Nat.add (Nat.mul step acc) s
      | false =>
        letN (slotConstDT a cM D T cTopD DT T1_1048 T1_sq m1 l) fun s =>
        let nl := Nat.sub (Nat.add (Nat.mul 2 l) 1) prior
        match Nat.blt nl 2048 with
        | true => scanConst a cM step D T cTopD DT T1_1048 T1_sq n (Nat.add m1 step) nl 0 l (Nat.add acc s)
        | false => scanConst a cM step D T cTopD DT T1_1048 T1_sq n (Nat.add m1 step) (Nat.mod nl 2048) (Nat.div nl 2048) l (Nat.add acc s)
    | r' + 1 =>
      let rest := r' + 1
      letN (slotConstDT a cM D T cTopD DT T1_1048 T1_sq m1 l) fun s =>
      match Nat.beq rest 1 with
      | true =>
        scanConst a cM step D T cTopD DT T1_1048 T1_sq n (Nat.add m1 step) 1 0 l (Nat.add acc s)
      | false =>
        letN (Nat.mod rest 8) fun u =>
        letN (Nat.div rest 8) fun rest' =>
        match Nat.beq u 7 with
        | true =>
          letN (Nat.mod rest' 2048) fun nl =>
          letN (Nat.div rest' 2048) fun nr =>
          scanConst a cM step D T cTopD DT T1_1048 T1_sq n (Nat.add m1 step) nl nr l (Nat.add acc s)
        | false =>
          let nl := match Nat.beq u 6 with | true => 0 | false => Nat.sub (Nat.sub (Nat.add (Nat.mul 2 l) 1) prior) u
          match Nat.blt nl 2048 with
          | true => scanConst a cM step D T cTopD DT T1_1048 T1_sq n (Nat.add m1 step) nl rest' l (Nat.add acc s)
          | false => scanConst a cM step D T cTopD DT T1_1048 T1_sq n (Nat.add m1 step) (Nat.mod nl 2048) (Nat.add rest' (Nat.div nl 2048)) l (Nat.add acc s)

def scanLoop (a : Page) (cTop cM B lo hi c step i j x y0 cap capC tStep : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _, _, acc => Nat.add (Nat.mul step acc) reject
  | n + 1, m1, tm, l, rest, prior, acc =>
    match Nat.blt capC tm with
    | true =>
      letN (minN (Nat.add y0 (Nat.sub cap j)) (Nat.add x (Nat.mul 2 cap))) fun g =>
      letN (Nat.add x (Nat.mul 4 g)) fun D =>
      match Nat.blt D 2130706433 with
      | true =>
        letN (Nat.sub (Nat.add B (Nat.mul hi (Nat.sub g i))) (Nat.mul lo (Nat.sub i g))) fun T =>
        letN (Nat.mul cTop D) fun cTopD =>
        letN (Nat.mul D T) fun DT =>
        letN (Nat.mul 1048576000 (Nat.add T 1)) fun T1_1048 =>
        letN (Nat.mul 1048576 (Nat.add T 1)) fun T1_sq =>
        scanConst a cM step D T cTopD DT T1_1048 T1_sq (Nat.add n 1) m1 l rest prior acc
      | false =>
        Nat.add (Nat.mul step acc) (a.scanD850 i j cap (Nat.add n 1) (Nat.sub (Nat.sub m1 a.cut) 1) (Nat.add (Nat.mul 2048 rest) l) prior)
    | false =>
      match rest with
      | 0 =>
        match Nat.beq l 1 with
        | true =>
          letN (slotFast a cTop cM B lo hi i j x y0 m1 cap 0) fun s =>
          Nat.add (Nat.mul step acc) s
        | false =>
          letN (Nat.div (Nat.sub tm 1) c) fun δ =>
          letN (slotFast a cTop cM B lo hi i j x y0 m1 δ l) fun s =>
          let nl := Nat.sub (Nat.add (Nat.mul 2 l) 1) prior
          match Nat.blt nl 2048 with
          | true => scanLoop a cTop cM B lo hi c step i j x y0 cap capC tStep n (Nat.add m1 step) (Nat.add tm tStep) nl 0 l (Nat.add acc s)
          | false => scanLoop a cTop cM B lo hi c step i j x y0 cap capC tStep n (Nat.add m1 step) (Nat.add tm tStep) (Nat.mod nl 2048) (Nat.div nl 2048) l (Nat.add acc s)
      | r' + 1 =>
        let rest := r' + 1
        letN (Nat.div (Nat.sub tm 1) c) fun δ =>
        letN (slotFast a cTop cM B lo hi i j x y0 m1 δ l) fun s =>
        match Nat.beq rest 1 with
        | true =>
          scanLoop a cTop cM B lo hi c step i j x y0 cap capC tStep n (Nat.add m1 step) (Nat.add tm tStep) 1 0 l (Nat.add acc s)
        | false =>
          letN (Nat.mod rest 8) fun u =>
          letN (Nat.div rest 8) fun rest' =>
          match Nat.beq u 7 with
          | true =>
            letN (Nat.mod rest' 2048) fun nl =>
            letN (Nat.div rest' 2048) fun nr =>
            scanLoop a cTop cM B lo hi c step i j x y0 cap capC tStep n (Nat.add m1 step) (Nat.add tm tStep) nl nr l (Nat.add acc s)
          | false =>
            let nl := match Nat.beq u 6 with | true => 0 | false => Nat.sub (Nat.sub (Nat.add (Nat.mul 2 l) 1) prior) u
            match Nat.blt nl 2048 with
            | true => scanLoop a cTop cM B lo hi c step i j x y0 cap capC tStep n (Nat.add m1 step) (Nat.add tm tStep) nl rest' l (Nat.add acc s)
            | false => scanLoop a cTop cM B lo hi c step i j x y0 cap capC tStep n (Nat.add m1 step) (Nat.add tm tStep) (Nat.mod nl 2048) (Nat.add rest' (Nat.div nl 2048)) l (Nat.add acc s)

def scanFlat20 (a : Page) (last : ℕ → ℕ) (cM step D T cTopD DT T1_1048 T1_sq : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _, acc => Nat.add (Nat.mul step acc) reject
  | n + 1, m1, l, rest, prior, acc =>
    match rest with
    | 0 =>
      match Nat.beq l 1 with
      | true =>
        letN (last m1) fun s =>
        Nat.add (Nat.mul step acc) s
      | false =>
        letN (slotConstDT a cM D T cTopD DT T1_1048 T1_sq m1 l) fun s =>
        let nl := Nat.sub (Nat.add (Nat.mul 2 l) 1) prior
        match Nat.blt nl 2048 with
        | true => scanFlat20 a last cM step D T cTopD DT T1_1048 T1_sq n (Nat.add m1 step) nl 0 l (Nat.add acc s)
        | false => scanFlat20 a last cM step D T cTopD DT T1_1048 T1_sq n (Nat.add m1 step) (Nat.mod nl 2048) (Nat.div nl 2048) l (Nat.add acc s)
    | r' + 1 =>
      let rest := r' + 1
      letN (slotConstDT a cM D T cTopD DT T1_1048 T1_sq m1 l) fun s =>
      match Nat.beq rest 1 with
      | true =>
        scanFlat20 a last cM step D T cTopD DT T1_1048 T1_sq n (Nat.add m1 step) 1 0 l (Nat.add acc s)
      | false =>
        letN (Nat.mod rest 8) fun u =>
        letN (Nat.div rest 8) fun rest' =>
        match Nat.beq u 7 with
        | true =>
          letN (Nat.mod rest' 2048) fun nl =>
          letN (Nat.div rest' 2048) fun nr =>
          scanFlat20 a last cM step D T cTopD DT T1_1048 T1_sq n (Nat.add m1 step) nl nr l (Nat.add acc s)
        | false =>
          let nl := match Nat.beq u 6 with | true => 0 | false => Nat.sub (Nat.sub (Nat.add (Nat.mul 2 l) 1) prior) u
          match Nat.blt nl 2048 with
          | true => scanFlat20 a last cM step D T cTopD DT T1_1048 T1_sq n (Nat.add m1 step) nl rest' l (Nat.add acc s)
          | false => scanFlat20 a last cM step D T cTopD DT T1_1048 T1_sq n (Nat.add m1 step) (Nat.mod nl 2048) (Nat.add rest' (Nat.div nl 2048)) l (Nat.add acc s)

def scanFlatPrefix (a : Page) (cTop cM B lo hi c step i j x y cap capC tStep jC D T cTopD DT T1_1048 T1_sq : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _, _, acc => Nat.add (Nat.mul step acc) reject
  | n + 1, m1, tm, l, rest, prior, acc =>
    match Nat.ble tm jC with
    | false =>
      scanLoop a cTop cM B lo hi c step i j x y cap capC tStep (Nat.add n 1) m1 tm l rest prior acc
    | true =>
      match rest with
      | 0 =>
        match Nat.beq l 1 with
        | true =>
          letN (slotFast a cTop cM B lo hi i j x y m1 cap 0) fun s =>
          Nat.add (Nat.mul step acc) s
        | false =>
          letN (slotConstDT a cM D T cTopD DT T1_1048 T1_sq m1 l) fun s =>
          let nl := Nat.sub (Nat.add (Nat.mul 2 l) 1) prior
          match Nat.blt nl 2048 with
          | true => scanFlatPrefix a cTop cM B lo hi c step i j x y cap capC tStep jC D T cTopD DT T1_1048 T1_sq n (Nat.add m1 step) (Nat.add tm tStep) nl 0 l (Nat.add acc s)
          | false => scanFlatPrefix a cTop cM B lo hi c step i j x y cap capC tStep jC D T cTopD DT T1_1048 T1_sq n (Nat.add m1 step) (Nat.add tm tStep) (Nat.mod nl 2048) (Nat.div nl 2048) l (Nat.add acc s)
      | r' + 1 =>
        let rest := r' + 1
        letN (slotConstDT a cM D T cTopD DT T1_1048 T1_sq m1 l) fun s =>
        match Nat.beq rest 1 with
        | true =>
          scanFlatPrefix a cTop cM B lo hi c step i j x y cap capC tStep jC D T cTopD DT T1_1048 T1_sq n (Nat.add m1 step) (Nat.add tm tStep) 1 0 l (Nat.add acc s)
        | false =>
          letN (Nat.mod rest 8) fun u =>
          letN (Nat.div rest 8) fun rest' =>
          match Nat.beq u 7 with
          | true =>
            letN (Nat.mod rest' 2048) fun nl =>
            letN (Nat.div rest' 2048) fun nr =>
            scanFlatPrefix a cTop cM B lo hi c step i j x y cap capC tStep jC D T cTopD DT T1_1048 T1_sq n (Nat.add m1 step) (Nat.add tm tStep) nl nr l (Nat.add acc s)
          | false =>
            let nl := match Nat.beq u 6 with | true => 0 | false => Nat.sub (Nat.sub (Nat.add (Nat.mul 2 l) 1) prior) u
            match Nat.blt nl 2048 with
            | true => scanFlatPrefix a cTop cM B lo hi c step i j x y cap capC tStep jC D T cTopD DT T1_1048 T1_sq n (Nat.add m1 step) (Nat.add tm tStep) nl rest' l (Nat.add acc s)
            | false => scanFlatPrefix a cTop cM B lo hi c step i j x y cap capC tStep jC D T cTopD DT T1_1048 T1_sq n (Nat.add m1 step) (Nat.add tm tStep) (Nat.mod nl 2048) (Nat.add rest' (Nat.div nl 2048)) l (Nat.add acc s)

def scanStart20 (a : Page) (cTop cM tStep i j x y cap capC l r : ℕ) : ℕ :=
  match Nat.ble y x && Nat.blt (Nat.add x (Nat.mul 4 y)) 2130706433 with
  | false => scanLoop a cTop cM a.B a.lo a.hi a.c a.step i j x y cap capC tStep 144 (Nat.add a.cut 1) tStep l r 0 0
  | true =>
    letN (Nat.mul (Nat.add j 1) a.c) fun jC =>
    match Nat.ble cap j || Nat.ble (Nat.mul 144 tStep) jC with
    | true =>
      letN (Nat.add x (Nat.mul 4 y)) fun D =>
      letN (Nat.sub (Nat.add a.B (Nat.mul a.hi (Nat.sub y i))) (Nat.mul a.lo (Nat.sub i y))) fun T =>
      letN (Nat.mul cTop D) fun cTopD =>
      letN (Nat.mul D T) fun DT =>
      letN (Nat.mul 1048576000 (Nat.add T 1)) fun T1_1048 =>
      letN (Nat.mul 1048576 (Nat.add T 1)) fun T1_sq =>
      scanFlat20 a (fun mm => slotFast a cTop cM a.B a.lo a.hi i j x y mm cap 0)
        cM a.step D T cTopD DT T1_1048 T1_sq 144 (Nat.add a.cut 1) l r 0 0
    | false =>
      match Nat.ble tStep jC with
      | true =>
        letN (Nat.add x (Nat.mul 4 y)) fun D =>
        letN (Nat.sub (Nat.add a.B (Nat.mul a.hi (Nat.sub y i))) (Nat.mul a.lo (Nat.sub i y))) fun T =>
        letN (Nat.mul cTop D) fun cTopD =>
        letN (Nat.mul D T) fun DT =>
        letN (Nat.mul 1048576000 (Nat.add T 1)) fun T1_1048 =>
        letN (Nat.mul 1048576 (Nat.add T 1)) fun T1_sq =>
        scanFlatPrefix a cTop cM a.B a.lo a.hi a.c a.step i j x y cap capC tStep jC
          D T cTopD DT T1_1048 T1_sq 144 (Nat.add a.cut 1) tStep l r 0 0
      | false =>
        scanLoop a cTop cM a.B a.lo a.hi a.c a.step i j x y cap capC tStep 144 (Nat.add a.cut 1) tStep l r 0 0

def evalD850 (a : Page) (i j rad z : ℕ) : ℕ :=
  scanStart20 a ((9950 + quoteHeight71 a.top) * 78125) (a.M * 1048576000) (a.τ * a.step)
    i j (a.D - 5*i - j) (a.W - i - 2*j) rad (rad*a.c) (z%2048) (z/2048)

def surface850 (a : Page) (s v u : ℕ) : Page :=
  {a with D := a.D-s-4*v+5*v+u, W := a.W+v-2*s+v+2*u}

def radius850 (a : Page) (s v u : ℕ) : ℕ :=
  min (a.D-s-4*v) ((a.W-s-u)/2)

def pointD850 (a : Page) (s v u z : ℕ) : ℕ :=
  (a.surface850 s v u).evalD850 v u (a.radius850 s v u) z

def low850 (a : Page) (s : ℕ) : ℕ := max (s+1-a.stop) ((5*s+3-a.D)/4)
def high850 (a : Page) (s e : ℕ) : ℕ := min e (a.W+1-s)
def maxD850 (a : Page) : ℕ := (a.D+4*a.W)/9+1

def tri101 (n : ℕ) : ℕ := n*(n-1)/2
def clip101 (s e k : ℕ) : ℕ := tri101 (k-s) - tri101 (k-e)
def weight101 (s e l b : ℕ) : ℕ := (e-s)*(b-l)+clip101 s e l-clip101 s e b

def rowT101 (a : Page) (s e h : ℕ) : ℕ → List (ℕ × ℕ) → ℕ
  | l,[] => if h ≤ l then 0 else reject
  | l,(b,z)::xs =>
    if l ≤ b then weight101 s e l b * a.pointD850 s (s+1-b) l z + rowT101 a s e h b xs else reject

def packT101 (a : Page) (e ds : ℕ) : ℕ → List (List (ℕ × ℕ)) → ℕ
  | s,[] => if e ≤ s then 0 else reject
  | s,w::ws =>
    let t := min (s+ds) e
    a.rowT101 s t (a.high850 s t) (a.low850 s) w + packT101 a e ds t ws

/-- Diagonal strip audit certificates verified purely by kernel reduction on packT101. -/
inductive DiagStamped (a : Page) : ℕ → ℕ → ℕ → Prop where
  | packT101 {s e v : ℕ} (ds : ℕ) (xs : List (List (ℕ × ℕ)))
      (cert : 0 < a.step ∧ 0 < a.c ∧ s ≤ e ∧ 0 < ds ∧ v < reject ∧ a.packT101 e ds s xs ≤ v) :
      DiagStamped a s e v
  | append {i j k u v : ℕ} (l : DiagStamped a i j u) (r : DiagStamped a j k v) :
      DiagStamped a i k (u + v)

/-- A finite sequence of disjoint row checks, or a diagonal strip audit.
The geometric interpretation is proved once in the pricing argument. -/
inductive Stamped (a : Page) : ℕ → ℕ → ℕ → Prop where
  | gather {i j v : ℕ} (w : List (List ℕ))
      (ht : a.rows i w ≤ v ∧ v < reject ∧ 0 < a.step ∧ i ≤ j ∧ j ≤ a.stop ∧ j ≤ i+a.di*w.length) :
      Stamped a i j v
  | append {i j k u v : ℕ} (l : Stamped a i j u) (r : Stamped a j k v) : Stamped a i k (u+v)
  | diag {j u v : ℕ} (h : DiagStamped a 0 j u)
      (ok : a.stop ≤ min (a.D/5) a.W + 1 ∧ j = a.maxD850 ∧ u ≤ v) :
      Stamped a 0 a.stop v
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
  let q := divUp ((9950+quoteHeight71 a.top)*1000*D*(1024^2-l^2)*10000) (129*2130706433*m*1024^2)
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

-- Diagonal page audit (packT101 / evalD850) adapted from Meganpark's public 71.13 tree b4cd62dc0,
-- generalized to quoteHeight71 and extended with scanFlatPrefix for dynamic constant-g prefixes.
def letN (n : ℕ) (k : ℕ → ℕ) : ℕ :=
  match n with | 0 => k 0 | m + 1 => k (Nat.add m 1)

def minN (x y : ℕ) : ℕ :=
  match Nat.ble x y with | true => x | false => y

def short113 (cM DT T1 m l ll : ℕ) : Bool :=
  let cross := Nat.mul DT (Nat.sub 1024 l)
  let edge := Nat.mul T1 m
  let target := Nat.mul (Nat.mul cM m) m
  (Nat.blt 0 l && Nat.blt
    (Nat.add (Nat.mul cross (Nat.add 9332326400 (Nat.mul 1000 ll))) (Nat.mul 3072 edge))
    (Nat.add (Nat.mul 1024 target) (Nat.mul cross (Nat.mul 5324800 l)))) ||
  (Nat.blt (Nat.add (Nat.mul cross (Nat.add 9113600 (Nat.mul 2000 l))) edge) target ||
    Nat.blt (Nat.add (Nat.mul cross (Nat.add 9113600 (Nat.mul 1127 l))) (Nat.mul 3 edge)) target)

def slotConstDT (a : Page) (cM D T cTopD DT T1_1048 T1_sq m l : ℕ) : ℕ :=
  letN (Nat.mul l l) fun ll =>
    cond (cond (Nat.ble l 1024 && Nat.ble (Nat.mul cTopD (Nat.sub 1048576 ll)) (Nat.mul 1531130415536209920 m))
      (short113 cM DT T1_1048 m l ll) (a.stampTest D T m l))
      (cond (Nat.beq l 0) 0 (Nat.add (Nat.mul DT ll) T1_sq))
      reject

def slotFast (a : Page) (cTop cM B lo hi i j x y0 m δ l : ℕ) : ℕ :=
  letN (minN (Nat.add y0 (Nat.sub δ j)) (Nat.add x (Nat.mul 2 δ))) fun g =>
  letN (Nat.add x (Nat.mul 5 g)) fun D =>
  match Nat.blt D 2130706433 with
  | false => reject
  | true =>
    letN (Nat.sub (Nat.add B (Nat.mul hi (Nat.sub g i))) (Nat.mul lo (Nat.sub i g))) fun T =>
    letN (Nat.mul cTop D) fun cTopD =>
    letN (Nat.mul D T) fun DT =>
    letN (Nat.mul 1048576000 (Nat.add T 1)) fun T1_1048 =>
    letN (Nat.mul 1048576 (Nat.add T 1)) fun T1_sq =>
    slotConstDT a cM D T cTopD DT T1_1048 T1_sq m l

def scanD850 (a : Page) (i j rad : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0,_,_,_ => reject
  | n+1,m,z,prior =>
    if z = 1 then slot a i j m rad 0
    else
      let δ := min rad ((a.τ*(m+a.step)-1)/a.c)
      a.step*slot a i j m δ (z%2048) + scanD850 a i j rad n (m+a.step) (advance z prior) (z%2048)

def scanConst (a : Page) (cM step D T cTopD DT T1_1048 T1_sq : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _, acc => Nat.add (Nat.mul step acc) reject
  | n + 1, m1, l, rest, prior, acc =>
    match rest with
    | 0 =>
      match Nat.beq l 1 with
      | true =>
        letN (slotConstDT a cM D T cTopD DT T1_1048 T1_sq m1 0) fun s =>
        Nat.add (Nat.mul step acc) s
      | false =>
        letN (slotConstDT a cM D T cTopD DT T1_1048 T1_sq m1 l) fun s =>
        let nl := Nat.sub (Nat.add (Nat.mul 2 l) 1) prior
        match Nat.blt nl 2048 with
        | true => scanConst a cM step D T cTopD DT T1_1048 T1_sq n (Nat.add m1 step) nl 0 l (Nat.add acc s)
        | false => scanConst a cM step D T cTopD DT T1_1048 T1_sq n (Nat.add m1 step) (Nat.mod nl 2048) (Nat.div nl 2048) l (Nat.add acc s)
    | r' + 1 =>
      let rest := r' + 1
      letN (slotConstDT a cM D T cTopD DT T1_1048 T1_sq m1 l) fun s =>
      match Nat.beq rest 1 with
      | true =>
        scanConst a cM step D T cTopD DT T1_1048 T1_sq n (Nat.add m1 step) 1 0 l (Nat.add acc s)
      | false =>
        letN (Nat.mod rest 8) fun u =>
        letN (Nat.div rest 8) fun rest' =>
        match Nat.beq u 7 with
        | true =>
          letN (Nat.mod rest' 2048) fun nl =>
          letN (Nat.div rest' 2048) fun nr =>
          scanConst a cM step D T cTopD DT T1_1048 T1_sq n (Nat.add m1 step) nl nr l (Nat.add acc s)
        | false =>
          let nl := match Nat.beq u 6 with | true => 0 | false => Nat.sub (Nat.sub (Nat.add (Nat.mul 2 l) 1) prior) u
          match Nat.blt nl 2048 with
          | true => scanConst a cM step D T cTopD DT T1_1048 T1_sq n (Nat.add m1 step) nl rest' l (Nat.add acc s)
          | false => scanConst a cM step D T cTopD DT T1_1048 T1_sq n (Nat.add m1 step) (Nat.mod nl 2048) (Nat.add rest' (Nat.div nl 2048)) l (Nat.add acc s)

def scanLoop (a : Page) (cTop cM B lo hi c step i j x y0 cap capC tStep : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _, _, acc => Nat.add (Nat.mul step acc) reject
  | n + 1, m1, tm, l, rest, prior, acc =>
    match Nat.blt capC tm with
    | true =>
      letN (minN (Nat.add y0 (Nat.sub cap j)) (Nat.add x (Nat.mul 2 cap))) fun g =>
      letN (Nat.add x (Nat.mul 5 g)) fun D =>
      match Nat.blt D 2130706433 with
      | true =>
        letN (Nat.sub (Nat.add B (Nat.mul hi (Nat.sub g i))) (Nat.mul lo (Nat.sub i g))) fun T =>
        letN (Nat.mul cTop D) fun cTopD =>
        letN (Nat.mul D T) fun DT =>
        letN (Nat.mul 1048576000 (Nat.add T 1)) fun T1_1048 =>
        letN (Nat.mul 1048576 (Nat.add T 1)) fun T1_sq =>
        scanConst a cM step D T cTopD DT T1_1048 T1_sq (Nat.add n 1) m1 l rest prior acc
      | false =>
        Nat.add (Nat.mul step acc) (a.scanD850 i j cap (Nat.add n 1) (Nat.sub (Nat.sub m1 a.cut) 1) (Nat.add (Nat.mul 2048 rest) l) prior)
    | false =>
      match rest with
      | 0 =>
        match Nat.beq l 1 with
        | true =>
          letN (slotFast a cTop cM B lo hi i j x y0 m1 cap 0) fun s =>
          Nat.add (Nat.mul step acc) s
        | false =>
          letN (Nat.div (Nat.sub tm 1) c) fun δ =>
          letN (slotFast a cTop cM B lo hi i j x y0 m1 δ l) fun s =>
          let nl := Nat.sub (Nat.add (Nat.mul 2 l) 1) prior
          match Nat.blt nl 2048 with
          | true => scanLoop a cTop cM B lo hi c step i j x y0 cap capC tStep n (Nat.add m1 step) (Nat.add tm tStep) nl 0 l (Nat.add acc s)
          | false => scanLoop a cTop cM B lo hi c step i j x y0 cap capC tStep n (Nat.add m1 step) (Nat.add tm tStep) (Nat.mod nl 2048) (Nat.div nl 2048) l (Nat.add acc s)
      | r' + 1 =>
        let rest := r' + 1
        letN (Nat.div (Nat.sub tm 1) c) fun δ =>
        letN (slotFast a cTop cM B lo hi i j x y0 m1 δ l) fun s =>
        match Nat.beq rest 1 with
        | true =>
          scanLoop a cTop cM B lo hi c step i j x y0 cap capC tStep n (Nat.add m1 step) (Nat.add tm tStep) 1 0 l (Nat.add acc s)
        | false =>
          letN (Nat.mod rest 8) fun u =>
          letN (Nat.div rest 8) fun rest' =>
          match Nat.beq u 7 with
          | true =>
            letN (Nat.mod rest' 2048) fun nl =>
            letN (Nat.div rest' 2048) fun nr =>
            scanLoop a cTop cM B lo hi c step i j x y0 cap capC tStep n (Nat.add m1 step) (Nat.add tm tStep) nl nr l (Nat.add acc s)
          | false =>
            let nl := match Nat.beq u 6 with | true => 0 | false => Nat.sub (Nat.sub (Nat.add (Nat.mul 2 l) 1) prior) u
            match Nat.blt nl 2048 with
            | true => scanLoop a cTop cM B lo hi c step i j x y0 cap capC tStep n (Nat.add m1 step) (Nat.add tm tStep) nl rest' l (Nat.add acc s)
            | false => scanLoop a cTop cM B lo hi c step i j x y0 cap capC tStep n (Nat.add m1 step) (Nat.add tm tStep) (Nat.mod nl 2048) (Nat.add rest' (Nat.div nl 2048)) l (Nat.add acc s)

def scanFlat20 (a : Page) (last : ℕ → ℕ) (cM step D T cTopD DT T1_1048 T1_sq : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _, acc => Nat.add (Nat.mul step acc) reject
  | n + 1, m1, l, rest, prior, acc =>
    match rest with
    | 0 =>
      match Nat.beq l 1 with
      | true =>
        letN (last m1) fun s =>
        Nat.add (Nat.mul step acc) s
      | false =>
        letN (slotConstDT a cM D T cTopD DT T1_1048 T1_sq m1 l) fun s =>
        let nl := Nat.sub (Nat.add (Nat.mul 2 l) 1) prior
        match Nat.blt nl 2048 with
        | true => scanFlat20 a last cM step D T cTopD DT T1_1048 T1_sq n (Nat.add m1 step) nl 0 l (Nat.add acc s)
        | false => scanFlat20 a last cM step D T cTopD DT T1_1048 T1_sq n (Nat.add m1 step) (Nat.mod nl 2048) (Nat.div nl 2048) l (Nat.add acc s)
    | r' + 1 =>
      let rest := r' + 1
      letN (slotConstDT a cM D T cTopD DT T1_1048 T1_sq m1 l) fun s =>
      match Nat.beq rest 1 with
      | true =>
        scanFlat20 a last cM step D T cTopD DT T1_1048 T1_sq n (Nat.add m1 step) 1 0 l (Nat.add acc s)
      | false =>
        letN (Nat.mod rest 8) fun u =>
        letN (Nat.div rest 8) fun rest' =>
        match Nat.beq u 7 with
        | true =>
          letN (Nat.mod rest' 2048) fun nl =>
          letN (Nat.div rest' 2048) fun nr =>
          scanFlat20 a last cM step D T cTopD DT T1_1048 T1_sq n (Nat.add m1 step) nl nr l (Nat.add acc s)
        | false =>
          let nl := match Nat.beq u 6 with | true => 0 | false => Nat.sub (Nat.sub (Nat.add (Nat.mul 2 l) 1) prior) u
          match Nat.blt nl 2048 with
          | true => scanFlat20 a last cM step D T cTopD DT T1_1048 T1_sq n (Nat.add m1 step) nl rest' l (Nat.add acc s)
          | false => scanFlat20 a last cM step D T cTopD DT T1_1048 T1_sq n (Nat.add m1 step) (Nat.mod nl 2048) (Nat.add rest' (Nat.div nl 2048)) l (Nat.add acc s)

def scanFlatPrefix (a : Page) (cTop cM B lo hi c step i j x y cap capC tStep jC D T cTopD DT T1_1048 T1_sq : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _, _, acc => Nat.add (Nat.mul step acc) reject
  | n + 1, m1, tm, l, rest, prior, acc =>
    match Nat.ble tm jC with
    | false =>
      scanLoop a cTop cM B lo hi c step i j x y cap capC tStep (Nat.add n 1) m1 tm l rest prior acc
    | true =>
      match rest with
      | 0 =>
        match Nat.beq l 1 with
        | true =>
          letN (slotFast a cTop cM B lo hi i j x y m1 cap 0) fun s =>
          Nat.add (Nat.mul step acc) s
        | false =>
          letN (slotConstDT a cM D T cTopD DT T1_1048 T1_sq m1 l) fun s =>
          let nl := Nat.sub (Nat.add (Nat.mul 2 l) 1) prior
          match Nat.blt nl 2048 with
          | true => scanFlatPrefix a cTop cM B lo hi c step i j x y cap capC tStep jC D T cTopD DT T1_1048 T1_sq n (Nat.add m1 step) (Nat.add tm tStep) nl 0 l (Nat.add acc s)
          | false => scanFlatPrefix a cTop cM B lo hi c step i j x y cap capC tStep jC D T cTopD DT T1_1048 T1_sq n (Nat.add m1 step) (Nat.add tm tStep) (Nat.mod nl 2048) (Nat.div nl 2048) l (Nat.add acc s)
      | r' + 1 =>
        let rest := r' + 1
        letN (slotConstDT a cM D T cTopD DT T1_1048 T1_sq m1 l) fun s =>
        match Nat.beq rest 1 with
        | true =>
          scanFlatPrefix a cTop cM B lo hi c step i j x y cap capC tStep jC D T cTopD DT T1_1048 T1_sq n (Nat.add m1 step) (Nat.add tm tStep) 1 0 l (Nat.add acc s)
        | false =>
          letN (Nat.mod rest 8) fun u =>
          letN (Nat.div rest 8) fun rest' =>
          match Nat.beq u 7 with
          | true =>
            letN (Nat.mod rest' 2048) fun nl =>
            letN (Nat.div rest' 2048) fun nr =>
            scanFlatPrefix a cTop cM B lo hi c step i j x y cap capC tStep jC D T cTopD DT T1_1048 T1_sq n (Nat.add m1 step) (Nat.add tm tStep) nl nr l (Nat.add acc s)
          | false =>
            let nl := match Nat.beq u 6 with | true => 0 | false => Nat.sub (Nat.sub (Nat.add (Nat.mul 2 l) 1) prior) u
            match Nat.blt nl 2048 with
            | true => scanFlatPrefix a cTop cM B lo hi c step i j x y cap capC tStep jC D T cTopD DT T1_1048 T1_sq n (Nat.add m1 step) (Nat.add tm tStep) nl rest' l (Nat.add acc s)
            | false => scanFlatPrefix a cTop cM B lo hi c step i j x y cap capC tStep jC D T cTopD DT T1_1048 T1_sq n (Nat.add m1 step) (Nat.add tm tStep) (Nat.mod nl 2048) (Nat.add rest' (Nat.div nl 2048)) l (Nat.add acc s)

def scanStart20 (a : Page) (cTop cM tStep i j x y cap capC l r : ℕ) : ℕ :=
  match Nat.ble y x && Nat.blt (Nat.add x (Nat.mul 5 y)) 2130706433 with
  | false => scanLoop a cTop cM a.B a.lo a.hi a.c a.step i j x y cap capC tStep 144 (Nat.add a.cut 1) tStep l r 0 0
  | true =>
    letN (Nat.mul (Nat.add j 1) a.c) fun jC =>
    match Nat.ble cap j || Nat.ble (Nat.mul 144 tStep) jC with
    | true =>
      letN (Nat.add x (Nat.mul 5 y)) fun D =>
      letN (Nat.sub (Nat.add a.B (Nat.mul a.hi (Nat.sub y i))) (Nat.mul a.lo (Nat.sub i y))) fun T =>
      letN (Nat.mul cTop D) fun cTopD =>
      letN (Nat.mul D T) fun DT =>
      letN (Nat.mul 1048576000 (Nat.add T 1)) fun T1_1048 =>
      letN (Nat.mul 1048576 (Nat.add T 1)) fun T1_sq =>
      scanFlat20 a (fun mm => slotFast a cTop cM a.B a.lo a.hi i j x y mm cap 0)
        cM a.step D T cTopD DT T1_1048 T1_sq 144 (Nat.add a.cut 1) l r 0 0
    | false =>
      match Nat.ble tStep jC with
      | true =>
        letN (Nat.add x (Nat.mul 5 y)) fun D =>
        letN (Nat.sub (Nat.add a.B (Nat.mul a.hi (Nat.sub y i))) (Nat.mul a.lo (Nat.sub i y))) fun T =>
        letN (Nat.mul cTop D) fun cTopD =>
        letN (Nat.mul D T) fun DT =>
        letN (Nat.mul 1048576000 (Nat.add T 1)) fun T1_1048 =>
        letN (Nat.mul 1048576 (Nat.add T 1)) fun T1_sq =>
        scanFlatPrefix a cTop cM a.B a.lo a.hi a.c a.step i j x y cap capC tStep jC
          D T cTopD DT T1_1048 T1_sq 144 (Nat.add a.cut 1) tStep l r 0 0
      | false =>
        scanLoop a cTop cM a.B a.lo a.hi a.c a.step i j x y cap capC tStep 144 (Nat.add a.cut 1) tStep l r 0 0

def evalD850 (a : Page) (i j rad z : ℕ) : ℕ :=
  scanStart20 a ((9950 + quoteHeight71 a.top) * 78125) (a.M * 1048576000) (a.τ * a.step)
    i j (a.D - 6*i - j) (a.W - i - 2*j) rad (rad*a.c) (z%2048) (z/2048)

def surface850 (a : Page) (s v u : ℕ) : Page :=
  {a with D := a.D-s-5*v+6*v+u, W := a.W+v-2*s+v+2*u}

def radius850 (a : Page) (s v u : ℕ) : ℕ :=
  min (a.D-s-5*v) ((a.W-s-u)/2)

def pointD850 (a : Page) (s v u z : ℕ) : ℕ :=
  (a.surface850 s v u).evalD850 v u (a.radius850 s v u) z

def low850 (a : Page) (s : ℕ) : ℕ := max (s+1-a.stop) ((6*s+4-a.D)/5)
def high850 (a : Page) (s e : ℕ) : ℕ := min e (a.W+1-s)
def maxD850 (a : Page) : ℕ := (a.D+5*a.W)/11+1

def tri101 (n : ℕ) : ℕ := n*(n-1)/2
def clip101 (s e k : ℕ) : ℕ := tri101 (k-s) - tri101 (k-e)
def weight101 (s e l b : ℕ) : ℕ := (e-s)*(b-l)+clip101 s e l-clip101 s e b

def rowT101 (a : Page) (s e h : ℕ) : ℕ → List (ℕ × ℕ) → ℕ
  | l,[] => if h ≤ l then 0 else reject
  | l,(b,z)::xs =>
    if l ≤ b then weight101 s e l b * a.pointD850 s (s+1-b) l z + rowT101 a s e h b xs else reject

def packT101 (a : Page) (e ds : ℕ) : ℕ → List (List (ℕ × ℕ)) → ℕ
  | s,[] => if e ≤ s then 0 else reject
  | s,w::ws =>
    let t := min (s+ds) e
    a.rowT101 s t (a.high850 s t) (a.low850 s) w + packT101 a e ds t ws

/-- Diagonal strip audit certificates verified purely by kernel reduction on packT101. -/
inductive DiagStamped (a : Page) : ℕ → ℕ → ℕ → Prop where
  | packT101 {s e v : ℕ} (ds : ℕ) (xs : List (List (ℕ × ℕ)))
      (cert : 0 < a.step ∧ 0 < a.c ∧ s ≤ e ∧ 0 < ds ∧ v < reject ∧ a.packT101 e ds s xs ≤ v) :
      DiagStamped a s e v
  | append {i j k u v : ℕ} (l : DiagStamped a i j u) (r : DiagStamped a j k v) :
      DiagStamped a i k (u + v)

/-- A finite sequence of disjoint row checks, or a diagonal strip audit.
The geometric interpretation is proved once in the pricing argument. -/
inductive Stamped (a : Page) : ℕ → ℕ → ℕ → Prop where
  | gather {i j v : ℕ} (w : List (List ℕ))
      (ht : a.rows i w ≤ v ∧ v < reject ∧ 0 < a.step ∧ i ≤ j ∧ j ≤ a.stop ∧ j ≤ i+a.di*w.length) :
      Stamped a i j v
  | append {i j k u v : ℕ} (l : Stamped a i j u) (r : Stamped a j k v) : Stamped a i k (u+v)
  | diag {j u v : ℕ} (h : DiagStamped a 0 j u)
      (ok : a.stop ≤ min (a.D/6) a.W + 1 ∧ j = a.maxD850 ∧ u ≤ v) :
      Stamped a 0 a.stop v
end Page
end Iris71.Geo.Radial.Sextic
end
