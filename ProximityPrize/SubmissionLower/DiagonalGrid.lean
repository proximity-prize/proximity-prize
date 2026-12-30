import ProximityPrize.SubmissionLower.PricePages7114
set_option Elab.async false
set_option linter.all false
-- Diagonal evaluation adapted from 0078710a and f58a7b44. The original row interface stays available.
set_option maxHeartbeats 4000000
set_option maxRecDepth 26000
namespace Iris71.Geo.Radial.Quintic.Page
def letN (n : ℕ) (k : ℕ → ℕ) : ℕ :=
  match n with | 0 => k 0 | m + 1 => k (Nat.add m 1)

def letNB (n : ℕ) (k : ℕ → Bool) : Bool :=
  match n with | 0 => k 0 | m + 1 => k (Nat.add m 1)

def minN (x y : ℕ) : ℕ :=
  match Nat.ble x y with | true => x | false => y

def short113 (cM DT T1 m l ll : ℕ) : Bool :=
  letNB (Nat.mul DT (Nat.sub 1024 l)) fun cross =>
  letNB (Nat.mul T1 m) fun edge =>
  letNB (Nat.mul (Nat.mul cM m) m) fun target =>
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
        letN (Nat.add m1 step) fun m1' =>
        letN (Nat.add acc s) fun acc' =>
        letN (Nat.sub (Nat.add (Nat.mul 2 l) 1) prior) fun nl =>
        match Nat.blt nl 2048 with
        | true => scanConst a cM step D T cTopD DT T1_1048 T1_sq n m1' nl 0 l acc'
        | false =>
          letN (Nat.mod nl 2048) fun nl' =>
          letN (Nat.div nl 2048) fun nr' =>
          scanConst a cM step D T cTopD DT T1_1048 T1_sq n m1' nl' nr' l acc'
    | r' + 1 =>
      let rest := r' + 1
      letN (slotConstDT a cM D T cTopD DT T1_1048 T1_sq m1 l) fun s =>
      letN (Nat.add m1 step) fun m1' =>
      letN (Nat.add acc s) fun acc' =>
      match Nat.beq rest 1 with
      | true =>
        scanConst a cM step D T cTopD DT T1_1048 T1_sq n m1' 1 0 l acc'
      | false =>
        letN (Nat.mod rest 8) fun u =>
        letN (Nat.div rest 8) fun rest' =>
        match Nat.beq u 7 with
        | true =>
          letN (Nat.mod rest' 2048) fun nl =>
          letN (Nat.div rest' 2048) fun nr =>
          scanConst a cM step D T cTopD DT T1_1048 T1_sq n m1' nl nr l acc'
        | false =>
          letN (match Nat.beq u 6 with | true => 0 | false => Nat.sub (Nat.sub (Nat.add (Nat.mul 2 l) 1) prior) u) fun nl =>
          match Nat.blt nl 2048 with
          | true => scanConst a cM step D T cTopD DT T1_1048 T1_sq n m1' nl rest' l acc'
          | false =>
            letN (Nat.mod nl 2048) fun nl' =>
            letN (Nat.add rest' (Nat.div nl 2048)) fun nr' =>
            scanConst a cM step D T cTopD DT T1_1048 T1_sq n m1' nl' nr' l acc'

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
          letN (Nat.add m1 step) fun m1' =>
          letN (Nat.add tm tStep) fun tm' =>
          letN (Nat.add acc s) fun acc' =>
          letN (Nat.sub (Nat.add (Nat.mul 2 l) 1) prior) fun nl =>
          match Nat.blt nl 2048 with
          | true => scanLoop a cTop cM B lo hi c step i j x y0 cap capC tStep n m1' tm' nl 0 l acc'
          | false =>
            letN (Nat.mod nl 2048) fun nl' =>
            letN (Nat.div nl 2048) fun nr' =>
            scanLoop a cTop cM B lo hi c step i j x y0 cap capC tStep n m1' tm' nl' nr' l acc'
      | r' + 1 =>
        let rest := r' + 1
        letN (Nat.div (Nat.sub tm 1) c) fun δ =>
        letN (slotFast a cTop cM B lo hi i j x y0 m1 δ l) fun s =>
        letN (Nat.add m1 step) fun m1' =>
        letN (Nat.add tm tStep) fun tm' =>
        letN (Nat.add acc s) fun acc' =>
        match Nat.beq rest 1 with
        | true =>
          scanLoop a cTop cM B lo hi c step i j x y0 cap capC tStep n m1' tm' 1 0 l acc'
        | false =>
          letN (Nat.mod rest 8) fun u =>
          letN (Nat.div rest 8) fun rest' =>
          match Nat.beq u 7 with
          | true =>
            letN (Nat.mod rest' 2048) fun nl =>
            letN (Nat.div rest' 2048) fun nr =>
            scanLoop a cTop cM B lo hi c step i j x y0 cap capC tStep n m1' tm' nl nr l acc'
          | false =>
            letN (match Nat.beq u 6 with | true => 0 | false => Nat.sub (Nat.sub (Nat.add (Nat.mul 2 l) 1) prior) u) fun nl =>
            match Nat.blt nl 2048 with
            | true => scanLoop a cTop cM B lo hi c step i j x y0 cap capC tStep n m1' tm' nl rest' l acc'
            | false =>
              letN (Nat.mod nl 2048) fun nl' =>
              letN (Nat.add rest' (Nat.div nl 2048)) fun nr' =>
              scanLoop a cTop cM B lo hi c step i j x y0 cap capC tStep n m1' tm' nl' nr' l acc'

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
        letN (Nat.add m1 step) fun m1' =>
        letN (Nat.add acc s) fun acc' =>
        letN (Nat.sub (Nat.add (Nat.mul 2 l) 1) prior) fun nl =>
        match Nat.blt nl 2048 with
        | true => scanFlat20 a last cM step D T cTopD DT T1_1048 T1_sq n m1' nl 0 l acc'
        | false =>
          letN (Nat.mod nl 2048) fun nl' =>
          letN (Nat.div nl 2048) fun nr' =>
          scanFlat20 a last cM step D T cTopD DT T1_1048 T1_sq n m1' nl' nr' l acc'
    | r' + 1 =>
      let rest := r' + 1
      letN (slotConstDT a cM D T cTopD DT T1_1048 T1_sq m1 l) fun s =>
      letN (Nat.add m1 step) fun m1' =>
      letN (Nat.add acc s) fun acc' =>
      match Nat.beq rest 1 with
      | true =>
        scanFlat20 a last cM step D T cTopD DT T1_1048 T1_sq n m1' 1 0 l acc'
      | false =>
        letN (Nat.mod rest 8) fun u =>
        letN (Nat.div rest 8) fun rest' =>
        match Nat.beq u 7 with
        | true =>
          letN (Nat.mod rest' 2048) fun nl =>
          letN (Nat.div rest' 2048) fun nr =>
          scanFlat20 a last cM step D T cTopD DT T1_1048 T1_sq n m1' nl nr l acc'
        | false =>
          letN (match Nat.beq u 6 with | true => 0 | false => Nat.sub (Nat.sub (Nat.add (Nat.mul 2 l) 1) prior) u) fun nl =>
          match Nat.blt nl 2048 with
          | true => scanFlat20 a last cM step D T cTopD DT T1_1048 T1_sq n m1' nl rest' l acc'
          | false =>
            letN (Nat.mod nl 2048) fun nl' =>
            letN (Nat.add rest' (Nat.div nl 2048)) fun nr' =>
            scanFlat20 a last cM step D T cTopD DT T1_1048 T1_sq n m1' nl' nr' l acc'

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
          letN (Nat.add m1 step) fun m1' =>
          letN (Nat.add tm tStep) fun tm' =>
          letN (Nat.add acc s) fun acc' =>
          letN (Nat.sub (Nat.add (Nat.mul 2 l) 1) prior) fun nl =>
          match Nat.blt nl 2048 with
          | true => scanFlatPrefix a cTop cM B lo hi c step i j x y cap capC tStep jC D T cTopD DT T1_1048 T1_sq n m1' tm' nl 0 l acc'
          | false =>
            letN (Nat.mod nl 2048) fun nl' =>
            letN (Nat.div nl 2048) fun nr' =>
            scanFlatPrefix a cTop cM B lo hi c step i j x y cap capC tStep jC D T cTopD DT T1_1048 T1_sq n m1' tm' nl' nr' l acc'
      | r' + 1 =>
        let rest := r' + 1
        letN (slotConstDT a cM D T cTopD DT T1_1048 T1_sq m1 l) fun s =>
        letN (Nat.add m1 step) fun m1' =>
        letN (Nat.add tm tStep) fun tm' =>
        letN (Nat.add acc s) fun acc' =>
        match Nat.beq rest 1 with
        | true =>
          scanFlatPrefix a cTop cM B lo hi c step i j x y cap capC tStep jC D T cTopD DT T1_1048 T1_sq n m1' tm' 1 0 l acc'
        | false =>
          letN (Nat.mod rest 8) fun u =>
          letN (Nat.div rest 8) fun rest' =>
          match Nat.beq u 7 with
          | true =>
            letN (Nat.mod rest' 2048) fun nl =>
            letN (Nat.div rest' 2048) fun nr =>
            scanFlatPrefix a cTop cM B lo hi c step i j x y cap capC tStep jC D T cTopD DT T1_1048 T1_sq n m1' tm' nl nr l acc'
          | false =>
            letN (match Nat.beq u 6 with | true => 0 | false => Nat.sub (Nat.sub (Nat.add (Nat.mul 2 l) 1) prior) u) fun nl =>
            match Nat.blt nl 2048 with
            | true => scanFlatPrefix a cTop cM B lo hi c step i j x y cap capC tStep jC D T cTopD DT T1_1048 T1_sq n m1' tm' nl rest' l acc'
            | false =>
              letN (Nat.mod nl 2048) fun nl' =>
              letN (Nat.add rest' (Nat.div nl 2048)) fun nr' =>
              scanFlatPrefix a cTop cM B lo hi c step i j x y cap capC tStep jC D T cTopD DT T1_1048 T1_sq n m1' tm' nl' nr' l acc'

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
  letN i fun i =>
  letN j fun j =>
  letN rad fun rad =>
  letN (Nat.mul (Nat.add 9961 (quoteHeight71 a.top)) 78125) fun cTop =>
  letN (Nat.mul a.M 1048576000) fun cM =>
  letN (Nat.mul a.τ a.step) fun tStep =>
  letN (Nat.sub (Nat.sub a.D (Nat.mul 5 i)) j) fun x =>
  letN (Nat.sub (Nat.sub a.W i) (Nat.mul 2 j)) fun y =>
  letN (Nat.mul rad a.c) fun capC =>
  letN (Nat.mod z 2048) fun l =>
  letN (Nat.div z 2048) fun r =>
  scanStart20 a cTop cM tStep i j x y rad capC l r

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

inductive DStamp (a : Page) : ℕ → ℕ → ℕ → Prop where
  | diag {j u v : ℕ} (h : DiagStamped a 0 j u)
      (ok : a.stop ≤ min (a.D/5) a.W + 1 ∧ j = a.maxD850 ∧ u ≤ v) :
      DStamp a 0 a.stop v
end Iris71.Geo.Radial.Quintic.Page
namespace Iris71.Geo.Radial.Sextic.Page
def letN (n : ℕ) (k : ℕ → ℕ) : ℕ :=
  match n with | 0 => k 0 | m + 1 => k (Nat.add m 1)

def letNB (n : ℕ) (k : ℕ → Bool) : Bool :=
  match n with | 0 => k 0 | m + 1 => k (Nat.add m 1)

def minN (x y : ℕ) : ℕ :=
  match Nat.ble x y with | true => x | false => y

def short113 (cM DT T1 m l ll : ℕ) : Bool :=
  letNB (Nat.mul DT (Nat.sub 1024 l)) fun cross =>
  letNB (Nat.mul T1 m) fun edge =>
  letNB (Nat.mul (Nat.mul cM m) m) fun target =>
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
        letN (Nat.add m1 step) fun m1' =>
        letN (Nat.add acc s) fun acc' =>
        letN (Nat.sub (Nat.add (Nat.mul 2 l) 1) prior) fun nl =>
        match Nat.blt nl 2048 with
        | true => scanConst a cM step D T cTopD DT T1_1048 T1_sq n m1' nl 0 l acc'
        | false =>
          letN (Nat.mod nl 2048) fun nl' =>
          letN (Nat.div nl 2048) fun nr' =>
          scanConst a cM step D T cTopD DT T1_1048 T1_sq n m1' nl' nr' l acc'
    | r' + 1 =>
      let rest := r' + 1
      letN (slotConstDT a cM D T cTopD DT T1_1048 T1_sq m1 l) fun s =>
      letN (Nat.add m1 step) fun m1' =>
      letN (Nat.add acc s) fun acc' =>
      match Nat.beq rest 1 with
      | true =>
        scanConst a cM step D T cTopD DT T1_1048 T1_sq n m1' 1 0 l acc'
      | false =>
        letN (Nat.mod rest 8) fun u =>
        letN (Nat.div rest 8) fun rest' =>
        match Nat.beq u 7 with
        | true =>
          letN (Nat.mod rest' 2048) fun nl =>
          letN (Nat.div rest' 2048) fun nr =>
          scanConst a cM step D T cTopD DT T1_1048 T1_sq n m1' nl nr l acc'
        | false =>
          letN (match Nat.beq u 6 with | true => 0 | false => Nat.sub (Nat.sub (Nat.add (Nat.mul 2 l) 1) prior) u) fun nl =>
          match Nat.blt nl 2048 with
          | true => scanConst a cM step D T cTopD DT T1_1048 T1_sq n m1' nl rest' l acc'
          | false =>
            letN (Nat.mod nl 2048) fun nl' =>
            letN (Nat.add rest' (Nat.div nl 2048)) fun nr' =>
            scanConst a cM step D T cTopD DT T1_1048 T1_sq n m1' nl' nr' l acc'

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
          letN (Nat.add m1 step) fun m1' =>
          letN (Nat.add tm tStep) fun tm' =>
          letN (Nat.add acc s) fun acc' =>
          letN (Nat.sub (Nat.add (Nat.mul 2 l) 1) prior) fun nl =>
          match Nat.blt nl 2048 with
          | true => scanLoop a cTop cM B lo hi c step i j x y0 cap capC tStep n m1' tm' nl 0 l acc'
          | false =>
            letN (Nat.mod nl 2048) fun nl' =>
            letN (Nat.div nl 2048) fun nr' =>
            scanLoop a cTop cM B lo hi c step i j x y0 cap capC tStep n m1' tm' nl' nr' l acc'
      | r' + 1 =>
        let rest := r' + 1
        letN (Nat.div (Nat.sub tm 1) c) fun δ =>
        letN (slotFast a cTop cM B lo hi i j x y0 m1 δ l) fun s =>
        letN (Nat.add m1 step) fun m1' =>
        letN (Nat.add tm tStep) fun tm' =>
        letN (Nat.add acc s) fun acc' =>
        match Nat.beq rest 1 with
        | true =>
          scanLoop a cTop cM B lo hi c step i j x y0 cap capC tStep n m1' tm' 1 0 l acc'
        | false =>
          letN (Nat.mod rest 8) fun u =>
          letN (Nat.div rest 8) fun rest' =>
          match Nat.beq u 7 with
          | true =>
            letN (Nat.mod rest' 2048) fun nl =>
            letN (Nat.div rest' 2048) fun nr =>
            scanLoop a cTop cM B lo hi c step i j x y0 cap capC tStep n m1' tm' nl nr l acc'
          | false =>
            letN (match Nat.beq u 6 with | true => 0 | false => Nat.sub (Nat.sub (Nat.add (Nat.mul 2 l) 1) prior) u) fun nl =>
            match Nat.blt nl 2048 with
            | true => scanLoop a cTop cM B lo hi c step i j x y0 cap capC tStep n m1' tm' nl rest' l acc'
            | false =>
              letN (Nat.mod nl 2048) fun nl' =>
              letN (Nat.add rest' (Nat.div nl 2048)) fun nr' =>
              scanLoop a cTop cM B lo hi c step i j x y0 cap capC tStep n m1' tm' nl' nr' l acc'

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
        letN (Nat.add m1 step) fun m1' =>
        letN (Nat.add acc s) fun acc' =>
        letN (Nat.sub (Nat.add (Nat.mul 2 l) 1) prior) fun nl =>
        match Nat.blt nl 2048 with
        | true => scanFlat20 a last cM step D T cTopD DT T1_1048 T1_sq n m1' nl 0 l acc'
        | false =>
          letN (Nat.mod nl 2048) fun nl' =>
          letN (Nat.div nl 2048) fun nr' =>
          scanFlat20 a last cM step D T cTopD DT T1_1048 T1_sq n m1' nl' nr' l acc'
    | r' + 1 =>
      let rest := r' + 1
      letN (slotConstDT a cM D T cTopD DT T1_1048 T1_sq m1 l) fun s =>
      letN (Nat.add m1 step) fun m1' =>
      letN (Nat.add acc s) fun acc' =>
      match Nat.beq rest 1 with
      | true =>
        scanFlat20 a last cM step D T cTopD DT T1_1048 T1_sq n m1' 1 0 l acc'
      | false =>
        letN (Nat.mod rest 8) fun u =>
        letN (Nat.div rest 8) fun rest' =>
        match Nat.beq u 7 with
        | true =>
          letN (Nat.mod rest' 2048) fun nl =>
          letN (Nat.div rest' 2048) fun nr =>
          scanFlat20 a last cM step D T cTopD DT T1_1048 T1_sq n m1' nl nr l acc'
        | false =>
          letN (match Nat.beq u 6 with | true => 0 | false => Nat.sub (Nat.sub (Nat.add (Nat.mul 2 l) 1) prior) u) fun nl =>
          match Nat.blt nl 2048 with
          | true => scanFlat20 a last cM step D T cTopD DT T1_1048 T1_sq n m1' nl rest' l acc'
          | false =>
            letN (Nat.mod nl 2048) fun nl' =>
            letN (Nat.add rest' (Nat.div nl 2048)) fun nr' =>
            scanFlat20 a last cM step D T cTopD DT T1_1048 T1_sq n m1' nl' nr' l acc'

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
          letN (Nat.add m1 step) fun m1' =>
          letN (Nat.add tm tStep) fun tm' =>
          letN (Nat.add acc s) fun acc' =>
          letN (Nat.sub (Nat.add (Nat.mul 2 l) 1) prior) fun nl =>
          match Nat.blt nl 2048 with
          | true => scanFlatPrefix a cTop cM B lo hi c step i j x y cap capC tStep jC D T cTopD DT T1_1048 T1_sq n m1' tm' nl 0 l acc'
          | false =>
            letN (Nat.mod nl 2048) fun nl' =>
            letN (Nat.div nl 2048) fun nr' =>
            scanFlatPrefix a cTop cM B lo hi c step i j x y cap capC tStep jC D T cTopD DT T1_1048 T1_sq n m1' tm' nl' nr' l acc'
      | r' + 1 =>
        let rest := r' + 1
        letN (slotConstDT a cM D T cTopD DT T1_1048 T1_sq m1 l) fun s =>
        letN (Nat.add m1 step) fun m1' =>
        letN (Nat.add tm tStep) fun tm' =>
        letN (Nat.add acc s) fun acc' =>
        match Nat.beq rest 1 with
        | true =>
          scanFlatPrefix a cTop cM B lo hi c step i j x y cap capC tStep jC D T cTopD DT T1_1048 T1_sq n m1' tm' 1 0 l acc'
        | false =>
          letN (Nat.mod rest 8) fun u =>
          letN (Nat.div rest 8) fun rest' =>
          match Nat.beq u 7 with
          | true =>
            letN (Nat.mod rest' 2048) fun nl =>
            letN (Nat.div rest' 2048) fun nr =>
            scanFlatPrefix a cTop cM B lo hi c step i j x y cap capC tStep jC D T cTopD DT T1_1048 T1_sq n m1' tm' nl nr l acc'
          | false =>
            letN (match Nat.beq u 6 with | true => 0 | false => Nat.sub (Nat.sub (Nat.add (Nat.mul 2 l) 1) prior) u) fun nl =>
            match Nat.blt nl 2048 with
            | true => scanFlatPrefix a cTop cM B lo hi c step i j x y cap capC tStep jC D T cTopD DT T1_1048 T1_sq n m1' tm' nl rest' l acc'
            | false =>
              letN (Nat.mod nl 2048) fun nl' =>
              letN (Nat.add rest' (Nat.div nl 2048)) fun nr' =>
              scanFlatPrefix a cTop cM B lo hi c step i j x y cap capC tStep jC D T cTopD DT T1_1048 T1_sq n m1' tm' nl' nr' l acc'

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
  letN i fun i =>
  letN j fun j =>
  letN rad fun rad =>
  letN (Nat.mul (Nat.add 9961 (quoteHeight71 a.top)) 78125) fun cTop =>
  letN (Nat.mul a.M 1048576000) fun cM =>
  letN (Nat.mul a.τ a.step) fun tStep =>
  letN (Nat.sub (Nat.sub a.D (Nat.mul 6 i)) j) fun x =>
  letN (Nat.sub (Nat.sub a.W i) (Nat.mul 2 j)) fun y =>
  letN (Nat.mul rad a.c) fun capC =>
  letN (Nat.mod z 2048) fun l =>
  letN (Nat.div z 2048) fun r =>
  scanStart20 a cTop cM tStep i j x y rad capC l r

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

inductive DStamp (a : Page) : ℕ → ℕ → ℕ → Prop where
  | diag {j u v : ℕ} (h : DiagStamped a 0 j u)
      (ok : a.stop ≤ min (a.D/6) a.W + 1 ∧ j = a.maxD850 ∧ u ≤ v) :
      DStamp a 0 a.stop v
end Iris71.Geo.Radial.Sextic.Page
