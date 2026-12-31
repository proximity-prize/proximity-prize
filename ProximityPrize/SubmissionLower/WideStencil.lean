import ProximityPrize.SubmissionLower.DiagonalGrid
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 44000
namespace Iris71.Geo.Radial.Quintic.Page
def fullWidth (a : Page) (s v u : ℕ) :=
  let x := a.D-s-4*v
  let y := a.W+v-2*s
  let t := a.radius850 s v u
  min (y+(t-u)) (x+2*t)

def initWidth (a : Page) (s v u : ℕ) :=
  min (a.fullWidth s v u) (a.W+v-2*s+3000)

def pivotSurface (a : Page) (s v u : ℕ) :=
  let y := a.initWidth s v u
  {a with D := max (a.D-s-4*v) y + 5*v, W := y+v, τ := 2*a.τ}

def pivotRadius (a : Page) (s v u : ℕ) := a.fullWidth s v u - a.initWidth s v u

def halfPointD850 (a : Page) (s v u z : ℕ) : ℕ :=
  (a.pivotSurface s v u).evalD850 v 0 (a.pivotRadius s v u) z
def halfRowT101 (a : Page) (s e h : ℕ) : ℕ → List (ℕ × ℕ) → ℕ
  | l,[] => if h ≤ l then 0 else reject
  | l,(b,z)::xs =>
    if l ≤ b then weight101 s e l b * a.halfPointD850 s (s+1-b) l z + halfRowT101 a s e h b xs else reject

def halfPackT101 (a : Page) (e ds : ℕ) : ℕ → List (List (ℕ × ℕ)) → ℕ
  | s,[] => if e ≤ s then 0 else reject
  | s,w::ws =>
    let t := min (s+ds) e
    a.halfRowT101 s t (a.high850 s t) (a.low850 s) w + halfPackT101 a e ds t ws

/-- Diagonal strip audit certificates verified purely by kernel reduction on halfPackT101. -/
inductive halfDiagStamped (a : Page) : ℕ → ℕ → ℕ → Prop where
  | halfPackT101 {s e v : ℕ} (ds : ℕ) (xs : List (List (ℕ × ℕ)))
      (cert : 0 < a.step ∧ 0 < a.c ∧ s ≤ e ∧ 0 < ds ∧ v < reject ∧ a.halfPackT101 e ds s xs ≤ v) :
      halfDiagStamped a s e v
  | append {i j k u v : ℕ} (l : halfDiagStamped a i j u) (r : halfDiagStamped a j k v) :
      halfDiagStamped a i k (u + v)

inductive halfDStamp (a : Page) : ℕ → ℕ → ℕ → Prop where
  | diag {j u v : ℕ} (h : halfDiagStamped a 0 j u)
      (ok : a.stop ≤ min (a.D/5) a.W + 1 ∧ j = a.maxD850 ∧ u ≤ v) :
      halfDStamp a 0 a.stop v
end Iris71.Geo.Radial.Quintic.Page
