import ProximityPrize.SubmissionLower.DiagonalGrid
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 44000
namespace Iris71.Geo.Radial.Quintic.Page
def spurfullWidth (a : Page) (s v u : ℕ) :=
  let x := a.D-s-4*v
  let y := a.W+v-2*s
  let t := a.radius850 s v u
  min (y+(t-u)) (x+2*t)

def spurinitWidth (a : Page) (s v u : ℕ) :=
  min (a.spurfullWidth s v u) (a.W+v-2*s+2)

def spurPivotSurface (a : Page) (s v u : ℕ) :=
  let y := a.spurinitWidth s v u
  {a with D := max (a.D-s-4*v) y + 5*v, W := y+v, τ := 2*a.τ}

def spurPivotRadius (a : Page) (s v u : ℕ) := a.spurfullWidth s v u - a.spurinitWidth s v u

def spurPointD850 (a : Page) (s v u z : ℕ) : ℕ :=
  (a.spurPivotSurface s v u).evalD850 v 0 (a.spurPivotRadius s v u) z
def spurRowT101 (a : Page) (s e h : ℕ) : ℕ → List (ℕ × ℕ) → ℕ
  | l,[] => if h ≤ l then 0 else reject
  | l,(b,z)::xs =>
    if l ≤ b then weight101 s e l b * a.spurPointD850 s (s+1-b) l z + spurRowT101 a s e h b xs else reject

def spurPackT101 (a : Page) (e ds : ℕ) : ℕ → List (List (ℕ × ℕ)) → ℕ
  | s,[] => if e ≤ s then 0 else reject
  | s,w::ws =>
    let t := min (s+ds) e
    a.spurRowT101 s t (a.high850 s t) (a.low850 s) w + spurPackT101 a e ds t ws

/-- Diagonal strip audit certificates verified purely by kernel reduction on spurPackT101. -/
inductive spurDiagStamped (a : Page) : ℕ → ℕ → ℕ → Prop where
  | spurPackT101 {s e v : ℕ} (ds : ℕ) (xs : List (List (ℕ × ℕ)))
      (cert : 0 < a.step ∧ 0 < a.c ∧ s ≤ e ∧ 0 < ds ∧ v < reject ∧ a.spurPackT101 e ds s xs ≤ v) :
      spurDiagStamped a s e v
  | append {i j k u v : ℕ} (l : spurDiagStamped a i j u) (r : spurDiagStamped a j k v) :
      spurDiagStamped a i k (u + v)

inductive spurDStamp (a : Page) : ℕ → ℕ → ℕ → Prop where
  | diag {j u v : ℕ} (h : spurDiagStamped a 0 j u)
      (ok : a.stop ≤ min (a.D/5) a.W + 1 ∧ j = a.maxD850 ∧ u ≤ v) :
      spurDStamp a 0 a.stop v
end Iris71.Geo.Radial.Quintic.Page
