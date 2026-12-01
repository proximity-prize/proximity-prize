import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic
set_option Elab.async false

-- merged module BetaKernel
section Merged_BetaKernel
set_option Elab.async false

/-! Integer Farkas certificates for the priced beta systems. Each affine row
is cleared of denominators by a positive factor before it is encoded. -/
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel

inductive Form where
  | zero
  | node (atRoot : ℤ) (odd even : Form)
  deriving DecidableEq, Inhabited

namespace Form

def make : ℤ → Form → Form → Form
  | c, .zero, .zero => if c = 0 then .zero else .node c .zero .zero
  | c, left, right => .node c left right

def add : Form → Form → Form
  | .zero, other => other
  | this, .zero => this
  | .node a al ar, .node b bl br => make (a + b) (add al bl) (add ar br)

def scale (k : ℤ) : Form → Form
  | .zero => .zero
  | .node c left right => make (k * c) (scale k left) (scale k right)

def eval (x : ℕ → ℚ) : Form → ℚ
  | .zero => 0
  | .node c left right =>
    c * x 0 + eval (fun i => x (2 * i + 1)) left + eval (fun i => x (2 * i + 2)) right

theorem eval_make (x : ℕ → ℚ) (c : ℤ) (l r : Form) :
    (make c l r).eval x = (.node c l r : Form).eval x := by
  cases l <;> cases r <;> simp only [make]
  split <;> simp_all [eval]

theorem eval_add (x : ℕ → ℚ) (a b : Form) : (a.add b).eval x = a.eval x + b.eval x := by
  induction a generalizing x b with
  | zero => simp [add, eval]
  | node c al ar ihl ihr =>
    cases b with
    | zero => simp [add, eval]
    | node d bl br =>
      simp only [add, eval_make, eval, Int.cast_add, ihl, ihr]
      ring

theorem eval_scale (x : ℕ → ℚ) (k : ℤ) (a : Form) :
    (a.scale k).eval x = k * a.eval x := by
  induction a generalizing x with
  | zero => simp [scale, eval]
  | node c l r ihl ihr =>
    simp only [scale, eval_make, eval, Int.cast_mul, ihl, ihr]
    ring

end Form

inductive Relation where
  | eq
  | le
  | lt
  deriving Inhabited

structure Row where
  form : Form
  relation : Relation
  deriving Inhabited

def Row.Holds (x : ℕ → ℚ) (row : Row) : Prop :=
  match row.relation with
  | .eq => row.form.eval x = 0
  | .le => row.form.eval x ≤ 0
  | .lt => row.form.eval x < 0

def Row.validWeight (row : Row) (weight : ℤ) : Bool :=
  match row.relation with
  | .eq => true
  | _ => decide (0 ≤ weight)

theorem Row.scale_nonpos (x : ℕ → ℚ) (row : Row) (w : ℤ)
    (h : row.Holds x) (hw : row.validWeight w = true) :
    (row.form.scale w).eval x ≤ 0 := by
  rw [Form.eval_scale]
  rcases row with ⟨f, rel⟩
  cases rel with
  | eq => simp_all [Row.Holds]
  | le =>
    exact mul_nonpos_of_nonneg_of_nonpos (by exact_mod_cast of_decide_eq_true hw) h
  | lt =>
    exact mul_nonpos_of_nonneg_of_nonpos (by exact_mod_cast of_decide_eq_true hw)
      (le_of_lt h)

def sourceRow (rows : Array Row) (i : ℕ) : Row := rows[i]?.getD default

abbrev Weights := List (ℕ × ℤ)

def combine (rows : Array Row) : Weights → Form
  | [] => .zero
  | (i, w) :: tail => ((sourceRow rows i).form.scale w).add (combine rows tail)

def valid (rows : Array Row) (active : ℕ → Bool) (ws : Weights) : Bool :=
  ws.all fun (i,w) => active i && (sourceRow rows i).validWeight w

theorem combine_nonpos (rows : Array Row) (active : ℕ → Bool) (ws : Weights) (x : ℕ → ℚ)
    (input : ∀ i, active i = true → (sourceRow rows i).Holds x)
    (hw : valid rows active ws = true) :
    (combine rows ws).eval x ≤ 0 := by
  induction ws with
  | nil => simp [combine, Form.eval]
  | cons head tail ih =>
    rcases head with ⟨i,w⟩
    simp only [valid, List.all_cons, Bool.and_eq_true] at hw
    rw [combine, Form.eval_add]
    exact add_nonpos ((sourceRow rows i).scale_nonpos x w (input i hw.1.1) hw.1.2) (ih hw.2)

theorem checked_nonpos (rows : Array Row) (active : ℕ → Bool) (ws : Weights)
    (out : Form) (x : ℕ → ℚ) (input : ∀ i, active i = true → (sourceRow rows i).Holds x)
    (h : valid rows active ws = true ∧ combine rows ws = out) : out.eval x ≤ 0 :=
  h.2 ▸ combine_nonpos rows active ws x input h.1

theorem checked_add (a b out : Form) (x : ℕ → ℚ)
    (ha : a.eval x ≤ 0) (hb : b.eval x ≤ 0) (h : a.add b = out) :
    out.eval x ≤ 0 := by
  rw [← h, Form.eval_add]
  exact add_nonpos ha hb

theorem positive_constant (x : ℕ → ℚ) (hx : x 0 = 1) (c : ℤ) (hc : 0 < c)
    (bad : (.node c .zero .zero : Form).eval x ≤ 0) : False := by
  simp [Form.eval, hx] at bad
  exact (not_lt_of_ge bad) hc


/-! Packing note. A certificate states that a nonnegative combination of the source rows is a
positive constant. The checker below verifies that statement coefficient by coefficient. It walks
the binary tries of all weighted rows at once: at each node it sums the weighted root coefficients
and recurses into the nonzero children. Every comparison is an integer computation on literals, so
no intermediate normal form has to be stored in the source. -/

namespace Form

def isZero : Form → Bool
  | .zero => true
  | .node .. => false

def root : Form → ℤ
  | .zero => 0
  | .node c _ _ => c

def odd : Form → Form
  | .zero => .zero
  | .node _ l _ => l

def even : Form → Form
  | .zero => .zero
  | .node _ _ r => r

theorem eval_of_isZero (x : ℕ → ℚ) (f : Form) (h : f.isZero = true) : f.eval x = 0 := by
  cases f with
  | zero => rfl
  | node => simp [isZero] at h

theorem eval_split (x : ℕ → ℚ) (f : Form) :
    f.eval x = f.root * x 0 + f.odd.eval (fun i => x (2 * i + 1)) +
      f.even.eval (fun i => x (2 * i + 2)) := by
  cases f <;> simp [eval, root, odd, even]

end Form

/-- The weighted sum `∑ w * f.eval x` of a list of weighted forms. -/
def wsum (x : ℕ → ℚ) : List (ℤ × Form) → ℚ
  | [] => 0
  | (w, f) :: ps => w * f.eval x + wsum x ps

def rootSum : List (ℤ × Form) → ℤ
  | [] => 0
  | (w, f) :: ps => w * f.root + rootSum ps

/-- The nonzero `g`-children of a list of weighted forms, with their weights. -/
def children (g : Form → Form) : List (ℤ × Form) → List (ℤ × Form)
  | [] => []
  | (w, f) :: ps => if (g f).isZero then children g ps else (w, g f) :: children g ps

theorem wsum_children (g : Form → Form) (y : ℕ → ℚ) (w : ℤ) (f : Form) (ps : List (ℤ × Form)) :
    wsum y (children g ((w, f) :: ps)) = w * (g f).eval y + wsum y (children g ps) := by
  show wsum y (if (g f).isZero then children g ps else (w, g f) :: children g ps) = _
  split
  · next h => rw [Form.eval_of_isZero y _ h]; simp
  · rfl

theorem wsum_split (x : ℕ → ℚ) (ps : List (ℤ × Form)) :
    wsum x ps = (rootSum ps : ℚ) * x 0 + wsum (fun i => x (2 * i + 1)) (children Form.odd ps) +
      wsum (fun i => x (2 * i + 2)) (children Form.even ps) := by
  induction ps with
  | nil => simp [wsum, rootSum, children]
  | cons p ps ih =>
    rcases p with ⟨w, f⟩
    rw [wsum_children, wsum_children]
    simp only [wsum, rootSum, Int.cast_add, Int.cast_mul]
    rw [ih, Form.eval_split x f]
    ring

/-- `linCheck n ps t` checks `∑ w * f = t` coefficientwise, `n` levels deep. -/
def linCheck : ℕ → List (ℤ × Form) → Form → Bool
  | 0, ps, t => ps.isEmpty && t.isZero
  | n + 1, ps, t =>
    if ps.isEmpty then t.isZero
    else rootSum ps == t.root && linCheck n (children Form.odd ps) t.odd &&
      linCheck n (children Form.even ps) t.even

theorem linCheck_sound : ∀ (n : ℕ) (ps : List (ℤ × Form)) (t : Form) (x : ℕ → ℚ),
    linCheck n ps t = true → wsum x ps = t.eval x := by
  intro n
  induction n with
  | zero =>
    intro ps t x h
    simp only [linCheck, Bool.and_eq_true, List.isEmpty_iff] at h
    rw [h.1, Form.eval_of_isZero x t h.2]; rfl
  | succ n ih =>
    intro ps t x h
    simp only [linCheck] at h
    split at h
    · next he =>
      rw [List.isEmpty_iff.mp he, Form.eval_of_isZero x t h]; rfl
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      rw [wsum_split, Form.eval_split x t, h.1.1, ih _ _ _ h.1.2, ih _ _ _ h.2]

def pairs (rows : Array Row) : Weights → List (ℤ × Form)
  | [] => []
  | (i, w) :: ws => (w, (sourceRow rows i).form) :: pairs rows ws

theorem wsum_pairs_nonpos (rows : Array Row) (active : ℕ → Bool) (ws : Weights) (x : ℕ → ℚ)
    (input : ∀ i, active i = true → (sourceRow rows i).Holds x)
    (hw : valid rows active ws = true) : wsum x (pairs rows ws) ≤ 0 := by
  induction ws with
  | nil => simp [pairs, wsum]
  | cons head tail ih =>
    rcases head with ⟨i, w⟩
    simp only [valid, List.all_cons, Bool.and_eq_true] at hw
    simp only [pairs, wsum]
    have hrow := (sourceRow rows i).scale_nonpos x w (input i hw.1.1) hw.1.2
    rw [Form.eval_scale] at hrow
    exact add_nonpos hrow (ih hw.2)

/-- A certified positive combination of active rows is infeasible. -/
theorem checked_lin (rows : Array Row) (active : ℕ → Bool) (ws : Weights) (c : ℤ) (x : ℕ → ℚ)
    (hx : x 0 = 1) (input : ∀ i, active i = true → (sourceRow rows i).Holds x) (hc : 0 < c)
    (hv : valid rows active ws = true)
    (hl : linCheck 64 (pairs rows ws) (.node c .zero .zero) = true) : False := by
  have h1 := wsum_pairs_nonpos rows active ws x input hv
  rw [linCheck_sound 64 _ _ x hl] at h1
  simp [Form.eval, hx] at h1
  exact (not_lt_of_ge h1) hc

theorem pairs_append (rows : Array Row) (a b : Weights) :
    pairs rows (a ++ b) = pairs rows a ++ pairs rows b := by
  induction a with
  | nil => rfl
  | cons hd tl ih => rcases hd with ⟨i, w⟩; simp [pairs, ih]

theorem valid_append (rows : Array Row) (act : ℕ → Bool) (a b : Weights) :
    valid rows act (a ++ b) = (valid rows act a && valid rows act b) := by
  simp [valid, List.all_append]

theorem valid_mono (rows : Array Row) {a b : ℕ → Bool} (hab : ∀ i, a i = true → b i = true)
    (ws : Weights) (h : valid rows a ws = true) : valid rows b ws = true := by
  induction ws with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨i, w⟩
    simp only [valid, List.all_cons, Bool.and_eq_true] at h ⊢
    exact ⟨⟨hab i h.1.1, h.1.2⟩, ih h.2⟩

/-- `checked_lin` with the row lookups of the weighted pairs resolved in advance. -/
theorem checked_lin2 (rows : Array Row) (active : ℕ → Bool) (ws : Weights)
    (ps : List (ℤ × Form)) (c : ℤ) (x : ℕ → ℚ) (hx : x 0 = 1)
    (input : ∀ i, active i = true → (sourceRow rows i).Holds x) (hc : 0 < c)
    (hv : valid rows active ws = true) (hp : pairs rows ws = ps)
    (hl : linCheck 64 ps (.node c .zero .zero) = true) : False := by
  subst hp
  exact checked_lin rows active ws c x hx input hc hv hl

def linCheckGe : ℕ → List (ℤ × Form) → ℤ → Bool
  | 0, ps, c => ps.isEmpty && decide (c ≤ 0)
  | n + 1, ps, c =>
    if ps.isEmpty then decide (c ≤ 0)
    else decide (c ≤ rootSum ps) && linCheck n (children Form.odd ps) .zero &&
      linCheck n (children Form.even ps) .zero

theorem linCheckGe_zero_of_children (x : ℕ → ℚ) (ps : List (ℤ × Form)) (n : ℕ)
    (hodd : linCheck n (children Form.odd ps) .zero = true)
    (heven : linCheck n (children Form.even ps) .zero = true) :
    wsum x ps = (rootSum ps : ℚ) * x 0 := by
  rw [wsum_split]
  have ho := linCheck_sound n _ .zero (fun i => x (2 * i + 1)) hodd
  have he := linCheck_sound n _ .zero (fun i => x (2 * i + 2)) heven
  rw [ho, he]
  simp [Form.eval]

theorem linCheckGe_sound : ∀ (n : ℕ) (ps : List (ℤ × Form)) (c : ℤ) (x : ℕ → ℚ),
    0 ≤ x 0 → linCheckGe n ps c = true → (c : ℚ) * x 0 ≤ wsum x ps := by
  intro n
  induction n with
  | zero =>
    intro ps c x hx h
    simp only [linCheckGe, Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at h
    rw [h.1]; simp [wsum]
    have hc : (c : ℚ) ≤ 0 := by exact_mod_cast h.2
    nlinarith
  | succ n ih =>
    intro ps c x hx h
    simp only [linCheckGe] at h
    split at h
    · next he =>
      rw [List.isEmpty_iff.mp he]
      simp only [wsum]
      have hc : (c : ℚ) ≤ 0 := by exact_mod_cast of_decide_eq_true h
      nlinarith
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have hz := linCheckGe_zero_of_children x ps n h.1.2 h.2
      have hroot : (c : ℚ) ≤ (rootSum ps : ℚ) := by exact_mod_cast h.1.1
      rw [hz]
      exact mul_le_mul_of_nonneg_right hroot hx

theorem checked_lin2_ge (rows : Array Row) (active : ℕ → Bool) (ws : Weights)
    (ps : List (ℤ × Form)) (c : ℤ) (x : ℕ → ℚ) (hx : x 0 = 1)
    (input : ∀ i, active i = true → (sourceRow rows i).Holds x) (hc : 0 < c)
    (hv : valid rows active ws = true) (hp : pairs rows ws = ps)
    (hl : linCheckGe 64 ps c = true) : False := by
  subst hp
  have h1 := wsum_pairs_nonpos rows active ws x input hv
  have hx0 : (0 : ℚ) ≤ x 0 := hx ▸ zero_le_one
  have h2 := linCheckGe_sound 64 _ c x hx0 hl
  rw [hx, mul_one] at h2
  exact not_lt_of_ge (le_trans h2 h1) (by exact_mod_cast hc)

def Form.beq : Form → Form → Bool
  | .zero, .zero => true
  | .node a l r, .node b l' r' => a == b && Form.beq l l' && Form.beq r r'
  | _, _ => false

theorem Form.eq_of_beq : ∀ a b : Form, Form.beq a b = true → a = b := by
  intro a
  induction a with
  | zero => intro b h; cases b <;> simp_all [Form.beq]
  | node c l r ihl ihr =>
    intro b h
    cases b with
    | zero => simp [Form.beq] at h
    | node d l' r' =>
      simp only [Form.beq, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1.1, ihl _ h.1.2, ihr _ h.2]

/-- One ordered pass over the row list checks a whole weight list: every listed row is active,
carries a valid weight, and its form is the one recorded in `qs`. Indices must increase. -/
def scanOk (active : ℕ → Bool) : List Row → ℕ → Weights → List (ℤ × Form) → Bool
  | _, _, [], [] => true
  | r :: rs, k, (i, w) :: ws, (w', f) :: qs =>
    if i == k then
      (active i && r.validWeight w && w == w' && Form.beq r.form f) && scanOk active rs (k + 1) ws qs
    else scanOk active rs (k + 1) ((i, w) :: ws) ((w', f) :: qs)
  | _, _, _, _ => false

theorem scanOk_sound (active : ℕ → Bool) (L : List Row) :
    ∀ (l : List Row) (k : ℕ) (ws : Weights) (qs : List (ℤ × Form)), l = L.drop k →
    scanOk active l k ws qs = true →
      ws.all (fun (i, w) => active i && ((L[i]?).getD default).validWeight w) = true ∧
      ws.map (fun (i, w) => (w, ((L[i]?).getD default).form)) = qs := by
  intro l
  induction l with
  | nil =>
    intro k ws qs _ h
    cases ws <;> cases qs <;> simp_all [scanOk]
  | cons r rs ih =>
    intro k ws qs hl h
    have hk : L[k]? = some r := by
      have := congrArg (fun l => l[0]?) hl
      simpa [List.getElem?_drop] using this.symm
    have hrs : rs = L.drop (k + 1) := by
      have := congrArg List.tail hl
      simpa [List.tail_drop] using this
    cases ws with
    | nil => cases qs <;> simp_all [scanOk]
    | cons e ws =>
      rcases e with ⟨i, w⟩
      cases qs with
      | nil => simp [scanOk] at h
      | cons q qs =>
        rcases q with ⟨w', f⟩
        simp only [scanOk] at h
        split at h
        · next hik =>
          have hik : i = k := by simpa using hik
          subst hik
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          obtain ⟨⟨⟨⟨ha, hv⟩, hw⟩, hf⟩, hrest⟩ := h
          obtain ⟨ih1, ih2⟩ := ih (i + 1) ws qs hrs hrest
          refine ⟨?_, ?_⟩
          · simp only [List.all_cons, hk, Option.getD_some, ha, hv, Bool.and_self, Bool.true_and]
            exact ih1
          · simp only [List.map_cons, hk, Option.getD_some, Form.eq_of_beq _ _ hf, hw, ih2]
        · exact ih (k + 1) _ _ hrs h

theorem scan_valid_pairs (rows : Array Row) (active : ℕ → Bool) (ws : Weights)
    (qs : List (ℤ × Form)) (h : scanOk active rows.toList 0 ws qs = true) :
    valid rows active ws = true ∧ pairs rows ws = qs := by
  obtain ⟨h1, h2⟩ := scanOk_sound active rows.toList rows.toList 0 ws qs (by simp) h
  have hs : ∀ i, sourceRow rows i = (rows.toList[i]?).getD default := by
    intro i; simp [sourceRow]
  constructor
  · simpa [valid, hs] using h1
  · rw [← h2]
    clear h1 h2 h
    induction ws with
    | nil => rfl
    | cons e ws ih => rcases e with ⟨i, w⟩; simp [pairs, hs, ih]



end ProximityPrize.SubmissionBinaryLower.BetaKernel

end Merged_BetaKernel

-- merged module BetaKernel_j0
section Merged_BetaKernel_j0
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel
namespace RowTable
local notation "n" => Form.node
local notation "z" => Form.zero
def r0 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z) z) z), .le⟩
def r1 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z))) z) z) z), .le⟩
def r2 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)))))), .le⟩
def r3 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z)) z), .le⟩
def r4 : Row := ⟨(n 0 (n 0 (n 0 (n (-1) z z) z) z) z), .le⟩
def r5 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z) z) z))), .le⟩
def r6 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z))) z), .le⟩
def r7 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z))) z) z), .le⟩
def r8 : Row := ⟨(n 0 (n 0 z (n (-1) z z)) z), .le⟩
def r9 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))))), .le⟩
def r10 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))) z) z) z)), .le⟩
def r11 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)) z))) z), .le⟩
def r12 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z))) z)), .le⟩
def r13 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z))) z), .le⟩
def r14 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z) z)) z), .le⟩
def r15 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z) z) z)), .le⟩
def r16 : Row := ⟨(n 0 z (n 0 (n 0 (n (-1) z z) z) z)), .le⟩
def r17 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z) z)))), .le⟩
def r18 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z) z)) z), .le⟩
def r19 : Row := ⟨(n 0 (n (-1) z z) z), .le⟩
def r20 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z) z) z)) z), .le⟩
def r21 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z) z)))), .le⟩
def r22 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z) z) z) z) z), .le⟩
def r23 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z))), .le⟩
def r24 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z))) z) z) z), .le⟩
def r25 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z) z) z))), .le⟩
def r26 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z), .le⟩
def r27 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z) z) z), .le⟩
def r28 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z) z) z) z), .le⟩
def r29 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z)) z) z), .le⟩
def r30 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z)) z) z), .le⟩
def r31 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z) z))) z), .le⟩
def r32 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)) z))), .le⟩
def r33 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z) z) z), .le⟩
def r34 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z))))), .le⟩
def r35 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)))), .le⟩
def r36 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z))) z) z) z), .le⟩
def r37 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n (-1) z z))) z)) z)) z) z), .le⟩
def r38 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))))) z)), .le⟩
def r39 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z))), .le⟩
def r40 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z) z), .le⟩
def r41 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) z) z) z), .le⟩
def r42 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))) z)), .le⟩
def r43 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) z)) z), .le⟩
def r44 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z))), .le⟩
def r45 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))) z)) z)), .le⟩
def r46 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z), .le⟩
def r47 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z))) z), .le⟩
def r48 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z))) z)), .le⟩
def r49 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)), .le⟩
def r50 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z) z)), .le⟩
def r51 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)) z) z), .le⟩
def r52 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)))) z) z), .le⟩
def r53 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z) z) z), .le⟩
def r54 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) z) z)), .le⟩
def r55 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))), .le⟩
def r56 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z) z), .le⟩
def r57 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z), .le⟩
def r58 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z))), .le⟩
def r59 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z))) z) z), .le⟩
def r60 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z))) z), .le⟩
def r61 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z)) z) z) z), .le⟩
def r62 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z))))) z) z) z), .le⟩
def r63 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z))) z) z), .le⟩
def r64 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z))) z) z) z), .le⟩
def r65 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n (-1) z z))) z)) z)))), .le⟩
def r66 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))))) z) z), .le⟩
def r67 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z)) z) z), .le⟩
def r68 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z) z))) z), .le⟩
def r69 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z)))), .le⟩
def r70 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z) z) z), .le⟩
def r71 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))))))), .le⟩
def r72 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z)))), .le⟩
def r73 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)) z) z), .le⟩
def r74 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))) z)) z), .le⟩
def r75 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z)) z) z)), .le⟩
def r76 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z))) z), .le⟩
def r77 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z) z) z) z)), .le⟩
def r78 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)) z) z) z)), .le⟩
def r79 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z) z) z)), .le⟩
def r80 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z))))) z) z)), .le⟩
def r81 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z) z) z) z), .le⟩
def r82 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n (-1) z z))) z))) z)) z), .le⟩
def r83 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n (-1) z z))) z))), .le⟩
def r84 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n (-1) z z))) z))) z) z)), .le⟩
def r85 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z), .le⟩
def r86 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z)) z), .le⟩
def r87 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)), .le⟩
def r88 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) z))), .le⟩
def r89 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z) z)) z), .le⟩
def r90 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z)), .le⟩
def r91 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z)) z), .le⟩
def r92 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z)))) z)), .le⟩
def r93 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z) z) z), .le⟩
def r94 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))), .le⟩
def r95 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z)) z) z), .le⟩
def r96 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z) z), .le⟩
def r97 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z) z)) z), .le⟩
def r98 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z) z) z) z) z), .le⟩
def r99 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z)), .le⟩
def r100 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z))) z) z)) z), .le⟩
def r101 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z))))) z), .le⟩
def r102 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z) z), .le⟩
def r103 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z) z)), .le⟩
def r104 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z))) z) z), .le⟩
def r105 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z)) z)), .le⟩
def r106 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)) z)) z) z), .le⟩
def r107 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))))) z) z), .le⟩
def r108 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z) z) z) z) z), .le⟩
def r109 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z), .le⟩
def r110 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) z) z) z), .le⟩
def r111 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))))) z) z), .le⟩
def r112 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)), .le⟩
def r113 : Row := ⟨(n 0 z (n 0 (n (-1) z z) z)), .le⟩
def r114 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z) z)) z), .le⟩
def r115 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))))) z), .le⟩
def r116 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z)))))) z) z), .le⟩
def r117 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))) z)))), .le⟩
def r118 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)) z)) z), .le⟩
def r119 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n (-1) z z))) z))) z), .le⟩
def r120 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z))) z), .le⟩
def r121 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)) z)) z), .le⟩
def r122 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z) z) z) z)), .le⟩
def r123 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z) z)) z), .le⟩
def r124 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z)) z) z), .le⟩
def r125 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z)))) z)) z), .le⟩
def r126 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z) z)), .le⟩
def r127 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))) z) z), .le⟩
def r128 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z))))), .le⟩
def r129 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)) z) z) z), .le⟩
def r130 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))))) z)), .le⟩
def r131 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z)) z)) z), .le⟩
def r132 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z) z) z) z), .le⟩
def r133 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z))))), .le⟩
def r134 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z) z) z)) z), .le⟩
def r135 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z))) z)) z)), .le⟩
def r136 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n (-1) z z))) z))) z) z), .le⟩
def r137 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z) z) z) z) z), .le⟩
def r138 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z)) z), .le⟩
def r139 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z)) z), .le⟩
def r140 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z) z) z) z), .le⟩
def r141 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))))) z), .le⟩
def r142 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n (-1) z z))) z)))))), .le⟩
def r143 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z)), .le⟩
def r144 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z))) z) z), .le⟩
def r145 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z))), .le⟩
def r146 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z))))))), .le⟩
def r147 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z)) z)), .le⟩
def r148 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z)) z) z) z), .le⟩
def r149 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z))) z), .le⟩
def r150 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z))) z), .le⟩
def r151 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z))) z), .le⟩
def r152 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z) z))), .le⟩
def r153 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z)))) z), .le⟩
def r154 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)))) z), .le⟩
def r155 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z), .le⟩
def r156 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)))) z), .le⟩
def r157 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z))) z), .le⟩
def r158 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z)))))) z), .le⟩
def r159 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z))) z), .le⟩
def r160 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z)) z))), .le⟩
def r161 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))))) z), .le⟩
def r162 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n (-1) z z))) z))))), .le⟩
def r163 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z))) z))), .le⟩
def r164 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z))))))), .le⟩
def r165 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)) z)) z)), .le⟩
def r166 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))))), .le⟩
def r167 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z) z)) z)), .le⟩
def r168 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z) z)) z)), .le⟩
def r169 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z)) z)) z), .le⟩
def r170 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n (-1) z z))) z)))) z) z), .le⟩
def r171 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z))) z) z))), .le⟩
def r172 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z) z) z) z) z), .le⟩
def r173 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))) z), .le⟩
def r174 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z) z), .le⟩
def r175 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z)))), .le⟩
def r176 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z))) z) z)), .le⟩
def r177 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z) z)) z) z), .le⟩
def r178 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z) z) z) z), .le⟩
def r179 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)))) z) z), .le⟩
def r180 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z) z))), .le⟩
def r181 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))) z)), .le⟩
def r182 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z)) z) z), .le⟩
def r183 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z)), .le⟩
def r184 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z) z) z) z)), .le⟩
def r185 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))) z))), .le⟩
def r186 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n (-1) z z))) z)) z) z) z) z), .le⟩
def r187 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z) z) z), .le⟩
def r188 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z)) z)) z), .le⟩
def r189 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z)) z) z), .le⟩
def r190 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z) z) z)), .le⟩
def r191 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z))) z), .le⟩
def r192 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z) z) z), .le⟩
def r193 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z))))), .le⟩
def r194 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z) z))) z), .le⟩
def r195 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z))))), .le⟩
def r196 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z) z) z)), .le⟩
def r197 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z) z), .le⟩
def r198 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z))) z)), .le⟩
def r199 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z)))), .le⟩
def r200 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n (-1) z z))) z)) z) z))), .le⟩
def r201 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))) z), .le⟩
def r202 : Row := ⟨(n 0 (n 0 z (n 0 (n (-1) z z) z)) z), .le⟩
def r203 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n (-1) z z))) z)) z) z)) z), .le⟩
def r204 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))) z)) z) z), .le⟩
def r205 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z), .le⟩
def r206 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)) z), .le⟩
def r207 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z))) z)), .le⟩
def r208 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n (-1) z z))) z)))), .le⟩
def r209 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z) z) z) z) z), .le⟩
def r210 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z)))) z), .le⟩
def r211 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) z) z), .le⟩
def r212 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))))))), .le⟩
def r213 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z)))))), .le⟩
def r214 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z) z)) z)), .le⟩
def r215 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z)))) z), .le⟩
def r216 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z))), .le⟩
def r217 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))) z) z), .le⟩
def r218 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z) z)) z) z), .le⟩
def r219 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z)))) z) z), .le⟩
def r220 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)) z) z)), .le⟩
def r221 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z) z) z) z), .le⟩
def r222 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)))) z), .le⟩
def r223 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z) z)) z) z), .le⟩
def r224 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n (-1) z z))) z)) z)) z)), .le⟩
def r225 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z)))))) z)) z), .le⟩
def r226 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z) z)) z), .le⟩
def r227 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)))) z) z), .le⟩
def r228 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z) z) z) z), .le⟩
def r229 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z))), .le⟩
def r230 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n (-1) z z))) z)) z) z)), .le⟩
def r231 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z)) z) z)), .le⟩
def r232 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z)) z), .le⟩
def r233 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) z))) z), .le⟩
def r234 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z)))), .le⟩
def r235 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z) z) z) z)), .le⟩
def r236 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z)))) z), .le⟩
def r237 : Row := ⟨(n 0 z (n 0 z (n 0 (n (-1) z z) z))), .le⟩
def r238 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))) z))), .le⟩
def r239 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z))))) z), .le⟩
def r240 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z) z) z) z)), .le⟩
def r241 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z), .le⟩
def r242 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)) z) z) z), .le⟩
def r243 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) z)) z), .le⟩
def r244 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n (-1) z z))) z)) z)) z), .le⟩
def r245 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z) z) z))), .le⟩
def r246 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)) z)), .le⟩
def r247 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z))) z)), .le⟩
def r248 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z)) z))), .le⟩
def r249 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z) z)) z) z), .le⟩
def r250 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z)) z) z), .le⟩
def r251 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z), .le⟩
def r252 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))), .le⟩
def r253 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z)), .le⟩
def r254 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z))) z) z)), .le⟩
def r255 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z) z))), .le⟩
def r256 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z))))))) z), .le⟩
def r257 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z) z) z)), .le⟩
def r258 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z))) z)) z), .le⟩
def r259 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z) z)))), .le⟩
def r260 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z)))), .le⟩
def r261 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z))) z) z), .le⟩
def r262 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z)) z)) z), .le⟩
def r263 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z)) z) z) z), .le⟩
def r264 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z) z) z) z), .le⟩
def r265 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n (-1) z z))) z))))) z), .le⟩
def r266 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z))), .le⟩
def r267 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z)) z), .le⟩
def r268 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n (-1) z z))) z)))) z)), .le⟩
def r269 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)) z) z))), .le⟩
def r270 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z)), .le⟩
def r271 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n (-1) z z))) z)) z), .le⟩
def r272 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z)) z) z) z), .le⟩
def r273 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))) z) z)), .le⟩
def r274 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z) z), .le⟩
def r275 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z)))))) z)), .le⟩
def r276 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z)))), .le⟩
def r277 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))) z)) z), .le⟩
def r278 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 z (n (-1) z z))) z)), .le⟩
def r279 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z)) z)), .le⟩
def r280 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)) z), .le⟩
def r281 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z), .le⟩
def r282 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z) z) z)), .le⟩
def r283 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z)) z)), .le⟩
def r284 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z) z))), .le⟩
def r285 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z))) z))), .le⟩
def r286 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z) z)), .le⟩
def r287 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z))) z)) z), .le⟩
def r288 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z) z) z)) z), .le⟩
def r289 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)))), .le⟩
def r290 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n (-1) z z))) z)) z))), .le⟩
def r291 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)) z) z)) z), .le⟩
def r292 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z)) z)), .le⟩
def r293 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z)) z), .le⟩
def r294 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z))) z) z)), .le⟩
def r295 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z))) z) z), .le⟩
def r296 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z) z) z), .le⟩
def r297 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)))))), .le⟩
def r298 : Row := ⟨(n 0 (n 0 z (n 0 z (n (-1) z z))) z), .le⟩
def r299 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z)))))))) z), .le⟩
def r300 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z)) z)), .le⟩
def r301 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) z) z)) z), .le⟩
def r302 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z) z) z)) z), .le⟩
def r303 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z))) z), .le⟩
def r304 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))))) z), .le⟩
def r305 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z))))), .le⟩
def r306 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))))) z), .le⟩
def r307 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n (-1) z z))) z)) z) z) z)), .le⟩
def r308 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z)) z) z), .le⟩
def r309 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) z) z) z)), .le⟩
def r310 : Row := ⟨(n 0 z (n (-1) z z)), .le⟩
def r311 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z))) z))) z), .le⟩
def r312 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z) z) z), .le⟩
def r313 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z))) z) z), .le⟩
def r314 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)))) z)), .le⟩
def r315 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)))) z) z), .le⟩
def r316 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z))), .le⟩
def r317 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z)) z))), .le⟩
def r318 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z)) z), .le⟩
def r319 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n (-1) z z))) z)) z)), .le⟩
def r320 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z)) z)) z), .le⟩
def r321 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z))) z)), .le⟩
def r322 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z) z))), .le⟩
def r323 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z) z), .le⟩
def r324 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z)))), .le⟩
def r325 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))))), .le⟩
def r326 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z)) z)), .le⟩
def r327 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z)))), .le⟩
def r328 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z)) z), .le⟩
def r329 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z) z) z) z) z), .le⟩
def r330 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z) z), .le⟩
def r331 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z)) z))), .le⟩
def r332 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z))), .le⟩
def r333 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z), .le⟩
def r334 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z))))), .le⟩
def r335 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) z), .le⟩
def r336 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z)), .le⟩
def r337 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z)) z), .le⟩
def r338 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z))) z), .le⟩
def r339 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))) z) z) z), .le⟩
def r340 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z) z) z))), .le⟩
def r341 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z) z) z)) z), .le⟩
def r342 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))) z))) z), .le⟩
def r343 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z) z))), .le⟩
def r344 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z) z)) z), .le⟩
def r345 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z))))), .le⟩
def r346 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z))) z)), .le⟩
def r347 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z) z) z)), .le⟩
def r348 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z)))))) z))), .le⟩
def r349 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z)))))) z), .le⟩
def r350 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z)) z) z)), .le⟩
def r351 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z))), .le⟩
def r352 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z))) z), .le⟩
def r353 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z)) z) z), .le⟩
def r354 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z)) z))), .le⟩
def r355 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z))) z) z), .le⟩
def r356 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z), .le⟩
def r357 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z) z)) z), .le⟩
def r358 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z) z), .le⟩
def r359 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)))), .le⟩
def r360 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)))) z), .le⟩
def r361 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) z)) z) z), .le⟩
def r362 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z))) z) z), .le⟩
def r363 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z) z)) z)), .le⟩
def r364 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z) z)) z) z), .le⟩
def r365 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z))) z)) z) z), .le⟩
def r366 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n (-1) z z))) z)))) z), .le⟩
def r367 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z)) z) z) z), .le⟩
def r368 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z) z) z)) z), .le⟩
def r369 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z)))) z) z)), .le⟩
def r370 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z))) z) z), .le⟩
def r371 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z))))) z) z), .le⟩
def r372 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)))))), .le⟩
def r373 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z), .le⟩
def r374 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z))))) z)) z), .le⟩
def r375 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z)), .le⟩
def r376 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z)))))), .le⟩
def r377 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z)) z)) z), .le⟩
def r378 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z))))) z), .le⟩
def r379 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))))) z)), .le⟩
def r380 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z))) z))), .le⟩
def r381 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)) z)))), .le⟩
def r382 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z))))) z), .le⟩
def r383 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)))) z)), .le⟩
def r384 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z))) z) z), .le⟩
def r385 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z)), .le⟩
def r386 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z))) z)) z), .le⟩
def r387 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z) z) z) z), .le⟩
def r388 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z) z)) z)), .le⟩
def r389 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z)))), .le⟩
def r390 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) z)))), .le⟩
def r391 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z)) z))), .le⟩
def r392 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z) z), .le⟩
def r393 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z) z) z)), .le⟩
def r394 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z) z) z) z), .le⟩
def r395 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))) z) z) z) z), .le⟩
def r396 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z))) z)) z), .le⟩
def r397 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z))) z) z) z) z), .le⟩
def r398 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z) z))), .le⟩
def r399 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z))) z), .le⟩
def r400 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z) z)) z) z), .le⟩
def r401 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n (-1) z z))) z))) z) z) z), .le⟩
def r402 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z) z))) z), .le⟩
def r403 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z))))) z)), .le⟩
def r404 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) z) z)), .le⟩
def r405 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z)) z) z)), .le⟩
def r406 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z) z), .le⟩
def r407 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z)) z) z) z), .le⟩
def r408 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z)))), .le⟩
def r409 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z))) z)), .le⟩
def r410 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z)) z)) z), .le⟩
def r411 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z))), .le⟩
def r412 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z) z) z) z), .le⟩
def r413 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z), .le⟩
def r414 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z))) z), .le⟩
def r415 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)), .le⟩
def r416 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z) z) z)), .le⟩
def r417 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z))), .le⟩
def r418 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z)))) z), .le⟩
def r419 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z)), .le⟩
def r420 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z) z) z))), .le⟩
def r421 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z)) z)), .le⟩
def r422 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z)) z) z) z), .le⟩
def r423 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z) z) z), .le⟩
def r424 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)))) z), .le⟩
def r425 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z) z))) z), .le⟩
def r426 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z)) z), .le⟩
def r427 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n (-1) z z))) z)) z) z) z), .le⟩
def r428 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)) z) z) z) z), .le⟩
def r429 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z)) z) z), .le⟩
def r430 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z) z)), .le⟩
def r431 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z)) z) z), .le⟩
def r432 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z))))), .le⟩
def r433 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z) z) z), .le⟩
def r434 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z), .le⟩
def r435 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z))), .le⟩
def r436 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n (-1) z z))) z)) z) z), .le⟩
def r437 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) z) z) z) z), .le⟩
def r438 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n (-1) z z))) z))) z))), .le⟩
def r439 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z))))) z) z), .le⟩
def r440 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z) z)) z) z), .le⟩
def r441 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z) z)) z), .le⟩
def r442 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))) z) z) z), .le⟩
def r443 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z)))) z) z) z), .le⟩
def r444 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) z) z), .le⟩
def r445 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)))) z)), .le⟩
def r446 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z) z)), .le⟩
def r447 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z) z)))), .le⟩
def r448 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z) z)), .le⟩
def r449 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))) z) z)) z), .le⟩
def r450 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z))))) z), .le⟩
def r451 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z))) z)), .le⟩
def r452 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z) z) z) z)), .le⟩
def r453 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z))) z), .le⟩
def r454 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n (-1) z z))) z)) z))) z), .le⟩
def r455 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z)) z), .le⟩
def r456 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z)))) z), .le⟩
def r457 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z) z)) z)), .le⟩
def r458 : Row := ⟨(n 0 z (n 0 z (n 0 z (n (-1) z z)))), .le⟩
def r459 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z) z)), .le⟩
def r460 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z) z)) z), .le⟩
def r461 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))))))), .le⟩
def r462 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z) z)) z), .le⟩
def r463 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z) z) z) z), .le⟩
def r464 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z) z) z)) z), .le⟩
def r465 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) z) z))), .le⟩
def r466 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z)) z) z)), .le⟩
def r467 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z)))) z))), .le⟩
def r468 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) z), .le⟩
def r469 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z) z))), .le⟩
def r470 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z)))), .le⟩
def r471 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z)))) z), .le⟩
def r472 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z) z))), .le⟩
def r473 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z)) z)), .le⟩
def r474 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) z)), .le⟩
def r475 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z) z)))), .le⟩
def r476 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))) z) z))), .le⟩
def r477 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z)), .le⟩
def r478 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z)))))) z) z) z), .le⟩
def r479 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z)) z) z), .le⟩
def r480 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z)))))) z) z)), .le⟩
def r481 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z)))) z), .le⟩
def r482 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z))) z)), .le⟩
def r483 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z) z))) z), .le⟩
def r484 : Row := ⟨(n 0 (n 0 z (n 0 z (n (-1) z z))) (n 0 z (n 0 z (n 1 z z)))), .le⟩
def r485 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) (n 0 z (n 0 (n 0 (n (-2) z z) z) z))), .le⟩
def r486 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n (-2) z z) z) z) (n 0 (n 0 (n 1 z z) z) z)) (n 0 z (n 0 (n 0 (n (-4) z z) z) z))), .le⟩
def r487 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) (n 0 (n 0 (n 5 z z) z) (n (-8) z z))) (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)), .le⟩
def r488 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) (n 2 z z))) (n 0 z (n 0 (n 0 (n (-1) z z) z) z))), .le⟩
def r489 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) (n 0 (n 0 z (n 0 (n 1 z z) z)) z)), .le⟩
def r490 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) (n 0 (n 0 (n 0 z (n (-2) z z)) z) z)), .le⟩
def r491 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) (n 0 z (n 0 (n (-2) z z) z))) (n 0 (n 0 (n 0 z (n (-4) z z)) z) z)), .le⟩
def r492 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 5 z z)) (n 0 (n (-8) z z) z)) (n 0 z (n 0 (n (-1) z z) z))) (n 0 z (n 0 z (n 0 (n (-1) z z) z)))), .le⟩
def r493 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n (-2) z z)) (n 0 (n 8 z z) z)) (n 0 z (n 0 (n (-1) z z) z))) (n 0 (n 0 (n 0 z (n (-4) z z)) z) (n 0 z (n 0 (n 1 z z) z)))), .le⟩
def r494 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) (n 0 z (n 0 (n 0 z (n 1 z z)) z))), .le⟩
def r495 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) (n 0 z (n 0 z (n 0 z (n (-2) z z))))), .le⟩
def r496 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n (-2) z z))) (n 0 z (n 0 z (n 1 z z)))) (n 0 z (n 0 z (n 0 z (n (-4) z z))))), .le⟩
def r497 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) (n 0 (n 0 z (n (-8) z z)) (n 0 z (n 5 z z)))) (n 0 (n 0 z (n 0 z (n (-1) z z))) z)), .le⟩
def r498 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) (n 0 (n 0 z (n 8 z z)) z)) (n 0 z (n 0 z (n 0 z (n (-4) z z))))), .le⟩
def r499 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 13 z z) z) z) z) z))), .le⟩
def r500 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-7) z z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 20 z z) z) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-3) z z) z) z) z) z))), .le⟩
def r501 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z)), .le⟩
def r502 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z) z)), .le⟩
def r503 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z) z) z), .le⟩
def r504 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-4) z z) z) z)) (n 0 (n 0 (n 0 (n 8 z z) z) z) z)) z)), .le⟩
def r505 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z))), .le⟩
def r506 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-2) z z) z) z))))), .le⟩
def r507 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 6 z z) z) z)) (n 0 z (n 0 (n 0 (n 5 z z) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n (-8) z z) z) z)) z))), .le⟩
def r508 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-2) z z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) (n 0 z (n 0 (n 0 (n 1 z z) z) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-4) z z) z) z))))), .le⟩
def r509 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 2 z z) z) z)) (n 0 z (n 0 (n 0 (n (-1) z z) z) z))))), .le⟩
def r510 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 3 z z) z) z)) (n 0 z (n 0 (n 0 (n 4 z z) z) z)))) z), .le⟩
def r511 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 2 z z) z) z)) (n 0 z (n 0 (n 0 (n 2 z z) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z)), .le⟩
def r512 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z)), .le⟩
def r513 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z)) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-2) z z) z)) z)) z)), .le⟩
def r514 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 6 z z) z)) z) (n 0 (n 0 z (n 0 (n 5 z z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-8) z z) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z))), .le⟩
def r515 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) (n 0 (n 0 z (n 0 (n 1 z z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n (-2) z z) z)) z) z)) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-4) z z) z)) z)) z)), .le⟩
def r516 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 2 z z) z)) z) (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z)), .le⟩
def r517 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 3 z z) z)) z) (n 0 (n 0 z (n 0 (n 4 z z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z)) z), .le⟩
def r518 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 2 z z) z)) z) (n 0 (n 0 z (n 0 (n 2 z z) z)) z)) z) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z))), .le⟩
def r519 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)))), .le⟩
def r520 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-2) z z) z))) z))), .le⟩
def r521 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 5 z z) z))) (n 0 (n 0 z (n 0 (n 6 z z) z)) z))) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z) (n 0 z (n 0 (n 0 z (n 0 (n (-8) z z) z)) z)))), .le⟩
def r522 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-2) z z) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 1 z z) z))) (n 0 (n 0 z (n 0 (n 1 z z) z)) z))) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-4) z z) z))) z))), .le⟩
def r523 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) (n 0 (n 0 z (n 0 (n 2 z z) z)) z)))), .le⟩
def r524 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 4 z z) z))) (n 0 (n 0 z (n 0 (n 3 z z) z)) z))) z), .le⟩
def r525 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 2 z z) z))) (n 0 (n 0 z (n 0 (n 2 z z) z)) z))) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z) z)), .le⟩
def r526 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 1 z z) z)))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) z)), .le⟩
def r527 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z))))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-2) z z)) z) z) z) z)), .le⟩
def r528 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 5 z z)) z) z) (n 0 z (n 0 z (n 0 (n 6 z z) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-8) z z) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))))), .le⟩
def r529 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) (n 0 z (n 0 z (n 0 (n 1 z z) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n (-2) z z) z))))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-4) z z)) z) z) z) z)), .le⟩
def r530 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) (n 0 z (n 0 z (n 0 (n 2 z z) z)))) z)), .le⟩
def r531 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 2 z z)) z) z) (n 0 z (n 0 z (n 0 (n 1 z z) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 1 z z) z)))))), .eq⟩
def r532 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z))), .le⟩
def r533 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-2) z z)) z) z)))), .le⟩
def r534 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 6 z z)) z) z) (n 0 (n 0 (n 0 z (n 5 z z)) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n (-8) z z)) z) z) z))), .le⟩
def r535 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-2) z z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) (n 0 (n 0 (n 0 z (n 1 z z)) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-4) z z)) z) z)))), .le⟩
def r536 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z))) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 2 z z)) z) z) (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)))), .le⟩
def r537 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) (n 0 (n 0 (n 0 z (n 2 z z)) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z)) z)), .eq⟩
def r538 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 1 z z)) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z) z)), .le⟩
def r539 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z)) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-2) z z)) z))) z)), .le⟩
def r540 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 6 z z)) z)) (n 0 z (n 0 (n 0 z (n 5 z z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-8) z z)) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z))), .le⟩
def r541 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 1 z z)) z)) (n 0 z (n 0 (n 0 z (n 1 z z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n (-2) z z)) z)) z)) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-4) z z)) z))) z)), .le⟩
def r542 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z))) z) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 2 z z)) z)) (n 0 z (n 0 (n 0 z (n (-1) z z)) z))) z)), .le⟩
def r543 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 1 z z)) z)) (n 0 z (n 0 (n 0 z (n 2 z z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 1 z z)) z)) z))), .eq⟩
def r544 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 1 z z)) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z))))), .le⟩
def r545 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z) z) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n (-2) z z))) z) z))), .le⟩
def r546 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 5 z z))) z) (n 0 z (n 0 (n 0 z (n 6 z z)) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z) (n 0 z (n 0 z (n 0 (n 0 z (n (-8) z z)) z))))), .le⟩
def r547 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-2) z z))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 1 z z))) z) (n 0 z (n 0 (n 0 z (n 1 z z)) z)))) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n (-4) z z))) z) z))), .le⟩
def r548 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 1 z z))) z) (n 0 z (n 0 (n 0 z (n 2 z z)) z)))) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 1 z z))) z) (n 0 z (n 0 (n 0 z (n (-2) z z)) z))))), .le⟩
def r549 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z) (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z)))) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n (-4) z z))) z) (n 0 z (n 0 (n 0 z (n 8 z z)) z))))), .le⟩
def r550 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 2 z z))) z) (n 0 z (n 0 (n 0 z (n 2 z z)) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z) z)), .le⟩
def r551 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 1 z z))) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n (-1) z z))) z)) z)), .le⟩
def r552 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n (-1) z z))) z))) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n (-2) z z)))) z) z)), .le⟩
def r553 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 5 z z)))) (n 0 (n 0 z (n 0 z (n 6 z z))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n (-1) z z))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n (-8) z z))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n (-1) z z))) z)))), .le⟩
def r554 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 1 z z)))) (n 0 (n 0 z (n 0 z (n 1 z z))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n (-2) z z))) z))) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n (-4) z z)))) z) z)), .le⟩
def r555 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 1 z z)))) (n 0 (n 0 z (n 0 z (n 2 z z))) z)) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 1 z z)))) (n 0 (n 0 z (n 0 z (n (-2) z z))) z)) z)), .le⟩
def r556 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n (-1) z z))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n (-1) z z))) z))) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n (-4) z z)))) (n 0 (n 0 z (n 0 z (n 8 z z))) z)) z)), .le⟩
def r557 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 2 z z)))) (n 0 (n 0 z (n 0 z (n 2 z z))) z)) z) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n (-1) z z))) z)))), .le⟩
def r558 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 1 z z)))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z))), .le⟩
def r559 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-2) z z))))))), .le⟩
def r560 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))) (n 0 (n 0 z (n 0 z (n 0 z (n 6 z z)))) (n 0 z (n 0 z (n 0 z (n 5 z z)))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))) (n 0 (n 0 z (n 0 z (n 0 z (n (-8) z z)))) z))), .le⟩
def r561 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-2) z z))))) (n 0 (n 0 z (n 0 z (n 0 z (n 1 z z)))) (n 0 z (n 0 z (n 0 z (n 1 z z)))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-4) z z))))))), .le⟩
def r562 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 2 z z)))) (n 0 z (n 0 z (n 0 z (n 1 z z)))))) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-2) z z)))) (n 0 z (n 0 z (n 0 z (n 1 z z))))))), .le⟩
def r563 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))) (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 8 z z)))) (n 0 z (n 0 z (n 0 z (n (-4) z z))))))), .le⟩
def r564 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 2 z z)))) (n 0 z (n 0 z (n 0 z (n 2 z z)))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))) z)), .le⟩
def r565 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z) z)), .le⟩
def r566 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z)) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-2) z z) z) z) z) z)) z)), .le⟩
def r567 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 6 z z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 5 z z) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-8) z z) z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z))), .le⟩
def r568 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n (-2) z z) z) z) z) z) z)) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-4) z z) z) z) z) z)) z)), .le⟩
def r569 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 2 z z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z)) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-2) z z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z)) z)), .le⟩
def r570 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-3) z z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n (-2) z z) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 8 z z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n (-4) z z) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z) z))), .eq⟩
def r571 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)))), .le⟩
def r572 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-2) z z) z) z) z)) z))), .le⟩
def r573 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 5 z z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 6 z z) z) z) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-8) z z) z) z) z) z)))), .le⟩
def r574 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-2) z z) z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z))) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-4) z z) z) z) z)) z))), .le⟩
def r575 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 2 z z) z) z) z) z))) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n (-2) z z) z) z) z) z)))), .le⟩
def r576 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-2) z z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n (-3) z z) z) z) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-4) z z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 8 z z) z) z) z) z)))), .eq⟩
def r577 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))) z)), .le⟩
def r578 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z) z) z)), .le⟩
def r579 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 5 z z) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 6 z z) z) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-8) z z) z) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))))), .le⟩
def r580 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-2) z z) z) z) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-4) z z) z) z)) z) z) z)), .le⟩
def r581 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 2 z z) z) z) z))) z) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n (-2) z z) z) z) z))) z)), .le⟩
def r582 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n (-3) z z) z) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-4) z z) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 8 z z) z) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z))))), .eq⟩
def r583 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z))), .le⟩
def r584 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)) z) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z)))), .le⟩
def r585 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 6 z z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 5 z z) z) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-8) z z) z) z)) z) z))), .le⟩
def r586 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-4) z z) z) z)) z)))), .le⟩
def r587 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z))) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z)))), .eq⟩
def r588 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)) z) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-4) z z) z) z)) z)))), .le⟩
def r589 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 2 z z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 2 z z) z) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)) z)), .le⟩
def r590 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z) z)), .le⟩
def r591 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z)) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-2) z z) z) z)))) z)), .le⟩
def r592 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 6 z z) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 5 z z) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-8) z z) z) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z))), .le⟩
def r593 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-2) z z) z) z))) z)) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-4) z z) z) z)))) z)), .le⟩
def r594 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z)))) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-2) z z) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z)))) z)), .eq⟩
def r595 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z)) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-4) z z) z) z)))) z)), .le⟩
def r596 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 2 z z) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 2 z z) z) z)))) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z))), .le⟩
def r597 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))))), .le⟩
def r598 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z) z) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-2) z z) z)) z) z) z))), .le⟩
def r599 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 5 z z) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 6 z z) z) z))))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-8) z z) z) z)))))), .le⟩
def r600 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-2) z z) z)) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))))) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-4) z z) z)) z) z) z))), .le⟩
def r601 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))))) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n (-2) z z) z) z)))))), .eq⟩
def r602 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z) z) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-4) z z) z)) z) z) z))), .le⟩
def r603 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 2 z z) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 2 z z) z) z))))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z) z)), .le⟩
def r604 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z)) z)), .le⟩
def r605 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-2) z z) z)) z)) z) z)), .le⟩
def r606 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 5 z z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 6 z z) z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-8) z z) z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z)))), .le⟩
def r607 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-2) z z) z)) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-4) z z) z)) z)) z) z)), .le⟩
def r608 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z)) z) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n (-2) z z) z)) z) z)) z)), .eq⟩
def r609 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 2 z z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 3 z z) z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 4 z z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n (-8) z z) z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z)))), .le⟩
def r610 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-2) z z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n (-2) z z) z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-4) z z) z)) z)) z) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z)))), .le⟩
def r611 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z))), .le⟩
def r612 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z))) z) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-2) z z) z)) z))))), .le⟩
def r613 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 6 z z) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 5 z z) z)) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-8) z z) z)) z)) z))), .le⟩
def r614 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-2) z z) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-4) z z) z)) z))))), .le⟩
def r615 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z)))) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-2) z z) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z))))), .eq⟩
def r616 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 3 z z) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 2 z z) z)) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-8) z z) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 4 z z) z)) z))))), .le⟩
def r617 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-2) z z) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n (-2) z z) z)) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-4) z z) z)) z))))), .le⟩
def r618 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 1 z z) z))) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z) z) z)), .le⟩
def r619 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z) z)) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-2) z z) z))) z)) z)), .le⟩
def r620 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 6 z z) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 5 z z) z))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-8) z z) z))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z) z))), .le⟩
def r621 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 1 z z) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 1 z z) z))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-2) z z) z))) z) z)) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-4) z z) z))) z)) z)), .le⟩
def r622 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 1 z z) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 1 z z) z))) z)) z) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-2) z z) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 1 z z) z))) z)) z)), .eq⟩
def r623 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 3 z z) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 2 z z) z))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 1 z z) z))) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-8) z z) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 4 z z) z))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z) z))), .le⟩
def r624 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-2) z z) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n (-2) z z) z))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z) z)) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-4) z z) z))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 1 z z) z))) z) z))), .le⟩
def r625 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 13 z z)) z) z))) z) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z))))), .le⟩
def r626 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-7) z z)) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 20 z z)) z) z))))), .le⟩
def r627 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 2 z z)) z) z))))), .le⟩
def r628 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 1 z z)) z)) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z) z) z)), .le⟩
def r629 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z) z)) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-2) z z)) z)) z)) z)), .le⟩
def r630 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 1 z z)) z)) z)) z) z), .le⟩
def r631 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-3) z z)) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 8 z z)) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n (-4) z z)) z)) z)) z)), .le⟩
def r632 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 1 z z)) z)) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z)))), .le⟩
def r633 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z))) z) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-2) z z)) z))) z))), .le⟩
def r634 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 5 z z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 3 z z)) z)) z))) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z))) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-8) z z)) z)) z)))), .le⟩
def r635 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-2) z z)) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 1 z z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z))) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-4) z z)) z))) z))), .le⟩
def r636 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 2 z z)) z)) z)))), .le⟩
def r637 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 4 z z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 1 z z)) z)) z))) z), .le⟩
def r638 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 2 z z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 1 z z)) z)) z))) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z))) z) z)), .le⟩
def r639 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 1 z z)) z)))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z)))) z)), .le⟩
def r640 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z))))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-2) z z))) z) z) z) z)), .le⟩
def r641 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 5 z z))) z) z) (n 0 z (n 0 z (n 0 (n 0 z (n 3 z z)) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-8) z z)) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z)))))), .le⟩
def r642 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 1 z z))) z) z) (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-2) z z)) z))))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-4) z z))) z) z) z) z)), .le⟩
def r643 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z) (n 0 z (n 0 z (n 0 (n 0 z (n 2 z z)) z)))) z)), .le⟩
def r644 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 4 z z))) z) z) (n 0 z (n 0 z (n 0 (n 0 z (n 1 z z)) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z))))) z), .le⟩
def r645 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 2 z z))) z) z) (n 0 z (n 0 z (n 0 (n 0 z (n 1 z z)) z)))) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z)))))), .le⟩
def r646 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 1 z z))) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z) z))), .le⟩
def r647 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z)) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n (-2) z z))) z) z)))), .le⟩
def r648 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 3 z z))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 5 z z))) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-8) z z))) z) z) z))), .le⟩
def r649 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n (-2) z z))) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 1 z z))) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n (-4) z z))) z) z)))), .le⟩
def r650 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z))) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 2 z z))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z)))), .le⟩
def r651 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 1 z z))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 4 z z))) z) z))) z), .le⟩
def r652 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 1 z z))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 2 z z))) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z)) z)), .le⟩
def r653 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 1 z z))) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n (-1) z z))) z)) z) z)), .le⟩
def r654 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n (-1) z z))) z)) z)) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n (-2) z z))) z))) z)), .le⟩
def r655 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 3 z z))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 5 z z))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n (-1) z z))) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n (-8) z z))) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n (-1) z z))) z)) z))), .le⟩
def r656 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n (-1) z z))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 1 z z))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n (-2) z z))) z)) z)) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n (-4) z z))) z))) z)), .le⟩
def r657 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n (-1) z z))) z))) z) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 2 z z))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n (-1) z z))) z))) z)), .le⟩
def r658 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 2 z z))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n (-1) z z))) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 1 z z))) z)) z))), .eq⟩
def r659 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 1 z z))) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n (-1) z z))) z))))), .le⟩
def r660 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z) z) z) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n (-2) z z)))) z) z))), .le⟩
def r661 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 5 z z)))) z) (n 0 z (n 0 (n 0 z (n 0 z (n 3 z z))) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z) z) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n (-8) z z))) z))))), .le⟩
def r662 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n (-2) z z)))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 1 z z)))) z) (n 0 z (n 0 (n 0 z (n 0 z (n (-1) z z))) z)))) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n (-4) z z)))) z) z))), .le⟩
def r663 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z) (n 0 z (n 0 (n 0 z (n 0 z (n 2 z z))) z))))), .le⟩
def r664 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 2 z z)))) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 1 z z)))) z) z) z)), .eq⟩
def r665 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 1 z z)))) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z)) z)), .le⟩
def r666 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z))) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-2) z z))))) z) z)), .le⟩
def r667 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 5 z z))))) (n 0 (n 0 z (n 0 z (n 0 z (n 3 z z)))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-8) z z)))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z)))), .le⟩
def r668 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 1 z z))))) (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-2) z z)))) z))) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-4) z z))))) z) z)), .le⟩
def r669 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))) (n 0 (n 0 z (n 0 z (n 0 z (n 2 z z)))) z)) z)), .le⟩
def r670 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 2 z z))))) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 1 z z)))) z)))), .eq⟩
def r671 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 1 z z))))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))) z))), .le⟩
def r672 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z)))))) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-2) z z)))))))), .le⟩
def r673 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z)))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 3 z z))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 5 z z))))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z)))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-8) z z))))) z))), .le⟩
def r674 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-2) z z)))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 1 z z))))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-4) z z)))))))), .le⟩
def r675 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 2 z z))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 1 z z))))))) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-2) z z))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 1 z z)))))))), .le⟩
def r676 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z)))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-3) z z))))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 8 z z))))) (n 0 z (n 0 z (n 0 z (n 0 z (n (-4) z z)))))))), .le⟩
def r677 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 1 z z))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 2 z z))))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z)))))) z)), .le⟩
def r678 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z) z) z)), .le⟩
def r679 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z) z)) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-2) z z) z) z) z) z) z)) z)), .le⟩
def r680 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 3 z z) z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 5 z z) z) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-8) z z) z) z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z) z))), .le⟩
def r681 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-2) z z) z) z) z) z) z) z)) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-4) z z) z) z) z) z) z)) z)), .le⟩
def r682 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 2 z z) z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z) z)) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-2) z z) z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z) z)) z)), .le⟩
def r683 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-3) z z) z) z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 8 z z) z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n (-4) z z) z) z) z) z) z)) z)), .le⟩
def r684 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 2 z z) z) z) z) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z) z))), .le⟩
def r685 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z)))), .le⟩
def r686 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)) z) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-2) z z) z) z) z) z)) z))), .le⟩
def r687 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 5 z z) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 3 z z) z) z) z) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-8) z z) z) z) z) z) z)))), .le⟩
def r688 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-2) z z) z) z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z))) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-4) z z) z) z) z) z)) z))), .le⟩
def r689 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 2 z z) z) z) z) z) z))) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n (-2) z z) z) z) z) z) z)))), .le⟩
def r690 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-3) z z) z) z) z) z) z))) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-4) z z) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 8 z z) z) z) z) z) z)))), .le⟩
def r691 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 2 z z) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)) z) z)), .le⟩
def r692 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z))) z)), .le⟩
def r693 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-2) z z) z) z) z)) z) z) z)), .le⟩
def r694 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 5 z z) z) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 3 z z) z) z) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-8) z z) z) z) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z))))), .le⟩
def r695 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-2) z z) z) z) z) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-4) z z) z) z) z)) z) z) z)), .le⟩
def r696 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 2 z z) z) z) z) z))) z) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-2) z z) z) z) z) z))) z)), .le⟩
def r697 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-2) z z) z) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-4) z z) z) z) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-4) z z) z) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 8 z z) z) z) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z))))), .eq⟩
def r698 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z) z))), .le⟩
def r699 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z)) z) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-2) z z) z) z) z)) z)))), .le⟩
def r700 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 3 z z) z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 5 z z) z) z) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-8) z z) z) z) z)) z) z))), .le⟩
def r701 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-2) z z) z) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z)) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-4) z z) z) z) z)) z)))), .le⟩
def r702 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 2 z z) z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z)) z))) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-2) z z) z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z)) z)))), .le⟩
def r703 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-4) z z) z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-2) z z) z) z) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 8 z z) z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-4) z z) z) z) z)) z)))), .eq⟩
def r704 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))) z) z)), .le⟩
def r705 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))) z)) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-2) z z) z) z) z)))) z)), .le⟩
def r706 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 3 z z) z) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 5 z z) z) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-8) z z) z) z) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))) z))), .le⟩
def r707 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-2) z z) z) z) z))) z)) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-4) z z) z) z) z)))) z)), .le⟩
def r708 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 2 z z) z) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z)))) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-2) z z) z) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z)))) z)), .le⟩
def r709 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-4) z z) z) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-2) z z) z) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 8 z z) z) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-4) z z) z) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z))) z))), .eq⟩
def r710 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)))))), .le⟩
def r711 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z) z) z) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z) z) z))), .le⟩
def r712 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 5 z z) z) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 3 z z) z) z) z))))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-8) z z) z) z) z)))))), .le⟩
def r713 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))))) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-4) z z) z) z)) z) z) z))), .le⟩
def r714 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z))))) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-2) z z) z) z) z)))))), .eq⟩
def r715 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-2) z z) z) z) z))))) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-4) z z) z) z)) z) z) z))), .le⟩
def r716 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 2 z z) z) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z))))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z) z) z)), .le⟩
def r717 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z)) z)), .le⟩
def r718 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z)) z) z)), .le⟩
def r719 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 5 z z) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 3 z z) z) z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-8) z z) z) z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z)))), .le⟩
def r720 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-4) z z) z) z)) z)) z) z)), .le⟩
def r721 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z) z)) z) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z) z)) z)), .eq⟩
def r722 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-4) z z) z) z)) z)) z) z)), .le⟩
def r723 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 2 z z) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z) z)) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z)))), .le⟩
def r724 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)) z))), .le⟩
def r725 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z))) z) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z))))), .le⟩
def r726 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 3 z z) z) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 5 z z) z) z)) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-8) z z) z) z)) z)) z))), .le⟩
def r727 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-4) z z) z) z)) z))))), .le⟩
def r728 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z)))) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z))))), .eq⟩
def r729 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z)) z)) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-4) z z) z) z)) z))))), .le⟩
def r730 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 2 z z) z) z)) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z))) z)), .le⟩
def r731 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z) z) z)), .le⟩
def r732 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z) z)) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-2) z z) z) z))) z)) z)), .le⟩
def r733 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 3 z z) z) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 5 z z) z) z))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-8) z z) z) z))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z) z))), .le⟩
def r734 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-2) z z) z) z))) z) z)) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-4) z z) z) z))) z)) z)), .le⟩
def r735 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))) z)) z) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-2) z z) z) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))) z)) z)), .eq⟩
def r736 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 4 z z) z) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 2 z z) z) z))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-8) z z) z) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 4 z z) z) z))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z) z))), .le⟩
def r737 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-3) z z) z) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-2) z z) z) z))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z) z)) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-4) z z) z) z))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))) z) z))), .le⟩
def r738 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z)))), .le⟩
def r739 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) z) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-2) z z) z) z)))) z))), .le⟩
def r740 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 5 z z) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 3 z z) z) z))) z))) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-8) z z) z) z))) z)))), .le⟩
def r741 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-2) z z) z) z)))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z))) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-4) z z) z) z)))) z))), .le⟩
def r742 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))) z))) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-2) z z) z) z))) z)))), .eq⟩
def r743 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z)))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 2 z z) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 4 z z) z) z))) z))) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 4 z z) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-8) z z) z) z))) z)))), .le⟩
def r744 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-2) z z) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-3) z z) z) z))) z))) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z)))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-4) z z) z) z)))) z))), .le⟩
def r745 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))))) z)), .le⟩
def r746 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-2) z z) z)) z) z) z) z) z)), .le⟩
def r747 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 5 z z) z)) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 3 z z) z) z))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-8) z z) z) z))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))))))), .le⟩
def r748 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-2) z z) z) z)))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-4) z z) z)) z) z) z) z) z)), .le⟩
def r749 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))))) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-2) z z) z) z))))) z)), .eq⟩
def r750 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 2 z z) z)) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 4 z z) z) z))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z)))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 4 z z) z)) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-8) z z) z) z))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))))))), .le⟩
def r751 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-2) z z) z)) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-3) z z) z) z))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-4) z z) z)) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))))))), .le⟩
def r752 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)))) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 13 z z) z)) z))) z) z)), .le⟩
def r753 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 20 z z) z)) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-7) z z) z)) z))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-11) z z) z)) z))) z) z)), .le⟩
def r754 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 2 z z) z)) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z))) z)) z), .le⟩
def r755 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)))))), .le⟩
def r756 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z))))) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-2) z z) z))) z) z) z))), .le⟩
def r757 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 1 z z) z))) z) z) z)) z), .le⟩
def r758 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-4) z z) z)) z))))) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-4) z z) z))) z) z) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 8 z z) z)) z)))))), .le⟩
def r759 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 1 z z) z))) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z) z)) z)), .le⟩
def r760 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-2) z z) z))) z)) z) z)), .le⟩
def r761 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 5 z z) z))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 2 z z) z))) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-8) z z) z))) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z) z)))), .le⟩
def r762 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 1 z z) z))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-2) z z) z))) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-2) z z) z))) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-4) z z) z))) z)) z) z)), .le⟩
def r763 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 2 z z) z))) z) z)) z)), .le⟩
def r764 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 4 z z) z))) z)) z) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z) z))) z), .le⟩
def r765 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 2 z z) z))) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z) z)))), .le⟩
def r766 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 1 z z) z))) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z)) z))), .le⟩
def r767 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z)) z)) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-2) z z) z))) z))))), .le⟩
def r768 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 2 z z) z))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 5 z z) z))) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-8) z z) z))) z)) z))), .le⟩
def r769 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-2) z z) z))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-2) z z) z))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 1 z z) z))) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-4) z z) z))) z))))), .le⟩
def r770 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z)))) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 2 z z) z))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z))))), .le⟩
def r771 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 4 z z) z))) z)))) z), .le⟩
def r772 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 2 z z) z))) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z))) z)), .le⟩
def r773 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 1 z z) z)))) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) z) z) z)), .le⟩
def r774 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) z) z)) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-2) z z) z)))) z)) z)), .le⟩
def r775 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 2 z z) z)))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 5 z z) z)))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-8) z z) z)))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) z) z))), .le⟩
def r776 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-2) z z) z)))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 1 z z) z)))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-2) z z) z)))) z) z)) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-4) z z) z)))) z)) z)), .le⟩
def r777 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) z)) z) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 2 z z) z)))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) z)) z)), .le⟩
def r778 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 4 z z) z)))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) z) z)) z), .le⟩
def r779 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 2 z z) z)))) z)) z) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) z) z))), .le⟩
def r780 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 1 z z) z)))) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) z)))), .le⟩
def r781 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z))))) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) z))) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-2) z z) z))))) z))), .le⟩
def r782 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z))))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 5 z z) z))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 2 z z) z)))) z))) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z))))) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-8) z z) z)))) z)))), .le⟩
def r783 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-2) z z) z))))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 1 z z) z))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-2) z z) z)))) z))) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-4) z z) z))))) z))), .le⟩
def r784 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z))))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 2 z z) z)))) z)))), .le⟩
def r785 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z))))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 2 z z) z))))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 1 z z) z))))) z) z)), .eq⟩
def r786 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 1 z z) z)))))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))))) z)), .le⟩
def r787 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z))))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-2) z z)) z) z) z) z) z) z)), .le⟩
def r788 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 5 z z)) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 2 z z) z)))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z))))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-8) z z) z)))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))))))), .le⟩
def r789 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-2) z z) z)))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-2) z z) z))))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-4) z z)) z) z) z) z) z) z)), .le⟩
def r790 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 2 z z) z)))))) z)), .le⟩
def r791 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 2 z z)) z) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z))))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 1 z z) z)))))))), .eq⟩
def r792 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z) z) z))), .le⟩
def r793 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z) z) z)) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-2) z z)) z) z) z) z)))), .le⟩
def r794 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 2 z z)) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 5 z z)) z) z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-8) z z)) z) z) z) z) z))), .le⟩
def r795 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-2) z z)) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-2) z z)) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-4) z z)) z) z) z) z)))), .le⟩
def r796 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z) z))) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 2 z z)) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z) z)))), .le⟩
def r797 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 2 z z)) z) z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z) z)) z)), .eq⟩
def r798 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z)) z) z)), .le⟩
def r799 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z)) z)) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-2) z z)) z) z) z))) z)), .le⟩
def r800 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 2 z z)) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 5 z z)) z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-8) z z)) z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z)) z))), .le⟩
def r801 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-2) z z)) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-2) z z)) z) z) z)) z)) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-4) z z)) z) z) z))) z)), .le⟩
def r802 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 2 z z)) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z))) z) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-2) z z)) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z))) z)), .le⟩
def r803 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-4) z z)) z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 8 z z)) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-4) z z)) z) z) z))) z)), .le⟩
def r804 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 2 z z)) z) z) z))) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z)) z))), .le⟩
def r805 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z))))), .le⟩
def r806 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z)))) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-2) z z)) z) z)) z) z))), .le⟩
def r807 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 5 z z)) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 2 z z)) z) z) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-8) z z)) z) z) z))))), .le⟩
def r808 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-2) z z)) z) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-2) z z)) z) z) z)))) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-4) z z)) z) z)) z) z))), .le⟩
def r809 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 2 z z)) z) z) z)))) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-2) z z)) z) z) z))))), .le⟩
def r810 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-4) z z)) z) z) z)))) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-4) z z)) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 8 z z)) z) z) z))))), .le⟩
def r811 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 2 z z)) z) z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z) z) z)), .le⟩
def r812 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z)) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z)) z)), .le⟩
def r813 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z))) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-2) z z)) z) z))) z) z)), .le⟩
def r814 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 5 z z)) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 2 z z)) z) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-8) z z)) z) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z)))), .le⟩
def r815 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-2) z z)) z) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-2) z z)) z) z)) z))) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-4) z z)) z) z))) z) z)), .le⟩
def r816 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 2 z z)) z) z)) z)) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-2) z z)) z) z)) z)) z)), .le⟩
def r817 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-4) z z)) z) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z))) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-4) z z)) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 8 z z)) z) z)) z)) z)), .le⟩
def r818 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 2 z z)) z) z))) z) z) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z)))), .le⟩
def r819 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z))) z))), .le⟩
def r820 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z))) z)) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-2) z z)) z) z)))))), .le⟩
def r821 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 2 z z)) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 5 z z)) z) z))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-8) z z)) z) z))) z))), .le⟩
def r822 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-2) z z)) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-2) z z)) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-4) z z)) z) z)))))), .le⟩
def r823 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 2 z z)) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z))))) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-2) z z)) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z)))))), .le⟩
def r824 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-4) z z)) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-2) z z)) z) z))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 8 z z)) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-4) z z)) z) z)))))), .eq⟩
def r825 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 1 z z)) z)) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z) z) z) z)), .le⟩
def r826 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z) z) z)) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-2) z z)) z)) z) z)) z)), .le⟩
def r827 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 2 z z)) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 5 z z)) z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-8) z z)) z)) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z) z) z))), .le⟩
def r828 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-2) z z)) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 1 z z)) z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-2) z z)) z)) z) z) z)) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-4) z z)) z)) z) z)) z)), .le⟩
def r829 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 2 z z)) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 1 z z)) z)) z) z)) z) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-2) z z)) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 1 z z)) z)) z) z)) z)), .le⟩
def r830 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-4) z z)) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-2) z z)) z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 8 z z)) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-4) z z)) z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 1 z z)) z)) z) z) z))), .eq⟩
def r831 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 1 z z)) z)) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z) z)))), .le⟩
def r832 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z)) z) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z) z))) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-2) z z)) z)) z)) z))), .le⟩
def r833 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 5 z z)) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 2 z z)) z)) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z)) z) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-8) z z)) z)) z) z)))), .le⟩
def r834 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-2) z z)) z)) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 1 z z)) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-2) z z)) z)) z) z))) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-4) z z)) z)) z)) z))), .le⟩
def r835 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 1 z z)) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 2 z z)) z)) z) z))) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 1 z z)) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-2) z z)) z)) z) z)))), .le⟩
def r836 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-2) z z)) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-4) z z)) z)) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 1 z z)) z)) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-4) z z)) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 8 z z)) z)) z) z)))), .eq⟩
def r837 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 1 z z)) z)) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z))) z)), .le⟩
def r838 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-2) z z)) z))) z) z) z)), .le⟩
def r839 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 5 z z)) z))) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 2 z z)) z)) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-8) z z)) z)) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z))))), .le⟩
def r840 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 1 z z)) z))) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-2) z z)) z)) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-2) z z)) z)) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-4) z z)) z))) z) z) z)), .le⟩
def r841 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 1 z z)) z))) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 1 z z)) z)) z))) z) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 1 z z)) z))) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-2) z z)) z)) z))) z)), .eq⟩
def r842 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-3) z z)) z)) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-4) z z)) z))) z) z) z)), .le⟩
def r843 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 2 z z)) z))) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z))))), .le⟩
def r844 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 1 z z)) z))) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z))) z) z))), .le⟩
def r845 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z))) z) z)) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-2) z z)) z))) z)))), .le⟩
def r846 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 2 z z)) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 5 z z)) z))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-8) z z)) z))) z) z))), .le⟩
def r847 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-2) z z)) z))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-2) z z)) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 1 z z)) z))) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-4) z z)) z))) z)))), .le⟩
def r848 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 1 z z)) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 1 z z)) z))) z))) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-2) z z)) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 1 z z)) z))) z)))), .eq⟩
def r849 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-3) z z)) z))) z) z)) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-4) z z)) z))) z)))), .le⟩
def r850 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 2 z z)) z))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z))) z)) z)), .le⟩
def r851 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 1 z z)) z)))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z)))) z) z)), .le⟩
def r852 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z)))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z)))) z)) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-2) z z)) z))))) z)), .le⟩
def r853 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 2 z z)) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 5 z z)) z))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z)))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-8) z z)) z)))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z)))) z))), .le⟩
def r854 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-2) z z)) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 1 z z)) z))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-2) z z)) z)))) z)) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-4) z z)) z))))) z)), .le⟩
def r855 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 1 z z)) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 1 z z)) z))))) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-2) z z)) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 1 z z)) z))))) z)), .eq⟩
def r856 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-3) z z)) z)))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z)))) z)) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-4) z z)) z))))) z)), .le⟩
def r857 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 2 z z)) z))))) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z)))) z))), .le⟩
def r858 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 1 z z)) z)))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z))))))), .le⟩
def r859 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z)))))) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-2) z z))) z) z) z) z))), .le⟩
def r860 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 5 z z))) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 2 z z)) z)))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-8) z z)) z))))))), .le⟩
def r861 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-2) z z))) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 1 z z))) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-2) z z)) z)))))) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-4) z z))) z) z) z) z))), .le⟩
def r862 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 1 z z))) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 1 z z)) z)))))) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 1 z z))) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-2) z z)) z))))))), .eq⟩
def r863 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 1 z z))) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 2 z z))) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 4 z z)) z)))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 4 z z))) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-8) z z)) z))))))), .le⟩
def r864 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-2) z z))) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-3) z z)) z)))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 1 z z))) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-4) z z))) z) z) z) z))), .le⟩
def r865 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 1 z z))) z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z) z)) z)), .le⟩
def r866 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n (-2) z z))) z) z)) z) z)), .le⟩
def r867 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 5 z z))) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 2 z z))) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-8) z z))) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z) z)))), .le⟩
def r868 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 1 z z))) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-2) z z))) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-2) z z))) z) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n (-4) z z))) z) z)) z) z)), .le⟩
def r869 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 1 z z))) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 1 z z))) z) z) z)) z) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 1 z z))) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-2) z z))) z) z) z)) z)), .eq⟩
def r870 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 2 z z))) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 4 z z))) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 1 z z))) z) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 4 z z))) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-8) z z))) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z) z)))), .le⟩
def r871 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n (-2) z z))) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-3) z z))) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n (-4) z z))) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 1 z z))) z) z) z)))), .le⟩
def r872 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 1 z z))) z) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z)) z))), .le⟩
def r873 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z)) z)) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n (-2) z z))) z) z))))), .le⟩
def r874 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 2 z z))) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 5 z z))) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n (-8) z z))) z) z)) z))), .le⟩
def r875 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n (-2) z z))) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n (-2) z z))) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 1 z z))) z) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n (-4) z z))) z) z))))), .le⟩
def r876 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 1 z z))) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 1 z z))) z) z)))) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n (-2) z z))) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 1 z z))) z) z))))), .eq⟩
def r877 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 1 z z))) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 4 z z))) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 2 z z))) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n (-8) z z))) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 4 z z))) z) z))))), .le⟩
def r878 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n (-3) z z))) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n (-2) z z))) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 1 z z))) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n (-4) z z))) z) z))))), .le⟩
def r879 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z)) z) z) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 13 z z)))) z) z)) z)), .le⟩
def r880 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 20 z z)))) z)) z) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n (-7) z z)))) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n (-13) z z)))) z) z)) z)), .le⟩
def r881 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 2 z z)))) z)) z) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z) z)) z)), .le⟩
def r882 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) (n 0 (n 0 z (n 1 z z)) (n 0 z (n 1 z z)))) (n 0 (n 0 z (n 1 (n 1 z z) (n 1 z z))) (n 0 (n 0 (n 1 z z) z) (n 0 (n 1 z z) z)))) (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) (n 0 (n 1 z z) z)) (n 0 z (n 1 z z))) (n 0 (n 0 (n 0 (n 1 z z) z) (n 0 (n 1 z z) (n 1 z z))) (n 0 (n 0 z (n 1 z z)) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) (n 1 z z))) (n 0 (n 0 (n 1 z z) z) (n 0 (n 1 z z) (n 1 z z)))) (n 0 (n 0 (n 0 z (n 1 z z)) (n 0 (n 1 z z) (n 1 z z))) (n 0 z (n 1 z z)))) (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) (n 0 (n 1 z z) z)) (n 0 (n 0 z (n 1 z z)) z)) (n 0 (n 0 z (n 1 z (n 1 z z))) (n 0 (n 0 (n 1 z z) z) (n 0 (n 1 z z) z)))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) (n 0 (n 1 z z) z)) (n 0 z (n 1 z (n 1 z z)))) (n 0 (n 0 (n 0 (n 1 z z) z) (n 0 (n 1 z z) (n 1 z z))) (n 0 (n 0 z (n 1 z z)) z))) (n 0 (n 0 (n 0 z (n 0 (n 1 z z) (n 1 z z))) (n 0 (n 0 (n 1 z z) z) (n 0 (n 1 z z) z))) (n 0 (n 0 (n 0 z (n 1 z z)) (n 0 z (n 1 z z))) (n 0 z (n 1 z z))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) (n 0 (n 1 z z) z)) (n 0 (n 0 z (n 1 z z)) z)) (n 0 (n 0 z (n 1 (n 1 z z) (n 1 z z))) (n 0 (n 0 (n 1 z z) z) (n 0 (n 1 z z) z)))) (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) (n 0 (n 1 z z) z)) (n 0 z (n 1 z z))) (n 0 (n 0 (n 0 (n 1 z z) z) (n 0 (n 1 z z) (n 1 z z))) (n 0 (n 0 z (n 1 z z)) z)))))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 1 z z)))) (n 0 (n 0 z (n 0 (n 1 z z) (n 1 z z))) z)) (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) (n 0 z (n 0 z (n 1 z z)))) (n 0 (n 0 z (n 0 (n 1 z z) (n 1 z z))) z))) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) (n 0 z (n 0 z (n 1 z z)))) (n 0 (n 0 z (n 0 (n 1 z z) (n 1 z z))) z)) (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) (n 0 (n 0 z (n 0 (n 1 z z) (n 1 z z))) z)))) (n 0 (n (-1) (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) (n 0 z (n 0 z (n 1 z z)))) (n 0 (n 0 z (n 0 (n 1 z z) (n 1 z z))) z)) (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) (n 0 (n 0 z (n 0 z (n 1 z z))) z))) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) (n 0 (n 0 z (n 0 (n 1 z z) (n 1 z z))) z)) (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) (n 0 (n 0 z (n 0 z (n 1 z z))) z)))))), .le⟩
def r883 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 1 z z)) (n 0 z (n 1 z z)))) (n 0 (n 0 z (n 0 z (n 1 z z))) (n 0 z (n 0 (n 1 z z) z)))) (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) (n 0 (n 0 z (n 0 z (n 1 z z))) (n 0 (n 0 z (n 1 z z)) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 1 z z))) (n 0 z (n 0 (n 1 z z) (n 1 z z)))) (n 0 (n 0 (n 0 z (n 1 z z)) (n 0 z (n 1 z z))) z)) (n 0 (n 0 z (n 0 (n 0 z (n 1 z z)) z)) (n 0 (n 0 z (n 0 z (n 1 z z))) (n 0 z (n 0 (n 1 z z) z)))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) (n 0 z (n 0 z (n 1 z z)))) (n 0 (n 0 z (n 0 z (n 1 z z))) (n 0 (n 0 z (n 1 z z)) z))) (n 0 (n 0 (n 0 z (n 0 z (n 1 z z))) (n 0 z (n 0 (n 1 z z) (n (-1) z z)))) (n 0 (n 0 (n 0 z (n 1 z z)) (n 0 z (n 1 z z))) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 1 z z)) z)) (n 0 (n 0 z (n 0 z (n 1 z z))) (n 0 z (n 0 (n 1 z z) z)))) (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) (n 0 (n 0 z (n 0 (n 1 z z) (n 1 z z))) (n 0 (n 0 z (n 1 z z)) z)))))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 1 z z)))) (n 0 (n 0 z (n 0 z (n 1 z z))) z)) (n 0 (n 0 z (n 0 z (n 0 z (n 1 z z)))) (n 0 (n 0 z (n 0 z (n 1 z z))) z))) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 1 z z)))) (n 0 (n 0 z (n 0 z (n 1 z z))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 1 z z))) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 1 z z)))) (n 0 (n 0 z (n 0 z (n 1 z z))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 1 z z))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 1 z z))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 1 z z))) z)))))), .le⟩
def r884 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 (n 1 z z) z) z) (n 0 (n 0 z (n 1 z z)) z)) (n 0 (n 1 z (n 1 z z)) (n 0 (n 1 (n 1 z z) z) (n 0 (n 1 z z) z)))) (n 0 (n 1 (n 0 (n 0 z (n 1 z z)) z) (n 1 z (n 1 z z))) (n 0 (n 0 (n 1 (n 1 z z) z) z) (n 0 (n 0 z (n 1 z z)) z)))) (n 0 (n 0 (n 1 (n 1 z (n 0 z (n 1 z z))) (n 0 (n 1 (n 1 z z) z) (n 0 (n 1 z z) z))) (n 1 (n 0 (n 0 z (n 1 z z)) z) (n 1 z (n 1 z z)))) (n 0 (n 0 (n 0 (n 1 (n 1 z z) z) z) (n 0 (n 0 z (n 1 z z)) z)) (n 1 (n 1 z (n 1 z z)) (n 0 (n 0 (n 1 z z) z) (n 0 (n 1 z z) z)))))) (n (-1) (n 0 (n 0 (n 1 (n 0 (n 0 z (n 1 z z)) z) (n 1 z (n 1 z z))) (n 1 (n 0 (n 1 (n 1 z z) z) z) (n 0 (n 0 z (n 1 z z)) z))) (n 0 (n 1 (n 1 z (n 0 z (n 1 z z))) (n 0 (n 1 (n 1 z z) z) (n 0 (n 1 z z) z))) (n 1 (n 0 (n 0 z (n 1 z z)) z) (n 1 z (n 1 z z))))) (n 0 (n 0 (n 0 (n 0 (n 1 (n 1 z z) z) z) (n 0 (n 0 z (n 1 z z)) z)) (n 1 (n 1 z (n 1 z z)) (n 0 (n 0 (n 1 z z) z) (n 0 (n 1 z z) z)))) (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) (n 1 z (n 1 z z))) (n 0 (n 0 (n 1 (n 1 z z) z) (n 0 (n 1 z z) z)) (n 0 (n 0 z (n 1 z z)) z)))))) (n 0 (n (-8) (n 0 (n 0 z (n 1 z z)) z) (n 0 (n 0 (n 1 z z) z) (n 0 (n 1 z z) z))) (n 0 z (n 0 (n 0 z (n 1 z z)) (n 0 (n 1 z z) (n 1 z z)))))), .le⟩
def r885 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) (n (-1) z z) z) z) (n 0 (n 0 z (n (-1) z z)) z)) (n 0 (n (-1) z (n (-1) z z)) (n 0 (n (-1) (n (-1) z z) z) (n 0 (n (-1) z z) z)))) (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) (n (-1) z (n (-1) z z))) (n 0 (n 0 (n (-1) (n (-1) z z) z) z) (n 0 (n 0 z (n (-1) z z)) z)))) (n 0 (n 0 (n 0 (n (-1) z (n 0 z (n (-1) z z))) (n 0 (n (-1) (n (-1) z z) z) (n 0 (n (-1) z z) z))) (n 0 (n 0 (n 0 z (n (-1) z z)) z) (n (-1) z (n (-1) z z)))) (n 0 (n 0 (n 0 (n (-1) (n (-1) z z) z) z) (n 0 (n 0 z (n (-1) z z)) z)) (n 0 (n (-1) z (n (-1) z z)) (n 0 (n 0 (n (-1) z z) z) (n 0 (n (-1) z z) z)))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) (n (-1) z (n (-1) z z))) (n 0 (n 0 (n (-1) (n (-1) z z) z) z) (n 0 (n 0 z (n (-1) z z)) z))) (n 0 (n 0 (n (-1) z (n 0 z (n (-1) z z))) (n 0 (n (-1) (n (-1) z z) z) (n 0 (n (-1) z z) z))) (n 0 (n 0 (n 0 z (n (-1) z z)) z) (n (-1) z (n (-1) z z))))) (n 0 (n 0 (n 0 (n 0 (n (-1) (n (-1) z z) z) z) (n 0 (n 0 z (n (-1) z z)) z)) (n 0 (n (-1) z (n (-1) z z)) (n 0 (n 0 (n (-1) z z) z) (n 0 (n (-1) z z) z)))) (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) (n (-1) z (n (-1) z z))) (n 0 (n 0 (n (-1) (n (-1) z z) z) (n 0 (n (-1) z z) z)) (n 0 (n 0 z (n (-1) z z)) z)))))) (n 0 (n 0 (n (-1) z z) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 1 z z)))) z)) z))), .le⟩
def r886 : Row := ⟨(n 0 (n (-1) z z) (n 1 z z)), .le⟩
def r887 : Row := ⟨(n 2 (n (-1) (n 1 z z) z) z), .le⟩
def r888 : Row := ⟨(n 4 (n 0 z (n (-1) z z)) z), .le⟩
def r889 : Row := ⟨(n 0 (n 0 (n (-1) z z) (n 1 z z)) (n (-1) (n 8 z z) (n 2 z z))), .eq⟩
def r890 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n (-1) (n (-3) (n (-1) z (n (-19) z (n (-1) z z))) (n 0 (n (-1) (n (-1) z z) z) (n 0 (n (-1) z z) (n (-29) z z)))) (n (-20) (n 0 (n 0 z (n (-1) z z)) (n 0 (n (-24) z z) (n (-1) z z))) (n (-1) z (n (-1) z z)))) (n 0 (n (-9) (n 0 (n (-1) (n (-1) z z) z) (n (-32) (n (-12) z z) z)) (n 0 (n 0 z (n (-1) z z)) z)) (n (-29) (n (-1) z (n (-1) (n (-33) z z) (n (-16) z z))) (n 0 (n (-8) (n (-1) z z) z) (n 0 (n (-1) z z) z))))) (n 0 (n 0 (n (-6) (n 0 (n 0 z (n (-1) z z)) (n (-27) (n (-5) z z) z)) (n (-1) z (n (-1) z (n (-33) z z)))) (n (-23) (n 0 (n (-1) (n (-1) z z) z) (n 0 (n (-29) z z) (n (-11) z z))) (n 0 (n 0 z (n (-1) z z)) z))) (n (-1) (n (-16) (n (-1) z (n 0 (n (-17) z z) (n (-1) z z))) (n 0 (n (-1) (n (-1) z z) z) (n 0 (n (-1) z z) z))) (n (-31) (n 0 (n 0 z (n (-1) z z)) (n 0 z (n (-21) z z))) (n (-1) (n (-12) z z) (n (-1) z z)))))) (n 0 (n (-1) (n 0 (n (-3) (n 0 (n (-1) (n (-1) z z) z) (n (-20) (n (-2) z z) z)) (n 0 (n 0 z (n (-1) z z)) (n 0 z (n (-32) z z)))) (n (-21) (n (-1) z (n (-1) (n (-25) z z) (n (-8) z z))) (n 0 (n (-1) (n (-1) z z) z) (n 0 (n (-1) z z) z)))) (n 0 (n (-11) (n 0 (n 0 z (n (-1) z z)) (n (-35) (n (-13) z z) z)) (n (-1) z (n (-1) z z))) (n (-29) (n 0 (n (-1) (n (-1) z z) z) (n 0 (n (-1) z z) (n (-19) z z))) (n 0 (n (-11) z (n (-1) z z)) z)))) (n 0 (n (-1) (n (-9) (n (-1) z (n (-30) (n (-9) z z) (n (-1) z z))) (n 0 (n (-1) (n (-1) z z) z) (n 0 (n (-1) z z) (n (-1) z z)))) (n (-26) (n 0 (n 0 z (n (-1) z z)) (n 0 (n (-32) z z) (n (-13) z z))) (n (-1) (n (-4) z z) (n (-1) z z)))) (n 0 (n (-18) (n 0 (n (-1) (n (-1) z z) z) (n 0 (n (-21) z z) z)) (n 0 (n 0 z (n (-1) z z)) z)) (n (-36) (n (-1) z (n (-1) z (n (-25) z z))) (n 0 (n (-16) (n (-1) z z) z) (n 0 (n (-1) z z) z))))))) (n 1 (n 0 (n 0 (n 0 (n (-4) (n 0 z (n (-20) z z)) (n 0 z (n 0 z (n (-31) z z)))) (n (-20) (n 0 z (n 0 (n (-25) z z) (n (-5) z z))) z)) (n 0 (n (-12) (n 0 z (n (-32) (n (-13) z z) z)) (n 0 z (n 0 z (n (-1) z z)))) (n (-30) (n 0 z (n 0 z (n (-17) z z))) (n 0 (n (-10) z z) z)))) (n 0 (n 0 (n (-7) (n 0 z (n (-28) (n (-8) z z) z)) z) (n (-26) (n 0 z (n 0 (n (-31) z z) (n (-12) z z))) z)) (n 0 (n (-15) (n 0 z (n (-1) (n (-20) z z) z)) z) (n (-35) (n 0 z (n 0 (n (-1) z z) (n (-21) z z))) (n 0 (n (-15) z z) z))))) (n 0 (n 0 (n 0 (n (-6) (n 0 z (n (-24) (n (-3) z z) z)) (n 0 z (n 0 z (n (-33) z z)))) (n (-24) (n 0 z (n 0 (n (-28) z z) (n (-9) z z))) z)) (n 0 (n (-15) (n 0 z (n (-36) (n (-16) z z) z)) z) (n (-32) (n 0 z (n 0 z (n (-20) z z))) (n 0 (n (-12) z z) z)))) (n 0 (n 0 (n (-10) (n 0 z (n (-31) (n (-11) z z) z)) z) (n (-27) (n 0 z (n 0 (n (-33) z z) (n (-13) z z))) (n 0 (n (-7) z z) z))) (n 0 (n (-17) (n 0 z (n 0 (n (-23) z z) z)) z) (n (-35) (n 0 z (n 0 z (n (-28) z z))) (n 0 (n (-18) z z) z))))))), .eq⟩
def r891 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 1 (n 3 (n 1 z z) z) (n 20 z z)) (n 0 (n 9 z z) (n 29 z z))) (n 0 (n 0 (n 6 z z) (n 23 z z)) (n 1 (n 16 z (n 0 z (n 0 z (n 1 z z)))) (n 31 z z)))) (n 0 (n 0 (n 0 (n 3 z z) (n 21 z z)) (n 0 (n 11 z z) (n 29 z z))) (n 0 (n 1 (n 9 z z) (n 26 z z)) (n 0 (n 18 z z) (n 36 z z))))) (n (-1) (n 0 (n 0 (n 0 (n 4 z z) (n 20 z z)) (n 0 (n 12 z z) (n 30 z z))) (n 0 (n 0 (n 7 z z) (n 26 z z)) (n 0 (n 15 z (n 0 z (n 0 z (n 1 z z)))) (n 35 z z)))) (n 0 (n 0 (n 0 (n 6 z z) (n 24 z z)) (n 0 (n 15 z (n 0 z (n 0 z (n 1 z z)))) (n 32 z z))) (n 0 (n 0 (n 10 z z) (n 27 z z)) (n 0 (n 17 z z) (n 35 z z)))))), .le⟩
def r892 : Row := ⟨(n 0 (n 0 (n (-1) (n 0 (n 0 (n 1 (n 0 (n 0 (n (-1) z z) z) (n 1 z z)) (n 0 (n 0 z (n (-1) z z)) (n 0 z (n (-1) z z)))) (n 0 (n 0 z (n (-1) z (n (-1) z z))) (n 0 (n 0 (n (-1) z z) z) (n 0 (n (-1) z z) z)))) (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) (n 0 z (n (-1) z z))) (n 1 (n 0 (n 0 (n (-1) z z) z) (n 0 (n (-1) z z) z)) (n 0 (n 0 z (n (-1) z z)) z)))) (n 0 (n 0 (n 1 (n 0 z (n 1 (n (-1) z z) (n (-1) z z))) (n 0 (n 0 (n (-1) z z) z) (n 0 (n (-1) z z) (n (-1) z z)))) (n 0 (n 0 (n 0 z (n (-1) z z)) (n 0 (n (-1) z z) (n 1 z z))) (n 0 z (n (-1) z z)))) (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) (n 0 (n (-1) z z) z)) (n 0 (n 0 z (n (-1) z z)) z)) (n 0 (n 0 z (n (-1) z (n (-1) z z))) (n 0 (n 0 (n (-1) z z) z) (n 0 (n (-1) z z) z)))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) (n 0 z (n (-1) z z))) (n 0 (n 0 (n 0 (n (-1) z z) z) (n 0 (n (-1) z z) z)) (n 0 (n 0 z (n (-1) z z)) z))) (n 0 (n 0 (n 0 z (n 1 (n (-1) z z) (n (-1) z z))) (n 0 (n 0 (n (-1) z z) z) (n 0 (n (-1) z z) z))) (n 0 (n 0 (n 0 z (n (-1) z z)) (n 0 z (n 1 z z))) (n 0 (n 1 z z) (n (-1) z z))))) (n 0 (n 0 (n 1 (n 0 (n 0 (n (-1) z z) z) (n 2 (n (-1) z z) z)) (n 0 (n 0 z (n (-1) z z)) z)) (n 1 (n 0 z (n (-1) z (n (-1) z z))) (n 0 (n 0 (n (-1) z z) z) (n 0 (n (-1) z z) z)))) (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) (n 1 (n (-1) z z) z)) (n 0 z (n (-1) z z))) (n 0 (n 0 (n 0 (n (-1) z z) z) (n 0 (n (-1) z z) (n (-1) z z))) (n 0 (n 0 z (n (-1) z z)) z)))))) (n 0 (n 0 (n 0 (n 1 (n 0 (n 1 z (n 0 z (n 1 z z))) (n 0 (n 1 (n 1 z z) z) (n 0 (n 1 z z) (n 1 z z)))) (n 1 (n 0 (n 0 z (n 1 z z)) (n 0 (n (-1) z z) (n (-1) z z))) (n 1 z (n 1 z z)))) (n 0 (n 0 (n 0 (n 1 (n 1 z z) z) (n 0 (n (-1) z z) z)) (n 0 (n 0 z (n 1 z z)) (n 0 z (n (-1) z z)))) (n 0 (n 1 z (n 1 (n (-1) z z) (n (-1) z z))) (n 0 (n 2 (n 1 z z) z) (n 0 (n 1 z z) z))))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) (n 1 z (n 1 z (n (-1) z z)))) (n 0 (n 0 (n 1 (n 1 z z) z) (n 0 (n 1 z z) z)) (n 0 (n 0 z (n 1 z z)) z))) (n 1 (n 0 (n 1 z (n 0 z (n 1 z z))) (n 0 (n 1 (n 1 z z) z) (n 0 (n 1 z z) z))) (n 1 (n 0 (n 0 z (n 1 z z)) (n 0 (n (-1) z z) (n (-1) z z))) (n 1 (n 1 z z) (n 1 z z)))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 (n 1 z z) z) (n 0 (n (-1) z z) z)) (n 0 (n 0 z (n 1 z z)) (n 0 z (n (-1) z z)))) (n 0 (n 1 z (n 1 z (n (-1) z z))) (n 0 (n 1 (n 1 z z) z) (n 0 (n 1 z z) z)))) (n 0 (n 1 (n 0 (n 0 z (n 1 z z)) z) (n 1 z (n 1 z z))) (n 0 (n 0 (n 1 (n 1 z z) z) (n 0 (n 1 z z) z)) (n 0 (n 0 z (n 1 z z)) z)))) (n 0 (n 1 (n 0 (n 1 z (n 1 (n 1 z z) (n 1 z z))) (n 0 (n 1 (n 1 z z) z) (n 0 (n 1 z z) (n 1 z z)))) (n 0 (n 0 (n 0 z (n 1 z z)) (n 0 (n (-1) z z) (n (-1) z z))) (n 1 (n 1 z z) (n 1 z z)))) (n 0 (n 0 (n 0 (n 1 (n 1 z z) z) (n 0 (n 1 z z) z)) (n 0 (n 0 z (n 1 z z)) z)) (n 0 (n 1 z (n 1 z z)) (n 0 (n 2 (n 1 z z) z) (n 0 (n 1 z z) z)))))))), .le⟩
def r893 : Row := ⟨(n 0 (n 0 (n (-1) (n 0 (n 0 (n 1 z z) z) (n 0 z (n 1 z z))) (n 0 (n 0 (n 1 z z) z) (n 0 (n 0 z (n 0 z (n 0 z (n 1 z z)))) z))) (n 0 z (n 0 (n 0 (n 1 z z) (n 1 z z)) z))) (n 0 (n 0 (n 0 (n 1 (n 0 (n 1 z z) z) (n 1 z z)) z) (n 0 z (n 1 z (n 1 z z)))) (n 0 (n (-1) z (n 0 (n 1 z (n 0 z (n 0 z (n 2 z z)))) z)) (n 0 (n 1 z z) z)))), .le⟩
def r894 : Row := ⟨(n (-262144) (n 0 (n 0 z (n 0 (n 1 z z) z)) (n 0 (n 0 z (n 1 z z)) (n 1 z z))) (n 0 (n (-1) (n 0 (n 0 (n 0 (n 0 (n 1 (n 1 z z) z) z) (n 0 (n 0 z (n 1 z z)) z)) (n 0 (n 1 z (n 1 z z)) (n 0 (n 1 (n 1 z z) z) (n 0 (n 1 z z) z)))) (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) (n 1 z (n 1 z z))) (n 0 (n 0 (n 1 (n 1 z z) z) z) (n 0 (n 0 z (n 1 z z)) z)))) (n 0 (n 0 (n 0 (n 1 z (n 0 z (n 1 z z))) (n 0 (n 1 (n 1 z z) z) (n 0 (n 1 z z) z))) (n 0 (n 0 (n 0 z (n 1 z z)) z) (n 1 z (n 1 z z)))) (n 0 (n 0 (n 0 (n 1 (n 1 z z) z) z) (n 0 (n 0 z (n 1 z z)) z)) (n 0 (n 1 z (n 1 z z)) (n 0 (n 0 (n 1 z z) z) (n 0 (n 1 z z) z)))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) (n 1 z (n 1 z z))) (n 0 (n 0 (n 1 (n 1 z z) z) z) (n 0 (n 0 z (n 1 z z)) z))) (n 0 (n 0 (n 1 z (n 0 z (n 1 z z))) (n 0 (n 1 (n 1 z z) z) (n 0 (n 1 z z) z))) (n 0 (n 0 (n 0 z (n 1 z z)) z) (n 1 z (n 1 z z))))) (n 0 (n 0 (n 0 (n 0 (n 1 (n 1 z z) z) z) (n 0 (n 0 z (n 1 z z)) z)) (n 0 (n 1 z (n 1 z z)) (n 0 (n 0 (n 1 z z) z) (n 0 (n 1 z z) z)))) (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) (n 1 z (n 1 z z))) (n 0 (n 0 (n 1 (n 1 z z) z) (n 0 (n 1 z z) z)) (n 0 (n 0 z (n 1 z z)) z))))))), .eq⟩
def r895 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 1 (n 0 (n 0 (n (-1) (n (-2) z z) z) (n 0 z (n 1 z z))) (n 0 (n 1 (n 1 z z) (n (-2) z z)) (n 0 (n 1 z z) z))) (n 0 (n (-1) (n 0 z (n 1 z z)) (n (-2) z z)) (n 1 (n (-1) (n (-2) z z) z) (n 1 (n (-2) z z) z)))) (n 0 (n 0 (n 0 (n 1 (n 1 z z) (n (-2) z z)) z) (n (-1) (n 0 z (n 1 z z)) (n (-2) z z))) (n 0 (n 1 (n (-1) (n (-2) z z) z) (n 1 z z)) (n 0 (n 0 (n 1 z z) (n (-2) z z)) (n 0 (n 1 z z) z))))) (n 0 (n 0 (n 0 (n (-1) (n 0 z (n 1 z z)) (n 0 z (n (-2) z z))) (n 1 (n (-1) (n (-2) z z) z) (n 1 (n (-2) z z) z))) (n 0 (n 0 (n 1 (n 1 z z) (n (-2) z z)) z) (n (-1) (n 0 z (n 1 z z)) (n (-2) z z)))) (n 1 (n 0 (n 1 (n (-1) (n (-2) z z) z) (n 0 z (n 1 z z))) (n 0 (n 1 (n 1 z z) (n (-2) z z)) (n 0 (n 1 z z) z))) (n 0 (n (-1) (n 0 z (n 1 z z)) (n (-2) z z)) (n 1 (n 0 (n (-2) z z) z) (n 1 (n (-2) z z) z)))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 (n 1 z z) (n (-2) z z)) z) (n (-1) (n 0 z (n 1 z z)) (n (-2) z z))) (n 0 (n 1 (n (-1) (n (-2) z z) z) (n 1 z z)) (n 0 (n 1 (n 1 z z) (n (-2) z z)) (n 0 (n 1 z z) z)))) (n 0 (n 0 (n (-1) (n 0 z (n 1 z z)) (n 0 z (n (-2) z z))) (n 1 (n (-1) (n (-2) z z) z) (n 1 (n (-2) z z) z))) (n 0 (n 0 (n 1 (n 1 z z) (n (-2) z z)) z) (n (-1) (n 0 z (n 1 z z)) (n (-2) z z))))) (n 0 (n 1 (n 0 (n 1 (n (-1) (n (-2) z z) z) (n 0 z (n 1 z z))) (n 0 (n 1 (n 1 z z) (n (-2) z z)) (n 0 (n 1 z z) z))) (n 0 (n (-1) (n 0 z (n 1 z z)) (n (-2) z z)) (n 1 (n 0 (n (-2) z z) z) (n 1 (n (-2) z z) z)))) (n 0 (n 0 (n 0 (n 1 (n 1 z z) (n (-2) z z)) z) (n (-1) (n 0 z (n 1 z z)) (n (-2) z z))) (n 0 (n 1 (n (-1) (n (-2) z z) z) (n 1 (n (-2) z z) z)) (n 0 (n 0 (n 1 z z) (n (-2) z z)) (n 0 (n 1 z z) z))))))) (n 0 (n 0 (n 0 (n 1 (n 0 (n 0 z (n 0 z (n 1 z z))) (n 0 (n 1 (n 1 z z) z) (n 0 (n 1 z z) z))) (n 0 (n 0 (n 0 z (n 1 z z)) z) (n 1 z (n 1 z z)))) (n 0 (n 0 (n 0 (n 1 (n 1 z z) z) z) (n 0 (n 0 z (n 1 z z)) z)) (n 0 (n 1 z (n 1 z z)) (n 0 (n 0 (n 1 z z) z) (n 0 (n 1 z z) z))))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) (n 1 z (n 1 z z))) (n 0 (n 0 (n 1 (n 1 z z) z) z) (n 0 (n 0 z (n 1 z z)) z))) (n 1 (n 0 (n 1 z (n 0 z (n 1 z z))) (n 0 (n 1 (n 1 z z) z) (n 0 (n 1 z z) z))) (n 0 (n 0 (n 0 z (n 1 z z)) z) (n 1 z (n 1 z z)))))) (n (-2) (n 0 (n 0 (n 0 (n 0 (n 1 (n 1 z z) z) z) (n 0 (n 0 z (n 1 z z)) z)) (n 0 (n 1 z (n 1 z z)) (n 0 (n 1 (n 1 z z) z) (n 0 (n 1 z z) z)))) (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) (n 1 z (n 1 z z))) (n 0 (n 0 (n 1 (n 1 z z) z) z) (n 0 (n 0 z (n 1 z z)) z)))) (n 0 (n 1 (n 0 (n 1 z (n 0 z (n 1 z z))) (n 0 (n 1 (n 1 z z) z) (n 0 (n 1 z z) z))) (n 0 (n 0 (n 0 z (n 1 z z)) z) (n 1 z (n 1 z z)))) (n 0 (n 0 (n 0 (n 1 (n 1 z z) z) z) (n 0 (n 0 z (n 1 z z)) z)) (n 0 (n 1 z (n 1 z z)) (n 0 (n 0 (n 1 z z) z) (n 0 (n 1 z z) z)))))))), .le⟩
def r896 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 1 (n 0 z (n 6 z z)) (n 0 z (n 0 z (n 10 z z)))) (n 7 (n 0 z (n 0 (n 8 z z) (n 1 z z))) z)) (n 0 (n 3 (n 0 z (n 10 (n 4 z z) z)) (n 0 z (n 0 z (n 1 z z)))) (n 10 (n 0 z (n 0 (n 12 z z) (n 6 z z))) (n 0 (n 2 z z) z)))) (n 1 (n 0 (n 2 (n 0 z (n 9 (n 2 z z) z)) (n 0 z (n 0 z (n 12 z z)))) (n 8 (n 0 z (n 0 (n 10 z z) (n 4 z z))) z)) (n 0 (n 5 (n 0 z (n 0 (n 6 z z) z)) z) (n 11 (n 0 z (n 0 (n 1 z z) (n 7 z z))) (n 0 (n 4 z z) z))))) (n 0 (n 0 (n 0 (n 1 (n 1 z (n 7 (n 1 z z) z)) (n 0 z (n 0 z (n 11 z z)))) (n 7 (n 0 z (n 0 (n 9 z z) (n 3 z z))) z)) (n 0 (n 4 (n 0 z (n 12 (n 5 z z) z)) z) (n 10 (n 0 z (n 0 z (n 7 z z))) (n 0 (n 3 z z) z)))) (n 0 (n 0 (n 3 (n 0 z (n 10 (n 3 z z) z)) z) (n 9 (n 0 z (n 0 (n 11 z z) (n 4 z z))) (n 0 (n 1 z z) z))) (n 0 (n 6 (n 0 z (n 0 (n 7 z z) z)) z) (n 12 (n 0 z (n 0 z (n 9 z z))) (n 0 (n 5 z z) z)))))) (n 0 (n 0 (n (-1) (n 0 (n 1 (n 0 (n 0 z (n (-1) z z)) (n 6 (n (-1) z z) z)) (n (-1) z (n (-1) z (n 11 z z)))) (n 7 (n 0 (n (-1) (n (-1) z z) z) (n 0 (n 8 z z) (n 2 z z))) (n 0 (n 0 z (n (-1) z z)) z))) (n (-1) (n 4 (n (-1) z (n 11 (n 4 z z) (n (-1) z z))) (n 0 (n (-1) (n (-1) z z) z) (n 0 (n (-1) z z) z))) (n 10 (n 0 (n 0 z (n (-1) z z)) (n 0 z (n 6 z z))) (n (-1) (n 3 z z) (n (-1) z z))))) (n 0 (n 0 (n 2 (n 0 (n (-1) (n (-1) z z) z) (n 9 (n 3 z z) z)) (n 0 (n 0 z (n (-1) z z)) z)) (n 9 (n (-1) z (n (-1) (n 11 z z) (n 4 z z))) (n 0 (n (-1) (n (-1) z z) z) (n 0 (n (-1) z z) z)))) (n 0 (n 5 (n 0 (n 0 z (n (-1) z z)) (n 0 (n 7 z z) z)) (n (-1) z (n (-1) z z))) (n 12 (n 0 (n (-1) (n (-1) z z) z) (n 0 z (n 8 z z))) (n 0 (n 5 z (n (-1) z z)) z))))) (n 0 (n 0 (n (-1) (n 2 (n 0 z (n 8 (n 1 z z) (n (-1) z z))) (n 0 (n (-1) (n (-1) z z) z) (n 0 (n (-1) z z) (n 11 z z)))) (n 8 (n 0 (n 0 z (n (-1) z z)) (n 0 (n 10 z z) (n 3 z z))) (n (-1) z (n (-1) z z)))) (n 0 (n 5 (n 0 (n (-1) (n (-1) z z) z) (n 12 (n 6 z z) z)) (n 0 (n 0 z (n (-1) z z)) z)) (n 11 (n (-1) z (n (-1) z (n 7 z z))) (n 0 (n 3 (n (-1) z z) z) (n 0 (n (-1) z z) z))))) (n 0 (n 0 (n 3 (n 0 (n 0 z (n (-1) z z)) (n 10 (n 4 z z) z)) (n (-1) z (n (-1) z z))) (n 9 (n 0 (n (-1) (n (-1) z z) z) (n 0 (n 11 z z) (n 5 z z))) (n 0 (n 2 z (n (-1) z z)) z))) (n (-1) (n 6 (n (-1) z (n 1 (n 8 z z) (n (-1) z z))) (n 0 (n (-1) (n (-1) z z) z) (n 0 (n (-1) z z) z))) (n 12 (n 0 (n 0 z (n (-1) z z)) (n 0 z (n 10 z z))) (n (-1) (n 6 z z) (n (-1) z z)))))))), .eq⟩
def r897 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n (-2) (n 0 (n 0 (n (-2) (n (-4) z z) z) (n 0 z (n (-2) z z))) (n 0 (n (-2) (n (-2) z z) (n (-6) z z)) (n 0 (n (-2) z z) z))) (n 0 (n (-2) (n 0 z (n (-2) z z)) (n (-4) z z)) (n (-2) (n (-2) (n (-4) z z) z) (n (-2) (n (-6) z z) z)))) (n 0 (n 0 (n 0 (n (-2) (n (-2) z z) (n (-6) z z)) z) (n (-2) (n 0 z (n (-2) z z)) (n (-4) z z))) (n 0 (n (-2) (n (-2) (n (-4) z z) z) (n (-2) z z)) (n 0 (n 0 (n (-2) z z) (n (-6) z z)) (n 0 (n (-2) z z) z))))) (n 0 (n 4 (n 0 (n (-2) (n 0 z (n (-2) z z)) (n 0 z (n (-6) z z))) (n (-2) (n (-2) (n (-4) z z) z) (n (-2) (n (-6) z z) z))) (n 0 (n 0 (n (-2) (n (-2) z z) (n (-6) z z)) z) (n (-2) (n 0 z (n (-2) z z)) (n (-4) z z)))) (n (-2) (n 0 (n (-2) (n (-2) (n (-4) z z) z) (n 0 z (n (-2) z z))) (n 0 (n (-2) (n (-2) z z) (n (-6) z z)) (n 0 (n (-2) z z) z))) (n 0 (n (-2) (n 0 z (n (-2) z z)) (n (-4) z z)) (n (-2) (n 0 (n (-4) z z) z) (n (-2) (n (-6) z z) z)))))) (n (-1) (n 0 (n 0 (n 0 (n 0 (n (-2) (n (-2) z z) (n (-6) z z)) z) (n (-2) (n 0 z (n (-2) z z)) (n (-4) z z))) (n 0 (n (-2) (n (-2) (n (-4) z z) z) (n (-2) z z)) (n 0 (n (-2) (n (-2) z z) (n (-6) z z)) (n 0 (n (-2) z z) z)))) (n 4 (n 0 (n (-2) (n 0 z (n (-2) z z)) (n 0 z (n (-6) z z))) (n (-2) (n (-2) (n (-4) z z) z) (n (-2) (n (-6) z z) z))) (n 0 (n 0 (n (-2) (n (-2) z z) (n (-6) z z)) z) (n (-2) (n 0 z (n (-2) z z)) (n (-4) z z))))) (n 4 (n (-2) (n 0 (n (-2) (n (-2) (n (-4) z z) z) (n 0 z (n (-2) z z))) (n 0 (n (-2) (n (-2) z z) (n (-6) z z)) (n 0 (n (-2) z z) z))) (n 0 (n (-2) (n 0 z (n (-2) z z)) (n (-4) z z)) (n (-2) (n 0 (n (-4) z z) z) (n (-2) (n (-6) z z) z)))) (n 0 (n 0 (n 0 (n (-2) (n (-2) z z) (n (-6) z z)) z) (n (-2) (n 0 z (n (-2) z z)) (n (-4) z z))) (n 0 (n (-2) (n (-2) (n (-4) z z) z) (n (-2) (n (-6) z z) z)) (n 0 (n 0 (n (-2) z z) (n (-6) z z)) (n 0 (n (-2) z z) z))))))) (n 0 (n (-16) (n 0 (n 0 (n 0 (n 0 (n 4 (n 4 z z) (n (-4) z z)) (n 0 (n (-4) z z) z)) (n (-4) (n 0 z (n 4 z z)) (n (-4) z z))) (n 0 (n 4 (n (-4) (n (-4) z z) z) (n 4 z z)) (n 0 (n 4 (n 4 z z) (n (-4) z z)) (n 0 (n 4 z z) z)))) (n (-4) (n 0 (n (-4) (n 0 z (n 4 z z)) (n 0 z (n (-4) z z))) (n 4 (n (-4) (n (-4) z z) z) (n 4 (n (-4) z z) z))) (n 0 (n 0 (n 4 (n 4 z z) (n (-4) z z)) z) (n (-4) (n 0 z (n 4 z z)) (n (-4) z z))))) (n 0 (n 0 (n 0 (n 4 (n (-4) (n (-4) z z) z) (n 0 z (n 4 z z))) (n 0 (n 4 (n 4 z z) (n (-4) z z)) (n 0 (n 4 z z) z))) (n 0 (n (-4) (n 0 z (n 4 z z)) (n (-4) z z)) (n 4 (n (-4) (n (-4) z z) z) (n 4 (n (-4) z z) z)))) (n 0 (n 0 (n 0 (n 4 (n 4 z z) (n (-4) z z)) z) (n (-4) (n 0 z (n 4 z z)) (n (-4) z z))) (n 0 (n 4 (n (-4) (n (-4) z z) z) (n 4 z z)) (n 0 (n 0 (n 4 z z) (n (-4) z z)) (n 0 (n 4 z z) z)))))) (n 0 (n 0 (n (-4) (n 0 (n 0 (n 0 z (n 4 z z)) (n 0 z (n (-4) z z))) (n 4 (n (-4) (n (-4) z z) z) (n 4 (n (-4) z z) z))) (n 0 (n 0 (n 4 (n 4 z z) (n (-4) z z)) z) (n (-4) (n 0 z (n 4 z z)) (n (-4) z z)))) (n 0 (n 0 (n 4 (n (-4) (n (-4) z z) z) (n 0 z (n 4 z z))) (n 0 (n 4 (n 4 z z) (n (-4) z z)) (n 0 (n 4 z z) z))) (n 0 (n (-4) (n 0 z (n 4 z z)) (n (-4) z z)) (n 4 (n 0 (n (-4) z z) z) (n 4 (n (-4) z z) z))))) (n 0 (n 0 (n 0 (n 0 (n 4 (n 4 z z) (n (-4) z z)) z) (n (-4) (n 0 z (n 4 z z)) (n (-4) z z))) (n 0 (n 4 (n (-4) (n (-4) z z) z) (n 4 z z)) (n 0 (n 0 (n 4 z z) (n (-4) z z)) (n 0 (n 4 z z) z)))) (n (-4) (n 0 (n (-4) (n 0 z (n 4 z z)) (n 0 z (n (-4) z z))) (n 4 (n (-4) (n (-4) z z) z) (n 4 (n (-4) z z) z))) (n 0 (n 0 (n 4 (n 4 z z) (n (-4) z z)) (n 0 (n 4 z z) z)) (n (-4) (n 0 z (n 4 z z)) (n (-4) z z)))))))), .le⟩
def r898 : Row := ⟨(n 0 (n 0 (n (-1) z z) z) (n 0 z (n 0 (n (-1) z z) z))), .le⟩
def r899 : Row := ⟨(n 0 z (n 0 z (n (-1) (n (-1) z z) z))), .le⟩
def r900 : Row := ⟨(n (-3499) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 1 z z)))) z)) z)) z), .le⟩
def r901 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 1 z z)))) z)) z)) (n 0 z (n 0 (n (-1) z z) z))), .le⟩
def r902 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 1 z z)))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 1 z z)))) z)) z)) (n 0 z (n 0 (n (-1) z z) z))), .le⟩
def r903 : Row := ⟨(n (-20999) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-3) z z)))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 3 z z)))) z)) z)) (n 0 z (n 0 (n 3 z z) z))), .le⟩
def r904 : Row := ⟨(n (-59999) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 1 z z)))) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 2 z z)))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 6 z z)))) z)) z))), .le⟩
def r905 : Row := ⟨(n 57216 (n (-1) z z) z), .le⟩
def r906 : Row := ⟨(n (-272107) (n 1 z z) z), .le⟩
def r907 : Row := ⟨(n (-165000) z (n 0 z (n 0 (n 1 z z) z))), .le⟩
def r908 : Row := ⟨(n (-5396000) (n 20 z z) (n 0 z (n 0 (n 27 z (n 0 (n 0 z (n 0 z (n 0 z (n (-24) z z)))) z)) z))), .le⟩
def r909 : Row := ⟨(n (-8443654) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-1079) z z)))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 1250 z z)))) z)) z)) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 285 z z)))) z))) (n 0 (n 1249 z (n 0 (n 0 z (n 0 z (n 0 z (n 855 z z)))) z)) z))), .le⟩
def r910 : Row := ⟨(n (-8218788) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-1079) z z)))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 1249 z z)))) z)) z)) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 284 z z)))) z))) (n 0 (n 1249 z (n 0 (n 0 z (n 0 z (n 0 z (n 855 z z)))) z)) z))), .le⟩
def r911 : Row := ⟨(n (-8144175) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-1079) z z)))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 1249 z z)))) z)) z)) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 284 z z)))) z))) (n 0 (n 1249 z (n 0 (n 0 z (n 0 z (n 0 z (n 855 z z)))) z)) z))), .le⟩
def r912 : Row := ⟨(n (-8113225) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-1079) z z)))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 1249 z z)))) z)) z)) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 284 z z)))) z))) (n 0 (n 1249 z (n 0 (n 0 z (n 0 z (n 0 z (n 855 z z)))) z)) z))), .le⟩
def r913 : Row := ⟨(n (-72692046) (n 235 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-970) z z)))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 1326 z z)))) z)) z)) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 284 z z)))) z))) (n 0 (n 1495 z (n 0 (n 0 z (n 0 z (n 0 z (n 384 z z)))) z)) z))), .le⟩
def r914 : Row := ⟨(n (-201721429) (n 706 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-759) z z)))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 1437 z z)))) z)) z)) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 284 z z)))) z))) (n 0 (n 1962 z (n 0 (n 0 z (n 0 z (n 0 z (n (-559) z z)))) z)) z))), .le⟩
def r915 : Row := ⟨(n (-356502766) (n 1272 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-520) z z)))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 1497 z z)))) z)) z)) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 284 z z)))) z))) (n 0 (n 2478 z (n 0 (n 0 z (n 0 z (n 0 z (n (-1690) z z)))) z)) z))), .le⟩
def r916 : Row := ⟨(n (-549979437) (n 1979 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-245) z z)))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 1460 z z)))) z)) z)) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 284 z z)))) z))) (n 0 (n 3055 z (n 0 (n 0 z (n 0 z (n 0 z (n (-3103) z z)))) z)) z))), .le⟩
def r917 : Row := ⟨(n 1 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z)))))) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))) z)))), .le⟩
def r918 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z) (n 0 z (n 0 z (n 0 z (n (-1) z z)))))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z) z)) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z))))), .le⟩
def r919 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z) (n 0 z (n 0 z (n 0 z (n (-1) z z)))))) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))) z))) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z) z)) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z) (n 0 z (n 0 z (n 0 z (n (-1) z z))))) z)))), .le⟩
def r920 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))) z)) z)), .le⟩
def r921 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 1 z z)))))) z)) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))) z)) z)), .le⟩
def r922 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z) z) z)))), .le⟩
def r923 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))) z))) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 1 z z)))))) z))), .le⟩
def r924 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))) z))) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 1 z z)))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z) z) z)))), .le⟩
def r925 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z) (n 0 z (n 0 z (n 0 z (n (-2) z z)))))) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z)))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z) (n 0 z (n 0 z (n 0 z (n (-1) z z)))))) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 1 z z))))))))), .le⟩
def r926 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))) z)))), .le⟩
def r927 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 1 z z))))))) z) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))) z)))), .le⟩
def r928 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 1 z z))))))) z) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))) z)))), .le⟩
def r929 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 z (n (-2) z z)))))) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z) (n 0 z (n 0 z (n 0 z (n (-2) z z)))))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)) z)) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z))) z))), .le⟩
def r930 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z)))))) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z) z)) z) z)), .le⟩
def r931 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z)))))) z) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 1 z z))))))) z)), .le⟩
def r932 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z)))))) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 1 z z))))))) z)), .le⟩
def r933 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z)))))) z) z)), .le⟩
def r934 : Row := ⟨(n 1482269 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-2097152) z z))))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-2097152) z z)))))) z)) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-2097152) z z))))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-2097152) z z)))))) z))), .le⟩
def r935 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z) (n 0 z (n 0 z (n 0 z (n (-1) z z)))))) z))), .le⟩
def r936 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z) (n 0 z (n 0 z (n 0 z (n (-1) z z))))))) z) z), .le⟩
def r937 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z) (n 0 z (n 0 z (n 0 z (n (-1) z z))))))) z)), .le⟩
def r938 : Row := ⟨(n (-15) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 1048576 z z) z) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 z (n (-524288) z z)))))))) z), .le⟩
def r939 : Row := ⟨(n 10485745 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1048576) z z) z) z) z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 10485760 z z) z) z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 4194304 z z) z) z) z) z) z) z))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 1048576 z z) z) z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 8388608 z z) z) z) z) (n 0 (n 0 (n 0 (n (-4194304) z z) z) z) z)) z) z)) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-2097152) z z))))))))), .le⟩
def r940 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z)) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z)) z) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z) (n 0 z (n 0 z (n 0 z (n (-2) z z))))))))), .le⟩
def r941 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-3) z z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z))) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 2 z z) z) z) z) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n (-3) z z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z))) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 3 z z) z) z) z) z)) (n 0 z (n 0 z (n 0 z (n 0 z (n (-2) z z))))))))), .le⟩
def r942 : Row := ⟨(n (-15) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1048576) z z) z) z) z) z) z) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 3145728 z z) z) z) z) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 1048576 z z) z) z) z) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 1048576 z z) z) z) z) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 1048576 z z) z) z) z) z)) z)))), .le⟩
def r943 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z) z)) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z)) z) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z) z)) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z) z))))), .le⟩
def r944 : Row := ⟨(n (-15) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1048576) z z) z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 1048576 z z) z) z) z) z) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 1048576 z z) z) z) z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 1048576 z z) z) z) z) z) z)) z))), .le⟩
def r945 : Row := ⟨(n (-15) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 1048576 z z) z) z) z) z)) z) z) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1048576) z z) z) z) z) z) z) z)) z)), .le⟩
def r946 : Row := ⟨(n (-15) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 2097152 z z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 1048576 z z) z) z) z) z)) z) z) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1048576) z z) z) z) z) z) z) z)) z)), .le⟩
def r947 : Row := ⟨(n (-15) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 2097152 z z) z) z) z)) z) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-2097152) z z) z) z) z) z)) z)) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 2097152 z z) z) z) z) z))))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 2097152 z z) z) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1048576) z z) z) z) z) z) z) (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1048576) z z) z) z) z) z)))) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-2097152) z z) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1048576) z z) z) z) z) z) z))))), .le⟩
def r948 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z)) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z)) z)))), .le⟩
def r949 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z))) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)) z)))), .le⟩
def r950 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z)) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z) z)))), .le⟩
def r951 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z)))) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z)) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z) z)))), .le⟩
def r952 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z) z)))), .le⟩
def r953 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z)) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z) z))))), .le⟩
def r954 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z)) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z)) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z)) z) z) z))), .le⟩
def r955 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z) z))) z) z), .le⟩
def r956 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z)) z) z) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z)) z) z)), .le⟩
def r957 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z) z))) z)), .le⟩
def r958 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z)) z) z) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z)) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z)))))), .le⟩
def r959 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z) z))))), .le⟩
def r960 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)) z) z) z) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z)) z)))), .le⟩
def r961 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z)))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)) z) z)) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z)))) z)), .le⟩
def r962 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z)) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z)) z) z) z) z)), .le⟩
def r963 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z)) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z)) z) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)) z)))), .le⟩
def r964 : Row := ⟨(n 5242874 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1048575) z z) z) z) z)) z) z)) z)), .le⟩
def r965 : Row := ⟨(n (-28) z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 5 z z) z) z) z)) z) z)) z)), .le⟩
def r966 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z)) z)))), .le⟩
def r967 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z)) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z) z) z) z)), .le⟩
def r968 : Row := ⟨(n (-15) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 2097152 z z) z) z) z) z)) z) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 1048576 z z) z) z) z) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 1048576 z z) z) z) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1048576) z z) z) z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-2097152) z z) z) z) z) z)) z)))), .le⟩
def r969 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z) z) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z) z)) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)))))), .le⟩
def r970 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z))) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z)) z)))), .le⟩
def r971 : Row := ⟨(n (-15) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 2097152 z z) z) z) z) z)) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1048576) z z) z) z) z) z)))) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 1048576 z z) z) z) z) z)) z))) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1048576) z z) z) z) z) z)) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 1048576 z z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n (-2097152) z z) z) z) z) z)) z)))), .le⟩
def r972 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z)) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)) z) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z)) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z))))), .le⟩
def r973 : Row := ⟨(n 1572849 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 1048576 z z) z) z) z) z) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-524288) z z) z) z) z)) z) z)) z)), .le⟩
def r974 : Row := ⟨(n 2621425 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 1048576 z z) z) z) z) z) z) z) z) z) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-524288) z z) z) z) z)) z) z)) z)), .le⟩
def r975 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 3 z z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z))) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-2) z z) z) z) z) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 3 z z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z))) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-3) z z) z) z) z) z)) (n 0 z (n 0 z (n 0 z (n 0 z (n 2 z z))))))))), .le⟩
def r976 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z) z)) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z) z)) z) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 2 z z))))))))), .le⟩
def r977 : Row := ⟨(n 1572849 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-4194304) z z) z) z) z) z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 2097152 z z) z) z) z) (n 0 (n 0 (n 0 (n (-1048576) z z) z) z) z)) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 5242880 z z) z) z) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 2097152 z z))))))))), .le⟩
def r978 : Row := ⟨(n 262129 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-2097152) z z) z) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 524288 z z)))))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-524288) z z) z) z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 1048576 z z) z) z) z) (n 0 (n 0 (n 0 (n (-262144) z z) z) z) z)) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 2097152 z z) z) z) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 1048576 z z))))))))), .le⟩
def r979 : Row := ⟨(n (-15) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-524288) z z) z) z) z) z) z) z) z) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-2097152) z z) z) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 2621440 z z)))))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-524288) z z) z) z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 1048576 z z) z) z) z) z) z) z)) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 1048576 z z))))))))), .le⟩
def r980 : Row := ⟨(n 1048574 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 6291456 z z))))))) z) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1048575) z z) z) z) z)) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 10485760 z z))))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 2097152 z z)))))) z))), .le⟩
def r981 : Row := ⟨(n 524273 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1048576) z z) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 4194304 z z))))))) z) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-524288) z z) z) z) z)) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1048576) z z) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 6291456 z z))))))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1048576) z z) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 2097152 z z)))))) z))), .le⟩
def r982 : Row := ⟨(n 5242874 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 2097152 z z)))))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 4194304 z z)))))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1048575) z z) z) z) z)) z) z)) z)), .le⟩
def r983 : Row := ⟨(n (-15) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1048576) z z) z) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 2097152 z z)))))) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 1048576 z z) z) z) z) z)) z))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 3145728 z z) z) z) z)) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1048576) z z) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 2097152 z z)))))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 1048576 z z) z) z) z) z)) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 1048576 z z) z) z) z)) z) z) z))), .le⟩
def r984 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 2 z z)))))) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z)) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 2 z z)))))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z)) z)) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z))) z))), .le⟩
def r985 : Row := ⟨(n (-15) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 3145728 z z) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 2097152 z z)))))) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-2097152) z z) z) z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-4194304) z z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 4194304 z z) z) z) z) z)) z))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1048576) z z) z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 3145728 z z) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 2097152 z z)))))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 3145728 z z) z) z) z) z)) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 1048576 z z) z) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 2097152 z z))))))))), .le⟩
def r986 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 2 z z)))))) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z) z)))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 1 z z)))))) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 1 z z))))) (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))))))), .le⟩
def r987 : Row := ⟨(n (-15) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 2097152 z z)))))) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1048576) z z) z) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 1048576 z z)))))) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 1048576 z z))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 1048576 z z))))))))), .le⟩
def r988 : Row := ⟨(n (-15) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 1048576 z z) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1048576) z z) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 3145728 z z)))))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 2097152 z z) z) z) z) z)) z)) z) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1048576) z z) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 2097152 z z)))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1048576) z z) z) z) z) z) z) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 1048576 z z) z) z) z) (n 0 z (n 0 z (n 1048576 z z))))) (n 0 z (n 0 z (n 0 z (n 0 z (n (-1048576) z z))))))))), .le⟩
def r989 : Row := ⟨(n (-15) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1048576) z z) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 4194304 z z)))))) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 1048576 z z) z) z) z) z)) z))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1048576) z z) z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1048576) z z) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 2097152 z z)))))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 1048576 z z) z) z) z) z)) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 2097152 z z))))) z)))), .le⟩
def r990 : Row := ⟨(n (-15) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1048576) z z) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 4194304 z z)))))) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1048576) z z) z) z) z) z) z) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 1048576 z z))))) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1048576) z z) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 2097152 z z)))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1048576) z z) z) z) z) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1048576) z z) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 2097152 z z))))) z)))), .le⟩
def r991 : Row := ⟨(n 10485745 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1048576) z z) z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n (-5242880) z z) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 35651584 z z)))))) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 4194304 z z) z) z) z) (n 0 z (n 0 z (n 4194304 z z))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n (-8388608) z z) z) z) z) z) z)))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 20971520 z z) z) z) z)) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n (-5242880) z z) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 18874368 z z)))))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-4194304) z z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 3145728 z z) z) z) z) z)) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 10485760 z z) z) z) z)) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-3145728) z z) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 16777216 z z))))) z)))), .le⟩
def r992 : Row := ⟨(n 10485745 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1048576) z z) z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n (-5242880) z z) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 35651584 z z)))))) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 4194304 z z) z) z) z) (n 0 z (n 0 z (n 4194304 z z))))) z))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 12582912 z z) z) z) z)) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n (-5242880) z z) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 18874368 z z)))))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-4194304) z z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 3145728 z z) z) z) z) z)) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 2097152 z z) z) z) z)) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-3145728) z z) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 16777216 z z))))) z)))), .le⟩
def r993 : Row := ⟨(n (-15) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-5242880) z z) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 35651584 z z)))))) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-10485760) z z) z) z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-4194304) z z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 4194304 z z) z) z) z) (n 0 z (n 0 z (n 4194304 z z))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n (-8388608) z z) z) z) z) z) z)))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1048576) z z) z) z) z) (n 0 (n 0 (n 0 (n 20971520 z z) z) z) z)) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n (-5242880) z z) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 18874368 z z)))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-8388608) z z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 3145728 z z) z) z) z) z)) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 10485760 z z) z) z) z)) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-3145728) z z) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 16777216 z z))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 2097152 z z))))))))), .le⟩
def r994 : Row := ⟨(n (-15) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-5242880) z z) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 35651584 z z)))))) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-10485760) z z) z) z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-4194304) z z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 4194304 z z) z) z) z) (n 0 z (n 0 z (n 4194304 z z))))) z))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1048576) z z) z) z) z) (n 0 (n 0 (n 0 (n 12582912 z z) z) z) z)) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n (-5242880) z z) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 18874368 z z)))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-8388608) z z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 3145728 z z) z) z) z) z)) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 2097152 z z) z) z) z)) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-3145728) z z) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 16777216 z z))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 2097152 z z))))))))), .le⟩
def r995 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 1 z z)))))) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 1 z z))))) z))) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z)) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 1 z z))))) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 1 z z))))) z)))), .le⟩
def r996 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 1 z z)))))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 1 z z))))) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z)) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 1 z z))))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 1 z z))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z) z))))), .le⟩
def r997 : Row := ⟨(n (-1) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 1 z z)))))) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 1 z z))))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 1 z z))))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 1 z z))))) z)))), .le⟩
def r998 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-2097152) z z))))) z)) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 1 z z)))) z))))), .eq⟩
def r999 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 1 z z))))) z) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-2097152) z z))))) z))) z), .eq⟩
def r1000 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-2097152) z z)))))) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 1 z z))))) z) z) z)), .eq⟩
def r1001 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 1 z z)))))) z) z)), .eq⟩
def r1002 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z)))))) z) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 1 z z))))))) z)), .eq⟩
def r1003 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 1 z z)))) z)))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1048575) z z) z) z) z)) z) z)) z)), .eq⟩
def r1004 : Row := ⟨(n (-1482999) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 2097152 z z))))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 2097152 z z)))))) z)) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 2097152 z z))))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 2097152 z z)))))) z))), .le⟩
def r1005 : Row := ⟨(n 1048574 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 6291456 z z))))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-2097152) z z)))))) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z)))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 10485760 z z))))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 2097152 z z)))))) z))), .le⟩
def r1006 : Row := ⟨(n (-1069545) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-6291456) z z))))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 2097152 z z)))))) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 1 z z)))) z)))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-10485760) z z))))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-2097152) z z)))))) z))), .le⟩
def r1007 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-2097152) z z) z) z) z) z) z) z) z) z) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 1 z z))))) z) z))), .le⟩
def r1008 : Row := ⟨(n 57671610 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-10) z z))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n (-10485760) z z) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 71303168 z z)))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 31457280 z z))))))) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-10) z z))))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 8388608 z z))))) (n 0 (n 0 z (n 0 z (n 0 z (n (-19) z z)))) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-10) z z))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n (-10485760) z z) z) z) z) z) z)) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 8388608 z z))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 52428800 z z))))))) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 15 z z))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 10485760 z z)))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-6291456) z z) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 33554432 z z))))) (n 0 (n 0 z (n 0 z (n 0 z (n (-14) z z)))) z))))), .le⟩
def r1009 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-2097152) z z) z) z) z) z) z) z) z) z) (n 1 z z)), .eq⟩
def r1010 : Row := ⟨(n 2097152 (n 0 (n 1 z z) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-2097152) z z) z) z) z) z) z) z) z) z)), .eq⟩
def r1011 : Row := ⟨(n 2097152 (n 0 (n 0 z (n 2 z z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-2097152) z z) z) z) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-1048576) z z)))))))) (n 1 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-2097152) z z) z) z) z) z) z) z)) z)), .eq⟩
def r1012 : Row := ⟨(n 1048576 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 4194304 z z) z) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 z (n (-5242880) z z)))))))) (n 0 (n 4 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-2097152) z z) z) z) z) z) z) z)) (n 1 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-2097152) z z))))))))), .eq⟩
def r1013 : Row := ⟨(n (-5242874) (n (-1) z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 1 z z)))) z)))) z), .eq⟩
def r1014 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z)) z)) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 1 z z)))) z))))), .eq⟩
def r1015 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 1 z z))))) z) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 1 z z)))) z)) z)) (n 0 z (n 0 (n (-1) z z) z))), .eq⟩
def r1016 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 1 z z))))) z) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z)) z))), .eq⟩
def r1017 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 1 z z))))) (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z))) z) z), .eq⟩
def r1018 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))) z) z)) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 1 z z)))) z))) z)), .eq⟩
def r1019 : Row := ⟨(n 11009985 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-2) z z)))) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-3) z z))))) z) z) (n 0 (n (-3) z z) z))), .le⟩
def r1020 : Row := ⟨(n (-5518542) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 1 z z)))) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-2) z z))))) z) z) z)), .le⟩
def r1021 : Row := ⟨(n (-318677137914) (n 1206632 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-98975) z z)))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 1367804 z z)))) z)) z)) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-100585) z z)))) z))) (n 0 (n 1430426 z (n 0 (n 0 z (n 0 z (n 0 z (n (-1447522) z z)))) z)) z))), .le⟩
def r1022 : Row := ⟨(n (-317864298651) (n 1199777 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-99229) z z)))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 1367804 z z)))) z)) z)) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-100585) z z)))) z))) (n 0 (n 1430426 z (n 0 (n 0 z (n 0 z (n 0 z (n (-1452164) z z)))) z)) z))), .le⟩
def r1023 : Row := ⟨(n (-317196669767) (n 1192923 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-99484) z z)))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 1367803 z z)))) z)) z)) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-100585) z z)))) z))) (n 0 (n 1430426 z (n 0 (n 0 z (n 0 z (n 0 z (n (-1456806) z z)))) z)) z))), .le⟩
def r1024 : Row := ⟨(n (-316674251295) (n 1186068 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-99739) z z)))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 1367804 z z)))) z)) z)) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-100585) z z)))) z))) (n 0 (n 1430425 z (n 0 (n 0 z (n 0 z (n 0 z (n (-1461449) z z)))) z)) z))), .le⟩
def r1025 : Row := ⟨(n 5 (n (-2) (n 0 (n 1 z z) (n 4 z z)) z) (n 2 z z)), .le⟩
def r1026 : Row := ⟨(n 3 (n (-2) (n 0 (n 5 z z) z) z) (n 0 (n 8 z z) (n 2 z z))), .le⟩
def r1027 : Row := ⟨(n 0 (n 0 (n 0 (n 1 z z) z) z) z), .eq⟩
def r1028 : Row := ⟨(n 4 (n (-1) (n 0 z (n 4 z z)) (n 1 z z)) (n 1 z z)), .le⟩
def r1029 : Row := ⟨(n 1048575 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 2097152 z z)))))))) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-2097152) z z) z) z) z) z) z) z) z))), .lt⟩
def r1030 : Row := ⟨(n 1048575 (n 0 (n 0 (n 1 z z) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 2097152 z z)))))))) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-2097152) z z) z) z) z) z) z) z) z))), .eq⟩
def r1031 : Row := ⟨(n (-1048575) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-2097152) z z)))))))) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 2097152 z z) z) z) z) z) z) z) z))), .le⟩
def r1032 : Row := ⟨(n 0 (n (-1) (n 0 (n 4 z z) z) z) (n 1 z z)), .le⟩
def r1033 : Row := ⟨(n 2 (n (-1) (n 1 z z) z) (n 0 (n 0 z (n 2 z z)) z)), .le⟩
def r1034 : Row := ⟨(n (-1) (n 0 (n 0 (n 1 z z) (n (-2) z z)) z) (n (-1) (n 4 z z) (n 1 z z))), .eq⟩
def r1035 : Row := ⟨(n 0 (n 0 (n 0 (n (-1) z z) z) z) (n 0 (n 0 z (n 1 z z)) z)), .le⟩
def r1036 : Row := ⟨(n 1 (n (-1) (n 0 (n 4 z z) z) (n (-1) z z)) (n 1 z z)), .le⟩
def r1037 : Row := ⟨(n 2 (n 0 z (n (-1) z z)) z), .le⟩
def r1038 : Row := ⟨(n 2 (n 0 (n 1 (n (-4) z z) z) z) (n (-1) (n 0 z (n 2 z z)) z)), .eq⟩
def r1039 : Row := ⟨(n 0 (n 0 (n 0 (n 1 z z) z) z) (n 0 (n 0 z (n (-1) z z)) z)), .eq⟩
def r1040 : Row := ⟨(n 1 (n 0 (n 0 (n (-1) z z) (n 2 z z)) z) (n 1 (n (-4) z z) (n (-1) z z))), .le⟩
def r1041 : Row := ⟨(n (-1) (n 0 (n 0 z (n (-2) z z)) z) (n (-1) (n 4 z (n 1 z z)) (n 1 z z))), .eq⟩
def r1042 : Row := ⟨(n 0 (n 0 (n 0 (n 1 z z) z) z) (n 0 (n 0 z (n (-1) z z)) z)), .le⟩
end RowTable
namespace j0
open RowTable
def rows : Array Row := #[
  r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28,r29,r30,r31,
  r32,r33,r34,r35,r36,r37,r38,r39,r40,r41,r42,r43,r44,r45,r46,r47,r48,r49,r50,r51,r52,r53,r54,r55,r56,r57,r58,r59,r60,r61,r62,r63,
  r64,r65,r66,r67,r68,r69,r70,r71,r72,r73,r74,r75,r76,r77,r78,r79,r80,r81,r82,r83,r84,r85,r86,r87,r88,r89,r90,r91,r92,r93,r94,r95,
  r96,r97,r98,r99,r100,r101,r102,r103,r104,r105,r106,r107,r108,r109,r110,r111,r112,r113,r114,r115,r116,r117,r118,r119,r120,r121,r122,r123,r124,r125,r126,r127,
  r128,r129,r130,r131,r132,r133,r134,r135,r136,r137,r138,r139,r140,r141,r142,r143,r144,r145,r146,r147,r148,r149,r150,r151,r152,r153,r154,r155,r156,r157,r158,r159,
  r160,r161,r162,r163,r164,r165,r166,r167,r168,r169,r170,r171,r172,r173,r174,r175,r176,r177,r178,r179,r180,r181,r182,r183,r184,r185,r186,r187,r188,r189,r190,r191,
  r192,r193,r194,r195,r196,r197,r198,r199,r200,r201,r202,r203,r204,r205,r206,r207,r208,r209,r210,r211,r212,r213,r214,r215,r216,r217,r218,r219,r220,r221,r222,r223,
  r224,r225,r226,r227,r228,r229,r230,r231,r232,r233,r234,r235,r236,r237,r238,r239,r240,r241,r242,r243,r244,r245,r246,r247,r248,r249,r250,r251,r252,r253,r254,r255,
  r256,r257,r258,r259,r260,r261,r262,r263,r264,r265,r266,r267,r268,r269,r270,r271,r272,r273,r274,r275,r276,r277,r278,r279,r280,r281,r282,r283,r284,r285,r286,r287,
  r288,r289,r290,r291,r292,r293,r294,r295,r296,r297,r298,r299,r300,r301,r302,r303,r304,r305,r306,r307,r308,r309,r310,r311,r312,r313,r314,r315,r316,r317,r318,r319,
  r320,r321,r322,r323,r324,r325,r326,r327,r328,r329,r330,r331,r332,r333,r334,r335,r336,r337,r338,r339,r340,r341,r342,r343,r344,r345,r346,r347,r348,r349,r350,r351,
  r352,r353,r354,r355,r356,r357,r358,r359,r360,r361,r362,r363,r364,r365,r366,r367,r368,r369,r370,r371,r372,r373,r374,r375,r376,r377,r378,r379,r380,r381,r382,r383,
  r384,r385,r386,r387,r388,r389,r390,r391,r392,r393,r394,r395,r396,r397,r398,r399,r400,r401,r402,r403,r404,r405,r406,r407,r408,r409,r410,r411,r412,r413,r414,r415,
  r416,r417,r418,r419,r420,r421,r422,r423,r424,r425,r426,r427,r428,r429,r430,r431,r432,r433,r434,r435,r436,r437,r438,r439,r440,r441,r442,r443,r444,r445,r446,r447,
  r448,r449,r450,r451,r452,r453,r454,r455,r456,r457,r458,r459,r460,r461,r462,r463,r464,r465,r466,r467,r468,r469,r470,r471,r472,r473,r474,r475,r476,r477,r478,r479,
  r480,r481,r482,r483,r484,r485,r486,r487,r488,r489,r490,r491,r492,r493,r494,r495,r496,r497,r498,r499,r500,r501,r502,r503,r504,r505,r506,r507,r508,r509,r510,r511,
  r512,r513,r514,r515,r516,r517,r518,r519,r520,r521,r522,r523,r524,r525,r526,r527,r528,r529,r530,r531,r532,r533,r534,r535,r536,r537,r538,r539,r540,r541,r542,r543,
  r544,r545,r546,r547,r548,r549,r550,r551,r552,r553,r554,r555,r556,r557,r558,r559,r560,r561,r562,r563,r564,r565,r566,r567,r568,r569,r570,r571,r572,r573,r574,r575,
  r576,r577,r578,r579,r580,r581,r582,r583,r584,r585,r586,r587,r588,r589,r590,r591,r592,r593,r594,r595,r596,r597,r598,r599,r600,r601,r602,r603,r604,r605,r606,r607,
  r608,r609,r610,r611,r612,r613,r614,r615,r616,r617,r618,r619,r620,r621,r622,r623,r624,r625,r626,r627,r628,r629,r630,r631,r632,r633,r634,r635,r636,r637,r638,r639,
  r640,r641,r642,r643,r644,r645,r646,r647,r648,r649,r650,r651,r652,r653,r654,r655,r656,r657,r658,r659,r660,r661,r662,r663,r664,r665,r666,r667,r668,r669,r670,r671,
  r672,r673,r674,r675,r676,r677,r678,r679,r680,r681,r682,r683,r684,r685,r686,r687,r688,r689,r690,r691,r692,r693,r694,r695,r696,r697,r698,r699,r700,r701,r702,r703,
  r704,r705,r706,r707,r708,r709,r710,r711,r712,r713,r714,r715,r716,r717,r718,r719,r720,r721,r722,r723,r724,r725,r726,r727,r728,r729,r730,r731,r732,r733,r734,r735,
  r736,r737,r738,r739,r740,r741,r742,r743,r744,r745,r746,r747,r748,r749,r750,r751,r752,r753,r754,r755,r756,r757,r758,r759,r760,r761,r762,r763,r764,r765,r766,r767,
  r768,r769,r770,r771,r772,r773,r774,r775,r776,r777,r778,r779,r780,r781,r782,r783,r784,r785,r786,r787,r788,r789,r790,r791,r792,r793,r794,r795,r796,r797,r798,r799,
  r800,r801,r802,r803,r804,r805,r806,r807,r808,r809,r810,r811,r812,r813,r814,r815,r816,r817,r818,r819,r820,r821,r822,r823,r824,r825,r826,r827,r828,r829,r830,r831,
  r832,r833,r834,r835,r836,r837,r838,r839,r840,r841,r842,r843,r844,r845,r846,r847,r848,r849,r850,r851,r852,r853,r854,r855,r856,r857,r858,r859,r860,r861,r862,r863,
  r864,r865,r866,r867,r868,r869,r870,r871,r872,r873,r874,r875,r876,r877,r878,r879,r880,r881,r882,r883,r884,r885,r886,r887,r888,r889,r890,r891,r892,r893,r894,r895,
  r896,r897,r898,r899,r900,r901,r902,r903,r904,r905,r906,r907,r908,r909,r910,r911,r912,r913,r914,r915,r916,r917,r918,r919,r920,r921,r922,r923,r924,r925,r926,r927,
  r928,r929,r930,r931,r932,r933,r934,r935,r936,r937,r938,r939,r940,r941,r942,r943,r944,r945,r946,r947,r948,r949,r950,r951,r952,r953,r954,r955,r956,r957,r958,r959,
  r960,r961,r962,r963,r964,r965,r966,r967,r968,r969,r970,r971,r972,r973,r974,r975,r976,r977,r978,r979,r980,r981,r982,r983,r984,r985,r986,r987,r988,r989,r990,r991,
  r992,r993,r994,r995,r996,r997,r998,r999,r1000,r1001,r1002,r1003,r1004,r1005,r1006,r1007,r1008,r1009,r1010,r1011,r1012,r1013,r1014,r1015,r1016,r1017,r1018,r1019,r1020,r1021,r1022,r1023,
  r1024,r1025,r1026,r1027,r1028,r1029,r1030,r1031,r1032,r1033,r1034,r1035,r1036,r1037,r1038,r1039,r1040,r1041,r1042
]
def Holds (x : ℕ → ℚ) (i : ℕ) : Prop := (sourceRow rows i).Holds x
def active0_0 (i : ℕ) : Bool := (i < 1027) || [1027,1028,1029,1030].contains i
def active0_1 (i : ℕ) : Bool := (i < 1027) || [1027,1028,1031].contains i
def active1_0 (i : ℕ) : Bool := (i < 1027) || [1029,1030,1032,1033,1034,1035].contains i
def active1_1 (i : ℕ) : Bool := (i < 1027) || [1027,1031,1032,1033,1034,1035].contains i
def active2_0 (i : ℕ) : Bool := (i < 1027) || [1029,1030,1034,1035,1036,1037,1038].contains i
def active2_1 (i : ℕ) : Bool := (i < 1027) || [1027,1031,1034,1035,1036,1037,1038].contains i
def active3_0 (i : ℕ) : Bool := (i < 1027) || [1029,1030,1032,1033,1039,1040].contains i
def active3_1 (i : ℕ) : Bool := (i < 1027) || [1027,1031,1032,1033,1039,1040].contains i
def active4_0 (i : ℕ) : Bool := (i < 1027) || [1029,1030,1036,1037,1038,1039,1040].contains i
def active4_1 (i : ℕ) : Bool := (i < 1027) || [1027,1031,1036,1037,1038,1039,1040].contains i
def active5_0 (i : ℕ) : Bool := (i < 1027) || [1029,1030,1032,1033,1041,1042].contains i
def active5_1 (i : ℕ) : Bool := (i < 1027) || [1027,1031,1032,1033,1041,1042].contains i
def active6_0 (i : ℕ) : Bool := (i < 1027) || [1029,1030,1036,1037,1038,1041,1042].contains i
def active6_1 (i : ℕ) : Bool := (i < 1027) || [1027,1031,1036,1037,1038,1041,1042].contains i
def active (branch : Fin 14) : ℕ → Bool := ![active0_0, active0_1, active1_0, active1_1, active2_0, active2_1, active3_0, active3_1, active4_0, active4_1, active5_0, active5_1, active6_0, active6_1] branch
def Satisfies (branch : Fin 14) (x : ℕ → ℚ) : Prop := ∀ i, active branch i = true → Holds x i
def common (i : ℕ) : Bool := i < 1027
def CommonSatisfies (x : ℕ → ℚ) : Prop := ∀ i, common i = true → Holds x i
def mw0 : ℤ := 134713190880
def mw1 : ℤ := 1296240258912
def mw2 : ℤ := 730444857216
def mw3 : ℤ := 209553852480
def mw4 : ℤ := 17462821040
def mw5 : ℤ := 785826946800
def mw6 : ℤ := 1167514320960
def mw7 : ℤ := 628661557440
def mw8 : ℤ := 263439128832
def mw9 : ℤ := 49394836656
def mw10 : ℤ := 502929245952
def mw11 : ℤ := 1939869948672
def mw12 : ℤ := 317324405184
def mw13 : ℤ := 1143565309248
def mw14 : ℤ := 52388463120
def mw15 : ℤ := 892100686272
def mw16 : ℤ := 10198132176
def mw17 : ℤ := 1206431464992
def mw18 : ℤ := 279405136640
def mw19 : ℤ := 146471150592
def mw20 : ℤ := 640636063296
def mw21 : ℤ := 152674949664
def mw22 : ℤ := 472992981312
def mw23 : ℤ := 622674304512
def mw24 : ℤ := 565795401696
def mw25 : ℤ := 1191463332672
def mw26 : ℤ := 1409998064544
def mw27 : ℤ := 778342880640
def mw28 : ℤ := 712483098432
def mw29 : ℤ := 999871238976
def mw30 : ℤ := 1580634772992
def mw31 : ℤ := 865158048096
def mw32 : ℤ := 733438483680
def mw33 : ℤ := 616687051584
def mw34 : ℤ := 359235175680
def mw35 : ℤ := 413120452032
def mw36 : ℤ := 922036950912
def mw37 : ℤ := 1412991691008
def mw38 : ℤ := 1053756515328
def mw39 : ℤ := 419107704960
def mw40 : ℤ := 1131590803392
def mw41 : ℤ := 16371394725
def mw42 : ℤ := 1092673659360
def mw43 : ℤ := 1038788383008
def mw44 : ℤ := 1032801130080
def mw45 : ℤ := 718470351360
def mw46 : ℤ := 1353119161728
def mw47 : ℤ := 314330778720
def mw48 : ℤ := 356241549216
def mw49 : ℤ := 59872529280
def mw50 : ℤ := 1526749496640
def mw51 : ℤ := 826240904064
def mw52 : ℤ := 526878257664
def mw53 : ℤ := 1879997419392
def mw54 : ℤ := 206560226016
def mw55 : ℤ := 939998709696
def mw56 : ℤ := 1113629044608
def mw57 : ℤ := 1239361356096
def mw58 : ℤ := 423598144656
def mw59 : ℤ := 739425736608
def mw60 : ℤ := 113757805632
def mw61 : ℤ := 1257323114880
def mw62 : ℤ := 772355627712
def mw63 : ℤ := 1266303994272
def mw64 : ℤ := 299362646400
def mw65 : ℤ := 1371080920512
def mw66 : ℤ := 679553207328
def mw67 : ℤ := 838215409920
def mw68 : ℤ := 637642436832
def mw69 : ℤ := 1784201372544
def mw70 : ℤ := 1505794111392
def mw71 : ℤ := 931224458304
def mw72 : ℤ := 886113433344
def mw73 : ℤ := 619680678048
def mw74 : ℤ := 523884631200
def mw75 : ℤ := 658597822080
def mw76 : ℤ := 844202662848
def mw77 : ℤ := 586750786944
def mw78 : ℤ := 1035794756544
def mw79 : ℤ := 769362001248
def mw80 : ℤ := 1227386850240
def mw81 : ℤ := 320318031648
def mw82 : ℤ := 505922872416
def mw83 : ℤ := 203566599552
def mw84 : ℤ := 957960468480
def mw85 : ℤ := 625667930976
def mw86 : ℤ := 832228156992
def mw87 : ℤ := 996877612512
def mw88 : ℤ := 1670443566912
def mw89 : ℤ := 266432755296
def mw90 : ℤ := 1466876967360
def mw91 : ℤ := 978915853728
def mw92 : ℤ := 1152546188640
def mw93 : ℤ := 883119806880
def mw94 : ℤ := 1640507302272
def mw95 : ℤ := 1565666640672
def mw96 : ℤ := 469999354848
def mw97 : ℤ := 157165389360
def mw98 : ℤ := 104776926240
def mw99 : ℤ := 261942315600
def mw100 : ℤ := 13628571840
def mw101 : ℤ := 59057144640
def mw102 : ℤ := 174628210400
def mw103 : ℤ := 349256420800
def mw104 : ℤ := -209553852480
def mw105 : ℤ := -419107704960
def mw106 : ℤ := 53386338608
def mw107 : ℤ := 49893774400
def mw108 : ℤ := 34925642080
def mw109 : ℤ := 139702568320
def mw110 : ℤ := 4736185152
def mw111 : ℤ := 54175702800
def mw112 : ℤ := 44368225056
def mw113 : ℤ := 163713947250
def mw114 : ℤ := -235748084040
def mw115 : ℤ := 39291347340
def mw116 : ℤ := 36017068395
def mw117 : ℤ := 583757160480
def mw118 : ℤ := 269426381760
def mw119 : ℤ := 10477692624
def mw120 : ℤ := 119745058560
def mw121 : ℤ := 2993626464
def mw122 : ℤ := -423598144656
def mw123 : ℤ := -538852763520
def mw124 : ℤ := -1167514320960
def mw125 : ℤ := 29936264640
def mw126 : ℤ := 556487223552
def mw127 : ℤ := 111512999040
def mw128 : ℤ := 18373361760
def mw129 : ℤ := 515743488
def mw130 : ℤ := 160159015824
def mw131 : ℤ := 179617587840
def wb0 : Weights := [(4,mw0),(6,mw1),(7,mw2),(9,mw3),(12,mw4),(15,mw5),(16,mw6),(17,mw7),(18,mw8),(21,mw9),(23,mw3),(24,mw10),(25,mw11),(29,mw12),(30,mw13)]
def wb0q : List (ℤ × Form) := [(mw0,RowTable.r4.form),(mw1,RowTable.r6.form),(mw2,RowTable.r7.form),(mw3,RowTable.r9.form),(mw4,RowTable.r12.form),(mw5,RowTable.r15.form),(mw6,RowTable.r16.form),(mw7,RowTable.r17.form),(mw8,RowTable.r18.form),(mw9,RowTable.r21.form),(mw3,RowTable.r23.form),(mw10,RowTable.r24.form),(mw11,RowTable.r25.form),(mw12,RowTable.r29.form),(mw13,RowTable.r30.form)]
theorem wb0_scan_common : scanOk common rows.toList 0 wb0 wb0q = true := by decide +kernel
theorem wb0_valid_common : valid rows common wb0 = true := (scan_valid_pairs rows common wb0 wb0q wb0_scan_common).1
theorem wb0q_eq : pairs rows wb0 = wb0q := (scan_valid_pairs rows common wb0 wb0q wb0_scan_common).2
def wb1 : Weights := [(35,mw14),(37,mw15),(40,mw16),(42,mw7),(43,mw17),(44,mw18),(48,mw19),(49,mw20),(55,mw3),(57,mw21)]
def wb1q : List (ℤ × Form) := [(mw14,RowTable.r35.form),(mw15,RowTable.r37.form),(mw16,RowTable.r40.form),(mw7,RowTable.r42.form),(mw17,RowTable.r43.form),(mw18,RowTable.r44.form),(mw19,RowTable.r48.form),(mw20,RowTable.r49.form),(mw3,RowTable.r55.form),(mw21,RowTable.r57.form)]
theorem wb1_scan_common : scanOk common rows.toList 0 wb1 wb1q = true := by decide +kernel
theorem wb1_valid_common : valid rows common wb1 = true := (scan_valid_pairs rows common wb1 wb1q wb1_scan_common).1
theorem wb1q_eq : pairs rows wb1 = wb1q := (scan_valid_pairs rows common wb1 wb1q wb1_scan_common).2
def wb2 : Weights := [(65,mw22),(69,mw23),(72,mw4),(75,mw7),(76,mw24),(77,mw25),(81,mw26),(82,mw27),(83,mw28),(84,mw29),(88,mw30),(90,mw31),(92,mw18),(94,mw32)]
def wb2q : List (ℤ × Form) := [(mw22,RowTable.r65.form),(mw23,RowTable.r69.form),(mw4,RowTable.r72.form),(mw7,RowTable.r75.form),(mw24,RowTable.r76.form),(mw25,RowTable.r77.form),(mw26,RowTable.r81.form),(mw27,RowTable.r82.form),(mw28,RowTable.r83.form),(mw29,RowTable.r84.form),(mw30,RowTable.r88.form),(mw31,RowTable.r90.form),(mw18,RowTable.r92.form),(mw32,RowTable.r94.form)]
theorem wb2_scan_common : scanOk common rows.toList 0 wb2 wb2q = true := by decide +kernel
theorem wb2_valid_common : valid rows common wb2 = true := (scan_valid_pairs rows common wb2 wb2q wb2_scan_common).1
theorem wb2q_eq : pairs rows wb2 = wb2q := (scan_valid_pairs rows common wb2 wb2q wb2_scan_common).2
def wb3 : Weights := [(96,mw18),(97,mw33),(99,mw34),(102,mw35),(103,mw3),(105,mw36),(108,mw37),(110,mw38),(111,mw39),(120,mw40),(122,mw14)]
def wb3q : List (ℤ × Form) := [(mw18,RowTable.r96.form),(mw33,RowTable.r97.form),(mw34,RowTable.r99.form),(mw35,RowTable.r102.form),(mw3,RowTable.r103.form),(mw36,RowTable.r105.form),(mw37,RowTable.r108.form),(mw38,RowTable.r110.form),(mw39,RowTable.r111.form),(mw40,RowTable.r120.form),(mw14,RowTable.r122.form)]
theorem wb3_scan_common : scanOk common rows.toList 0 wb3 wb3q = true := by decide +kernel
theorem wb3_valid_common : valid rows common wb3 = true := (scan_valid_pairs rows common wb3 wb3q wb3_scan_common).1
theorem wb3q_eq : pairs rows wb3 = wb3q := (scan_valid_pairs rows common wb3 wb3q wb3_scan_common).2
def wb4 : Weights := [(135,mw41),(140,mw42),(142,mw43),(143,mw44),(146,mw45),(147,mw46),(151,mw47),(157,mw18)]
def wb4q : List (ℤ × Form) := [(mw41,RowTable.r135.form),(mw42,RowTable.r140.form),(mw43,RowTable.r142.form),(mw44,RowTable.r143.form),(mw45,RowTable.r146.form),(mw46,RowTable.r147.form),(mw47,RowTable.r151.form),(mw18,RowTable.r157.form)]
theorem wb4_scan_common : scanOk common rows.toList 0 wb4 wb4q = true := by decide +kernel
theorem wb4_valid_common : valid rows common wb4 = true := (scan_valid_pairs rows common wb4 wb4q wb4_scan_common).1
theorem wb4q_eq : pairs rows wb4 = wb4q := (scan_valid_pairs rows common wb4 wb4q wb4_scan_common).2
def wb5 : Weights := [(160,mw48),(167,mw49),(170,mw50),(175,mw18),(180,mw51),(181,mw14),(183,mw52),(185,mw3),(186,mw49),(187,mw53),(190,mw14),(191,mw52)]
def wb5q : List (ℤ × Form) := [(mw48,RowTable.r160.form),(mw49,RowTable.r167.form),(mw50,RowTable.r170.form),(mw18,RowTable.r175.form),(mw51,RowTable.r180.form),(mw14,RowTable.r181.form),(mw52,RowTable.r183.form),(mw3,RowTable.r185.form),(mw49,RowTable.r186.form),(mw53,RowTable.r187.form),(mw14,RowTable.r190.form),(mw52,RowTable.r191.form)]
theorem wb5_scan_common : scanOk common rows.toList 0 wb5 wb5q = true := by decide +kernel
theorem wb5_valid_common : valid rows common wb5 = true := (scan_valid_pairs rows common wb5 wb5q wb5_scan_common).1
theorem wb5q_eq : pairs rows wb5 = wb5q := (scan_valid_pairs rows common wb5 wb5q wb5_scan_common).2
def wb6 : Weights := [(193,mw3),(195,mw54),(199,mw55),(200,mw56),(201,mw57),(202,mw58),(203,mw59),(205,mw60),(208,mw14),(210,mw61),(211,mw39),(213,mw51),(216,mw51),(218,mw62),(219,mw47),(220,mw14)]
def wb6q : List (ℤ × Form) := [(mw3,RowTable.r193.form),(mw54,RowTable.r195.form),(mw55,RowTable.r199.form),(mw56,RowTable.r200.form),(mw57,RowTable.r201.form),(mw58,RowTable.r202.form),(mw59,RowTable.r203.form),(mw60,RowTable.r205.form),(mw14,RowTable.r208.form),(mw61,RowTable.r210.form),(mw39,RowTable.r211.form),(mw51,RowTable.r213.form),(mw51,RowTable.r216.form),(mw62,RowTable.r218.form),(mw47,RowTable.r219.form),(mw14,RowTable.r220.form)]
theorem wb6_scan_common : scanOk common rows.toList 0 wb6 wb6q = true := by decide +kernel
theorem wb6_valid_common : valid rows common wb6 = true := (scan_valid_pairs rows common wb6 wb6q wb6_scan_common).1
theorem wb6q_eq : pairs rows wb6 = wb6q := (scan_valid_pairs rows common wb6 wb6q wb6_scan_common).2
def wb7 : Weights := [(224,mw63),(226,mw64),(231,mw65),(233,mw39),(234,mw66),(238,mw5),(240,mw7),(248,mw14),(251,mw67),(252,mw54),(255,mw68)]
def wb7q : List (ℤ × Form) := [(mw63,RowTable.r224.form),(mw64,RowTable.r226.form),(mw65,RowTable.r231.form),(mw39,RowTable.r233.form),(mw66,RowTable.r234.form),(mw5,RowTable.r238.form),(mw7,RowTable.r240.form),(mw14,RowTable.r248.form),(mw67,RowTable.r251.form),(mw54,RowTable.r252.form),(mw68,RowTable.r255.form)]
theorem wb7_scan_common : scanOk common rows.toList 0 wb7 wb7q = true := by decide +kernel
theorem wb7_valid_common : valid rows common wb7 = true := (scan_valid_pairs rows common wb7 wb7q wb7_scan_common).1
theorem wb7q_eq : pairs rows wb7 = wb7q := (scan_valid_pairs rows common wb7 wb7q wb7_scan_common).2
def wb8 : Weights := [(257,mw69),(260,mw70),(262,mw71),(265,mw72),(266,mw57),(267,mw31),(268,mw34),(270,mw18),(271,mw73),(273,mw74),(274,mw75),(275,mw14),(276,mw5),(278,mw14),(280,mw18),(281,mw67),(282,mw4),(284,mw14),(285,mw7),(286,mw7)]
def wb8q : List (ℤ × Form) := [(mw69,RowTable.r257.form),(mw70,RowTable.r260.form),(mw71,RowTable.r262.form),(mw72,RowTable.r265.form),(mw57,RowTable.r266.form),(mw31,RowTable.r267.form),(mw34,RowTable.r268.form),(mw18,RowTable.r270.form),(mw73,RowTable.r271.form),(mw74,RowTable.r273.form),(mw75,RowTable.r274.form),(mw14,RowTable.r275.form),(mw5,RowTable.r276.form),(mw14,RowTable.r278.form),(mw18,RowTable.r280.form),(mw67,RowTable.r281.form),(mw4,RowTable.r282.form),(mw14,RowTable.r284.form),(mw7,RowTable.r285.form),(mw7,RowTable.r286.form)]
theorem wb8_scan_common : scanOk common rows.toList 0 wb8 wb8q = true := by decide +kernel
theorem wb8_valid_common : valid rows common wb8 = true := (scan_valid_pairs rows common wb8 wb8q wb8_scan_common).1
theorem wb8q_eq : pairs rows wb8 = wb8q := (scan_valid_pairs rows common wb8 wb8q wb8_scan_common).2
def wb9 : Weights := [(288,mw39),(289,mw7),(292,mw7),(297,mw7),(303,mw76),(304,mw55),(305,mw7),(307,mw77),(308,mw39),(309,mw18),(316,mw24),(317,mw18),(319,mw7)]
def wb9q : List (ℤ × Form) := [(mw39,RowTable.r288.form),(mw7,RowTable.r289.form),(mw7,RowTable.r292.form),(mw7,RowTable.r297.form),(mw76,RowTable.r303.form),(mw55,RowTable.r304.form),(mw7,RowTable.r305.form),(mw77,RowTable.r307.form),(mw39,RowTable.r308.form),(mw18,RowTable.r309.form),(mw24,RowTable.r316.form),(mw18,RowTable.r317.form),(mw7,RowTable.r319.form)]
theorem wb9_scan_common : scanOk common rows.toList 0 wb9 wb9q = true := by decide +kernel
theorem wb9_valid_common : valid rows common wb9 = true := (scan_valid_pairs rows common wb9 wb9q wb9_scan_common).1
theorem wb9q_eq : pairs rows wb9 = wb9q := (scan_valid_pairs rows common wb9 wb9q wb9_scan_common).2
def wb10 : Weights := [(321,mw74),(322,mw18),(323,mw64),(326,mw3),(330,mw64),(333,mw32),(334,mw78),(335,mw73),(336,mw9),(337,mw39),(343,mw79),(344,mw47),(345,mw41),(350,mw80)]
def wb10q : List (ℤ × Form) := [(mw74,RowTable.r321.form),(mw18,RowTable.r322.form),(mw64,RowTable.r323.form),(mw3,RowTable.r326.form),(mw64,RowTable.r330.form),(mw32,RowTable.r333.form),(mw78,RowTable.r334.form),(mw73,RowTable.r335.form),(mw9,RowTable.r336.form),(mw39,RowTable.r337.form),(mw79,RowTable.r343.form),(mw47,RowTable.r344.form),(mw41,RowTable.r345.form),(mw80,RowTable.r350.form)]
theorem wb10_scan_common : scanOk common rows.toList 0 wb10 wb10q = true := by decide +kernel
theorem wb10_valid_common : valid rows common wb10 = true := (scan_valid_pairs rows common wb10 wb10q wb10_scan_common).1
theorem wb10q_eq : pairs rows wb10 = wb10q := (scan_valid_pairs rows common wb10 wb10q wb10_scan_common).2
def wb11 : Weights := [(352,mw14),(356,mw81),(359,mw18),(360,mw9),(366,mw39),(373,mw34),(375,mw82),(377,mw83),(380,mw9),(383,mw84)]
def wb11q : List (ℤ × Form) := [(mw14,RowTable.r352.form),(mw81,RowTable.r356.form),(mw18,RowTable.r359.form),(mw9,RowTable.r360.form),(mw39,RowTable.r366.form),(mw34,RowTable.r373.form),(mw82,RowTable.r375.form),(mw83,RowTable.r377.form),(mw9,RowTable.r380.form),(mw84,RowTable.r383.form)]
theorem wb11_scan_common : scanOk common rows.toList 0 wb11 wb11q = true := by decide +kernel
theorem wb11_valid_common : valid rows common wb11 = true := (scan_valid_pairs rows common wb11 wb11q wb11_scan_common).1
theorem wb11q_eq : pairs rows wb11 = wb11q := (scan_valid_pairs rows common wb11 wb11q wb11_scan_common).2
def wb12 : Weights := [(388,mw18),(389,mw14),(392,mw55),(393,mw5),(401,mw85),(403,mw24),(404,mw86),(407,mw87),(408,mw88),(410,mw18),(413,mw89),(415,mw52)]
def wb12q : List (ℤ × Form) := [(mw18,RowTable.r388.form),(mw14,RowTable.r389.form),(mw55,RowTable.r392.form),(mw5,RowTable.r393.form),(mw85,RowTable.r401.form),(mw24,RowTable.r403.form),(mw86,RowTable.r404.form),(mw87,RowTable.r407.form),(mw88,RowTable.r408.form),(mw18,RowTable.r410.form),(mw89,RowTable.r413.form),(mw52,RowTable.r415.form)]
theorem wb12_scan_common : scanOk common rows.toList 0 wb12 wb12q = true := by decide +kernel
theorem wb12_valid_common : valid rows common wb12 = true := (scan_valid_pairs rows common wb12 wb12q wb12_scan_common).1
theorem wb12q_eq : pairs rows wb12 = wb12q := (scan_valid_pairs rows common wb12 wb12q wb12_scan_common).2
def wb13 : Weights := [(416,mw90),(419,mw7),(420,mw3),(426,mw14),(427,mw39),(431,mw91),(432,mw7),(433,mw39),(435,mw7),(437,mw18),(438,mw92),(439,mw35),(440,mw18),(444,mw14),(445,mw3),(446,mw28)]
def wb13q : List (ℤ × Form) := [(mw90,RowTable.r416.form),(mw7,RowTable.r419.form),(mw3,RowTable.r420.form),(mw14,RowTable.r426.form),(mw39,RowTable.r427.form),(mw91,RowTable.r431.form),(mw7,RowTable.r432.form),(mw39,RowTable.r433.form),(mw7,RowTable.r435.form),(mw18,RowTable.r437.form),(mw92,RowTable.r438.form),(mw35,RowTable.r439.form),(mw18,RowTable.r440.form),(mw14,RowTable.r444.form),(mw3,RowTable.r445.form),(mw28,RowTable.r446.form)]
theorem wb13_scan_common : scanOk common rows.toList 0 wb13 wb13q = true := by decide +kernel
theorem wb13_valid_common : valid rows common wb13 = true := (scan_valid_pairs rows common wb13 wb13q wb13_scan_common).1
theorem wb13q_eq : pairs rows wb13 = wb13q := (scan_valid_pairs rows common wb13 wb13q wb13_scan_common).2
def wb14 : Weights := [(451,mw93),(454,mw94),(459,mw14),(464,mw95),(466,mw3),(467,mw41),(469,mw74),(472,mw14),(473,mw96),(477,mw35)]
def wb14q : List (ℤ × Form) := [(mw93,RowTable.r451.form),(mw94,RowTable.r454.form),(mw14,RowTable.r459.form),(mw95,RowTable.r464.form),(mw3,RowTable.r466.form),(mw41,RowTable.r467.form),(mw74,RowTable.r469.form),(mw14,RowTable.r472.form),(mw96,RowTable.r473.form),(mw35,RowTable.r477.form)]
theorem wb14_scan_common : scanOk common rows.toList 0 wb14 wb14q = true := by decide +kernel
theorem wb14_valid_common : valid rows common wb14 = true := (scan_valid_pairs rows common wb14 wb14q wb14_scan_common).1
theorem wb14q_eq : pairs rows wb14 = wb14q := (scan_valid_pairs rows common wb14 wb14q wb14_scan_common).2
def wb15 : Weights := [(486,mw97),(487,mw14),(488,mw39),(492,mw98),(493,mw99),(495,mw3),(498,mw97),(499,mw100),(500,mw101),(501,mw3),(502,mw3),(504,mw97),(508,mw102),(509,mw103),(510,mw4),(511,mw14)]
def wb15q : List (ℤ × Form) := [(mw97,RowTable.r486.form),(mw14,RowTable.r487.form),(mw39,RowTable.r488.form),(mw98,RowTable.r492.form),(mw99,RowTable.r493.form),(mw3,RowTable.r495.form),(mw97,RowTable.r498.form),(mw100,RowTable.r499.form),(mw101,RowTable.r500.form),(mw3,RowTable.r501.form),(mw3,RowTable.r502.form),(mw97,RowTable.r504.form),(mw102,RowTable.r508.form),(mw103,RowTable.r509.form),(mw4,RowTable.r510.form),(mw14,RowTable.r511.form)]
theorem wb15_scan_common : scanOk common rows.toList 0 wb15 wb15q = true := by decide +kernel
theorem wb15_valid_common : valid rows common wb15 = true := (scan_valid_pairs rows common wb15 wb15q wb15_scan_common).1
theorem wb15q_eq : pairs rows wb15 = wb15q := (scan_valid_pairs rows common wb15 wb15q wb15_scan_common).2
def wb16 : Weights := [(515,mw102),(516,mw103),(517,mw4),(518,mw14),(522,mw102),(523,mw103),(524,mw4),(525,mw14),(528,mw14),(529,mw97),(530,mw39),(534,mw14),(535,mw97),(536,mw39),(540,mw14),(541,mw97),(542,mw39)]
def wb16q : List (ℤ × Form) := [(mw102,RowTable.r515.form),(mw103,RowTable.r516.form),(mw4,RowTable.r517.form),(mw14,RowTable.r518.form),(mw102,RowTable.r522.form),(mw103,RowTable.r523.form),(mw4,RowTable.r524.form),(mw14,RowTable.r525.form),(mw14,RowTable.r528.form),(mw97,RowTable.r529.form),(mw39,RowTable.r530.form),(mw14,RowTable.r534.form),(mw97,RowTable.r535.form),(mw39,RowTable.r536.form),(mw14,RowTable.r540.form),(mw97,RowTable.r541.form),(mw39,RowTable.r542.form)]
theorem wb16_scan_common : scanOk common rows.toList 0 wb16 wb16q = true := by decide +kernel
theorem wb16_valid_common : valid rows common wb16 = true := (scan_valid_pairs rows common wb16 wb16q wb16_scan_common).1
theorem wb16q_eq : pairs rows wb16 = wb16q := (scan_valid_pairs rows common wb16 wb16q wb16_scan_common).2
def wb17 : Weights := [(544,mw3),(545,mw3),(549,mw97),(551,mw3),(552,mw3),(556,mw97),(558,mw3),(559,mw3),(563,mw97),(565,mw3),(567,mw98),(570,mw99),(571,mw3),(573,mw98)]
def wb17q : List (ℤ × Form) := [(mw3,RowTable.r544.form),(mw3,RowTable.r545.form),(mw97,RowTable.r549.form),(mw3,RowTable.r551.form),(mw3,RowTable.r552.form),(mw97,RowTable.r556.form),(mw3,RowTable.r558.form),(mw3,RowTable.r559.form),(mw97,RowTable.r563.form),(mw3,RowTable.r565.form),(mw98,RowTable.r567.form),(mw99,RowTable.r570.form),(mw3,RowTable.r571.form),(mw98,RowTable.r573.form)]
theorem wb17_scan_common : scanOk common rows.toList 0 wb17 wb17q = true := by decide +kernel
theorem wb17_valid_common : valid rows common wb17 = true := (scan_valid_pairs rows common wb17 wb17q wb17_scan_common).1
theorem wb17q_eq : pairs rows wb17 = wb17q := (scan_valid_pairs rows common wb17 wb17q wb17_scan_common).2
def wb18 : Weights := [(576,mw99),(577,mw3),(579,mw98),(582,mw99),(586,mw97),(587,mw104),(588,mw14),(589,mw14),(593,mw97),(594,mw104),(595,mw14),(596,mw14),(600,mw97),(601,mw104),(602,mw14),(603,mw14),(606,mw14),(607,mw97)]
def wb18q : List (ℤ × Form) := [(mw99,RowTable.r576.form),(mw3,RowTable.r577.form),(mw98,RowTable.r579.form),(mw99,RowTable.r582.form),(mw97,RowTable.r586.form),(mw104,RowTable.r587.form),(mw14,RowTable.r588.form),(mw14,RowTable.r589.form),(mw97,RowTable.r593.form),(mw104,RowTable.r594.form),(mw14,RowTable.r595.form),(mw14,RowTable.r596.form),(mw97,RowTable.r600.form),(mw104,RowTable.r601.form),(mw14,RowTable.r602.form),(mw14,RowTable.r603.form),(mw14,RowTable.r606.form),(mw97,RowTable.r607.form)]
theorem wb18_scan_common : scanOk common rows.toList 0 wb18 wb18q = true := by decide +kernel
theorem wb18_valid_common : valid rows common wb18 = true := (scan_valid_pairs rows common wb18 wb18q wb18_scan_common).1
theorem wb18q_eq : pairs rows wb18 = wb18q := (scan_valid_pairs rows common wb18 wb18q wb18_scan_common).2
def wb19 : Weights := [(608,mw105),(613,mw14),(614,mw97),(615,mw105),(620,mw14),(621,mw97),(622,mw105),(626,mw106),(627,mw107),(628,mw14),(629,mw3),(631,mw97),(635,mw102),(636,mw103),(637,mw4),(638,mw14)]
def wb19q : List (ℤ × Form) := [(mw105,RowTable.r608.form),(mw14,RowTable.r613.form),(mw97,RowTable.r614.form),(mw105,RowTable.r615.form),(mw14,RowTable.r620.form),(mw97,RowTable.r621.form),(mw105,RowTable.r622.form),(mw106,RowTable.r626.form),(mw107,RowTable.r627.form),(mw14,RowTable.r628.form),(mw3,RowTable.r629.form),(mw97,RowTable.r631.form),(mw102,RowTable.r635.form),(mw103,RowTable.r636.form),(mw4,RowTable.r637.form),(mw14,RowTable.r638.form)]
theorem wb19_scan_common : scanOk common rows.toList 0 wb19 wb19q = true := by decide +kernel
theorem wb19_valid_common : valid rows common wb19 = true := (scan_valid_pairs rows common wb19 wb19q wb19_scan_common).1
theorem wb19q_eq : pairs rows wb19 = wb19q := (scan_valid_pairs rows common wb19 wb19q wb19_scan_common).2
def wb20 : Weights := [(642,mw102),(643,mw103),(644,mw4),(645,mw14),(649,mw102),(650,mw103),(651,mw4),(652,mw14),(655,mw14),(656,mw97),(657,mw39),(661,mw14),(662,mw97),(663,mw39),(667,mw14),(668,mw97),(669,mw39),(671,mw14)]
def wb20q : List (ℤ × Form) := [(mw102,RowTable.r642.form),(mw103,RowTable.r643.form),(mw4,RowTable.r644.form),(mw14,RowTable.r645.form),(mw102,RowTable.r649.form),(mw103,RowTable.r650.form),(mw4,RowTable.r651.form),(mw14,RowTable.r652.form),(mw14,RowTable.r655.form),(mw97,RowTable.r656.form),(mw39,RowTable.r657.form),(mw14,RowTable.r661.form),(mw97,RowTable.r662.form),(mw39,RowTable.r663.form),(mw14,RowTable.r667.form),(mw97,RowTable.r668.form),(mw39,RowTable.r669.form),(mw14,RowTable.r671.form)]
theorem wb20_scan_common : scanOk common rows.toList 0 wb20 wb20q = true := by decide +kernel
theorem wb20_valid_common : valid rows common wb20 = true := (scan_valid_pairs rows common wb20 wb20q wb20_scan_common).1
theorem wb20q_eq : pairs rows wb20 = wb20q := (scan_valid_pairs rows common wb20 wb20q wb20_scan_common).2
def wb21 : Weights := [(672,mw3),(676,mw97),(678,mw14),(679,mw3),(683,mw97),(685,mw14),(686,mw3),(690,mw97),(692,mw47),(694,mw98),(697,mw99),(698,mw47),(700,mw98),(703,mw99)]
def wb21q : List (ℤ × Form) := [(mw3,RowTable.r672.form),(mw97,RowTable.r676.form),(mw14,RowTable.r678.form),(mw3,RowTable.r679.form),(mw97,RowTable.r683.form),(mw14,RowTable.r685.form),(mw3,RowTable.r686.form),(mw97,RowTable.r690.form),(mw47,RowTable.r692.form),(mw98,RowTable.r694.form),(mw99,RowTable.r697.form),(mw47,RowTable.r698.form),(mw98,RowTable.r700.form),(mw99,RowTable.r703.form)]
theorem wb21_scan_common : scanOk common rows.toList 0 wb21 wb21q = true := by decide +kernel
theorem wb21_valid_common : valid rows common wb21 = true := (scan_valid_pairs rows common wb21 wb21q wb21_scan_common).1
theorem wb21q_eq : pairs rows wb21 = wb21q := (scan_valid_pairs rows common wb21 wb21q wb21_scan_common).2
def wb22 : Weights := [(704,mw47),(706,mw98),(709,mw99),(711,mw108),(713,mw109),(714,mw104),(715,mw14),(716,mw108),(718,mw108),(720,mw109),(721,mw104),(722,mw14),(723,mw108),(725,mw108),(727,mw109),(728,mw104),(729,mw14),(730,mw108),(733,mw14),(734,mw97),(735,mw105)]
def wb22q : List (ℤ × Form) := [(mw47,RowTable.r704.form),(mw98,RowTable.r706.form),(mw99,RowTable.r709.form),(mw108,RowTable.r711.form),(mw109,RowTable.r713.form),(mw104,RowTable.r714.form),(mw14,RowTable.r715.form),(mw108,RowTable.r716.form),(mw108,RowTable.r718.form),(mw109,RowTable.r720.form),(mw104,RowTable.r721.form),(mw14,RowTable.r722.form),(mw108,RowTable.r723.form),(mw108,RowTable.r725.form),(mw109,RowTable.r727.form),(mw104,RowTable.r728.form),(mw14,RowTable.r729.form),(mw108,RowTable.r730.form),(mw14,RowTable.r733.form),(mw97,RowTable.r734.form),(mw105,RowTable.r735.form)]
theorem wb22_scan_common : scanOk common rows.toList 0 wb22 wb22q = true := by decide +kernel
theorem wb22_valid_common : valid rows common wb22 = true := (scan_valid_pairs rows common wb22 wb22q wb22_scan_common).1
theorem wb22q_eq : pairs rows wb22 = wb22q := (scan_valid_pairs rows common wb22 wb22q wb22_scan_common).2
def wb23 : Weights := [(740,mw14),(741,mw97),(742,mw105),(747,mw14),(748,mw97),(749,mw105),(752,mw110),(753,mw111),(754,mw112),(755,mw3),(756,mw3),(758,mw97),(762,mw102),(763,mw103),(764,mw4),(765,mw14)]
def wb23q : List (ℤ × Form) := [(mw14,RowTable.r740.form),(mw97,RowTable.r741.form),(mw105,RowTable.r742.form),(mw14,RowTable.r747.form),(mw97,RowTable.r748.form),(mw105,RowTable.r749.form),(mw110,RowTable.r752.form),(mw111,RowTable.r753.form),(mw112,RowTable.r754.form),(mw3,RowTable.r755.form),(mw3,RowTable.r756.form),(mw97,RowTable.r758.form),(mw102,RowTable.r762.form),(mw103,RowTable.r763.form),(mw4,RowTable.r764.form),(mw14,RowTable.r765.form)]
theorem wb23_scan_common : scanOk common rows.toList 0 wb23 wb23q = true := by decide +kernel
theorem wb23_valid_common : valid rows common wb23 = true := (scan_valid_pairs rows common wb23 wb23q wb23_scan_common).1
theorem wb23q_eq : pairs rows wb23 = wb23q := (scan_valid_pairs rows common wb23 wb23q wb23_scan_common).2
def wb24 : Weights := [(769,mw102),(770,mw103),(771,mw4),(772,mw14),(776,mw102),(777,mw103),(778,mw4),(779,mw14),(782,mw14),(783,mw97),(784,mw39),(788,mw14),(789,mw97),(790,mw39),(794,mw14),(795,mw97),(796,mw39),(798,mw3),(799,mw3)]
def wb24q : List (ℤ × Form) := [(mw102,RowTable.r769.form),(mw103,RowTable.r770.form),(mw4,RowTable.r771.form),(mw14,RowTable.r772.form),(mw102,RowTable.r776.form),(mw103,RowTable.r777.form),(mw4,RowTable.r778.form),(mw14,RowTable.r779.form),(mw14,RowTable.r782.form),(mw97,RowTable.r783.form),(mw39,RowTable.r784.form),(mw14,RowTable.r788.form),(mw97,RowTable.r789.form),(mw39,RowTable.r790.form),(mw14,RowTable.r794.form),(mw97,RowTable.r795.form),(mw39,RowTable.r796.form),(mw3,RowTable.r798.form),(mw3,RowTable.r799.form)]
theorem wb24_scan_common : scanOk common rows.toList 0 wb24 wb24q = true := by decide +kernel
theorem wb24_valid_common : valid rows common wb24 = true := (scan_valid_pairs rows common wb24 wb24q wb24_scan_common).1
theorem wb24q_eq : pairs rows wb24 = wb24q := (scan_valid_pairs rows common wb24 wb24q wb24_scan_common).2
def wb25 : Weights := [(803,mw97),(805,mw3),(806,mw3),(810,mw97),(812,mw3),(813,mw3),(817,mw97),(819,mw3),(821,mw98),(824,mw99),(825,mw3),(827,mw98),(830,mw99),(831,mw3)]
def wb25q : List (ℤ × Form) := [(mw97,RowTable.r803.form),(mw3,RowTable.r805.form),(mw3,RowTable.r806.form),(mw97,RowTable.r810.form),(mw3,RowTable.r812.form),(mw3,RowTable.r813.form),(mw97,RowTable.r817.form),(mw3,RowTable.r819.form),(mw98,RowTable.r821.form),(mw99,RowTable.r824.form),(mw3,RowTable.r825.form),(mw98,RowTable.r827.form),(mw99,RowTable.r830.form),(mw3,RowTable.r831.form)]
theorem wb25_scan_common : scanOk common rows.toList 0 wb25 wb25q = true := by decide +kernel
theorem wb25_valid_common : valid rows common wb25 = true := (scan_valid_pairs rows common wb25 wb25q wb25_scan_common).1
theorem wb25q_eq : pairs rows wb25 = wb25q := (scan_valid_pairs rows common wb25 wb25q wb25_scan_common).2
def wb26 : Weights := [(833,mw98),(836,mw99),(837,mw14),(840,mw113),(841,mw114),(842,mw115),(843,mw116),(844,mw14),(847,mw113),(848,mw114),(849,mw115),(850,mw116),(851,mw14),(854,mw113),(855,mw114),(856,mw115),(857,mw116),(860,mw14),(861,mw97),(862,mw105)]
def wb26q : List (ℤ × Form) := [(mw98,RowTable.r833.form),(mw99,RowTable.r836.form),(mw14,RowTable.r837.form),(mw113,RowTable.r840.form),(mw114,RowTable.r841.form),(mw115,RowTable.r842.form),(mw116,RowTable.r843.form),(mw14,RowTable.r844.form),(mw113,RowTable.r847.form),(mw114,RowTable.r848.form),(mw115,RowTable.r849.form),(mw116,RowTable.r850.form),(mw14,RowTable.r851.form),(mw113,RowTable.r854.form),(mw114,RowTable.r855.form),(mw115,RowTable.r856.form),(mw116,RowTable.r857.form),(mw14,RowTable.r860.form),(mw97,RowTable.r861.form),(mw105,RowTable.r862.form)]
theorem wb26_scan_common : scanOk common rows.toList 0 wb26 wb26q = true := by decide +kernel
theorem wb26_valid_common : valid rows common wb26 = true := (scan_valid_pairs rows common wb26 wb26q wb26_scan_common).1
theorem wb26q_eq : pairs rows wb26 = wb26q := (scan_valid_pairs rows common wb26 wb26q wb26_scan_common).2
def wb27 : Weights := [(896,mw124),(897,mw125),(902,mw126),(906,mw127),(908,mw128),(912,mw129)]
def wb27q : List (ℤ × Form) := [(mw124,RowTable.r896.form),(mw125,RowTable.r897.form),(mw126,RowTable.r902.form),(mw127,RowTable.r906.form),(mw128,RowTable.r908.form),(mw129,RowTable.r912.form)]
theorem wb27_scan_common : scanOk common rows.toList 0 wb27 wb27q = true := by decide +kernel
theorem wb27_valid_common : valid rows common wb27 = true := (scan_valid_pairs rows common wb27 wb27q wb27_scan_common).1
theorem wb27q_eq : pairs rows wb27 = wb27q := (scan_valid_pairs rows common wb27 wb27q wb27_scan_common).2
def wb28 : Weights := [(1025,mw0),(1028,mw97)]
def wb28q : List (ℤ × Form) := [(mw0,RowTable.r1025.form),(mw97,RowTable.r1028.form)]
theorem wb28_scan_active0_0 : scanOk active0_0 rows.toList 0 wb28 wb28q = true := by decide +kernel
theorem wb28_valid_active0_0 : valid rows active0_0 wb28 = true := (scan_valid_pairs rows active0_0 wb28 wb28q wb28_scan_active0_0).1
theorem wb28q_eq : pairs rows wb28 = wb28q := (scan_valid_pairs rows active0_0 wb28 wb28q wb28_scan_active0_0).2
theorem wb28_scan_active0_1 : scanOk active0_1 rows.toList 0 wb28 wb28q = true := by decide +kernel
theorem wb28_valid_active0_1 : valid rows active0_1 wb28 = true := (scan_valid_pairs rows active0_1 wb28 wb28q wb28_scan_active0_1).1
def wb29 : Weights := [(6,mw1),(7,mw2),(9,mw3),(12,mw4),(15,mw5),(16,mw6),(17,mw7),(18,mw8),(21,mw9),(23,mw3),(24,mw10),(25,mw11),(29,mw12),(30,mw13)]
def wb29q : List (ℤ × Form) := [(mw1,RowTable.r6.form),(mw2,RowTable.r7.form),(mw3,RowTable.r9.form),(mw4,RowTable.r12.form),(mw5,RowTable.r15.form),(mw6,RowTable.r16.form),(mw7,RowTable.r17.form),(mw8,RowTable.r18.form),(mw9,RowTable.r21.form),(mw3,RowTable.r23.form),(mw10,RowTable.r24.form),(mw11,RowTable.r25.form),(mw12,RowTable.r29.form),(mw13,RowTable.r30.form)]
theorem wb29_scan_common : scanOk common rows.toList 0 wb29 wb29q = true := by decide +kernel
theorem wb29_valid_common : valid rows common wb29 = true := (scan_valid_pairs rows common wb29 wb29q wb29_scan_common).1
theorem wb29q_eq : pairs rows wb29 = wb29q := (scan_valid_pairs rows common wb29 wb29q wb29_scan_common).2
def wb30 : Weights := [(867,mw14),(868,mw97),(869,mw105),(874,mw14),(875,mw97),(876,mw105),(880,mw106),(881,mw107),(882,mw117),(883,mw118),(884,mw119),(887,mw3),(888,mw120),(889,mw130),(890,mw122),(892,mw9),(894,mw123),(895,mw121)]
def wb30q : List (ℤ × Form) := [(mw14,RowTable.r867.form),(mw97,RowTable.r868.form),(mw105,RowTable.r869.form),(mw14,RowTable.r874.form),(mw97,RowTable.r875.form),(mw105,RowTable.r876.form),(mw106,RowTable.r880.form),(mw107,RowTable.r881.form),(mw117,RowTable.r882.form),(mw118,RowTable.r883.form),(mw119,RowTable.r884.form),(mw3,RowTable.r887.form),(mw120,RowTable.r888.form),(mw130,RowTable.r889.form),(mw122,RowTable.r890.form),(mw9,RowTable.r892.form),(mw123,RowTable.r894.form),(mw121,RowTable.r895.form)]
theorem wb30_scan_common : scanOk common rows.toList 0 wb30 wb30q = true := by decide +kernel
theorem wb30_valid_common : valid rows common wb30 = true := (scan_valid_pairs rows common wb30 wb30q wb30_scan_common).1
theorem wb30q_eq : pairs rows wb30 = wb30q := (scan_valid_pairs rows common wb30 wb30q wb30_scan_common).2
def wb31 : Weights := [(1025,44904396960),(1026,89808793920),(1034,-493948366560)]
def wb31q : List (ℤ × Form) := [(44904396960,RowTable.r1025.form),(89808793920,RowTable.r1026.form),(-493948366560,RowTable.r1034.form)]
theorem wb31_scan_active1_0 : scanOk active1_0 rows.toList 0 wb31 wb31q = true := by decide +kernel
theorem wb31_valid_active1_0 : valid rows active1_0 wb31 = true := (scan_valid_pairs rows active1_0 wb31 wb31q wb31_scan_active1_0).1
theorem wb31q_eq : pairs rows wb31 = wb31q := (scan_valid_pairs rows active1_0 wb31 wb31q wb31_scan_active1_0).2
theorem wb31_scan_active2_0 : scanOk active2_0 rows.toList 0 wb31 wb31q = true := by decide +kernel
theorem wb31_valid_active2_0 : valid rows active2_0 wb31 = true := (scan_valid_pairs rows active2_0 wb31 wb31q wb31_scan_active2_0).1
def wb32 : Weights := [(1025,mw0),(1027,mw131),(1034,-314330778720)]
def wb32q : List (ℤ × Form) := [(mw0,RowTable.r1025.form),(mw131,RowTable.r1027.form),(-314330778720,RowTable.r1034.form)]
theorem wb32_scan_active1_1 : scanOk active1_1 rows.toList 0 wb32 wb32q = true := by decide +kernel
theorem wb32_valid_active1_1 : valid rows active1_1 wb32 = true := (scan_valid_pairs rows active1_1 wb32 wb32q wb32_scan_active1_1).1
theorem wb32q_eq : pairs rows wb32 = wb32q := (scan_valid_pairs rows active1_1 wb32 wb32q wb32_scan_active1_1).2
theorem wb32_scan_active2_1 : scanOk active2_1 rows.toList 0 wb32 wb32q = true := by decide +kernel
theorem wb32_valid_active2_1 : valid rows active2_1 wb32 = true := (scan_valid_pairs rows active2_1 wb32 wb32q wb32_scan_active2_1).1
def wb33 : Weights := [(867,mw14),(868,mw97),(869,mw105),(874,mw14),(875,mw97),(876,mw105),(880,mw106),(881,mw107),(882,mw117),(883,mw118),(884,mw119),(888,14968132320),(889,55382089584),(890,mw122),(892,mw9),(894,mw123),(895,mw121)]
def wb33q : List (ℤ × Form) := [(mw14,RowTable.r867.form),(mw97,RowTable.r868.form),(mw105,RowTable.r869.form),(mw14,RowTable.r874.form),(mw97,RowTable.r875.form),(mw105,RowTable.r876.form),(mw106,RowTable.r880.form),(mw107,RowTable.r881.form),(mw117,RowTable.r882.form),(mw118,RowTable.r883.form),(mw119,RowTable.r884.form),(14968132320,RowTable.r888.form),(55382089584,RowTable.r889.form),(mw122,RowTable.r890.form),(mw9,RowTable.r892.form),(mw123,RowTable.r894.form),(mw121,RowTable.r895.form)]
theorem wb33_scan_common : scanOk common rows.toList 0 wb33 wb33q = true := by decide +kernel
theorem wb33_valid_common : valid rows common wb33 = true := (scan_valid_pairs rows common wb33 wb33q wb33_scan_common).1
theorem wb33q_eq : pairs rows wb33 = wb33q := (scan_valid_pairs rows common wb33 wb33q wb33_scan_common).2
def wb34 : Weights := [(867,mw14),(868,mw97),(869,mw105),(874,mw14),(875,mw97),(876,mw105),(880,mw106),(881,mw107),(882,mw117),(883,mw118),(884,mw119),(887,mw14),(888,mw120),(889,mw130),(890,mw122),(892,mw9),(894,mw123),(895,mw121)]
def wb34q : List (ℤ × Form) := [(mw14,RowTable.r867.form),(mw97,RowTable.r868.form),(mw105,RowTable.r869.form),(mw14,RowTable.r874.form),(mw97,RowTable.r875.form),(mw105,RowTable.r876.form),(mw106,RowTable.r880.form),(mw107,RowTable.r881.form),(mw117,RowTable.r882.form),(mw118,RowTable.r883.form),(mw119,RowTable.r884.form),(mw14,RowTable.r887.form),(mw120,RowTable.r888.form),(mw130,RowTable.r889.form),(mw122,RowTable.r890.form),(mw9,RowTable.r892.form),(mw123,RowTable.r894.form),(mw121,RowTable.r895.form)]
theorem wb34_scan_common : scanOk common rows.toList 0 wb34 wb34q = true := by decide +kernel
theorem wb34_valid_common : valid rows common wb34 = true := (scan_valid_pairs rows common wb34 wb34q wb34_scan_common).1
theorem wb34q_eq : pairs rows wb34 = wb34q := (scan_valid_pairs rows common wb34 wb34q wb34_scan_common).2
def wb35 : Weights := [(1025,mw0),(1033,mw97),(1041,-314330778720)]
def wb35q : List (ℤ × Form) := [(mw0,RowTable.r1025.form),(mw97,RowTable.r1033.form),(-314330778720,RowTable.r1041.form)]
theorem wb35_scan_active5_0 : scanOk active5_0 rows.toList 0 wb35 wb35q = true := by decide +kernel
theorem wb35_valid_active5_0 : valid rows active5_0 wb35 = true := (scan_valid_pairs rows active5_0 wb35 wb35q wb35_scan_active5_0).1
theorem wb35q_eq : pairs rows wb35 = wb35q := (scan_valid_pairs rows active5_0 wb35 wb35q wb35_scan_active5_0).2
theorem wb35_scan_active5_1 : scanOk active5_1 rows.toList 0 wb35 wb35q = true := by decide +kernel
theorem wb35_valid_active5_1 : valid rows active5_1 wb35 = true := (scan_valid_pairs rows active5_1 wb35 wb35q wb35_scan_active5_1).1
end j0
end ProximityPrize.SubmissionBinaryLower.BetaKernel

end Merged_BetaKernel_j0

-- merged module BetaKernel_j0_0_0
section Merged_BetaKernel_j0_0_0
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.j0.case0_0
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active0_0 i = true → Holds x i
private def b27w : Weights := [(867,mw14),(868,mw97),(869,mw105),(874,mw14),(875,mw97),(876,mw105),(880,mw106),(881,mw107),(882,mw117),(883,mw118),(884,mw119),(887,mw14),(888,mw120),(889,mw121),(890,mw122),(892,mw9),(894,mw123),(895,mw121)]
private def b27wq : List (ℤ × Form) := [(mw14,RowTable.r867.form),(mw97,RowTable.r868.form),(mw105,RowTable.r869.form),(mw14,RowTable.r874.form),(mw97,RowTable.r875.form),(mw105,RowTable.r876.form),(mw106,RowTable.r880.form),(mw107,RowTable.r881.form),(mw117,RowTable.r882.form),(mw118,RowTable.r883.form),(mw119,RowTable.r884.form),(mw14,RowTable.r887.form),(mw120,RowTable.r888.form),(mw121,RowTable.r889.form),(mw122,RowTable.r890.form),(mw9,RowTable.r892.form),(mw123,RowTable.r894.form),(mw121,RowTable.r895.form)]
private theorem b27w_scan_active0_0 : scanOk active0_0 rows.toList 0 b27w b27wq = true := by decide +kernel
private theorem b27w_valid_active0_0 : valid rows active0_0 b27w = true := (scan_valid_pairs rows active0_0 b27w b27wq b27w_scan_active0_0).1
private theorem b27wq_eq : pairs rows b27w = b27wq := (scan_valid_pairs rows active0_0 b27w b27wq b27w_scan_active0_0).2
private theorem mono : ∀ i, common i = true → active0_0 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2_ge rows active0_0 (wb0 ++ (wb1 ++ (wb2 ++ (wb3 ++ (wb4 ++ (wb5 ++ (wb6 ++ (wb7 ++ (wb8 ++ (wb9 ++ (wb10 ++ (wb11 ++ (wb12 ++ (wb13 ++ (wb14 ++ (wb15 ++ (wb16 ++ (wb17 ++ (wb18 ++ (wb19 ++ (wb20 ++ (wb21 ++ (wb22 ++ (wb23 ++ (wb24 ++ (wb25 ++ (wb26 ++ (b27w ++ (wb27 ++ (wb28))))))))))))))))))))))))))))))
    (wb0q ++ (wb1q ++ (wb2q ++ (wb3q ++ (wb4q ++ (wb5q ++ (wb6q ++ (wb7q ++ (wb8q ++ (wb9q ++ (wb10q ++ (wb11q ++ (wb12q ++ (wb13q ++ (wb14q ++ (wb15q ++ (wb16q ++ (wb17q ++ (wb18q ++ (wb19q ++ (wb20q ++ (wb21q ++ (wb22q ++ (wb23q ++ (wb24q ++ (wb25q ++ (wb26q ++ (b27wq ++ (wb27q ++ (wb28q))))))))))))))))))))))))))))))
    1 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb0 wb0_valid_common, valid_mono rows mono wb1 wb1_valid_common, valid_mono rows mono wb2 wb2_valid_common, valid_mono rows mono wb3 wb3_valid_common, valid_mono rows mono wb4 wb4_valid_common, valid_mono rows mono wb5 wb5_valid_common, valid_mono rows mono wb6 wb6_valid_common, valid_mono rows mono wb7 wb7_valid_common, valid_mono rows mono wb8 wb8_valid_common, valid_mono rows mono wb9 wb9_valid_common, valid_mono rows mono wb10 wb10_valid_common, valid_mono rows mono wb11 wb11_valid_common, valid_mono rows mono wb12 wb12_valid_common, valid_mono rows mono wb13 wb13_valid_common, valid_mono rows mono wb14 wb14_valid_common, valid_mono rows mono wb15 wb15_valid_common, valid_mono rows mono wb16 wb16_valid_common, valid_mono rows mono wb17 wb17_valid_common, valid_mono rows mono wb18 wb18_valid_common, valid_mono rows mono wb19 wb19_valid_common, valid_mono rows mono wb20 wb20_valid_common, valid_mono rows mono wb21 wb21_valid_common, valid_mono rows mono wb22 wb22_valid_common, valid_mono rows mono wb23 wb23_valid_common, valid_mono rows mono wb24 wb24_valid_common, valid_mono rows mono wb25 wb25_valid_common, valid_mono rows mono wb26 wb26_valid_common, b27w_valid_active0_0, valid_mono rows mono wb27 wb27_valid_common, wb28_valid_active0_0⟩)
    (by simp only [pairs_append, wb0q_eq, wb1q_eq, wb2q_eq, wb3q_eq, wb4q_eq, wb5q_eq, wb6q_eq, wb7q_eq, wb8q_eq, wb9q_eq, wb10q_eq, wb11q_eq, wb12q_eq, wb13q_eq, wb14q_eq, wb15q_eq, wb16q_eq, wb17q_eq, wb18q_eq, wb19q_eq, wb20q_eq, wb21q_eq, wb22q_eq, wb23q_eq, wb24q_eq, wb25q_eq, wb26q_eq, b27wq_eq, wb27q_eq, wb28q_eq])
    (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.BetaKernel.j0.case0_0

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.j0.case0_1
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active0_1 i = true → Holds x i
private def b5w : Weights := [(160,mw48),(167,44904396960),(170,mw50),(175,mw18),(180,mw51),(181,mw14),(183,mw52),(185,mw3),(186,mw49),(187,mw53),(190,mw14),(191,mw52)]
private def b5wq : List (ℤ × Form) := [(mw48,RowTable.r160.form),(44904396960,RowTable.r167.form),(mw50,RowTable.r170.form),(mw18,RowTable.r175.form),(mw51,RowTable.r180.form),(mw14,RowTable.r181.form),(mw52,RowTable.r183.form),(mw3,RowTable.r185.form),(mw49,RowTable.r186.form),(mw53,RowTable.r187.form),(mw14,RowTable.r190.form),(mw52,RowTable.r191.form)]
private theorem b5w_scan_active0_1 : scanOk active0_1 rows.toList 0 b5w b5wq = true := by decide +kernel
private theorem b5w_valid_active0_1 : valid rows active0_1 b5w = true := (scan_valid_pairs rows active0_1 b5w b5wq b5w_scan_active0_1).1
private theorem b5wq_eq : pairs rows b5w = b5wq := (scan_valid_pairs rows active0_1 b5w b5wq b5w_scan_active0_1).2
private def b6w : Weights := [(193,mw3),(194,14968132320),(195,mw54),(199,mw55),(200,mw56),(201,mw57),(202,mw58),(203,mw59),(205,mw60),(208,mw14),(210,mw61),(211,mw39),(213,mw51),(216,mw51),(218,mw62),(219,mw47),(220,mw14)]
private def b6wq : List (ℤ × Form) := [(mw3,RowTable.r193.form),(14968132320,RowTable.r194.form),(mw54,RowTable.r195.form),(mw55,RowTable.r199.form),(mw56,RowTable.r200.form),(mw57,RowTable.r201.form),(mw58,RowTable.r202.form),(mw59,RowTable.r203.form),(mw60,RowTable.r205.form),(mw14,RowTable.r208.form),(mw61,RowTable.r210.form),(mw39,RowTable.r211.form),(mw51,RowTable.r213.form),(mw51,RowTable.r216.form),(mw62,RowTable.r218.form),(mw47,RowTable.r219.form),(mw14,RowTable.r220.form)]
private theorem b6w_scan_active0_1 : scanOk active0_1 rows.toList 0 b6w b6wq = true := by decide +kernel
private theorem b6w_valid_active0_1 : valid rows active0_1 b6w = true := (scan_valid_pairs rows active0_1 b6w b6wq b6w_scan_active0_1).1
private theorem b6wq_eq : pairs rows b6w = b6wq := (scan_valid_pairs rows active0_1 b6w b6wq b6w_scan_active0_1).2
private def b27w : Weights := [(867,mw14),(868,mw97),(869,mw105),(874,mw14),(875,mw97),(876,mw105),(880,58375716048),(882,mw117),(883,mw118),(884,mw119),(887,mw14),(888,mw120),(889,mw121),(890,mw122),(892,mw9),(894,mw123),(895,mw121)]
private def b27wq : List (ℤ × Form) := [(mw14,RowTable.r867.form),(mw97,RowTable.r868.form),(mw105,RowTable.r869.form),(mw14,RowTable.r874.form),(mw97,RowTable.r875.form),(mw105,RowTable.r876.form),(58375716048,RowTable.r880.form),(mw117,RowTable.r882.form),(mw118,RowTable.r883.form),(mw119,RowTable.r884.form),(mw14,RowTable.r887.form),(mw120,RowTable.r888.form),(mw121,RowTable.r889.form),(mw122,RowTable.r890.form),(mw9,RowTable.r892.form),(mw123,RowTable.r894.form),(mw121,RowTable.r895.form)]
private theorem b27w_scan_active0_1 : scanOk active0_1 rows.toList 0 b27w b27wq = true := by decide +kernel
private theorem b27w_valid_active0_1 : valid rows active0_1 b27w = true := (scan_valid_pairs rows active0_1 b27w b27wq b27w_scan_active0_1).1
private theorem b27wq_eq : pairs rows b27w = b27wq := (scan_valid_pairs rows active0_1 b27w b27wq b27w_scan_active0_1).2
private theorem mono : ∀ i, common i = true → active0_1 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2_ge rows active0_1 (wb0 ++ (wb1 ++ (wb2 ++ (wb3 ++ (wb4 ++ (b5w ++ (b6w ++ (wb7 ++ (wb8 ++ (wb9 ++ (wb10 ++ (wb11 ++ (wb12 ++ (wb13 ++ (wb14 ++ (wb15 ++ (wb16 ++ (wb17 ++ (wb18 ++ (wb19 ++ (wb20 ++ (wb21 ++ (wb22 ++ (wb23 ++ (wb24 ++ (wb25 ++ (wb26 ++ (b27w ++ (wb27 ++ (wb28))))))))))))))))))))))))))))))
    (wb0q ++ (wb1q ++ (wb2q ++ (wb3q ++ (wb4q ++ (b5wq ++ (b6wq ++ (wb7q ++ (wb8q ++ (wb9q ++ (wb10q ++ (wb11q ++ (wb12q ++ (wb13q ++ (wb14q ++ (wb15q ++ (wb16q ++ (wb17q ++ (wb18q ++ (wb19q ++ (wb20q ++ (wb21q ++ (wb22q ++ (wb23q ++ (wb24q ++ (wb25q ++ (wb26q ++ (b27wq ++ (wb27q ++ (wb28q))))))))))))))))))))))))))))))
    1 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb0 wb0_valid_common, valid_mono rows mono wb1 wb1_valid_common, valid_mono rows mono wb2 wb2_valid_common, valid_mono rows mono wb3 wb3_valid_common, valid_mono rows mono wb4 wb4_valid_common, b5w_valid_active0_1, b6w_valid_active0_1, valid_mono rows mono wb7 wb7_valid_common, valid_mono rows mono wb8 wb8_valid_common, valid_mono rows mono wb9 wb9_valid_common, valid_mono rows mono wb10 wb10_valid_common, valid_mono rows mono wb11 wb11_valid_common, valid_mono rows mono wb12 wb12_valid_common, valid_mono rows mono wb13 wb13_valid_common, valid_mono rows mono wb14 wb14_valid_common, valid_mono rows mono wb15 wb15_valid_common, valid_mono rows mono wb16 wb16_valid_common, valid_mono rows mono wb17 wb17_valid_common, valid_mono rows mono wb18 wb18_valid_common, valid_mono rows mono wb19 wb19_valid_common, valid_mono rows mono wb20 wb20_valid_common, valid_mono rows mono wb21 wb21_valid_common, valid_mono rows mono wb22 wb22_valid_common, valid_mono rows mono wb23 wb23_valid_common, valid_mono rows mono wb24 wb24_valid_common, valid_mono rows mono wb25 wb25_valid_common, valid_mono rows mono wb26 wb26_valid_common, b27w_valid_active0_1, valid_mono rows mono wb27 wb27_valid_common, wb28_valid_active0_1⟩)
    (by simp only [pairs_append, wb0q_eq, wb1q_eq, wb2q_eq, wb3q_eq, wb4q_eq, b5wq_eq, b6wq_eq, wb7q_eq, wb8q_eq, wb9q_eq, wb10q_eq, wb11q_eq, wb12q_eq, wb13q_eq, wb14q_eq, wb15q_eq, wb16q_eq, wb17q_eq, wb18q_eq, wb19q_eq, wb20q_eq, wb21q_eq, wb22q_eq, wb23q_eq, wb24q_eq, wb25q_eq, wb26q_eq, b27wq_eq, wb27q_eq, wb28q_eq])
    (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.BetaKernel.j0.case0_1

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.j0.case1_0
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active1_0 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active1_0 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2_ge rows active1_0 (wb29 ++ (wb1 ++ (wb2 ++ (wb3 ++ (wb4 ++ (wb5 ++ (wb6 ++ (wb7 ++ (wb8 ++ (wb9 ++ (wb10 ++ (wb11 ++ (wb12 ++ (wb13 ++ (wb14 ++ (wb15 ++ (wb16 ++ (wb17 ++ (wb18 ++ (wb19 ++ (wb20 ++ (wb21 ++ (wb22 ++ (wb23 ++ (wb24 ++ (wb25 ++ (wb26 ++ (wb30 ++ (wb27 ++ (wb31))))))))))))))))))))))))))))))
    (wb29q ++ (wb1q ++ (wb2q ++ (wb3q ++ (wb4q ++ (wb5q ++ (wb6q ++ (wb7q ++ (wb8q ++ (wb9q ++ (wb10q ++ (wb11q ++ (wb12q ++ (wb13q ++ (wb14q ++ (wb15q ++ (wb16q ++ (wb17q ++ (wb18q ++ (wb19q ++ (wb20q ++ (wb21q ++ (wb22q ++ (wb23q ++ (wb24q ++ (wb25q ++ (wb26q ++ (wb30q ++ (wb27q ++ (wb31q))))))))))))))))))))))))))))))
    1 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb29 wb29_valid_common, valid_mono rows mono wb1 wb1_valid_common, valid_mono rows mono wb2 wb2_valid_common, valid_mono rows mono wb3 wb3_valid_common, valid_mono rows mono wb4 wb4_valid_common, valid_mono rows mono wb5 wb5_valid_common, valid_mono rows mono wb6 wb6_valid_common, valid_mono rows mono wb7 wb7_valid_common, valid_mono rows mono wb8 wb8_valid_common, valid_mono rows mono wb9 wb9_valid_common, valid_mono rows mono wb10 wb10_valid_common, valid_mono rows mono wb11 wb11_valid_common, valid_mono rows mono wb12 wb12_valid_common, valid_mono rows mono wb13 wb13_valid_common, valid_mono rows mono wb14 wb14_valid_common, valid_mono rows mono wb15 wb15_valid_common, valid_mono rows mono wb16 wb16_valid_common, valid_mono rows mono wb17 wb17_valid_common, valid_mono rows mono wb18 wb18_valid_common, valid_mono rows mono wb19 wb19_valid_common, valid_mono rows mono wb20 wb20_valid_common, valid_mono rows mono wb21 wb21_valid_common, valid_mono rows mono wb22 wb22_valid_common, valid_mono rows mono wb23 wb23_valid_common, valid_mono rows mono wb24 wb24_valid_common, valid_mono rows mono wb25 wb25_valid_common, valid_mono rows mono wb26 wb26_valid_common, valid_mono rows mono wb30 wb30_valid_common, valid_mono rows mono wb27 wb27_valid_common, wb31_valid_active1_0⟩)
    (by simp only [pairs_append, wb29q_eq, wb1q_eq, wb2q_eq, wb3q_eq, wb4q_eq, wb5q_eq, wb6q_eq, wb7q_eq, wb8q_eq, wb9q_eq, wb10q_eq, wb11q_eq, wb12q_eq, wb13q_eq, wb14q_eq, wb15q_eq, wb16q_eq, wb17q_eq, wb18q_eq, wb19q_eq, wb20q_eq, wb21q_eq, wb22q_eq, wb23q_eq, wb24q_eq, wb25q_eq, wb26q_eq, wb30q_eq, wb27q_eq, wb31q_eq])
    (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.BetaKernel.j0.case1_0

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.j0.case1_1
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active1_1 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active1_1 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2_ge rows active1_1 (wb29 ++ (wb1 ++ (wb2 ++ (wb3 ++ (wb4 ++ (wb5 ++ (wb6 ++ (wb7 ++ (wb8 ++ (wb9 ++ (wb10 ++ (wb11 ++ (wb12 ++ (wb13 ++ (wb14 ++ (wb15 ++ (wb16 ++ (wb17 ++ (wb18 ++ (wb19 ++ (wb20 ++ (wb21 ++ (wb22 ++ (wb23 ++ (wb24 ++ (wb25 ++ (wb26 ++ (wb30 ++ (wb27 ++ (wb32))))))))))))))))))))))))))))))
    (wb29q ++ (wb1q ++ (wb2q ++ (wb3q ++ (wb4q ++ (wb5q ++ (wb6q ++ (wb7q ++ (wb8q ++ (wb9q ++ (wb10q ++ (wb11q ++ (wb12q ++ (wb13q ++ (wb14q ++ (wb15q ++ (wb16q ++ (wb17q ++ (wb18q ++ (wb19q ++ (wb20q ++ (wb21q ++ (wb22q ++ (wb23q ++ (wb24q ++ (wb25q ++ (wb26q ++ (wb30q ++ (wb27q ++ (wb32q))))))))))))))))))))))))))))))
    1 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb29 wb29_valid_common, valid_mono rows mono wb1 wb1_valid_common, valid_mono rows mono wb2 wb2_valid_common, valid_mono rows mono wb3 wb3_valid_common, valid_mono rows mono wb4 wb4_valid_common, valid_mono rows mono wb5 wb5_valid_common, valid_mono rows mono wb6 wb6_valid_common, valid_mono rows mono wb7 wb7_valid_common, valid_mono rows mono wb8 wb8_valid_common, valid_mono rows mono wb9 wb9_valid_common, valid_mono rows mono wb10 wb10_valid_common, valid_mono rows mono wb11 wb11_valid_common, valid_mono rows mono wb12 wb12_valid_common, valid_mono rows mono wb13 wb13_valid_common, valid_mono rows mono wb14 wb14_valid_common, valid_mono rows mono wb15 wb15_valid_common, valid_mono rows mono wb16 wb16_valid_common, valid_mono rows mono wb17 wb17_valid_common, valid_mono rows mono wb18 wb18_valid_common, valid_mono rows mono wb19 wb19_valid_common, valid_mono rows mono wb20 wb20_valid_common, valid_mono rows mono wb21 wb21_valid_common, valid_mono rows mono wb22 wb22_valid_common, valid_mono rows mono wb23 wb23_valid_common, valid_mono rows mono wb24 wb24_valid_common, valid_mono rows mono wb25 wb25_valid_common, valid_mono rows mono wb26 wb26_valid_common, valid_mono rows mono wb30 wb30_valid_common, valid_mono rows mono wb27 wb27_valid_common, wb32_valid_active1_1⟩)
    (by simp only [pairs_append, wb29q_eq, wb1q_eq, wb2q_eq, wb3q_eq, wb4q_eq, wb5q_eq, wb6q_eq, wb7q_eq, wb8q_eq, wb9q_eq, wb10q_eq, wb11q_eq, wb12q_eq, wb13q_eq, wb14q_eq, wb15q_eq, wb16q_eq, wb17q_eq, wb18q_eq, wb19q_eq, wb20q_eq, wb21q_eq, wb22q_eq, wb23q_eq, wb24q_eq, wb25q_eq, wb26q_eq, wb30q_eq, wb27q_eq, wb32q_eq])
    (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.BetaKernel.j0.case1_1

end Merged_BetaKernel_j0_0_0
