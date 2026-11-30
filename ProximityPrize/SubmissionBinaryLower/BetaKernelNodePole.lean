import Mathlib.Tactic
set_option Elab.async false

/-! Dominance by the native non-root node columns for pole orders 1 through 12.
The local order constraints use unrestricted integers. -/
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NodePole

inductive Kind where
  | H
  | T
  | B

def orders : Kind → ℤ × ℤ × ℤ
  | .H => (3, 4, 5)
  | .T => (1, 2, 1)
  | .B => (0, 0, 0)

def hFloor : Kind → ℤ
  | .H => 0
  | _ => -1

def secondOrderFloor : Kind → ℤ
  | .H => 2
  | _ => 0

def gapFloor : Kind → ℤ
  | .B => -1
  | _ => 0

def tieMin (a b c : ℤ) : Prop :=
  (a = b ∧ a ≤ c) ∨ (a = c ∧ a ≤ b) ∨ (b = c ∧ b ≤ a)

def pole (kind : Kind) (ρ s h m : ℤ) : Prop :=
  let (c,d,e) := orders kind
  let γ := s + 2 * ρ
  let θ := (s + h) / 2
  let A₁ := s - 4 * m
  let A₂ := 1 + h - 2 * m
  let A₃ := s + 3 + 4 * ρ
  let v := min A₁ (min A₂ A₃)
  m ≤ 2 * γ + 2 - c ∧
  5 * m + e ≤ 2 * θ ∧
  (0 ≤ m ∨ m + c ≤ 2 + 2 * γ ∨ θ - m ≤ 1 + γ) ∧
  ((s - m) % 2 = 0 ∨ 0 ≤ s - m - 1) ∧
  ((1 + h - m) % 2 = 0 ∨ secondOrderFloor kind ≤ h - m) ∧
  (tieMin A₁ A₂ A₃ ∨ (c ≤ v ∧ ((v - m) % 2 = 0 ∨ d ≤ v - m - 1)))

def forcedPole (kind : Kind) (ρ s h m k : ℤ) : Prop :=
  let c := (orders kind).1
  let pₛ := (s + ρ) / 2
  let pₕ := (h + ρ) / 2
  let threshold := (c + ρ) / 2
  let X := pₛ - 2 * m + 8 * k
  let Y := pₕ - m
  let Z := pₛ + 1 + 2 * ρ
  0 ≤ k ∧ c + ρ ≤ 2 * pₛ - 4 * m ∧
  (tieMin X Y Z ∨ (threshold ≤ X ∧ threshold ≤ Y ∧ threshold ≤ Z))

def regular (kind : Kind) (forced : Bool) (ρ s h : ℤ) : Prop :=
  let pₛ := (s + ρ) / 2
  let pₕ := (h + ρ) / 2
  let Z := pₛ + 1 + 2 * ρ
  0 ≤ s + 3 + 4 * ρ ∧
  (if forced then ((orders kind).1 + ρ) / 2 ≤ Z ∨ pₛ ≤ Z ∨ pₕ ≤ Z else True)

def poleOrRegular (kind : Kind) (forced : Bool) (ρ s h m k : ℤ) : Prop :=
  let P := pole kind ρ s h m ∧ (if forced then forcedPole kind ρ s h m k else True)
  match kind with
  | .B => (0 < m ∧ P) ∨ regular kind forced ρ s h
  | _ => P

def rho (order : Fin 12) : ℤ := -((order.val : ℤ) + 1)

def admissible (kind : Kind) (forced : Bool) (order : Fin 12) (s h m k : ℤ) : Prop :=
  let ρ := rho order
  0 ≤ s ∧ hFloor kind ≤ h ∧ (s + h) % 2 = 0 ∧ gapFloor kind ≤ s + 2 * ρ ∧
  (if forced then (s + ρ) % 2 = 0 ∧ (h + ρ) % 2 = 0 ∧ ((s + h) / 2) % 2 = 0 else True) ∧
  poleOrRegular kind forced ρ s h m k

def columns : Kind → Bool → Fin 12 → List (ℤ × ℤ)
  | .H, false => ![[(4, 0)], [(7, 1), (8, 0)], [(10, 2), (11, 1), (12, 0)], [(12, 0)],
      [(15, 1), (16, 0)], [(18, 2), (19, 1), (20, 0)], [(20, 0)], [(24, 0)],
      [(27, 1), (28, 0)], [(30, 2), (31, 1), (32, 0)], [(32, 0)], [(35, 1), (36, 0)]]
  | .T, false => ![[(2, 0), (3, -1)], [(5, -1)], [(8, 0), (9, -1)],
      [(11, 1), (12, 0), (13, -1)], [(13, -1)], [(16, 0), (17, -1)], [(20, 0), (21, -1)],
      [(23, 1), (24, 0), (25, -1)], [(25, -1)], [(28, 0), (29, -1)],
      [(31, 1), (32, 0), (33, -1)], [(33, -1)]]
  | .B, false => ![[(1, -1)], [(5, -1)], [(8, 0), (9, -1)], [(11, 1), (12, 0), (13, -1)],
      [(13, -1)], [(16, 0), (17, -1)], [(19, 1), (20, 0), (21, -1)], [(21, -1)], [(25, -1)],
      [(28, 0), (29, -1)], [(31, 1), (32, 0), (33, -1)], [(33, -1)]]
  | .H, true => ![[(5, 3), (7, 1)], [(8, 0)], [(11, 1)], [(12, 0)], [(15, 1)], [(18, 2), (20, 0)],
      [(23, 1)], [(24, 0)], [(27, 1)], [(30, 2), (32, 0)], [(33, 3), (35, 1)], [(36, 0)]]
  | .T, true => ![[(3, 1), (5, -1)], [(6, 2), (8, 0)], [(9, -1)], [(12, 0)], [(13, -1)],
      [(16, 0)], [(21, -1)], [(24, 0)], [(25, -1)], [(28, 0)], [(31, 1), (33, -1)],
      [(34, 2), (36, 0)]]
  | .B, true => ![[(1, -1)], [(6, 2), (8, 0)], [(9, -1)], [(12, 0)], [(13, -1)], [(16, 0)],
      [(19, 1), (21, -1)], [(24, 0)], [(25, -1)], [(28, 0)], [(31, 1), (33, -1)],
      [(34, 2), (36, 0)]]

def dominates (s h : ℤ) : List (ℤ × ℤ) → Prop
  | [] => False
  | p :: tail => (p.1 ≤ s ∧ p.2 ≤ h) ∨ dominates s h tail

theorem dominates_iff (s h : ℤ) (xs : List (ℤ × ℤ)) :
    dominates s h xs ↔ ∃ p ∈ xs, p.1 ≤ s ∧ p.2 ≤ h := by
  induction xs with
  | nil => simp [dominates]
  | cons p xs ih =>
    simp only [dominates, List.mem_cons, ih]
    aesop

set_option maxHeartbeats 30000000 in
theorem cover (kind : Kind) (forced : Bool) (order : Fin 12) (s h m k : ℤ)
    (input : admissible kind forced order s h m k) :
    dominates s h (columns kind forced order) := by
  cases kind <;> cases forced <;> fin_cases order <;>
    norm_num [admissible, rho, columns, dominates, hFloor, gapFloor, poleOrRegular, regular,
      pole, forcedPole, orders, secondOrderFloor, tieMin] at input ⊢ <;>
    omega

theorem column_exists (kind : Kind) (forced : Bool) (order : Fin 12) (s h m k : ℤ)
    (input : admissible kind forced order s h m k) :
    ∃ p ∈ columns kind forced order, p.1 ≤ s ∧ p.2 ≤ h :=
  (dominates_iff s h _).mp (cover kind forced order s h m k input)


end ProximityPrize.SubmissionBinaryLower.BetaKernel.NodePole
