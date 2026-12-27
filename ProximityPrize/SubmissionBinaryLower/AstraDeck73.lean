import ProximityPrize.SubmissionBinaryLower.TipBranch60

namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Lanes73
open Polynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
variable {L : Type*} [Field L] [CharP L 2]

inductive Fibre where
  | outside | ordinary | exceptional
  deriving DecidableEq

def grid : Fibre → ℕ
  | .outside => 0
  | _ => 1

def res : Fibre → ℕ
  | .outside => 8
  | .ordinary => 19
  | .exceptional => 20

-- Keys can be relabelled. Only the insured singleton has a prescribed name.
def keys (y : L) : Fibre → Finset (List L)
  | .outside => {[y], [y,0], [y,0,0]}
  | .ordinary => {[y], [y,0], [y,0,0], [y,0,0,0]}
  | .exceptional => {[y], [y,0], [y+1], [y+1,0], [y+1,0,0]}

def wt (y : L) (f : Fibre) (k : List L) : ℕ :=
  if f ≠ .outside ∧ k = [y] then 70500
  else if (f = .outside ∧ k = [y]) ∨ (f = .ordinary ∧ k = [y,0]) ∨
      (f = .exceptional ∧ k = [y+1]) then 20000 else 10000

def deck (y : L) (f : Fibre) : Deck L where
  keys := keys y f
  wt := wt y f
  pos := by intro e he; cases f <;> simp [keys] at he <;> grind
  unit := by intro e _; unfold wt; split_ifs <;> decide

theorem cost (y : L) (f : Fibre) :
    (deck y f).cost + 200000000 = 100000000 * res f + 3870250000 * grid f := by
  have h : y ≠ y+1 := by simp
  have h' := Ne.symm h
  cases f <;> norm_num [Deck.cost,deck,keys,wt,grid,res,Finset.sum_insert,h,h']
end
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Lanes73
