import ProximityPrize.SubmissionBinaryLower.AstraDeck73

namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Lanes73
open Polynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
variable {L : Type*} [Field L] [CharP L 2]

-- A depth specifies exactly the number of earned keys in one lane.
inductive State : Fibre → ℕ → ℕ → ℕ → Prop where
  | out0 : State .outside 0 0 0
  | out2 : State .outside 2 0 1
  | out4 : State .outside 4 0 3
  | miss : State .ordinary 0 0 0
  | hit3 : State .ordinary 3 1 1
  | hit5 : State .ordinary 5 1 2
  | hit7 : State .ordinary 7 1 4
  | exc3 : State .exceptional 3 1 1
  | exc4 : State .exceptional 4 1 2
  | other : State .exceptional 4 0 3

def word (y : L) (f : Fibre) (hit depth : ℕ) : L[X] :=
  C (if f = .exceptional ∧ hit = 0 then y+1 else y) + Polynomial.X^depth

theorem key (y : L) {f : Fibre} (g : grid f = 1) :
    [y] ∈ (deck y f).keys ∧ (deck y f).wt [y] = 70500 := by
  cases f <;> simp [deck,keys,wt,grid] at *

private theorem empty_matches (P : L[X]) : keyMatches [] P := fun i => Fin.elim0 i

theorem points (y : L) {f : Fibre} {h hit depth : ℕ} (st : State f h hit depth) :
    (if depth = 0 then 0 else (deck y f).reward (word y f hit depth)) = 10000*h+40500*hit ∧
    (if depth = 0 then 0 else (deck y f).count (word y f hit depth)) = depth ∧
    depth + 2*hit ≤ h ∧
    (grid f = 1 → (depth ≠ 0 ∧ keyMatches [y] (word y f hit depth) ↔ hit = 1)) := by
  have hn : y ≠ y+1 := by simp
  have hn' := Ne.symm hn
  cases st <;> norm_num [Deck.reward,Deck.count,Finset.filter_insert,Finset.filter_singleton,-map_add,deck,keys,wt,grid,Finset.sum_insert,
    word, matches_cons, empty_matches, ← coeff_zero_eq_eval_zero,sectionTail_coeff,coeff_add,coeff_C,coeff_X_pow,hn,hn']

theorem head_eq (y : L) {f : Fibre} {h hit depth : ℕ} (_st : State f h hit depth)
    (live : depth ≠ 0) :
    (word y f hit depth).coeff 0 = if f = .exceptional ∧ hit = 0 then y+1 else y := by
  simp [word,coeff_X_pow,Ne.symm live]

theorem separated (y : L) {h₁ h₂ i j d e : ℕ}
    (a : State .exceptional h₁ i d) (b : State .exceptional h₂ j e) (ne : i ≠ j)
    (hd : d ≠ 0) (he : e ≠ 0) {k : List L} (hk : k ≠ [])
    (p : keyMatches k (word y .exceptional i d))
    (q : keyMatches k (word y .exceptional j e)) : False := by
  have pos := List.length_pos_iff.mpr hk
  have eq := (p ⟨0,pos⟩).trans (q ⟨0,pos⟩).symm
  have eq' : (word y .exceptional i d).coeff 0 = (word y .exceptional j e).coeff 0 := eq
  rw [head_eq y a hd,head_eq y b he] at eq'
  cases a <;> cases b <;> simp_all
end
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Lanes73
