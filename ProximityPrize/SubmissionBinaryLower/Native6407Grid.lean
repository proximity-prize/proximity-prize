import ProximityPrize.SubmissionBinaryLower.Binary6407Table4KPart23
import ProximityPrize.SubmissionBinaryLower.Binary6407Table4Common
import ProximityPrize.SubmissionBinaryLower.Binary6407Table4NonK
import ProximityPrize.SubmissionBinaryLower.B6401T4Grid
set_option Elab.async false

-- merged module GridProfile6407
section Merged_GridProfile6407
set_option Elab.async false

/-! The 237 published Table 4 parameter regions are independent of the
choice of surplus witness. A cover selects a region in one of the five
gap intervals, or the single interval that covers all gaps. -/
namespace ProximityPrize.SubmissionBinaryLower.B6407GridProfile
open B6407T4Rows B6407IntFarkas
set_option autoImplicit false
abbrev Branch := Sum T4ABranch T4BBranch
structure Key where
  branch : Branch
  cLoNum : ℕ
  cLoDen : ℕ
  cHiNum : ℕ
  cHiDen : ℕ
  gap : ℕ×ℕ×ℕ×ℕ
  deriving DecidableEq

def lo (k : Key) : ℚ := k.cLoNum/k.cLoDen
def hi (k : Key) : ℚ := k.cHiNum/k.cHiDen
def single : ℕ×ℕ×ℕ×ℕ := (0,1,1,1)
def coversGap (k : Key) (r : Fin 5) : Prop := k.gap=B6401T4Grid.std5Bounds r ∨ k.gap=single

instance (k : Key) (r : Fin 5) : Decidable (coversGap k r) := inferInstanceAs (Decidable (_ ∨ _))

def covered {n : ℕ} (key : Fin n → Key) (tag : Branch) (r : Fin 5) (finish : ℚ) :
    (current : ℚ) → List (Fin n) → Bool
  | t, [] => decide (finish≤t)
  | t, i::is => decide ((key i).branch=tag ∧ coversGap (key i) r ∧
      0<(key i).cLoDen ∧ 0<(key i).cHiDen ∧ lo (key i)≤t ∧ t≤hi (key i)) &&
      covered key tag r finish (hi (key i)) is

theorem sound {n : ℕ} (key : Fin n → Key) (tag : Branch) (r : Fin 5) (finish start c : ℚ)
    (ids : List (Fin n)) (h : covered key tag r finish start ids=true) (valid : c≤finish) (inRange : start<c) :
    ∃ i : Fin n,(key i).branch=tag ∧ coversGap (key i) r ∧ 0<(key i).cLoDen ∧ 0<(key i).cHiDen ∧
      lo (key i)≤c ∧ c≤hi (key i) := by
  induction ids generalizing start with
  | nil => simp only [covered,decide_eq_true_eq] at h; linarith
  | cons i ids ih =>
    simp only [covered,Bool.and_eq_true,decide_eq_true_eq] at h
    by_cases hit : c≤hi (key i)
    · exact ⟨i,h.1.1,h.1.2.1,h.1.2.2.1,h.1.2.2.2.1,h.1.2.2.2.2.1.trans inRange.le,hit⟩
    · exact ih (hi (key i)) h.2 (lt_of_not_ge hit)


end ProximityPrize.SubmissionBinaryLower.B6407GridProfile

end Merged_GridProfile6407

-- merged module Native6407Grid
section Merged_Native6407Grid
set_option Elab.async false
open ProximityPrize.SubmissionBinaryLower B6407GridProfile B6407T4Rows
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000
namespace Native6407Grid
def first : ℚ := (5*1048575-1)/1048575
def tag (i : Fin 120) : Branch := match i.val with
  | 0 => .inl (.det)
  | 1 => .inl (.p0Zero)
  | 2 => .inl (.p0 false false true false)
  | 3 => .inl (.p0 false true true false)
  | 4 => .inl (.p0 true false false false)
  | 5 => .inl (.p0 true false false true)
  | 6 => .inl (.p0 true false true false)
  | 7 => .inl (.p0 true false true true)
  | 8 => .inl (.p0 true true false false)
  | 9 => .inl (.p0 true true false true)
  | 10 => .inl (.p0 true true true false)
  | 11 => .inl (.p0 true true true true)
  | 12 => .inl (.b1c1 false false 0)
  | 13 => .inl (.b1c1 false false 1)
  | 14 => .inl (.b1c1 false false 2)
  | 15 => .inl (.b1c1 false false 3)
  | 16 => .inl (.b1c1 false false 4)
  | 17 => .inl (.b1c1 false false 5)
  | 18 => .inl (.b1c1 false true 0)
  | 19 => .inl (.b1c1 false true 1)
  | 20 => .inl (.b1c1 false true 2)
  | 21 => .inl (.b1c1 false true 3)
  | 22 => .inl (.b1c1 false true 4)
  | 23 => .inl (.b1c1 false true 5)
  | 24 => .inl (.b1c1 true false 0)
  | 25 => .inl (.b1c1 true false 1)
  | 26 => .inl (.b1c1 true false 2)
  | 27 => .inl (.b1c1 true false 3)
  | 28 => .inl (.b1c1 true false 4)
  | 29 => .inl (.b1c1 true false 5)
  | 30 => .inl (.b1c1 true true 0)
  | 31 => .inl (.b1c1 true true 1)
  | 32 => .inl (.b1c1 true true 2)
  | 33 => .inl (.b1c1 true true 3)
  | 34 => .inl (.b1c1 true true 4)
  | 35 => .inl (.b1c1 true true 5)
  | 36 => .inr ⟨false,false,0,0⟩
  | 37 => .inr ⟨false,false,0,1⟩
  | 38 => .inr ⟨false,false,0,2⟩
  | 39 => .inr ⟨false,false,0,3⟩
  | 40 => .inr ⟨false,false,0,4⟩
  | 41 => .inr ⟨false,false,0,5⟩
  | 42 => .inr ⟨false,false,0,6⟩
  | 43 => .inr ⟨false,false,1,0⟩
  | 44 => .inr ⟨false,false,1,1⟩
  | 45 => .inr ⟨false,false,1,2⟩
  | 46 => .inr ⟨false,false,1,3⟩
  | 47 => .inr ⟨false,false,1,4⟩
  | 48 => .inr ⟨false,false,1,5⟩
  | 49 => .inr ⟨false,false,1,6⟩
  | 50 => .inr ⟨false,false,2,0⟩
  | 51 => .inr ⟨false,false,2,1⟩
  | 52 => .inr ⟨false,false,2,2⟩
  | 53 => .inr ⟨false,false,2,3⟩
  | 54 => .inr ⟨false,false,2,4⟩
  | 55 => .inr ⟨false,false,2,5⟩
  | 56 => .inr ⟨false,false,2,6⟩
  | 57 => .inr ⟨false,true,0,0⟩
  | 58 => .inr ⟨false,true,0,1⟩
  | 59 => .inr ⟨false,true,0,2⟩
  | 60 => .inr ⟨false,true,0,3⟩
  | 61 => .inr ⟨false,true,0,4⟩
  | 62 => .inr ⟨false,true,0,5⟩
  | 63 => .inr ⟨false,true,0,6⟩
  | 64 => .inr ⟨false,true,1,0⟩
  | 65 => .inr ⟨false,true,1,1⟩
  | 66 => .inr ⟨false,true,1,2⟩
  | 67 => .inr ⟨false,true,1,3⟩
  | 68 => .inr ⟨false,true,1,4⟩
  | 69 => .inr ⟨false,true,1,5⟩
  | 70 => .inr ⟨false,true,1,6⟩
  | 71 => .inr ⟨false,true,2,0⟩
  | 72 => .inr ⟨false,true,2,1⟩
  | 73 => .inr ⟨false,true,2,2⟩
  | 74 => .inr ⟨false,true,2,3⟩
  | 75 => .inr ⟨false,true,2,4⟩
  | 76 => .inr ⟨false,true,2,5⟩
  | 77 => .inr ⟨false,true,2,6⟩
  | 78 => .inr ⟨true,false,0,0⟩
  | 79 => .inr ⟨true,false,0,1⟩
  | 80 => .inr ⟨true,false,0,2⟩
  | 81 => .inr ⟨true,false,0,3⟩
  | 82 => .inr ⟨true,false,0,4⟩
  | 83 => .inr ⟨true,false,0,5⟩
  | 84 => .inr ⟨true,false,0,6⟩
  | 85 => .inr ⟨true,false,1,0⟩
  | 86 => .inr ⟨true,false,1,1⟩
  | 87 => .inr ⟨true,false,1,2⟩
  | 88 => .inr ⟨true,false,1,3⟩
  | 89 => .inr ⟨true,false,1,4⟩
  | 90 => .inr ⟨true,false,1,5⟩
  | 91 => .inr ⟨true,false,1,6⟩
  | 92 => .inr ⟨true,false,2,0⟩
  | 93 => .inr ⟨true,false,2,1⟩
  | 94 => .inr ⟨true,false,2,2⟩
  | 95 => .inr ⟨true,false,2,3⟩
  | 96 => .inr ⟨true,false,2,4⟩
  | 97 => .inr ⟨true,false,2,5⟩
  | 98 => .inr ⟨true,false,2,6⟩
  | 99 => .inr ⟨true,true,0,0⟩
  | 100 => .inr ⟨true,true,0,1⟩
  | 101 => .inr ⟨true,true,0,2⟩
  | 102 => .inr ⟨true,true,0,3⟩
  | 103 => .inr ⟨true,true,0,4⟩
  | 104 => .inr ⟨true,true,0,5⟩
  | 105 => .inr ⟨true,true,0,6⟩
  | 106 => .inr ⟨true,true,1,0⟩
  | 107 => .inr ⟨true,true,1,1⟩
  | 108 => .inr ⟨true,true,1,2⟩
  | 109 => .inr ⟨true,true,1,3⟩
  | 110 => .inr ⟨true,true,1,4⟩
  | 111 => .inr ⟨true,true,1,5⟩
  | 112 => .inr ⟨true,true,1,6⟩
  | 113 => .inr ⟨true,true,2,0⟩
  | 114 => .inr ⟨true,true,2,1⟩
  | 115 => .inr ⟨true,true,2,2⟩
  | 116 => .inr ⟨true,true,2,3⟩
  | 117 => .inr ⟨true,true,2,4⟩
  | 118 => .inr ⟨true,true,2,5⟩
  | _ => .inr ⟨true,true,2,6⟩




end Native6407Grid

end Merged_Native6407Grid
