import ProximityPrize.SubmissionBinaryLower.Even64Extra72
import ProximityPrize.SubmissionBinaryLower.PoleRules72
set_option linter.all false
section UnitStrongExtraF72
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R
def StrongExtraF72 (x:ℕ→ℚ) (z db dt back δ τ:ℚ):Prop:=
 ((wall1RowI x∧lossE x∧Point39.ExtraF72 db dt back δ (x 14) ((x 18-x 19)/2) (x 10)
  (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)) ∨
 (wall1RowIII x∧lossEven72 x∧(EvenSmall53 x z db dt back δ ∨ EvenProofExtra72 x z db dt back δ τ))) ∨
 (wall1RowI x∧lossE x∧(Point39.Witness53 .f 16 db dt back δ (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) ∨
  Point39.Witness53 .p 16 db dt back δ (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)))

theorem StrongExtraF72.to53 {x:ℕ→ℚ} {z db dt back δ τ:ℚ}
 (p:StrongExtraF72 x z db dt back δ τ):Strong53 x z db dt back δ:=by
 rcases p with (⟨ri,le,h⟩|⟨ri,le,h|⟨P,lev,hi,w,_⟩⟩)|h
 ·exact .inl (.inl ⟨ri,le,h.old⟩)
 ·exact .inl (.inr ⟨ri,le,.inl h⟩)
 ·exact .inl (.inr ⟨ri,le,.inr ⟨P,lev,hi,w⟩⟩)
 exact .inr h
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
end UnitStrongExtraF72
