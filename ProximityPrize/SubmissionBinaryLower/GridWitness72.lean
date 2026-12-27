import ProximityPrize.SubmissionBinaryLower.StrongExtraG72
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
open B6407NativePlace

def FrameBand72 (z y j:ℚ):Prop:=
 (y≤9344) ∨
 (13568≤y) ∨
 (4*z+8192≤y) ∨
 (2*j+2500≤y) ∨
 (4*z+4096=y∧9472≤y∧y≤9984∧2*j≤y) ∨
 (4*z+4096=y∧10240≤y∧y≤11264∧2*j+474≤y) ∨
 (4*z+4096=y∧11520≤y∧2*j+1400≤y) ∨
 (4*z+128=y∧9600≤y∧y≤11136∧2*j+850≤y) ∨
 (4*z+128=y∧11392≤y∧y≤11648∧2*j+850≤y) ∨
 (4*z+128=y∧11904≤y∧y≤12160∧2*j+775≤y) ∨
 (4*z+128=y∧12416≤y∧y≤12672∧2*j+500≤y) ∨
 (4*z+128=y∧12928≤y∧y≤12928∧2*j+424≤y) ∨
 (4*z+128=y∧13184≤y∧y≤13184∧2*j+244≤y) ∨
 (4*z+128=y∧13440≤y∧y≤13440∧2*j+78≤y)

def TriGrid72 (P:ℤ) (db dt back δ R z K U y low b v a:ℚ):Prop:=
 ∃ (mode:FifthJet.Branch) (sel:FifthJet.Trial) (j c x S W V:ℚ),(P=64 → FrameBand72 z y j) ∧ Band53 P z y j c x∧Fee53 .g z y (8*z+2*K-4*U-4*R) S ∧
  (∀ d:Line53,Eligible53 .g P d → 0≤d.total P db dt back δ R z K U y low b v a j c x S) ∧
  MixFee62 sel z y (8*z+2*K-4*U-4*R) W ∧
  (∀ (d:Line53) (C:ℤ),MixEligible62 sel P d C → 0≤d.total P db dt back δ R z K U y low b v a j c x S + C*W) ∧
  jetFee72 mode z y V ∧
  (P=2048 → (z=0∧c≤0∧x≤0)∨8192≤y) ∧
  ∀ (d:Line53) (C D:ℤ),TriEligible72 mode sel P d C D →
   0≤d.total P db dt back δ R z K U y low b v a j c x S + C*W+D*V

theorem TriGrid72.old {P:ℤ} {db dt back δ R z K U y low b v a:ℚ}
 (w:TriGrid72 P db dt back δ R z K U y low b v a):
 TriWitness72 P db dt back δ R z K U y low b v a:=by
 obtain ⟨mode,sel,j,c,x,S,W,V,_,rest⟩:=w
 exact ⟨mode,sel,j,c,x,S,W,V,rest⟩

def ExtraGrid72 (db dt back δ degR zDen degK degU degY nLow nOne nThree a:ℚ):Prop:=
 (Early53 db dt back δ degR zDen degK degU degY nLow nOne nThree ∧
  EarlyWitness72 16 db dt back δ degR zDen degK degU degY nLow nOne nThree a) ∨
  (∃ (m:Mode53) (P:ℤ),m≠.even∧Levels53 P ∧
  (m=.g → Guard53 P db dt back δ degR zDen degK degU degY nLow nOne nThree ∧
   MixWitness62 P db dt back δ degR zDen degK degU degY nLow nOne nThree a ∧
   TriGrid72 P db dt back δ degR zDen degK degU degY nLow nOne nThree a) ∧
  Witness53 m P db dt back δ degR zDen degK degU degY nLow nOne nThree a ∧
  (m=.f → WitnessF72 P db dt back δ degR zDen degK degU degY nLow nOne nThree a))

theorem ExtraGrid72.old {db dt back δ R z K U y low b v a:ℚ}
 (pr:ExtraGrid72 db dt back δ R z K U y low b v a):
 ExtraG72 db dt back δ R z K U y low b v a:=by
 rcases pr with small|⟨m,P,ne,h,mix,w,fw⟩
 ·exact .inl small
 exact .inr ⟨m,P,ne,h,fun g=>⟨(mix g).1,(mix g).2.1,(mix g).2.2.old⟩,w,fw⟩
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R
def StrongExtraGrid72 (x:ℕ→ℚ) (z db dt back δ τ:ℚ):Prop:=
 ((wall1RowI x∧lossE x∧Point39.ExtraGrid72 db dt back δ (x 14) ((x 18-x 19)/2) (x 10)
  (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)) ∨
 (wall1RowIII x∧lossEven72 x∧(EvenSmall53 x z db dt back δ ∨ EvenProofExtra72 x z db dt back δ τ))) ∨
 (wall1RowI x∧lossE x∧(Point39.Witness53 .f 16 db dt back δ (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) ∨
  Point39.Witness53 .p 16 db dt back δ (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)))

theorem StrongExtraGrid72.old {x:ℕ→ℚ} {z db dt back δ τ:ℚ}
 (p:StrongExtraGrid72 x z db dt back δ τ):StrongExtraG72 x z db dt back δ τ:=by
 rcases p with (⟨ri,le,h⟩|h)|h
 ·exact .inl (.inl ⟨ri,le,h.old⟩)
 ·exact .inl (.inr h)
 exact .inr h
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
