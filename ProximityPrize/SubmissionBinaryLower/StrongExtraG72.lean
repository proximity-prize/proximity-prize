import ProximityPrize.SubmissionBinaryLower.StrongExtraF72
set_option linter.all false
set_option maxHeartbeats 3200000
set_option maxRecDepth 6200
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
open B6407NativePlace

/-- Keep the derivative jet in the G certificate together with the other two fees. -/
def jetSpec72 : FifthJet.Branch → Spec
 | .e => ⟨-4,0,0,-4,-2,-4,-2,4,-4,0,-2,-2,-4,0,-2,-4,-2,false,-2,0⟩
 | .d => ⟨-2,0,0,-2,-2,2,2,2,2,0,-2,4,2,0,-2,-2,-2,false,2,0⟩
 | .z => {skipSpec with skip:=false}

def jetShift72 (mode:FifthJet.Branch) (G H L:ℤ):Prop:=
 mode=.z → G=H → (0≤L → 2*H≤L) ∧ (4*H≤L → 6*H≤L)

structure TriRules72 (mode:FifthJet.Branch) (sel:FifthJet.Trial) (P:ℤ) (d:Line53) (C D:ℤ):Prop where
 zero:∀ {k r e w a H c b v i p T u z L xT yT yW yV:ℤ},
  Frame53 k r e w a H 0 c b v i p T u z L xT → Level53 P H → H∣4*(k-r+w) →
  Zero53 k r e w v i → Mode53.g.zero H (k-r+w) z L xT yT →
  Zero (TSpec62 sel) H (k-r+w) z L xT yW →
  Zero (jetSpec72 mode) H (k-r+w) z L xT yV →
  0≤d.price k r e w a 0 c b v i p T u z L xT yT 0+C*yW+D*yV
 far:∀ {k r e w a H G c b v i p T u z L xT yT yW yV:ℤ},
  Frame53 k r e w a H G c b v i p T u z L xT → Level53 P H → H∣4*(k-r+w) →
  H≤G → i+v≤e → w≤r → (2*G-i≤r∨2*G+a≤w+r) →
  (4*(k-r+w)≤H∨(4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w)) →
  Mode53.g.far H (k-r+w) G a k r w i xT yT →
  (TSpec62 sel).low*H+(TSpec62 sel).penalty*min 0 (4*(k-r+w))≤yW →
  (jetSpec72 mode).low*H+(jetSpec72 mode).penalty*min 0 (4*(k-r+w))≤yV →
  0≤d.price k r e w a G c b v i p T u z L xT yT e+C*yW+D*yV
 near:∀ {k r e w a H G c b v i p T u z L xT yT yW yV:ℤ},
  Frame53 k r e w a H G c b v i p T u z L xT → Level53 P H →
  H≤G → i+v≤e → k=r-w → 3*w≤2*r+3*i-4*v → (v=1 → 2≤r) → 0≤L → -H≤xT →
  Near Mode53.g.spec G H a r w i L xT yT → Near (TSpec62 sel) G H a r w i L xT yW →
  Near (jetSpec72 mode) G H a r w i L xT yV → jetShift72 mode G H L →
  0≤d.price k r e w a G c b v i p T u z L xT yT e+C*yW+D*yV
 main:∀ {k r e w a H G c b v i p T u z L xT yT yW yV:ℤ},
  Frame53 k r e w a H G c b v i p T u z L xT → Level53 P H → H∣4*(k-r+w) →
  High53 k r e w a H G b v i → Mode53.g.main H (k-r+w) G L xT yT →
  (2*H≤G→(TSpec62 sel).rest*H≤yW) → (G=H → Main (TSpec62 sel) H (k-r+w) L xT yW) →
  (2*H≤G→(jetSpec72 mode).rest*H≤yV) → (G=H → Main (jetSpec72 mode) H (k-r+w) L xT yV) →
  jetShift72 mode G H L →
  (mode=.d → sel=.psi → G=H → 4*(k-r+w)=3*H → -3*H≤yW) →
  0≤d.price k r e w a G c b v i p T u z L xT yT e+C*yW+D*yV

def TriEligible72 (mode:FifthJet.Branch) (sel:FifthJet.Trial) (P:ℤ) (d:Line53) (C D:ℤ):Prop :=
 0≤d.n∧0≤d.p∧0≤d.l∧TriRules72 mode sel P d C D

def jetFee72 (mode:FifthJet.Branch) (z y V:ℚ):Prop:=
 match mode with
 | .e => V≤16*z+2*(y-4*z)
 | .d => V≤8*z+(y-4*z)
 | .z => V≤0
def TriWitness72 (P:ℤ) (db dt back δ R z K U y low b v a:ℚ):Prop:=
 ∃ (mode:FifthJet.Branch) (sel:FifthJet.Trial) (j c x S W V:ℚ),Band53 P z y j c x∧Fee53 .g z y (8*z+2*K-4*U-4*R) S ∧
  (∀ d:Line53,Eligible53 .g P d → 0≤d.total P db dt back δ R z K U y low b v a j c x S) ∧
  MixFee62 sel z y (8*z+2*K-4*U-4*R) W ∧
  (∀ (d:Line53) (C:ℤ),MixEligible62 sel P d C → 0≤d.total P db dt back δ R z K U y low b v a j c x S + C*W) ∧
  jetFee72 mode z y V ∧
  (P=2048 → (z=0∧c≤0∧x≤0)∨8192≤y) ∧
  ∀ (d:Line53) (C D:ℤ),TriEligible72 mode sel P d C D →
   0≤d.total P db dt back δ R z K U y low b v a j c x S + C*W+D*V

theorem TriWitness72.old {P:ℤ} {db dt back δ R z K U y low b v a:ℚ}
 (w:TriWitness72 P db dt back δ R z K U y low b v a):
 MixWitness62 P db dt back δ R z K U y low b v a:=by
 obtain ⟨_,sel,j,c,x,S,W,_,band,fee,paid,mfee,duo,_⟩:=w
 exact ⟨sel,j,c,x,S,W,band,fee,paid,mfee,duo⟩

def EarlyWitness72 (P:ℤ) (db dt back δ R z K U y low b v a:ℚ):Prop:=
 ∃ (sel:FifthJet.Trial) (j c x S W:ℚ),Band53 P z y j c x∧
  (32255≤y ∨ 320*j≤2097152+133*y ∧ (y≤17248 ∨ 576*j≤2097152+265*y)) ∧
  Fee53 .g z y (8*z+2*K-4*U-4*R) S ∧
  (∀ d:Line53,Eligible53 .g P d → 0≤d.total P db dt back δ R z K U y low b v a j c x S) ∧
  MixFee62 sel z y (8*z+2*K-4*U-4*R) W ∧
  ∀ (d:Line53) (C:ℤ),MixEligible62 sel P d C → 0≤d.total P db dt back δ R z K U y low b v a j c x S + C*W

theorem EarlyWitness72.old {P:ℤ} {db dt back δ R z K U y low b v a:ℚ}
 (w:EarlyWitness72 P db dt back δ R z K U y low b v a):
 MixWitness62 P db dt back δ R z K U y low b v a:=by
 obtain ⟨sel,j,c,x,S,W,band,_,fee,paid,mfee,duo⟩:=w
 exact ⟨sel,j,c,x,S,W,band,fee,paid,mfee,duo⟩

def ExtraG72 (db dt back δ degR zDen degK degU degY nLow nOne nThree a:ℚ):Prop:=
 (Early53 db dt back δ degR zDen degK degU degY nLow nOne nThree ∧
  EarlyWitness72 16 db dt back δ degR zDen degK degU degY nLow nOne nThree a) ∨
  (∃ (m:Mode53) (P:ℤ),m≠.even∧Levels53 P ∧
  (m=.g → Guard53 P db dt back δ degR zDen degK degU degY nLow nOne nThree ∧
   MixWitness62 P db dt back δ degR zDen degK degU degY nLow nOne nThree a ∧
   TriWitness72 P db dt back δ degR zDen degK degU degY nLow nOne nThree a) ∧
  Witness53 m P db dt back δ degR zDen degK degU degY nLow nOne nThree a ∧
  (m=.f → WitnessF72 P db dt back δ degR zDen degK degU degY nLow nOne nThree a))

theorem ExtraG72.old {db dt back δ R z K U y low b v a:ℚ}
 (pr:ExtraG72 db dt back δ R z K U y low b v a):
 Extra53 db dt back δ R z K U y low b v a:=by
 rcases pr with small|⟨m,P,ne,h,mix,w,_⟩
 ·exact .inl ⟨small.1,small.2.old⟩
 exact .inr ⟨m,P,ne,h,fun g=>⟨(mix g).1,(mix g).2.1⟩,w⟩
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39

section UnitStrongExtraG72
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R
def StrongExtraG72 (x:ℕ→ℚ) (z db dt back δ τ:ℚ):Prop:=
 ((wall1RowI x∧lossE x∧Point39.ExtraG72 db dt back δ (x 14) ((x 18-x 19)/2) (x 10)
  (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)) ∨
 (wall1RowIII x∧lossEven72 x∧(EvenSmall53 x z db dt back δ ∨ EvenProofExtra72 x z db dt back δ τ))) ∨
 (wall1RowI x∧lossE x∧(Point39.Witness53 .f 16 db dt back δ (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) ∨
  Point39.Witness53 .p 16 db dt back δ (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)))

theorem StrongExtraG72.to53 {x:ℕ→ℚ} {z db dt back δ τ:ℚ}
 (p:StrongExtraG72 x z db dt back δ τ):Strong53 x z db dt back δ:=by
 rcases p with (⟨ri,le,h⟩|⟨ri,le,h|⟨P,lev,hi,w,_⟩⟩)|h
 ·exact .inl (.inl ⟨ri,le,h.old⟩)
 ·exact .inl (.inr ⟨ri,le,.inl h⟩)
 ·exact .inl (.inr ⟨ri,le,.inr ⟨P,lev,hi,w⟩⟩)
 exact .inr h
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
end UnitStrongExtraG72
