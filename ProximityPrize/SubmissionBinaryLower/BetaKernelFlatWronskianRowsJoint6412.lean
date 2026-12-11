import ProximityPrize.SubmissionBinaryLower.BetaKernelAlphaDiscriminantRowsJoint6412
import ProximityPrize.SubmissionBinaryLower.BetaKernelFlatWronskianRows
set_option Elab.async false
set_option maxRecDepth 5500
set_option maxHeartbeats 2600000
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.flatWronskianJoint6412
def Predicate0 (x : ℕ → ℚ) : Prop := ((x 4) ≥ (0 : ℚ))
def Predicate1 (x : ℕ → ℚ) : Prop := ((x 6) ≥ (0 : ℚ))
def Predicate2 (x : ℕ → ℚ) : Prop := ((x 7) ≥ (0 : ℚ))
def Predicate3 (x : ℕ → ℚ) : Prop := (((x 7) + ((3 : ℚ) * (x 6))) ≤ (51757 : ℚ))
def Predicate4 (x : ℕ → ℚ) : Prop := ((x 2) = ((x 1) + (5242874 : ℚ)))
def Predicate5 (x : ℕ → ℚ) : Prop := ((x 3) = ((x 4) + (x 5)))
def Predicate6 (x : ℕ → ℚ) : Prop := (((x 1) + ((2 : ℚ) * (x 3))) < (416044 : ℚ))
def Predicate7 (x : ℕ → ℚ) : Prop := ((x 10) ≥ (0 : ℚ))
def Predicate8 (x : ℕ → ℚ) : Prop := ((x 11) ≥ (0 : ℚ))
def Predicate9 (x : ℕ → ℚ) : Prop := ((((2 : ℚ) * (x 11)) + (x 10) + (3 : ℚ)) ≤ ((2 : ℚ) * (x 1)))
def Predicate10 (x : ℕ → ℚ) : Prop := (((x 8) + (x 10) + (5 : ℚ)) ≤ ((2 : ℚ) * (x 1)))
def Predicate11 (x : ℕ → ℚ) : Prop := ((0 : ℚ) ≤ (x 5))
def Predicate12 (x : ℕ → ℚ) : Prop := (((2097152 : ℚ) + (x 11) + ((2 : ℚ) * (x 6))) ≤ (((2 : ℚ) * (x 9)) + ((2 : ℚ) * (x 8)) + ((8 : ℚ) * (x 3))))
def Predicate13 (x : ℕ → ℚ) : Prop := ((((((122200247 : ℚ) + ((-(472 : ℚ)) * (x 4))) + ((-(472 : ℚ)) * (x 5))) + ((8728 : ℚ) * (x 6))) + ((-(472 : ℚ)) * (x 7))) < (0 : ℚ))
def Predicate14 (x : ℕ → ℚ) : Prop := ((x 9) ≤ ((x 11) + (x 1) + (-4 : ℚ)))
def Predicate15 (x : ℕ → ℚ) : Prop := 2097158-2*x 1+4*x 11-4*x 8-12*x 3≤x 8
def Predicate16 (x : ℕ → ℚ) : Prop := 2097158-2*x 1+4*x 11-4*x 8-12*x 3≤x 9
def Predicate17 (x : ℕ → ℚ) : Prop := ((x 9) ≤ (((2 : ℚ) * (x 11)) + ((2 : ℚ) * (x 10)) + (-2 : ℚ)))
def Predicate18 (x : ℕ → ℚ) : Prop := (((((((127443122 : ℚ) + ((-(1 : ℚ)) * (x 2))) + ((-(472 : ℚ)) * (x 4))) + ((-(472 : ℚ)) * (x 5))) + ((8728 : ℚ) * (x 6))) + ((-(472 : ℚ)) * (x 7))) < (0 : ℚ))
def Predicate19 (x : ℕ → ℚ) : Prop := (((((((-(650154496302212591009808 : ℚ)) + ((117826440393475758 : ℚ) * (x 2))) + ((320416430948012376 : ℚ) * (x 4))) + ((160202133087928496 : ℚ) * (x 5))) + ((-(121023310261501224 : ℚ)) * (x 6))) + ((337035478660 : ℚ) * (x 7))) ≤ (0 : ℚ))
def Predicate20 (x : ℕ → ℚ) : Prop := (((((((-(650149110864244934931978 : ℚ)) + ((117826428348216162 : ℚ) * (x 2))) + ((320416875789397122 : ℚ) * (x 4))) + ((160202594307735034 : ℚ) * (x 5))) + ((-(121000847754344264 : ℚ)) * (x 6))) + ((814632428936 : ℚ) * (x 7))) ≤ (0 : ℚ))
def Predicate21 (x : ℕ → ℚ) : Prop := (((((((-(1300308991946366682592158 : ℚ)) + ((235652880667691520 : ℚ) * (x 2))) + ((640832861571712222 : ℚ) * (x 4))) + ((320404266013707054 : ℚ) * (x 5))) + ((-(242046620400507964 : ℚ)) * (x 6))) + ((674070957320 : ℚ) * (x 7))) ≤ (0 : ℚ))
def Predicate22 (x : ℕ → ℚ) : Prop := (((((((-(1300298221070431370436498 : ℚ)) + ((235652856577172328 : ℚ) * (x 2))) + ((640833751254481714 : ℚ) * (x 4))) + ((320405188453320130 : ℚ) * (x 5))) + ((-(242001695386194044 : ℚ)) * (x 6))) + ((1629264857872 : ℚ) * (x 7))) ≤ (0 : ℚ))
structure NativeRows (x : ℕ → ℚ) : Prop where
  row0 : Predicate0 x
  row1 : Predicate1 x
  row2 : Predicate2 x
  row3 : Predicate3 x
  row4 : Predicate4 x
  row5 : Predicate5 x
  row6 : Predicate6 x
  row7 : Predicate7 x
  row8 : Predicate8 x
  row9 : Predicate9 x
  row10 : Predicate10 x
  row11 : Predicate11 x
  row12 : Predicate12 x
def PriceFailure (x : ℕ → ℚ) : Prop := Predicate13 x ∨ Predicate18 x ∨ Predicate19 x ∨ Predicate20 x ∨ Predicate21 x ∨ Predicate22 x
def CompanionUpper (x : ℕ → ℚ) : Prop := Predicate14 x ∨ Predicate17 x
def PolarLower (x : ℕ → ℚ) : Prop := Predicate15 x ∨ Predicate16 x
theorem price_failure_extended {x : ℕ→ℚ} {wf n₀ n₁ n₃ e : ℤ}
    (w : x 2=wf) (a : x 4=n₀) (b : x 5=n₁) (c : x 6=n₃) (d : x 7=e)
    (no : ¬B6412JointH16Total.EncodedPass wf n₀ n₁ n₃ e) : PriceFailure x :=
  alphaDiscriminantJoint6412.price_failure_extended w a b c d no
def P102 (x : ℕ→ℚ) : Prop := -1048575 + (3)* x 1 + (4)* x 3≤0
def P105 (x : ℕ→ℚ) : Prop := 5515147 + (-1)* x 2 + (-4)* x 4 + (-2)* x 5 + (2)* x 6≤0
def P107 (x : ℕ→ℚ) : Prop := 5440001 + (-1)* x 2≤0
def P109 (x : ℕ→ℚ) : Prop := -5521685 + (1)* x 2≤0
private theorem cut0 (x : ℕ→ℚ) (h0 : Predicate1 x) (h1 : Predicate3 x) (h2 : Predicate4 x) (h3 : Predicate5 x) (h4 : Predicate6 x) (h5 : P107 x) (h6 : flatWronskian.Predicate13 x) : False := by unfold Predicate1 at h0; unfold Predicate3 at h1; unfold Predicate4 at h2; unfold Predicate5 at h3; unfold Predicate6 at h4; unfold P107 at h5; unfold flatWronskian.Predicate13 at h6; linarith only [h0,h1,h2,h3,h4,h5,h6]
private theorem cut1 (x : ℕ→ℚ) (h0 : Predicate1 x) (h1 : Predicate3 x) (h2 : Predicate4 x) (h3 : Predicate5 x) (h4 : Predicate6 x) (h5 : P107 x) (h6 : flatWronskian.Predicate18 x) : False := by unfold Predicate1 at h0; unfold Predicate3 at h1; unfold Predicate4 at h2; unfold Predicate5 at h3; unfold Predicate6 at h4; unfold P107 at h5; unfold flatWronskian.Predicate18 at h6; linarith only [h0,h1,h2,h3,h4,h5,h6]
private theorem cut2 (x : ℕ→ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate3 x) (h3 : Predicate4 x) (h4 : Predicate5 x) (h5 : Predicate7 x) (h6 : Predicate9 x) (h7 : Predicate10 x) (h8 : Predicate12 x) (h9 : Predicate13 x) (h10 : Predicate14 x) (h11 : flatWronskian.Predicate19 x) : False := by unfold Predicate0 at h0; unfold Predicate1 at h1; unfold Predicate3 at h2; unfold Predicate4 at h3; unfold Predicate5 at h4; unfold Predicate7 at h5; unfold Predicate9 at h6; unfold Predicate10 at h7; unfold Predicate12 at h8; unfold Predicate13 at h9; unfold Predicate14 at h10; unfold flatWronskian.Predicate19 at h11; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11]
private theorem cut3 (x : ℕ→ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate3 x) (h3 : Predicate4 x) (h4 : Predicate5 x) (h5 : Predicate7 x) (h6 : Predicate9 x) (h7 : Predicate10 x) (h8 : Predicate12 x) (h9 : Predicate13 x) (h10 : Predicate14 x) (h11 : flatWronskian.Predicate20 x) : False := by unfold Predicate0 at h0; unfold Predicate1 at h1; unfold Predicate3 at h2; unfold Predicate4 at h3; unfold Predicate5 at h4; unfold Predicate7 at h5; unfold Predicate9 at h6; unfold Predicate10 at h7; unfold Predicate12 at h8; unfold Predicate13 at h9; unfold Predicate14 at h10; unfold flatWronskian.Predicate20 at h11; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11]
private theorem cut4 (x : ℕ→ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate3 x) (h3 : Predicate4 x) (h4 : Predicate5 x) (h5 : Predicate7 x) (h6 : Predicate9 x) (h7 : Predicate10 x) (h8 : Predicate12 x) (h9 : Predicate13 x) (h10 : Predicate14 x) (h11 : flatWronskian.Predicate21 x) : False := by unfold Predicate0 at h0; unfold Predicate1 at h1; unfold Predicate3 at h2; unfold Predicate4 at h3; unfold Predicate5 at h4; unfold Predicate7 at h5; unfold Predicate9 at h6; unfold Predicate10 at h7; unfold Predicate12 at h8; unfold Predicate13 at h9; unfold Predicate14 at h10; unfold flatWronskian.Predicate21 at h11; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11]
private theorem cut5 (x : ℕ→ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate3 x) (h3 : Predicate4 x) (h4 : Predicate5 x) (h5 : Predicate7 x) (h6 : Predicate9 x) (h7 : Predicate10 x) (h8 : Predicate12 x) (h9 : Predicate13 x) (h10 : Predicate14 x) (h11 : flatWronskian.Predicate22 x) : False := by unfold Predicate0 at h0; unfold Predicate1 at h1; unfold Predicate3 at h2; unfold Predicate4 at h3; unfold Predicate5 at h4; unfold Predicate7 at h5; unfold Predicate9 at h6; unfold Predicate10 at h7; unfold Predicate12 at h8; unfold Predicate13 at h9; unfold Predicate14 at h10; unfold flatWronskian.Predicate22 at h11; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11]
private theorem cut6 (x : ℕ→ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate3 x) (h3 : Predicate4 x) (h4 : Predicate5 x) (h5 : Predicate9 x) (h6 : Predicate10 x) (h7 : Predicate12 x) (h8 : Predicate13 x) (h9 : Predicate17 x) (h10 : Predicate15 x) (h11 : flatWronskian.Predicate19 x) : False := by unfold Predicate0 at h0; unfold Predicate1 at h1; unfold Predicate3 at h2; unfold Predicate4 at h3; unfold Predicate5 at h4; unfold Predicate9 at h5; unfold Predicate10 at h6; unfold Predicate12 at h7; unfold Predicate13 at h8; unfold Predicate17 at h9; unfold Predicate15 at h10; unfold flatWronskian.Predicate19 at h11; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11]
private theorem cut7 (x : ℕ→ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate3 x) (h3 : Predicate4 x) (h4 : Predicate5 x) (h5 : Predicate9 x) (h6 : Predicate10 x) (h7 : Predicate12 x) (h8 : Predicate13 x) (h9 : Predicate17 x) (h10 : Predicate15 x) (h11 : flatWronskian.Predicate20 x) : False := by unfold Predicate0 at h0; unfold Predicate1 at h1; unfold Predicate3 at h2; unfold Predicate4 at h3; unfold Predicate5 at h4; unfold Predicate9 at h5; unfold Predicate10 at h6; unfold Predicate12 at h7; unfold Predicate13 at h8; unfold Predicate17 at h9; unfold Predicate15 at h10; unfold flatWronskian.Predicate20 at h11; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11]
private theorem cut8 (x : ℕ→ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate3 x) (h3 : Predicate4 x) (h4 : Predicate5 x) (h5 : Predicate9 x) (h6 : Predicate10 x) (h7 : Predicate12 x) (h8 : Predicate13 x) (h9 : Predicate17 x) (h10 : Predicate15 x) (h11 : flatWronskian.Predicate21 x) : False := by unfold Predicate0 at h0; unfold Predicate1 at h1; unfold Predicate3 at h2; unfold Predicate4 at h3; unfold Predicate5 at h4; unfold Predicate9 at h5; unfold Predicate10 at h6; unfold Predicate12 at h7; unfold Predicate13 at h8; unfold Predicate17 at h9; unfold Predicate15 at h10; unfold flatWronskian.Predicate21 at h11; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11]
private theorem cut9 (x : ℕ→ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate3 x) (h3 : Predicate4 x) (h4 : Predicate5 x) (h5 : Predicate9 x) (h6 : Predicate10 x) (h7 : Predicate12 x) (h8 : Predicate13 x) (h9 : Predicate17 x) (h10 : Predicate15 x) (h11 : flatWronskian.Predicate22 x) : False := by unfold Predicate0 at h0; unfold Predicate1 at h1; unfold Predicate3 at h2; unfold Predicate4 at h3; unfold Predicate5 at h4; unfold Predicate9 at h5; unfold Predicate10 at h6; unfold Predicate12 at h7; unfold Predicate13 at h8; unfold Predicate17 at h9; unfold Predicate15 at h10; unfold flatWronskian.Predicate22 at h11; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11]
private theorem cut10 (x : ℕ→ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate3 x) (h3 : P107 x) (h4 : Predicate13 x) (h5 : flatWronskian.Predicate19 x) : False := by unfold Predicate0 at h0; unfold Predicate1 at h1; unfold Predicate3 at h2; unfold P107 at h3; unfold Predicate13 at h4; unfold flatWronskian.Predicate19 at h5; linarith only [h0,h1,h2,h3,h4,h5]
private theorem cut11 (x : ℕ→ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate3 x) (h3 : P107 x) (h4 : Predicate13 x) (h5 : flatWronskian.Predicate20 x) : False := by unfold Predicate0 at h0; unfold Predicate1 at h1; unfold Predicate3 at h2; unfold P107 at h3; unfold Predicate13 at h4; unfold flatWronskian.Predicate20 at h5; linarith only [h0,h1,h2,h3,h4,h5]
private theorem cut12 (x : ℕ→ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate3 x) (h3 : P107 x) (h4 : Predicate13 x) (h5 : flatWronskian.Predicate21 x) : False := by unfold Predicate0 at h0; unfold Predicate1 at h1; unfold Predicate3 at h2; unfold P107 at h3; unfold Predicate13 at h4; unfold flatWronskian.Predicate21 at h5; linarith only [h0,h1,h2,h3,h4,h5]
private theorem cut13 (x : ℕ→ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate3 x) (h3 : P107 x) (h4 : Predicate13 x) (h5 : flatWronskian.Predicate22 x) : False := by unfold Predicate0 at h0; unfold Predicate1 at h1; unfold Predicate3 at h2; unfold P107 at h3; unfold Predicate13 at h4; unfold flatWronskian.Predicate22 at h5; linarith only [h0,h1,h2,h3,h4,h5]
private theorem cut14 (x : ℕ→ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate3 x) (h3 : Predicate4 x) (h4 : Predicate5 x) (h5 : Predicate7 x) (h6 : Predicate9 x) (h7 : Predicate10 x) (h8 : Predicate12 x) (h9 : Predicate18 x) (h10 : Predicate14 x) (h11 : flatWronskian.Predicate19 x) : False := by unfold Predicate0 at h0; unfold Predicate1 at h1; unfold Predicate3 at h2; unfold Predicate4 at h3; unfold Predicate5 at h4; unfold Predicate7 at h5; unfold Predicate9 at h6; unfold Predicate10 at h7; unfold Predicate12 at h8; unfold Predicate18 at h9; unfold Predicate14 at h10; unfold flatWronskian.Predicate19 at h11; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11]
private theorem cut15 (x : ℕ→ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate3 x) (h3 : Predicate4 x) (h4 : Predicate5 x) (h5 : Predicate7 x) (h6 : Predicate9 x) (h7 : Predicate10 x) (h8 : Predicate12 x) (h9 : Predicate18 x) (h10 : Predicate14 x) (h11 : flatWronskian.Predicate20 x) : False := by unfold Predicate0 at h0; unfold Predicate1 at h1; unfold Predicate3 at h2; unfold Predicate4 at h3; unfold Predicate5 at h4; unfold Predicate7 at h5; unfold Predicate9 at h6; unfold Predicate10 at h7; unfold Predicate12 at h8; unfold Predicate18 at h9; unfold Predicate14 at h10; unfold flatWronskian.Predicate20 at h11; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11]
private theorem cut16 (x : ℕ→ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate3 x) (h3 : Predicate4 x) (h4 : Predicate5 x) (h5 : Predicate7 x) (h6 : Predicate9 x) (h7 : Predicate10 x) (h8 : Predicate12 x) (h9 : Predicate18 x) (h10 : Predicate14 x) (h11 : flatWronskian.Predicate21 x) : False := by unfold Predicate0 at h0; unfold Predicate1 at h1; unfold Predicate3 at h2; unfold Predicate4 at h3; unfold Predicate5 at h4; unfold Predicate7 at h5; unfold Predicate9 at h6; unfold Predicate10 at h7; unfold Predicate12 at h8; unfold Predicate18 at h9; unfold Predicate14 at h10; unfold flatWronskian.Predicate21 at h11; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11]
private theorem cut17 (x : ℕ→ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate3 x) (h3 : Predicate4 x) (h4 : Predicate5 x) (h5 : Predicate7 x) (h6 : Predicate9 x) (h7 : Predicate10 x) (h8 : Predicate12 x) (h9 : Predicate18 x) (h10 : Predicate14 x) (h11 : flatWronskian.Predicate22 x) : False := by unfold Predicate0 at h0; unfold Predicate1 at h1; unfold Predicate3 at h2; unfold Predicate4 at h3; unfold Predicate5 at h4; unfold Predicate7 at h5; unfold Predicate9 at h6; unfold Predicate10 at h7; unfold Predicate12 at h8; unfold Predicate18 at h9; unfold Predicate14 at h10; unfold flatWronskian.Predicate22 at h11; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11]
private theorem cut18 (x : ℕ→ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate3 x) (h3 : Predicate4 x) (h4 : Predicate5 x) (h5 : Predicate9 x) (h6 : Predicate10 x) (h7 : Predicate12 x) (h8 : Predicate18 x) (h9 : Predicate17 x) (h10 : Predicate15 x) (h11 : flatWronskian.Predicate19 x) : False := by unfold Predicate0 at h0; unfold Predicate1 at h1; unfold Predicate3 at h2; unfold Predicate4 at h3; unfold Predicate5 at h4; unfold Predicate9 at h5; unfold Predicate10 at h6; unfold Predicate12 at h7; unfold Predicate18 at h8; unfold Predicate17 at h9; unfold Predicate15 at h10; unfold flatWronskian.Predicate19 at h11; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11]
private theorem cut19 (x : ℕ→ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate3 x) (h3 : Predicate4 x) (h4 : Predicate5 x) (h5 : Predicate9 x) (h6 : Predicate10 x) (h7 : Predicate12 x) (h8 : Predicate18 x) (h9 : Predicate17 x) (h10 : Predicate15 x) (h11 : flatWronskian.Predicate20 x) : False := by unfold Predicate0 at h0; unfold Predicate1 at h1; unfold Predicate3 at h2; unfold Predicate4 at h3; unfold Predicate5 at h4; unfold Predicate9 at h5; unfold Predicate10 at h6; unfold Predicate12 at h7; unfold Predicate18 at h8; unfold Predicate17 at h9; unfold Predicate15 at h10; unfold flatWronskian.Predicate20 at h11; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11]
private theorem cut20 (x : ℕ→ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate3 x) (h3 : Predicate4 x) (h4 : Predicate5 x) (h5 : Predicate9 x) (h6 : Predicate10 x) (h7 : Predicate12 x) (h8 : Predicate18 x) (h9 : Predicate17 x) (h10 : Predicate15 x) (h11 : flatWronskian.Predicate21 x) : False := by unfold Predicate0 at h0; unfold Predicate1 at h1; unfold Predicate3 at h2; unfold Predicate4 at h3; unfold Predicate5 at h4; unfold Predicate9 at h5; unfold Predicate10 at h6; unfold Predicate12 at h7; unfold Predicate18 at h8; unfold Predicate17 at h9; unfold Predicate15 at h10; unfold flatWronskian.Predicate21 at h11; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11]
private theorem cut21 (x : ℕ→ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate3 x) (h3 : Predicate4 x) (h4 : Predicate5 x) (h5 : Predicate9 x) (h6 : Predicate10 x) (h7 : Predicate12 x) (h8 : Predicate18 x) (h9 : Predicate17 x) (h10 : Predicate15 x) (h11 : flatWronskian.Predicate22 x) : False := by unfold Predicate0 at h0; unfold Predicate1 at h1; unfold Predicate3 at h2; unfold Predicate4 at h3; unfold Predicate5 at h4; unfold Predicate9 at h5; unfold Predicate10 at h6; unfold Predicate12 at h7; unfold Predicate18 at h8; unfold Predicate17 at h9; unfold Predicate15 at h10; unfold flatWronskian.Predicate22 at h11; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11]
private theorem cut22 (x : ℕ→ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate3 x) (h3 : P107 x) (h4 : Predicate18 x) (h5 : flatWronskian.Predicate19 x) : False := by unfold Predicate0 at h0; unfold Predicate1 at h1; unfold Predicate3 at h2; unfold P107 at h3; unfold Predicate18 at h4; unfold flatWronskian.Predicate19 at h5; linarith only [h0,h1,h2,h3,h4,h5]
private theorem cut23 (x : ℕ→ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate3 x) (h3 : P107 x) (h4 : Predicate18 x) (h5 : flatWronskian.Predicate20 x) : False := by unfold Predicate0 at h0; unfold Predicate1 at h1; unfold Predicate3 at h2; unfold P107 at h3; unfold Predicate18 at h4; unfold flatWronskian.Predicate20 at h5; linarith only [h0,h1,h2,h3,h4,h5]
private theorem cut24 (x : ℕ→ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate3 x) (h3 : P107 x) (h4 : Predicate18 x) (h5 : flatWronskian.Predicate21 x) : False := by unfold Predicate0 at h0; unfold Predicate1 at h1; unfold Predicate3 at h2; unfold P107 at h3; unfold Predicate18 at h4; unfold flatWronskian.Predicate21 at h5; linarith only [h0,h1,h2,h3,h4,h5]
private theorem cut25 (x : ℕ→ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate3 x) (h3 : P107 x) (h4 : Predicate18 x) (h5 : flatWronskian.Predicate22 x) : False := by unfold Predicate0 at h0; unfold Predicate1 at h1; unfold Predicate3 at h2; unfold P107 at h3; unfold Predicate18 at h4; unfold flatWronskian.Predicate22 at h5; linarith only [h0,h1,h2,h3,h4,h5]
private theorem cut26 (x : ℕ→ℚ) (h0 : Predicate0 x) (h1 : Predicate2 x) (h2 : Predicate3 x) (h3 : Predicate4 x) (h4 : Predicate5 x) (h5 : Predicate7 x) (h6 : Predicate9 x) (h7 : Predicate10 x) (h8 : Predicate12 x) (h9 : P109 x) (h10 : Predicate14 x) (h11 : flatWronskian.Predicate19 x) : False := by unfold Predicate0 at h0; unfold Predicate2 at h1; unfold Predicate3 at h2; unfold Predicate4 at h3; unfold Predicate5 at h4; unfold Predicate7 at h5; unfold Predicate9 at h6; unfold Predicate10 at h7; unfold Predicate12 at h8; unfold P109 at h9; unfold Predicate14 at h10; unfold flatWronskian.Predicate19 at h11; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11]
private theorem cut27 (x : ℕ→ℚ) (h0 : Predicate0 x) (h1 : Predicate2 x) (h2 : Predicate3 x) (h3 : Predicate4 x) (h4 : Predicate5 x) (h5 : Predicate7 x) (h6 : Predicate9 x) (h7 : Predicate10 x) (h8 : Predicate12 x) (h9 : P109 x) (h10 : Predicate14 x) (h11 : flatWronskian.Predicate20 x) : False := by unfold Predicate0 at h0; unfold Predicate2 at h1; unfold Predicate3 at h2; unfold Predicate4 at h3; unfold Predicate5 at h4; unfold Predicate7 at h5; unfold Predicate9 at h6; unfold Predicate10 at h7; unfold Predicate12 at h8; unfold P109 at h9; unfold Predicate14 at h10; unfold flatWronskian.Predicate20 at h11; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11]
private theorem cut28 (x : ℕ→ℚ) (h0 : Predicate0 x) (h1 : Predicate2 x) (h2 : Predicate3 x) (h3 : Predicate4 x) (h4 : Predicate5 x) (h5 : Predicate7 x) (h6 : Predicate9 x) (h7 : Predicate10 x) (h8 : Predicate12 x) (h9 : P109 x) (h10 : Predicate14 x) (h11 : flatWronskian.Predicate21 x) : False := by unfold Predicate0 at h0; unfold Predicate2 at h1; unfold Predicate3 at h2; unfold Predicate4 at h3; unfold Predicate5 at h4; unfold Predicate7 at h5; unfold Predicate9 at h6; unfold Predicate10 at h7; unfold Predicate12 at h8; unfold P109 at h9; unfold Predicate14 at h10; unfold flatWronskian.Predicate21 at h11; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11]
private theorem cut29 (x : ℕ→ℚ) (h0 : Predicate0 x) (h1 : Predicate2 x) (h2 : Predicate3 x) (h3 : Predicate4 x) (h4 : Predicate5 x) (h5 : Predicate7 x) (h6 : Predicate9 x) (h7 : Predicate10 x) (h8 : Predicate12 x) (h9 : P109 x) (h10 : Predicate14 x) (h11 : flatWronskian.Predicate22 x) : False := by unfold Predicate0 at h0; unfold Predicate2 at h1; unfold Predicate3 at h2; unfold Predicate4 at h3; unfold Predicate5 at h4; unfold Predicate7 at h5; unfold Predicate9 at h6; unfold Predicate10 at h7; unfold Predicate12 at h8; unfold P109 at h9; unfold Predicate14 at h10; unfold flatWronskian.Predicate22 at h11; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11]
private theorem cut30 (x : ℕ→ℚ) (h0 : Predicate0 x) (h1 : Predicate2 x) (h2 : Predicate3 x) (h3 : Predicate4 x) (h4 : Predicate5 x) (h5 : Predicate9 x) (h6 : Predicate10 x) (h7 : Predicate12 x) (h8 : P105 x) (h9 : Predicate17 x) (h10 : Predicate15 x) (h11 : flatWronskian.Predicate19 x) : False := by unfold Predicate0 at h0; unfold Predicate2 at h1; unfold Predicate3 at h2; unfold Predicate4 at h3; unfold Predicate5 at h4; unfold Predicate9 at h5; unfold Predicate10 at h6; unfold Predicate12 at h7; unfold P105 at h8; unfold Predicate17 at h9; unfold Predicate15 at h10; unfold flatWronskian.Predicate19 at h11; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11]
private theorem cut31 (x : ℕ→ℚ) (h0 : Predicate0 x) (h1 : Predicate2 x) (h2 : Predicate3 x) (h3 : Predicate4 x) (h4 : Predicate5 x) (h5 : Predicate9 x) (h6 : Predicate10 x) (h7 : Predicate12 x) (h8 : P105 x) (h9 : Predicate17 x) (h10 : Predicate15 x) (h11 : flatWronskian.Predicate20 x) : False := by unfold Predicate0 at h0; unfold Predicate2 at h1; unfold Predicate3 at h2; unfold Predicate4 at h3; unfold Predicate5 at h4; unfold Predicate9 at h5; unfold Predicate10 at h6; unfold Predicate12 at h7; unfold P105 at h8; unfold Predicate17 at h9; unfold Predicate15 at h10; unfold flatWronskian.Predicate20 at h11; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11]
private theorem cut32 (x : ℕ→ℚ) (h0 : Predicate0 x) (h1 : Predicate2 x) (h2 : Predicate3 x) (h3 : Predicate4 x) (h4 : Predicate5 x) (h5 : Predicate9 x) (h6 : Predicate10 x) (h7 : Predicate12 x) (h8 : P105 x) (h9 : Predicate17 x) (h10 : Predicate15 x) (h11 : flatWronskian.Predicate21 x) : False := by unfold Predicate0 at h0; unfold Predicate2 at h1; unfold Predicate3 at h2; unfold Predicate4 at h3; unfold Predicate5 at h4; unfold Predicate9 at h5; unfold Predicate10 at h6; unfold Predicate12 at h7; unfold P105 at h8; unfold Predicate17 at h9; unfold Predicate15 at h10; unfold flatWronskian.Predicate21 at h11; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11]
private theorem cut33 (x : ℕ→ℚ) (h0 : Predicate0 x) (h1 : Predicate2 x) (h2 : Predicate3 x) (h3 : Predicate4 x) (h4 : Predicate5 x) (h5 : Predicate9 x) (h6 : Predicate10 x) (h7 : Predicate12 x) (h8 : P105 x) (h9 : Predicate17 x) (h10 : Predicate15 x) (h11 : flatWronskian.Predicate22 x) : False := by unfold Predicate0 at h0; unfold Predicate2 at h1; unfold Predicate3 at h2; unfold Predicate4 at h3; unfold Predicate5 at h4; unfold Predicate9 at h5; unfold Predicate10 at h6; unfold Predicate12 at h7; unfold P105 at h8; unfold Predicate17 at h9; unfold Predicate15 at h10; unfold flatWronskian.Predicate22 at h11; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11]
private theorem cut34 (x : ℕ→ℚ) (h0 : Predicate0 x) (h1 : Predicate2 x) (h2 : Predicate3 x) (h3 : Predicate4 x) (h4 : Predicate5 x) (h5 : Predicate9 x) (h6 : Predicate10 x) (h7 : Predicate12 x) (h8 : P105 x) (h9 : Predicate17 x) (h10 : Predicate16 x) (h11 : flatWronskian.Predicate19 x) : False := by unfold Predicate0 at h0; unfold Predicate2 at h1; unfold Predicate3 at h2; unfold Predicate4 at h3; unfold Predicate5 at h4; unfold Predicate9 at h5; unfold Predicate10 at h6; unfold Predicate12 at h7; unfold P105 at h8; unfold Predicate17 at h9; unfold Predicate16 at h10; unfold flatWronskian.Predicate19 at h11; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11]
private theorem cut35 (x : ℕ→ℚ) (h0 : Predicate0 x) (h1 : Predicate2 x) (h2 : Predicate3 x) (h3 : Predicate4 x) (h4 : Predicate5 x) (h5 : Predicate9 x) (h6 : Predicate10 x) (h7 : Predicate12 x) (h8 : P105 x) (h9 : Predicate17 x) (h10 : Predicate16 x) (h11 : flatWronskian.Predicate20 x) : False := by unfold Predicate0 at h0; unfold Predicate2 at h1; unfold Predicate3 at h2; unfold Predicate4 at h3; unfold Predicate5 at h4; unfold Predicate9 at h5; unfold Predicate10 at h6; unfold Predicate12 at h7; unfold P105 at h8; unfold Predicate17 at h9; unfold Predicate16 at h10; unfold flatWronskian.Predicate20 at h11; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11]
private theorem cut36 (x : ℕ→ℚ) (h0 : Predicate0 x) (h1 : Predicate2 x) (h2 : Predicate3 x) (h3 : Predicate4 x) (h4 : Predicate5 x) (h5 : Predicate9 x) (h6 : Predicate10 x) (h7 : Predicate12 x) (h8 : P105 x) (h9 : Predicate17 x) (h10 : Predicate16 x) (h11 : flatWronskian.Predicate21 x) : False := by unfold Predicate0 at h0; unfold Predicate2 at h1; unfold Predicate3 at h2; unfold Predicate4 at h3; unfold Predicate5 at h4; unfold Predicate9 at h5; unfold Predicate10 at h6; unfold Predicate12 at h7; unfold P105 at h8; unfold Predicate17 at h9; unfold Predicate16 at h10; unfold flatWronskian.Predicate21 at h11; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11]
private theorem cut37 (x : ℕ→ℚ) (h0 : Predicate0 x) (h1 : Predicate2 x) (h2 : Predicate3 x) (h3 : Predicate4 x) (h4 : Predicate5 x) (h5 : Predicate9 x) (h6 : Predicate10 x) (h7 : Predicate12 x) (h8 : P105 x) (h9 : Predicate17 x) (h10 : Predicate16 x) (h11 : flatWronskian.Predicate22 x) : False := by unfold Predicate0 at h0; unfold Predicate2 at h1; unfold Predicate3 at h2; unfold Predicate4 at h3; unfold Predicate5 at h4; unfold Predicate9 at h5; unfold Predicate10 at h6; unfold Predicate12 at h7; unfold P105 at h8; unfold Predicate17 at h9; unfold Predicate16 at h10; unfold flatWronskian.Predicate22 at h11; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11]
theorem exclude_rows (x : ℕ→ℚ) (source : NativeRows x) (r102 : P102 x) (r105 : P105 x) (r107 : P107 x) (r109 : P109 x)
    (f0 : PriceFailure x) (f1 : CompanionUpper x) (f2 : PolarLower x) (f3 : flatWronskian.PriceFailure x) : False := by
  rcases f0 with f0c|f0c|f0c|f0c|f0c|f0c <;> rcases f1 with f1c|f1c <;> rcases f2 with f2c|f2c <;> rcases f3 with f3c|f3c|f3c|f3c|f3c|f3c
  · exact cut0 x source.row1 source.row3 source.row4 source.row5 source.row6 r107 f3c
  · exact cut1 x source.row1 source.row3 source.row4 source.row5 source.row6 r107 f3c
  · exact cut2 x source.row0 source.row1 source.row3 source.row4 source.row5 source.row7 source.row9 source.row10 source.row12 f0c f1c f3c
  · exact cut3 x source.row0 source.row1 source.row3 source.row4 source.row5 source.row7 source.row9 source.row10 source.row12 f0c f1c f3c
  · exact cut4 x source.row0 source.row1 source.row3 source.row4 source.row5 source.row7 source.row9 source.row10 source.row12 f0c f1c f3c
  · exact cut5 x source.row0 source.row1 source.row3 source.row4 source.row5 source.row7 source.row9 source.row10 source.row12 f0c f1c f3c
  · exact cut0 x source.row1 source.row3 source.row4 source.row5 source.row6 r107 f3c
  · exact cut1 x source.row1 source.row3 source.row4 source.row5 source.row6 r107 f3c
  · exact cut2 x source.row0 source.row1 source.row3 source.row4 source.row5 source.row7 source.row9 source.row10 source.row12 f0c f1c f3c
  · exact cut3 x source.row0 source.row1 source.row3 source.row4 source.row5 source.row7 source.row9 source.row10 source.row12 f0c f1c f3c
  · exact cut4 x source.row0 source.row1 source.row3 source.row4 source.row5 source.row7 source.row9 source.row10 source.row12 f0c f1c f3c
  · exact cut5 x source.row0 source.row1 source.row3 source.row4 source.row5 source.row7 source.row9 source.row10 source.row12 f0c f1c f3c
  · exact cut0 x source.row1 source.row3 source.row4 source.row5 source.row6 r107 f3c
  · exact cut1 x source.row1 source.row3 source.row4 source.row5 source.row6 r107 f3c
  · exact cut6 x source.row0 source.row1 source.row3 source.row4 source.row5 source.row9 source.row10 source.row12 f0c f1c f2c f3c
  · exact cut7 x source.row0 source.row1 source.row3 source.row4 source.row5 source.row9 source.row10 source.row12 f0c f1c f2c f3c
  · exact cut8 x source.row0 source.row1 source.row3 source.row4 source.row5 source.row9 source.row10 source.row12 f0c f1c f2c f3c
  · exact cut9 x source.row0 source.row1 source.row3 source.row4 source.row5 source.row9 source.row10 source.row12 f0c f1c f2c f3c
  · exact cut0 x source.row1 source.row3 source.row4 source.row5 source.row6 r107 f3c
  · exact cut1 x source.row1 source.row3 source.row4 source.row5 source.row6 r107 f3c
  · exact cut10 x source.row0 source.row1 source.row3 r107 f0c f3c
  · exact cut11 x source.row0 source.row1 source.row3 r107 f0c f3c
  · exact cut12 x source.row0 source.row1 source.row3 r107 f0c f3c
  · exact cut13 x source.row0 source.row1 source.row3 r107 f0c f3c
  · exact cut0 x source.row1 source.row3 source.row4 source.row5 source.row6 r107 f3c
  · exact cut1 x source.row1 source.row3 source.row4 source.row5 source.row6 r107 f3c
  · exact cut14 x source.row0 source.row1 source.row3 source.row4 source.row5 source.row7 source.row9 source.row10 source.row12 f0c f1c f3c
  · exact cut15 x source.row0 source.row1 source.row3 source.row4 source.row5 source.row7 source.row9 source.row10 source.row12 f0c f1c f3c
  · exact cut16 x source.row0 source.row1 source.row3 source.row4 source.row5 source.row7 source.row9 source.row10 source.row12 f0c f1c f3c
  · exact cut17 x source.row0 source.row1 source.row3 source.row4 source.row5 source.row7 source.row9 source.row10 source.row12 f0c f1c f3c
  · exact cut0 x source.row1 source.row3 source.row4 source.row5 source.row6 r107 f3c
  · exact cut1 x source.row1 source.row3 source.row4 source.row5 source.row6 r107 f3c
  · exact cut14 x source.row0 source.row1 source.row3 source.row4 source.row5 source.row7 source.row9 source.row10 source.row12 f0c f1c f3c
  · exact cut15 x source.row0 source.row1 source.row3 source.row4 source.row5 source.row7 source.row9 source.row10 source.row12 f0c f1c f3c
  · exact cut16 x source.row0 source.row1 source.row3 source.row4 source.row5 source.row7 source.row9 source.row10 source.row12 f0c f1c f3c
  · exact cut17 x source.row0 source.row1 source.row3 source.row4 source.row5 source.row7 source.row9 source.row10 source.row12 f0c f1c f3c
  · exact cut0 x source.row1 source.row3 source.row4 source.row5 source.row6 r107 f3c
  · exact cut1 x source.row1 source.row3 source.row4 source.row5 source.row6 r107 f3c
  · exact cut18 x source.row0 source.row1 source.row3 source.row4 source.row5 source.row9 source.row10 source.row12 f0c f1c f2c f3c
  · exact cut19 x source.row0 source.row1 source.row3 source.row4 source.row5 source.row9 source.row10 source.row12 f0c f1c f2c f3c
  · exact cut20 x source.row0 source.row1 source.row3 source.row4 source.row5 source.row9 source.row10 source.row12 f0c f1c f2c f3c
  · exact cut21 x source.row0 source.row1 source.row3 source.row4 source.row5 source.row9 source.row10 source.row12 f0c f1c f2c f3c
  · exact cut0 x source.row1 source.row3 source.row4 source.row5 source.row6 r107 f3c
  · exact cut1 x source.row1 source.row3 source.row4 source.row5 source.row6 r107 f3c
  · exact cut22 x source.row0 source.row1 source.row3 r107 f0c f3c
  · exact cut23 x source.row0 source.row1 source.row3 r107 f0c f3c
  · exact cut24 x source.row0 source.row1 source.row3 r107 f0c f3c
  · exact cut25 x source.row0 source.row1 source.row3 r107 f0c f3c
  · exact cut0 x source.row1 source.row3 source.row4 source.row5 source.row6 r107 f3c
  · exact cut1 x source.row1 source.row3 source.row4 source.row5 source.row6 r107 f3c
  · exact cut26 x source.row0 source.row2 source.row3 source.row4 source.row5 source.row7 source.row9 source.row10 source.row12 r109 f1c f3c
  · exact cut27 x source.row0 source.row2 source.row3 source.row4 source.row5 source.row7 source.row9 source.row10 source.row12 r109 f1c f3c
  · exact cut28 x source.row0 source.row2 source.row3 source.row4 source.row5 source.row7 source.row9 source.row10 source.row12 r109 f1c f3c
  · exact cut29 x source.row0 source.row2 source.row3 source.row4 source.row5 source.row7 source.row9 source.row10 source.row12 r109 f1c f3c
  · exact cut0 x source.row1 source.row3 source.row4 source.row5 source.row6 r107 f3c
  · exact cut1 x source.row1 source.row3 source.row4 source.row5 source.row6 r107 f3c
  · exact cut26 x source.row0 source.row2 source.row3 source.row4 source.row5 source.row7 source.row9 source.row10 source.row12 r109 f1c f3c
  · exact cut27 x source.row0 source.row2 source.row3 source.row4 source.row5 source.row7 source.row9 source.row10 source.row12 r109 f1c f3c
  · exact cut28 x source.row0 source.row2 source.row3 source.row4 source.row5 source.row7 source.row9 source.row10 source.row12 r109 f1c f3c
  · exact cut29 x source.row0 source.row2 source.row3 source.row4 source.row5 source.row7 source.row9 source.row10 source.row12 r109 f1c f3c
  · exact cut0 x source.row1 source.row3 source.row4 source.row5 source.row6 r107 f3c
  · exact cut1 x source.row1 source.row3 source.row4 source.row5 source.row6 r107 f3c
  · exact cut30 x source.row0 source.row2 source.row3 source.row4 source.row5 source.row9 source.row10 source.row12 r105 f1c f2c f3c
  · exact cut31 x source.row0 source.row2 source.row3 source.row4 source.row5 source.row9 source.row10 source.row12 r105 f1c f2c f3c
  · exact cut32 x source.row0 source.row2 source.row3 source.row4 source.row5 source.row9 source.row10 source.row12 r105 f1c f2c f3c
  · exact cut33 x source.row0 source.row2 source.row3 source.row4 source.row5 source.row9 source.row10 source.row12 r105 f1c f2c f3c
  · exact cut0 x source.row1 source.row3 source.row4 source.row5 source.row6 r107 f3c
  · exact cut1 x source.row1 source.row3 source.row4 source.row5 source.row6 r107 f3c
  · exact cut34 x source.row0 source.row2 source.row3 source.row4 source.row5 source.row9 source.row10 source.row12 r105 f1c f2c f3c
  · exact cut35 x source.row0 source.row2 source.row3 source.row4 source.row5 source.row9 source.row10 source.row12 r105 f1c f2c f3c
  · exact cut36 x source.row0 source.row2 source.row3 source.row4 source.row5 source.row9 source.row10 source.row12 r105 f1c f2c f3c
  · exact cut37 x source.row0 source.row2 source.row3 source.row4 source.row5 source.row9 source.row10 source.row12 r105 f1c f2c f3c
  · exact cut0 x source.row1 source.row3 source.row4 source.row5 source.row6 r107 f3c
  · exact cut1 x source.row1 source.row3 source.row4 source.row5 source.row6 r107 f3c
  · exact cut26 x source.row0 source.row2 source.row3 source.row4 source.row5 source.row7 source.row9 source.row10 source.row12 r109 f1c f3c
  · exact cut27 x source.row0 source.row2 source.row3 source.row4 source.row5 source.row7 source.row9 source.row10 source.row12 r109 f1c f3c
  · exact cut28 x source.row0 source.row2 source.row3 source.row4 source.row5 source.row7 source.row9 source.row10 source.row12 r109 f1c f3c
  · exact cut29 x source.row0 source.row2 source.row3 source.row4 source.row5 source.row7 source.row9 source.row10 source.row12 r109 f1c f3c
  · exact cut0 x source.row1 source.row3 source.row4 source.row5 source.row6 r107 f3c
  · exact cut1 x source.row1 source.row3 source.row4 source.row5 source.row6 r107 f3c
  · exact cut26 x source.row0 source.row2 source.row3 source.row4 source.row5 source.row7 source.row9 source.row10 source.row12 r109 f1c f3c
  · exact cut27 x source.row0 source.row2 source.row3 source.row4 source.row5 source.row7 source.row9 source.row10 source.row12 r109 f1c f3c
  · exact cut28 x source.row0 source.row2 source.row3 source.row4 source.row5 source.row7 source.row9 source.row10 source.row12 r109 f1c f3c
  · exact cut29 x source.row0 source.row2 source.row3 source.row4 source.row5 source.row7 source.row9 source.row10 source.row12 r109 f1c f3c
  · exact cut0 x source.row1 source.row3 source.row4 source.row5 source.row6 r107 f3c
  · exact cut1 x source.row1 source.row3 source.row4 source.row5 source.row6 r107 f3c
  · exact cut30 x source.row0 source.row2 source.row3 source.row4 source.row5 source.row9 source.row10 source.row12 r105 f1c f2c f3c
  · exact cut31 x source.row0 source.row2 source.row3 source.row4 source.row5 source.row9 source.row10 source.row12 r105 f1c f2c f3c
  · exact cut32 x source.row0 source.row2 source.row3 source.row4 source.row5 source.row9 source.row10 source.row12 r105 f1c f2c f3c
  · exact cut33 x source.row0 source.row2 source.row3 source.row4 source.row5 source.row9 source.row10 source.row12 r105 f1c f2c f3c
  · exact cut0 x source.row1 source.row3 source.row4 source.row5 source.row6 r107 f3c
  · exact cut1 x source.row1 source.row3 source.row4 source.row5 source.row6 r107 f3c
  · exact cut34 x source.row0 source.row2 source.row3 source.row4 source.row5 source.row9 source.row10 source.row12 r105 f1c f2c f3c
  · exact cut35 x source.row0 source.row2 source.row3 source.row4 source.row5 source.row9 source.row10 source.row12 r105 f1c f2c f3c
  · exact cut36 x source.row0 source.row2 source.row3 source.row4 source.row5 source.row9 source.row10 source.row12 r105 f1c f2c f3c
  · exact cut37 x source.row0 source.row2 source.row3 source.row4 source.row5 source.row9 source.row10 source.row12 r105 f1c f2c f3c
  · exact cut0 x source.row1 source.row3 source.row4 source.row5 source.row6 r107 f3c
  · exact cut1 x source.row1 source.row3 source.row4 source.row5 source.row6 r107 f3c
  · exact cut26 x source.row0 source.row2 source.row3 source.row4 source.row5 source.row7 source.row9 source.row10 source.row12 r109 f1c f3c
  · exact cut27 x source.row0 source.row2 source.row3 source.row4 source.row5 source.row7 source.row9 source.row10 source.row12 r109 f1c f3c
  · exact cut28 x source.row0 source.row2 source.row3 source.row4 source.row5 source.row7 source.row9 source.row10 source.row12 r109 f1c f3c
  · exact cut29 x source.row0 source.row2 source.row3 source.row4 source.row5 source.row7 source.row9 source.row10 source.row12 r109 f1c f3c
  · exact cut0 x source.row1 source.row3 source.row4 source.row5 source.row6 r107 f3c
  · exact cut1 x source.row1 source.row3 source.row4 source.row5 source.row6 r107 f3c
  · exact cut26 x source.row0 source.row2 source.row3 source.row4 source.row5 source.row7 source.row9 source.row10 source.row12 r109 f1c f3c
  · exact cut27 x source.row0 source.row2 source.row3 source.row4 source.row5 source.row7 source.row9 source.row10 source.row12 r109 f1c f3c
  · exact cut28 x source.row0 source.row2 source.row3 source.row4 source.row5 source.row7 source.row9 source.row10 source.row12 r109 f1c f3c
  · exact cut29 x source.row0 source.row2 source.row3 source.row4 source.row5 source.row7 source.row9 source.row10 source.row12 r109 f1c f3c
  · exact cut0 x source.row1 source.row3 source.row4 source.row5 source.row6 r107 f3c
  · exact cut1 x source.row1 source.row3 source.row4 source.row5 source.row6 r107 f3c
  · exact cut30 x source.row0 source.row2 source.row3 source.row4 source.row5 source.row9 source.row10 source.row12 r105 f1c f2c f3c
  · exact cut31 x source.row0 source.row2 source.row3 source.row4 source.row5 source.row9 source.row10 source.row12 r105 f1c f2c f3c
  · exact cut32 x source.row0 source.row2 source.row3 source.row4 source.row5 source.row9 source.row10 source.row12 r105 f1c f2c f3c
  · exact cut33 x source.row0 source.row2 source.row3 source.row4 source.row5 source.row9 source.row10 source.row12 r105 f1c f2c f3c
  · exact cut0 x source.row1 source.row3 source.row4 source.row5 source.row6 r107 f3c
  · exact cut1 x source.row1 source.row3 source.row4 source.row5 source.row6 r107 f3c
  · exact cut34 x source.row0 source.row2 source.row3 source.row4 source.row5 source.row9 source.row10 source.row12 r105 f1c f2c f3c
  · exact cut35 x source.row0 source.row2 source.row3 source.row4 source.row5 source.row9 source.row10 source.row12 r105 f1c f2c f3c
  · exact cut36 x source.row0 source.row2 source.row3 source.row4 source.row5 source.row9 source.row10 source.row12 r105 f1c f2c f3c
  · exact cut37 x source.row0 source.row2 source.row3 source.row4 source.row5 source.row9 source.row10 source.row12 r105 f1c f2c f3c
  · exact cut0 x source.row1 source.row3 source.row4 source.row5 source.row6 r107 f3c
  · exact cut1 x source.row1 source.row3 source.row4 source.row5 source.row6 r107 f3c
  · exact cut26 x source.row0 source.row2 source.row3 source.row4 source.row5 source.row7 source.row9 source.row10 source.row12 r109 f1c f3c
  · exact cut27 x source.row0 source.row2 source.row3 source.row4 source.row5 source.row7 source.row9 source.row10 source.row12 r109 f1c f3c
  · exact cut28 x source.row0 source.row2 source.row3 source.row4 source.row5 source.row7 source.row9 source.row10 source.row12 r109 f1c f3c
  · exact cut29 x source.row0 source.row2 source.row3 source.row4 source.row5 source.row7 source.row9 source.row10 source.row12 r109 f1c f3c
  · exact cut0 x source.row1 source.row3 source.row4 source.row5 source.row6 r107 f3c
  · exact cut1 x source.row1 source.row3 source.row4 source.row5 source.row6 r107 f3c
  · exact cut26 x source.row0 source.row2 source.row3 source.row4 source.row5 source.row7 source.row9 source.row10 source.row12 r109 f1c f3c
  · exact cut27 x source.row0 source.row2 source.row3 source.row4 source.row5 source.row7 source.row9 source.row10 source.row12 r109 f1c f3c
  · exact cut28 x source.row0 source.row2 source.row3 source.row4 source.row5 source.row7 source.row9 source.row10 source.row12 r109 f1c f3c
  · exact cut29 x source.row0 source.row2 source.row3 source.row4 source.row5 source.row7 source.row9 source.row10 source.row12 r109 f1c f3c
  · exact cut0 x source.row1 source.row3 source.row4 source.row5 source.row6 r107 f3c
  · exact cut1 x source.row1 source.row3 source.row4 source.row5 source.row6 r107 f3c
  · exact cut30 x source.row0 source.row2 source.row3 source.row4 source.row5 source.row9 source.row10 source.row12 r105 f1c f2c f3c
  · exact cut31 x source.row0 source.row2 source.row3 source.row4 source.row5 source.row9 source.row10 source.row12 r105 f1c f2c f3c
  · exact cut32 x source.row0 source.row2 source.row3 source.row4 source.row5 source.row9 source.row10 source.row12 r105 f1c f2c f3c
  · exact cut33 x source.row0 source.row2 source.row3 source.row4 source.row5 source.row9 source.row10 source.row12 r105 f1c f2c f3c
  · exact cut0 x source.row1 source.row3 source.row4 source.row5 source.row6 r107 f3c
  · exact cut1 x source.row1 source.row3 source.row4 source.row5 source.row6 r107 f3c
  · exact cut34 x source.row0 source.row2 source.row3 source.row4 source.row5 source.row9 source.row10 source.row12 r105 f1c f2c f3c
  · exact cut35 x source.row0 source.row2 source.row3 source.row4 source.row5 source.row9 source.row10 source.row12 r105 f1c f2c f3c
  · exact cut36 x source.row0 source.row2 source.row3 source.row4 source.row5 source.row9 source.row10 source.row12 r105 f1c f2c f3c
  · exact cut37 x source.row0 source.row2 source.row3 source.row4 source.row5 source.row9 source.row10 source.row12 r105 f1c f2c f3c
end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.flatWronskianJoint6412
