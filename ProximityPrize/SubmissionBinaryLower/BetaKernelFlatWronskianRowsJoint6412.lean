import ProximityPrize.SubmissionBinaryLower.BetaKernelAlphaDiscriminantRowsJoint6412
import ProximityPrize.SubmissionBinaryLower.BetaKernelFlatWronskianRows
set_option Elab.async false
set_option maxRecDepth 5500
set_option maxHeartbeats 2600000
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.flatWronskianJoint6412
def Predicate0 (x : ℕ → ℚ) : Prop := ((x 4) ≥ (0 : ℚ))
def Predicate1 (x : ℕ → ℚ) : Prop := ((x 6) ≥ (0 : ℚ))
def Predicate2 (x : ℕ → ℚ) : Prop := ((x 7) ≥ (0 : ℚ))
def Predicate3 (x : ℕ → ℚ) : Prop := (((x 7) + ((3 : ℚ) * (x 6))) ≤ (63426 : ℚ))
def Predicate4 (x : ℕ → ℚ) : Prop := ((x 2) = ((x 1) + (5242874 : ℚ)))
def Predicate5 (x : ℕ → ℚ) : Prop := ((x 3) = ((x 4) + (x 5)))
def Predicate6 (x : ℕ → ℚ) : Prop := (((x 1) + ((2 : ℚ) * (x 3))) < (416044 : ℚ))
def Predicate7 (x : ℕ → ℚ) : Prop := ((x 10) ≥ (0 : ℚ))
def Predicate8 (x : ℕ → ℚ) : Prop := ((x 11) ≥ (0 : ℚ))
def Predicate9 (x : ℕ → ℚ) : Prop := ((((2 : ℚ) * (x 11)) + (x 10) + (3 : ℚ)) ≤ ((2 : ℚ) * (x 1)))
def Predicate10 (x : ℕ → ℚ) : Prop := (((x 8) + (x 10) + (5 : ℚ)) ≤ ((2 : ℚ) * (x 1)))
def Predicate11 (x : ℕ → ℚ) : Prop := ((0 : ℚ) ≤ (x 5))
def Predicate12 (x : ℕ → ℚ) : Prop := (((2097152 : ℚ) + (x 11) + ((2 : ℚ) * (x 6))) ≤ (((2 : ℚ) * (x 9)) + ((2 : ℚ) * (x 8)) + ((8 : ℚ) * (x 3))))
def Predicate13 (x : ℕ → ℚ) : Prop := ((((((115669367 : ℚ) + ((-(472 : ℚ)) * (x 4))) + ((-(472 : ℚ)) * (x 5))) + ((8728 : ℚ) * (x 6))) + ((-(472 : ℚ)) * (x 7))) < (0 : ℚ))
def Predicate14 (x : ℕ → ℚ) : Prop := ((x 9) ≤ ((x 11) + (x 1) + (-4 : ℚ)))
def Predicate15 (x : ℕ → ℚ) : Prop := 2097158+16*x 6-2*x 1+4*x 11-4*x 8-12*x 3≤x 8
def Predicate16 (x : ℕ → ℚ) : Prop := 2097158+16*x 6-2*x 1+4*x 11-4*x 8-12*x 3≤x 9
def Predicate17 (x : ℕ → ℚ) : Prop := ((x 9) ≤ (((2 : ℚ) * (x 11)) + ((2 : ℚ) * (x 10)) + (-2 : ℚ)))
def Predicate18 (x : ℕ → ℚ) : Prop := (((((((120912242 : ℚ) + ((-(1 : ℚ)) * (x 2))) + ((-(472 : ℚ)) * (x 4))) + ((-(472 : ℚ)) * (x 5))) + ((8728 : ℚ) * (x 6))) + ((-(472 : ℚ)) * (x 7))) < (0 : ℚ))
def Predicate19 (x : ℕ → ℚ) : Prop := (((((((-(575316889444717140207996 : ℚ)) + ((104209897672936854 : ℚ) * (x 2))) + ((283387958973629156 : ℚ) * (x 4))) + ((141688619487695484 : ℚ) * (x 5))) + ((-(107037468987312608 : ℚ)) * (x 6))) + ((337035478660 : ℚ) * (x 7))) ≤ (0 : ℚ))
def Predicate20 (x : ℕ → ℚ) : Prop := (((((((-(575311582672894474454646 : ℚ)) + ((104209885627677258 : ℚ) * (x 2))) + ((283388403815013902 : ℚ) * (x 4))) + ((141689080707502022 : ℚ) * (x 5))) + ((-(107015006480155648 : ℚ)) * (x 6))) + ((814632428936 : ℚ) * (x 7))) ≤ (0 : ℚ))
def Predicate21 (x : ℕ → ℚ) : Prop := (((((((-(1150633778231036573612214 : ℚ)) + ((208419795226613712 : ℚ) * (x 2))) + ((566775917622945782 : ℚ) * (x 4))) + ((283377238813241030 : ℚ) * (x 5))) + ((-(214074937852130732 : ℚ)) * (x 6))) + ((674070957320 : ℚ) * (x 7))) ≤ (0 : ℚ))
def Predicate22 (x : ℕ → ℚ) : Prop := (((((((-(1150623164687391242105514 : ℚ)) + ((208419771136094520 : ℚ) * (x 2))) + ((566776807305715274 : ℚ) * (x 4))) + ((283378161252854106 : ℚ) * (x 5))) + ((-(214030012837816812 : ℚ)) * (x 6))) + ((1629264857872 : ℚ) * (x 7))) ≤ (0 : ℚ))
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
def P105 (x : ℕ→ℚ) : Prop := 5514427 + (-1)* x 2 + (-4)* x 4 + (-2)* x 5 + (2)* x 6≤0
def P107 (x : ℕ→ℚ) : Prop := 5420101 + (-1)* x 2≤0
def P109 (x : ℕ→ℚ) : Prop := -5528231 + (1)* x 2≤0
private theorem r3cut0 (x : ℕ→ℚ) (h0 : P107 x) (h1 : Predicate1 x) (h2 : Predicate13 x) (h3 : Predicate3 x) (h4 : Predicate4 x) (h5 : Predicate5 x) (h6 : Predicate6 x) : False := by
  unfold P107 at h0
  unfold Predicate1 at h1
  unfold Predicate13 at h2
  unfold Predicate3 at h3
  unfold Predicate4 at h4
  unfold Predicate5 at h5
  unfold Predicate6 at h6
  linarith only [h0, h1, h2, h3, h4, h5, h6]
private theorem r3cut1 (x : ℕ→ℚ) (h0 : P107 x) (h1 : Predicate1 x) (h2 : Predicate18 x) (h3 : Predicate3 x) (h4 : Predicate4 x) (h5 : Predicate5 x) (h6 : Predicate6 x) : False := by
  unfold P107 at h0
  unfold Predicate1 at h1
  unfold Predicate18 at h2
  unfold Predicate3 at h3
  unfold Predicate4 at h4
  unfold Predicate5 at h5
  unfold Predicate6 at h6
  linarith only [h0, h1, h2, h3, h4, h5, h6]
private theorem r3cut2 (x : ℕ→ℚ) (h0 : P109 x) (h1 : Predicate0 x) (h2 : Predicate10 x) (h3 : Predicate12 x) (h4 : Predicate14 x) (h5 : Predicate19 x) (h6 : Predicate2 x) (h7 : Predicate3 x) (h8 : Predicate4 x) (h9 : Predicate5 x) (h10 : Predicate7 x) (h11 : Predicate9 x) : False := by
  unfold P109 at h0
  unfold Predicate0 at h1
  unfold Predicate10 at h2
  unfold Predicate12 at h3
  unfold Predicate14 at h4
  unfold Predicate19 at h5
  unfold Predicate2 at h6
  unfold Predicate3 at h7
  unfold Predicate4 at h8
  unfold Predicate5 at h9
  unfold Predicate7 at h10
  unfold Predicate9 at h11
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
private theorem r3cut3 (x : ℕ→ℚ) (h0 : P105 x) (h1 : Predicate0 x) (h2 : Predicate10 x) (h3 : Predicate12 x) (h4 : Predicate15 x) (h5 : Predicate17 x) (h6 : Predicate19 x) (h7 : Predicate2 x) (h8 : Predicate3 x) (h9 : Predicate4 x) (h10 : Predicate5 x) (h11 : Predicate9 x) : False := by
  unfold P105 at h0
  unfold Predicate0 at h1
  unfold Predicate10 at h2
  unfold Predicate12 at h3
  unfold Predicate15 at h4
  unfold Predicate17 at h5
  unfold Predicate19 at h6
  unfold Predicate2 at h7
  unfold Predicate3 at h8
  unfold Predicate4 at h9
  unfold Predicate5 at h10
  unfold Predicate9 at h11
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
private theorem r3cut4 (x : ℕ→ℚ) (h0 : P105 x) (h1 : P109 x) (h2 : Predicate0 x) (h3 : Predicate10 x) (h4 : Predicate12 x) (h5 : Predicate16 x) (h6 : Predicate17 x) (h7 : Predicate19 x) (h8 : Predicate2 x) (h9 : Predicate4 x) (h10 : Predicate5 x) (h11 : Predicate9 x) : False := by
  unfold P105 at h0
  unfold P109 at h1
  unfold Predicate0 at h2
  unfold Predicate10 at h3
  unfold Predicate12 at h4
  unfold Predicate16 at h5
  unfold Predicate17 at h6
  unfold Predicate19 at h7
  unfold Predicate2 at h8
  unfold Predicate4 at h9
  unfold Predicate5 at h10
  unfold Predicate9 at h11
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
private theorem r3cut5 (x : ℕ→ℚ) (h0 : P105 x) (h1 : Predicate0 x) (h2 : Predicate10 x) (h3 : Predicate12 x) (h4 : Predicate14 x) (h5 : Predicate2 x) (h6 : Predicate20 x) (h7 : Predicate3 x) (h8 : Predicate4 x) (h9 : Predicate5 x) (h10 : Predicate7 x) (h11 : Predicate9 x) : False := by
  unfold P105 at h0
  unfold Predicate0 at h1
  unfold Predicate10 at h2
  unfold Predicate12 at h3
  unfold Predicate14 at h4
  unfold Predicate2 at h5
  unfold Predicate20 at h6
  unfold Predicate3 at h7
  unfold Predicate4 at h8
  unfold Predicate5 at h9
  unfold Predicate7 at h10
  unfold Predicate9 at h11
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
private theorem r3cut6 (x : ℕ→ℚ) (h0 : P105 x) (h1 : Predicate0 x) (h2 : Predicate10 x) (h3 : Predicate12 x) (h4 : Predicate15 x) (h5 : Predicate17 x) (h6 : Predicate2 x) (h7 : Predicate20 x) (h8 : Predicate3 x) (h9 : Predicate4 x) (h10 : Predicate5 x) (h11 : Predicate9 x) : False := by
  unfold P105 at h0
  unfold Predicate0 at h1
  unfold Predicate10 at h2
  unfold Predicate12 at h3
  unfold Predicate15 at h4
  unfold Predicate17 at h5
  unfold Predicate2 at h6
  unfold Predicate20 at h7
  unfold Predicate3 at h8
  unfold Predicate4 at h9
  unfold Predicate5 at h10
  unfold Predicate9 at h11
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
private theorem r3cut7 (x : ℕ→ℚ) (h0 : P105 x) (h1 : P109 x) (h2 : Predicate0 x) (h3 : Predicate10 x) (h4 : Predicate12 x) (h5 : Predicate16 x) (h6 : Predicate17 x) (h7 : Predicate2 x) (h8 : Predicate20 x) (h9 : Predicate4 x) (h10 : Predicate5 x) (h11 : Predicate9 x) : False := by
  unfold P105 at h0
  unfold P109 at h1
  unfold Predicate0 at h2
  unfold Predicate10 at h3
  unfold Predicate12 at h4
  unfold Predicate16 at h5
  unfold Predicate17 at h6
  unfold Predicate2 at h7
  unfold Predicate20 at h8
  unfold Predicate4 at h9
  unfold Predicate5 at h10
  unfold Predicate9 at h11
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
private theorem r3cut8 (x : ℕ→ℚ) (h0 : P105 x) (h1 : Predicate0 x) (h2 : Predicate10 x) (h3 : Predicate12 x) (h4 : Predicate14 x) (h5 : Predicate2 x) (h6 : Predicate21 x) (h7 : Predicate3 x) (h8 : Predicate4 x) (h9 : Predicate5 x) (h10 : Predicate7 x) (h11 : Predicate9 x) : False := by
  unfold P105 at h0
  unfold Predicate0 at h1
  unfold Predicate10 at h2
  unfold Predicate12 at h3
  unfold Predicate14 at h4
  unfold Predicate2 at h5
  unfold Predicate21 at h6
  unfold Predicate3 at h7
  unfold Predicate4 at h8
  unfold Predicate5 at h9
  unfold Predicate7 at h10
  unfold Predicate9 at h11
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
private theorem r3cut9 (x : ℕ→ℚ) (h0 : P105 x) (h1 : Predicate0 x) (h2 : Predicate10 x) (h3 : Predicate12 x) (h4 : Predicate15 x) (h5 : Predicate17 x) (h6 : Predicate2 x) (h7 : Predicate21 x) (h8 : Predicate3 x) (h9 : Predicate4 x) (h10 : Predicate5 x) (h11 : Predicate9 x) : False := by
  unfold P105 at h0
  unfold Predicate0 at h1
  unfold Predicate10 at h2
  unfold Predicate12 at h3
  unfold Predicate15 at h4
  unfold Predicate17 at h5
  unfold Predicate2 at h6
  unfold Predicate21 at h7
  unfold Predicate3 at h8
  unfold Predicate4 at h9
  unfold Predicate5 at h10
  unfold Predicate9 at h11
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
private theorem r3cut10 (x : ℕ→ℚ) (h0 : P105 x) (h1 : P109 x) (h2 : Predicate0 x) (h3 : Predicate10 x) (h4 : Predicate12 x) (h5 : Predicate16 x) (h6 : Predicate17 x) (h7 : Predicate2 x) (h8 : Predicate21 x) (h9 : Predicate4 x) (h10 : Predicate5 x) (h11 : Predicate9 x) : False := by
  unfold P105 at h0
  unfold P109 at h1
  unfold Predicate0 at h2
  unfold Predicate10 at h3
  unfold Predicate12 at h4
  unfold Predicate16 at h5
  unfold Predicate17 at h6
  unfold Predicate2 at h7
  unfold Predicate21 at h8
  unfold Predicate4 at h9
  unfold Predicate5 at h10
  unfold Predicate9 at h11
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
private theorem r3cut11 (x : ℕ→ℚ) (h0 : P109 x) (h1 : Predicate0 x) (h2 : Predicate10 x) (h3 : Predicate12 x) (h4 : Predicate14 x) (h5 : Predicate2 x) (h6 : Predicate22 x) (h7 : Predicate3 x) (h8 : Predicate4 x) (h9 : Predicate5 x) (h10 : Predicate7 x) (h11 : Predicate9 x) : False := by
  unfold P109 at h0
  unfold Predicate0 at h1
  unfold Predicate10 at h2
  unfold Predicate12 at h3
  unfold Predicate14 at h4
  unfold Predicate2 at h5
  unfold Predicate22 at h6
  unfold Predicate3 at h7
  unfold Predicate4 at h8
  unfold Predicate5 at h9
  unfold Predicate7 at h10
  unfold Predicate9 at h11
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
private theorem r3cut12 (x : ℕ→ℚ) (h0 : P105 x) (h1 : Predicate0 x) (h2 : Predicate10 x) (h3 : Predicate12 x) (h4 : Predicate15 x) (h5 : Predicate17 x) (h6 : Predicate2 x) (h7 : Predicate22 x) (h8 : Predicate3 x) (h9 : Predicate4 x) (h10 : Predicate5 x) (h11 : Predicate9 x) : False := by
  unfold P105 at h0
  unfold Predicate0 at h1
  unfold Predicate10 at h2
  unfold Predicate12 at h3
  unfold Predicate15 at h4
  unfold Predicate17 at h5
  unfold Predicate2 at h6
  unfold Predicate22 at h7
  unfold Predicate3 at h8
  unfold Predicate4 at h9
  unfold Predicate5 at h10
  unfold Predicate9 at h11
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
private theorem r3cut13 (x : ℕ→ℚ) (h0 : P105 x) (h1 : P109 x) (h2 : Predicate0 x) (h3 : Predicate10 x) (h4 : Predicate12 x) (h5 : Predicate16 x) (h6 : Predicate17 x) (h7 : Predicate2 x) (h8 : Predicate22 x) (h9 : Predicate4 x) (h10 : Predicate5 x) (h11 : Predicate9 x) : False := by
  unfold P105 at h0
  unfold P109 at h1
  unfold Predicate0 at h2
  unfold Predicate10 at h3
  unfold Predicate12 at h4
  unfold Predicate16 at h5
  unfold Predicate17 at h6
  unfold Predicate2 at h7
  unfold Predicate22 at h8
  unfold Predicate4 at h9
  unfold Predicate5 at h10
  unfold Predicate9 at h11
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
theorem exclude_rows (x : ℕ→ℚ) (source : NativeRows x) (r102 : P102 x) (r105 : P105 x) (r107 : P107 x) (r109 : P109 x)
    (f0 : PriceFailure x) (f1 : CompanionUpper x) (f2 : PolarLower x) (f3 : flatWronskian.PriceFailure x)  : False := by
  rcases f0 with a0|a0|a0|a0|a0|a0
  · exact r3cut0 x r107 source.row1 a0 source.row3 source.row4 source.row5 source.row6
  · exact r3cut1 x r107 source.row1 a0 source.row3 source.row4 source.row5 source.row6
  · rcases f1 with a1|a1
    · exact r3cut2 x r109 source.row0 source.row10 source.row12 a1 a0 source.row2 source.row3 source.row4 source.row5 source.row7 source.row9
    · rcases f2 with a2|a2
      · exact r3cut3 x r105 source.row0 source.row10 source.row12 a2 a1 a0 source.row2 source.row3 source.row4 source.row5 source.row9
      · exact r3cut4 x r105 r109 source.row0 source.row10 source.row12 a2 a1 a0 source.row2 source.row4 source.row5 source.row9
  · rcases f1 with a1|a1
    · exact r3cut5 x r105 source.row0 source.row10 source.row12 a1 source.row2 a0 source.row3 source.row4 source.row5 source.row7 source.row9
    · rcases f2 with a2|a2
      · exact r3cut6 x r105 source.row0 source.row10 source.row12 a2 a1 source.row2 a0 source.row3 source.row4 source.row5 source.row9
      · exact r3cut7 x r105 r109 source.row0 source.row10 source.row12 a2 a1 source.row2 a0 source.row4 source.row5 source.row9
  · rcases f1 with a1|a1
    · exact r3cut8 x r105 source.row0 source.row10 source.row12 a1 source.row2 a0 source.row3 source.row4 source.row5 source.row7 source.row9
    · rcases f2 with a2|a2
      · exact r3cut9 x r105 source.row0 source.row10 source.row12 a2 a1 source.row2 a0 source.row3 source.row4 source.row5 source.row9
      · exact r3cut10 x r105 r109 source.row0 source.row10 source.row12 a2 a1 source.row2 a0 source.row4 source.row5 source.row9
  · rcases f1 with a1|a1
    · exact r3cut11 x r109 source.row0 source.row10 source.row12 a1 source.row2 a0 source.row3 source.row4 source.row5 source.row7 source.row9
    · rcases f2 with a2|a2
      · exact r3cut12 x r105 source.row0 source.row10 source.row12 a2 a1 source.row2 a0 source.row3 source.row4 source.row5 source.row9
      · exact r3cut13 x r105 r109 source.row0 source.row10 source.row12 a2 a1 source.row2 a0 source.row4 source.row5 source.row9

end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.flatWronskianJoint6412
