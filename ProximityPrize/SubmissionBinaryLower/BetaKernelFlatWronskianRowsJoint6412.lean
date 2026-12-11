import ProximityPrize.SubmissionBinaryLower.BetaKernelAlphaDiscriminantRowsJoint6412
set_option Elab.async false
set_option maxRecDepth 5500
set_option maxHeartbeats 2600000
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.flatWronskianJoint6412
def Predicate0 (x : ℕ → ℚ) : Prop := ((x 4) ≥ (0 : ℚ))
def Predicate1 (x : ℕ → ℚ) : Prop := ((x 6) ≥ (0 : ℚ))
def Predicate2 (x : ℕ → ℚ) : Prop := ((x 7) ≥ (0 : ℚ))
def Predicate3 (x : ℕ → ℚ) : Prop := (((x 7) + ((3 : ℚ) * (x 6))) ≤ (47821 : ℚ))
def Predicate4 (x : ℕ → ℚ) : Prop := ((x 2) = ((x 1) + (5242874 : ℚ)))
def Predicate5 (x : ℕ → ℚ) : Prop := ((x 3) = ((x 4) + (x 5)))
def Predicate6 (x : ℕ → ℚ) : Prop := (((x 1) + ((2 : ℚ) * (x 3))) < (433373 : ℚ))
def Predicate7 (x : ℕ → ℚ) : Prop := ((x 10) ≥ (0 : ℚ))
def Predicate8 (x : ℕ → ℚ) : Prop := ((x 11) ≥ (0 : ℚ))
def Predicate9 (x : ℕ → ℚ) : Prop := ((((2 : ℚ) * (x 11)) + (x 10) + (3 : ℚ)) ≤ ((2 : ℚ) * (x 1)))
def Predicate10 (x : ℕ → ℚ) : Prop := (((x 8) + (x 10) + (5 : ℚ)) ≤ ((2 : ℚ) * (x 1)))
def Predicate11 (x : ℕ → ℚ) : Prop := ((0 : ℚ) ≤ (x 5))
def Predicate12 (x : ℕ → ℚ) : Prop := (((2097152 : ℚ) + (x 11) + ((2 : ℚ) * (x 6))) ≤ (((2 : ℚ) * (x 9)) + ((2 : ℚ) * (x 8)) + ((8 : ℚ) * (x 3))))
def Predicate13 (x : ℕ → ℚ) : Prop := (((124404419 : ℚ) + ((-(472 : ℚ)) * (x 4)) + ((-(472 : ℚ)) * (x 5)) + ((6360 : ℚ) * (x 6)) + ((-(472 : ℚ)) * (x 7))) < (0 : ℚ))
def Predicate14 (x : ℕ → ℚ) : Prop := ((x 9) ≤ ((x 11) + (x 1) + (-4 : ℚ)))
def Predicate15 (x : ℕ→ℚ) : Prop := 2097158-2*x 1+4*x 11-4*x 8-12*x 3≤x 8
def Predicate16 (x : ℕ→ℚ) : Prop := 2097158-2*x 1+4*x 11-4*x 8-12*x 3≤x 9
def Predicate17 (x : ℕ → ℚ) : Prop := ((x 9) ≤ (((2 : ℚ) * (x 11)) + ((2 : ℚ) * (x 10)) + (-2 : ℚ)))
def Predicate18 (x : ℕ → ℚ) : Prop := (((129647294 : ℚ) + ((-(1 : ℚ)) * (x 2)) + ((-(472 : ℚ)) * (x 4)) + ((-(472 : ℚ)) * (x 5)) + ((6360 : ℚ) * (x 6)) + ((-(472 : ℚ)) * (x 7))) < (0 : ℚ))
def Predicate19 (x : ℕ → ℚ) : Prop := (((-(698165851770936313454724 : ℚ)) + ((126549558239940942 : ℚ) * (x 2)) + ((344137850645823496 : ℚ) * (x 4)) + ((172062380156618848 : ℚ) * (x 5)) + ((-(132226848912370408 : ℚ)) * (x 6)) + ((337035478660 : ℚ) * (x 7))) ≤ (0 : ℚ))
def Predicate20 (x : ℕ → ℚ) : Prop := (((-(698160439783144723142382 : ℚ)) + ((126549546194681346 : ℚ) * (x 2)) + ((344138295487208242 : ℚ) * (x 4)) + ((172062841376425386 : ℚ) * (x 5)) + ((-(132207456342103400 : ℚ)) * (x 6)) + ((814632428936 : ℚ) * (x 7))) ≤ (0 : ℚ))
def Predicate21 (x : ℕ → ℚ) : Prop := (((-(1396331702883928609971498 : ℚ)) + ((253099116360621888 : ℚ) * (x 2)) + ((688275700967334462 : ℚ) * (x 4)) + ((344124760151087758 : ℚ) * (x 5)) + ((-(264453697700131708 : ℚ)) * (x 6)) + ((674070957320 : ℚ) * (x 7))) ≤ (0 : ℚ))
def Predicate22 (x : ℕ → ℚ) : Prop := (((-(1396320878908345429346814 : ℚ)) + ((253099092270102696 : ℚ) * (x 2)) + ((688276590650103954 : ℚ) * (x 4)) + ((344125682590700834 : ℚ) * (x 5)) + ((-(264414912559597692 : ℚ)) * (x 6)) + ((1629264857872 : ℚ) * (x 7))) ≤ (0 : ℚ))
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
def P105 (x : ℕ→ℚ) : Prop := 5515390 + (-1)* x 2 + (-4)* x 4 + (-2)* x 5 + (2)* x 6≤0
def P107 (x : ℕ→ℚ) : Prop := 5454043 + (-1)* x 2≤0

private theorem cut0 (x : ℕ→ℚ) (a1 : Predicate1 x) (a3 : Predicate3 x) (a4 : Predicate4 x) (a5 : Predicate5 x) (a13 : Predicate13 x) (a102 : P102 x) (a107 : P107 x) : False := by
  simp only [Predicate1, Predicate3, Predicate4, Predicate5, Predicate13, P102, P107] at *
  linarith only [a1, a3, a4, a5, a13, a102, a107]

private theorem cut1 (x : ℕ→ℚ) (a1 : Predicate1 x) (a3 : Predicate3 x) (a4 : Predicate4 x) (a5 : Predicate5 x) (a18 : Predicate18 x) (a102 : P102 x) (a107 : P107 x) : False := by
  simp only [Predicate1, Predicate3, Predicate4, Predicate5, Predicate18, P102, P107] at *
  linarith only [a1, a3, a4, a5, a18, a102, a107]

private theorem cut2 (x : ℕ→ℚ) (a0 : Predicate0 x) (a2 : Predicate2 x) (a3 : Predicate3 x) (a4 : Predicate4 x) (a5 : Predicate5 x) (a7 : Predicate7 x) (a9 : Predicate9 x) (a10 : Predicate10 x) (a12 : Predicate12 x) (a14 : Predicate14 x) (a19 : Predicate19 x) (a105 : P105 x) : False := by
  simp only [Predicate0, Predicate2, Predicate3, Predicate4, Predicate5, Predicate7, Predicate9, Predicate10, Predicate12, Predicate14, Predicate19, P105] at *
  linarith only [a0, a2, a3, a4, a5, a7, a9, a10, a12, a14, a19, a105]

private theorem cut3 (x : ℕ→ℚ) (a0 : Predicate0 x) (a2 : Predicate2 x) (a3 : Predicate3 x) (a4 : Predicate4 x) (a5 : Predicate5 x) (a9 : Predicate9 x) (a10 : Predicate10 x) (a12 : Predicate12 x) (a15 : Predicate15 x) (a17 : Predicate17 x) (a19 : Predicate19 x) (a105 : P105 x) : False := by
  simp only [Predicate0, Predicate2, Predicate3, Predicate4, Predicate5, Predicate9, Predicate10, Predicate12, Predicate15, Predicate17, Predicate19, P105] at *
  linarith only [a0, a2, a3, a4, a5, a9, a10, a12, a15, a17, a19, a105]

private theorem cut4 (x : ℕ→ℚ) (a0 : Predicate0 x) (a2 : Predicate2 x) (a3 : Predicate3 x) (a4 : Predicate4 x) (a5 : Predicate5 x) (a9 : Predicate9 x) (a10 : Predicate10 x) (a12 : Predicate12 x) (a16 : Predicate16 x) (a17 : Predicate17 x) (a19 : Predicate19 x) (a105 : P105 x) : False := by
  simp only [Predicate0, Predicate2, Predicate3, Predicate4, Predicate5, Predicate9, Predicate10, Predicate12, Predicate16, Predicate17, Predicate19, P105] at *
  linarith only [a0, a2, a3, a4, a5, a9, a10, a12, a16, a17, a19, a105]

private theorem cut5 (x : ℕ→ℚ) (a0 : Predicate0 x) (a2 : Predicate2 x) (a3 : Predicate3 x) (a4 : Predicate4 x) (a5 : Predicate5 x) (a7 : Predicate7 x) (a9 : Predicate9 x) (a10 : Predicate10 x) (a12 : Predicate12 x) (a14 : Predicate14 x) (a20 : Predicate20 x) (a105 : P105 x) : False := by
  simp only [Predicate0, Predicate2, Predicate3, Predicate4, Predicate5, Predicate7, Predicate9, Predicate10, Predicate12, Predicate14, Predicate20, P105] at *
  linarith only [a0, a2, a3, a4, a5, a7, a9, a10, a12, a14, a20, a105]

private theorem cut6 (x : ℕ→ℚ) (a0 : Predicate0 x) (a2 : Predicate2 x) (a3 : Predicate3 x) (a4 : Predicate4 x) (a5 : Predicate5 x) (a9 : Predicate9 x) (a10 : Predicate10 x) (a12 : Predicate12 x) (a15 : Predicate15 x) (a17 : Predicate17 x) (a20 : Predicate20 x) (a105 : P105 x) : False := by
  simp only [Predicate0, Predicate2, Predicate3, Predicate4, Predicate5, Predicate9, Predicate10, Predicate12, Predicate15, Predicate17, Predicate20, P105] at *
  linarith only [a0, a2, a3, a4, a5, a9, a10, a12, a15, a17, a20, a105]

private theorem cut7 (x : ℕ→ℚ) (a0 : Predicate0 x) (a2 : Predicate2 x) (a3 : Predicate3 x) (a4 : Predicate4 x) (a5 : Predicate5 x) (a9 : Predicate9 x) (a10 : Predicate10 x) (a12 : Predicate12 x) (a16 : Predicate16 x) (a17 : Predicate17 x) (a20 : Predicate20 x) (a105 : P105 x) : False := by
  simp only [Predicate0, Predicate2, Predicate3, Predicate4, Predicate5, Predicate9, Predicate10, Predicate12, Predicate16, Predicate17, Predicate20, P105] at *
  linarith only [a0, a2, a3, a4, a5, a9, a10, a12, a16, a17, a20, a105]

private theorem cut8 (x : ℕ→ℚ) (a0 : Predicate0 x) (a2 : Predicate2 x) (a3 : Predicate3 x) (a4 : Predicate4 x) (a5 : Predicate5 x) (a7 : Predicate7 x) (a9 : Predicate9 x) (a10 : Predicate10 x) (a12 : Predicate12 x) (a14 : Predicate14 x) (a21 : Predicate21 x) (a105 : P105 x) : False := by
  simp only [Predicate0, Predicate2, Predicate3, Predicate4, Predicate5, Predicate7, Predicate9, Predicate10, Predicate12, Predicate14, Predicate21, P105] at *
  linarith only [a0, a2, a3, a4, a5, a7, a9, a10, a12, a14, a21, a105]

private theorem cut9 (x : ℕ→ℚ) (a0 : Predicate0 x) (a2 : Predicate2 x) (a3 : Predicate3 x) (a4 : Predicate4 x) (a5 : Predicate5 x) (a9 : Predicate9 x) (a10 : Predicate10 x) (a12 : Predicate12 x) (a15 : Predicate15 x) (a17 : Predicate17 x) (a21 : Predicate21 x) (a105 : P105 x) : False := by
  simp only [Predicate0, Predicate2, Predicate3, Predicate4, Predicate5, Predicate9, Predicate10, Predicate12, Predicate15, Predicate17, Predicate21, P105] at *
  linarith only [a0, a2, a3, a4, a5, a9, a10, a12, a15, a17, a21, a105]

private theorem cut10 (x : ℕ→ℚ) (a0 : Predicate0 x) (a2 : Predicate2 x) (a3 : Predicate3 x) (a4 : Predicate4 x) (a5 : Predicate5 x) (a9 : Predicate9 x) (a10 : Predicate10 x) (a12 : Predicate12 x) (a16 : Predicate16 x) (a17 : Predicate17 x) (a21 : Predicate21 x) (a105 : P105 x) : False := by
  simp only [Predicate0, Predicate2, Predicate3, Predicate4, Predicate5, Predicate9, Predicate10, Predicate12, Predicate16, Predicate17, Predicate21, P105] at *
  linarith only [a0, a2, a3, a4, a5, a9, a10, a12, a16, a17, a21, a105]

private theorem cut11 (x : ℕ→ℚ) (a0 : Predicate0 x) (a2 : Predicate2 x) (a3 : Predicate3 x) (a4 : Predicate4 x) (a5 : Predicate5 x) (a7 : Predicate7 x) (a9 : Predicate9 x) (a10 : Predicate10 x) (a12 : Predicate12 x) (a14 : Predicate14 x) (a22 : Predicate22 x) (a105 : P105 x) : False := by
  simp only [Predicate0, Predicate2, Predicate3, Predicate4, Predicate5, Predicate7, Predicate9, Predicate10, Predicate12, Predicate14, Predicate22, P105] at *
  linarith only [a0, a2, a3, a4, a5, a7, a9, a10, a12, a14, a22, a105]

private theorem cut12 (x : ℕ→ℚ) (a0 : Predicate0 x) (a2 : Predicate2 x) (a3 : Predicate3 x) (a4 : Predicate4 x) (a5 : Predicate5 x) (a9 : Predicate9 x) (a10 : Predicate10 x) (a12 : Predicate12 x) (a15 : Predicate15 x) (a17 : Predicate17 x) (a22 : Predicate22 x) (a105 : P105 x) : False := by
  simp only [Predicate0, Predicate2, Predicate3, Predicate4, Predicate5, Predicate9, Predicate10, Predicate12, Predicate15, Predicate17, Predicate22, P105] at *
  linarith only [a0, a2, a3, a4, a5, a9, a10, a12, a15, a17, a22, a105]

private theorem cut13 (x : ℕ→ℚ) (a0 : Predicate0 x) (a2 : Predicate2 x) (a3 : Predicate3 x) (a4 : Predicate4 x) (a5 : Predicate5 x) (a9 : Predicate9 x) (a10 : Predicate10 x) (a12 : Predicate12 x) (a16 : Predicate16 x) (a17 : Predicate17 x) (a22 : Predicate22 x) (a105 : P105 x) : False := by
  simp only [Predicate0, Predicate2, Predicate3, Predicate4, Predicate5, Predicate9, Predicate10, Predicate12, Predicate16, Predicate17, Predicate22, P105] at *
  linarith only [a0, a2, a3, a4, a5, a9, a10, a12, a16, a17, a22, a105]

theorem exclude_rows (x : ℕ→ℚ) (source : NativeRows x) (r102 : P102 x) (r105 : P105 x) (r107 : P107 x) (f0 : PriceFailure x) (f1 : CompanionUpper x) (f2 : PolarLower x) : False := by
  rcases f0 with r13|r18|r19|r20|r21|r22 <;> rcases f1 with r14|r17 <;> rcases f2 with r15|r16
  · exact cut0 x (source.row1) (source.row3) (source.row4) (source.row5) r13 r102 r107
  · exact cut0 x (source.row1) (source.row3) (source.row4) (source.row5) r13 r102 r107
  · exact cut0 x (source.row1) (source.row3) (source.row4) (source.row5) r13 r102 r107
  · exact cut0 x (source.row1) (source.row3) (source.row4) (source.row5) r13 r102 r107
  · exact cut1 x (source.row1) (source.row3) (source.row4) (source.row5) r18 r102 r107
  · exact cut1 x (source.row1) (source.row3) (source.row4) (source.row5) r18 r102 r107
  · exact cut1 x (source.row1) (source.row3) (source.row4) (source.row5) r18 r102 r107
  · exact cut1 x (source.row1) (source.row3) (source.row4) (source.row5) r18 r102 r107
  · exact cut2 x (source.row0) (source.row2) (source.row3) (source.row4) (source.row5) (source.row7) (source.row9) (source.row10) (source.row12) r14 r19 r105
  · exact cut2 x (source.row0) (source.row2) (source.row3) (source.row4) (source.row5) (source.row7) (source.row9) (source.row10) (source.row12) r14 r19 r105
  · exact cut3 x (source.row0) (source.row2) (source.row3) (source.row4) (source.row5) (source.row9) (source.row10) (source.row12) r15 r17 r19 r105
  · exact cut4 x (source.row0) (source.row2) (source.row3) (source.row4) (source.row5) (source.row9) (source.row10) (source.row12) r16 r17 r19 r105
  · exact cut5 x (source.row0) (source.row2) (source.row3) (source.row4) (source.row5) (source.row7) (source.row9) (source.row10) (source.row12) r14 r20 r105
  · exact cut5 x (source.row0) (source.row2) (source.row3) (source.row4) (source.row5) (source.row7) (source.row9) (source.row10) (source.row12) r14 r20 r105
  · exact cut6 x (source.row0) (source.row2) (source.row3) (source.row4) (source.row5) (source.row9) (source.row10) (source.row12) r15 r17 r20 r105
  · exact cut7 x (source.row0) (source.row2) (source.row3) (source.row4) (source.row5) (source.row9) (source.row10) (source.row12) r16 r17 r20 r105
  · exact cut8 x (source.row0) (source.row2) (source.row3) (source.row4) (source.row5) (source.row7) (source.row9) (source.row10) (source.row12) r14 r21 r105
  · exact cut8 x (source.row0) (source.row2) (source.row3) (source.row4) (source.row5) (source.row7) (source.row9) (source.row10) (source.row12) r14 r21 r105
  · exact cut9 x (source.row0) (source.row2) (source.row3) (source.row4) (source.row5) (source.row9) (source.row10) (source.row12) r15 r17 r21 r105
  · exact cut10 x (source.row0) (source.row2) (source.row3) (source.row4) (source.row5) (source.row9) (source.row10) (source.row12) r16 r17 r21 r105
  · exact cut11 x (source.row0) (source.row2) (source.row3) (source.row4) (source.row5) (source.row7) (source.row9) (source.row10) (source.row12) r14 r22 r105
  · exact cut11 x (source.row0) (source.row2) (source.row3) (source.row4) (source.row5) (source.row7) (source.row9) (source.row10) (source.row12) r14 r22 r105
  · exact cut12 x (source.row0) (source.row2) (source.row3) (source.row4) (source.row5) (source.row9) (source.row10) (source.row12) r15 r17 r22 r105
  · exact cut13 x (source.row0) (source.row2) (source.row3) (source.row4) (source.row5) (source.row9) (source.row10) (source.row12) r16 r17 r22 r105
#print axioms exclude_rows
end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.flatWronskianJoint6412
