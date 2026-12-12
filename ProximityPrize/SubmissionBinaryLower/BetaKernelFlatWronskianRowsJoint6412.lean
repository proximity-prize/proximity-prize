import ProximityPrize.SubmissionBinaryLower.BetaKernelAlphaDiscriminantRowsJoint6412
import ProximityPrize.SubmissionBinaryLower.BetaKernelFlatWronskianRows
set_option Elab.async false
set_option maxRecDepth 5500
set_option maxHeartbeats 2600000
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.flatWronskianJoint6412
def Predicate0 (x : ℕ → ℚ) : Prop := ((x 4) ≥ (0 : ℚ))
def Predicate1 (x : ℕ → ℚ) : Prop := ((x 6) ≥ (0 : ℚ))
def Predicate2 (x : ℕ → ℚ) : Prop := ((x 7) ≥ (0 : ℚ))
def Predicate3 (x : ℕ → ℚ) : Prop := (((x 7) + ((3 : ℚ) * (x 6))) ≤ (59519 : ℚ))
def Predicate4 (x : ℕ → ℚ) : Prop := ((x 2) = ((x 1) + (5242874 : ℚ)))
def Predicate5 (x : ℕ → ℚ) : Prop := ((x 3) = ((x 4) + (x 5)))
def Predicate6 (x : ℕ → ℚ) : Prop := (((x 1) + ((2 : ℚ) * (x 3))) < (418946 : ℚ))
def Predicate7 (x : ℕ → ℚ) : Prop := ((x 10) ≥ (0 : ℚ))
def Predicate8 (x : ℕ → ℚ) : Prop := ((x 11) ≥ (0 : ℚ))
def Predicate9 (x : ℕ → ℚ) : Prop := ((((2 : ℚ) * (x 11)) + (x 10) + (3 : ℚ)) ≤ ((2 : ℚ) * (x 1)))
def Predicate10 (x : ℕ → ℚ) : Prop := (((x 8) + (x 10) + (5 : ℚ)) ≤ ((2 : ℚ) * (x 1)))
def Predicate11 (x : ℕ → ℚ) : Prop := ((0 : ℚ) ≤ (x 5))
def Predicate12 (x : ℕ → ℚ) : Prop := (((2097152 : ℚ) + (x 11) + ((2 : ℚ) * (x 6))) ≤ (((2 : ℚ) * (x 9)) + ((2 : ℚ) * (x 8)) + ((8 : ℚ) * (x 3))))
def Predicate13 (x : ℕ → ℚ) : Prop := ((((((85340502 : ℚ) + ((-(472 : ℚ)) * (x 4))) + ((-(472 : ℚ)) * (x 5))) + ((8728 : ℚ) * (x 6))) + ((-(472 : ℚ)) * (x 7))) < (0 : ℚ))
def Predicate14 (x : ℕ → ℚ) : Prop := ((x 9) ≤ ((x 11) + (x 1) + (-4 : ℚ)))
def Predicate15 (x : ℕ → ℚ) : Prop := 2097158+16*x 6-2*x 1+4*x 11-4*x 8-12*x 3≤x 8
def Predicate16 (x : ℕ → ℚ) : Prop := 2097158+16*x 6-2*x 1+4*x 11-4*x 8-12*x 3≤x 9
def Predicate17 (x : ℕ → ℚ) : Prop := ((x 9) ≤ (((2 : ℚ) * (x 11)) + ((2 : ℚ) * (x 10)) + (-2 : ℚ)))
def Predicate18 (x : ℕ → ℚ) : Prop := (((((((90583377 : ℚ) + ((-(1 : ℚ)) * (x 2))) + ((-(472 : ℚ)) * (x 4))) + ((-(472 : ℚ)) * (x 5))) + ((8728 : ℚ) * (x 6))) + ((-(472 : ℚ)) * (x 7))) < (0 : ℚ))
def Predicate19 (x : ℕ → ℚ) : Prop := (((((((-(607276525857808041886238 : ℚ)) + ((110019728606650506 : ℚ) * (x 2))) + ((298494829985554996 : ℚ) * (x 4))) + ((149241740052963114 : ℚ) * (x 5))) + ((-(116775687262551090 : ℚ)) * (x 6))) + ((350910097548 : ℚ) * (x 7))) ≤ (0 : ℚ))
def Predicate20 (x : ℕ → ℚ) : Prop := (((((((-(607270478998112441144571 : ℚ)) + ((110019715685420940 : ℚ) * (x 2))) + ((298495347030018106 : ℚ) * (x 4))) + ((149242274626282658 : ℚ) * (x 5))) + ((-(116751398359341496 : ℚ)) * (x 6))) + ((903010899320 : ℚ) * (x 7))) ≤ (0 : ℚ))
def Predicate21 (x : ℕ → ℚ) : Prop := (((((((-(1214553051009471105174184 : ℚ)) + ((220039457085368046 : ℚ) * (x 2))) + ((596989659624017530 : ℚ) * (x 4))) + ((298483479932386800 : ℚ) * (x 5))) + ((-(233551374389314758 : ℚ)) * (x 6))) + ((701820195096 : ℚ) * (x 7))) ≤ (0 : ℚ))
def Predicate22 (x : ℕ → ℚ) : Prop := (((((((-(1214540957290079903690850 : ℚ)) + ((220039431242908914 : ℚ) * (x 2))) + ((596990693712943750 : ℚ) * (x 4))) + ((298484549079025888 : ℚ) * (x 5))) + ((-(233502796582895570 : ℚ)) * (x 6))) + ((1806021798640 : ℚ) * (x 7))) ≤ (0 : ℚ))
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
def P105 (x : ℕ→ℚ) : Prop := 5514667 + (-1)* x 2 + (-4)* x 4 + (-2)* x 5 + (2)* x 6≤0
def P107 (x : ℕ→ℚ) : Prop := 5430001 + (-1)* x 2≤0
def P109 (x : ℕ→ℚ) : Prop := -5526050 + (1)* x 2≤0
private theorem cut0 (x : ℕ→ℚ)
    (h0 : Predicate1 x)
    (h1 : Predicate10 x)
    (h2 : Predicate12 x)
    (h3 : Predicate14 x)
    (h4 : Predicate3 x)
    (h5 : Predicate5 x)
    (h6 : Predicate6 x)
    (h7 : Predicate7 x)
    (h8 : Predicate9 x)
    (h9 : flatWronskian.Predicate13 x) : False := by
  unfold Predicate1 at h0
  unfold Predicate10 at h1
  unfold Predicate12 at h2
  unfold Predicate14 at h3
  unfold Predicate3 at h4
  unfold Predicate5 at h5
  unfold Predicate6 at h6
  unfold Predicate7 at h7
  unfold Predicate9 at h8
  unfold flatWronskian.Predicate13 at h9
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]

private theorem cut1 (x : ℕ→ℚ)
    (h0 : P109 x)
    (h1 : Predicate1 x)
    (h2 : Predicate10 x)
    (h3 : Predicate12 x)
    (h4 : Predicate14 x)
    (h5 : Predicate3 x)
    (h6 : Predicate5 x)
    (h7 : Predicate6 x)
    (h8 : Predicate7 x)
    (h9 : Predicate9 x)
    (h10 : flatWronskian.Predicate18 x) : False := by
  unfold P109 at h0
  unfold Predicate1 at h1
  unfold Predicate10 at h2
  unfold Predicate12 at h3
  unfold Predicate14 at h4
  unfold Predicate3 at h5
  unfold Predicate5 at h6
  unfold Predicate6 at h7
  unfold Predicate7 at h8
  unfold Predicate9 at h9
  unfold flatWronskian.Predicate18 at h10
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]

private theorem cut2 (x : ℕ→ℚ)
    (h0 : P107 x)
    (h1 : Predicate0 x)
    (h2 : Predicate1 x)
    (h3 : Predicate13 x)
    (h4 : Predicate3 x)
    (h5 : flatWronskian.Predicate19 x) : False := by
  unfold P107 at h0
  unfold Predicate0 at h1
  unfold Predicate1 at h2
  unfold Predicate13 at h3
  unfold Predicate3 at h4
  unfold flatWronskian.Predicate19 at h5
  linarith only [h0, h1, h2, h3, h4, h5]

private theorem cut3 (x : ℕ→ℚ)
    (h0 : P107 x)
    (h1 : Predicate0 x)
    (h2 : Predicate1 x)
    (h3 : Predicate13 x)
    (h4 : Predicate3 x)
    (h5 : flatWronskian.Predicate20 x) : False := by
  unfold P107 at h0
  unfold Predicate0 at h1
  unfold Predicate1 at h2
  unfold Predicate13 at h3
  unfold Predicate3 at h4
  unfold flatWronskian.Predicate20 at h5
  linarith only [h0, h1, h2, h3, h4, h5]

private theorem cut4 (x : ℕ→ℚ)
    (h0 : P107 x)
    (h1 : Predicate0 x)
    (h2 : Predicate1 x)
    (h3 : Predicate13 x)
    (h4 : Predicate3 x)
    (h5 : flatWronskian.Predicate21 x) : False := by
  unfold P107 at h0
  unfold Predicate0 at h1
  unfold Predicate1 at h2
  unfold Predicate13 at h3
  unfold Predicate3 at h4
  unfold flatWronskian.Predicate21 at h5
  linarith only [h0, h1, h2, h3, h4, h5]

private theorem cut5 (x : ℕ→ℚ)
    (h0 : P107 x)
    (h1 : Predicate0 x)
    (h2 : Predicate1 x)
    (h3 : Predicate13 x)
    (h4 : Predicate3 x)
    (h5 : flatWronskian.Predicate22 x) : False := by
  unfold P107 at h0
  unfold Predicate0 at h1
  unfold Predicate1 at h2
  unfold Predicate13 at h3
  unfold Predicate3 at h4
  unfold flatWronskian.Predicate22 at h5
  linarith only [h0, h1, h2, h3, h4, h5]

private theorem cut6 (x : ℕ→ℚ)
    (h0 : Predicate1 x)
    (h1 : Predicate3 x)
    (h2 : Predicate5 x)
    (h3 : Predicate6 x)
    (h4 : Predicate7 x)
    (h5 : Predicate8 x)
    (h6 : Predicate9 x)
    (h7 : flatWronskian.Predicate13 x) : False := by
  unfold Predicate1 at h0
  unfold Predicate3 at h1
  unfold Predicate5 at h2
  unfold Predicate6 at h3
  unfold Predicate7 at h4
  unfold Predicate8 at h5
  unfold Predicate9 at h6
  unfold flatWronskian.Predicate13 at h7
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7]

private theorem cut7 (x : ℕ→ℚ)
    (h0 : P109 x)
    (h1 : Predicate1 x)
    (h2 : Predicate10 x)
    (h3 : Predicate12 x)
    (h4 : Predicate15 x)
    (h5 : Predicate17 x)
    (h6 : Predicate3 x)
    (h7 : Predicate5 x)
    (h8 : Predicate6 x)
    (h9 : Predicate7 x)
    (h10 : flatWronskian.Predicate18 x) : False := by
  unfold P109 at h0
  unfold Predicate1 at h1
  unfold Predicate10 at h2
  unfold Predicate12 at h3
  unfold Predicate15 at h4
  unfold Predicate17 at h5
  unfold Predicate3 at h6
  unfold Predicate5 at h7
  unfold Predicate6 at h8
  unfold Predicate7 at h9
  unfold flatWronskian.Predicate18 at h10
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]

private theorem cut8 (x : ℕ→ℚ)
    (h0 : Predicate1 x)
    (h1 : Predicate10 x)
    (h2 : Predicate12 x)
    (h3 : Predicate17 x)
    (h4 : Predicate3 x)
    (h5 : Predicate5 x)
    (h6 : Predicate6 x)
    (h7 : Predicate8 x)
    (h8 : Predicate9 x)
    (h9 : flatWronskian.Predicate13 x) : False := by
  unfold Predicate1 at h0
  unfold Predicate10 at h1
  unfold Predicate12 at h2
  unfold Predicate17 at h3
  unfold Predicate3 at h4
  unfold Predicate5 at h5
  unfold Predicate6 at h6
  unfold Predicate8 at h7
  unfold Predicate9 at h8
  unfold flatWronskian.Predicate13 at h9
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]

private theorem cut9 (x : ℕ→ℚ)
    (h0 : P109 x)
    (h1 : Predicate1 x)
    (h2 : Predicate10 x)
    (h3 : Predicate12 x)
    (h4 : Predicate17 x)
    (h5 : Predicate3 x)
    (h6 : Predicate5 x)
    (h7 : Predicate6 x)
    (h8 : Predicate8 x)
    (h9 : Predicate9 x)
    (h10 : flatWronskian.Predicate18 x) : False := by
  unfold P109 at h0
  unfold Predicate1 at h1
  unfold Predicate10 at h2
  unfold Predicate12 at h3
  unfold Predicate17 at h4
  unfold Predicate3 at h5
  unfold Predicate5 at h6
  unfold Predicate6 at h7
  unfold Predicate8 at h8
  unfold Predicate9 at h9
  unfold flatWronskian.Predicate18 at h10
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]

private theorem cut10 (x : ℕ→ℚ)
    (h0 : P107 x)
    (h1 : Predicate0 x)
    (h2 : Predicate1 x)
    (h3 : Predicate18 x)
    (h4 : Predicate3 x)
    (h5 : flatWronskian.Predicate19 x) : False := by
  unfold P107 at h0
  unfold Predicate0 at h1
  unfold Predicate1 at h2
  unfold Predicate18 at h3
  unfold Predicate3 at h4
  unfold flatWronskian.Predicate19 at h5
  linarith only [h0, h1, h2, h3, h4, h5]

private theorem cut11 (x : ℕ→ℚ)
    (h0 : P107 x)
    (h1 : Predicate0 x)
    (h2 : Predicate1 x)
    (h3 : Predicate18 x)
    (h4 : Predicate3 x)
    (h5 : flatWronskian.Predicate20 x) : False := by
  unfold P107 at h0
  unfold Predicate0 at h1
  unfold Predicate1 at h2
  unfold Predicate18 at h3
  unfold Predicate3 at h4
  unfold flatWronskian.Predicate20 at h5
  linarith only [h0, h1, h2, h3, h4, h5]

private theorem cut12 (x : ℕ→ℚ)
    (h0 : P107 x)
    (h1 : Predicate0 x)
    (h2 : Predicate1 x)
    (h3 : Predicate18 x)
    (h4 : Predicate3 x)
    (h5 : flatWronskian.Predicate21 x) : False := by
  unfold P107 at h0
  unfold Predicate0 at h1
  unfold Predicate1 at h2
  unfold Predicate18 at h3
  unfold Predicate3 at h4
  unfold flatWronskian.Predicate21 at h5
  linarith only [h0, h1, h2, h3, h4, h5]

private theorem cut13 (x : ℕ→ℚ)
    (h0 : P107 x)
    (h1 : Predicate0 x)
    (h2 : Predicate1 x)
    (h3 : Predicate18 x)
    (h4 : Predicate3 x)
    (h5 : flatWronskian.Predicate22 x) : False := by
  unfold P107 at h0
  unfold Predicate0 at h1
  unfold Predicate1 at h2
  unfold Predicate18 at h3
  unfold Predicate3 at h4
  unfold flatWronskian.Predicate22 at h5
  linarith only [h0, h1, h2, h3, h4, h5]

private theorem cut14 (x : ℕ→ℚ)
    (h0 : P107 x)
    (h1 : Predicate0 x)
    (h2 : Predicate1 x)
    (h3 : Predicate19 x)
    (h4 : Predicate3 x)
    (h5 : flatWronskian.Predicate13 x) : False := by
  unfold P107 at h0
  unfold Predicate0 at h1
  unfold Predicate1 at h2
  unfold Predicate19 at h3
  unfold Predicate3 at h4
  unfold flatWronskian.Predicate13 at h5
  linarith only [h0, h1, h2, h3, h4, h5]

private theorem cut15 (x : ℕ→ℚ)
    (h0 : P107 x)
    (h1 : Predicate0 x)
    (h2 : Predicate1 x)
    (h3 : Predicate19 x)
    (h4 : Predicate3 x)
    (h5 : flatWronskian.Predicate18 x) : False := by
  unfold P107 at h0
  unfold Predicate0 at h1
  unfold Predicate1 at h2
  unfold Predicate19 at h3
  unfold Predicate3 at h4
  unfold flatWronskian.Predicate18 at h5
  linarith only [h0, h1, h2, h3, h4, h5]

private theorem cut16 (x : ℕ→ℚ)
    (h0 : Predicate0 x)
    (h1 : Predicate10 x)
    (h2 : Predicate11 x)
    (h3 : Predicate12 x)
    (h4 : Predicate14 x)
    (h5 : Predicate19 x)
    (h6 : Predicate2 x)
    (h7 : Predicate3 x)
    (h8 : Predicate4 x)
    (h9 : Predicate5 x)
    (h10 : Predicate7 x)
    (h11 : Predicate9 x) : False := by
  unfold Predicate0 at h0
  unfold Predicate10 at h1
  unfold Predicate11 at h2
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

private theorem cut17 (x : ℕ→ℚ)
    (h0 : P109 x)
    (h1 : Predicate0 x)
    (h2 : Predicate10 x)
    (h3 : Predicate12 x)
    (h4 : Predicate14 x)
    (h5 : Predicate19 x)
    (h6 : Predicate2 x)
    (h7 : Predicate3 x)
    (h8 : Predicate4 x)
    (h9 : Predicate5 x)
    (h10 : Predicate7 x)
    (h11 : Predicate9 x) : False := by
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

private theorem cut18 (x : ℕ→ℚ)
    (h0 : Predicate0 x)
    (h1 : Predicate10 x)
    (h2 : Predicate11 x)
    (h3 : Predicate12 x)
    (h4 : Predicate15 x)
    (h5 : Predicate17 x)
    (h6 : Predicate19 x)
    (h7 : Predicate2 x)
    (h8 : Predicate3 x)
    (h9 : Predicate4 x)
    (h10 : Predicate5 x)
    (h11 : Predicate9 x) : False := by
  unfold Predicate0 at h0
  unfold Predicate10 at h1
  unfold Predicate11 at h2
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

private theorem cut19 (x : ℕ→ℚ)
    (h0 : Predicate0 x)
    (h1 : Predicate10 x)
    (h2 : Predicate11 x)
    (h3 : Predicate12 x)
    (h4 : Predicate16 x)
    (h5 : Predicate17 x)
    (h6 : Predicate19 x)
    (h7 : Predicate2 x)
    (h8 : Predicate3 x)
    (h9 : Predicate4 x)
    (h10 : Predicate5 x)
    (h11 : Predicate9 x) : False := by
  unfold Predicate0 at h0
  unfold Predicate10 at h1
  unfold Predicate11 at h2
  unfold Predicate12 at h3
  unfold Predicate16 at h4
  unfold Predicate17 at h5
  unfold Predicate19 at h6
  unfold Predicate2 at h7
  unfold Predicate3 at h8
  unfold Predicate4 at h9
  unfold Predicate5 at h10
  unfold Predicate9 at h11
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

private theorem cut20 (x : ℕ→ℚ)
    (h0 : P109 x)
    (h1 : Predicate0 x)
    (h2 : Predicate10 x)
    (h3 : Predicate12 x)
    (h4 : Predicate16 x)
    (h5 : Predicate17 x)
    (h6 : Predicate19 x)
    (h7 : Predicate2 x)
    (h8 : Predicate3 x)
    (h9 : Predicate4 x)
    (h10 : Predicate5 x)
    (h11 : Predicate9 x) : False := by
  unfold P109 at h0
  unfold Predicate0 at h1
  unfold Predicate10 at h2
  unfold Predicate12 at h3
  unfold Predicate16 at h4
  unfold Predicate17 at h5
  unfold Predicate19 at h6
  unfold Predicate2 at h7
  unfold Predicate3 at h8
  unfold Predicate4 at h9
  unfold Predicate5 at h10
  unfold Predicate9 at h11
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

private theorem cut21 (x : ℕ→ℚ)
    (h0 : P105 x)
    (h1 : Predicate0 x)
    (h2 : Predicate10 x)
    (h3 : Predicate12 x)
    (h4 : Predicate16 x)
    (h5 : Predicate17 x)
    (h6 : Predicate19 x)
    (h7 : Predicate2 x)
    (h8 : Predicate3 x)
    (h9 : Predicate4 x)
    (h10 : Predicate5 x)
    (h11 : Predicate9 x) : False := by
  unfold P105 at h0
  unfold Predicate0 at h1
  unfold Predicate10 at h2
  unfold Predicate12 at h3
  unfold Predicate16 at h4
  unfold Predicate17 at h5
  unfold Predicate19 at h6
  unfold Predicate2 at h7
  unfold Predicate3 at h8
  unfold Predicate4 at h9
  unfold Predicate5 at h10
  unfold Predicate9 at h11
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

private theorem cut22 (x : ℕ→ℚ)
    (h0 : P107 x)
    (h1 : Predicate0 x)
    (h2 : Predicate1 x)
    (h3 : Predicate20 x)
    (h4 : Predicate3 x)
    (h5 : flatWronskian.Predicate13 x) : False := by
  unfold P107 at h0
  unfold Predicate0 at h1
  unfold Predicate1 at h2
  unfold Predicate20 at h3
  unfold Predicate3 at h4
  unfold flatWronskian.Predicate13 at h5
  linarith only [h0, h1, h2, h3, h4, h5]

private theorem cut23 (x : ℕ→ℚ)
    (h0 : P107 x)
    (h1 : Predicate0 x)
    (h2 : Predicate1 x)
    (h3 : Predicate20 x)
    (h4 : Predicate3 x)
    (h5 : flatWronskian.Predicate18 x) : False := by
  unfold P107 at h0
  unfold Predicate0 at h1
  unfold Predicate1 at h2
  unfold Predicate20 at h3
  unfold Predicate3 at h4
  unfold flatWronskian.Predicate18 at h5
  linarith only [h0, h1, h2, h3, h4, h5]

private theorem cut24 (x : ℕ→ℚ)
    (h0 : Predicate0 x)
    (h1 : Predicate10 x)
    (h2 : Predicate11 x)
    (h3 : Predicate12 x)
    (h4 : Predicate14 x)
    (h5 : Predicate2 x)
    (h6 : Predicate20 x)
    (h7 : Predicate3 x)
    (h8 : Predicate4 x)
    (h9 : Predicate5 x)
    (h10 : Predicate7 x)
    (h11 : Predicate9 x) : False := by
  unfold Predicate0 at h0
  unfold Predicate10 at h1
  unfold Predicate11 at h2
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

private theorem cut25 (x : ℕ→ℚ)
    (h0 : Predicate0 x)
    (h1 : Predicate10 x)
    (h2 : Predicate11 x)
    (h3 : Predicate12 x)
    (h4 : Predicate14 x)
    (h5 : Predicate20 x)
    (h6 : Predicate3 x)
    (h7 : Predicate4 x)
    (h8 : Predicate5 x)
    (h9 : Predicate7 x)
    (h10 : Predicate9 x)
    (h11 : flatWronskian.Predicate13 x) : False := by
  unfold Predicate0 at h0
  unfold Predicate10 at h1
  unfold Predicate11 at h2
  unfold Predicate12 at h3
  unfold Predicate14 at h4
  unfold Predicate20 at h5
  unfold Predicate3 at h6
  unfold Predicate4 at h7
  unfold Predicate5 at h8
  unfold Predicate7 at h9
  unfold Predicate9 at h10
  unfold flatWronskian.Predicate13 at h11
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

private theorem cut26 (x : ℕ→ℚ)
    (h0 : Predicate0 x)
    (h1 : Predicate10 x)
    (h2 : Predicate11 x)
    (h3 : Predicate12 x)
    (h4 : Predicate15 x)
    (h5 : Predicate17 x)
    (h6 : Predicate2 x)
    (h7 : Predicate20 x)
    (h8 : Predicate3 x)
    (h9 : Predicate4 x)
    (h10 : Predicate5 x)
    (h11 : Predicate9 x) : False := by
  unfold Predicate0 at h0
  unfold Predicate10 at h1
  unfold Predicate11 at h2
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

private theorem cut27 (x : ℕ→ℚ)
    (h0 : P109 x)
    (h1 : Predicate0 x)
    (h2 : Predicate10 x)
    (h3 : Predicate12 x)
    (h4 : Predicate15 x)
    (h5 : Predicate17 x)
    (h6 : Predicate2 x)
    (h7 : Predicate20 x)
    (h8 : Predicate3 x)
    (h9 : Predicate4 x)
    (h10 : Predicate5 x)
    (h11 : Predicate9 x) : False := by
  unfold P109 at h0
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

private theorem cut28 (x : ℕ→ℚ)
    (h0 : P105 x)
    (h1 : Predicate0 x)
    (h2 : Predicate10 x)
    (h3 : Predicate12 x)
    (h4 : Predicate15 x)
    (h5 : Predicate17 x)
    (h6 : Predicate2 x)
    (h7 : Predicate20 x)
    (h8 : Predicate3 x)
    (h9 : Predicate4 x)
    (h10 : Predicate5 x)
    (h11 : Predicate9 x) : False := by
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

private theorem cut29 (x : ℕ→ℚ)
    (h0 : Predicate0 x)
    (h1 : Predicate10 x)
    (h2 : Predicate11 x)
    (h3 : Predicate12 x)
    (h4 : Predicate16 x)
    (h5 : Predicate17 x)
    (h6 : Predicate2 x)
    (h7 : Predicate20 x)
    (h8 : Predicate3 x)
    (h9 : Predicate4 x)
    (h10 : Predicate5 x)
    (h11 : Predicate9 x) : False := by
  unfold Predicate0 at h0
  unfold Predicate10 at h1
  unfold Predicate11 at h2
  unfold Predicate12 at h3
  unfold Predicate16 at h4
  unfold Predicate17 at h5
  unfold Predicate2 at h6
  unfold Predicate20 at h7
  unfold Predicate3 at h8
  unfold Predicate4 at h9
  unfold Predicate5 at h10
  unfold Predicate9 at h11
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

private theorem cut30 (x : ℕ→ℚ)
    (h0 : P107 x)
    (h1 : Predicate0 x)
    (h2 : Predicate1 x)
    (h3 : Predicate21 x)
    (h4 : Predicate3 x)
    (h5 : flatWronskian.Predicate13 x) : False := by
  unfold P107 at h0
  unfold Predicate0 at h1
  unfold Predicate1 at h2
  unfold Predicate21 at h3
  unfold Predicate3 at h4
  unfold flatWronskian.Predicate13 at h5
  linarith only [h0, h1, h2, h3, h4, h5]

private theorem cut31 (x : ℕ→ℚ)
    (h0 : P107 x)
    (h1 : Predicate0 x)
    (h2 : Predicate1 x)
    (h3 : Predicate21 x)
    (h4 : Predicate3 x)
    (h5 : flatWronskian.Predicate18 x) : False := by
  unfold P107 at h0
  unfold Predicate0 at h1
  unfold Predicate1 at h2
  unfold Predicate21 at h3
  unfold Predicate3 at h4
  unfold flatWronskian.Predicate18 at h5
  linarith only [h0, h1, h2, h3, h4, h5]

private theorem cut32 (x : ℕ→ℚ)
    (h0 : P105 x)
    (h1 : Predicate0 x)
    (h2 : Predicate10 x)
    (h3 : Predicate12 x)
    (h4 : Predicate14 x)
    (h5 : Predicate2 x)
    (h6 : Predicate21 x)
    (h7 : Predicate3 x)
    (h8 : Predicate4 x)
    (h9 : Predicate5 x)
    (h10 : Predicate7 x)
    (h11 : Predicate9 x) : False := by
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

private theorem cut33 (x : ℕ→ℚ)
    (h0 : P109 x)
    (h1 : Predicate0 x)
    (h2 : Predicate10 x)
    (h3 : Predicate12 x)
    (h4 : Predicate14 x)
    (h5 : Predicate2 x)
    (h6 : Predicate21 x)
    (h7 : Predicate3 x)
    (h8 : Predicate4 x)
    (h9 : Predicate5 x)
    (h10 : Predicate7 x)
    (h11 : Predicate9 x) : False := by
  unfold P109 at h0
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

private theorem cut34 (x : ℕ→ℚ)
    (h0 : Predicate0 x)
    (h1 : Predicate10 x)
    (h2 : Predicate11 x)
    (h3 : Predicate12 x)
    (h4 : Predicate15 x)
    (h5 : Predicate17 x)
    (h6 : Predicate2 x)
    (h7 : Predicate21 x)
    (h8 : Predicate3 x)
    (h9 : Predicate4 x)
    (h10 : Predicate5 x)
    (h11 : Predicate9 x) : False := by
  unfold Predicate0 at h0
  unfold Predicate10 at h1
  unfold Predicate11 at h2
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

private theorem cut35 (x : ℕ→ℚ)
    (h0 : Predicate0 x)
    (h1 : Predicate10 x)
    (h2 : Predicate11 x)
    (h3 : Predicate12 x)
    (h4 : Predicate16 x)
    (h5 : Predicate17 x)
    (h6 : Predicate2 x)
    (h7 : Predicate21 x)
    (h8 : Predicate3 x)
    (h9 : Predicate4 x)
    (h10 : Predicate5 x)
    (h11 : Predicate9 x) : False := by
  unfold Predicate0 at h0
  unfold Predicate10 at h1
  unfold Predicate11 at h2
  unfold Predicate12 at h3
  unfold Predicate16 at h4
  unfold Predicate17 at h5
  unfold Predicate2 at h6
  unfold Predicate21 at h7
  unfold Predicate3 at h8
  unfold Predicate4 at h9
  unfold Predicate5 at h10
  unfold Predicate9 at h11
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

private theorem cut36 (x : ℕ→ℚ)
    (h0 : P107 x)
    (h1 : Predicate0 x)
    (h2 : Predicate1 x)
    (h3 : Predicate22 x)
    (h4 : Predicate3 x)
    (h5 : flatWronskian.Predicate13 x) : False := by
  unfold P107 at h0
  unfold Predicate0 at h1
  unfold Predicate1 at h2
  unfold Predicate22 at h3
  unfold Predicate3 at h4
  unfold flatWronskian.Predicate13 at h5
  linarith only [h0, h1, h2, h3, h4, h5]

private theorem cut37 (x : ℕ→ℚ)
    (h0 : P107 x)
    (h1 : Predicate0 x)
    (h2 : Predicate1 x)
    (h3 : Predicate22 x)
    (h4 : Predicate3 x)
    (h5 : flatWronskian.Predicate18 x) : False := by
  unfold P107 at h0
  unfold Predicate0 at h1
  unfold Predicate1 at h2
  unfold Predicate22 at h3
  unfold Predicate3 at h4
  unfold flatWronskian.Predicate18 at h5
  linarith only [h0, h1, h2, h3, h4, h5]

private theorem cut38 (x : ℕ→ℚ)
    (h0 : Predicate0 x)
    (h1 : Predicate10 x)
    (h2 : Predicate11 x)
    (h3 : Predicate12 x)
    (h4 : Predicate14 x)
    (h5 : Predicate2 x)
    (h6 : Predicate22 x)
    (h7 : Predicate3 x)
    (h8 : Predicate4 x)
    (h9 : Predicate5 x)
    (h10 : Predicate7 x)
    (h11 : Predicate9 x) : False := by
  unfold Predicate0 at h0
  unfold Predicate10 at h1
  unfold Predicate11 at h2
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

private theorem cut39 (x : ℕ→ℚ)
    (h0 : P109 x)
    (h1 : Predicate0 x)
    (h2 : Predicate10 x)
    (h3 : Predicate12 x)
    (h4 : Predicate14 x)
    (h5 : Predicate22 x)
    (h6 : Predicate3 x)
    (h7 : Predicate4 x)
    (h8 : Predicate5 x)
    (h9 : Predicate7 x)
    (h10 : Predicate9 x)
    (h11 : flatWronskian.Predicate13 x) : False := by
  unfold P109 at h0
  unfold Predicate0 at h1
  unfold Predicate10 at h2
  unfold Predicate12 at h3
  unfold Predicate14 at h4
  unfold Predicate22 at h5
  unfold Predicate3 at h6
  unfold Predicate4 at h7
  unfold Predicate5 at h8
  unfold Predicate7 at h9
  unfold Predicate9 at h10
  unfold flatWronskian.Predicate13 at h11
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

private theorem cut40 (x : ℕ→ℚ)
    (h0 : Predicate0 x)
    (h1 : Predicate10 x)
    (h2 : Predicate11 x)
    (h3 : Predicate12 x)
    (h4 : Predicate14 x)
    (h5 : Predicate22 x)
    (h6 : Predicate3 x)
    (h7 : Predicate4 x)
    (h8 : Predicate5 x)
    (h9 : Predicate7 x)
    (h10 : Predicate9 x)
    (h11 : flatWronskian.Predicate18 x) : False := by
  unfold Predicate0 at h0
  unfold Predicate10 at h1
  unfold Predicate11 at h2
  unfold Predicate12 at h3
  unfold Predicate14 at h4
  unfold Predicate22 at h5
  unfold Predicate3 at h6
  unfold Predicate4 at h7
  unfold Predicate5 at h8
  unfold Predicate7 at h9
  unfold Predicate9 at h10
  unfold flatWronskian.Predicate18 at h11
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

private theorem cut41 (x : ℕ→ℚ)
    (h0 : Predicate0 x)
    (h1 : Predicate10 x)
    (h2 : Predicate11 x)
    (h3 : Predicate12 x)
    (h4 : Predicate15 x)
    (h5 : Predicate17 x)
    (h6 : Predicate2 x)
    (h7 : Predicate22 x)
    (h8 : Predicate3 x)
    (h9 : Predicate4 x)
    (h10 : Predicate5 x)
    (h11 : Predicate9 x) : False := by
  unfold Predicate0 at h0
  unfold Predicate10 at h1
  unfold Predicate11 at h2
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

private theorem cut42 (x : ℕ→ℚ)
    (h0 : Predicate0 x)
    (h1 : Predicate10 x)
    (h2 : Predicate11 x)
    (h3 : Predicate12 x)
    (h4 : Predicate16 x)
    (h5 : Predicate17 x)
    (h6 : Predicate2 x)
    (h7 : Predicate22 x)
    (h8 : Predicate3 x)
    (h9 : Predicate4 x)
    (h10 : Predicate5 x)
    (h11 : Predicate9 x) : False := by
  unfold Predicate0 at h0
  unfold Predicate10 at h1
  unfold Predicate11 at h2
  unfold Predicate12 at h3
  unfold Predicate16 at h4
  unfold Predicate17 at h5
  unfold Predicate2 at h6
  unfold Predicate22 at h7
  unfold Predicate3 at h8
  unfold Predicate4 at h9
  unfold Predicate5 at h10
  unfold Predicate9 at h11
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

theorem exclude_rows (x : ℕ→ℚ) (source : NativeRows x) (r102 : P102 x) (r105 : P105 x) (r107 : P107 x) (r109 : P109 x)
    (f0 : PriceFailure x) (f1 : CompanionUpper x) (f2 : PolarLower x) (f3 : flatWronskian.PriceFailure x) : False := by
  rcases f0 with f0c|f0c|f0c|f0c|f0c|f0c <;> rcases f1 with f1c|f1c <;> rcases f2 with f2c|f2c <;> rcases f3 with f3c|f3c|f3c|f3c|f3c|f3c
  · exact cut0 x source.row1 source.row10 source.row12 f1c source.row3 source.row5 source.row6 source.row7 source.row9 f3c
  · exact cut1 x r109 source.row1 source.row10 source.row12 f1c source.row3 source.row5 source.row6 source.row7 source.row9 f3c
  · exact cut2 x r107 source.row0 source.row1 f0c source.row3 f3c
  · exact cut3 x r107 source.row0 source.row1 f0c source.row3 f3c
  · exact cut4 x r107 source.row0 source.row1 f0c source.row3 f3c
  · exact cut5 x r107 source.row0 source.row1 f0c source.row3 f3c
  · exact cut0 x source.row1 source.row10 source.row12 f1c source.row3 source.row5 source.row6 source.row7 source.row9 f3c
  · exact cut1 x r109 source.row1 source.row10 source.row12 f1c source.row3 source.row5 source.row6 source.row7 source.row9 f3c
  · exact cut2 x r107 source.row0 source.row1 f0c source.row3 f3c
  · exact cut3 x r107 source.row0 source.row1 f0c source.row3 f3c
  · exact cut4 x r107 source.row0 source.row1 f0c source.row3 f3c
  · exact cut5 x r107 source.row0 source.row1 f0c source.row3 f3c
  · exact cut6 x source.row1 source.row3 source.row5 source.row6 source.row7 source.row8 source.row9 f3c
  · exact cut7 x r109 source.row1 source.row10 source.row12 f2c f1c source.row3 source.row5 source.row6 source.row7 f3c
  · exact cut2 x r107 source.row0 source.row1 f0c source.row3 f3c
  · exact cut3 x r107 source.row0 source.row1 f0c source.row3 f3c
  · exact cut4 x r107 source.row0 source.row1 f0c source.row3 f3c
  · exact cut5 x r107 source.row0 source.row1 f0c source.row3 f3c
  · exact cut8 x source.row1 source.row10 source.row12 f1c source.row3 source.row5 source.row6 source.row8 source.row9 f3c
  · exact cut9 x r109 source.row1 source.row10 source.row12 f1c source.row3 source.row5 source.row6 source.row8 source.row9 f3c
  · exact cut2 x r107 source.row0 source.row1 f0c source.row3 f3c
  · exact cut3 x r107 source.row0 source.row1 f0c source.row3 f3c
  · exact cut4 x r107 source.row0 source.row1 f0c source.row3 f3c
  · exact cut5 x r107 source.row0 source.row1 f0c source.row3 f3c
  · exact cut0 x source.row1 source.row10 source.row12 f1c source.row3 source.row5 source.row6 source.row7 source.row9 f3c
  · exact cut1 x r109 source.row1 source.row10 source.row12 f1c source.row3 source.row5 source.row6 source.row7 source.row9 f3c
  · exact cut10 x r107 source.row0 source.row1 f0c source.row3 f3c
  · exact cut11 x r107 source.row0 source.row1 f0c source.row3 f3c
  · exact cut12 x r107 source.row0 source.row1 f0c source.row3 f3c
  · exact cut13 x r107 source.row0 source.row1 f0c source.row3 f3c
  · exact cut0 x source.row1 source.row10 source.row12 f1c source.row3 source.row5 source.row6 source.row7 source.row9 f3c
  · exact cut1 x r109 source.row1 source.row10 source.row12 f1c source.row3 source.row5 source.row6 source.row7 source.row9 f3c
  · exact cut10 x r107 source.row0 source.row1 f0c source.row3 f3c
  · exact cut11 x r107 source.row0 source.row1 f0c source.row3 f3c
  · exact cut12 x r107 source.row0 source.row1 f0c source.row3 f3c
  · exact cut13 x r107 source.row0 source.row1 f0c source.row3 f3c
  · exact cut6 x source.row1 source.row3 source.row5 source.row6 source.row7 source.row8 source.row9 f3c
  · exact cut7 x r109 source.row1 source.row10 source.row12 f2c f1c source.row3 source.row5 source.row6 source.row7 f3c
  · exact cut10 x r107 source.row0 source.row1 f0c source.row3 f3c
  · exact cut11 x r107 source.row0 source.row1 f0c source.row3 f3c
  · exact cut12 x r107 source.row0 source.row1 f0c source.row3 f3c
  · exact cut13 x r107 source.row0 source.row1 f0c source.row3 f3c
  · exact cut8 x source.row1 source.row10 source.row12 f1c source.row3 source.row5 source.row6 source.row8 source.row9 f3c
  · exact cut9 x r109 source.row1 source.row10 source.row12 f1c source.row3 source.row5 source.row6 source.row8 source.row9 f3c
  · exact cut10 x r107 source.row0 source.row1 f0c source.row3 f3c
  · exact cut11 x r107 source.row0 source.row1 f0c source.row3 f3c
  · exact cut12 x r107 source.row0 source.row1 f0c source.row3 f3c
  · exact cut13 x r107 source.row0 source.row1 f0c source.row3 f3c
  · exact cut14 x r107 source.row0 source.row1 f0c source.row3 f3c
  · exact cut15 x r107 source.row0 source.row1 f0c source.row3 f3c
  · exact cut16 x source.row0 source.row10 source.row11 source.row12 f1c f0c source.row2 source.row3 source.row4 source.row5 source.row7 source.row9
  · exact cut16 x source.row0 source.row10 source.row11 source.row12 f1c f0c source.row2 source.row3 source.row4 source.row5 source.row7 source.row9
  · exact cut16 x source.row0 source.row10 source.row11 source.row12 f1c f0c source.row2 source.row3 source.row4 source.row5 source.row7 source.row9
  · exact cut16 x source.row0 source.row10 source.row11 source.row12 f1c f0c source.row2 source.row3 source.row4 source.row5 source.row7 source.row9
  · exact cut14 x r107 source.row0 source.row1 f0c source.row3 f3c
  · exact cut15 x r107 source.row0 source.row1 f0c source.row3 f3c
  · exact cut17 x r109 source.row0 source.row10 source.row12 f1c f0c source.row2 source.row3 source.row4 source.row5 source.row7 source.row9
  · exact cut16 x source.row0 source.row10 source.row11 source.row12 f1c f0c source.row2 source.row3 source.row4 source.row5 source.row7 source.row9
  · exact cut16 x source.row0 source.row10 source.row11 source.row12 f1c f0c source.row2 source.row3 source.row4 source.row5 source.row7 source.row9
  · exact cut16 x source.row0 source.row10 source.row11 source.row12 f1c f0c source.row2 source.row3 source.row4 source.row5 source.row7 source.row9
  · exact cut14 x r107 source.row0 source.row1 f0c source.row3 f3c
  · exact cut15 x r107 source.row0 source.row1 f0c source.row3 f3c
  · exact cut18 x source.row0 source.row10 source.row11 source.row12 f2c f1c f0c source.row2 source.row3 source.row4 source.row5 source.row9
  · exact cut18 x source.row0 source.row10 source.row11 source.row12 f2c f1c f0c source.row2 source.row3 source.row4 source.row5 source.row9
  · exact cut18 x source.row0 source.row10 source.row11 source.row12 f2c f1c f0c source.row2 source.row3 source.row4 source.row5 source.row9
  · exact cut18 x source.row0 source.row10 source.row11 source.row12 f2c f1c f0c source.row2 source.row3 source.row4 source.row5 source.row9
  · exact cut14 x r107 source.row0 source.row1 f0c source.row3 f3c
  · exact cut15 x r107 source.row0 source.row1 f0c source.row3 f3c
  · exact cut19 x source.row0 source.row10 source.row11 source.row12 f2c f1c f0c source.row2 source.row3 source.row4 source.row5 source.row9
  · exact cut20 x r109 source.row0 source.row10 source.row12 f2c f1c f0c source.row2 source.row3 source.row4 source.row5 source.row9
  · exact cut20 x r109 source.row0 source.row10 source.row12 f2c f1c f0c source.row2 source.row3 source.row4 source.row5 source.row9
  · exact cut21 x r105 source.row0 source.row10 source.row12 f2c f1c f0c source.row2 source.row3 source.row4 source.row5 source.row9
  · exact cut22 x r107 source.row0 source.row1 f0c source.row3 f3c
  · exact cut23 x r107 source.row0 source.row1 f0c source.row3 f3c
  · exact cut24 x source.row0 source.row10 source.row11 source.row12 f1c source.row2 f0c source.row3 source.row4 source.row5 source.row7 source.row9
  · exact cut24 x source.row0 source.row10 source.row11 source.row12 f1c source.row2 f0c source.row3 source.row4 source.row5 source.row7 source.row9
  · exact cut24 x source.row0 source.row10 source.row11 source.row12 f1c source.row2 f0c source.row3 source.row4 source.row5 source.row7 source.row9
  · exact cut24 x source.row0 source.row10 source.row11 source.row12 f1c source.row2 f0c source.row3 source.row4 source.row5 source.row7 source.row9
  · exact cut25 x source.row0 source.row10 source.row11 source.row12 f1c f0c source.row3 source.row4 source.row5 source.row7 source.row9 f3c
  · exact cut24 x source.row0 source.row10 source.row11 source.row12 f1c source.row2 f0c source.row3 source.row4 source.row5 source.row7 source.row9
  · exact cut24 x source.row0 source.row10 source.row11 source.row12 f1c source.row2 f0c source.row3 source.row4 source.row5 source.row7 source.row9
  · exact cut24 x source.row0 source.row10 source.row11 source.row12 f1c source.row2 f0c source.row3 source.row4 source.row5 source.row7 source.row9
  · exact cut24 x source.row0 source.row10 source.row11 source.row12 f1c source.row2 f0c source.row3 source.row4 source.row5 source.row7 source.row9
  · exact cut24 x source.row0 source.row10 source.row11 source.row12 f1c source.row2 f0c source.row3 source.row4 source.row5 source.row7 source.row9
  · exact cut22 x r107 source.row0 source.row1 f0c source.row3 f3c
  · exact cut23 x r107 source.row0 source.row1 f0c source.row3 f3c
  · exact cut26 x source.row0 source.row10 source.row11 source.row12 f2c f1c source.row2 f0c source.row3 source.row4 source.row5 source.row9
  · exact cut27 x r109 source.row0 source.row10 source.row12 f2c f1c source.row2 f0c source.row3 source.row4 source.row5 source.row9
  · exact cut27 x r109 source.row0 source.row10 source.row12 f2c f1c source.row2 f0c source.row3 source.row4 source.row5 source.row9
  · exact cut28 x r105 source.row0 source.row10 source.row12 f2c f1c source.row2 f0c source.row3 source.row4 source.row5 source.row9
  · exact cut22 x r107 source.row0 source.row1 f0c source.row3 f3c
  · exact cut23 x r107 source.row0 source.row1 f0c source.row3 f3c
  · exact cut29 x source.row0 source.row10 source.row11 source.row12 f2c f1c source.row2 f0c source.row3 source.row4 source.row5 source.row9
  · exact cut29 x source.row0 source.row10 source.row11 source.row12 f2c f1c source.row2 f0c source.row3 source.row4 source.row5 source.row9
  · exact cut29 x source.row0 source.row10 source.row11 source.row12 f2c f1c source.row2 f0c source.row3 source.row4 source.row5 source.row9
  · exact cut29 x source.row0 source.row10 source.row11 source.row12 f2c f1c source.row2 f0c source.row3 source.row4 source.row5 source.row9
  · exact cut30 x r107 source.row0 source.row1 f0c source.row3 f3c
  · exact cut31 x r107 source.row0 source.row1 f0c source.row3 f3c
  · exact cut32 x r105 source.row0 source.row10 source.row12 f1c source.row2 f0c source.row3 source.row4 source.row5 source.row7 source.row9
  · exact cut32 x r105 source.row0 source.row10 source.row12 f1c source.row2 f0c source.row3 source.row4 source.row5 source.row7 source.row9
  · exact cut33 x r109 source.row0 source.row10 source.row12 f1c source.row2 f0c source.row3 source.row4 source.row5 source.row7 source.row9
  · exact cut32 x r105 source.row0 source.row10 source.row12 f1c source.row2 f0c source.row3 source.row4 source.row5 source.row7 source.row9
  · exact cut30 x r107 source.row0 source.row1 f0c source.row3 f3c
  · exact cut31 x r107 source.row0 source.row1 f0c source.row3 f3c
  · exact cut33 x r109 source.row0 source.row10 source.row12 f1c source.row2 f0c source.row3 source.row4 source.row5 source.row7 source.row9
  · exact cut32 x r105 source.row0 source.row10 source.row12 f1c source.row2 f0c source.row3 source.row4 source.row5 source.row7 source.row9
  · exact cut33 x r109 source.row0 source.row10 source.row12 f1c source.row2 f0c source.row3 source.row4 source.row5 source.row7 source.row9
  · exact cut32 x r105 source.row0 source.row10 source.row12 f1c source.row2 f0c source.row3 source.row4 source.row5 source.row7 source.row9
  · exact cut30 x r107 source.row0 source.row1 f0c source.row3 f3c
  · exact cut31 x r107 source.row0 source.row1 f0c source.row3 f3c
  · exact cut34 x source.row0 source.row10 source.row11 source.row12 f2c f1c source.row2 f0c source.row3 source.row4 source.row5 source.row9
  · exact cut34 x source.row0 source.row10 source.row11 source.row12 f2c f1c source.row2 f0c source.row3 source.row4 source.row5 source.row9
  · exact cut34 x source.row0 source.row10 source.row11 source.row12 f2c f1c source.row2 f0c source.row3 source.row4 source.row5 source.row9
  · exact cut34 x source.row0 source.row10 source.row11 source.row12 f2c f1c source.row2 f0c source.row3 source.row4 source.row5 source.row9
  · exact cut30 x r107 source.row0 source.row1 f0c source.row3 f3c
  · exact cut31 x r107 source.row0 source.row1 f0c source.row3 f3c
  · exact cut35 x source.row0 source.row10 source.row11 source.row12 f2c f1c source.row2 f0c source.row3 source.row4 source.row5 source.row9
  · exact cut35 x source.row0 source.row10 source.row11 source.row12 f2c f1c source.row2 f0c source.row3 source.row4 source.row5 source.row9
  · exact cut35 x source.row0 source.row10 source.row11 source.row12 f2c f1c source.row2 f0c source.row3 source.row4 source.row5 source.row9
  · exact cut35 x source.row0 source.row10 source.row11 source.row12 f2c f1c source.row2 f0c source.row3 source.row4 source.row5 source.row9
  · exact cut36 x r107 source.row0 source.row1 f0c source.row3 f3c
  · exact cut37 x r107 source.row0 source.row1 f0c source.row3 f3c
  · exact cut38 x source.row0 source.row10 source.row11 source.row12 f1c source.row2 f0c source.row3 source.row4 source.row5 source.row7 source.row9
  · exact cut38 x source.row0 source.row10 source.row11 source.row12 f1c source.row2 f0c source.row3 source.row4 source.row5 source.row7 source.row9
  · exact cut38 x source.row0 source.row10 source.row11 source.row12 f1c source.row2 f0c source.row3 source.row4 source.row5 source.row7 source.row9
  · exact cut38 x source.row0 source.row10 source.row11 source.row12 f1c source.row2 f0c source.row3 source.row4 source.row5 source.row7 source.row9
  · exact cut39 x r109 source.row0 source.row10 source.row12 f1c f0c source.row3 source.row4 source.row5 source.row7 source.row9 f3c
  · exact cut40 x source.row0 source.row10 source.row11 source.row12 f1c f0c source.row3 source.row4 source.row5 source.row7 source.row9 f3c
  · exact cut38 x source.row0 source.row10 source.row11 source.row12 f1c source.row2 f0c source.row3 source.row4 source.row5 source.row7 source.row9
  · exact cut38 x source.row0 source.row10 source.row11 source.row12 f1c source.row2 f0c source.row3 source.row4 source.row5 source.row7 source.row9
  · exact cut38 x source.row0 source.row10 source.row11 source.row12 f1c source.row2 f0c source.row3 source.row4 source.row5 source.row7 source.row9
  · exact cut38 x source.row0 source.row10 source.row11 source.row12 f1c source.row2 f0c source.row3 source.row4 source.row5 source.row7 source.row9
  · exact cut36 x r107 source.row0 source.row1 f0c source.row3 f3c
  · exact cut37 x r107 source.row0 source.row1 f0c source.row3 f3c
  · exact cut41 x source.row0 source.row10 source.row11 source.row12 f2c f1c source.row2 f0c source.row3 source.row4 source.row5 source.row9
  · exact cut41 x source.row0 source.row10 source.row11 source.row12 f2c f1c source.row2 f0c source.row3 source.row4 source.row5 source.row9
  · exact cut41 x source.row0 source.row10 source.row11 source.row12 f2c f1c source.row2 f0c source.row3 source.row4 source.row5 source.row9
  · exact cut41 x source.row0 source.row10 source.row11 source.row12 f2c f1c source.row2 f0c source.row3 source.row4 source.row5 source.row9
  · exact cut36 x r107 source.row0 source.row1 f0c source.row3 f3c
  · exact cut37 x r107 source.row0 source.row1 f0c source.row3 f3c
  · exact cut42 x source.row0 source.row10 source.row11 source.row12 f2c f1c source.row2 f0c source.row3 source.row4 source.row5 source.row9
  · exact cut42 x source.row0 source.row10 source.row11 source.row12 f2c f1c source.row2 f0c source.row3 source.row4 source.row5 source.row9
  · exact cut42 x source.row0 source.row10 source.row11 source.row12 f2c f1c source.row2 f0c source.row3 source.row4 source.row5 source.row9
  · exact cut42 x source.row0 source.row10 source.row11 source.row12 f2c f1c source.row2 f0c source.row3 source.row4 source.row5 source.row9

end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.flatWronskianJoint6412
